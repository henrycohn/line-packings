module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-!
# Connected positive semidefinite matrices with nonpositive off-diagonal entries

The absolute value of a kernel vector is again in the kernel. Connectedness
then propagates a zero coordinate to the whole vector, giving the one-dimensional
kernel bound and a strictly positive generator in the singular case.
-/

@[expose] public section

namespace LinePackings

open Matrix

variable {ι : Type*} [Fintype ι]

/-- The graph of strictly negative off-diagonal entries of a symmetric matrix. -/
def negativeEntryGraph (M : Matrix ι ι ℝ) (hM : M.IsSymm) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ M i j < 0
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm, by rw [hM.apply i j]; exact h.2⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

/-- Taking absolute values does not increase the quadratic form of a matrix
whose off-diagonal entries are nonpositive. -/
theorem quadratic_abs_le {M : Matrix ι ι ℝ}
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (v : ι → ℝ) :
    star (fun i => |v i|) ⬝ᵥ M *ᵥ (fun i => |v i|) ≤ star v ⬝ᵥ M *ᵥ v := by
  classical
  simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  by_cases hij : i = j
  · subst j
    apply le_of_eq
    calc
      |v i| * (M i i * |v i|) = M i i * |v i| ^ 2 := by ring
      _ = M i i * (v i) ^ 2 := by rw [sq_abs]
      _ = v i * (M i i * v i) := by ring
  · calc
      |v i| * (M i j * |v j|) = M i j * |v i * v j| := by rw [abs_mul]; ring
      _ ≤ M i j * (v i * v j) :=
        mul_le_mul_of_nonpos_left (le_abs_self _) (hoff i j hij)
      _ = v i * (M i j * v j) := by ring

theorem abs_mulVec_eq_zero {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) {v : ι → ℝ} (hv : M *ᵥ v = 0) :
    M *ᵥ (fun i => |v i|) = 0 := by
  apply hM.dotProduct_mulVec_zero_iff.mp
  apply le_antisymm
  · calc
      star (fun i => |v i|) ⬝ᵥ M *ᵥ (fun i => |v i|) ≤ star v ⬝ᵥ M *ᵥ v :=
        quadratic_abs_le hoff v
      _ = 0 := by rw [hv, dotProduct_zero]
  · exact hM.dotProduct_mulVec_nonneg _

/-- A zero coordinate of a nonnegative kernel vector propagates across a
strictly negative matrix entry. -/
theorem nonnegative_kernel_zero_of_negative_entry {M : Matrix ι ι ℝ}
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) {w : ι → ℝ}
    (hw : M *ᵥ w = 0) (hw_nonneg : ∀ i, 0 ≤ w i)
    {i j : ι} (hi : w i = 0) (hij : M i j < 0) : w j = 0 := by
  classical
  have hrow : (∑ k, M i k * w k) = 0 := congrFun hw i
  have hterms : ∀ k ∈ (Finset.univ : Finset ι), M i k * w k ≤ 0 := by
    intro k hk
    by_cases hik : i = k
    · subst k
      simp only [hi, mul_zero, le_refl]
    · exact mul_nonpos_of_nonpos_of_nonneg (hoff i k hik) (hw_nonneg k)
  have hterm := (Finset.sum_eq_zero_iff_of_nonpos hterms).mp hrow j (Finset.mem_univ j)
  exact (mul_eq_zero.mp hterm).resolve_left hij.ne

/-- Connectedness forces every coordinate to vanish once one coordinate of a
kernel vector vanishes. -/
theorem kernel_eq_zero_of_coordinate_eq_zero {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hconn : (negativeEntryGraph M hM.isHermitian.isSymm).Connected)
    {v : ι → ℝ} (hv : M *ᵥ v = 0) {i : ι} (hi : v i = 0) : v = 0 := by
  let w : ι → ℝ := fun j => |v j|
  have hw : M *ᵥ w = 0 := abs_mulVec_eq_zero hM hoff hv
  have propagate {a b : ι}
      (p : (negativeEntryGraph M hM.isHermitian.isSymm).Walk a b) :
      w a = 0 → w b = 0 := by
    induction p with
    | nil => exact id
    | cons hadj p ih =>
      intro ha
      apply ih
      exact nonnegative_kernel_zero_of_negative_entry hoff hw
        (fun j => abs_nonneg (v j)) ha hadj.2
  funext j
  apply abs_eq_zero.mp
  exact (hconn i j).elim fun p => propagate p (by simp only [w, hi, abs_zero])

theorem abs_pos_of_nonzero_kernel {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hconn : (negativeEntryGraph M hM.isHermitian.isSymm).Connected)
    {v : ι → ℝ} (hv : M *ᵥ v = 0) (hv_ne : v ≠ 0) (i : ι) : 0 < |v i| := by
  apply abs_pos.mpr
  intro hi
  exact hv_ne (kernel_eq_zero_of_coordinate_eq_zero hM hoff hconn hv hi)

/-- Evaluation at any vertex is injective on the kernel, so the kernel has
dimension at most one. -/
theorem finrank_kernel_le_one {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hconn : (negativeEntryGraph M hM.isHermitian.isSymm).Connected) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤ 1 := by
  classical
  let : Nonempty ι := hconn.nonempty
  let i : ι := Classical.arbitrary ι
  let f : LinearMap.ker M.mulVecLin →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp (LinearMap.ker M.mulVecLin).subtype
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hx : M *ᵥ (x : ι → ℝ) = 0 := x.property
    have hy : M *ᵥ (y : ι → ℝ) = 0 := y.property
    have hsub : M *ᵥ ((x : ι → ℝ) - y) = 0 := by
      rw [mulVec_sub, hx, hy, sub_self]
    have hi : ((x : ι → ℝ) - y) i = 0 := sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (kernel_eq_zero_of_coordinate_eq_zero hM hoff hconn hsub hi)
  simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hf

/-- Every singular connected matrix of this kind has a strictly positive
vector spanning its entire kernel. -/
theorem exists_positive_kernel_generator [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hconn : (negativeEntryGraph M hM.isHermitian.isSymm).Connected)
    (hdet : M.det = 0) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      LinearMap.ker M.mulVecLin = Submodule.span ℝ {w} := by
  classical
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let w : ι → ℝ := fun i => |v i|
  have hw : M *ᵥ w = 0 := abs_mulVec_eq_zero hM hoff hv
  have hpos : ∀ i, 0 < w i := fun i => abs_pos_of_nonzero_kernel hM hoff hconn hv hv_ne i
  refine ⟨w, hpos, ?_⟩
  let : Nonempty ι := hconn.nonempty
  let i : ι := Classical.arbitrary ι
  apply le_antisymm
  · intro u hu
    rw [Submodule.mem_span_singleton]
    refine ⟨u i / w i, ?_⟩
    have hu' : M *ᵥ u = 0 := hu
    have hsub : M *ᵥ (u - (u i / w i) • w) = 0 := by
      rw [mulVec_sub, mulVec_smul, hu', hw, smul_zero, sub_self]
    have hi : (u - (u i / w i) • w) i = 0 := by
      change u i - (u i / w i) * w i = 0
      rw [div_mul_cancel₀ _ (hpos i).ne', sub_self]
    exact (sub_eq_zero.mp (kernel_eq_zero_of_coordinate_eq_zero hM hoff hconn hsub hi)).symm
  · apply Submodule.span_le.mpr
    intro u hu
    obtain rfl := Set.mem_singleton_iff.mp hu
    exact hw

end LinePackings
