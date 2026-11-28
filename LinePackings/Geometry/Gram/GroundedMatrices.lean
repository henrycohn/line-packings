module

public import LinePackings.Geometry.PositiveKernel
public import LinePackings.Optimality.StressKernel
import Mathlib.Tactic.Linarith

/-! # Grounding a symmetric form on a connected signed block

A positive null vector converts the form into a sum of squared differences.
Deleting any one coordinate of a connected block gives a positive definite
principal submatrix.
-/

public section

namespace LinePackings

open Matrix
variable {ι : Type*} [Fintype ι]

private theorem posSemidef_of_positive_null {A : Matrix ι ι ℝ} (hs : A.IsSymm)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) {h : ι → ℝ} (hp : ∀ i, 0 < h i)
    (hz : A *ᵥ h = 0) : A.PosSemidef := by
  classical
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hs)
  intro x
  let a (i : ι) := x i / h i
  let W (i j : ι) := A i j * h i * h j
  have hrow (i : ι) : ∑ j, W i j = 0 := by
    calc
      _ = h i * (A *ᵥ h) i := by
        simp only [W, mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = 0 := by rw [hz]; simp
  have hrowSq : ∑ i, ∑ j, W i j * (a i)^2 = 0 := by
    simp only [← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero]
  have hcolSq : ∑ i, ∑ j, W i j * (a j)^2 = 0 := by
    rw [Finset.sum_comm]
    convert hrowSq using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [W]
    rw [hs.apply i j]
    ring
  have cross : ∑ i, ∑ j, W i j * a i * a j = star x ⬝ᵥ A *ᵥ x := by
    simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [W, a]
    field_simp [(hp i).ne', (hp j).ne']
  have hsign : 0 ≤ ∑ i, ∑ j, -(W i j) * (a i-a j)^2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · exact mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) (hp i).le) (hp j).le)) (sq_nonneg _)
  have hexp (i j : ι) : -(W i j) * (a i-a j)^2 =
      2*(W i j*a i*a j) - W i j*(a i)^2 - W i j*(a j)^2 := by ring
  simp only [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hrowSq, hcolSq, sub_zero, cross] at hsign
  linarith only [hsign]

theorem posSemidef_of_connected_nonnegative_null {A : Matrix ι ι ℝ} (hs : A.IsSymm)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hc : (negativeEntryGraph A hs).Connected) {h : ι → ℝ}
    (hn : ∀ i, 0 ≤ h i) (hne : h ≠ 0) (hz : A *ᵥ h = 0) : A.PosSemidef := by
  apply posSemidef_of_positive_null hs hoff (h := h) _ hz
  intro i
  apply lt_of_le_of_ne (hn i)
  intro hi
  apply hne
  funext j
  obtain ⟨p⟩ := hc.preconnected i j
  have prop {a b : ι} (w : (negativeEntryGraph A hs).Walk a b) : h a = 0 → h b = 0 := by
    induction w with
    | nil => exact id
    | cons edge tail ih =>
      exact fun ha => ih (nonnegative_kernel_zero_of_negative_entry hoff hz hn ha edge.2)
  exact prop p hi.symm

/-- A certified earlier neighbour for each noninitial vertex connects the block. -/
theorem negativeEntryGraph_connected_of_parents {k : ℕ} {A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ}
    (hs : A.IsSymm) (parent : Fin k → Fin (k+1))
    (hlt : ∀ i, parent i < i.succ) (hedge : ∀ i, A (parent i) i.succ < 0) :
    (negativeEntryGraph A hs).Connected := by
  let G := negativeEntryGraph A hs
  have root (i : Fin (k+1)) : G.Reachable 0 i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      cases i using Fin.cases with
      | zero => exact SimpleGraph.Reachable.rfl
      | succ j =>
        exact (ih (parent j) (hlt j)).trans
          (SimpleGraph.Adj.reachable (G := G) ⟨(hlt j).ne, hedge j⟩)
  exact ⟨fun i j => (root i).symm.trans (root j)⟩

/-- Switch the signs of the selected coordinates of a principal submatrix. -/
@[expose] def signedPrincipal {κ : Type*} (M : Matrix ι ι ℝ) (e : κ → ι)
    (s : κ → ℝ) : Matrix κ κ ℝ := fun i j => s i * M (e i) (e j) * s j

omit [Fintype ι] in
theorem signedPrincipal_isSymm {κ : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (e : κ → ι) (s : κ → ℝ) : (signedPrincipal M e s).IsSymm := by
  ext i j
  change s j * M (e j) (e i) * s i = s i * M (e i) (e j) * s j
  rw [hM.apply (e i) (e j)]
  ring

theorem signedPrincipal_mulVec_null {κ : Type*} [Fintype κ] {M : Matrix ι ι ℝ}
    (e : κ ↪ ι) (s : κ → ℝ) (hs : ∀ i, s i * s i = 1)
    {v : ι → ℝ} (hv : M *ᵥ v = 0) (hsupp : ∀ j, j ∉ Set.range e → v j = 0) :
    signedPrincipal M e s *ᵥ (fun j => s j * v (e j)) = 0 := by
  classical
  funext i
  change (∑ j, (s i * M (e i) (e j) * s j) * (s j * v (e j))) = 0
  have reindex : (∑ j, M (e i) (e j) * v (e j)) = (M *ᵥ v) (e i) := by
    change _ = ∑ j, M (e i) j * v j
    rw [← Finset.sum_map (Finset.univ : Finset κ) e (fun j => M (e i) j * v j)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    rw [hsupp j (by simpa using hj), mul_zero]
  have hzero : (M *ᵥ v) (e i) = 0 := congrFun hv (e i)
  rw [← mul_zero (s i), ← hzero]
  rw [← reindex, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = s i * (M (e i) (e j) * ((s j * s j) * v (e j))) := by ring
    _ = _ := by rw [hs, one_mul]

/-- Ground at coordinate zero of the signed block. The other coordinates
give a positive principal block complementary to the known kernel. -/
theorem stress_posSemidef_of_grounded_block {k : ℕ} (M : Matrix ι ι ℝ) (hM : M.IsSymm)
    (U : Submodule ℝ (ι → ℝ)) (hU : U ≤ LinearMap.ker M.mulVecLin)
    (e : Fin (k+1) ↪ ι) (s : Fin (k+1) → ℝ) (hs : ∀ i, s i * s i = 1)
    (hoff : ∀ i j, i ≠ j → signedPrincipal M e s i j ≤ 0)
    (hc : (negativeEntryGraph _ (signedPrincipal_isSymm hM e s)).Connected)
    {h : Fin (k+1) → ℝ} (hn : ∀ i, 0 ≤ h i) (hne : h ≠ 0)
    (hz : signedPrincipal M e s *ᵥ h = 0)
    (hdim : Fintype.card ι ≤ Module.finrank ℝ U + k) :
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = U := by
  let A := signedPrincipal M e s
  have hA : A.PosSemidef := posSemidef_of_connected_nonnegative_null
    (signedPrincipal_isSymm hM e s) hoff hc hn hne hz
  let f : Fin k ↪ ι := ⟨fun i => e i.succ, e.injective.comp (Fin.succ_injective _)⟩
  apply stress_posSemidef_and_ker_eq_of_posDef_submatrix M hM U hU f _ (by simpa using hdim)
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hM.submatrix _), ?_⟩
  intro v hv
  let w : Fin (k+1) → ℝ := Fin.cons 0 (fun j => s j.succ * v j)
  have hpos : 0 < star w ⬝ᵥ A *ᵥ w := by
    apply lt_of_le_of_ne (hA.dotProduct_mulVec_nonneg w)
    intro he
    have heq := kernel_eq_zero_of_coordinate_eq_zero hA hoff hc
      (hA.dotProduct_mulVec_zero_iff.mp he.symm) (i := 0) (by simp [w])
    apply hv
    funext j
    have hsj : s j.succ ≠ 0 := by intro h0; simpa [h0] using hs j.succ
    exact (mul_eq_zero.mp (show s j.succ * v j = 0 by
      simpa [w] using congrFun heq j.succ)).resolve_left hsj
  have heq : star w ⬝ᵥ A *ᵥ w = star v ⬝ᵥ (M.submatrix f f) *ᵥ v := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_succ, w, Fin.cons_zero,
      Fin.cons_succ, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, Finset.mul_sum, A, signedPrincipal, submatrix_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (s i.succ * v i) * (s i.succ * M (e i.succ) (e j.succ) * s j.succ * (s j.succ * v j)) = _
    calc
      _ = (s i.succ*s i.succ)*(s j.succ*s j.succ)*(v i*(M (e i.succ) (e j.succ)*v j)) := by ring
      _ = _ := by rw [hs, hs, one_mul, one_mul]; rfl
  rwa [← heq]

end LinePackings
