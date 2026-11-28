module

public import LinePackings.Geometry.Gram.GroundedMatrices
public import LinePackings.Geometry.Contact.ContactStressMatrix
public import LinePackings.Optimality.StressFlexes
import Mathlib.Tactic.Linarith

/-! # Dirichlet blocks of a spherical stress

Deleting three coordinates leaves a complementary principal block. A choice
of signs makes its off-diagonal entries nonpositive. Heights obtained from
linear functionals of the packing then turn each connected component of the
block into a grounded graph Laplacian. Different components can have different
height functionals.
-/

public section

namespace LinePackings

open Matrix

/-- Add a single ground vertex. The edge from row `i` to ground has
weight `(A h) i`, so the extended matrix kills the vector `(1,h)`. -/
private def dirichletExtension {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (h : Fin k → ℝ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  let r := A *ᵥ h
  fun i j => Fin.cases (Fin.cases (r ⬝ᵥ h) (fun j => -r j) j)
    (fun i => Fin.cases (-r i) (fun j => A i j) j) i

/-- A nonnegative supersolution grounds a signed-switched principal block.
Every row either has strictly positive slack or meets an earlier row by a
strictly negative matrix entry. This allows the block to be disconnected. -/
theorem posDef_of_dirichlet_heights {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (symm : A.IsSymm) (off : ∀ i j, i ≠ j → A i j ≤ 0)
    (h : Fin k → ℝ) (height : ∀ i, 0 ≤ h i) (slack : ∀ i, 0 ≤ (A *ᵥ h) i)
    (reaches : ∀ i, 0 < (A *ᵥ h) i ∨ ∃ j < i, A j i < 0) : A.PosDef := by
  classical
  let B := dirichletExtension A h
  have symmB : B.IsSymm := by
    ext i j
    change B j i = B i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rfl
    · rfl
    · exact symm.apply _ _
  have offB (i j : Fin (k+1)) (hij : i ≠ j) : B i j ≤ 0 := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact neg_nonpos.mpr (slack j)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact neg_nonpos.mpr (slack i)
      | succ j => exact off i j (fun he => hij (congrArg Fin.succ he))
  have parent (i : Fin k) : ∃ j < i.succ, B j i.succ < 0 := by
    rcases reaches i with hi | ⟨j,hj,he⟩
    · exact ⟨0, Fin.succ_pos i, neg_lt_zero.mpr hi⟩
    · exact ⟨j.succ, Fin.succ_lt_succ_iff.mpr hj, he⟩
  choose p earlier edge using parent
  have conn := negativeEntryGraph_connected_of_parents symmB p earlier edge
  let u : Fin (k+1) → ℝ := Fin.cons 1 h
  have hu (i : Fin (k+1)) : 0 ≤ u i := Fin.cases zero_le_one (fun j => height j) i
  have hne : u ≠ 0 := fun he => one_ne_zero (congrFun he 0)
  have hz : B *ᵥ u = 0 := by
    funext i
    cases i using Fin.cases with
    | zero =>
      change (∑ j, B 0 j * u j) = 0
      rw [Fin.sum_univ_succ]
      change ((A *ᵥ h) ⬝ᵥ h) * 1 + (∑ i, -((A *ᵥ h) i) * h i) = 0
      simp only [mul_one, neg_mul, Finset.sum_neg_distrib, dotProduct, add_neg_cancel]
    | succ i =>
      change (∑ j, B i.succ j * u j) = 0
      rw [Fin.sum_univ_succ]
      change -((A *ᵥ h) i) * 1 + (A *ᵥ h) i = 0
      rw [mul_one, neg_add_cancel]
  have hB := posSemidef_of_connected_nonnegative_null symmB offB conn hu hne hz
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr symm, fun x hx => ?_⟩
  let v : Fin (k+1) → ℝ := Fin.cons 0 x
  have hpos : 0 < star v ⬝ᵥ B *ᵥ v := by
    apply lt_of_le_of_ne (hB.dotProduct_mulVec_nonneg v)
    intro he
    have hv := kernel_eq_zero_of_coordinate_eq_zero hB offB conn
      (hB.dotProduct_mulVec_zero_iff.mp he.symm) (i := 0) (by simp [v])
    exact hx (funext fun i => congrFun hv i.succ)
  simpa only [B, v, star_trivial, mulVec, dotProduct, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, zero_mul, mul_zero, zero_add, dirichletExtension,
    Fin.cases_zero, Fin.cases_succ] using hpos

/-- Ground a principal block of a matrix with known position nullspace.
The function `f i` is a harmonic height on the whole graph. Its restriction
agrees with the chosen height at the neighbors of row `i`. Boundary edges
contribute slack, and every vertex reaches an edge with positive slack. -/
theorem stress_posSemidef_of_dirichlet {ι : Type*} [Fintype ι] {k : ℕ}
    (M : Matrix ι ι ℝ) (symm : M.IsSymm) (U : Submodule ℝ (ι → ℝ))
    (kernel : U ≤ LinearMap.ker M.mulVecLin) (e : Fin k ↪ ι) (s : Fin k → ℝ)
    (signs : ∀ i, s i * s i = 1) (f : Fin k → ι → ℝ) (harm : ∀ i, f i ∈ U)
    (height : ∀ i, 0 ≤ s i * f i (e i))
    (off : ∀ i j, i ≠ j → signedPrincipal M e s i j ≤ 0)
    (overlap : ∀ i j, M (e i) (e j) ≠ 0 → f i (e j) = f j (e j))
    (bound : ∀ i b, b ∉ Set.range e → s i * M (e i) b * f i b ≤ 0)
    (parent : ∀ i, (∃ b ∉ Set.range e, s i * M (e i) b * f i b < 0) ∨
      ∃ j < i, signedPrincipal M e s j i < 0)
    (dim : Fintype.card ι ≤ Module.finrank ℝ U + k) :
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = U := by
  classical
  let A := signedPrincipal M e s
  let h i := s i * f i (e i)
  let term (i : Fin k) (b : ι) := s i * M (e i) b * f i b
  let interior := (Finset.univ : Finset (Fin k)).map e
  let boundary := Finset.univ \ interior
  have outside (b : ι) : b ∈ boundary ↔ b ∉ Set.range e := by
    simp only [boundary, interior, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_map, true_and, Set.mem_range]
  have row (i : Fin k) : (A *ᵥ h) i = -(∑ b ∈ boundary, term i b) := by
    have hz := congrFun (LinearMap.mem_ker.mp (kernel (harm i))) (e i)
    have total : ∑ b, term i b = 0 := by
      simp only [term, mul_assoc, ← Finset.mul_sum]
      change s i * ((M *ᵥ f i) (e i)) = 0
      rw [show (M *ᵥ f i) (e i) = 0 from hz, mul_zero]
    have parts := Finset.sum_sdiff (f := term i) (Finset.subset_univ interior)
    change (∑ b ∈ boundary, term i b) + (∑ b ∈ interior, term i b) = _ at parts
    rw [total] at parts
    have innerSum : (A *ᵥ h) i = ∑ b ∈ interior, term i b := by
      change (∑ j : Fin k, A i j * h j) = _
      rw [show interior = Finset.univ.map e from rfl, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (s i * M (e i) (e j) * s j) * (s j * f j (e j)) = s i * M (e i) (e j) * f i (e j)
      by_cases hm : M (e i) (e j) = 0
      · rw [hm, mul_zero, zero_mul, zero_mul, zero_mul]
      · rw [overlap i j hm, mul_assoc, ← mul_assoc (s j), signs, one_mul]
    linarith only [parts, innerSum]
  have nonpos (i : Fin k) : ∀ b ∈ boundary, term i b ≤ 0 :=
    fun b hb => bound i b ((outside b).mp hb)
  have slack i : 0 ≤ (A *ᵥ h) i := by
    rw [row]
    exact neg_nonneg.mpr (Finset.sum_nonpos (nonpos i))
  have hA : A.PosDef := by
    apply posDef_of_dirichlet_heights (signedPrincipal_isSymm symm e s) off h height slack
    intro i
    rcases parent i with ⟨b, hb, hstrict⟩ | p
    · left
      rw [row]
      exact neg_pos.mpr (Finset.sum_neg' (nonpos i) ⟨b, (outside b).mpr hb, hstrict⟩)
    · exact Or.inr p
  apply stress_posSemidef_and_ker_eq_of_posDef_submatrix M symm U kernel e _ (by simpa using dim)
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (symm.submatrix e), fun x hx => ?_⟩
  let y i := s i * x i
  have hy : y ≠ 0 := by
    intro hy
    apply hx
    funext i
    have he : s i * x i = 0 := congrFun hy i
    have hs : s i ≠ 0 := fun h0 => zero_ne_one (by simpa only [h0, zero_mul] using signs i)
    exact (mul_eq_zero.mp he).resolve_left hs
  have pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hy
  have quad : star y ⬝ᵥ A *ᵥ y = star x ⬝ᵥ (M.submatrix e e) *ᵥ x := by
    simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (s i * x i) * ((s i * M (e i) (e j) * s j) * (s j * x j)) =
      x i * (M (e i) (e j) * x j)
    calc
      _ = (s i*s i)*(s j*s j)*(x i*(M (e i) (e j)*x j)) := by ring
      _ = _ := by rw [signs,signs,one_mul,one_mul]
  rwa [← quad]

end LinePackings
