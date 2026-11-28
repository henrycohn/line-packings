module

public import LinePackings.Certificates.Geometry.SphericalStressInertia
public import LinePackings.Certificates.Geometry.SphericalStressMinorTransfer
public import LinePackings.Certificates.Geometry.SphericalStressMinors
public import LinePackings.Geometry.Contact.ContactLinearFlexes
public import LinePackings.Geometry.SpatialDeterminant
import LinePackings.Optimality.StressKernel
import Mathlib.Tactic.FinCases

/-! # Certifying a stress by a signed mixed minor and a positive principal block -/

public section
namespace LinePackings.Certificates.Schur
open Matrix

theorem posSemidef_and_ker_eq_of_mixed {ι : Type*} [Fintype ι] {k : ℕ}
    (M : Matrix ι ι ℝ) (X : Matrix ι (Fin 3) ℝ) (hs : M.IsSymm) (harm : M * X = 0)
    (v : Fin k → ι) (a b : Fin 3 → ι) (hcover : Function.Bijective (Sum.elim v (Sum.elim a b)))
    (q : Fin (k+2) → ι) (hq : (M.submatrix q q).PosDef)
    (hsgn : 0 < -(M.submatrix (Sum.elim v a) (Sum.elim v b)).det *
      (X.submatrix b id).det * (X.submatrix a id).det)
    (U : Submodule ℝ (ι → ℝ)) (hU : U ≤ LinearMap.ker M.mulVecLin) (hdim : 3 ≤ Module.finrank ℝ U) :
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = U := by
  let r := Sum.elim v a
  have hp : Function.Bijective (Sum.elim r b) := by
    have he : Sum.elim r b = Sum.elim v (Sum.elim a b) ∘ (Equiv.sumAssoc (Fin k) (Fin 3) (Fin 3)) := by
      funext i
      rcases i with (i | i) | i <;> rfl
    rw [he]
    exact hcover.comp (Equiv.sumAssoc _ _ _).bijective
  have hinj : Function.Injective r := fun i j he =>
    Sum.inl.inj (hp.1 (show Sum.elim r b (Sum.inl i) = Sum.elim r b (Sum.inl j) from he))
  have hb : (X.submatrix b id).det ≠ 0 := by
    intro hz
    simp only [hz, mul_zero, zero_mul, lt_self_iff_false] at hsgn
  have hd : 0 < (M.submatrix r r).det := by
    rw [← det_disjoint_mixed M X v a b hcover harm, mul_assoc, ← pow_two] at hsgn
    exact pos_of_mul_pos_left hsgn (sq_nonneg _)
  obtain ⟨W, hW⟩ := submatrix_factor_of_complement M X hs harm r b hp hb q
  have hfull := posDef_of_det_pos_of_codim_one (hs.submatrix r) hd
    (by simp only [Fintype.card_sum, Fintype.card_fin]) W (hW ▸ hq)
  apply stress_posSemidef_and_ker_eq_of_posDef_submatrix M hs U hU ⟨r, hinj⟩ hfull
  have hn := Fintype.card_congr (Equiv.ofBijective _ hcover)
  simp only [Fintype.card_sum, Fintype.card_fin] at hn ⊢
  omega


private def positionRows {n : ℕ} (Y : Configuration 3 n) : Matrix (Fin n) (Fin 3) ℝ :=
  fun i j => Y i j

private theorem position_triple_det {n : ℕ} (Y : Configuration 3 n) (a : Fin 3 → Fin n) :
    ((positionRows Y).submatrix a id).det =
      tripleDet (Y (a 0)) (Y (a 1)) (Y (a 2)) := by
  rw [tripleDet_eq_det, ← Matrix.det_transpose ((positionRows Y).submatrix a id)]
  congr 1
  ext i j
  fin_cases j <;> rfl

/-- The mixed-minor certificate for the actual Euclidean position columns. -/
theorem posSemidef_and_position_ker_of_mixed {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (Y : Configuration 3 n) (hs : M.IsSymm)
    (hker : LinearMap.range (positionColumnMap Y) ≤ LinearMap.ker M.mulVecLin)
    (v : Fin k → Fin n) (a b : Fin 3 → Fin n) (hcover : Function.Bijective (Sum.elim v (Sum.elim a b)))
    (q : Fin (k+2) → Fin n) (hq : (M.submatrix q q).PosDef)
    (hsgn : 0 < -(M.submatrix (Sum.elim v a) (Sum.elim v b)).det *
      tripleDet (Y (b 0)) (Y (b 1)) (Y (b 2)) * tripleDet (Y (a 0)) (Y (a 1)) (Y (a 2))) :
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = LinearMap.range (positionColumnMap Y) := by
  let X := positionRows Y
  have harm : M * X = 0 := by
    ext i j
    have hcol : (fun t => Y t j) ∈ LinearMap.range (positionColumnMap Y) := by
      refine ⟨EuclideanSpace.single j 1, funext fun t => ?_⟩
      simp [positionColumnMap_apply, EuclideanSpace.inner_single_right]
    exact congrFun (LinearMap.mem_ker.mp (hker hcol)) i
  have hb : tripleDet (Y (b 0)) (Y (b 1)) (Y (b 2)) ≠ 0 := by
    intro h
    simp only [h, mul_zero, zero_mul, lt_self_iff_false] at hsgn
  have hvec : Y ∘ b = ![Y (b 0),Y (b 1),Y (b 2)] := by funext i; fin_cases i <;> rfl
  have hspan : Submodule.span ℝ (Set.range (Y ∘ b)) = ⊤ := by
    rw [hvec]
    exact (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr hb)).2
  refine posSemidef_and_ker_eq_of_mixed M X hs harm v a b hcover q hq ?_ _ hker ?_
  · simpa only [X, position_triple_det] using hsgn
  · rw [LinearMap.finrank_range_of_inj (positionColumnMap_injective_of_span b hspan)]
    simp only [Space, finrank_euclideanSpace, Fintype.card_fin, le_refl]

end LinePackings.Certificates.Schur
