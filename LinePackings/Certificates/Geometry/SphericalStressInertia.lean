module

public import LinePackings.Certificates.Geometry.SphericalStressMinors
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Detecting the last positive direction

A positive restriction of codimension one leaves only one direction to test.
Extend its columns to a basis. In that basis the restriction is a principal
block, and the sign of the full determinant is invariant under congruence.
-/

public section
namespace LinePackings.Certificates.Schur
open Matrix

theorem posDef_of_det_pos_of_codim_one {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {k : ℕ}
    {M : Matrix ρ ρ ℝ} (hs : M.IsSymm) (hd : 0 < M.det) (hcard : Fintype.card ρ = k+1)
    (Y : Matrix ρ (Fin k) ℝ) (hy : (Yᵀ * M * Y).PosDef) : M.PosDef := by
  classical
  let e : (Fin k ⊕ Fin 1) ≃ ρ := Fintype.equivOfCardEq (by simp [hcard])
  let A := M.submatrix e e
  let B := Y.submatrix e id
  have hsA : A.IsSymm := hs.submatrix e
  have hA : 0 < A.det := by simpa only [A, det_submatrix_equiv_self] using hd
  have hB : (Bᵀ * A * B).PosDef := by
    simpa only [B, A, transpose_submatrix, submatrix_mul_equiv, submatrix_id_id] using hy
  have hinj : Function.Injective B.mulVec := by
    intro x y he
    apply hB.mulVec_injective
    simp only [← mulVec_mulVec, he]
  have hdim : k < Module.finrank ℝ ((Fin k ⊕ Fin 1) → ℝ) := by simp
  obtain ⟨z,hz⟩ := exists_linearIndependent_snoc_of_lt_finrank (mulVec_injective_iff.mp hinj) hdim
  let Q : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
    fun i j => Fin.snoc (α := fun _ => (Fin k ⊕ Fin 1) → ℝ) B.col z (finSumFinEquiv j) i
  have hQi : Function.Injective Q.mulVec :=
    mulVec_injective_iff.mpr (hz.comp finSumFinEquiv finSumFinEquiv.injective)
  have hQu := mulVec_injective_iff_isUnit.mp hQi
  have hQd : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQu
  have first (i : Fin k ⊕ Fin 1) (j : Fin k) : Q i (.inl j) = B i j := by
    change Fin.snoc (α := fun _ => (Fin k ⊕ Fin 1) → ℝ) B.col z j.castSucc i = B i j
    rw [Fin.snoc_castSucc]
    rfl
  let G := Qᵀ * A * Q
  have hsym : G.IsSymm := by
    change (Qᵀ * A * Q)ᵀ = _
    rw [transpose_mul, transpose_mul, transpose_transpose, hsA.eq, ← Matrix.mul_assoc]
  have hGd : 0 < G.det := by
    change 0 < (Qᵀ * A * Q).det
    rw [det_mul, det_mul, det_transpose]
    have h := mul_pos (sq_pos_of_ne_zero hQd.ne_zero) hA
    linarith only [h, show Q.det * A.det * Q.det = Q.det ^ 2 * A.det by ring]
  have hblock : G.toBlocks₁₁ = Bᵀ * A * B := by
    ext i j
    change (Qᵀ * A * Q) (.inl i) (.inl j) = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, first]
  have hG : G.PosDef := posDef_border hsym (hblock ▸ hB) hGd
  have hA' : A.PosDef := by
    have hInv : IsUnit (Q⁻¹) := isUnit_nonsing_inv_iff.mpr hQu
    have h := hG.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hInv)
    have he : (Q⁻¹)ᴴ * G * Q⁻¹ = A := by
      change (Q⁻¹)ᵀ * (Qᵀ * A * Q) * Q⁻¹ = A
      calc
        _ = (Q * Q⁻¹)ᵀ * (A * (Q * Q⁻¹)) := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = A := by rw [mul_nonsing_inv _ hQd, transpose_one, Matrix.one_mul, Matrix.mul_one]
    rwa [he] at h
  simpa only [A, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using
    hA'.submatrix e.symm.injective

end LinePackings.Certificates.Schur
