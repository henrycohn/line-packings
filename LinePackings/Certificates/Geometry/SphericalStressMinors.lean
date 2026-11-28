module

public import LinePackings.Geometry.Gram.SchurPivot
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Signed complementary minors of a stress with three position columns

The equilibrium equations permit exchanging three columns of a maximal
minor. The determinant of the positions on each exchanged triple supplies
the sign, with the minus sign coming from the three columns.
-/

public section
namespace LinePackings.Certificates.Schur
open Matrix

private theorem submatrix_sum_elim {ι κ ν τ μ : Type*} (M : Matrix ι ι ℝ)
    (u : κ → ι) (v : ν → ι) (a : τ → ι) (b : μ → ι) :
    M.submatrix (Sum.elim u v) (Sum.elim a b) = fromBlocks
      (M.submatrix u a) (M.submatrix u b) (M.submatrix v a) (M.submatrix v b) := by
  ext i j
  cases i <;> cases j <;> rfl

private theorem harmonic_rows {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℝ) (X : Matrix ι (Fin 3) ℝ) (k : κ → ι) (a b : Fin 3 → ι)
    (hcover : Function.Bijective (Sum.elim k (Sum.elim a b))) (harm : M * X = 0) (u : τ → ι) :
    M.submatrix u k * X.submatrix k id + M.submatrix u a * X.submatrix a id =
      -(M.submatrix u b * X.submatrix b id) := by
  ext i j
  apply eq_neg_of_add_eq_zero_left
  have hz : (∑ l, M (u i) l * X l j) = 0 := congrFun (congrFun harm (u i)) j
  simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, add_assoc] using (hcover.sum_comp (fun l => M (u i) l * X l j)).trans hz

theorem det_disjoint_mixed {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℝ) (X : Matrix ι (Fin 3) ℝ) (k : κ → ι) (a b : Fin 3 → ι)
    (hcover : Function.Bijective (Sum.elim k (Sum.elim a b))) (harm : M * X = 0) :
    (M.submatrix (Sum.elim k a) (Sum.elim k a)).det * (X.submatrix a id).det =
      -(M.submatrix (Sum.elim k a) (Sum.elim k b)).det * (X.submatrix b id).det := by
  let R := Sum.elim k a
  let C := Sum.elim k b
  have h : (M.submatrix R R) * fromBlocks 1 (X.submatrix k id) 0 (X.submatrix a id) =
      (M.submatrix R C) * fromBlocks 1 0 0 (-(X.submatrix b id)) := by
    simp only [R, C, submatrix_sum_elim, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
      zero_add, add_zero, Matrix.mul_neg, harmonic_rows M X k a b hcover harm k,
      harmonic_rows M X k a b hcover harm a]
  have hdet := congrArg Matrix.det h
  simpa only [R, C, Matrix.det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, Matrix.det_neg,
    Fintype.card_fin, show (-1 : ℝ)^3 = -1 by norm_num, neg_one_mul, mul_neg, neg_mul] using hdet

/-- Bordering a positive definite principal block by one row and column is
positive definite as soon as the full determinant is positive. -/
theorem posDef_border {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) ℝ} (hs : M.IsSymm)
    (ha : M.toBlocks₁₁.PosDef) (hd : 0 < M.det) : M.PosDef := by
  let A := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let D := M.toBlocks₂₂
  have hBA : M.toBlocks₂₁ = Bᴴ := by
    ext i j
    simpa only [B, conjTranspose_apply, star_trivial, toBlocks₂₁, toBlocks₁₂, of_apply] using
      hs.apply (Sum.inl j) (Sum.inr i)
  have hblock : fromBlocks A B Bᴴ D = M := by rw [← hBA]; exact fromBlocks_toBlocks M
  let : Invertible A := ha.isUnit.invertible
  let Z := D - Bᴴ * A⁻¹ * B
  have hz : 0 < Z 0 0 := by
    rw [← hblock, det_fromBlocks₁₁, invOf_eq_nonsing_inv, Matrix.det_fin_one] at hd
    exact pos_of_mul_pos_right hd ha.det_pos.le
  have he : Z = diagonal (fun _ => Z 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [diagonal]
  have hps : M.PosSemidef := by
    rw [← hblock]
    apply (Matrix.PosDef.fromBlocks₁₁ B D ha).mpr
    change Z.PosSemidef
    rw [he]
    exact Matrix.posSemidef_diagonal_iff.mpr (fun _ => hz.le)
  exact hps.posDef_iff_det_ne_zero.mpr hd.ne'

end LinePackings.Certificates.Schur
