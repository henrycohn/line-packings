module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Basic.Real.Basic

/-! # Factoring a stress through a principal block

On the complementary labels the position columns form an invertible square
matrix. Equilibrium then determines every omitted column of the stress
from the retained columns. Symmetry gives the same formula for rows.
-/

public section
namespace LinePackings.Certificates.Schur
open Matrix

theorem submatrix_factor_of_complement {ι κ ρ η : Type*}
    [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq η] (M : Matrix ι ι ℝ) (X : Matrix ι η ℝ)
    (hs : M.IsSymm) (harm : M * X = 0) (t : κ → ι) (c : η → ι)
    (hcover : Function.Bijective (Sum.elim t c)) (hc : (X.submatrix c id).det ≠ 0) (r : ρ → ι) :
    ∃ W : Matrix κ ρ ℝ, M.submatrix r r = Wᵀ * M.submatrix t t * W := by
  classical
  let e := Equiv.ofBijective (Sum.elim t c) hcover
  let L := -(X.submatrix t id * (X.submatrix c id)⁻¹)
  let W : Matrix κ ρ ℝ := fun i j => Sum.elim ((1 : Matrix κ κ ℝ) i) (L i) (e.symm (r j))
  have omitted : M.submatrix id c = M.submatrix id t * L := by
    have h : M.submatrix id t * X.submatrix t id + M.submatrix id c * X.submatrix c id = 0 := by
      ext i j
      have hz : (∑ v, M i v * X v j) = 0 := congrFun (congrFun harm i) j
      simpa only [Matrix.add_apply, Matrix.mul_apply, submatrix_apply, Matrix.zero_apply, id_eq,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using
        (hcover.sum_comp (fun v => M i v * X v j)).trans hz
    have hmul := congrArg (fun A => A * (X.submatrix c id)⁻¹) (eq_neg_of_add_eq_zero_right h)
    simpa only [L, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc),
      Matrix.mul_one] using hmul
  have factor (i : ι) (j : ρ) : M i (r j) = ∑ v, M i (t v) * W v j := by
    cases he : e.symm (r j) with
    | inl v =>
      have hv : t v = r j := (congrArg e he.symm).trans (e.apply_symm_apply _)
      simp [W, he, Matrix.one_apply, mul_ite, hv]
    | inr v =>
      have hv : c v = r j := (congrArg e he.symm).trans (e.apply_symm_apply _)
      simpa only [W, he, Sum.elim_inr, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, hv] using
        congrArg (fun A : Matrix ι η ℝ => A i v) omitted
  have hr : M.submatrix r r = M.submatrix r t * W := Matrix.ext (fun i j => factor (r i) j)
  have ht : M.submatrix t r = M.submatrix t t * W := Matrix.ext (fun i j => factor (t i) j)
  have transpose_factor : M.submatrix r t = Wᵀ * M.submatrix t t := by
    have h := congrArg Matrix.transpose ht
    simpa only [Matrix.transpose_submatrix, Matrix.transpose_mul, hs.eq] using h
  exact ⟨W, hr.trans (by rw [transpose_factor])⟩

theorem det_pos_of_complement {ι κ η : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] (M : Matrix ι ι ℝ) (X : Matrix ι η ℝ)
    (hs : M.IsSymm) (harm : M * X = 0) (t : κ → ι) (c : η → ι)
    (hcover : Function.Bijective (Sum.elim t c)) (hc : (X.submatrix c id).det ≠ 0) (r : κ → ι)
    (hr : 0 < (M.submatrix r r).det) : 0 < (M.submatrix t t).det := by
  obtain ⟨W, hW⟩ := submatrix_factor_of_complement M X hs harm t c hcover hc r
  rw [hW, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    mul_right_comm, ← sq] at hr
  exact pos_of_mul_pos_right hr (sq_nonneg _)

end LinePackings.Certificates.Schur
