module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The exact Gram-minor identities for the six five-line patterns -/

@[expose] public section

namespace LinePackings.Census

noncomputable section

def tetraMatrix (c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,c,c,c; c,1,-c,-c; c,-c,1,-c; c,-c,-c,1]

def fourthMatrix (c x y : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1,c,c,c,x; c,1,-c,-c,c; c,-c,1,y,c; c,-c,y,1,-c; x,c,c,-c,1]

def fifthMatrix (c x : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fourthMatrix c x c

def sixthMatrix (c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1,c,c,c,c; c,1,c,-c,-c; c,c,1,c,-c; c,-c,c,1,c; c,-c,-c,c,1]

def minor4 (G : Matrix (Fin 5) (Fin 5) ℝ) (row column : Fin 5) : ℝ :=
  (G.submatrix row.succAbove column.succAbove).det

theorem tetraMatrix_det (c : ℝ) :
    (tetraMatrix c).det = -(c+1)^3 * (3*c-1) := by
  norm_num [tetraMatrix, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_unique, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem fourthMatrix_minor_identity (c x y : ℝ) :
    4*c*(c+1)*(x-c) =
      -minor4 (fourthMatrix c x y) 4 3 + minor4 (fourthMatrix c x y) 4 2 +
      minor4 (fourthMatrix c x y) 3 1 + minor4 (fourthMatrix c x y) 3 0 +
      minor4 (fourthMatrix c x y) 2 1 + minor4 (fourthMatrix c x y) 2 0 := by
  norm_num [minor4, fourthMatrix, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_unique, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem fifthMatrix_minor_identity (c x : ℝ) :
    4*c*(c+1)*(x-c) =
      -2*minor4 (fifthMatrix c x) 4 3 + 2*minor4 (fifthMatrix c x) 4 2 +
      minor4 (fifthMatrix c x) 3 3 - minor4 (fifthMatrix c x) 2 2 := by
  norm_num [minor4, fifthMatrix, fourthMatrix, Matrix.det_succ_row_zero,
    Matrix.det_fin_three, Matrix.det_fin_two, Matrix.det_unique,
    Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem sixthMatrix_minor (c : ℝ) :
    minor4 (sixthMatrix c) 4 4 = (c-1)*(c+1)*(5*c^2-1) := by
  norm_num [minor4, sixthMatrix, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_unique, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove]
  ring

end
end LinePackings.Census
