module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The three-dimensional leading-block test by completing squares -/

public section

namespace LinePackings

open Matrix

theorem posDef_three_unit_diagonal (a b c : ℝ)
    (hsecond : 0 < 1 - a^2) (hthird : 0 < 1 + 2*a*b*c - a^2 - b^2 - c^2) :
    (!![1,a,b; a,1,c; b,c,1] : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![1,a,b; a,1,c; b,c,1]
  have hsymm : B.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hformula (v : Fin 3 → ℝ) :
      star v ⬝ᵥ (B *ᵥ v) =
        (v 0 + a*v 1 + b*v 2)^2 +
        (1-a^2)*(v 1 + (c-a*b)/(1-a^2)*v 2)^2 +
        ((1+2*a*b*c-a^2-b^2-c^2)/(1-a^2))*(v 2)^2 := by
    norm_num [B, mulVec, dotProduct, Fin.sum_univ_succ]
    field_simp
    ring
  have hpsd : B.PosSemidef := .of_dotProduct_mulVec_nonneg hsymm (fun v => by
    rw [hformula]
    positivity)
  apply hpsd.posDef_iff_det_ne_zero.mpr
  have hdet : B.det = 1 + 2*a*b*c-a^2-b^2-c^2 := by
    norm_num [B, det_fin_three]
    ring
  rw [hdet]
  exact hthird.ne'

end LinePackings
