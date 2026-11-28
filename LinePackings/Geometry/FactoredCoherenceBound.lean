module

public import LinePackings.Arithmetic.LegendreBounds
import Mathlib.Tactic.Linarith

/-! # The factored LP polynomials for twelve lines and for saturation -/

@[expose] public section

namespace LinePackings

/-- A linear factor in the squared inner product, two double roots, and a positive quartic. -/
noncomputable def factoredBoundPolynomial (T r₁ r₂ a b t : ℝ) : ℝ :=
  (t^2-T)*(t^2-r₁)^2*(t^2-r₂)^2*(t^4-a*t^2+b)

theorem factoredBoundPolynomial_nonpos {T r₁ r₂ a b t : ℝ}
    (ht : t^2 ≤ T) (hab : a^2 ≤ 4*b) : factoredBoundPolynomial T r₁ r₂ a b t ≤ 0 := by
  have hq : 0 ≤ t^4-a*t^2+b := by nlinarith only [sq_nonneg (t^2-a/2),hab]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sq_nonneg _)) (sq_nonneg _)) hq

end LinePackings
