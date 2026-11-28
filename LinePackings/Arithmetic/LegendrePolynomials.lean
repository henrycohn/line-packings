module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rational Legendre polynomials used by the packing bounds

This is the literal recurrence with `P₀ = 1`, `P₁ = X`, and
`(n+2) Pₙ₊₂ = (2n+3) X Pₙ₊₁ - (n+1) Pₙ`.
The polynomials are defined on every natural degree; finite certificates
will establish positivity of the particular kernels used in the bounds.
-/

@[expose] public section

namespace LinePackings

open Polynomial

noncomputable def legendrePolynomial : ℕ → ℚ[X]
  | 0 => 1
  | 1 => X
  | n+2 => C (1 / ((n:ℚ)+2)) *
      (C (2*(n:ℚ)+3) * X * legendrePolynomial (n+1) - C ((n:ℚ)+1) * legendrePolynomial n)

theorem legendrePolynomial_zero : legendrePolynomial 0 = 1 := rfl

theorem legendrePolynomial_one : legendrePolynomial 1 = X := rfl

theorem legendrePolynomial_add_two (n : ℕ) :
    legendrePolynomial (n+2) = C (1 / ((n:ℚ)+2)) *
      (C (2*(n:ℚ)+3) * X * legendrePolynomial (n+1) - C ((n:ℚ)+1) * legendrePolynomial n) := rfl

theorem legendrePolynomial_eval_one (n : ℕ) : (legendrePolynomial n).eval 1 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [legendrePolynomial_zero, eval_one]
  | one => simp only [legendrePolynomial_one, eval_X]
  | more n hn hn1 =>
    rw [legendrePolynomial_add_two]
    simp only [eval_mul, eval_sub, eval_C, eval_X, hn, hn1, mul_one]
    have h : (n:ℚ)+2 ≠ 0 := by positivity
    field_simp
    ring

noncomputable def legendreValue (n : ℕ) (t : ℝ) : ℝ :=
  (legendrePolynomial n).eval₂ (Rat.castHom ℝ) t

theorem legendreValue_zero (t : ℝ) : legendreValue 0 t = 1 := by
  simp only [legendreValue, legendrePolynomial_zero, eval₂_one]

theorem legendreValue_one (t : ℝ) : legendreValue 1 t = t := by
  simp only [legendreValue, legendrePolynomial_one, eval₂_X]

theorem legendreValue_add_two (n : ℕ) (t : ℝ) :
    legendreValue (n+2) t = 1 / ((n:ℝ)+2) *
      ((2*(n:ℝ)+3)*t*legendreValue (n+1) t - ((n:ℝ)+1)*legendreValue n t) := by
  simp [legendreValue, legendrePolynomial_add_two]

theorem legendreValue_at_one (n : ℕ) : legendreValue n 1 = 1 := by
  simp only [legendreValue, eval₂_at_one, legendrePolynomial_eval_one, map_one]

end LinePackings
