module

public import LinePackings.Arithmetic.LegendreKernels
import LinePackings.Arithmetic.LegendreValues
import LinePackings.Arithmetic.PowerValues
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted positivity of the degree-0 Legendre kernel

The complete scalar addition identity is checked by `ring`.
Its nonnegative rational weights multiply genuine complex Gram kernels.
Every identity is proved in Lean.
-/

@[expose] public section

namespace LinePackings

private noncomputable def factors : Fin 1 → ℝ → ℝ :=
  ![(fun x => (1)*x^0)]

private noncomputable def weights : Fin 1 → ℝ :=
  ![1]

private theorem weights_nonneg : ∀ m, 0 ≤ weights m := by
  intro m
  fin_cases m
  norm_num [weights]

private theorem addition (a b s : ℝ) : legendreValue 0 (s+a*b) =
    ∑ m : Fin 1, weights m*factors m a*factors m b*
      realPowerPolynomial m.val s ((1-a^2)*(1-b^2)) := by
  simp [legendreValue_zero, weights, factors, realPowerPolynomial_zero]

theorem sum_weighted_legendre_0_nonneg {ι : Type*} [Fintype ι]
    (X : ι → Space 3) (hX : ∀ i, ‖X i‖ = 1) (b : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, b i*b j*legendreValue 0 (inner ℝ (X i) (X j)) :=
  sum_weighted_legendre_nonneg_of_addition factors weights weights_nonneg addition X hX b

end LinePackings
