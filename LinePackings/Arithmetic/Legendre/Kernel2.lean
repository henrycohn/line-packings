module

public import LinePackings.Arithmetic.LegendreKernels
import LinePackings.Arithmetic.LegendreValues
import LinePackings.Arithmetic.PowerValues
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted positivity of the degree-2 Legendre kernel

The complete scalar addition identity is checked by `ring`.
Its nonnegative rational weights multiply genuine complex Gram kernels.
Every identity is proved in Lean.
-/

@[expose] public section

namespace LinePackings

private noncomputable def factors : Fin 3 → ℝ → ℝ :=
  ![(fun x => ((-1/2))*x^0 + ((3/2))*x^2),
    (fun x => (3)*x^1),
    (fun x => (3)*x^0)]

private noncomputable def weights : Fin 3 → ℝ :=
  ![1, (1/3), (1/12)]

private theorem weights_nonneg : ∀ m, 0 ≤ weights m := by
  intro m
  fin_cases m <;> norm_num [weights]

private theorem addition (a b s : ℝ) : legendreValue 2 (s+a*b) =
    ∑ m : Fin 3, weights m*factors m a*factors m b*
      realPowerPolynomial m.val s ((1-a^2)*(1-b^2)) := by
  simp only [weights, factors, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, Nat.reduceAdd, add_zero,
    legendreValue_2, realPowerPolynomial_zero, realPowerPolynomial_one, realPowerPolynomial_2]
  ring

theorem sum_weighted_legendre_2_nonneg {ι : Type*} [Fintype ι]
    (X : ι → Space 3) (hX : ∀ i, ‖X i‖ = 1) (b : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, b i*b j*legendreValue 2 (inner ℝ (X i) (X j)) :=
  sum_weighted_legendre_nonneg_of_addition factors weights weights_nonneg addition X hX b

end LinePackings
