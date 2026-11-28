module

public import LinePackings.Arithmetic.Legendre.Kernel0
public import LinePackings.Arithmetic.Legendre.Kernel2
public import LinePackings.Arithmetic.Legendre.Kernel4
public import LinePackings.Arithmetic.Legendre.Kernel6
public import LinePackings.Arithmetic.Legendre.Kernel8
public import LinePackings.Arithmetic.Legendre.Kernel10
public import LinePackings.Arithmetic.Legendre.Kernel12
public import LinePackings.Arithmetic.Legendre.Kernel14
import Mathlib.Tactic.FinCases

/-! # The eight positive Legendre kernels used by the exact packing bounds -/

public section

namespace LinePackings

theorem sum_weighted_legendre_even_nonneg {ι : Type*} [Fintype ι]
    (m : Fin 8) (X : ι → Space 3) (hX : ∀ i, ‖X i‖ = 1) (b : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, b i*b j*legendreValue (2*m.val) (inner ℝ (X i) (X j)) := by
  fin_cases m
  · exact sum_weighted_legendre_0_nonneg X hX b
  · exact sum_weighted_legendre_2_nonneg X hX b
  · exact sum_weighted_legendre_4_nonneg X hX b
  · exact sum_weighted_legendre_6_nonneg X hX b
  · exact sum_weighted_legendre_8_nonneg X hX b
  · exact sum_weighted_legendre_10_nonneg X hX b
  · exact sum_weighted_legendre_12_nonneg X hX b
  · exact sum_weighted_legendre_14_nonneg X hX b

theorem sum_legendre_even_nonneg {ι : Type*} [Fintype ι]
    (m : Fin 8) (X : ι → Space 3) (hX : ∀ i, ‖X i‖ = 1) :
    0 ≤ ∑ i, ∑ j, legendreValue (2*m.val) (inner ℝ (X i) (X j)) := by
  simpa only [one_mul] using sum_weighted_legendre_even_nonneg m X hX (fun _ => 1)

end LinePackings
