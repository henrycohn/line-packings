module

public import LinePackings.Arithmetic.Legendre.AdditionCertificate

/-!
# Weighted positivity of the degree-10 Legendre kernel

The common coefficient checker constructs the derivative table, clears
denominators, and verifies the addition identity by integer normalization.
Every identity is proved in Lean.
-/

@[expose] public section

namespace LinePackings

set_option maxRecDepth 32000 in
private theorem checked : LegendreCertificate.check 10 = true := by decide +kernel

theorem sum_weighted_legendre_10_nonneg {ι : Type*} [Fintype ι]
    (X : ι → Space 3) (hX : ∀ i, ‖X i‖ = 1) (b : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, b i*b j*legendreValue 10 (inner ℝ (X i) (X j)) :=
  LegendreCertificate.weighted_nonneg_of_check 10 checked X hX b

end LinePackings
