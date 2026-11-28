module

public import LinePackings.Arithmetic.SparseLegendreBounds
public import LinePackings.Arithmetic.BernsteinBounds
import LinePackings.Arithmetic.Legendre.Kernel2
import LinePackings.Arithmetic.Legendre.Kernel4
import LinePackings.Arithmetic.Legendre.Kernel10
import LinePackings.Arithmetic.LegendreValues
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The universal 9-line preliminary coherence bound

The kernel checks one
coefficient identity and a Bernstein subdivision in the squared inner product.
-/

@[expose] public section

namespace LinePackings

def nineBoundTerms : List (ℕ × ℚ) :=
  [(2, (509877/125000)), (4, (1534439/500000)), (10, (24613/50000))]

noncomputable def nineBoundPolynomial (t : ℝ) : ℝ := 1 + legendreTermSum nineBoundTerms t

private def squareCoefficients : List ℚ :=
  [(-125707/12800000), (81475041/64000000), (-283635611/6400000), (221738517/1280000), (-538507827/2560000), (1136849857/12800000)]

private theorem to_square (t : ℝ) : nineBoundPolynomial t =
    PolynomialCertificate.value squareCoefficients (t^2) := by
  simp only [nineBoundPolynomial, nineBoundTerms, legendreTermSum, squareCoefficients, legendreValue_2, legendreValue_4, legendreValue_10,
    PolynomialCertificate.value_cons, PolynomialCertificate.value_nil, mul_zero, add_zero]
  push_cast
  ring

theorem nineBoundPolynomial_nonpos {t : ℝ} (ht : |t| ≤ 63/100) : nineBoundPolynomial t ≤ 0 := by
  rw [to_square]
  apply BernsteinBounds.nonpos_of_check squareCoefficients 6
    (l := 0) (u := (63/100 : ℚ)^2) (by decide +kernel)
  · simpa only [Rat.cast_zero] using sq_nonneg t
  · have h := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 63/100)).mpr ht
    simpa only [sq_abs, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h

theorem nine_coherence_gt_63_div_100 (X : Configuration 3 9) (hX : ∀ i, ‖X i‖ = 1) :
    63/100 < coherence X :=
  coherence_gt_of_sparse_legendre (by decide) X hX nineBoundTerms (by decide +kernel)
    ⟨sum_weighted_legendre_2_nonneg X hX,
      sum_weighted_legendre_4_nonneg X hX,
      sum_weighted_legendre_10_nonneg X hX⟩ _ (fun _ ht => nineBoundPolynomial_nonpos ht)
    (by norm_num [nineBoundTerms, legendreTermSum, legendreValue_at_one])

end LinePackings
