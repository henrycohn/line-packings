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
# The universal 8-line preliminary coherence bound

The kernel checks one
coefficient identity and a Bernstein subdivision in the squared inner product.
-/

@[expose] public section

namespace LinePackings

def eightBoundTerms : List (ℕ × ℚ) :=
  [(2, (190437757/50000000)), (4, (6611889/2500000)), (10, (10484181/25000000))]

noncomputable def eightBoundPolynomial (t : ℝ) : ℝ := 1 + legendreTermSum eightBoundTerms t

private def squareCoefficients : List ℚ :=
  [(-101106411/6400000000), (9417602109/6400000000), (-24078679863/640000000), (94451986629/640000000), (-229383396099/1280000000), (484253836209/6400000000)]

private theorem to_square (t : ℝ) : eightBoundPolynomial t =
    PolynomialCertificate.value squareCoefficients (t^2) := by
  simp only [eightBoundPolynomial, eightBoundTerms, legendreTermSum, squareCoefficients, legendreValue_2, legendreValue_4, legendreValue_10,
    PolynomialCertificate.value_cons, PolynomialCertificate.value_nil, mul_zero, add_zero]
  push_cast
  ring

theorem eightBoundPolynomial_nonpos {t : ℝ} (ht : |t| ≤ 121/200) : eightBoundPolynomial t ≤ 0 := by
  rw [to_square]
  apply BernsteinBounds.nonpos_of_check squareCoefficients 6
    (l := 0) (u := (121/200 : ℚ)^2) (by decide +kernel)
  · simpa only [Rat.cast_zero] using sq_nonneg t
  · have h := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 121/200)).mpr ht
    simpa only [sq_abs, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h

theorem eight_coherence_gt_121_div_200 (X : Configuration 3 8) (hX : ∀ i, ‖X i‖ = 1) :
    121/200 < coherence X :=
  coherence_gt_of_sparse_legendre (by decide) X hX eightBoundTerms (by decide +kernel)
    ⟨sum_weighted_legendre_2_nonneg X hX,
      sum_weighted_legendre_4_nonneg X hX,
      sum_weighted_legendre_10_nonneg X hX⟩ _ (fun _ ht => eightBoundPolynomial_nonpos ht)
    (by norm_num [eightBoundTerms, legendreTermSum, legendreValue_at_one])

end LinePackings
