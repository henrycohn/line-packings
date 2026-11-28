module

public import LinePackings.Arithmetic.SparseLegendreBounds
public import LinePackings.Arithmetic.BernsteinBounds
import LinePackings.Arithmetic.Legendre.Kernel2
import LinePackings.Arithmetic.Legendre.Kernel4
import LinePackings.Arithmetic.Legendre.Kernel6
import LinePackings.Arithmetic.Legendre.Kernel12
import LinePackings.Arithmetic.LegendreValues
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The universal 11-line preliminary coherence bound

The kernel checks one
coefficient identity and a Bernstein subdivision in the squared inner product.
-/

@[expose] public section

namespace LinePackings

def elevenBoundTerms : List (ℕ × ℚ) :=
  [(2, (405509/100000)), (4, (502269/125000)), (6, (1630229/1000000)), (12, (66681/500000))]

noncomputable def elevenBoundPolynomial (t : ℝ) : ℝ := 1 + legendreTermSum elevenBoundTerms t

private def squareCoefficients : List ℚ :=
  [(-10237/102400000), (-162215769/256000000), (1517236077/102400000), (-14007995463/128000000), (27719358381/102400000), (-64678502889/256000000), (45078956559/512000000)]

private theorem to_square (t : ℝ) : elevenBoundPolynomial t =
    PolynomialCertificate.value squareCoefficients (t^2) := by
  simp only [elevenBoundPolynomial, elevenBoundTerms, legendreTermSum, squareCoefficients, legendreValue_2, legendreValue_4, legendreValue_6, legendreValue_12,
    PolynomialCertificate.value_cons, PolynomialCertificate.value_nil, mul_zero, add_zero]
  push_cast
  ring

theorem elevenBoundPolynomial_nonpos {t : ℝ} (ht : |t| ≤ 69/100) : elevenBoundPolynomial t ≤ 0 := by
  rw [to_square]
  apply BernsteinBounds.nonpos_of_check squareCoefficients 6
    (l := 0) (u := (69/100 : ℚ)^2) (by decide +kernel)
  · simpa only [Rat.cast_zero] using sq_nonneg t
  · have h := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 69/100)).mpr ht
    simpa only [sq_abs, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h

theorem eleven_coherence_gt_69_div_100 (X : Configuration 3 11) (hX : ∀ i, ‖X i‖ = 1) :
    69/100 < coherence X :=
  coherence_gt_of_sparse_legendre (by decide) X hX elevenBoundTerms (by decide +kernel)
    ⟨sum_weighted_legendre_2_nonneg X hX,
      sum_weighted_legendre_4_nonneg X hX,
      sum_weighted_legendre_6_nonneg X hX,
      sum_weighted_legendre_12_nonneg X hX⟩ _ (fun _ ht => elevenBoundPolynomial_nonpos ht)
    (by norm_num [elevenBoundTerms, legendreTermSum, legendreValue_at_one])

end LinePackings
