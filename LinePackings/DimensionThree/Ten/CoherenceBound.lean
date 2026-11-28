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
# The universal 10-line preliminary coherence bound

The kernel checks one
coefficient identity and a Bernstein subdivision in the squared inner product.
-/

@[expose] public section

namespace LinePackings

def tenBoundTerms : List (ℕ × ℚ) :=
  [(2, (4396873/1000000)), (4, (177819/50000)), (10, (568691/1000000))]

noncomputable def tenBoundPolynomial (t : ℝ) : ℝ := 1 + legendreTermSum tenBoundTerms t

private def squareCoefficients : List ℚ :=
  [(-1214797/256000000), (244788747/256000000), (-1309464513/25600000), (5123337219/25600000), (-12442390389/51200000), (26267268599/256000000)]

private theorem to_square (t : ℝ) : tenBoundPolynomial t =
    PolynomialCertificate.value squareCoefficients (t^2) := by
  simp only [tenBoundPolynomial, tenBoundTerms, legendreTermSum, squareCoefficients, legendreValue_2, legendreValue_4, legendreValue_10,
    PolynomialCertificate.value_cons, PolynomialCertificate.value_nil, mul_zero, add_zero]
  push_cast
  ring

theorem tenBoundPolynomial_nonpos {t : ℝ} (ht : |t| ≤ 13/20) : tenBoundPolynomial t ≤ 0 := by
  rw [to_square]
  apply BernsteinBounds.nonpos_of_check squareCoefficients 6
    (l := 0) (u := (13/20 : ℚ)^2) (by decide +kernel)
  · simpa only [Rat.cast_zero] using sq_nonneg t
  · have h := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 13/20)).mpr ht
    simpa only [sq_abs, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h

theorem ten_coherence_gt_13_div_20 (X : Configuration 3 10) (hX : ∀ i, ‖X i‖ = 1) :
    13/20 < coherence X :=
  coherence_gt_of_sparse_legendre (by decide) X hX tenBoundTerms (by decide +kernel)
    ⟨sum_weighted_legendre_2_nonneg X hX,
      sum_weighted_legendre_4_nonneg X hX,
      sum_weighted_legendre_10_nonneg X hX⟩ _ (fun _ ht => tenBoundPolynomial_nonpos ht)
    (by norm_num [tenBoundTerms, legendreTermSum, legendreValue_at_one])

end LinePackings
