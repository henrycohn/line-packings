module

public import LinePackings.Geometry.FactoredCoherenceBound
import LinePackings.Arithmetic.LegendreValues
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The universal twelve-line coherence bound

The literal degree-fourteen polynomial is nonpositive on the full interval
`|t| ≤ 181/250`. Its exact even Legendre expansion has positive coefficients
and diagonal ratio strictly below twelve. All kernel, coefficient, interval,
and diagonal premises are proved here or supplied by the finite kernel proofs.
-/

@[expose] public section

namespace LinePackings

noncomputable def twelveBoundPolynomial (t : ℝ) : ℝ :=
  factoredBoundPolynomial ((181/250)^2) (23/1250) (731/5000) (20129/10000) (10798/10000) t

private noncomputable def coefficients : Fin 8 → ℝ := ![
  82222550585911486847869/43989257812500000000000000,
  14399052150904674753383311/1869543457031250000000000000,
  15845369008126763032287/1973406982421875000000000,
  783461374632661069/218592773437500000000,
  6519474323/5492373046875000,
  13535052/10374482421875,
  31109824/40743421875,
  2048/5014575]

private theorem expansion (t : ℝ) : twelveBoundPolynomial t =
    ∑ m : Fin 8, coefficients m*legendreValue (2*m.val) t := by
  simp only [coefficients, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Nat.reduceMul,
    add_zero, legendreValue_zero, legendreValue_2, legendreValue_4, legendreValue_6,
    legendreValue_8, legendreValue_10, legendreValue_12, legendreValue_14]
  unfold twelveBoundPolynomial factoredBoundPolynomial
  ring

theorem twelveBoundPolynomial_nonpos {t : ℝ} (ht : |t| ≤ 181/250) :
    twelveBoundPolynomial t ≤ 0 := by
  have ht2 : t^2 ≤ (181/250:ℝ)^2 := by
    have h := (sq_le_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ) ≤ 181/250)).mpr ht
    simpa only [sq_abs] using h
  exact factoredBoundPolynomial_nonpos ht2 (by norm_num)

theorem twelve_coherence_gt_181_div_250 (X : Configuration 3 12)
    (hX : ∀ i, ‖X i‖ = 1) : 181/250 < coherence X := by
  have hc : ∀ m, 0 ≤ coefficients m := by
    intro m
    fin_cases m <;> norm_num [coefficients]
  exact coherence_gt_of_legendre_bound (by norm_num) X hX coefficients
    hc (by norm_num [coefficients]) twelveBoundPolynomial expansion (181/250)
    (fun _ ht => twelveBoundPolynomial_nonpos ht)
    (by norm_num [twelveBoundPolynomial, factoredBoundPolynomial, coefficients])

theorem twelve_coherence_sq_gt_half (X : Configuration 3 12)
    (hX : ∀ i, ‖X i‖ = 1) : (1:ℝ)/2 < (coherence X)^2 := by
  have h := twelve_coherence_gt_181_div_250 X hX
  have hs := sq_nonneg (coherence X-181/250)
  nlinarith only [h, hs]

end LinePackings
