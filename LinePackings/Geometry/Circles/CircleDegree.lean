module

public import LinePackings.Geometry.Circles.CircleKernels
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quartic certificate excluding six separated circle points

The polynomial `(t+1)(t+1/2)^2(t-s)` has positive Chebyshev coefficients
for `s < 1/2`, is nonpositive on `[-1,s]`, and has diagonal value less than
six times its constant Chebyshev coefficient. The actual positive kernels
from complex powers give the six-point contradiction.
-/

@[expose] public section

namespace LinePackings

open Polynomial Polynomial.Chebyshev

noncomputable def circleDegreePolynomial (s t : ℝ) : ℝ :=
  (t+1)*(t+1/2)^2*(t-s)

noncomputable def circleDegreeCoefficients (s : ℝ) : Fin 5 → ℝ :=
  ![(4-5*s)/4, (7-8*s)/4, (9-8*s)/8, (2-s)/4, 1/8]

private theorem chebyshev_three_eval (t : ℝ) : (T ℝ 3).eval t = 4*t^3-3*t := by
  have h := T_add_two ℝ 1
  norm_num only at h
  rw [h]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, T_two, T_one, Polynomial.eval_pow, Polynomial.eval_one]
  ring

private theorem chebyshev_four_eval (t : ℝ) : (T ℝ 4).eval t = 8*t^4-8*t^2+1 := by
  have h := T_add_two ℝ 2
  norm_num only at h
  rw [h]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, chebyshev_three_eval, T_two, Polynomial.eval_pow, Polynomial.eval_one]
  ring

theorem circleDegree_expansion (s t : ℝ) :
    circleDegreePolynomial s t = ∑ k : Fin 5,
      circleDegreeCoefficients s k * (T ℝ ((k : ℕ) : ℤ)).eval t := by
  norm_num [circleDegreePolynomial, circleDegreeCoefficients, Fin.sum_univ_succ,
    chebyshev_three_eval, chebyshev_four_eval, T_two]
  ring

theorem circleDegreeCoefficients_pos {s : ℝ} (hs : s < 1/2) (k : Fin 5) :
    0 < circleDegreeCoefficients s k := by
  fin_cases k <;> dsimp [circleDegreeCoefficients] <;> linarith only [hs]

theorem circleDegreePolynomial_nonpos {s t : ℝ} (hlo : -1 ≤ t) (hhi : t ≤ s) :
    circleDegreePolynomial s t ≤ 0 := by
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by linarith only [hlo]) (sq_nonneg _)) (sub_nonpos.mpr hhi)

theorem circleDegree_diagonal_gap {s : ℝ} (hs : s < 1/2) :
    circleDegreePolynomial s 1 < 6*circleDegreeCoefficients s 0 := by
  dsimp [circleDegreePolynomial, circleDegreeCoefficients]
  linarith only [hs]

theorem circleDegree_sum_lower (z : Fin 6 → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {s : ℝ} (hs : s < 1/2) :
    36*circleDegreeCoefficients s 0 ≤
      ∑ i, ∑ j, circleDegreePolynomial s (inner ℝ (z i) (z j)) := by
  have hsum : (∑ i, ∑ j, circleDegreePolynomial s (inner ℝ (z i) (z j))) =
      ∑ k : Fin 5, circleDegreeCoefficients s k *
        ∑ i, ∑ j, (T ℝ ((k : ℕ) : ℤ)).eval (inner ℝ (z i) (z j)) := by
    simp_rw [circleDegree_expansion,
      Finset.sum_comm (s := (Finset.univ : Finset (Fin 6)))
        (t := (Finset.univ : Finset (Fin 5)))]
    simp only [Finset.mul_sum]
  have hnonneg (k : Fin 5) : 0 ≤ circleDegreeCoefficients s k *
      ∑ i, ∑ j, (T ℝ ((k : ℕ) : ℤ)).eval (inner ℝ (z i) (z j)) :=
    mul_nonneg (circleDegreeCoefficients_pos hs k).le
      (sum_chebyshev_inner_complex_nonneg z hz k)
  have hsingle := Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ (0 : Fin 5))
  rw [hsum]
  norm_num only [Fin.val_zero, Nat.cast_zero, T_zero, Polynomial.eval_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsingle
  simpa only [mul_comm] using hsingle

/-- All polynomial and kernel premises are discharged for the actual six unit points. -/
theorem not_six_separated_unit_complex (z : Fin 6 → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {s : ℝ} (hs : s < 1/2)
    (hsep : ∀ i j, i ≠ j → inner ℝ (z i) (z j) ≤ s) : False := by
  have hlower := circleDegree_sum_lower z hz hs
  have hentry (i j : Fin 6) :
      circleDegreePolynomial s (inner ℝ (z i) (z j)) ≤
        if i = j then circleDegreePolynomial s 1 else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true, real_inner_self_eq_norm_sq, hz, one_pow, le_refl]
    · rw [ite_eq_right hij]
      exact circleDegreePolynomial_nonpos
        (neg_one_le_real_inner_of_norm_eq_one (hz i) (hz j)) (hsep i j hij)
  have hupper : (∑ i, ∑ j, circleDegreePolynomial s (inner ℝ (z i) (z j))) ≤
      6*circleDegreePolynomial s 1 := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 6))) =>
      Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 6))) => hentry i j))
    simpa using h
  have hgap := circleDegree_diagonal_gap hs
  linarith only [hlower, hupper, hgap]

end LinePackings
