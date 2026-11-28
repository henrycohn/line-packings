module

public import LinePackings.DimensionThree.Eight.StressData
public import LinePackings.DimensionThree.Eight.RootBounds
public import LinePackings.Optimality.VariableStress
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A positive equilibrium stress on every eight-line Gram realization

The coefficient certificates are evaluated at the actual prescribed root.
All sixty-four scalar Gram identities then give vector equilibrium on any
realization, with no seed-basis or spanning premise. This is the stress part
of isolation; an inverse bound and the frame argument are separate steps.
-/

public section

namespace LinePackings.EightStress

open PolynomialCertificate

private theorem value_ite (b : Prop) [Decidable b] (p : List ℚ) (c : ℝ) :
    value (if b then p else []) c = if b then value p c else 0 := by
  split_ifs <;> simp only [value_nil]

theorem sign_eq (e : Fin 14) : sign e = 1 ∨ sign e = -1 := by
  fin_cases e <;> norm_num [sign, edgeSign]

theorem endpoints_ne (e : Fin 14) : edgeLeft e ≠ edgeRight e := by
  fin_cases e <;> decide +kernel

theorem contact (c : ℝ) (e : Fin 14) :
    sign e*gram8 c (edgeLeft e) (edgeRight e) = c := by
  fin_cases e <;> simp [sign, edgeSign, edgeLeft, edgeRight, gram8]

theorem weight_pos {c : ℝ} (hc : IsRoot8 c) (e : Fin 14) : 0 < weight c e := by
  have hb := value_mem_interval (weightCoefficients e)
    (647588978734/1000000000000) (647588978735/1000000000000) c
    (by norm_num)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [(root8_narrow hc).1])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [(root8_narrow hc).2])
  exact lt_of_lt_of_le (by exact_mod_cast weight_interval_positive e) hb.1

theorem value_degreeCoefficients (c : ℝ) (i : Fin 8) :
    value (degreeCoefficients i) c = stressDegree edgeLeft edgeRight (weight c) i := by
  rw [degreeCoefficients, value_sumCoefficients]
  unfold stressDegree
  apply Finset.sum_congr rfl
  intro e he
  simp only [value_add, value_ite]
  split_ifs <;> simp only [weight, zero_add, add_zero, mul_zero, mul_one, mul_add]

theorem value_equilibriumResidual {c : ℝ} (hc : IsRoot8 c) (i j : Fin 8) :
    value (equilibriumResidual i j) c =
      (∑ e, (weight c e*sign e)*
        ((if i = edgeLeft e then gram8 c (edgeRight e) j else 0)+
         (if i = edgeRight e then gram8 c (edgeLeft e) j else 0))) -
      c*stressDegree edgeLeft edgeRight (weight c) i*gram8 c i j := by
  simp only [equilibriumResidual, value_add, value_sumCoefficients, value_mul, value_neg,
    value_variable, value_singleton, value_degreeCoefficients, value_ite,
    ← gram8_eq_value hc, weight, sign, Rat.cast_intCast, sub_eq_add_neg, mul_assoc]

theorem gram_equilibrium {c : ℝ} (hc : IsRoot8 c) (i j : Fin 8) :
    (∑ e, (weight c e*sign e)*
      ((if i = edgeLeft e then gram8 c (edgeRight e) j else 0)+
       (if i = edgeRight e then gram8 c (edgeLeft e) j else 0))) =
      c*stressDegree edgeLeft edgeRight (weight c) i*gram8 c i j := by
  have hp : value minimalPolynomial c = 0 := by
    have h : value minimalPolynomial c = polynomial8 c := by
      norm_num [minimalPolynomial, value_cons, polynomial8]
      ring
    exact h.trans hc.2.2
  have h := value_eq_zero_of_certificate (equilibriumResidual i j) minimalPolynomial
    (equilibriumQuotients i j) c (equilibrium_certificate i j) hp
  rw [value_equilibriumResidual hc] at h
  exact sub_eq_zero.mp h

theorem equilibrium {c : ℝ} (hc : IsRoot8 c) (P : Configuration 3 8)
    (hP : gram P = gram8 c) :
    ∀ i, stressNeighbor P edgeLeft edgeRight sign (weight c) i =
      (c*stressDegree edgeLeft edgeRight (weight c) i) • P i := by
  apply stress_equilibrium_of_inner
  intro i j
  have hinner (a b : Fin 8) : inner ℝ (P a) (P b) = gram8 c a b :=
    congrArg (fun G => G a b) hP
  simpa only [hinner] using gram_equilibrium hc i j

theorem exists_stressed_eightLines {c : ℝ} (hc : IsRoot8 c) :
    ∃ P : Configuration 3 8, IsLinePacking P ∧ gram P = gram8 c ∧ coherence P = c ∧
      (∀ e, 0 < weight c e) ∧
      (∀ e, sign e*inner ℝ (P (edgeLeft e)) (P (edgeRight e)) = c) ∧
      (∀ i, stressNeighbor P edgeLeft edgeRight sign (weight c) i =
        (c*stressDegree edgeLeft edgeRight (weight c) i) • P i) := by
  obtain ⟨P, hP, hg, hcP⟩ := exists_eightLines hc
  refine ⟨P, hP, hg, hcP, weight_pos hc, ?_, equilibrium hc P hg⟩
  intro e
  have hinner : inner ℝ (P (edgeLeft e)) (P (edgeRight e)) =
      gram8 c (edgeLeft e) (edgeRight e) := congrArg (fun G => G (edgeLeft e) (edgeRight e)) hg
  rw [hinner]
  exact contact c e

end LinePackings.EightStress
