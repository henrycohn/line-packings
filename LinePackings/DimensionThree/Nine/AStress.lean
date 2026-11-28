module

public import LinePackings.DimensionThree.Nine.AStressData
public import LinePackings.DimensionThree.Nine.Forms
public import LinePackings.Optimality.VariableStress
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Actual positive vector equilibrium for nine-line form A
All source premises are supplied by proved data. -/

public section

namespace LinePackings.NineAStress

open PolynomialCertificate

private theorem value_ite (b : Prop) [Decidable b] (p : List ℚ) (c : ℝ) :
    value (if b then p else []) c = if b then value p c else 0 := by
  split_ifs <;> simp only [value_nil]

theorem sign_eq (e : Fin 19) : sign e = 1 ∨ sign e = -1 := by
  fin_cases e <;> norm_num [sign, edgeSign]

theorem endpoints_ne (e : Fin 19) : edgeLeft e ≠ edgeRight e := by
  fin_cases e <;> decide +kernel

theorem contact (c : ℝ) (e : Fin 19) :
    sign e*nineGram false c (edgeLeft e) (edgeRight e) = c := by
  fin_cases e <;> simp [sign, edgeSign, edgeLeft, edgeRight, nineGram, gram9a]

theorem weight_pos {c : ℝ} (hc : IsRoot9 c) (e : Fin 19) : 0 < weight c e := by
  have hb := value_mem_interval (weightCoefficients e)
    (669362319281/1000000000000) (334681159641/500000000000) c
    (by norm_num)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [(root9_narrow hc).1])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [(root9_narrow hc).2])
  exact lt_of_lt_of_le (by exact_mod_cast weight_interval_positive e) hb.1

theorem value_degreeCoefficients (c : ℝ) (i : Fin 9) :
    value (degreeCoefficients i) c = stressDegree edgeLeft edgeRight (weight c) i := by
  rw [degreeCoefficients, value_sumCoefficients]
  unfold stressDegree
  apply Finset.sum_congr rfl
  intro e he
  simp only [value_add, value_ite]
  split_ifs <;> simp only [weight, zero_add, add_zero, mul_zero, mul_one, mul_add]

theorem value_equilibriumResidual (c : ℝ) (i j : Fin 9) :
    value (equilibriumResidual i j) c =
      (∑ e, (weight c e*sign e)*
        ((if i = edgeLeft e then nineGram false c (edgeRight e) j else 0)+
         (if i = edgeRight e then nineGram false c (edgeLeft e) j else 0))) -
      c*stressDegree edgeLeft edgeRight (weight c) i*nineGram false c i j := by
  simp only [equilibriumResidual, value_add, value_sumCoefficients, value_mul, value_neg,
    value_variable, value_singleton, value_degreeCoefficients, value_ite,
    ← nineGram_eq_value false c, weight, sign, Rat.cast_intCast, sub_eq_add_neg, mul_assoc]

theorem gram_equilibrium {c : ℝ} (hc : IsRoot9 c) (i j : Fin 9) :
    (∑ e, (weight c e*sign e)*
      ((if i = edgeLeft e then nineGram false c (edgeRight e) j else 0)+
       (if i = edgeRight e then nineGram false c (edgeLeft e) j else 0))) =
      c*stressDegree edgeLeft edgeRight (weight c) i*nineGram false c i j := by
  have hp : value minimalPolynomial c = 0 := by
    have h : value minimalPolynomial c = polynomial9 c := by
      norm_num [minimalPolynomial, value_cons, polynomial9]
      ring
    exact h.trans hc.2.2
  have h := value_eq_zero_of_certificate (equilibriumResidual i j) minimalPolynomial
    (equilibriumQuotients i j) c (equilibrium_certificate i j) hp
  rw [value_equilibriumResidual c] at h
  exact sub_eq_zero.mp h

theorem equilibrium {c : ℝ} (hc : IsRoot9 c) (P : Configuration 3 9)
    (hP : gram P = nineGram false c) :
    ∀ i, stressNeighbor P edgeLeft edgeRight sign (weight c) i =
      (c*stressDegree edgeLeft edgeRight (weight c) i) • P i := by
  apply stress_equilibrium_of_inner
  intro i j
  have hinner (a b : Fin 9) : inner ℝ (P a) (P b) = nineGram false c a b :=
    congrArg (fun G => G a b) hP
  simpa only [hinner] using gram_equilibrium hc i j

theorem exists_stressed_nineLines {c : ℝ} (hc : IsRoot9 c) :
    ∃ P : Configuration 3 9, IsLinePacking P ∧ gram P = nineGram false c ∧ coherence P = c ∧
      (∀ e, 0 < weight c e) ∧
      (∀ e, sign e*inner ℝ (P (edgeLeft e)) (P (edgeRight e)) = c) ∧
      (∀ i, stressNeighbor P edgeLeft edgeRight sign (weight c) i =
        (c*stressDegree edgeLeft edgeRight (weight c) i) • P i) := by
  obtain ⟨P, hP, hg, hcP⟩ := exists_nineLines false hc
  refine ⟨P, hP, hg, hcP, weight_pos hc, ?_, equilibrium hc P hg⟩
  intro e
  have hinner : inner ℝ (P (edgeLeft e)) (P (edgeRight e)) =
      nineGram false c (edgeLeft e) (edgeRight e) := congrArg (fun G => G (edgeLeft e) (edgeRight e)) hg
  rw [hinner]
  exact contact c e

end LinePackings.NineAStress
