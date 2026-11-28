module

public import LinePackings.DimensionThree.Eleven.StressData
public import LinePackings.DimensionThree.Eleven.Frames
public import LinePackings.Optimality.VariableStress
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A positive equilibrium stress for eleven lines

The proof uses the contact list, three positive weights, and all 121
entries of the Gram matrix.
-/

public section

namespace LinePackings.ElevenStress

open PolynomialCertificate

private theorem value_ite (b : Prop) [Decidable b] (p : List ℚ) (c : ℝ) :
    value (if b then p else []) c = if b then value p c else 0 := by
  split_ifs <;> simp only [value_nil]

theorem sign_eq (e : Fin 20) : sign e = 1 ∨ sign e = -1 := by
  fin_cases e <;> norm_num [sign, edgeSign]

theorem endpoints_ne (e : Fin 20) : edgeLeft e ≠ edgeRight e := by
  fin_cases e <;> decide +kernel

theorem contact {c : ℝ} (hc : IsRoot11 c) (e : Fin 20) :
    sign e*elevenGram c (edgeLeft e) (edgeRight e) = c := by
  rw [elevenGram_eq_value hc]
  fin_cases e <;> norm_num [sign,edgeSign,edgeLeft,edgeRight,ElevenPolynomialData.gramCoefficients,value_cons]

theorem weight_eq_three (r : ElevenRoot) (e : Fin 20) :
    weight r.val e = (![elevenPoleWeight r,elevenDiagonalWeight r,1] : Fin 3 → ℝ) (weightType e) := by
  rw [elevenPoleWeight_eq_value,elevenDiagonalWeight_eq_value]
  fin_cases e <;> norm_num [weight,weightCoefficients,weightType,ElevenPolynomialData.parameters]

theorem weight_pos {c : ℝ} (hc : IsRoot11 c) (e : Fin 20) : 0 < weight c e := by
  have hb := value_mem_interval (weightCoefficients e)
    (357217248697/500000000000) (142886899479/200000000000) c
    (by norm_num)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [(root11_narrow hc).1])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [(root11_narrow hc).2])
  exact lt_of_lt_of_le (by exact_mod_cast weight_interval_positive e) hb.1

theorem value_degreeCoefficients (c : ℝ) (i : Fin 11) :
    value (degreeCoefficients i) c = stressDegree edgeLeft edgeRight (weight c) i := by
  rw [degreeCoefficients, value_sumCoefficients]
  unfold stressDegree
  apply Finset.sum_congr rfl
  intro e he
  simp only [value_add, value_ite]
  split_ifs <;> simp only [weight, zero_add, add_zero, mul_zero, mul_one, mul_add]

theorem value_equilibriumResidual {c : ℝ} (hc : IsRoot11 c) (i j : Fin 11) :
    value (equilibriumResidual i j) c =
      (∑ e, (weight c e*sign e)*
        ((if i = edgeLeft e then elevenGram c (edgeRight e) j else 0)+
         (if i = edgeRight e then elevenGram c (edgeLeft e) j else 0))) -
      c*stressDegree edgeLeft edgeRight (weight c) i*elevenGram c i j := by
  simp only [equilibriumResidual, value_add, value_sumCoefficients, value_mul, value_neg,
    value_variable, value_singleton, value_degreeCoefficients, value_ite,
    ← elevenGram_eq_value hc, weight, sign, Rat.cast_intCast, sub_eq_add_neg, mul_assoc]

theorem gram_equilibrium {c : ℝ} (hc : IsRoot11 c) (i j : Fin 11) :
    (∑ e, (weight c e*sign e)*
      ((if i = edgeLeft e then elevenGram c (edgeRight e) j else 0)+
       (if i = edgeRight e then elevenGram c (edgeLeft e) j else 0))) =
      c*stressDegree edgeLeft edgeRight (weight c) i*elevenGram c i j := by
  have hp : value minimalPolynomial c = 0 := by
    have h : value minimalPolynomial c = polynomial11 c := by
      norm_num [minimalPolynomial, value_cons, polynomial11]
      ring
    exact h.trans hc.2.2
  have h := value_eq_zero_of_certificate (equilibriumResidual i j) minimalPolynomial
    (equilibriumQuotients i j) c (equilibrium_certificate i j) hp
  rw [value_equilibriumResidual hc] at h
  exact sub_eq_zero.mp h

theorem equilibrium {c : ℝ} (hc : IsRoot11 c) (P : Configuration 3 11)
    (hP : gram P = elevenGram c) :
    ∀ i, stressNeighbor P edgeLeft edgeRight sign (weight c) i =
      (c*stressDegree edgeLeft edgeRight (weight c) i) • P i := by
  apply stress_equilibrium_of_inner
  intro i j
  have hinner (a b : Fin 11) : inner ℝ (P a) (P b) = elevenGram c a b :=
    congrArg (fun G => G a b) hP
  simpa only [hinner] using gram_equilibrium hc i j

theorem exists_stressed_elevenLines {c : ℝ} (hc : IsRoot11 c) :
    ∃ P : Configuration 3 11, IsLinePacking P ∧ gram P = elevenGram c ∧ coherence P = c ∧
      (∀ e, 0 < weight c e) ∧
      (∀ e, sign e*inner ℝ (P (edgeLeft e)) (P (edgeRight e)) = c) ∧
      (∀ i, stressNeighbor P edgeLeft edgeRight sign (weight c) i =
        (c*stressDegree edgeLeft edgeRight (weight c) i) • P i) := by
  let P := elevenFrame ⟨c,hc⟩
  obtain ⟨hP,hg,hcP⟩ := elevenFrame_realization ⟨c,hc⟩
  refine ⟨P, hP, hg, hcP, weight_pos hc, ?_, equilibrium hc P hg⟩
  intro e
  have hinner : inner ℝ (P (edgeLeft e)) (P (edgeRight e)) =
      elevenGram c (edgeLeft e) (edgeRight e) := congrArg (fun G => G (edgeLeft e) (edgeRight e)) hg
  rw [hinner]
  exact contact hc e

end LinePackings.ElevenStress
