module

public import LinePackings.DimensionThree.Ten.CoreStressData
public import LinePackings.DimensionThree.Ten.CoreFrames
public import LinePackings.Optimality.VariableStress
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Actual positive equilibrium for the ten-line family's fixed nine-line core
All source data and premises
are supplied for the actual fixed core; no optimal-nine-line class is substituted.
-/

public section
namespace LinePackings.TenCoreStress
open PolynomialCertificate

private theorem value_ite (b : Prop) [Decidable b] (p : List ℚ) (c : ℝ) :
    value (if b then p else []) c = if b then value p c else 0 := by
  split_ifs <;> simp only [value_nil]

theorem sign_eq (e : Fin 18) : sign e = 1 ∨ sign e = -1 := by
  fin_cases e <;> norm_num [sign,edgeSign]

theorem endpoints_ne (e : Fin 18) : edgeLeft e ≠ edgeRight e := by
  fin_cases e <;> decide +kernel

theorem contact (e : Fin 18) :
    sign e*core10OrderedGram (edgeLeft e) (edgeRight e) = coherence10 := by
  rw [core10OrderedGram_eq_value]
  fin_cases e <;> norm_num [sign,edgeSign,edgeLeft,edgeRight,
    TenCorePolynomialData.gramCoefficients,value_cons]

theorem weight_formula (c : ℝ) (e : Fin 18) :
    weight c e = if (core10Order (edgeLeft e)).val < 6 ∧ (core10Order (edgeRight e)).val < 6
      then (63+40*c)/67 else (40+2*c)/67 := by
  fin_cases e <;> norm_num [weight,weightCoefficients,edgeLeft,edgeRight,core10Order,value_cons] <;> ring

theorem weight_pos (e : Fin 18) : 0 < weight coherence10 e := by
  have h := value_mem_interval (weightCoefficients e) (343070330817/500000000000) (137228132327/200000000000) coherence10 (by norm_num)
    (by norm_num only [Rat.cast_div,Rat.cast_ofNat]; linarith only [coherence10_narrow.1])
    (by norm_num only [Rat.cast_div,Rat.cast_ofNat]; linarith only [coherence10_narrow.2])
  exact lt_of_lt_of_le (by exact_mod_cast weight_interval_positive e) h.1

theorem value_degreeCoefficients (c : ℝ) (i : Fin 9) :
    value (degreeCoefficients i) c = stressDegree edgeLeft edgeRight (weight c) i := by
  rw [degreeCoefficients,value_sumCoefficients]
  unfold stressDegree
  apply Finset.sum_congr rfl
  intro e he
  simp only [value_add,value_ite]
  split_ifs <;> simp only [weight,zero_add,add_zero,mul_zero,mul_one,mul_add]

theorem value_equilibriumResidual (i j : Fin 9) :
    value (equilibriumResidual i j) coherence10 =
      (∑ e, (weight coherence10 e*sign e)*
        ((if i = edgeLeft e then core10OrderedGram (edgeRight e) j else 0)+
         (if i = edgeRight e then core10OrderedGram (edgeLeft e) j else 0))) -
      coherence10*stressDegree edgeLeft edgeRight (weight coherence10) i*core10OrderedGram i j := by
  simp only [equilibriumResidual,value_add,value_sumCoefficients,value_mul,value_neg,
    value_variable,value_singleton,value_degreeCoefficients,value_ite,
    ← core10OrderedGram_eq_value,weight,sign,Rat.cast_intCast,sub_eq_add_neg,mul_assoc]

theorem gram_equilibrium (i j : Fin 9) :
    (∑ e, (weight coherence10 e*sign e)*
      ((if i = edgeLeft e then core10OrderedGram (edgeRight e) j else 0)+
       (if i = edgeRight e then core10OrderedGram (edgeLeft e) j else 0))) =
      coherence10*stressDegree edgeLeft edgeRight (weight coherence10) i*core10OrderedGram i j := by
  have hp : value minimalPolynomial coherence10 = 0 := by
    have h : value minimalPolynomial coherence10 = 2*coherence10^2+3*coherence10-3 := by
      norm_num [minimalPolynomial,value_cons]
      ring
    exact h.trans coherence10_quadratic
  have h := value_eq_zero_of_certificate (equilibriumResidual i j) minimalPolynomial
    (equilibriumQuotients i j) coherence10 (equilibrium_certificate i j) hp
  rw [value_equilibriumResidual] at h
  exact sub_eq_zero.mp h

theorem equilibrium (P : Configuration 3 9) (hP : gram P = core10OrderedGram) :
    ∀ i, stressNeighbor P edgeLeft edgeRight sign (weight coherence10) i =
      (coherence10*stressDegree edgeLeft edgeRight (weight coherence10) i) • P i := by
  apply stress_equilibrium_of_inner
  intro i j
  have hinner (a b : Fin 9) : inner ℝ (P a) (P b) = core10OrderedGram a b :=
    congrArg (fun G => G a b) hP
  simpa only [hinner] using gram_equilibrium i j

theorem exists_stressed_core10 :
    ∃ P : Configuration 3 9, IsLinePacking P ∧ gram P = core10OrderedGram ∧ coherence P = coherence10 ∧
      (∀ e, 0 < weight coherence10 e) ∧
      (∀ e, sign e*inner ℝ (P (edgeLeft e)) (P (edgeRight e)) = coherence10) ∧
      (∀ i, stressNeighbor P edgeLeft edgeRight sign (weight coherence10) i =
        (coherence10*stressDegree edgeLeft edgeRight (weight coherence10) i) • P i) := by
  obtain ⟨hP,hg,hcP⟩ := core10Frame_realization
  refine ⟨core10Frame,hP,hg,hcP,weight_pos,?_,equilibrium core10Frame hg⟩
  intro e
  have hinner : inner ℝ (core10Frame (edgeLeft e)) (core10Frame (edgeRight e)) =
      core10OrderedGram (edgeLeft e) (edgeRight e) := congrArg (fun G => G (edgeLeft e) (edgeRight e)) hg
  rw [hinner]
  exact contact e

end LinePackings.TenCoreStress
