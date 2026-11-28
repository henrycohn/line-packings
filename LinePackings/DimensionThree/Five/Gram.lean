module

public import LinePackings.Census.FivePatterns
public import LinePackings.Census.FiveDeterminants
public import LinePackings.DimensionThree.Five.Construction
public import LinePackings.Geometry.Gram.GramMinors
public import LinePackings.Geometry.Gram.GramCongruence
import LinePackings.Geometry.Frames.Welch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Resolving the six signed Gram patterns for five lines

Pattern realization includes strict inequalities at every noncontact.
The four-vertex core is padded by the actual remaining fifth line; its
principal-minor obstruction still uses the full five-line trace bound.
-/

@[expose] public section

namespace LinePackings

open Census

def RealizesFivePattern (X : Configuration 3 5) (c : ℝ) (which : Fin 6) : Prop :=
  ∀ i j : Fin 5, i ≠ j →
    match fivePattern which i j with
    | none => |gram X i j| < c
    | some false => gram X i j = c
    | some true => gram X i j = -c

private theorem pattern_entry {X : Configuration 3 5} {c : ℝ} {which : Fin 6}
    (hunit : ∀ i, ‖X i‖ = 1) (hpattern : RealizesFivePattern X c which)
    (i j : Fin 5) :
    gram X i j = if i = j then 1 else
      match fivePattern which i j with
      | none => gram X i j
      | some false => c
      | some true => -c := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true, gram, Matrix.gram_apply, real_inner_self_eq_norm_sq,
      hunit, one_pow]
  · rw [ite_eq_right hij]
    have hp := hpattern i j hij
    cases h : fivePattern which i j with
    | none => rfl
    | some sign =>
      cases sign <;> simpa only [h] using hp

theorem gram_eq_fourthMatrix {X : Configuration 3 5} {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1) (hpattern : RealizesFivePattern X c 3) :
    gram X = fourthMatrix c (gram X 0 4) (gram X 2 3) := by
  ext i j
  have h := pattern_entry hunit hpattern i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fivePattern, fourthMatrix] at h ⊢ <;>
    first | exact h | exact real_inner_comm _ _

theorem gram_eq_fifthMatrix {X : Configuration 3 5} {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1) (hpattern : RealizesFivePattern X c 4) :
    gram X = fifthMatrix c (gram X 0 4) := by
  ext i j
  have h := pattern_entry hunit hpattern i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fivePattern, fifthMatrix, fourthMatrix] at h ⊢ <;>
    first | exact h | exact real_inner_comm _ _

theorem gram_eq_sixthMatrix {X : Configuration 3 5} {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1) (hpattern : RealizesFivePattern X c 5) :
    gram X = sixthMatrix c := by
  ext i j
  have h := pattern_entry hunit hpattern i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fivePattern, sixthMatrix] at h ⊢ <;> exact h

private def tetraIndices (which : Fin 3) : Fin 4 → Fin 5 :=
  ![![0,1,2,3], ![0,1,2,3], ![0,1,2,4]] which

private theorem tetra_submatrix {X : Configuration 3 5} {c : ℝ} (which : Fin 3)
    (hunit : ∀ i, ‖X i‖ = 1)
    (hpattern : RealizesFivePattern X c (Fin.castLE (by decide : 3 ≤ 6) which)) :
    (gram X).submatrix (tetraIndices which) (tetraIndices which) = tetraMatrix c := by
  ext i j
  have h := pattern_entry hunit hpattern (tetraIndices which i) (tetraIndices which j)
  fin_cases which <;> fin_cases i <;> fin_cases j <;>
    norm_num [tetraIndices, fivePattern, tetraMatrix, Matrix.submatrix_apply] at h ⊢ <;>
    exact h

theorem first_three_patterns_impossible {X : Configuration 3 5} {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1) (hpos : 0 < c) (hlower : 1/6 ≤ c^2)
    (which : Fin 3)
    (hpattern : RealizesFivePattern X c (Fin.castLE (by decide : 3 ≤ 6) which)) : False := by
  have hzero := gram_submatrix_det_eq_zero (by decide : 3 < 4) X
    (tetraIndices which) (tetraIndices which)
  rw [tetra_submatrix which hunit hpattern, tetraMatrix_det] at hzero
  have hnonzero : -(c+1)^3 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (by linarith))
  have hc := (mul_eq_zero.mp hzero).resolve_left hnonzero
  nlinarith

theorem fourth_pattern_impossible {X : Configuration 3 5} {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1) (hpos : 0 < c)
    (hpattern : RealizesFivePattern X c 3) : False := by
  have hG := gram_eq_fourthMatrix hunit hpattern
  have hm (i j : Fin 5) : minor4 (fourthMatrix c (gram X 0 4) (gram X 2 3)) i j = 0 := by
    rw [← hG]
    exact gram_submatrix_det_eq_zero (by decide : 3 < 4) X i.succAbove j.succAbove
  have hid := fourthMatrix_minor_identity c (gram X 0 4) (gram X 2 3)
  simp only [hm, neg_zero, add_zero] at hid
  have hcoef : 4*c*(c+1) ≠ 0 := ne_of_gt (by positivity)
  have hx : gram X 0 4 = c := sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hcoef)
  have hstrict := hpattern 0 4 (by decide)
  norm_num [fivePattern] at hstrict
  change |gram X 0 4| < c at hstrict
  rw [hx, abs_of_pos hpos] at hstrict
  exact (lt_irrefl c) hstrict

theorem fifth_pattern_impossible {X : Configuration 3 5} {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1) (hpos : 0 < c)
    (hpattern : RealizesFivePattern X c 4) : False := by
  have hG := gram_eq_fifthMatrix hunit hpattern
  have hm (i j : Fin 5) : minor4 (fifthMatrix c (gram X 0 4)) i j = 0 := by
    rw [← hG]
    exact gram_submatrix_det_eq_zero (by decide : 3 < 4) X i.succAbove j.succAbove
  have hid := fifthMatrix_minor_identity c (gram X 0 4)
  simp only [hm, mul_zero, add_zero, sub_zero] at hid
  have hcoef : 4*c*(c+1) ≠ 0 := ne_of_gt (by positivity)
  have hx : gram X 0 4 = c := sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hcoef)
  have hstrict := hpattern 0 4 (by decide)
  norm_num [fivePattern] at hstrict
  change |gram X 0 4| < c at hstrict
  rw [hx, abs_of_pos hpos] at hstrict
  exact (lt_irrefl c) hstrict

theorem sixth_pattern_value {X : Configuration 3 5} {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1) (hpos : 0 < c) (hupper : c < 1)
    (hpattern : RealizesFivePattern X c 5) : c = 1 / Real.sqrt 5 := by
  have hG := gram_eq_sixthMatrix hunit hpattern
  have hm : minor4 (sixthMatrix c) 4 4 = 0 := by
    rw [← hG]
    exact gram_submatrix_det_eq_zero (by decide : 3 < 4) X
      (4 : Fin 5).succAbove (4 : Fin 5).succAbove
  rw [sixthMatrix_minor] at hm
  have hfactor : (c-1)*(c+1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  have hsquare := (mul_eq_zero.mp hm).resolve_left hfactor
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (Real.sqrt 5)^2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  apply (eq_div_iff (ne_of_gt hs)).mpr
  have hprod : (c * Real.sqrt 5)^2 = 1 := by
    rw [mul_pow, hs2]
    nlinarith
  nlinarith [mul_pos hpos hs]

theorem sixth_pattern_congruent {X : Configuration 3 5} {c : ℝ}
    (hunit : ∀ i, ‖X i‖ = 1) (hpos : 0 < c) (hupper : c < 1)
    (hpattern : RealizesFivePattern X c 5) : Congruent X fiveLines := by
  have hc := sixth_pattern_value hunit hpos hupper hpattern
  have hG := gram_eq_sixthMatrix hunit hpattern
  rw [hc] at hG
  let e : Equiv.Perm (Fin 5) :=
    ⟨![0,1,3,4,2], ![0,1,4,2,3], by decide, by decide⟩
  let signs : Fin 5 → ℝ := ![1,-1,1,-1,1]
  apply (gramMatches_gram_iff_congruent X fiveLines).mp
  refine ⟨e, signs, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [signs]
  · intro i j
    change gram X (e i) (e j) = signs i * signs j * gram fiveLines i j
    rw [hG, fiveLines_gram]
    fin_cases i <;> fin_cases j <;> norm_num [sixthMatrix, e, signs]

/-- Every one of the six signed patterns is excluded or gives the reference class. -/
theorem resolve_five_pattern {X : Configuration 3 5} {c : ℝ} (which : Fin 6)
    (hunit : ∀ i, ‖X i‖ = 1) (hpos : 0 < c) (hupper : c < 1)
    (hlower : 1/6 ≤ c^2) (hpattern : RealizesFivePattern X c which) :
    c = 1 / Real.sqrt 5 ∧ Congruent X fiveLines := by
  fin_cases which
  · exact (first_three_patterns_impossible hunit hpos hlower 0 hpattern).elim
  · exact (first_three_patterns_impossible hunit hpos hlower 1 hpattern).elim
  · exact (first_three_patterns_impossible hunit hpos hlower 2 hpattern).elim
  · exact (fourth_pattern_impossible hunit hpos hpattern).elim
  · exact (fifth_pattern_impossible hunit hpos hpattern).elim
  · exact ⟨sixth_pattern_value hunit hpos hupper hpattern,
      sixth_pattern_congruent hunit hpos hupper hpattern⟩

theorem resolve_five_pattern_of_coherence_le {X : Configuration 3 5} (which : Fin 6)
    (hunit : ∀ i, ‖X i‖ = 1) (hupper : coherence X ≤ 1 / Real.sqrt 5)
    (hpattern : RealizesFivePattern X (coherence X) which) :
    coherence X = 1 / Real.sqrt 5 ∧ Congruent X fiveLines := by
  have hpos : 0 < coherence X :=
    lt_of_lt_of_le (by positivity) (five_coherence_lower_bound X hunit)
  have hlt : (1 : ℝ) / Real.sqrt 5 < 1 := by
    apply (div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))).mpr
    norm_num [Real.lt_sqrt]
  have hsq := welch_sq_lower_bound (by decide : 0 < 3) (by decide : 1 < 5) X hunit
  norm_num at hsq
  exact resolve_five_pattern which hunit hpos (hupper.trans_lt hlt) hsq hpattern

end LinePackings
