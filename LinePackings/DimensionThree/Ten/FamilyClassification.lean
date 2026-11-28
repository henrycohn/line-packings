module

public import LinePackings.DimensionThree.Ten.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Congruence classification inside the closed ten-line family

The second Gram moment determines the polar angle. At nonzero polar angle,
the sixth Gram moment determines the azimuth in the fundamental sector. Thus
no identification of the core by contact degrees or enumeration of its
isometries is needed for this direction of the classification.
-/

public section

namespace LinePackings

private theorem admissible_cos_nonneg {θ φ : ℝ} (h : AdmissibleRattler θ φ) :
    0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
  ⟨by linarith only [h.2.2.1, Real.pi_pos],
    (h.2.2.2.trans_lt (rattlerBoundary_bounds h.1 h.2.1).2.2).le⟩

private theorem tenLines_theta_eq {θ φ θ' φ' : ℝ} (h : AdmissibleRattler θ φ)
    (h' : AdmissibleRattler θ' φ') (hcong : Congruent (tenLines θ φ) (tenLines θ' φ')) :
    θ = θ' := by
  have hm := hcong.snoc_sum_even_inner core10 (norm_polarVector θ φ)
    (norm_polarVector θ' φ') 1
  change (∑ i, (inner ℝ (core10 i) (polarVector θ φ))^2) =
    ∑ i, (inner ℝ (core10 i) (polarVector θ' φ'))^2 at hm
  rw [core10_moment_two_polar, core10_moment_two_polar] at hm
  have hk : 18*coherence10-27/2 ≠ 0 := by linarith only [coherence10_bounds.2]
  have hmul : (18*coherence10-27/2)*(Real.cos θ)^2 =
      (18*coherence10-27/2)*(Real.cos θ')^2 := by linarith only [hm]
  have hsq := mul_left_cancel₀ hk hmul
  have hcos := (sq_eq_sq₀ (admissible_cos_nonneg h) (admissible_cos_nonneg h')).mp hsq
  apply Real.injOn_cos _ _ hcos
  · exact ⟨h.2.2.1, by linarith only [h.2.2.2,
      (rattlerBoundary_bounds h.1 h.2.1).2.2, Real.pi_pos]⟩
  · exact ⟨h'.2.2.1, by linarith only [h'.2.2.2,
      (rattlerBoundary_bounds h'.1 h'.2.1).2.2, Real.pi_pos]⟩

private theorem radius10_six_lt_half : radius10^6 < 1/2 := by
  have hr0 : 0 ≤ radius10^2 := sq_nonneg _
  have hr : radius10^2 < 16/25 := by
    rw [radius10_sq]
    linarith only [coherence10_bounds.1]
  have hp := pow_lt_pow_left₀ hr hr0 (by decide : 3 ≠ 0)
  have heq : (radius10^2)^3 = radius10^6 := by ring
  rw [heq] at hp
  norm_num at hp
  linarith only [hp]

private theorem tenLines_phi_eq {θ φ φ' : ℝ} (h : AdmissibleRattler θ φ)
    (h' : AdmissibleRattler θ φ') (hθ : θ ≠ 0)
    (hcong : Congruent (tenLines θ φ) (tenLines θ φ')) : φ = φ' := by
  have hθpos : 0 < θ := lt_of_le_of_ne h.2.2.1 (Ne.symm hθ)
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos
    (by linarith only [h.2.2.2, (rattlerBoundary_bounds h.1 h.2.1).2.2, Real.pi_pos])
  have hk : (3/32)*(2*radius10^6-1)*(Real.sin θ)^6 ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero (by norm_num)
      linarith only [radius10_six_lt_half]
    · exact pow_ne_zero _ hsin.ne'
  have hm := hcong.snoc_sum_even_inner core10 (norm_polarVector θ φ)
    (norm_polarVector θ φ') 3
  change (∑ i, (inner ℝ (core10 i) (polarVector θ φ))^6) =
    ∑ i, (inner ℝ (core10 i) (polarVector θ φ'))^6 at hm
  rw [core10_moment_six_polar, core10_moment_six_polar] at hm
  have hmul : ((3/32)*(2*radius10^6-1)*(Real.sin θ)^6)*Real.cos (6*φ) =
      ((3/32)*(2*radius10^6-1)*(Real.sin θ)^6)*Real.cos (6*φ') := by linarith only [hm]
  have hcos := mul_left_cancel₀ hk hmul
  have hangle := Real.injOn_cos
    (show 6*φ ∈ Set.Icc 0 Real.pi from ⟨by linarith only [h.1], by linarith only [h.2.1]⟩)
    (show 6*φ' ∈ Set.Icc 0 Real.pi from ⟨by linarith only [h'.1], by linarith only [h'.2.1]⟩)
    hcos
  linarith only [hangle]

/-- Exactly the congruence relation asserted in the ten-line theorem. -/
theorem tenLines_congruent_iff {θ φ θ' φ' : ℝ} (h : AdmissibleRattler θ φ)
    (h' : AdmissibleRattler θ' φ') :
    Congruent (tenLines θ φ) (tenLines θ' φ') ↔
      θ = θ' ∧ (θ = 0 ∨ φ = φ') := by
  constructor
  · intro hcong
    have hθ := tenLines_theta_eq h h' hcong
    refine ⟨hθ, ?_⟩
    by_cases hz : θ = 0
    · exact Or.inl hz
    · subst θ'
      exact Or.inr (tenLines_phi_eq h h' hz hcong)
  · rintro ⟨rfl, hz | rfl⟩
    · subst θ
      have heq : tenLines 0 φ = tenLines 0 φ' := by simp [tenLines, polarVector]
      rw [heq]
      exact congruent_refl _
    · exact congruent_refl _

end LinePackings
