module

public import LinePackings.DimensionThree.Eleven.Parameters
public import LinePackings.DimensionThree.Eleven.PentagonTrigonometry
public import LinePackings.Geometry.Spherical.SphericalCoordinates
public import LinePackings.Coherence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Attainment by the pole and two staggered regular pentagons -/

public section

namespace LinePackings

theorem elevenLines_pole (c : ℝ) : elevenLines c 0 = vector3 0 0 1 := by
  rw [elevenLines, Fin.cons_zero]

theorem elevenLines_outer (c : ℝ) (k : Fin 5) :
    elevenLines c (Fin.castAdd 5 k).succ = vector3
      (Real.sqrt (1-(elevenLatitude c)^2)*Real.cos (2*(k : ℝ)*Real.pi/5))
      (Real.sqrt (1-(elevenLatitude c)^2)*Real.sin (2*(k : ℝ)*Real.pi/5))
      (elevenLatitude c) := by
  rw [elevenLines, Fin.cons_succ, Fin.append_left]
  rfl

theorem elevenLines_inner (c : ℝ) (k : Fin 5) :
    elevenLines c (Fin.natAdd 5 k).succ = vector3
      (Real.sqrt (1-c^2)*Real.cos ((2*(k : ℝ)+1)*Real.pi/5))
      (Real.sqrt (1-c^2)*Real.sin ((2*(k : ℝ)+1)*Real.pi/5)) c := by
  rw [elevenLines, Fin.cons_succ, Fin.append_right]

private theorem outer_radius_sq {c : ℝ} (hc : IsRoot11 c) :
    (Real.sqrt (1-(elevenLatitude c)^2))^2 = 1-(elevenLatitude c)^2 := by
  apply Real.sq_sqrt
  have h := elevenLatitude_bounds hc
  nlinarith only [h.1, h.2]

private theorem inner_radius_sq {c : ℝ} (hc : IsRoot11 c) :
    (Real.sqrt (1-c^2))^2 = 1-c^2 := by
  apply Real.sq_sqrt
  have h := root11_bounds hc
  nlinarith only [h.1, h.2]

theorem elevenLines_unit {c : ℝ} (hc : IsRoot11 c) (i : Fin 11) :
    ‖elevenLines c i‖ = 1 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [elevenLines_pole]
    exact norm_vector3_eq_one (by norm_num)
  · refine Fin.addCases (m := 5) (n := 5) ?_ ?_ k
    · intro j
      rw [elevenLines_outer]
      apply norm_latitude
      rw [outer_radius_sq hc]
      ring
    · intro j
      rw [elevenLines_inner]
      apply norm_latitude
      rw [inner_radius_sq hc]
      ring

private theorem even_cos_le_third {i j : Fin 5} (hij : i ≠ j) :
    Real.cos (2*(i : ℝ)*Real.pi/5-2*(j : ℝ)*Real.pi/5) ≤ 1/3 := by
  have h := (pentagon_even_cosine_bounds hij).2
  linarith only [h, sqrt_five_bounds.2]

theorem elevenLines_outer_pair {c : ℝ} (hc : IsRoot11 c) {i j : Fin 5} (hij : i ≠ j) :
    |inner ℝ (elevenLines c (Fin.castAdd 5 i).succ)
      (elevenLines c (Fin.castAdd 5 j).succ)| ≤ c := by
  rw [elevenLines_outer, elevenLines_outer, inner_latitude,
    ← pow_two, outer_radius_sq hc, ← pow_two, abs_le]
  have ha := elevenLatitude_bounds hc
  have hb := root11_bounds hc
  have ha2 : (elevenLatitude c)^2 < 1/16 := by nlinarith only [ha.1, ha.2]
  have hr0 : 0 ≤ 1-(elevenLatitude c)^2 := by linarith only [ha2]
  have hlo := mul_le_mul_of_nonneg_left (pentagon_even_cosine_bounds hij).1 hr0
  have hhi := mul_le_mul_of_nonneg_left (even_cos_le_third hij) hr0
  have hdiag := eleven_outer_diagonal hc
  constructor <;> nlinarith only [hlo, hhi, hdiag, ha2, hb.1]

theorem elevenLines_inner_pair {c : ℝ} (hc : IsRoot11 c) {i j : Fin 5} (hij : i ≠ j) :
    |inner ℝ (elevenLines c (Fin.natAdd 5 i).succ)
      (elevenLines c (Fin.natAdd 5 j).succ)| ≤ c := by
  rw [elevenLines_inner, elevenLines_inner, inner_latitude, ← pow_two,
    inner_radius_sq hc, ← pow_two,
    show (2*(i : ℝ)+1)*Real.pi/5-(2*(j : ℝ)+1)*Real.pi/5 =
      2*(i : ℝ)*Real.pi/5-2*(j : ℝ)*Real.pi/5 by ring, abs_le]
  have hb := root11_bounds hc
  have hr0 : 0 ≤ 1-c^2 := by nlinarith only [hb.1, hb.2]
  have hlo := mul_le_mul_of_nonneg_left
    (Real.neg_one_le_cos (2*(i : ℝ)*Real.pi/5-2*(j : ℝ)*Real.pi/5)) hr0
  have hhi := mul_le_mul_of_nonneg_left (even_cos_le_third hij) hr0
  constructor <;> nlinarith only [hlo, hhi, hb.1, hb.2]

theorem elevenLines_cross_pair {c : ℝ} (hc : IsRoot11 c) (i j : Fin 5) :
    |inner ℝ (elevenLines c (Fin.castAdd 5 i).succ)
      (elevenLines c (Fin.natAdd 5 j).succ)| ≤ c := by
  rw [elevenLines_outer, elevenLines_inner, inner_latitude, abs_le]
  have hb := root11_bounds hc
  have ha := elevenLatitude_bounds hc
  have hr := outer_radius_sq hc
  have hs := inner_radius_sq hc
  have hr0 := Real.sqrt_nonneg (1-(elevenLatitude c)^2)
  have hs0 := Real.sqrt_nonneg (1-c^2)
  have hr1 : Real.sqrt (1-(elevenLatitude c)^2) ≤ 1 := by
    nlinarith only [hr, hr0, sq_nonneg (elevenLatitude c)]
  have hsc : Real.sqrt (1-c^2) < c := by nlinarith only [hs, hs0, hb.1]
  have hprod := (mul_le_mul_of_nonneg_right hr1 hs0).trans_lt
    (by simpa only [one_mul] using hsc)
  have hprod0 := mul_nonneg hr0 hs0
  have hlo := mul_le_mul_of_nonneg_left
    (Real.neg_one_le_cos (2*(i : ℝ)*Real.pi/5-(2*(j : ℝ)+1)*Real.pi/5)) hprod0
  have hhi := mul_le_mul_of_nonneg_left (pentagon_odd_cosine_le i j) hprod0
  have hcontact := eleven_nearest_ring_contact hc
  have hac0 : 0 ≤ elevenLatitude c*c := mul_nonneg
    (by linarith only [ha.1]) (by linarith only [hb.1])
  constructor <;> nlinarith only [hlo, hhi, hprod, hac0, hcontact]

theorem elevenLines_pole_inner {c : ℝ} (k : Fin 5) :
    inner ℝ (elevenLines c 0) (elevenLines c (Fin.natAdd 5 k).succ) = c := by
  rw [elevenLines_pole, elevenLines_inner, inner_vector3]
  ring

private theorem pole_outer_pair {c : ℝ} (hc : IsRoot11 c) (k : Fin 5) :
    |inner ℝ (elevenLines c 0) (elevenLines c (Fin.castAdd 5 k).succ)| ≤ c := by
  rw [elevenLines_pole, elevenLines_outer, inner_vector3]
  simp only [zero_mul, zero_add, one_mul]
  rw [abs_of_nonneg (by linarith only [(elevenLatitude_bounds hc).1])]
  linarith only [(elevenLatitude_bounds hc).2, (root11_bounds hc).1]

private theorem pole_tail_pair {c : ℝ} (hc : IsRoot11 c) (k : Fin 10) :
    |inner ℝ (elevenLines c 0) (elevenLines c k.succ)| ≤ c := by
  refine Fin.addCases (m := 5) (n := 5) ?_ ?_ k
  · exact pole_outer_pair hc
  · intro j
    rw [elevenLines_pole_inner, abs_of_nonneg (by linarith only [(root11_bounds hc).1])]

private theorem tail_pair {c : ℝ} (hc : IsRoot11 c) {i j : Fin 10} (hij : i ≠ j) :
    |inner ℝ (elevenLines c i.succ) (elevenLines c j.succ)| ≤ c := by
  revert hij
  refine Fin.addCases (m := 5) (n := 5) ?_ ?_ i
  · intro k
    refine Fin.addCases (m := 5) (n := 5) ?_ ?_ j
    · intro l hkl
      exact elevenLines_outer_pair hc (fun heq => hkl (congrArg (Fin.castAdd 5) heq))
    · intro l _
      exact elevenLines_cross_pair hc k l
  · intro k
    refine Fin.addCases (m := 5) (n := 5) ?_ ?_ j
    · intro l _
      rw [real_inner_comm]
      exact elevenLines_cross_pair hc l k
    · intro l hkl
      exact elevenLines_inner_pair hc (fun heq => hkl (congrArg (Fin.natAdd 5) heq))

theorem elevenLines_abs_inner_le {c : ℝ} (hc : IsRoot11 c) {i j : Fin 11} (hij : i ≠ j) :
    |inner ℝ (elevenLines c i) (elevenLines c j)| ≤ c := by
  revert hij
  refine Fin.cases ?_ (fun k => ?_) i
  · refine Fin.cases ?_ (fun l _ => pole_tail_pair hc l) j
    exact fun h => (h rfl).elim
  · refine Fin.cases ?_ (fun l h => tail_pair hc (fun heq => h (congrArg Fin.succ heq))) j
    intro _
    rw [real_inner_comm]
    exact pole_tail_pair hc k

theorem coherence_elevenLines {c : ℝ} (hc : IsRoot11 c) : coherence (elevenLines c) = c := by
  have hc0 : 0 ≤ c := by linarith only [(root11_bounds hc).1]
  apply le_antisymm
  · exact (coherence_le_iff _ hc0).mpr (fun _ _ hij => elevenLines_abs_inner_le hc hij)
  · have h := abs_inner_le_coherence (elevenLines c)
      (by decide : (0 : Fin 11) ≠ (Fin.natAdd 5 (0 : Fin 5)).succ)
    rwa [elevenLines_pole_inner, abs_of_nonneg hc0] at h

theorem elevenLines_isLinePacking {c : ℝ} (hc : IsRoot11 c) :
    IsLinePacking (elevenLines c) := by
  apply isLinePacking_of_coherence_lt_one _ (elevenLines_unit hc)
  rw [coherence_elevenLines hc]
  linarith only [(root11_bounds hc).2]

/-- The coordinate construction attains the selected sextic root. -/
theorem elevenLines_attainment {c : ℝ} (hc : IsRoot11 c) :
    IsLinePacking (elevenLines c) ∧ coherence (elevenLines c) = c :=
  ⟨elevenLines_isLinePacking hc, coherence_elevenLines hc⟩

end LinePackings
