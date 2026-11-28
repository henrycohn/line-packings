module

public import LinePackings.DimensionThree.Eleven.Parameters
import Mathlib.Tactic.Linarith

/-! # The outer latitude forced by a regular inner pentagon

Write `v = cos (π/5)`. Reflecting the pole in the plane of two consecutive
inner vertices gives height `(c² - (1-c²)v²)/(c² + (1-c²)v²)`. The negative
diagonal of the outer pentagon then determines the coherence uniquely.
-/

@[expose] public section

namespace LinePackings.ElevenRing

theorem height_strictMonoOn : StrictMonoOn height (Set.Ioo (69/100 : ℝ) 1) := by
  intro x hx y hy hxy
  have hsq := pow_lt_pow_left₀ hxy (by linarith only [hx.1] : 0 ≤ x) (by decide : 2 ≠ 0)
  apply (div_lt_div_iff₀ (denom_pos hx) (denom_pos hy)).mpr
  nlinarith only [mul_pos (sq_pos_of_pos halfGapCos_pos) (sub_pos.mpr hsq)]

/-- A negative outer diagonal determines the sextic root on the entire competitive interval. -/
theorem eq_root_of_outer_diagonal {c r : ℝ} (hr : IsRoot11 r)
    (hc : c ∈ Set.Ioo (69/100 : ℝ) 1)
    (hdiag : (height c)^2 - (1-(height c)^2)*halfGapCos = -c) : c = r := by
  let F (t : ℝ) := t - halfGapCos + (1+halfGapCos)*(height t)^2
  have hF : StrictMonoOn F (Set.Ioo (69/100 : ℝ) 1) := by
    intro x hx y hy hxy
    have hs := pow_lt_pow_left₀ (height_strictMonoOn hx hy hxy)
      (height_pos hx).le (by decide : 2 ≠ 0)
    exact add_lt_add (sub_lt_sub_right hxy _) (mul_lt_mul_of_pos_left hs (by linarith only [halfGapCos_pos]))
  have hb := root11_bounds hr
  apply hF.injOn hc ⟨by linarith only [hb.1], by linarith only [hb.2]⟩
  dsimp only [F]
  rw [height_eq_elevenLatitude hr]
  have h := eleven_outer_diagonal hr
  change (elevenLatitude r)^2 - (1-(elevenLatitude r)^2)*halfGapCos = -r at h
  linarith only [hdiag, h]

end LinePackings.ElevenRing
