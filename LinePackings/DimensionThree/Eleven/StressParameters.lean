module

public import LinePackings.DimensionThree.Eleven.RootBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The three positive stress values and their actual algebraic parameters -/

@[expose] public section

namespace LinePackings

noncomputable def elevenPoleWeight (r : ElevenRoot) : ℝ :=
  2*(r.val^2-elevenLatitude r.val)/(1-r.val^2)

noncomputable def elevenDiagonalWeight (r : ElevenRoot) : ℝ :=
  r.val*(1-elevenLatitude r.val)/(elevenLatitude r.val*(1+r.val))

theorem elevenPoleWeight_pos (r : ElevenRoot) : 0 < elevenPoleWeight r := by
  have hc := root11_bounds r.property
  have ha := elevenLatitude_bounds r.property
  unfold elevenPoleWeight
  apply div_pos
  · nlinarith only [hc.1,ha.2]
  · nlinarith only [hc.1,hc.2]

theorem elevenDiagonalWeight_pos (r : ElevenRoot) : 0 < elevenDiagonalWeight r := by
  have hc := root11_bounds r.property
  have ha := elevenLatitude_bounds r.property
  unfold elevenDiagonalWeight
  exact div_pos (mul_pos (by linarith only [hc.1]) (by linarith only [ha.2]))
    (mul_pos (by linarith only [ha.1]) (by linarith only [hc.1]))

theorem root11_sqrt_five_den_neg {c : ℝ} (hc : IsRoot11 c) :
    45*c^2-20*c-9 < 0 := by
  have hb := root11_bounds hc
  have hc0 : 0 ≤ c := by linarith only [hb.1]
  have hsq := pow_lt_pow_left₀ hb.2 hc0 (by decide : 2 ≠ 0)
  nlinarith only [hsq,hb.1]

theorem root11_sqrt_five_equation {c : ℝ} (hc : IsRoot11 c) :
    (45*c^2-20*c-9)*Real.sqrt 5 = -(5*c^3+100*c^2-45*c-20) := by
  have h := root11_cubic hc
  nlinarith only [h]

theorem eleven_cross_radius_equation {c : ℝ} (hc : IsRoot11 c) :
    ((1+Real.sqrt 5)/4)*(Real.sqrt (1-(elevenLatitude c)^2)*Real.sqrt (1-c^2)) =
      c*(1-elevenLatitude c) := by
  have h := eleven_nearest_ring_contact hc
  nlinarith only [h]

theorem elevenLatitude_linear_equation {c : ℝ} (hc : IsRoot11 c) :
    (c^2+(1-c^2)*((1+Real.sqrt 5)/4)^2)*elevenLatitude c =
      c^2-(1-c^2)*((1+Real.sqrt 5)/4)^2 := by
  have ha := elevenLatitude_bounds hc
  have hb := root11_bounds hc
  have hr := Real.sq_sqrt (show 0 ≤ 1-(elevenLatitude c)^2 by nlinarith only [ha.1,ha.2])
  have hR := Real.sq_sqrt (show 0 ≤ 1-c^2 by nlinarith only [hb.1,hb.2])
  have h := congrArg (fun x : ℝ => x^2) (eleven_cross_radius_equation hc)
  simp only [mul_pow,hr,hR] at h
  have hf : (1-elevenLatitude c)*
      ((c^2+(1-c^2)*((1+Real.sqrt 5)/4)^2)*elevenLatitude c-
        (c^2-(1-c^2)*((1+Real.sqrt 5)/4)^2)) = 0 := by
    nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (by linarith only [ha.2]))

theorem elevenLatitude_den_pos {c : ℝ} (hc : IsRoot11 c) :
    0 < c^2+(1-c^2)*((1+Real.sqrt 5)/4)^2 := by
  have hb := root11_bounds hc
  have hc0 : 0 < c := by linarith only [hb.1]
  have hr : 0 ≤ 1-c^2 := by nlinarith only [hb.1,hb.2]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hc0) (mul_nonneg hr (sq_nonneg _))

end LinePackings
