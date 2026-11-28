module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The adjacent-angle function for a spherical rhombus

For adjacent angles `p,q` of a convex spherical rhombus of side
`arccos c`, the product of their half-angle tangents is `1/c`.
The half-angle expression below is smooth up to `t = 0`. Its derivative
is `-c / (cos²(t/2) + c² sin²(t/2))`.
-/

@[expose] public section
namespace LinePackings.ElevenRhombi
open Real

/-- Angle of the equilateral spherical triangle of side `arccos c`. -/
noncomputable def triangleAngle (c : ℝ) : ℝ := arccos (c / (1 + c))

/-- Adjacent angle of the spherical rhombus with corner angle `t`. -/
noncomputable def partnerAngle (c t : ℝ) : ℝ := π - 2 * arctan (c * tan (t / 2))

theorem partnerAngle_eq_arctan_inv {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hπ : t < π) :
    partnerAngle c t = 2 * arctan (1 / (c * tan (t / 2))) := by
  rw [one_div, arctan_inv_of_pos (mul_pos hc (tan_pos_of_pos_of_lt_pi_div_two
    (half_pos ht) (by linarith only [hπ]))), partnerAngle]
  ring

theorem triangleAngle_lt_three_pi_div_eight {c : ℝ} (hc : 69 / 100 < c) :
    triangleAngle c < 3 * π / 8 := by
  have hden : 0 < 1 + c := by linarith only [hc]
  have hr : 2 / 5 < c / (1+c) := (lt_div_iff₀ hden).mpr (by linarith only [hc])
  have hs : 7 / 5 < sqrt 2 := by
    nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_nonneg (2:ℝ)]
  have hcos := cos_two_mul (3 * π / 8)
  rw [show 2 * (3 * π / 8) = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four] at hcos
  have hlt : cos (3 * π / 8) < 2 / 5 := by
    by_contra! h
    nlinarith only [hcos, hs, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2/5) h]
  have h := arccos_lt_arccos (neg_one_le_cos _) (hlt.trans hr)
    ((div_le_iff₀ hden).mpr (by linarith))
  rwa [arccos_cos (by linarith only [pi_pos]) (by linarith only [pi_pos])] at h

private noncomputable def angleRate (c t : ℝ) : ℝ :=
  c / (cos (t / 2) ^ 2 + c ^ 2 * sin (t / 2) ^ 2)

private theorem hasDerivAt_partnerAngle {c t : ℝ} (ht : 0 ≤ t) (hπ : t < π) :
    HasDerivAt (partnerAngle c) (-angleRate c t) t := by
  have hcos : 0 < cos (t / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith only [ht,pi_pos], by linarith only [hπ]⟩
  have hden : 0 < cos (t / 2) ^ 2 + c ^ 2 * sin (t / 2) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hcos) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have half := (hasDerivAt_id t).div_const 2
  have tangent := (hasDerivAt_tan hcos.ne').comp t half
  have h := (((tangent.const_mul c).arctan.const_mul 2).const_sub π)
  apply h.congr_deriv
  change -(2 * (1 / (1 + (c * tan (t / 2)) ^ 2) * (c * (1 / cos (t / 2) ^ 2 * (1 / 2))))) =
    -(c / (cos (t / 2) ^ 2 + c ^ 2 * sin (t / 2) ^ 2))
  rw [tan_eq_sin_div_cos]
  field_simp [hcos.ne', hden.ne']

private theorem angleRate_bounds {c t : ℝ} (hc : 69 / 100 < c) (hc1 : c ≤ 1)
    (ht : 0 ≤ t) (htα : t ≤ 2 * triangleAngle c) :
    c ≤ angleRate c t ∧ angleRate c t ≤ 49/40 ∧
      (π/2 ≤ t → 37/40 ≤ angleRate c t) := by
  have hc0 : 0 < c := by linarith only [hc]
  have hplus : 0 < 1+c := by linarith only [hc0]
  have hs : 0 ≤ 1-c^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hc1) hplus.le]
  let a := cos (t/2)^2
  let b := sin (t/2)^2
  have hab : b+a=1 := sin_sq_add_cos_sq _
  have ha1 : a ≤ 1 := by linarith only [hab, sq_nonneg (sin (t/2))]
  have hfrac : 0 ≤ c/(1+c) := div_nonneg hc0.le hplus.le
  have halow : c/(1+c) ≤ cos (t/2) := by
    have h := cos_le_cos_of_nonneg_of_le_pi (by linarith only [ht] : 0 ≤ t/2) (arccos_le_pi _)
      (by linarith only [htα] : t/2 ≤ triangleAngle c)
    rwa [cos_arccos (by linarith only [hfrac]) ((div_le_iff₀ hplus).mpr (by linarith))] at h
  have hrep : a+c^2*b = c^2 + (1-c^2)*a := by linear_combination c^2 * hab
  have hlower : 2*c^2/(1+c) ≤ a+c^2*b := by
    rw [hrep]
    calc
      2*c^2/(1+c) = c^2 + (1-c^2)*(c/(1+c))^2 := by field_simp; ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (sq_le_sq₀ hfrac
        (hfrac.trans halow) |>.mpr halow) hs) _
  have hd : 0 < a+c^2*b := (div_pos (by positivity) hplus).trans_le hlower
  change c ≤ c/(a+c^2*b) ∧ c/(a+c^2*b) ≤ 49/40 ∧ _
  refine ⟨(le_div_iff₀ hd).mpr ?_, ?_, ?_⟩
  · apply mul_le_of_le_one_right hc0.le
    nlinarith only [hrep, mul_le_mul_of_nonneg_left ha1 hs]
  · calc
      c/(a+c^2*b) ≤ (1+c)/(2*c) :=
        (div_le_div_iff₀ hd (by linarith only [hc0])).mpr (by
          have := (div_le_iff₀ hplus).mp hlower
          linarith only [this])
      _ ≤ 49/40 := (div_le_iff₀ (by linarith only [hc0] : 0 < 2*c)).mpr (by linarith only [hc])
  · intro htπ
    have hπ : t < π := by linarith only [htα, triangleAngle_lt_three_pi_div_eight hc, pi_pos]
    have hcos := cos_nonpos_of_pi_div_two_le_of_le htπ (by linarith only [hπ, pi_pos])
    have htwo := cos_two_mul (t/2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at htwo
    have haHalf : a ≤ 1/2 := by linarith only [htwo, hcos]
    change 37/40 ≤ c/(a+c^2*b)
    apply (le_div_iff₀ hd).mpr
    nlinarith only [hrep, mul_le_mul_of_nonneg_left haHalf hs, hc,
      mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hc1)]

/-- The fluctuation of `partnerAngle c t + (43/40)t` between two angle values.
The tighter bound applies when both values are at least a right angle. -/
theorem partnerAngle_error {c l x y : ℝ} (hc : 69/100 < c) (hc1 : c ≤ 1) (hl : 0 ≤ l)
    (hx : x ∈ Set.Icc l (2*triangleAngle c)) (hy : y ∈ Set.Icc l (2*triangleAngle c)) :
    |partnerAngle c x - partnerAngle c y + (43/40)*(x-y)| ≤
      (if π/2 ≤ l then 3/20 else 39/100) * |x-y| := by
  let f (t : ℝ) := partnerAngle c t + (43/40)*t
  let f' (t : ℝ) := -angleRate c t + 43/40
  have hf (t) (ht : t ∈ Set.Icc l (2*triangleAngle c)) : HasDerivAt f (f' t) t := by
    have hπ : t < π := by
      linarith only [ht.2, triangleAngle_lt_three_pi_div_eight hc, pi_pos]
    simpa only [f, f', mul_one, Pi.add_def, id_eq] using
      (hasDerivAt_partnerAngle (c := c) (hl.trans ht.1) hπ).add
        ((hasDerivAt_id t).const_mul (43/40 : ℝ))
  have bound (t) (ht : t ∈ Set.Icc l (2*triangleAngle c)) :
      ‖f' t‖ ≤ (if π/2 ≤ l then 3/20 else 39/100) := by
    obtain ⟨hlo,hhi,hsharp⟩ := angleRate_bounds hc hc1 (hl.trans ht.1) ht.2
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [f']
    split
    next h => constructor <;> linarith only [hhi,hsharp (h.trans ht.1)]
    next => constructor <;> linarith only [hhi,hlo,hc]
  have h := (convex_Icc l (2*triangleAngle c)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt) bound hy hx
  simpa only [f, Real.norm_eq_abs, mul_sub, sub_add_sub_comm] using h

end LinePackings.ElevenRhombi
