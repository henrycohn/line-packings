module

public import LinePackings.Geometry.Convex.SchlegelProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact reciprocal-ray and support-ratio identities

An active other support recovers the entire ray parameter. These formulas
prove both inverses of central projection on the full closed facet patch.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem schlegel_projection_far_point (f : E →L[ℝ] ℝ) (v : E)
    (hv : 1 < f v) (y : E) (hy : f y = 1) (m : ℝ) (hm : 0 < m) :
    let x := v+m⁻¹ • (y-v)
    v+((f v-1)/(f v-f x)) • (x-v) = y := by
  let x := v+m⁻¹ • (y-v)
  have hx : f x = f v+m⁻¹*(1-f v) := by
    simp only [x,map_add,map_smul,map_sub,smul_eq_mul,hy]
  have hden : f v-f x = m⁻¹*(f v-1) := by rw [hx]; ring
  have hr : (f v-1)/(f v-f x) = m := by
    rw [hden]
    field_simp [ne_of_gt hm,ne_of_gt (sub_pos.mpr hv)]
  change v+((f v-1)/(f v-f x)) • (x-v) = y
  rw [hr]
  simp only [x,add_sub_cancel_left,smul_smul,mul_inv_cancel₀ (ne_of_gt hm),one_smul,
    add_sub_cancel]

theorem schlegel_support_ratio_le (g : E →L[ℝ] ℝ) (v : E) (hv : g v < 1)
    (r : ℝ) (hr : 0 ≤ r) (x : E) (hx : g x ≤ 1) :
    g ((v+r • (x-v))-v)/(1-g v) ≤ r := by
  rw [add_sub_cancel_left,map_smul,map_sub,smul_eq_mul]
  apply (div_le_iff₀ (sub_pos.mpr hv)).mpr
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx _) hr

theorem schlegel_support_ratio_eq (g : E →L[ℝ] ℝ) (v : E) (hv : g v < 1)
    (r : ℝ) (x : E) (hx : g x = 1) :
    g ((v+r • (x-v))-v)/(1-g v) = r := by
  rw [add_sub_cancel_left,map_smul,map_sub,smul_eq_mul,hx]
  exact mul_div_cancel_right₀ r (ne_of_gt (sub_pos.mpr hv))

end LinePackings
