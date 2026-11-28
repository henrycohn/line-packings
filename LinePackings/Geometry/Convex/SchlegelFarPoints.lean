module

public import LinePackings.Geometry.Convex.SchlegelProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The far point lies in an actual active halfspace other than the front plane

Every support inequality is checked at the reciprocal-maximum parameter.
An attaining support has value exactly one, not merely a limiting value.
-/

public section

namespace LinePackings

theorem schlegel_far_point_mem_other_face {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : I → E →L[ℝ] ℝ) (i₀ : I) (v : E) (hv : 1 < a i₀ v)
    (hother : ∀ i, i ≠ i₀ → a i v < 1)
    (y : E) (hy : a i₀ y = 1) (m : ℝ) (hm : 0 < m) (hmle : m ≤ 1)
    (hbound : ∀ i, i ≠ i₀ → a i (y-v)/(1-a i v) ≤ m)
    (hmax : ∃ i, i ≠ i₀ ∧ a i (y-v)/(1-a i v) = m) :
    (∀ i, a i (v+m⁻¹ • (y-v)) ≤ 1) ∧
      ∃ i, i ≠ i₀ ∧ a i (v+m⁻¹ • (y-v)) = 1 := by
  have hminv : 0 < m⁻¹ := inv_pos.mpr hm
  have hinv : 1 ≤ m⁻¹ := by
    simpa only [inv_mul_cancel₀ (ne_of_gt hm),mul_one] using
      mul_le_mul_of_nonneg_left hmle hminv.le
  constructor
  · intro i
    by_cases hi : i = i₀
    · subst i
      have hp := mul_le_mul_of_nonneg_right hinv (sub_pos.mpr hv).le
      rw [map_add,map_smul,map_sub,smul_eq_mul,hy]
      linarith only [hp]
    · have hp := (div_le_iff₀ (sub_pos.mpr (hother i hi))).mp (hbound i hi)
      have hscaled := mul_le_mul_of_nonneg_left hp hminv.le
      rw [← mul_assoc,inv_mul_cancel₀ (ne_of_gt hm),one_mul] at hscaled
      rw [map_add,map_smul,smul_eq_mul]
      linarith only [hscaled]
  · obtain ⟨i,hi,hmi⟩ := hmax
    have heq := (div_eq_iff (ne_of_gt (sub_pos.mpr (hother i hi)))).mp hmi
    refine ⟨i,hi,?_⟩
    rw [map_add,map_smul,smul_eq_mul,heq,← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hm),one_mul]
    ring

end LinePackings
