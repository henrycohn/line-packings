module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp

/-! # Positive linear sections carry entire straight segments onto straight segments

Both inclusions are explicit: the forward weights multiply by the positive
endpoint heights, and the reverse weights divide by those same heights.
-/

public section

namespace LinePackings

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem linearMap_pos_on_segment (f : E →ₗ[ℝ] ℝ) (x y : E)
    (hx : 0 < f x) (hy : 0 < f y) {z : E} (hz : z ∈ segment ℝ x y) : 0 < f z := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact (convex_Ioi (0 : ℝ)) hx hy ha hb hab

theorem linearSection_image_segment (f : E →ₗ[ℝ] ℝ) (x y : E)
    (hx : 0 < f x) (hy : 0 < f y) :
    (fun z : E => (f z)⁻¹ • z) '' segment ℝ x y =
      segment ℝ ((f x)⁻¹ • x) ((f y)⁻¹ • y) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    have hp : 0 < f w := linearMap_pos_on_segment f x y hx hy hw
    obtain ⟨a,b,ha,hb,hab,heq⟩ := hw
    have hf : f w = a*f x+b*f y := by
      rw [← heq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    refine ⟨a*f x/f w,b*f y/f w,
      div_nonneg (mul_nonneg ha hx.le) hp.le,
      div_nonneg (mul_nonneg hb hy.le) hp.le,?_,?_⟩
    · rw [← add_div,← hf,div_self (ne_of_gt hp)]
    · change (a*f x/f w) • ((f x)⁻¹ • x)+(b*f y/f w) • ((f y)⁻¹ • y) = (f w)⁻¹ • w
      have ha' : (a*f x/f w)*(f x)⁻¹ = (f w)⁻¹*a := by field_simp [ne_of_gt hx,ne_of_gt hp]
      have hb' : (b*f y/f w)*(f y)⁻¹ = (f w)⁻¹*b := by field_simp [ne_of_gt hy,ne_of_gt hp]
      rw [smul_smul,smul_smul,ha',hb',← heq,smul_add,smul_smul,smul_smul]
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    let w := a • ((f x)⁻¹ • x)+b • ((f y)⁻¹ • y)
    let c := a*(f x)⁻¹+b*(f y)⁻¹
    have hc : 0 < c := (convex_Ioi (0 : ℝ)) (inv_pos.mpr hx) (inv_pos.mpr hy) ha hb hab
    have hw : f w = 1 := by
      simp only [w,map_add,map_smul,smul_eq_mul,inv_mul_cancel₀ (ne_of_gt hx),
        inv_mul_cancel₀ (ne_of_gt hy),mul_one,hab]
    refine ⟨c⁻¹ • w,?_,?_⟩
    · refine ⟨c⁻¹*(a*(f x)⁻¹),c⁻¹*(b*(f y)⁻¹),
        mul_nonneg (inv_pos.mpr hc).le (mul_nonneg ha (inv_pos.mpr hx).le),
        mul_nonneg (inv_pos.mpr hc).le (mul_nonneg hb (inv_pos.mpr hy).le),?_,?_⟩
      · rw [← mul_add,show a*(f x)⁻¹+b*(f y)⁻¹ = c from rfl,inv_mul_cancel₀ (ne_of_gt hc)]
      · simp only [w,smul_add,smul_smul]
    · change (f (c⁻¹ • w))⁻¹ • (c⁻¹ • w) = w
      rw [map_smul,smul_eq_mul,hw,mul_one,inv_inv,smul_smul,
        mul_inv_cancel₀ (ne_of_gt hc),one_smul]

end LinePackings
