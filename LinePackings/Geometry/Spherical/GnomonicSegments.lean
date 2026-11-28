module

public import LinePackings.Geometry.Spherical.Gnomonic
public import LinePackings.Geometry.Spherical.SphericalSegments
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gnomonic projection carries entire spherical segments to straight segments -/

@[expose] public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sphericalSegment_inner_pos (p : UnitSphere E) (x y : OpenHemisphere p)
    {z : E} (hz : z ∈ sphericalSegment x.val.val y.val.val) : 0 < inner ℝ p.val z := by
  obtain ⟨hz,a,b,ha,hb,heq⟩ := hz
  have hsum : 0 < a+b := by
    by_contra! h
    have ha0 : a = 0 := by linarith only [ha,hb,h]
    have hb0 : b = 0 := by linarith only [ha,hb,h]
    simp only [heq,ha0,hb0,zero_smul,zero_add,norm_zero] at hz
    norm_num at hz
  have hm := lt_min x.property y.property
  have hp := mul_pos hsum hm
  have ha' := mul_le_mul_of_nonneg_left
    (min_le_left (inner ℝ p.val x.val.val) (inner ℝ p.val y.val.val)) ha
  have hb' := mul_le_mul_of_nonneg_left
    (min_le_right (inner ℝ p.val x.val.val) (inner ℝ p.val y.val.val)) hb
  rw [heq,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  nlinarith only [hp,ha',hb']

noncomputable def hemisphereSphericalSegment (p : UnitSphere E) (x y : OpenHemisphere p) :
    Set (OpenHemisphere p) := {z | z.val.val ∈ sphericalSegment x.val.val y.val.val}

theorem image_hemisphereSphericalSegment (p : UnitSphere E) (x y : OpenHemisphere p) :
    (fun z : OpenHemisphere p => z.val.val) '' hemisphereSphericalSegment p x y =
      sphericalSegment x.val.val y.val.val := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hw
  · intro hz
    let w : OpenHemisphere p := ⟨⟨z,by simpa only [mem_sphere_zero_iff_norm] using hz.1⟩,
      sphericalSegment_inner_pos p x y hz⟩
    exact ⟨w,hz,rfl⟩

theorem gnomonicProjection_image_segment (p : UnitSphere E) (x y : OpenHemisphere p) :
    gnomonicProjection p '' hemisphereSphericalSegment p x y =
      {z : GnomonicPlane p | z.val ∈ segment ℝ (gnomonicProjection p x).val (gnomonicProjection p y).val} := by
  ext z
  constructor
  · rintro ⟨w,⟨_,a,b,ha,hb,heq⟩,rfl⟩
    have hw : inner ℝ p.val w.val.val = a*inner ℝ p.val x.val.val+b*inner ℝ p.val y.val.val := by
      rw [heq,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    refine ⟨a*inner ℝ p.val x.val.val/inner ℝ p.val w.val.val,
      b*inner ℝ p.val y.val.val/inner ℝ p.val w.val.val,
      div_nonneg (mul_nonneg ha x.property.le) w.property.le,
      div_nonneg (mul_nonneg hb y.property.le) w.property.le,?_,?_⟩
    · rw [← add_div,← hw,div_self (ne_of_gt w.property)]
    · have ha' : (a*inner ℝ p.val x.val.val/inner ℝ p.val w.val.val)*(inner ℝ p.val x.val.val)⁻¹ =
          (inner ℝ p.val w.val.val)⁻¹*a := by
        field_simp [ne_of_gt x.property,ne_of_gt w.property]
      have hb' : (b*inner ℝ p.val y.val.val/inner ℝ p.val w.val.val)*(inner ℝ p.val y.val.val)⁻¹ =
          (inner ℝ p.val w.val.val)⁻¹*b := by
        field_simp [ne_of_gt y.property,ne_of_gt w.property]
      rw [gnomonicProjection_val,gnomonicProjection_val,gnomonicProjection_val,
        smul_smul,smul_smul,ha',hb',heq,smul_add,smul_smul,smul_smul]
  · rintro ⟨a,b,ha,hb,_,heq⟩
    refine ⟨gnomonicNormalization p z,?_,gnomonicProjection_normalization p z⟩
    change NormedSpace.normalize z.val ∈ sphericalSegment x.val.val y.val.val
    refine ⟨NormedSpace.norm_normalize (gnomonicPlane_ne_zero p z),
      ‖z.val‖⁻¹*(a*(inner ℝ p.val x.val.val)⁻¹),
      ‖z.val‖⁻¹*(b*(inner ℝ p.val y.val.val)⁻¹),
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg ha (inv_nonneg.mpr x.property.le)),
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg hb (inv_nonneg.mpr y.property.le)),?_⟩
    rw [NormedSpace.normalize,← heq,gnomonicProjection_val,gnomonicProjection_val]
    simp only [smul_add,smul_smul]

end LinePackings
