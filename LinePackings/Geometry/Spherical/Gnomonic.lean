module

public import LinePackings.Geometry.Spherical.UnitSphere
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gnomonic projection on its actual positive hemisphere

The pole is a unit vector. The domain is the sphere-relative open positive
hemisphere, and the target is the actual affine hyperplane with inner product
one. Both maps have their full source meanings; no value is supplied outside
these carriers.
-/

@[expose] public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev OpenHemisphere (p : UnitSphere E) := {x : UnitSphere E // 0 < inner ℝ p.val x.val}

abbrev GnomonicPlane (p : UnitSphere E) := {z : E // inner ℝ p.val z = 1}

theorem gnomonicPlane_ne_zero (p : UnitSphere E) (z : GnomonicPlane p) : z.val ≠ 0 := by
  intro h
  have hz := z.property
  rw [h,inner_zero_right] at hz
  norm_num at hz

noncomputable def gnomonicProjection (p : UnitSphere E) (x : OpenHemisphere p) : GnomonicPlane p :=
  ⟨(inner ℝ p.val x.val.val)⁻¹ • x.val.val,by
    rw [real_inner_smul_right,inv_mul_cancel₀ (ne_of_gt x.property)]⟩

noncomputable def gnomonicNormalization (p : UnitSphere E) (z : GnomonicPlane p) : OpenHemisphere p :=
  ⟨⟨NormedSpace.normalize z.val,by
    simpa only [mem_sphere_zero_iff_norm] using
      NormedSpace.norm_normalize (gnomonicPlane_ne_zero p z)⟩,by
    change 0 < inner ℝ p.val (‖z.val‖⁻¹ • z.val)
    rw [real_inner_smul_right,z.property,mul_one]
    exact inv_pos.mpr (norm_pos_iff.mpr (gnomonicPlane_ne_zero p z))⟩

theorem gnomonicProjection_val (p : UnitSphere E) (x : OpenHemisphere p) :
    (gnomonicProjection p x).val = (inner ℝ p.val x.val.val)⁻¹ • x.val.val := rfl

theorem gnomonicNormalization_val (p : UnitSphere E) (z : GnomonicPlane p) :
    (gnomonicNormalization p z).val.val = NormedSpace.normalize z.val := rfl

theorem inner_gnomonicNormalization (p : UnitSphere E) (z : GnomonicPlane p) :
    inner ℝ p.val (gnomonicNormalization p z).val.val = ‖z.val‖⁻¹ := by
  rw [gnomonicNormalization_val,NormedSpace.normalize,real_inner_smul_right,z.property,mul_one]

theorem gnomonicNormalization_projection (p : UnitSphere E) (x : OpenHemisphere p) :
    gnomonicNormalization p (gnomonicProjection p x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  change NormedSpace.normalize ((inner ℝ p.val x.val.val)⁻¹ • x.val.val) = x.val.val
  rw [NormedSpace.normalize_smul_of_pos (inv_pos.mpr x.property),
    NormedSpace.normalize_eq_self_of_norm_eq_one (unitSphere_norm x.val)]

theorem gnomonicProjection_normalization (p : UnitSphere E) (z : GnomonicPlane p) :
    gnomonicProjection p (gnomonicNormalization p z) = z := by
  apply Subtype.ext
  rw [gnomonicProjection_val,inner_gnomonicNormalization,inv_inv,gnomonicNormalization_val]
  exact NormedSpace.norm_smul_normalize z.val

theorem continuous_gnomonicProjection (p : UnitSphere E) : Continuous (gnomonicProjection p) := by
  have hv : Continuous (fun x : OpenHemisphere p => x.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hi : Continuous (fun x : OpenHemisphere p => inner ℝ p.val x.val.val) :=
    continuous_const.inner hv
  exact ((hi.inv₀ (fun x => ne_of_gt x.property)).smul hv).subtype_mk _

theorem continuous_gnomonicNormalization (p : UnitSphere E) : Continuous (gnomonicNormalization p) := by
  have hv : Continuous (fun z : GnomonicPlane p => z.val) := continuous_subtype_val
  have hn : Continuous (fun z : GnomonicPlane p => NormedSpace.normalize z.val) :=
    (hv.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (gnomonicPlane_ne_zero p z))).smul hv
  exact (hn.subtype_mk _).subtype_mk _

noncomputable def gnomonicHomeomorph (p : UnitSphere E) : OpenHemisphere p ≃ₜ GnomonicPlane p where
  toFun := gnomonicProjection p
  invFun := gnomonicNormalization p
  left_inv := gnomonicNormalization_projection p
  right_inv := gnomonicProjection_normalization p
  continuous_toFun := continuous_gnomonicProjection p
  continuous_invFun := continuous_gnomonicNormalization p

theorem gnomonicHomeomorph_apply (p : UnitSphere E) (x : OpenHemisphere p) :
    gnomonicHomeomorph p x = gnomonicProjection p x := rfl

theorem gnomonicHomeomorph_symm_apply (p : UnitSphere E) (z : GnomonicPlane p) :
    (gnomonicHomeomorph p).symm z = gnomonicNormalization p z := rfl

theorem isOpen_hemisphere (p : UnitSphere E) :
    IsOpen {x : UnitSphere E | 0 < inner ℝ p.val x.val} :=
  isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)

theorem self_mem_hemisphere (p : UnitSphere E) : 0 < inner ℝ p.val p.val := by
  rw [real_inner_self_eq_norm_sq,unitSphere_norm,one_pow]
  norm_num

end LinePackings
