module

public import LinePackings.Geometry.Spherical.Gnomonic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

/-! # The actual tangent vector space and gnomonic displacement chart

Subtracting the unit pole identifies its whole height-one affine plane
with its orthogonal tangent subspace. Composing with the existing gnomonic
homeomorphism gives the complete displacement chart and its literal inverse.
-/

@[expose] public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The full orthogonal tangent vector subspace at a unit sphere point. -/
noncomputable def sphereTangentPlane (p : UnitSphere E) : Submodule ℝ E := (ℝ ∙ p.val)ᗮ

theorem mem_sphereTangentPlane (p : UnitSphere E) (w : E) :
    w ∈ sphereTangentPlane p ↔ inner ℝ p.val w = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

noncomputable def gnomonicPlaneDisplacement (p : UnitSphere E) :
    GnomonicPlane p ≃ₜ sphereTangentPlane p where
  toFun z := ⟨z.val-p.val,by
    apply (mem_sphereTangentPlane p _).mpr
    rw [inner_sub_right,z.property,real_inner_self_eq_norm_sq,unitSphere_norm,one_pow,sub_self]⟩
  invFun w := ⟨p.val+w.val,by
    rw [inner_add_right,real_inner_self_eq_norm_sq,unitSphere_norm,one_pow,
      (mem_sphereTangentPlane p w.val).mp w.property,add_zero]⟩
  left_inv z := by
    apply Subtype.ext
    change p.val+(z.val-p.val) = z.val
    abel
  right_inv w := by
    apply Subtype.ext
    change p.val+w.val-p.val = w.val
    abel
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem gnomonicPlaneDisplacement_val (p : UnitSphere E) (z : GnomonicPlane p) :
    (gnomonicPlaneDisplacement p z).val = z.val-p.val := rfl

theorem gnomonicPlaneDisplacement_symm_val (p : UnitSphere E) (w : sphereTangentPlane p) :
    ((gnomonicPlaneDisplacement p).symm w).val = p.val+w.val := rfl

noncomputable def gnomonicDisplacementHomeomorph (p : UnitSphere E) :
    OpenHemisphere p ≃ₜ sphereTangentPlane p :=
  (gnomonicHomeomorph p).trans (gnomonicPlaneDisplacement p)

theorem gnomonicDisplacementHomeomorph_val (p : UnitSphere E) (z : OpenHemisphere p) :
    (gnomonicDisplacementHomeomorph p z).val = (inner ℝ p.val z.val.val)⁻¹ • z.val.val-p.val := rfl

theorem gnomonicDisplacementHomeomorph_symm_val (p : UnitSphere E) (w : sphereTangentPlane p) :
    ((gnomonicDisplacementHomeomorph p).symm w).val.val = NormedSpace.normalize (p.val+w.val) := rfl

theorem gnomonicDisplacementHomeomorph_self (p : UnitSphere E) :
    gnomonicDisplacementHomeomorph p ⟨p,self_mem_hemisphere p⟩ = 0 := by
  apply Subtype.ext
  rw [gnomonicDisplacementHomeomorph_val]
  change (inner ℝ p.val p.val)⁻¹ • p.val-p.val = 0
  rw [real_inner_self_eq_norm_sq,unitSphere_norm,one_pow,inv_one,one_smul,sub_self]

theorem gnomonicDisplacementHomeomorph_symm_zero (p : UnitSphere E) :
    (gnomonicDisplacementHomeomorph p).symm 0 = ⟨p,self_mem_hemisphere p⟩ := by
  rw [← gnomonicDisplacementHomeomorph_self p]
  exact (gnomonicDisplacementHomeomorph p).symm_apply_apply _

theorem isOpenEmbedding_gnomonicTangentNormalization (p : UnitSphere E) :
    Topology.IsOpenEmbedding (fun w : sphereTangentPlane p =>
      ((gnomonicDisplacementHomeomorph p).symm w).val) := by
  have h := (isOpen_hemisphere p).isOpenEmbedding_subtypeVal.comp
    (gnomonicDisplacementHomeomorph p).symm.isOpenEmbedding
  exact h

theorem range_gnomonicTangentNormalization (p : UnitSphere E) :
    Set.range (fun w : sphereTangentPlane p => ((gnomonicDisplacementHomeomorph p).symm w).val) =
      {z : UnitSphere E | 0 < inner ℝ p.val z.val} := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    exact ((gnomonicDisplacementHomeomorph p).symm w).property
  · intro hz
    refine ⟨gnomonicDisplacementHomeomorph p ⟨z,hz⟩,?_⟩
    exact congrArg Subtype.val ((gnomonicDisplacementHomeomorph p).symm_apply_apply _)

end LinePackings
