module

public import LinePackings.Geometry.Convex.ConeRaySections
public import LinePackings.Geometry.Spherical.GnomonicDisplacement
import Mathlib.Tactic.Module

/-! # Complete cone sections in the actual gnomonic displacement chart

The chart preimage of a cone's unit section is its whole translated affine
slice. It is convex regardless of whether the pole is in that cone or the
whole unit section lies in the pole's hemisphere.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gnomonicTangent_cone_preimage (p : UnitSphere E) (C : PointedCone ℝ E) :
    (fun w : sphereTangentPlane p => ((gnomonicDisplacementHomeomorph p).symm w).val) ⁻¹'
        {z : UnitSphere E | z.val ∈ C} = {w : sphereTangentPlane p | p.val+w.val ∈ C} := by
  ext w
  change (NormedSpace.normalize (p.val+w.val) ∈ C) ↔ p.val+w.val ∈ C
  exact normalize_mem_pointedCone_iff C _

theorem convex_gnomonicTangent_cone_slice (p : UnitSphere E) (C : PointedCone ℝ E) :
    Convex ℝ {w : sphereTangentPlane p | p.val+w.val ∈ C} := by
  intro x hx y hy a b ha hb hab
  have h := C.convex hx hy ha hb hab
  have heq : p.val+(a • x+b • y).val = a • (p.val+x.val)+b • (p.val+y.val) := by
    simp only [Submodule.coe_add,Submodule.coe_smul]
    calc
      p.val+(a • x.val+b • y.val) = (a+b) • p.val+(a • x.val+b • y.val) := by rw [hab,one_smul]
      _ = a • (p.val+x.val)+b • (p.val+y.val) := by module
  change p.val+(a • x+b • y).val ∈ C
  exact heq.symm ▸ h

theorem convex_gnomonicTangent_cone_preimage (p : UnitSphere E) (C : PointedCone ℝ E) :
    Convex ℝ ((fun w : sphereTangentPlane p => ((gnomonicDisplacementHomeomorph p).symm w).val) ⁻¹'
      {z : UnitSphere E | z.val ∈ C}) := by
  rw [gnomonicTangent_cone_preimage]
  exact convex_gnomonicTangent_cone_slice p C

end LinePackings
