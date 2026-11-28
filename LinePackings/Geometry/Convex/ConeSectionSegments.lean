module

public import LinePackings.Geometry.Convex.ConeSectionInteriors
public import LinePackings.Geometry.Spherical.SphericalSegments

/-! # Whole spherical segments in cone sections and their interiors

Positive radial scaling identifies sphere-interior points with ambient
cone-interior points. At least one coefficient of a unit segment point is
positive, so the complete segment remains in the cone interior as well.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sphericalSegment_subset_pointedCone (C : PointedCone ℝ E) {p q : E}
    (hp : p ∈ C) (hq : q ∈ C) : sphericalSegment p q ⊆ (C : Set E) := by
  rintro z ⟨_,a,b,ha,hb,rfl⟩
  exact C.add_mem (C.smul_mem ha hp) (C.smul_mem hb hq)

theorem sphericalSegment_subset_interior_pointedCone (C : PointedCone ℝ E) {p q : E}
    (hp : p ∈ interior (C : Set E)) (hq : q ∈ interior (C : Set E)) :
    sphericalSegment p q ⊆ interior (C : Set E) := by
  rintro z ⟨hz,a,b,ha,hb,rfl⟩
  by_cases ha0 : a = 0
  · have hbpos : 0 < b := lt_of_le_of_ne hb (by
      intro hb0
      rw [ha0,← hb0,zero_smul,zero_add,zero_smul,norm_zero] at hz
      exact zero_ne_one hz)
    simpa only [ha0,zero_smul,zero_add] using smul_mem_interior_pointedCone C hbpos hq
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    exact add_mem_interior_pointedCone C (smul_mem_interior_pointedCone C hapos hp)
      (C.smul_mem hb (interior_subset hq))

end LinePackings
