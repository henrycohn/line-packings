module

public import LinePackings.Geometry.Convex.ConeChartSlices
public import LinePackings.Geometry.Convex.FacetSphereCharts

/-! # Actual facet cones have exactly their whole normalized unit sections

Only convexity and nonemptiness of the actual facet are needed for the
section identity. The endpoint-centered chart filters whichever part lies
in its hemisphere; no whole-facet hemisphere hypothesis is added.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactCoreFacet_cone_unit_section (P : LinePacking 3 N)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    {z : UnitSphere (Space 3) | z.val ∈ PointedCone.hull ℝ F} =
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} :=
  sphere_coneHull_eq_normalize_image hF.2.1 (contactCoreFacet_convex P hF)

theorem gnomonicTangent_facet_preimage (P : LinePacking 3 N)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (p : UnitSphere (Space 3)) :
    (fun w : sphereTangentPlane p => ((gnomonicDisplacementHomeomorph p).symm w).val) ⁻¹'
        {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} =
      {w : sphereTangentPlane p | p.val+w.val ∈ PointedCone.hull ℝ F} := by
  rw [← contactCoreFacet_cone_unit_section P hF]
  exact gnomonicTangent_cone_preimage p (PointedCone.hull ℝ F)

theorem convex_gnomonicTangent_facet_preimage (P : LinePacking 3 N)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (p : UnitSphere (Space 3)) :
    Convex ℝ ((fun w : sphereTangentPlane p => ((gnomonicDisplacementHomeomorph p).symm w).val) ⁻¹'
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) := by
  rw [gnomonicTangent_facet_preimage P hF p]
  exact convex_gnomonicTangent_cone_slice p (PointedCone.hull ℝ F)

theorem convex_gnomonicTangent_facet_interior_preimage (P : LinePacking 3 N)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (p : UnitSphere (Space 3)) :
    Convex ℝ ((fun w : sphereTangentPlane p => ((gnomonicDisplacementHomeomorph p).symm w).val) ⁻¹'
      interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) := by
  have hm := isOpenEmbedding_gnomonicTangentNormalization p
  rw [hm.isOpenMap.preimage_interior_eq_interior_preimage hm.continuous]
  exact (convex_gnomonicTangent_facet_preimage P hF p).interior

end LinePackings
