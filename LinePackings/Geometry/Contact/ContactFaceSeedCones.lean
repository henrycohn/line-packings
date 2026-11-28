module

public import LinePackings.Geometry.Contact.ContactFaceConeGeometry

/-! # Whole face sections of the cone of any assigned original seed

The seed is retained explicitly. The literal cone union of its entire
reachable class has the original face as its open sphere section and the
whole sphere closure as its closed section.
-/

public section

namespace LinePackings

theorem contactFace_reachable_cone_sections {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    {F : contactCoreFacets P} (hF : F.val ∈ contactFaceFacets P x) :
    let R := {G : contactCoreFacets P | (facetComplementGraph P).Reachable F G}
    {z : UnitSphere (Space 3) | z.val ∈ facetBlockCone P R} = closure (contactFace P x) ∧
      {z : UnitSphere (Space 3) | z.val ∈ interior (facetBlockCone P R)} = contactFace P x := by
  let R := {G : contactCoreFacets P | (facetComplementGraph P).Reachable F G}
  have hcl := closure_contactFace_eq_union_reachable_facets P hc hstar x hF
  change closure (contactFace P x) = facetBlockSphere P R at hcl
  have hconv : Convex ℝ (facetBlockCone P R) := (reachable_facetBlock_geometry P hc hstar F).1
  let C := PointedCone.hull ℝ (facetBlockCone P R)
  have hC : (C : Set (Space 3)) = facetBlockCone P R :=
    coneHull_facetBlockCone P ⟨F,SimpleGraph.Reachable.rfl⟩ hconv
  have hsection : {z : UnitSphere (Space 3) | z.val ∈ facetBlockCone P R} = closure (contactFace P x) :=
    (facetBlockCone_unit_section P R).trans hcl.symm
  change _ ∧ _
  refine ⟨hsection,?_⟩
  have hint : interior {z : UnitSphere (Space 3) | z.val ∈ C} = contactFace P x := by
    change interior ((Subtype.val : UnitSphere (Space 3) → Space 3) ⁻¹' (C : Set (Space 3))) = _
    rw [hC]
    change interior {z : UnitSphere (Space 3) | z.val ∈ facetBlockCone P R} = _
    rw [hsection,interior_closure_contactFace P hc hstar x]
  ext z
  constructor
  · intro hz
    have hzC : z.val ∈ interior (C : Set (Space 3)) := hC.symm ▸ hz
    exact hint ▸ sphere_mem_interior_cone_section C hzC
  · intro hz
    have hzC := mem_interior_pointedCone_of_sphere_interior C (hint.symm ▸ hz)
    rwa [hC] at hzC

end LinePackings
