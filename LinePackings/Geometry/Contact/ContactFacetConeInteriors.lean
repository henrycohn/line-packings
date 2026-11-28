module

public import LinePackings.Geometry.Convex.ConeSectionInteriors
public import LinePackings.Geometry.Contact.ContactFacetConeSections
public import LinePackings.Geometry.Convex.FacetSeparatingPlanes

/-! # The ambient interior of an original facet cone

An actual normalized support excludes the origin from the cone interior.
The nonempty sphere interior supplies a nonempty ambient interior.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem zero_not_mem_interior_contactCoreFacet_cone (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    (0 : Space 3) ∉ interior (PointedCone.hull ℝ F : Set (Space 3)) := by
  obtain ⟨f,hf,_,hface⟩ := contactCoreFacet_support P hc hstar hF
  apply zero_not_mem_interior_pointedCone_of_nonneg _ f hf
  apply linear_nonneg_on_coneHull f.toLinearMap
  intro x hx
  have hfx : f x = 1 := by rw [hface] at hx; exact hx.2
  change 0 ≤ f x
  rw [hfx]
  exact zero_le_one

theorem interior_contactCoreFacet_cone_nonempty (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    (interior (PointedCone.hull ℝ F : Set (Space 3))).Nonempty := by
  apply interior_pointedCone_nonempty_of_sphere_interior
  rw [contactCoreFacet_cone_unit_section P hF]
  exact (isPathConnected_interior_sphere_normalize_contactCoreFacet P hc hstar hF).nonempty

end LinePackings
