module

public import LinePackings.Geometry.Convex.FacetBlocks
public import LinePackings.Geometry.Convex.FacetSphereIntersections

/-! # Structural topology of literal finite facet unions

Compactness, regular closure, and disjointness from a missing facet's
interior follow from the original facets. No block convexity or common
hemisphere is assumed in these structural statements.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem facetBlock_indices_finite (P : LinePacking 3 N) (J : Set (contactCoreFacets P)) : J.Finite := by
  let : Finite (contactCoreFacets P) := (contactCoreFacets_finite P).to_subtype
  exact Set.toFinite J

theorem isCompact_facetBlockSphere (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (J : Set (contactCoreFacets P)) :
    IsCompact (facetBlockSphere P J) :=
  (facetBlock_indices_finite P J).isCompact_biUnion fun F _ =>
    isCompact_sphere_normalize_contactCoreFacet P hc hstar F.property

theorem interior_facetBlockSphere_nonempty (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {J : Set (contactCoreFacets P)} (hne : J.Nonempty) : (interior (facetBlockSphere P J)).Nonempty := by
  obtain ⟨F,hF⟩ := hne
  exact (isPathConnected_interior_sphere_normalize_contactCoreFacet P hc hstar F.property).nonempty.mono
    (interior_mono (normalize_facet_subset_facetBlockSphere P hF))

theorem closure_interior_facetBlockSphere (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (J : Set (contactCoreFacets P)) :
    closure (interior (facetBlockSphere P J)) = facetBlockSphere P J := by
  apply Set.Subset.antisymm
  · exact closure_minimal interior_subset (isCompact_facetBlockSphere P hc hstar J).isClosed
  · intro z hz
    obtain ⟨F,hF,hz⟩ := (mem_facetBlockSphere P J z).mp hz
    have hzcl : z ∈ closure (interior
        {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F.val}) :=
      (closure_interior_sphere_normalize_contactCoreFacet P hc hstar F.property).symm ▸ hz
    exact closure_mono (interior_mono (normalize_facet_subset_facetBlockSphere P hF)) hzcl

theorem disjoint_facet_interior_facetBlockSphere (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {J : Set (contactCoreFacets P)} {G : contactCoreFacets P} (hG : G ∉ J) :
    Disjoint (interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val})
      (facetBlockSphere P J) := by
  apply Set.disjoint_left.mpr
  intro z hzG hzJ
  obtain ⟨F,hF,hzF⟩ := (mem_facetBlockSphere P J z).mp hzJ
  have hne : G.val ≠ F.val := fun h => hG ((Subtype.ext h).symm ▸ hF)
  exact Set.disjoint_left.mp
    (disjoint_interior_sphere_normalize_contactCoreFacet P hc hstar G.property F.property hne) hzG hzF

theorem disjoint_facetBlockSphere_interior_facet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {J : Set (contactCoreFacets P)} {G : contactCoreFacets P} (hG : G ∉ J) :
    Disjoint (interior (facetBlockSphere P J))
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val} := by
  apply Set.disjoint_left.mpr
  intro z hzJ hzG
  have hzcl : z ∈ closure (interior
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}) :=
    (closure_interior_sphere_normalize_contactCoreFacet P hc hstar G.property).symm ▸ hzG
  obtain ⟨w,hwJ,hwG⟩ := (mem_closure_iff.mp hzcl) _ isOpen_interior hzJ
  exact Set.disjoint_left.mp (disjoint_facet_interior_facetBlockSphere P hc hstar hG) hwG
    (interior_subset hwJ)

end LinePackings
