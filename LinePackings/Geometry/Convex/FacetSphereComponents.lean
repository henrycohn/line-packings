module

public import LinePackings.Geometry.Convex.FacetSphereCover
public import LinePackings.Geometry.Topology.OpenPartitionComponents

/-! # Components of the complement of the initial facet skeleton

Each component is one entire initial facet interior. This is a statement
about the initial hull decomposition, before any noncontact edge is deleted.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem connectedComponentIn_compl_initialFacetSkeleton (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) {x : UnitSphere (Space 3)}
    (hx : x ∈ interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) :
    connectedComponentIn (initialFacetSkeleton P)ᶜ x =
      interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
  let U (G : contactCoreFacets P) : Set (UnitSphere (Space 3)) :=
    interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}
  have hcover : (⋃ G, U G) = (initialFacetSkeleton P)ᶜ := by
    rw [compl_initialFacetSkeleton_eq_union_interiors P hc hstar]
    exact Set.iUnion_subtype _ _
  have hdis : Pairwise fun F G => Disjoint (U F) (U G) := by
    intro G H hne
    exact pairwise_disjoint_interiors_sphere_normalize_contactCoreFacets P hc hstar
      G.property H.property (fun heq => hne (Subtype.ext heq))
  have h := connectedComponentIn_iUnion_of_isOpen_pairwise_disjoint U (fun _ => isOpen_interior)
    hdis (fun G => (isPathConnected_interior_sphere_normalize_contactCoreFacet P hc hstar G.property).isConnected.isPreconnected)
    ⟨F,hF⟩ hx
  rwa [hcover] at h

theorem existsUnique_contactCoreFacet_of_mem_compl_initialFacetSkeleton (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {x : UnitSphere (Space 3)} (hx : x ∈ (initialFacetSkeleton P)ᶜ) :
    ∃! F : Set (Space 3), F ∈ contactCoreFacets P ∧
      x ∈ interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
  rw [compl_initialFacetSkeleton_eq_union_interiors P hc hstar] at hx
  obtain ⟨F,hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hF,hx⟩ := Set.mem_iUnion.mp hx
  refine ⟨F,⟨hF,hx⟩,?_⟩
  rintro G ⟨hG,hxG⟩
  by_contra hne
  exact Set.disjoint_left.mp
    (pairwise_disjoint_interiors_sphere_normalize_contactCoreFacets P hc hstar hG hF hne) hxG hx

theorem exists_contactCoreFacet_component_closure (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {x : UnitSphere (Space 3)} (hx : x ∈ (initialFacetSkeleton P)ᶜ) :
    ∃ F ∈ contactCoreFacets P,
      connectedComponentIn (initialFacetSkeleton P)ᶜ x =
        interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} ∧
      closure (connectedComponentIn (initialFacetSkeleton P)ᶜ x) =
        {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
  obtain ⟨F,⟨hF,hxF⟩,_⟩ := existsUnique_contactCoreFacet_of_mem_compl_initialFacetSkeleton P hc hstar hx
  have hcomp := connectedComponentIn_compl_initialFacetSkeleton P hc hstar hF hxF
  refine ⟨F,hF,hcomp,?_⟩
  rw [hcomp,closure_interior_sphere_normalize_contactCoreFacet P hc hstar hF]

end LinePackings
