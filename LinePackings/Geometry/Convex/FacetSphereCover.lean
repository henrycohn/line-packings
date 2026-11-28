module

public import LinePackings.Geometry.Convex.FacetSphereCharts
public import LinePackings.Geometry.Convex.FacetSphereIntersections

/-! # The closed initial facet skeleton and its open complement

The skeleton is the union of every initial facet's frontier in the unit
sphere. It includes noncontact ridges. Its complement is the disjoint union
of the actual facet interiors; their union is dense in the whole sphere.
-/

public section

namespace LinePackings

variable {N : ℕ}

/-- The literal union of all sphere-relative initial facet frontiers. -/
@[expose] def initialFacetSkeleton (P : LinePacking 3 N) : Set (UnitSphere (Space 3)) :=
  ⋃ F ∈ contactCoreFacets P,
    frontier {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}

theorem univ_eq_union_sphere_normalize_contactCoreFacets (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    Set.univ = ⋃ F ∈ contactCoreFacets P,
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
  apply Set.Subset.antisymm
  · intro z _
    have hz : z.val ∈ ⋃ F ∈ contactCoreFacets P, NormedSpace.normalize '' F :=
      (sphere_eq_union_normalize_contactCoreFacets P hc hstar) ▸ z.property
    obtain ⟨F,hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hF,hz⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨F,Set.mem_iUnion.mpr ⟨hF,hz⟩⟩
  · exact Set.subset_univ _

theorem isClosed_initialFacetSkeleton (P : LinePacking 3 N) :
    IsClosed (initialFacetSkeleton P) :=
  (contactCoreFacets_finite P).isClosed_biUnion fun _ _ => isClosed_frontier

theorem interior_sphere_normalize_contactCoreFacet_subset_compl_skeleton (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} ⊆
      (initialFacetSkeleton P)ᶜ := by
  intro z hz hskel
  obtain ⟨G,hskel⟩ := Set.mem_iUnion.mp hskel
  obtain ⟨hG,hfront⟩ := Set.mem_iUnion.mp hskel
  by_cases heq : F = G
  · subst G
    exact hfront.2 hz
  · have hzG := (isCompact_sphere_normalize_contactCoreFacet P hc hstar hG).isClosed.frontier_subset hfront
    exact Set.disjoint_left.mp (disjoint_interior_sphere_normalize_contactCoreFacet P hc hstar hF hG heq) hz hzG

theorem compl_initialFacetSkeleton_eq_union_interiors (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    (initialFacetSkeleton P)ᶜ = ⋃ F ∈ contactCoreFacets P,
      interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
  apply Set.Subset.antisymm
  · intro z hz
    have hcover : z ∈ ⋃ F ∈ contactCoreFacets P,
        {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
      rw [← univ_eq_union_sphere_normalize_contactCoreFacets P hc hstar]
      trivial
    obtain ⟨F,hcover⟩ := Set.mem_iUnion.mp hcover
    obtain ⟨hF,hzF⟩ := Set.mem_iUnion.mp hcover
    have hint : z ∈ interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
      by_contra hn
      exact hz (Set.mem_iUnion.mpr ⟨F,Set.mem_iUnion.mpr ⟨hF,⟨subset_closure hzF,hn⟩⟩⟩)
    exact Set.mem_iUnion.mpr ⟨F,Set.mem_iUnion.mpr ⟨hF,hint⟩⟩
  · intro z hz
    obtain ⟨F,hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hF,hz⟩ := Set.mem_iUnion.mp hz
    exact interior_sphere_normalize_contactCoreFacet_subset_compl_skeleton P hc hstar hF hz

theorem isOpen_compl_initialFacetSkeleton (P : LinePacking 3 N) :
    IsOpen (initialFacetSkeleton P)ᶜ :=
  (isClosed_initialFacetSkeleton P).isOpen_compl

theorem dense_union_interiors_sphere_normalize_contactCoreFacets (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    Dense (⋃ F ∈ contactCoreFacets P,
      interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) := by
  intro z
  have hcover : z ∈ ⋃ F ∈ contactCoreFacets P,
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
    rw [← univ_eq_union_sphere_normalize_contactCoreFacets P hc hstar]
    trivial
  obtain ⟨F,hcover⟩ := Set.mem_iUnion.mp hcover
  obtain ⟨hF,hz⟩ := Set.mem_iUnion.mp hcover
  have hzcl : z ∈ closure (interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) := by
    rw [closure_interior_sphere_normalize_contactCoreFacet P hc hstar hF]
    exact hz
  apply closure_mono (fun y hy => Set.mem_iUnion.mpr ⟨F,Set.mem_iUnion.mpr ⟨hF,hy⟩⟩) hzcl

theorem dense_compl_initialFacetSkeleton (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    Dense (initialFacetSkeleton P)ᶜ := by
  rw [compl_initialFacetSkeleton_eq_union_interiors P hc hstar]
  exact dense_union_interiors_sphere_normalize_contactCoreFacets P hc hstar

end LinePackings
