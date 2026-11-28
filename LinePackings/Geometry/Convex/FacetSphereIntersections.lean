module

public import LinePackings.Geometry.Convex.FacetSphereBoundary
public import LinePackings.Geometry.Contact.ContactFacetBoundaryLookup
public import LinePackings.Geometry.Convex.FacetRadialIntersections

/-! # Distinct initial facet images meet only on their sphere frontiers

Complete core-vertex and exposed-edge lookup puts every possible raw
intersection in both intrinsic frontiers. Global radial injectivity then
transports this statement to the unit sphere, including the entire shared arc.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem corePoint_mem_intrinsicFrontier_contactCoreFacet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P)
    {p : Space 3} (hp : p ∈ contactCorePoints P ∩ F) :
    p ∈ intrinsicFrontier ℝ F := by
  obtain ⟨n,_,v,_,hrange,_,_,hfront,_⟩ :=
    exists_contactCoreFacet_cyclic_boundary_with_lookup P hc hstar hF
  obtain ⟨i,rfl⟩ := hrange.symm ▸ hp
  rw [hfront]
  exact Set.mem_iUnion.mpr ⟨i,left_mem_segment ℝ (v i) (v (finRotate n i))⟩

theorem exposed_coreChord_subset_intrinsicFrontier_contactCoreFacet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P)
    {p q : Space 3} (hp : p ∈ contactCorePoints P) (hq : q ∈ contactCorePoints P)
    (hpq : p ≠ q) (he : IsExposed ℝ F (segment ℝ p q)) :
    segment ℝ p q ⊆ intrinsicFrontier ℝ F := by
  obtain ⟨n,_,v,_,_,_,hlookup,hfront,_⟩ :=
    exists_contactCoreFacet_cyclic_boundary_with_lookup P hc hstar hF
  have hpF := he.subset (left_mem_segment ℝ p q)
  have hqF := he.subset (right_mem_segment ℝ p q)
  obtain ⟨i,hi⟩ := (hlookup p ⟨hp,hpF⟩ q ⟨hq,hqF⟩).mp ⟨hpq,he⟩
  rw [hfront]
  rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Set.subset_iUnion_of_subset i Set.Subset.rfl
  · rw [segment_symm]
    exact Set.subset_iUnion_of_subset i Set.Subset.rfl

theorem contactCoreFacet_inter_subset_intrinsicFrontiers (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hne : F ≠ G) :
    F ∩ G ⊆ intrinsicFrontier ℝ F ∩ intrinsicFrontier ℝ G := by
  rcases contactCoreFacet_inter_trichotomy P hc hstar hF hG hne with
    hempty | ⟨p,hp,hpoint⟩ | ⟨p,hp,q,hq,hpq,hseg⟩
  · rw [hempty]
    exact Set.empty_subset _
  · intro x hx
    have hxp : x = p := by simpa only [hpoint,Set.mem_singleton_iff] using hx
    subst x
    exact ⟨corePoint_mem_intrinsicFrontier_contactCoreFacet P hc hstar hF ⟨hp,hx.1⟩,
      corePoint_mem_intrinsicFrontier_contactCoreFacet P hc hstar hG ⟨hp,hx.2⟩⟩
  · have he := hF.1.inter hG.1
    have heF := he.mono hF.1.subset Set.inter_subset_left
    have heG := he.mono hG.1.subset Set.inter_subset_right
    rw [hseg] at heF heG ⊢
    exact Set.subset_inter
      (exposed_coreChord_subset_intrinsicFrontier_contactCoreFacet P hc hstar hF hp hq hpq heF)
      (exposed_coreChord_subset_intrinsicFrontier_contactCoreFacet P hc hstar hG hp hq hpq heG)

theorem sphere_normalize_contactCoreFacet_inter_subset_frontiers (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hne : F ≠ G) :
    {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} ∩
        {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G} ⊆
      frontier {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} ∩
        frontier {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G} := by
  intro z hz
  have hraw : z.val ∈ (NormedSpace.normalize '' F) ∩ (NormedSpace.normalize '' G) := hz
  rw [normalize_contactCoreFacet_inter P hc hstar hF hG] at hraw
  obtain ⟨x,hx,hxz⟩ := hraw
  have hboth := contactCoreFacet_inter_subset_intrinsicFrontiers P hc hstar hF hG hne hx
  rw [frontier_normalize_contactCoreFacet P hc hstar hF,
    frontier_normalize_contactCoreFacet P hc hstar hG]
  exact ⟨⟨x,hboth.1,hxz⟩,⟨x,hboth.2,hxz⟩⟩

theorem disjoint_interior_sphere_normalize_contactCoreFacet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hne : F ≠ G) :
    Disjoint (interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F})
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G} := by
  apply Set.disjoint_left.mpr
  intro z hzF hzG
  have hfront := (sphere_normalize_contactCoreFacet_inter_subset_frontiers P hc hstar hF hG hne
    ⟨interior_subset hzF,hzG⟩).1
  exact hfront.2 hzF

theorem pairwise_disjoint_interiors_sphere_normalize_contactCoreFacets (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    (contactCoreFacets P).Pairwise fun F G =>
      Disjoint (interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F})
        (interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G}) := by
  intro F hF G hG hne
  exact (disjoint_interior_sphere_normalize_contactCoreFacet P hc hstar hF hG hne).mono_right interior_subset

end LinePackings
