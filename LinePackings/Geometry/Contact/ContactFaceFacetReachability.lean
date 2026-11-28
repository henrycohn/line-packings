module

public import LinePackings.Geometry.Convex.FacetComplementGraph

/-! # Actual contact faces are exactly reachable unions of initial facets

Finitely many closed facet images cover the closure of each actual face.
If its assigned facets split into two graph components, their two finite
unions would separate the connected face. A common point in that face is
off the contact trace and supplies an actual graph edge, a contradiction.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem facetComplement_reachable_of_mem_contactFaceFacets (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    {F G : contactCoreFacets P} (hF : F.val ∈ contactFaceFacets P x)
    (hG : G.val ∈ contactFaceFacets P x) : (facetComplementGraph P).Reachable F G := by
  classical
  let : Fintype (contactCoreFacets P) := (contactCoreFacets_finite P).fintype
  let Γ := facetComplementGraph P
  by_contra hnot
  let A : Set (UnitSphere (Space 3)) := ⋃ H : contactCoreFacets P,
    ⋃ (_ : H.val ∈ contactFaceFacets P x ∧ Γ.Reachable F H),
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' H.val}
  let B : Set (UnitSphere (Space 3)) := ⋃ H : contactCoreFacets P,
    ⋃ (_ : H.val ∈ contactFaceFacets P x ∧ ¬ Γ.Reachable F H),
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' H.val}
  have hA : IsCompact A := isCompact_iUnion fun H => isCompact_iUnion fun _ =>
    isCompact_sphere_normalize_contactCoreFacet P hc hstar H.property
  have hB : IsCompact B := isCompact_iUnion fun H => isCompact_iUnion fun _ =>
    isCompact_sphere_normalize_contactCoreFacet P hc hstar H.property
  have hcover : contactFace P x ⊆ A ∪ B := by
    intro z hz
    have hzcl := subset_closure hz
    rw [closure_contactFace_eq_union_facets P hc hstar x] at hzcl
    obtain ⟨H,hzcl⟩ := Set.mem_iUnion.mp hzcl
    obtain ⟨hH,hzH⟩ := Set.mem_iUnion.mp hzcl
    let H' : contactCoreFacets P := ⟨H,hH.1⟩
    by_cases hreach : Γ.Reachable F H'
    · exact Or.inl (Set.mem_iUnion.mpr ⟨H',Set.mem_iUnion.mpr ⟨⟨hH,hreach⟩,hzH⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨H',Set.mem_iUnion.mpr ⟨⟨hH,hreach⟩,hzH⟩⟩)
  have hneA : (contactFace P x ∩ A).Nonempty := by
    obtain ⟨z,hz⟩ := (isPathConnected_interior_sphere_normalize_contactCoreFacet P hc hstar F.property).nonempty
    refine ⟨z,(facetInterior_inter_contactFace_nonempty_iff P hc hstar F.property x).mp hF.2 hz,?_⟩
    exact Set.mem_iUnion.mpr ⟨F,Set.mem_iUnion.mpr ⟨⟨hF,SimpleGraph.Reachable.rfl⟩,interior_subset hz⟩⟩
  have hneB : (contactFace P x ∩ B).Nonempty := by
    obtain ⟨z,hz⟩ := (isPathConnected_interior_sphere_normalize_contactCoreFacet P hc hstar G.property).nonempty
    refine ⟨z,(facetInterior_inter_contactFace_nonempty_iff P hc hstar G.property x).mp hG.2 hz,?_⟩
    exact Set.mem_iUnion.mpr ⟨G,Set.mem_iUnion.mpr ⟨⟨hG,hnot⟩,interior_subset hz⟩⟩
  obtain ⟨z,hzface,hzA,hzB⟩ := (isPreconnected_closed_iff.mp
    (isConnected_contactFace P x).isPreconnected) A B hA.isClosed hB.isClosed hcover hneA hneB
  simp only [A,Set.mem_iUnion] at hzA
  simp only [B,Set.mem_iUnion] at hzB
  obtain ⟨H,⟨_,hFH⟩,hzH⟩ := hzA
  obtain ⟨K,⟨_,hFK⟩,hzK⟩ := hzB
  by_cases heq : H = K
  · subst K
    exact hFK hFH
  · have hHK : Γ.Adj H K := ⟨heq,z,hzH,hzK,contactFace_subset_complement P x hzface⟩
    exact hFK (hFH.trans hHK.reachable)

theorem mem_contactFaceFacets_iff_facetComplement_reachable (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    {F G : contactCoreFacets P} (hF : F.val ∈ contactFaceFacets P x) :
    G.val ∈ contactFaceFacets P x ↔ (facetComplementGraph P).Reachable F G :=
  ⟨fun hG => facetComplement_reachable_of_mem_contactFaceFacets P hc hstar x hF hG,
    fun h => mem_contactFaceFacets_of_facetComplement_reachable P hc hstar x hF h⟩

theorem contactFaceFacets_eq_image_reachable (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    {F : contactCoreFacets P} (hF : F.val ∈ contactFaceFacets P x) :
    contactFaceFacets P x = Subtype.val '' {G : contactCoreFacets P | (facetComplementGraph P).Reachable F G} := by
  ext G
  constructor
  · intro hG
    exact ⟨⟨G,hG.1⟩,facetComplement_reachable_of_mem_contactFaceFacets P hc hstar x hF hG,rfl⟩
  · rintro ⟨G,hG,rfl⟩
    exact mem_contactFaceFacets_of_facetComplement_reachable P hc hstar x hF hG

theorem closure_contactFace_eq_union_reachable_facets (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    {F : contactCoreFacets P} (hF : F.val ∈ contactFaceFacets P x) :
    closure (contactFace P x) = ⋃ G : contactCoreFacets P,
      ⋃ (_ : (facetComplementGraph P).Reachable F G),
        {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val} := by
  rw [closure_contactFace_eq_union_facets P hc hstar x]
  ext z
  constructor
  · intro hz
    obtain ⟨G,hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hG,hz⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨⟨G,hG.1⟩,Set.mem_iUnion.mpr
      ⟨facetComplement_reachable_of_mem_contactFaceFacets P hc hstar x hF hG,hz⟩⟩
  · intro hz
    obtain ⟨G,hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hG,hz⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨G.val,Set.mem_iUnion.mpr
      ⟨mem_contactFaceFacets_of_facetComplement_reachable P hc hstar x hF hG,hz⟩⟩

theorem contactFace_eq_union_reachable_facets_inter_complement (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    {F : contactCoreFacets P} (hF : F.val ∈ contactFaceFacets P x) :
    contactFace P x = (⋃ G : contactCoreFacets P,
      ⋃ (_ : (facetComplementGraph P).Reachable F G),
        {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}) ∩ (sphereContactTrace P)ᶜ := by
  rw [← closure_contactFace_eq_union_reachable_facets P hc hstar x hF]
  exact contactFace_eq_closure_inter_complement P x

theorem exists_contactFace_reachable_facet_decomposition (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    ∃ F : contactCoreFacets P, F.val ∈ contactFaceFacets P x ∧
      closure (contactFace P x) = (⋃ G : contactCoreFacets P,
        ⋃ (_ : (facetComplementGraph P).Reachable F G),
          {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}) ∧
      contactFace P x = (⋃ G : contactCoreFacets P,
        ⋃ (_ : (facetComplementGraph P).Reachable F G),
          {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G.val}) ∩ (sphereContactTrace P)ᶜ := by
  obtain ⟨F,hF⟩ := contactFaceFacets_nonempty P hc hstar x
  exact ⟨⟨F,hF.1⟩,hF,closure_contactFace_eq_union_reachable_facets P hc hstar x hF,
    contactFace_eq_union_reachable_facets_inter_complement P hc hstar x hF⟩

end LinePackings
