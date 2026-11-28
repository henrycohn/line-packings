module

public import LinePackings.Geometry.Contact.ContactFaceBoundaryArcs
public import LinePackings.Geometry.Contact.ContactFaceFacetPartition
public import LinePackings.Geometry.Contact.ContactFaceFacetReachability
public import LinePackings.Geometry.Contact.ContactRidgeSeparation

/-! # Exactly two actual face sets lie beside each contact edge

The same two original incident facets produce the two face witnesses.
They are distinct as whole face sets. The entire arc lies in both
frontiers, and every nonendpoint point has exactly those closure faces.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactFaces_eq_of_shared_facet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x y : ContactFaceBase P)
    {F : Set (Space 3)} (hFx : F ∈ contactFaceFacets P x) (hFy : F ∈ contactFaceFacets P y) :
    contactFace P x = contactFace P y := by
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_contactFaceFacets_of_ne P hc hstar x y hne) hFx hFy

theorem exists_two_contactFace_sides (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (e : ContactDart P) :
    ∃ x y : ContactFaceBase P, contactFace P x ≠ contactFace P y ∧
      sphereContactArc P e ⊆ frontier (contactFace P x) ∧
      sphereContactArc P e ⊆ frontier (contactFace P y) ∧
      ∀ z ∈ sphereContactArc P e, z.val ≠ liftedPoint P.val e.fst → z.val ≠ liftedPoint P.val e.snd →
        ∀ w : ContactFaceBase P,
          z ∈ closure (contactFace P w) ↔ contactFace P w = contactFace P x ∨ contactFace P w = contactFace P y := by
  obtain ⟨F,G,hF,hG,hne,hseg,harc,hclass⟩ := exists_two_contactCoreFacet_arcs P hc hstar e
  obtain ⟨x,hFx,hFcl⟩ := exists_contactFace_contains_facet_interior P hc hstar hF
  obtain ⟨y,hGy,hGcl⟩ := exists_contactFace_contains_facet_interior P hc hstar hG
  have hFassign : F ∈ contactFaceFacets P x :=
    ⟨hF,(facetInterior_inter_contactFace_nonempty_iff P hc hstar hF x).mpr hFx⟩
  have hGassign : G ∈ contactFaceFacets P y :=
    ⟨hG,(facetInterior_inter_contactFace_nonempty_iff P hc hstar hG y).mpr hGy⟩
  have hnot := not_facetComplement_reachable_of_contact_chord P hc hstar e ⟨F,hF⟩ ⟨G,hG⟩
    (fun h => hne (congrArg Subtype.val h)) hseg
  have hxy : contactFace P x ≠ contactFace P y := by
    intro heq
    have hassign := (contactFaceFacets_eq_iff P hc hstar x y).mpr heq
    have hFy : F ∈ contactFaceFacets P y := hassign ▸ hFassign
    exact hnot (facetComplement_reachable_of_mem_contactFaceFacets P hc hstar y hFy hGassign)
  have hArcF : sphereContactArc P e ⊆ {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} :=
    fun z hz => ((Set.ext_iff.mp harc z.val).mpr hz).1
  have hArcG : sphereContactArc P e ⊆ {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' G} :=
    fun z hz => ((Set.ext_iff.mp harc z.val).mpr hz).2
  have hArcX := sphereContactArc_subset_frontier_of_subset_closure P x e (hArcF.trans hFcl)
  have hArcY := sphereContactArc_subset_frontier_of_subset_closure P y e (hArcG.trans hGcl)
  refine ⟨x,y,hxy,hArcX,hArcY,?_⟩
  intro z hz hzp hzq w
  constructor
  · intro hzw
    rw [closure_contactFace_eq_union_facets P hc hstar w] at hzw
    obtain ⟨H,hzw⟩ := Set.mem_iUnion.mp hzw
    obtain ⟨hH,hzH⟩ := Set.mem_iUnion.mp hzw
    rcases (hclass z.val hz hzp hzq H hH.1).mp hzH with hHF | hHG
    · subst H
      exact Or.inl (contactFaces_eq_of_shared_facet P hc hstar w x hH hFassign)
    · subst H
      exact Or.inr (contactFaces_eq_of_shared_facet P hc hstar w y hH hGassign)
  · rintro (heq | heq)
    · rw [heq]
      exact (hArcX hz).1
    · rw [heq]
      exact (hArcY hz).1

end LinePackings
