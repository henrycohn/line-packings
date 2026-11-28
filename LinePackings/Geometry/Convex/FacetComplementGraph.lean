module

public import LinePackings.Geometry.Contact.ContactFaceFacets
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Initial facets joined through the actual contact complement

Two distinct actual facets are adjacent precisely when their whole sphere
images meet outside the actual contact trace. The relation uses no selected
face, deleted-edge list, reachability hypothesis, or chosen merge order.
-/

public section

namespace LinePackings

variable {N : ℕ}

/-- The literal intersection graph of initial facets through the contact complement. -/
@[expose] def facetComplementGraph (P : LinePacking 3 N) : SimpleGraph (contactCoreFacets P) where
  Adj F G := F ≠ G ∧ ∃ z : UnitSphere (Space 3),
    z.val ∈ NormedSpace.normalize '' F.val ∧ z.val ∈ NormedSpace.normalize '' G.val ∧ z ∉ sphereContactTrace P
  symm := by
    constructor
    rintro F G ⟨hne,z,hF,hG,hz⟩
    exact ⟨Ne.symm hne,z,hG,hF,hz⟩
  loopless := by
    constructor
    intro F h
    exact h.1 rfl

theorem facetComplementGraph_adj (P : LinePacking 3 N) (F G : contactCoreFacets P) :
    (facetComplementGraph P).Adj F G ↔ F ≠ G ∧ ∃ z : UnitSphere (Space 3),
      z.val ∈ NormedSpace.normalize '' F.val ∧ z.val ∈ NormedSpace.normalize '' G.val ∧ z ∉ sphereContactTrace P :=
  Iff.rfl

theorem mem_contactFaceFacets_of_facetComplement_adj (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    {F G : contactCoreFacets P} (hF : F.val ∈ contactFaceFacets P x)
    (hFG : (facetComplementGraph P).Adj F G) : G.val ∈ contactFaceFacets P x := by
  obtain ⟨_,z,hzF,hzG,hzcomp⟩ := hFG
  have hzcl := (mem_contactFaceFacets_iff_subset_closure P hc hstar x F.property).mp hF hzF
  have hzface := closure_contactFace_inter_complement P x ⟨hzcl,hzcomp⟩
  exact (mem_contactFaceFacets_iff_meets_facet P hc hstar x G.property).mpr ⟨z,hzG,hzface⟩

theorem mem_contactFaceFacets_of_facetComplement_reachable (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    {F G : contactCoreFacets P} (hF : F.val ∈ contactFaceFacets P x)
    (hFG : (facetComplementGraph P).Reachable F G) : G.val ∈ contactFaceFacets P x := by
  obtain ⟨w⟩ := hFG
  revert hF
  induction w with
  | nil => exact fun h => h
  | cons h w ih =>
    intro hF
    exact ih (mem_contactFaceFacets_of_facetComplement_adj P hc hstar x hF h)

theorem mem_contactFaceFacets_iff_of_facetComplement_reachable (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    {F G : contactCoreFacets P} (hFG : (facetComplementGraph P).Reachable F G) :
    F.val ∈ contactFaceFacets P x ↔ G.val ∈ contactFaceFacets P x :=
  ⟨fun h => mem_contactFaceFacets_of_facetComplement_reachable P hc hstar x h hFG,
    fun h => mem_contactFaceFacets_of_facetComplement_reachable P hc hstar x h hFG.symm⟩

end LinePackings
