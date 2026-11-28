module

public import LinePackings.Geometry.Contact.ContactFacetIncidence
public import LinePackings.Geometry.Convex.FacetRadialIntersections

/-! # The two containing facets meet along the whole actual contact arc

An exposed facet meeting an open contact chord contains both endpoints.
Global radial injectivity transports this statement to every point of the
short contact arc other than its endpoints, without assuming arc incidence.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactCoreFacet_mem_openSegment_iff (P : LinePacking 3 N)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) {p q x : Space 3}
    (hp : p ∈ contactCoreHull P) (hq : q ∈ contactCoreHull P) (hx : x ∈ openSegment ℝ p q) :
    x ∈ F ↔ segment ℝ p q ⊆ F := by
  constructor
  · intro hxF
    exact (contactCoreFacet_convex P hF).segment_subset
      (hF.1.isExtreme.left_mem_of_mem_openSegment hp hq hxF hx)
      (hF.1.isExtreme.right_mem_of_mem_openSegment hp hq hxF hx)
  · intro h
    exact h (openSegment_subset_segment _ _ _ hx)

theorem contactCoreFacet_mem_open_contactChord_iff (P : LinePacking 3 N) (e : ContactDart P)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) {x : Space 3}
    (hx : x ∈ openSegment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd)) :
    x ∈ F ↔ segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) ⊆ F := by
  have hp : liftedPoint P.val e.fst ∈ contactCoreHull P :=
    subset_convexHull ℝ _ (contactDart_fst_mem_core P e)
  have hq : liftedPoint P.val e.snd ∈ contactCoreHull P :=
    subset_convexHull ℝ _ (contactDart_snd_mem_core P e)
  exact contactCoreFacet_mem_openSegment_iff P hF hp hq hx

theorem normalize_contactCoreFacet_mem_boundaryArc_iff (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) {p q z : Space 3}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hlo : -1 < inner ℝ p q)
    (hboundary : segment ℝ p q ⊆ frontier (contactCoreHull P))
    (hz : z ∈ sphericalSegment p q) (hzp : z ≠ p) (hzq : z ≠ q) :
    z ∈ NormedSpace.normalize '' F ↔ segment ℝ p q ⊆ F := by
  have hz' := hz
  rw [← normalize_segment_of_unit hp hq hlo] at hz'
  obtain ⟨x,hx,hxz⟩ := hz'
  have hxp : p ≠ x := by
    intro h
    apply hzp
    rw [← hxz,← h,NormedSpace.normalize_eq_self_of_norm_eq_one hp]
  have hxq : q ≠ x := by
    intro h
    apply hzq
    rw [← hxz,← h,NormedSpace.normalize_eq_self_of_norm_eq_one hq]
  have hxopen := mem_openSegment_of_ne_left_right hxp hxq hx
  have hpH : p ∈ contactCoreHull P := (isCompact_contactCoreHull P).isClosed.closure_subset
    (hboundary (left_mem_segment ℝ p q)).1
  have hqH : q ∈ contactCoreHull P := (isCompact_contactCoreHull P).isClosed.closure_subset
    (hboundary (right_mem_segment ℝ p q)).1
  constructor
  · rintro ⟨y,hy,hyz⟩
    let x' : {x : Space 3 // x ∈ frontier (contactCoreHull P)} :=
      ⟨x,hboundary hx⟩
    let y' : {x : Space 3 // x ∈ frontier (contactCoreHull P)} :=
      ⟨y,contactCoreFacet_subset_frontier P hF hy⟩
    have heq : contactCoreBoundaryProjection P hc hstar x' = contactCoreBoundaryProjection P hc hstar y' :=
      Subtype.ext (hxz.trans hyz.symm)
    have hxy : x = y := congrArg
      (fun w : {x : Space 3 // x ∈ frontier (contactCoreHull P)} => w.val)
      (contactCoreBoundaryProjection_injective P hc hstar heq)
    apply (contactCoreFacet_mem_openSegment_iff P hF hpH hqH hxopen).mp
    rw [hxy]
    exact hy
  · intro h
    exact ⟨x,h hx,hxz⟩

theorem normalize_contactCoreFacet_mem_contactArc_iff (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (e : ContactDart P)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) {z : Space 3}
    (hz : z ∈ sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd))
    (hzp : z ≠ liftedPoint P.val e.fst) (hzq : z ≠ liftedPoint P.val e.snd) :
    z ∈ NormedSpace.normalize '' F ↔
      segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) ⊆ F := by
  have hp := norm_liftedPoint P.property.1 e.fst
  have hq := norm_liftedPoint P.property.1 e.snd
  exact normalize_contactCoreFacet_mem_boundaryArc_iff P hc hstar hF hp hq
    (inner_gt_neg_one_of_common_height hp hq (contactExposingForm P e)
      (contactExposingForm_fst P e) (contactExposingForm_snd P e))
    (contactChord_subset_frontier P e) hz hzp hzq

theorem exists_two_contactCoreFacet_arcs (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) (e : ContactDart P) :
    ∃ F G : Set (Space 3), F ∈ contactCoreFacets P ∧ G ∈ contactCoreFacets P ∧ F ≠ G ∧
      F ∩ G = segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) ∧
      (NormedSpace.normalize '' F) ∩ (NormedSpace.normalize '' G) =
        sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) ∧
      ∀ z ∈ sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd),
        z ≠ liftedPoint P.val e.fst → z ≠ liftedPoint P.val e.snd →
          ∀ K ∈ contactCoreFacets P, z ∈ NormedSpace.normalize '' K ↔ K = F ∨ K = G := by
  obtain ⟨F,G,hF,hG,hne,hclass⟩ := exists_two_contactCoreFacets P hc hstar e
  have hchordF := (hclass F hF).mpr (Or.inl rfl)
  have hchordG := (hclass G hG).mpr (Or.inr rfl)
  have hinter := contactCoreFacet_inter_eq_segment P hc hstar hF hG hne
    (contactDart_fst_mem_core P e) (contactDart_snd_mem_core P e) (contact_endpoints_ne P e)
    (hchordF (left_mem_segment ℝ _ _)) (hchordF (right_mem_segment ℝ _ _))
    (hchordG (left_mem_segment ℝ _ _)) (hchordG (right_mem_segment ℝ _ _))
  refine ⟨F,G,hF,hG,hne,hinter,?_,?_⟩
  · rw [normalize_contactCoreFacet_inter P hc hstar hF hG,hinter,normalize_contactChord]
  · intro z hz hzp hzq K hK
    exact (normalize_contactCoreFacet_mem_contactArc_iff P hc hstar e hK hz hzp hzq).trans (hclass K hK)

theorem normalize_contactCoreFacet_shared_arc_incidence (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hne : F ≠ G) {p q : Space 3} (hp : p ∈ contactCorePoints P) (hq : q ∈ contactCorePoints P)
    (hpq : p ≠ q) (hpF : p ∈ F) (hqF : q ∈ F) (hpG : p ∈ G) (hqG : q ∈ G)
    {z : Space 3} (hz : z ∈ sphericalSegment p q) (hzp : z ≠ p) (hzq : z ≠ q) :
    ∀ K ∈ contactCoreFacets P, z ∈ NormedSpace.normalize '' K ↔ K = F ∨ K = G := by
  have hchord : segment ℝ p q ⊆ F := (contactCoreFacet_convex P hF).segment_subset hpF hqF
  have hboundary := hchord.trans (contactCoreFacet_subset_frontier P hF)
  obtain ⟨f,_,_,hface⟩ := contactCoreFacet_support P hc hstar hF
  have hfp : f p = 1 := by rw [hface] at hpF; exact hpF.2
  have hfq : f q = 1 := by rw [hface] at hqF; exact hqF.2
  have hpn := norm_eq_one_of_mem_contactCorePoints P hp
  have hqn := norm_eq_one_of_mem_contactCorePoints P hq
  have hlo := inner_gt_neg_one_of_common_height hpn hqn f hfp hfq
  intro K hK
  have hends : (segment ℝ p q ⊆ K) ↔ p ∈ K ∧ q ∈ K :=
    ⟨fun h => ⟨h (left_mem_segment ℝ p q),h (right_mem_segment ℝ p q)⟩,
      fun h => (contactCoreFacet_convex P hK).segment_subset h.1 h.2⟩
  exact (normalize_contactCoreFacet_mem_boundaryArc_iff P hc hstar hK hpn hqn hlo hboundary hz hzp hzq).trans
    (hends.trans (contactCoreFacet_shared_pair_incidence P hc hstar hF hG hne hp hq hpq hpF hqF hpG hqG K hK))

end LinePackings
