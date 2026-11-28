module

public import LinePackings.Geometry.Contact.ContactFacetSubfaces
public import LinePackings.Geometry.Contact.ContactFacetArcIncidence

/-! # Contact traces on arbitrary initial-facet chords

An actual contact chord is exposed in the whole hull. If it meets the open
part of another core chord, extremality forces both endpoints into that
contact chord, and core extremality identifies the endpoint pair. Global
radial injectivity transfers this to arbitrary facet arcs, including ridges
which are not contacts.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactCorePoints_subset_contactTrace (P : LinePacking 3 N) :
    contactCorePoints P ⊆ contactTrace P := by
  rintro _ ⟨u,hu,rfl⟩
  exact (liftedSpherePoint_mem_trace_iff P u).mpr hu

theorem core_arc_subset_contactTrace_of_inner_eq (P : LinePacking 3 N)
    {p q : Space 3} (hp : p ∈ contactCorePoints P) (hq : q ∈ contactCorePoints P)
    (hpq : p ≠ q) (hinner : inner ℝ p q = coherence P.val) :
    sphericalSegment p q ⊆ contactTrace P := by
  obtain ⟨u,_,rfl⟩ := hp
  obtain ⟨v,_,rfl⟩ := hq
  have huv : (liftedContactGraph P.val).Adj u v :=
    ⟨fun h => hpq (congrArg (liftedPoint P.val) h),hinner⟩
  intro z hz
  exact (mem_contactTrace P z).mpr ⟨⟨(u,v),huv⟩,hz⟩

theorem coreChord_inner_eq_of_openSegment_mem_contactChord (P : LinePacking 3 N)
    (e : ContactDart P) {p q x : Space 3}
    (hp : p ∈ contactCorePoints P) (hq : q ∈ contactCorePoints P) (hpq : p ≠ q)
    (hx : x ∈ openSegment ℝ p q)
    (he : x ∈ segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd)) :
    inner ℝ p q = coherence P.val := by
  have hpH := subset_convexHull ℝ (contactCorePoints P) hp
  have hqH := subset_convexHull ℝ (contactCorePoints P) hq
  have hpseg := (contactChord_isExposed P e).isExtreme.left_mem_of_mem_openSegment hpH hqH he hx
  have hqseg := (contactChord_isExposed P e).isExtreme.right_mem_of_mem_openSegment hpH hqH he hx
  have hpair := contactCorePoints_inter_segment P (contactDart_fst_mem_core P e) (contactDart_snd_mem_core P e)
  have hpends : p ∈ ({liftedPoint P.val e.fst,liftedPoint P.val e.snd} : Set (Space 3)) := hpair ▸ ⟨hp,hpseg⟩
  have hqends : q ∈ ({liftedPoint P.val e.fst,liftedPoint P.val e.snd} : Set (Space 3)) := hpair ▸ ⟨hq,hqseg⟩
  rcases hpends with rfl | rfl <;> rcases hqends with rfl | rfl
  · exact False.elim (hpq rfl)
  · exact e.adj.2
  · rw [real_inner_comm]
    exact e.adj.2
  · exact False.elim (hpq rfl)

theorem boundary_coreArc_inner_eq_of_mem_trace (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {p q z : Space 3} (hp : p ∈ contactCorePoints P) (hq : q ∈ contactCorePoints P)
    (hpq : p ≠ q) (hlo : -1 < inner ℝ p q)
    (hboundary : segment ℝ p q ⊆ frontier (contactCoreHull P))
    (hz : z ∈ sphericalSegment p q) (hzp : z ≠ p) (hzq : z ≠ q)
    (htrace : z ∈ contactTrace P) : inner ℝ p q = coherence P.val := by
  have hpn := norm_eq_one_of_mem_contactCorePoints P hp
  have hqn := norm_eq_one_of_mem_contactCorePoints P hq
  rw [← normalize_segment_of_unit hpn hqn hlo] at hz
  obtain ⟨x,hx,hxz⟩ := hz
  have hxp : p ≠ x := by
    intro heq
    apply hzp
    rw [← hxz,← heq,NormedSpace.normalize_eq_self_of_norm_eq_one hpn]
  have hxq : q ≠ x := by
    intro heq
    apply hzq
    rw [← hxz,← heq,NormedSpace.normalize_eq_self_of_norm_eq_one hqn]
  obtain ⟨e,he⟩ := (mem_contactTrace P z).mp htrace
  rw [← normalize_contactChord P e] at he
  obtain ⟨y,hy,hyz⟩ := he
  let x' : {w : Space 3 // w ∈ frontier (contactCoreHull P)} := ⟨x,hboundary hx⟩
  let y' : {w : Space 3 // w ∈ frontier (contactCoreHull P)} := ⟨y,contactChord_subset_frontier P e hy⟩
  have hsame : contactCoreBoundaryProjection P hc hstar x' = contactCoreBoundaryProjection P hc hstar y' :=
    Subtype.ext (hxz.trans hyz.symm)
  have hxy : x = y := congrArg Subtype.val (contactCoreBoundaryProjection_injective P hc hstar hsame)
  apply coreChord_inner_eq_of_openSegment_mem_contactChord P e hp hq hpq
    (mem_openSegment_of_ne_left_right hxp hxq hx)
  rwa [hxy]

theorem contactCoreFacet_noncontact_arc_inter_trace (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P)
    {p q : Space 3} (hp : p ∈ contactCorePoints P ∩ F) (hq : q ∈ contactCorePoints P ∩ F)
    (hpq : p ≠ q) (hnot : inner ℝ p q ≠ coherence P.val) :
    sphericalSegment p q ∩ contactTrace P = {p,q} := by
  have hpn := norm_eq_one_of_mem_contactCorePoints P hp.1
  have hqn := norm_eq_one_of_mem_contactCorePoints P hq.1
  obtain ⟨f,_,_,hface⟩ := contactCoreFacet_support P hc hstar hF
  have hfp : f p = 1 := by have h := hp.2; rw [hface] at h; exact h.2
  have hfq : f q = 1 := by have h := hq.2; rw [hface] at h; exact h.2
  have hlo := inner_gt_neg_one_of_common_height hpn hqn f hfp hfq
  have hboundary := ((contactCoreFacet_convex P hF).segment_subset hp.2 hq.2).trans
    (contactCoreFacet_subset_frontier P hF)
  ext z
  constructor
  · rintro ⟨hz,htrace⟩
    by_cases hzp : z = p
    · exact Or.inl hzp
    by_cases hzq : z = q
    · exact Or.inr hzq
    exact False.elim (hnot (boundary_coreArc_inner_eq_of_mem_trace P hc hstar hp.1 hq.1 hpq hlo hboundary hz hzp hzq htrace))
  · rintro (rfl | rfl)
    · exact ⟨left_mem_sphericalSegment hpn,contactCorePoints_subset_contactTrace P hp.1⟩
    · exact ⟨right_mem_sphericalSegment hqn,contactCorePoints_subset_contactTrace P hq.1⟩

theorem exists_normalized_coreFacet_chord_interior (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P)
    {p q : Space 3} (hp : p ∈ contactCorePoints P ∩ F) (hq : q ∈ contactCorePoints P ∩ F)
    (hpq : p ≠ q) :
    ∃ z : UnitSphere (Space 3), z.val ∈ NormedSpace.normalize '' openSegment ℝ p q ∧
      z.val ∈ sphericalSegment p q ∧ z.val ≠ p ∧ z.val ≠ q := by
  let m := midpoint ℝ p q
  have hmopen : m ∈ openSegment ℝ p q := midpoint_mem_openSegment p q
  have hmseg := openSegment_subset_segment ℝ p q hmopen
  have hmF := (contactCoreFacet_convex P hF).segment_subset hp.2 hq.2 hmseg
  have hpn := norm_eq_one_of_mem_contactCorePoints P hp.1
  have hqn := norm_eq_one_of_mem_contactCorePoints P hq.1
  obtain ⟨f,_,_,hface⟩ := contactCoreFacet_support P hc hstar hF
  have hfp : f p = 1 := by have h := hp.2; rw [hface] at h; exact h.2
  have hfq : f q = 1 := by have h := hq.2; rw [hface] at h; exact h.2
  have hlo := inner_gt_neg_one_of_common_height hpn hqn f hfp hfq
  let z : UnitSphere (Space 3) := ⟨NormedSpace.normalize m,by
    rw [mem_sphere_zero_iff_norm]
    exact NormedSpace.norm_normalize (contactCoreFacet_ne_zero P hc hstar hF hmF)⟩
  have hinj := (isClosedEmbedding_normalize_contactCoreFacet P hc hstar hF).injective
  refine ⟨z,⟨m,hmopen,rfl⟩,?_,?_,?_⟩
  · rw [← normalize_segment_of_unit hpn hqn hlo]
    exact ⟨m,hmseg,rfl⟩
  · intro heq
    have hnorm : NormedSpace.normalize m = NormedSpace.normalize p :=
      heq.trans (NormedSpace.normalize_eq_self_of_norm_eq_one hpn).symm
    have hmp : m = p := congrArg Subtype.val (hinj (a₁ := ⟨m,hmF⟩) (a₂ := ⟨p,hp.2⟩) hnorm)
    rw [hmp] at hmopen
    exact hpq (left_mem_openSegment_iff.mp hmopen)
  · intro heq
    have hnorm : NormedSpace.normalize m = NormedSpace.normalize q :=
      heq.trans (NormedSpace.normalize_eq_self_of_norm_eq_one hqn).symm
    have hmq : m = q := congrArg Subtype.val (hinj (a₁ := ⟨m,hmF⟩) (a₂ := ⟨q,hq.2⟩) hnorm)
    rw [hmq] at hmopen
    exact hpq (right_mem_openSegment_iff.mp hmopen)

end LinePackings
