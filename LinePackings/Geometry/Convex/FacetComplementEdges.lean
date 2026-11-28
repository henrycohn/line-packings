module

public import LinePackings.Geometry.Convex.FacetComplementGraph
public import LinePackings.Geometry.Convex.FacetChordContactTrace

/-! # Graph edges are exactly noncontact shared ridges

Empty and single-vertex facet intersections supply no contact-complement
point. A whole shared ridge supplies one precisely when its endpoints are
not a contact pair. The normalized midpoint is a genuine nonendpoint
witness; actual contact ridges are excluded in their entirety.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem facetComplementGraph_adj_iff_noncontact_chord (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (F G : contactCoreFacets P) :
    (facetComplementGraph P).Adj F G ↔ F ≠ G ∧
      ∃ p ∈ contactCorePoints P, ∃ q ∈ contactCorePoints P, p ≠ q ∧
        inner ℝ p q ≠ coherence P.val ∧ F.val ∩ G.val = segment ℝ p q := by
  constructor
  · rintro ⟨hne,z,hzF,hzG,hzcomp⟩
    refine ⟨hne,?_⟩
    have hneval : F.val ≠ G.val := fun h => hne (Subtype.ext h)
    have hzinter : z.val ∈ NormedSpace.normalize '' (F.val ∩ G.val) :=
      (normalize_contactCoreFacet_inter P hc hstar F.property G.property) ▸ ⟨hzF,hzG⟩
    rcases contactCoreFacet_inter_trichotomy P hc hstar F.property G.property hneval with
      hempty | ⟨p,hp,hpoint⟩ | ⟨p,hp,q,hq,hpq,hseg⟩
    · rw [hempty,Set.image_empty] at hzinter
      exact False.elim hzinter
    · have hzp : z.val = p := by
        simpa only [hpoint,Set.image_singleton,
          NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_one_of_mem_contactCorePoints P hp),
          Set.mem_singleton_iff] using hzinter
      have hztrace : z.val ∈ contactTrace P := hzp.symm ▸ contactCorePoints_subset_contactTrace P hp
      exact False.elim (hzcomp hztrace)
    · refine ⟨p,hp,q,hq,hpq,?_,hseg⟩
      intro hinner
      have hlo : -1 < inner ℝ p q := by
        rw [hinner]
        exact lt_of_lt_of_le neg_one_lt_zero (coherence_nonneg P.val)
      have hzarc : z.val ∈ sphericalSegment p q := by
        rw [← normalize_segment_of_unit (norm_eq_one_of_mem_contactCorePoints P hp)
          (norm_eq_one_of_mem_contactCorePoints P hq) hlo]
        simpa only [hseg] using hzinter
      exact hzcomp (core_arc_subset_contactTrace_of_inner_eq P hp hq hpq hinner hzarc)
  · rintro ⟨hne,p,hp,q,hq,hpq,hnot,hseg⟩
    have hpFG : p ∈ F.val ∩ G.val := by rw [hseg]; exact left_mem_segment ℝ p q
    have hqFG : q ∈ F.val ∩ G.val := by rw [hseg]; exact right_mem_segment ℝ p q
    obtain ⟨z,hzopen,hzarc,hzp,hzq⟩ := exists_normalized_coreFacet_chord_interior P hc hstar F.property
      ⟨hp,hpFG.1⟩ ⟨hq,hqFG.1⟩ hpq
    obtain ⟨m,hm,hmz⟩ := hzopen
    have hmFG : m ∈ F.val ∩ G.val := hseg.symm ▸ openSegment_subset_segment ℝ p q hm
    refine ⟨hne,z,⟨m,hmFG.1,hmz⟩,⟨m,hmFG.2,hmz⟩,?_⟩
    intro hztrace
    have hpairs : z.val ∈ ({p,q} : Set (Space 3)) :=
      (contactCoreFacet_noncontact_arc_inter_trace P hc hstar F.property
        ⟨hp,hpFG.1⟩ ⟨hq,hqFG.1⟩ hpq hnot) ▸ ⟨hzarc,hztrace⟩
    exact hpairs.elim hzp hzq

theorem exists_contact_facets_not_complement_adj (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (e : ContactDart P) :
    ∃ F G : contactCoreFacets P, F ≠ G ∧
      F.val ∩ G.val = segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) ∧
      ¬ (facetComplementGraph P).Adj F G := by
  obtain ⟨F,G,hF,hG,hne,hseg,harc,_⟩ := exists_two_contactCoreFacet_arcs P hc hstar e
  refine ⟨⟨F,hF⟩,⟨G,hG⟩,fun h => hne (congrArg Subtype.val h),hseg,?_⟩
  rintro ⟨_,z,hzF,hzG,hzcomp⟩
  have hzarc : z.val ∈ sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) :=
    harc ▸ ⟨hzF,hzG⟩
  exact hzcomp ((mem_contactTrace P z.val).mpr ⟨e,hzarc⟩)

end LinePackings
