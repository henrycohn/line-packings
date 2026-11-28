module

public import LinePackings.Geometry.Contact.ContactFacetIntersections

/-! # Whole spherical intersections of the initial facets

Global injectivity on the entire hull boundary transports intersections of
different facets. A shared chord has nonantipodal unit endpoints and maps
onto the whole short spherical segment, whether or not it is a contact.
-/

public section

namespace LinePackings

theorem normalize_segment_of_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hlo : -1 < inner ℝ p q) :
    NormedSpace.normalize '' segment ℝ p q = sphericalSegment p q := by
  rw [segment_eq_image,sphericalSegment_eq_image_arc hp hq hlo,Set.image_image]
  rfl

variable {N : ℕ}

theorem normalize_contactCoreFacet_inter (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {F G : Set (Space 3)}
    (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P) :
    (NormedSpace.normalize '' F) ∩ (NormedSpace.normalize '' G) = NormedSpace.normalize '' (F ∩ G) := by
  ext z
  constructor
  · rintro ⟨⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩
    let x' : {x : Space 3 // x ∈ frontier (contactCoreHull P)} :=
      ⟨x,contactCoreFacet_subset_frontier P hF hx⟩
    let y' : {x : Space 3 // x ∈ frontier (contactCoreHull P)} :=
      ⟨y,contactCoreFacet_subset_frontier P hG hy⟩
    have heq : contactCoreBoundaryProjection P hc hstar x' = contactCoreBoundaryProjection P hc hstar y' :=
      Subtype.ext (hxz.trans hyz.symm)
    have hxy : x = y := congrArg
      (fun w : {x : Space 3 // x ∈ frontier (contactCoreHull P)} => w.val)
      (contactCoreBoundaryProjection_injective P hc hstar heq)
    have hxG : x ∈ G := by rw [hxy]; exact hy
    exact ⟨x,⟨hx,hxG⟩,hxz⟩
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,⟨x,hy,rfl⟩⟩

theorem normalize_contactCoreFacet_inter_trichotomy (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hne : F ≠ G) :
    (NormedSpace.normalize '' F) ∩ (NormedSpace.normalize '' G) = ∅ ∨
      (∃ p ∈ contactCorePoints P,
        (NormedSpace.normalize '' F) ∩ (NormedSpace.normalize '' G) = {p}) ∨
      ∃ p ∈ contactCorePoints P, ∃ q ∈ contactCorePoints P, p ≠ q ∧ -1 < inner ℝ p q ∧
        (NormedSpace.normalize '' F) ∩ (NormedSpace.normalize '' G) = sphericalSegment p q := by
  rcases contactCoreFacet_inter_trichotomy P hc hstar hF hG hne with h | ⟨p,hp,h⟩ | ⟨p,hp,q,hq,hpq,h⟩
  · exact Or.inl (by rw [normalize_contactCoreFacet_inter P hc hstar hF hG,h,Set.image_empty])
  · refine Or.inr (Or.inl ⟨p,hp,?_⟩)
    rw [normalize_contactCoreFacet_inter P hc hstar hF hG,h,Set.image_singleton,
      NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_one_of_mem_contactCorePoints P hp)]
  · have hpF : p ∈ F := (show p ∈ F ∩ G by rw [h]; exact left_mem_segment ℝ p q).1
    have hqF : q ∈ F := (show q ∈ F ∩ G by rw [h]; exact right_mem_segment ℝ p q).1
    obtain ⟨f,_,_,hface⟩ := contactCoreFacet_support P hc hstar hF
    have hfp : f p = 1 := by rw [hface] at hpF; exact hpF.2
    have hfq : f q = 1 := by rw [hface] at hqF; exact hqF.2
    have hpnorm := norm_eq_one_of_mem_contactCorePoints P hp
    have hqnorm := norm_eq_one_of_mem_contactCorePoints P hq
    have hlo := inner_gt_neg_one_of_common_height hpnorm hqnorm f hfp hfq
    refine Or.inr (Or.inr ⟨p,hp,q,hq,hpq,hlo,?_⟩)
    rw [normalize_contactCoreFacet_inter P hc hstar hF hG,h,normalize_segment_of_unit hpnorm hqnorm hlo]

end LinePackings
