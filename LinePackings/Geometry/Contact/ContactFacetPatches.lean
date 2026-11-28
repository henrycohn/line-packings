module

public import LinePackings.Geometry.Convex.FacetSphereIntersections
public import LinePackings.Geometry.Contact.ContactFacetIncidence

/-! # The literal closed patch of all original facets other than one

Its common part with the omitted facet is exactly that facet's intrinsic
frontier. The whole patch is the hull boundary minus its intrinsic interior,
not the sphere minus a single point. Every actual contact chord stays in it.
-/

public section

namespace LinePackings

variable {N : ℕ}

@[expose] noncomputable def contactFacetPatch (P : LinePacking 3 N)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) : Set (Space 3) :=
  {x | ∃ G ∈ contactCoreFacets P, G ≠ F₀.val ∧ x ∈ G}

theorem contactFacetPatch_subset_frontier (P : LinePacking 3 N)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) :
    contactFacetPatch P F₀ ⊆ frontier (contactCoreHull P) := by
  rintro x ⟨G,hG,_,hx⟩
  exact contactCoreFacet_subset_frontier P hG hx

theorem isCompact_contactFacetPatch (P : LinePacking 3 N)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) :
    IsCompact (contactFacetPatch P F₀) := by
  have hfinite : {G ∈ contactCoreFacets P | G ≠ F₀.val}.Finite :=
    (contactCoreFacets_finite P).sep (fun G => G ≠ F₀.val)
  have heq : contactFacetPatch P F₀ = ⋃ G ∈ {G ∈ contactCoreFacets P | G ≠ F₀.val}, G := by
    ext x
    simp only [contactFacetPatch,Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨G,hG,hne,hx⟩
      exact ⟨G,⟨hG,hne⟩,hx⟩
    · rintro ⟨G,⟨hG,hne⟩,hx⟩
      exact ⟨G,hG,hne,hx⟩
  rw [heq]
  exact hfinite.isCompact_biUnion (fun G hG => contactCoreFacet_isCompact P hG.1)

theorem contactFacetPatch_union_facet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) :
    contactFacetPatch P F₀ ∪ F₀.val = frontier (contactCoreHull P) := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact contactFacetPatch_subset_frontier P F₀ hx
    · exact contactCoreFacet_subset_frontier P F₀.property hx
  · intro hx
    obtain ⟨G,hG,hxG⟩ := exists_contactCoreFacet_mem P hc hstar hx
    by_cases heq : G = F₀.val
    · exact Or.inr (heq ▸ hxG)
    · exact Or.inl ⟨G,hG,heq,hxG⟩

theorem contactFacetPatch_inter_facet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) :
    contactFacetPatch P F₀ ∩ F₀.val = intrinsicFrontier ℝ F₀.val := by
  ext x
  constructor
  · rintro ⟨⟨G,hG,hne,hxG⟩,hxF⟩
    exact (contactCoreFacet_inter_subset_intrinsicFrontiers P hc hstar F₀.property hG
      hne.symm ⟨hxF,hxG⟩).1
  · intro hx
    obtain ⟨n,_,v,_,_,hedge,_,hfront,_⟩ :=
      exists_contactCoreFacet_cyclic_boundary_with_lookup P hc hstar F₀.property
    rw [hfront] at hx
    obtain ⟨i,hxi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨G,⟨hG,hne,hseg⟩,_⟩ := (hedge i).2.2.2
    exact ⟨⟨G,hG,hne,hseg hxi⟩,(hedge i).2.1.subset hxi⟩

theorem contactFacetPatch_eq_frontier_sdiff_intrinsicInterior (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) :
    contactFacetPatch P F₀ = frontier (contactCoreHull P) \ intrinsicInterior ℝ F₀.val := by
  have hcl : intrinsicClosure ℝ F₀.val = F₀.val :=
    ((contactCoreFacet_isCompact P F₀.property).isClosed.preimage continuous_subtype_val).intrinsicClosure
  have hfront : intrinsicFrontier ℝ F₀.val = F₀.val \ intrinsicInterior ℝ F₀.val := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior,hcl]
  ext x
  constructor
  · intro hx
    refine ⟨contactFacetPatch_subset_frontier P F₀ hx,?_⟩
    intro hint
    have hb := (contactFacetPatch_inter_facet P hc hstar F₀).symm ▸
      (show x ∈ contactFacetPatch P F₀ ∩ F₀.val from ⟨hx,intrinsicInterior_subset hint⟩)
    rw [hfront] at hb
    exact hb.2 hint
  · rintro ⟨hx,hnot⟩
    rw [← contactFacetPatch_union_facet P hc hstar F₀] at hx
    rcases hx with hpatch | hfacet
    · exact hpatch
    · have hb : x ∈ intrinsicFrontier ℝ F₀.val := by rw [hfront]; exact ⟨hfacet,hnot⟩
      rw [← contactFacetPatch_inter_facet P hc hstar F₀] at hb
      exact hb.1

theorem contactChord_subset_facetPatch (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) (e : ContactDart P) :
    segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) ⊆ contactFacetPatch P F₀ := by
  obtain ⟨F,G,hF,hG,hne,hinc⟩ := exists_two_contactCoreFacets P hc hstar e
  by_cases hFF : F = F₀.val
  · have hGG : G ≠ F₀.val := fun h => hne (hFF.trans h.symm)
    intro x hx
    exact ⟨G,hG,hGG,(hinc G hG).mpr (Or.inr rfl) hx⟩
  · intro x hx
    exact ⟨F,hF,hFF,(hinc F hF).mpr (Or.inl rfl) hx⟩

theorem contactFacetPatch_eq_active_supports (P : LinePacking 3 N)
    (a : {F : Set (Space 3) // F ∈ contactCoreFacets P} → Space 3 →L[ℝ] ℝ)
    (ha : ∀ F, F.val = {x ∈ contactCoreHull P | a F x = 1})
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) :
    contactFacetPatch P F₀ = {x ∈ contactCoreHull P | ∃ F, F ≠ F₀ ∧ a F x = 1} := by
  ext x
  constructor
  · rintro ⟨G,hG,hne,hx⟩
    let F : {F : Set (Space 3) // F ∈ contactCoreFacets P} := ⟨G,hG⟩
    have hGF := ha F
    change G = _ at hGF
    rw [hGF] at hx
    exact ⟨hx.1,F,fun h => hne (congrArg Subtype.val h),hx.2⟩
  · rintro ⟨hx,F,hne,hFx⟩
    refine ⟨F.val,F.property,fun h => hne (Subtype.ext h),?_⟩
    rw [ha F]
    exact ⟨hx,hFx⟩

end LinePackings
