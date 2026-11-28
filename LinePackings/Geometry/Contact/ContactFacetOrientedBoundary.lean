module

public import LinePackings.Geometry.Contact.ContactFacetBoundaryLookup
public import LinePackings.Geometry.Contact.ContactFacetCycleSigns
public import LinePackings.Geometry.Convex.FacetOutwardNormals

/-! # One positively oriented actual facet boundary, with all data preserved

The positive determinant convention agrees with the outward supporting
normal. A negative family is reversed explicitly, preserving full range,
all exposed-edge occurrences, unique neighboring facets and both complete
boundary unions for the same new family.
-/

public section

namespace LinePackings

theorem exists_contactCoreFacet_positive_boundary {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → Space 3,
      Function.Injective v ∧ Set.range v = contactCorePoints P ∩ F ∧
      (∀ i, v i ≠ v (finRotate n i) ∧
        IsExposed ℝ F (segment ℝ (v i) (v (finRotate n i))) ∧
        IsExposed ℝ (contactCoreHull P) (segment ℝ (v i) (v (finRotate n i))) ∧
        ∃! G : Set (Space 3), G ∈ contactCoreFacets P ∧ G ≠ F ∧
          segment ℝ (v i) (v (finRotate n i)) ⊆ G) ∧
      (∀ p ∈ contactCorePoints P ∩ F, ∀ q ∈ contactCorePoints P ∩ F,
        (p ≠ q ∧ IsExposed ℝ F (segment ℝ p q)) ↔
          ∃ i, (v i = p ∧ v (finRotate n i) = q) ∨ (v i = q ∧ v (finRotate n i) = p)) ∧
      intrinsicFrontier ℝ F = ⋃ i, segment ℝ (v i) (v (finRotate n i)) ∧
      (NormedSpace.normalize '' intrinsicFrontier ℝ F =
        ⋃ i, sphericalSegment (v i) (v (finRotate n i))) ∧
      ∀ i, ∀ r ∈ (contactCorePoints P ∩ F) \ {v i,v (finRotate n i)},
        0 < tripleDet (v i) (v (finRotate n i)) r := by
  obtain ⟨n,hn,v,hinj,hrange,hedge,hlookup,hfront,hrad⟩ :=
    exists_contactCoreFacet_cyclic_boundary_with_lookup P hc hstar hF
  rcases contactCoreFacet_cycle_uniform_sign P hc hstar hF hn v hinj hrange
    (fun i => (hedge i).2.1) with hpos | hneg
  · exact ⟨n,hn,v,hinj,hrange,hedge,hlookup,hfront,hrad,hpos⟩
  · let w : Fin n → Space 3 := fun i => v (Fin.rev i)
    have hwinj : Function.Injective w := hinj.comp Fin.rev_injective
    have hwrange : Set.range w = contactCorePoints P ∩ F := (range_comp_finRev v).trans hrange
    have hseg (i : Fin n) : segment ℝ (w i) (w (finRotate n i)) =
        segment ℝ (v (Fin.rev (finRotate n i))) (v (finRotate n (Fin.rev (finRotate n i)))) := by
      change segment ℝ (v (Fin.rev i)) (v (Fin.rev (finRotate n i))) = _
      rw [finRotate_rev_finRotate,segment_symm]
    have hedgeW (i : Fin n) : w i ≠ w (finRotate n i) ∧
        IsExposed ℝ F (segment ℝ (w i) (w (finRotate n i))) ∧
        IsExposed ℝ (contactCoreHull P) (segment ℝ (w i) (w (finRotate n i))) ∧
        ∃! G : Set (Space 3), G ∈ contactCoreFacets P ∧ G ≠ F ∧
          segment ℝ (w i) (w (finRotate n i)) ⊆ G := by
      have hold := hedge (Fin.rev (finRotate n i))
      refine ⟨?_,?_,?_,?_⟩
      · intro h
        apply hold.1
        rw [finRotate_rev_finRotate]
        exact h.symm
      · rw [hseg]
        exact hold.2.1
      · rw [hseg]
        exact hold.2.2.1
      · rw [hseg]
        exact hold.2.2.2
    have hfrontW : intrinsicFrontier ℝ F = ⋃ i, segment ℝ (w i) (w (finRotate n i)) :=
      hfront.trans (iUnion_cyclic_reverse v (fun a b => segment ℝ a b) (fun _ _ => by rw [segment_symm])).symm
    have hradW : NormedSpace.normalize '' intrinsicFrontier ℝ F =
        ⋃ i, sphericalSegment (w i) (w (finRotate n i)) :=
      hrad.trans (iUnion_cyclic_reverse v sphericalSegment sphericalSegment_comm).symm
    refine ⟨n,hn,w,hwinj,hwrange,hedgeW,?_,hfrontW,hradW,?_⟩
    · intro p hp q hq
      exact (hlookup p hp q hq).trans (exists_cyclic_pair_reverse_iff v p q).symm
    · intro i r hr
      have hr' : r ∈ (contactCorePoints P ∩ F) \
          {v (Fin.rev (finRotate n i)),v (finRotate n (Fin.rev (finRotate n i)))} := by
        rw [finRotate_rev_finRotate,Set.pair_comm]
        exact hr
      have hnegative := hneg (Fin.rev (finRotate n i)) r hr'
      have hflip : tripleDet (w i) (w (finRotate n i)) r =
          -tripleDet (v (Fin.rev (finRotate n i))) (v (finRotate n (Fin.rev (finRotate n i)))) r := by
        rw [finRotate_rev_finRotate]
        exact tripleDet_swap_left _ _ _
      rw [hflip]
      exact neg_pos.mpr hnegative

theorem exists_contactCoreFacet_outward_boundary {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → Space 3,
      Function.Injective v ∧ Set.range v = contactCorePoints P ∩ F ∧
      (∀ i, v i ≠ v (finRotate n i) ∧
        IsExposed ℝ F (segment ℝ (v i) (v (finRotate n i))) ∧
        IsExposed ℝ (contactCoreHull P) (segment ℝ (v i) (v (finRotate n i))) ∧
        ∃! G : Set (Space 3), G ∈ contactCoreFacets P ∧ G ≠ F ∧
          segment ℝ (v i) (v (finRotate n i)) ⊆ G) ∧
      (∀ p ∈ contactCorePoints P ∩ F, ∀ q ∈ contactCorePoints P ∩ F,
        (p ≠ q ∧ IsExposed ℝ F (segment ℝ p q)) ↔
          ∃ i, (v i = p ∧ v (finRotate n i) = q) ∨ (v i = q ∧ v (finRotate n i) = p)) ∧
      intrinsicFrontier ℝ F = ⋃ i, segment ℝ (v i) (v (finRotate n i)) ∧
      (NormedSpace.normalize '' intrinsicFrontier ℝ F =
        ⋃ i, sphericalSegment (v i) (v (finRotate n i))) ∧
      (∀ i, ∀ r ∈ (contactCorePoints P ∩ F) \ {v i,v (finRotate n i)},
        0 < tripleDet (v i) (v (finRotate n i)) r) ∧
      ∃ ν : Space 3, ν ≠ 0 ∧ (∀ x ∈ contactCoreHull P, inner ℝ ν x ≤ 1) ∧
        F = {x ∈ contactCoreHull P | inner ℝ ν x = 1} ∧
        ∀ i, ∀ r ∈ (contactCorePoints P ∩ F) \ {v i,v (finRotate n i)},
          0 < tripleDet ν (v (finRotate n i)-v i) (r-v i) := by
  obtain ⟨n,hn,v,hinj,hrange,hedge,hlookup,hfront,hrad,hpos⟩ :=
    exists_contactCoreFacet_positive_boundary P hc hstar hF
  obtain ⟨ν,hν,hbound,hface,hcompat⟩ := exists_contactCoreFacet_outward_normal P hc hstar hF
  have hmem (i : Fin n) : v i ∈ contactCorePoints P ∩ F := by
    rw [← hrange]
    exact ⟨i,rfl⟩
  refine ⟨n,hn,v,hinj,hrange,hedge,hlookup,hfront,hrad,hpos,ν,hν,hbound,hface,?_⟩
  intro i r hr
  have hpr : v i ≠ r := fun h => hr.2 (Or.inl h.symm)
  have hqr : v (finRotate n i) ≠ r := fun h => hr.2 (Or.inr h.symm)
  exact (hcompat (v i) (v (finRotate n i)) r (hmem i) (hmem (finRotate n i)) hr.1
    (hedge i).1 hpr hqr).2.mp (hpos i r hr)

end LinePackings
