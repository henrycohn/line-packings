module

public import LinePackings.Geometry.Contact.ContactCoreHalfspaces
public import LinePackings.Geometry.Contact.ContactFacetCircle
public import LinePackings.Geometry.Contact.ContactFacetIntersections
public import LinePackings.Geometry.FiniteCentroidInequalities

/-! # The all-generator centroid is strict for every other actual facet

All original core generators in the chosen facet occur with equal positive
weights. Distinct facets share at most two generators, while every facet
has at least three. No strict convexity of the polygon is assumed.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactCoreFacet_centroid_supports (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (a : {F : Set (Space 3) // F ∈ contactCoreFacets P} → Space 3 →L[ℝ] ℝ)
    (ha : ∀ F, (∀ x ∈ contactCoreHull P, a F x ≤ 1) ∧
      F.val = {x ∈ contactCoreHull P | a F x = 1})
    (F₀ : {F : Set (Space 3) // F ∈ contactCoreFacets P}) :
    let s := ((contactCorePoints_finite P).subset
      (Set.inter_subset_left (t := F₀.val))).toFinset
    let u := s.centroid ℝ id
    u ∈ F₀.val ∧ a F₀ u = 1 ∧ ∀ F, F ≠ F₀ → a F u < 1 := by
  classical
  let S := contactCorePoints P ∩ F₀.val
  have hS : S.Finite := (contactCorePoints_finite P).subset Set.inter_subset_left
  let s := hS.toFinset
  let u := s.centroid ℝ id
  change u ∈ F₀.val ∧ a F₀ u = 1 ∧ ∀ F, F ≠ F₀ → a F u < 1
  have hcard : 3 ≤ S.ncard := three_le_ncard_contactCoreFacet_generators P hc hstar F₀.property
  have hSne : S.Nonempty := (Set.ncard_pos hS).mp (by omega)
  have hs : s.Nonempty := by
    obtain ⟨x,hx⟩ := hSne
    exact ⟨x,hS.mem_toFinset.mpr hx⟩
  have hu : u ∈ F₀.val := by
    rw [contactCoreFace_eq_convexHull P F₀.property.1]
    simpa only [u,s,Set.Finite.coe_toFinset] using s.centroid_mem_convexHull hs (R := ℝ)
  have hheight : a F₀ u = 1 := by
    have h := hu
    rw [(ha F₀).2] at h
    exact h.2
  refine ⟨hu,hheight,?_⟩
  intro F hne
  have hneSets : F₀.val ≠ F.val := fun h => hne (Subtype.ext h.symm)
  have hstrict : ∃ x ∈ S, x ∉ F.val := by
    by_contra hnot
    have hsub : S ⊆ contactCorePoints P ∩ (F₀.val ∩ F.val) := by
      intro x hx
      refine ⟨hx.1,hx.2,?_⟩
      by_contra hxnot
      exact hnot ⟨x,hx,hxnot⟩
    have hle := Set.ncard_le_ncard hsub
      ((contactCorePoints_finite P).subset Set.inter_subset_left)
    have htwo := contactCoreFacet_common_generators_ncard_le_two P hc hstar
      F₀.property F.property hneSets
    omega
  apply linearMap_centroid_lt s hs (a F).toLinearMap 1
  · intro x hx
    exact (ha F).1 x (subset_convexHull ℝ _ (hS.mem_toFinset.mp hx).1)
  · obtain ⟨x,hx,hxnot⟩ := hstrict
    have hxK : x ∈ contactCoreHull P := subset_convexHull ℝ _ hx.1
    have hneq : a F x ≠ 1 := by
      intro heq
      apply hxnot
      rw [(ha F).2]
      exact ⟨hxK,heq⟩
    exact ⟨x,hS.mem_toFinset.mpr hx,lt_of_le_of_ne ((ha F).1 x hxK) hneq⟩

end LinePackings
