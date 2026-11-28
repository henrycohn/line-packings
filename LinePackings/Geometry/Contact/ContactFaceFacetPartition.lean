module

public import LinePackings.Geometry.Contact.ContactFaceFacets
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Data.Set.Card

/-! # The facet assignment identifies actual contact faces

Equal assignments give equal whole contact faces, and distinct contact
faces have disjoint nonempty assignments. All initial facets are assigned.
There are finitely many actual contact faces, at most as many as initial
facets. No representative face or facet is defined by arbitrary choice.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactFaceFacets_eq_iff (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x y : ContactFaceBase P) :
    contactFaceFacets P x = contactFaceFacets P y ↔ contactFace P x = contactFace P y := by
  constructor
  · intro h
    rw [contactFace_eq_union_facets_inter_complement P hc hstar x,
      contactFace_eq_union_facets_inter_complement P hc hstar y,h]
  · intro h
    ext F
    simp only [mem_contactFaceFacets,h]

theorem contactFaceFacets_eq_of_mem (P : LinePacking 3 N) (x y : ContactFaceBase P)
    (hy : y.val ∈ contactFace P x) : contactFaceFacets P x = contactFaceFacets P y := by
  ext F
  simp only [mem_contactFaceFacets,contactFace_eq_of_mem P x y hy]

theorem disjoint_contactFaceFacets_of_ne (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x y : ContactFaceBase P)
    (hne : contactFace P x ≠ contactFace P y) :
    Disjoint (contactFaceFacets P x) (contactFaceFacets P y) := by
  apply Set.disjoint_left.mpr
  intro F hx hy
  obtain ⟨z,hz⟩ := (isPathConnected_interior_sphere_normalize_contactCoreFacet P hc hstar hx.1).nonempty
  exact Set.disjoint_left.mp (disjoint_contactFaces_of_ne P x y hne)
    ((facetInterior_inter_contactFace_nonempty_iff P hc hstar hx.1 x).mp hx.2 hz)
    ((facetInterior_inter_contactFace_nonempty_iff P hc hstar hy.1 y).mp hy.2 hz)

theorem union_contactFaceFacets (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    (⋃ x : ContactFaceBase P, contactFaceFacets P x) = contactCoreFacets P := by
  apply Set.Subset.antisymm
  · intro F hF
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hF
    exact hx.1
  · intro F hF
    obtain ⟨x,hx,_⟩ := exists_contactFace_contains_facet_interior P hc hstar hF
    exact Set.mem_iUnion.mpr ⟨x,hF,(facetInterior_inter_contactFace_nonempty_iff P hc hstar hF x).mpr hx⟩

theorem finite_range_contactFaceFacets (P : LinePacking 3 N) :
    (Set.range (contactFaceFacets P)).Finite := by
  apply (contactCoreFacets_finite P).powerset.subset
  rintro _ ⟨x,rfl⟩
  exact contactFaceFacets_subset P x

theorem finite_range_contactFace (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    (Set.range (contactFace P)).Finite := by
  let f (A : Set (Set (Space 3))) : Set (UnitSphere (Space 3)) :=
    (⋃ F ∈ A, {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) ∩ (sphereContactTrace P)ᶜ
  apply ((finite_range_contactFaceFacets P).image f).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨contactFaceFacets P x,⟨x,rfl⟩,(contactFace_eq_union_facets_inter_complement P hc hstar x).symm⟩

theorem ncard_contactFaces_le_contactCoreFacets (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    (Set.range (contactFace P)).ncard ≤ (contactCoreFacets P).ncard := by
  classical
  have hpick (C : Set.range (contactFace P)) :
      ∃ F : contactCoreFacets P,
        interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F.val} ⊆ C.val := by
    obtain ⟨x,hx⟩ := C.property
    obtain ⟨F,hF⟩ := contactFaceFacets_nonempty P hc hstar x
    refine ⟨⟨F,hF.1⟩,?_⟩
    rw [← hx]
    exact (facetInterior_inter_contactFace_nonempty_iff P hc hstar hF.1 x).mp hF.2
  let f (C : Set.range (contactFace P)) : contactCoreFacets P := Classical.choose (hpick C)
  have hf (C : Set.range (contactFace P)) :
      interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' (f C).val} ⊆ C.val :=
    Classical.choose_spec (hpick C)
  have hinj : Function.Injective f := by
    intro C D heq
    obtain ⟨z,hz⟩ := (isPathConnected_interior_sphere_normalize_contactCoreFacet P hc hstar (f C).property).nonempty
    have hzC := hf C hz
    have hzD := hf D (heq ▸ hz)
    obtain ⟨x,hx⟩ := C.property
    obtain ⟨y,hy⟩ := D.property
    have hzx : z ∈ contactFace P x := hx.symm ▸ hzC
    have hzy : z ∈ contactFace P y := hy.symm ▸ hzD
    apply Subtype.ext
    exact hx.symm.trans (((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm).trans hy)
  let : Finite (contactCoreFacets P) := (contactCoreFacets_finite P).to_subtype
  exact Nat.card_le_card_of_injective f hinj

end LinePackings
