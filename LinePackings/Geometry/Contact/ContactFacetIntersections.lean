module

public import LinePackings.Geometry.Contact.ContactFacetRadial
public import LinePackings.Geometry.UnitHeightIndependence
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-! # Exact intersections of distinct initial contact-core facets

The intersection is recovered from all common core generators. Three
distinct common unit generators at height one would span three-space and
force the normalized supports to agree. Thus the intersection is empty,
one actual core point, or the full chord of two actual core points.
Such a hull ridge is not asserted to be a packing contact.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactCoreFacet_inter_eq_convexHull (P : LinePacking 3 N)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P) :
    F ∩ G = convexHull ℝ (contactCorePoints P ∩ (F ∩ G)) :=
  exposed_eq_convexHull_inter (hF.1.inter hG.1)

theorem contactCoreFacet_common_generators_ncard_le_two (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hne : F ≠ G) : (contactCorePoints P ∩ (F ∩ G)).ncard ≤ 2 := by
  have hfinite : (contactCorePoints P ∩ (F ∩ G)).Finite :=
    (contactCorePoints_finite P).subset Set.inter_subset_left
  by_contra! hcard
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩ := (Set.two_lt_ncard_iff hfinite).mp hcard
  obtain ⟨f,_,_,hfaceF⟩ := contactCoreFacet_support P hc hstar hF
  obtain ⟨g,_,_,hfaceG⟩ := contactCoreFacet_support P hc hstar hG
  have hf (x : Space 3) (hx : x ∈ F) : f x = 1 := by rw [hfaceF] at hx; exact hx.2
  have hg (x : Space 3) (hx : x ∈ G) : g x = 1 := by rw [hfaceG] at hx; exact hx.2
  have htriple := span_unit_triple_of_common_height
    (norm_eq_one_of_mem_contactCorePoints P hp.1) (norm_eq_one_of_mem_contactCorePoints P hq.1)
    (norm_eq_one_of_mem_contactCorePoints P hr.1) hpq hpr hqr f
    (hf p hp.2.1) (hf q hq.2.1) (hf r hr.2.1)
  have hspan : Submodule.span ℝ (contactCorePoints P ∩ (F ∩ G)) = ⊤ := by
    apply top_unique
    rw [← htriple]
    apply Submodule.span_mono
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨hp,hq,hr⟩
  have hker : Submodule.span ℝ (contactCorePoints P ∩ (F ∩ G)) ≤ LinearMap.ker (f-g).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x ⟨_,hxF,hxG⟩
    change f x-g x = 0
    rw [hf x hxF,hg x hxG,sub_self]
  rw [hspan] at hker
  have heq : f = g := by
    ext x
    have h := hker (show x ∈ (⊤ : Submodule ℝ (Space 3)) from trivial)
    change f x-g x = 0 at h
    exact sub_eq_zero.mp h
  apply hne
  rw [hfaceF,hfaceG,heq]

theorem contactCoreFacet_inter_trichotomy (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hne : F ≠ G) :
    F ∩ G = ∅ ∨ (∃ p ∈ contactCorePoints P, F ∩ G = {p}) ∨
      ∃ p ∈ contactCorePoints P, ∃ q ∈ contactCorePoints P, p ≠ q ∧ F ∩ G = segment ℝ p q := by
  let A := contactCorePoints P ∩ (F ∩ G)
  have hfinite : A.Finite := (contactCorePoints_finite P).subset Set.inter_subset_left
  have hle : A.ncard ≤ 2 := contactCoreFacet_common_generators_ncard_le_two P hc hstar hF hG hne
  have hcases : A.ncard = 0 ∨ A.ncard = 1 ∨ A.ncard = 2 := by omega
  rcases hcases with h | h | h
  · left
    rw [contactCoreFacet_inter_eq_convexHull P hF hG]
    change convexHull ℝ A = ∅
    rw [(Set.ncard_eq_zero hfinite).mp h,convexHull_empty]
  · obtain ⟨p,hp⟩ := Set.ncard_eq_one.mp h
    have hpA : p ∈ A := by rw [hp]; exact Set.mem_singleton p
    refine Or.inr (Or.inl ⟨p,hpA.1,?_⟩)
    rw [contactCoreFacet_inter_eq_convexHull P hF hG]
    change convexHull ℝ A = {p}
    rw [hp,convexHull_singleton]
  · obtain ⟨p,q,hpq,hA⟩ := Set.ncard_eq_two.mp h
    have hpA : p ∈ A := by rw [hA]; exact Set.mem_insert p _
    have hqA : q ∈ A := by rw [hA]; exact Set.mem_insert_of_mem _ (Set.mem_singleton q)
    refine Or.inr (Or.inr ⟨p,hpA.1,q,hqA.1,hpq,?_⟩)
    rw [contactCoreFacet_inter_eq_convexHull P hF hG]
    change convexHull ℝ A = segment ℝ p q
    rw [hA,convexHull_pair]

theorem contactCoreFacet_common_generators_eq_pair (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hne : F ≠ G) {p q : Space 3} (hp : p ∈ contactCorePoints P) (hq : q ∈ contactCorePoints P)
    (hpq : p ≠ q) (hpF : p ∈ F) (hqF : q ∈ F) (hpG : p ∈ G) (hqG : q ∈ G) :
    contactCorePoints P ∩ (F ∩ G) = {p,q} := by
  let A := contactCorePoints P ∩ (F ∩ G)
  have hfinite : A.Finite := (contactCorePoints_finite P).subset Set.inter_subset_left
  have hsub : ({p,q} : Set (Space 3)) ⊆ A := by
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨⟨hp,hpF,hpG⟩,⟨hq,hqF,hqG⟩⟩
  have hcard : A.ncard ≤ ({p,q} : Set (Space 3)).ncard := by
    rw [Set.ncard_pair hpq]
    exact contactCoreFacet_common_generators_ncard_le_two P hc hstar hF hG hne
  exact (Set.eq_of_subset_of_ncard_le hsub hcard hfinite).symm

theorem contactCoreFacet_inter_eq_segment (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hne : F ≠ G) {p q : Space 3} (hp : p ∈ contactCorePoints P) (hq : q ∈ contactCorePoints P)
    (hpq : p ≠ q) (hpF : p ∈ F) (hqF : q ∈ F) (hpG : p ∈ G) (hqG : q ∈ G) :
    F ∩ G = segment ℝ p q := by
  rw [contactCoreFacet_inter_eq_convexHull P hF hG,
    contactCoreFacet_common_generators_eq_pair P hc hstar hF hG hne hp hq hpq hpF hqF hpG hqG,
    convexHull_pair]

end LinePackings
