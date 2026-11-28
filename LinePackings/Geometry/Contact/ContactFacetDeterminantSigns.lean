module

public import LinePackings.Geometry.SpatialDeterminant
public import LinePackings.Geometry.Convex.FacetSeparatingPlanes
public import LinePackings.Geometry.Contact.ContactFacetSubfaces

/-! # Strict determinant signs on actual shared facet edges

The existing separator's weak cone inequalities become strict at every
third core generator. Comparing linear forms on a spanning triple then
gives determinant signs on all generators, including coplanar groups.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem tripleDet_ne_zero_of_contactCoreFacet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) {p q r : Space 3}
    (hp : p ∈ contactCorePoints P ∩ F) (hq : q ∈ contactCorePoints P ∩ F)
    (hr : r ∈ contactCorePoints P ∩ F) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    tripleDet p q r ≠ 0 := by
  obtain ⟨f,_,_,hface⟩ := contactCoreFacet_support P hc hstar hF
  have hheight (x : Space 3) (hx : x ∈ F) : f x = 1 := by rw [hface] at hx; exact hx.2
  exact tripleDet_ne_zero_of_common_height
    (norm_eq_one_of_mem_contactCorePoints P hp.1) (norm_eq_one_of_mem_contactCorePoints P hq.1)
    (norm_eq_one_of_mem_contactCorePoints P hr.1) hpq hpr hqr f
    (hheight p hp.2) (hheight q hq.2) (hheight r hr.2)

theorem exists_strict_contactCoreFacet_separator (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hFG : F ≠ G) {p q : Space 3}
    (hp : p ∈ contactCorePoints P ∩ (F ∩ G)) (hq : q ∈ contactCorePoints P ∩ (F ∩ G)) (hpq : p ≠ q) :
    ∃ h : Space 3 →L[ℝ] ℝ, h ≠ 0 ∧
      LinearMap.ker h.toLinearMap = Submodule.span ℝ ({p,q} : Set (Space 3)) ∧
      (∀ r ∈ contactCorePoints P ∩ F, r ≠ p → r ≠ q → 0 < h r) ∧
      ∀ s ∈ contactCorePoints P ∩ G, s ≠ p → s ≠ q → h s < 0 := by
  obtain ⟨h,hne,hker,hpos,hneg⟩ := exists_contactCoreFacet_separating_plane P hc hstar hF hG hFG
    hpq hp.2.1 hq.2.1 hp.2.2 hq.2.2
  refine ⟨h,hne,hker,?_,?_⟩
  · intro r hr hrp hrq
    have hd := tripleDet_ne_zero_of_contactCoreFacet P hc hstar hF
      ⟨hp.1,hp.2.1⟩ ⟨hq.1,hq.2.1⟩ hr hpq (Ne.symm hrp) (Ne.symm hrq)
    have hnr : h r ≠ 0 := by
      intro hz
      have hm : r ∈ LinearMap.ker h.toLinearMap := hz
      rw [hker] at hm
      exact hd (tripleDet_eq_zero_of_mem_span_pair hm)
    exact lt_of_le_of_ne (hpos r (Submodule.subset_span hr.2)) (Ne.symm hnr)
  · intro s hs hsp hsq
    have hd := tripleDet_ne_zero_of_contactCoreFacet P hc hstar hG
      ⟨hp.1,hp.2.2⟩ ⟨hq.1,hq.2.2⟩ hs hpq (Ne.symm hsp) (Ne.symm hsq)
    have hns : h s ≠ 0 := by
      intro hz
      have hm : s ∈ LinearMap.ker h.toLinearMap := hz
      rw [hker] at hm
      exact hd (tripleDet_eq_zero_of_mem_span_pair hm)
    exact lt_of_le_of_ne (hneg s (Submodule.subset_span hs.2)) hns

private theorem scaled_det_product {p q r s : Space 3}
    (hspan : Submodule.span ℝ ({p,q,r} : Set (Space 3)) = ⊤)
    (h : Space 3 →L[ℝ] ℝ) (hp : h p = 0) (hq : h q = 0) :
    h r * (tripleDet p q r * tripleDet p q s) =
      (tripleDet p q r * tripleDet p q r) * h s := by
  have heq := tripleDet_mul_eq_mul_of_span hspan h.toLinearMap hp hq s
  change h r * tripleDet p q s = tripleDet p q r * h s at heq
  rw [mul_left_comm,mul_assoc,heq]

theorem contactCoreFacet_edge_det_mul_pos (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) {p q r s : Space 3}
    (hp : p ∈ contactCorePoints P) (hq : q ∈ contactCorePoints P) (hpq : p ≠ q)
    (hedge : IsExposed ℝ F (segment ℝ p q))
    (hr : r ∈ (contactCorePoints P ∩ F) \ {p,q})
    (hs : s ∈ (contactCorePoints P ∩ F) \ {p,q}) :
    0 < tripleDet p q r * tripleDet p q s := by
  obtain ⟨G,⟨hG,hGF,hsegG⟩,_⟩ := existsUnique_other_facet_of_exposed_chord P hc hstar hF hp hq hpq hedge
  have hpF := hedge.subset (left_mem_segment ℝ p q)
  have hqF := hedge.subset (right_mem_segment ℝ p q)
  have hpG := hsegG (left_mem_segment ℝ p q)
  have hqG := hsegG (right_mem_segment ℝ p q)
  have hrp : r ≠ p := fun h => hr.2 (Or.inl h)
  have hrq : r ≠ q := fun h => hr.2 (Or.inr h)
  have hsp : s ≠ p := fun h => hs.2 (Or.inl h)
  have hsq : s ≠ q := fun h => hs.2 (Or.inr h)
  obtain ⟨h,_,hker,hpos,_⟩ := exists_strict_contactCoreFacet_separator P hc hstar hF hG (Ne.symm hGF)
    ⟨hp,hpF,hpG⟩ ⟨hq,hqF,hqG⟩ hpq
  have hhp : h p = 0 := by
    have hm : p ∈ Submodule.span ℝ ({p,q} : Set (Space 3)) := Submodule.subset_span (Set.mem_insert p _)
    rw [← hker] at hm
    exact hm
  have hhq : h q = 0 := by
    have hm : q ∈ Submodule.span ℝ ({p,q} : Set (Space 3)) :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton q))
    rw [← hker] at hm
    exact hm
  obtain ⟨f,_,_,hface⟩ := contactCoreFacet_support P hc hstar hF
  have hheight (x : Space 3) (hx : x ∈ F) : f x = 1 := by rw [hface] at hx; exact hx.2
  have hspan := span_unit_triple_of_common_height
    (norm_eq_one_of_mem_contactCorePoints P hp) (norm_eq_one_of_mem_contactCorePoints P hq)
    (norm_eq_one_of_mem_contactCorePoints P hr.1.1) hpq (Ne.symm hrp) (Ne.symm hrq) f
    (hheight p hpF) (hheight q hqF) (hheight r hr.1.2)
  have hd := tripleDet_ne_zero_of_contactCoreFacet P hc hstar hF ⟨hp,hpF⟩ ⟨hq,hqF⟩ hr.1 hpq
    (Ne.symm hrp) (Ne.symm hrq)
  apply (mul_pos_iff_of_pos_left (hpos r hr.1 hrp hrq)).mp
  rw [scaled_det_product hspan h hhp hhq]
  exact mul_pos (mul_self_pos.mpr hd) (hpos s hs.1 hsp hsq)

theorem contactCoreFacets_edge_det_mul_neg (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hFG : F ≠ G) {p q r s : Space 3}
    (hp : p ∈ contactCorePoints P ∩ (F ∩ G)) (hq : q ∈ contactCorePoints P ∩ (F ∩ G)) (hpq : p ≠ q)
    (hr : r ∈ (contactCorePoints P ∩ F) \ {p,q})
    (hs : s ∈ (contactCorePoints P ∩ G) \ {p,q}) :
    tripleDet p q r * tripleDet p q s < 0 := by
  have hrp : r ≠ p := fun h => hr.2 (Or.inl h)
  have hrq : r ≠ q := fun h => hr.2 (Or.inr h)
  have hsp : s ≠ p := fun h => hs.2 (Or.inl h)
  have hsq : s ≠ q := fun h => hs.2 (Or.inr h)
  obtain ⟨h,_,hker,hpos,hneg⟩ := exists_strict_contactCoreFacet_separator P hc hstar hF hG hFG hp hq hpq
  have hhp : h p = 0 := by
    have hm : p ∈ Submodule.span ℝ ({p,q} : Set (Space 3)) := Submodule.subset_span (Set.mem_insert p _)
    rw [← hker] at hm
    exact hm
  have hhq : h q = 0 := by
    have hm : q ∈ Submodule.span ℝ ({p,q} : Set (Space 3)) :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton q))
    rw [← hker] at hm
    exact hm
  obtain ⟨f,_,_,hface⟩ := contactCoreFacet_support P hc hstar hF
  have hheight (x : Space 3) (hx : x ∈ F) : f x = 1 := by rw [hface] at hx; exact hx.2
  have hspan := span_unit_triple_of_common_height
    (norm_eq_one_of_mem_contactCorePoints P hp.1) (norm_eq_one_of_mem_contactCorePoints P hq.1)
    (norm_eq_one_of_mem_contactCorePoints P hr.1.1) hpq (Ne.symm hrp) (Ne.symm hrq) f
    (hheight p hp.2.1) (hheight q hq.2.1) (hheight r hr.1.2)
  have hd := tripleDet_ne_zero_of_contactCoreFacet P hc hstar hF
    ⟨hp.1,hp.2.1⟩ ⟨hq.1,hq.2.1⟩ hr.1 hpq (Ne.symm hrp) (Ne.symm hrq)
  apply (mul_lt_mul_iff_right₀ (hpos r hr.1 hrp hrq)).mp
  rw [mul_zero,scaled_det_product hspan h hhp hhq]
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hd) (hneg s hs.1 hsp hsq)

end LinePackings
