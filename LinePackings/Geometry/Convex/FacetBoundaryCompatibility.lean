module

public import LinePackings.Geometry.Contact.ContactFacetOrientedBoundary

/-! # Opposite traversal of every shared exposed facet chord

An oriented edge of one facet is located in any positive cyclic family
of its other facet by the complete exposed-edge lookup. Strict opposite
determinant signs rule out the same direction; injectivity makes the
reverse occurrence unique.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactCoreFacet_third_generators_nonempty (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) {p q : Space 3} (hpq : p ≠ q) :
    ((contactCorePoints P ∩ F) \ {p,q}).Nonempty := by
  refine Set.sdiff_nonempty_of_ncard_lt_ncard ?_ ((Set.finite_singleton q).insert p)
  rw [Set.ncard_pair hpq]
  have h := three_le_ncard_contactCoreFacet_generators P hc hstar hF
  omega

theorem existsUnique_reverse_shared_facet_edge (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hFG : F ≠ G) {p q : Space 3}
    (hp : p ∈ contactCorePoints P ∩ F) (hq : q ∈ contactCorePoints P ∩ F) (hpq : p ≠ q)
    (hedge : IsExposed ℝ (contactCoreHull P) (segment ℝ p q)) (hsegG : segment ℝ p q ⊆ G)
    (hposF : ∀ r ∈ (contactCorePoints P ∩ F) \ {p,q}, 0 < tripleDet p q r)
    {m : ℕ} (w : Fin m → Space 3) (hinj : Function.Injective w)
    (hlookup : ∀ a ∈ contactCorePoints P ∩ G, ∀ b ∈ contactCorePoints P ∩ G,
      (a ≠ b ∧ IsExposed ℝ G (segment ℝ a b)) ↔
        ∃ j, (w j = a ∧ w (finRotate m j) = b) ∨ (w j = b ∧ w (finRotate m j) = a))
    (hposG : ∀ j, ∀ s ∈ (contactCorePoints P ∩ G) \ {w j,w (finRotate m j)},
      0 < tripleDet (w j) (w (finRotate m j)) s) :
    ∃! j, w j = q ∧ w (finRotate m j) = p := by
  have hpG : p ∈ contactCorePoints P ∩ G := ⟨hp.1,hsegG (left_mem_segment ℝ p q)⟩
  have hqG : q ∈ contactCorePoints P ∩ G := ⟨hq.1,hsegG (right_mem_segment ℝ p q)⟩
  have heG : IsExposed ℝ G (segment ℝ p q) := hedge.mono hG.1.subset hsegG
  obtain ⟨j,hforward | hreverse⟩ := (hlookup p hpG q hqG).mp ⟨hpq,heG⟩
  · obtain ⟨r,hr⟩ := contactCoreFacet_third_generators_nonempty P hc hstar hF hpq
    obtain ⟨s,hs⟩ := contactCoreFacet_third_generators_nonempty P hc hstar hG hpq
    have hs' : s ∈ (contactCorePoints P ∩ G) \ {w j,w (finRotate m j)} := by
      rwa [hforward.1,hforward.2]
    have hpositive : 0 < tripleDet p q s := by
      have h := hposG j s hs'
      rwa [hforward.1,hforward.2] at h
    have hnegative := contactCoreFacets_edge_det_mul_neg P hc hstar hF hG hFG
      ⟨hp.1,hp.2,hpG.2⟩ ⟨hq.1,hq.2,hqG.2⟩ hpq hr hs
    exact False.elim (lt_asymm (mul_pos (hposF r hr) hpositive) hnegative)
  · refine ⟨j,hreverse,?_⟩
    intro k hk
    exact hinj (hk.1.trans hreverse.1.symm)

theorem contactCoreFacets_opposite_boundary_edges (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (hFG : F ≠ G) {n m : ℕ} (v : Fin n → Space 3) (w : Fin m → Space 3)
    (hrange : Set.range v = contactCorePoints P ∩ F) (hwinj : Function.Injective w)
    (hedge : ∀ i, v i ≠ v (finRotate n i) ∧
      IsExposed ℝ (contactCoreHull P) (segment ℝ (v i) (v (finRotate n i))))
    (hposF : ∀ i, ∀ r ∈ (contactCorePoints P ∩ F) \ {v i,v (finRotate n i)},
      0 < tripleDet (v i) (v (finRotate n i)) r)
    (hlookup : ∀ a ∈ contactCorePoints P ∩ G, ∀ b ∈ contactCorePoints P ∩ G,
      (a ≠ b ∧ IsExposed ℝ G (segment ℝ a b)) ↔
        ∃ j, (w j = a ∧ w (finRotate m j) = b) ∨ (w j = b ∧ w (finRotate m j) = a))
    (hposG : ∀ j, ∀ s ∈ (contactCorePoints P ∩ G) \ {w j,w (finRotate m j)},
      0 < tripleDet (w j) (w (finRotate m j)) s) :
    ∀ i, segment ℝ (v i) (v (finRotate n i)) ⊆ G →
      ∃! j, w j = v (finRotate n i) ∧ w (finRotate m j) = v i := by
  have hmem (i : Fin n) : v i ∈ contactCorePoints P ∩ F := by
    rw [← hrange]
    exact ⟨i,rfl⟩
  intro i hseg
  exact existsUnique_reverse_shared_facet_edge P hc hstar hF hG hFG
    (hmem i) (hmem (finRotate n i)) (hedge i).1 (hedge i).2 hseg (hposF i) w hwinj hlookup hposG

end LinePackings
