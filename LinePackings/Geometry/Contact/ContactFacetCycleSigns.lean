module

public import LinePackings.Geometry.Contact.ContactFacetDeterminantSigns
public import LinePackings.Geometry.Topology.CyclicOrderTools

/-! # One determinant sign along the whole actual facet cycle

Successive triples compare the signs of adjacent edges by the cyclic
determinant identity. Finite rotation then propagates the sign to every
edge, and the facet sign theorem extends it to every third generator.
-/

public section

namespace LinePackings

theorem contactCoreFacet_cycle_uniform_sign {N n : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hn : 3 ≤ n)
    (v : Fin n → Space 3) (hinj : Function.Injective v) (hrange : Set.range v = contactCorePoints P ∩ F)
    (hedge : ∀ i, IsExposed ℝ F (segment ℝ (v i) (v (finRotate n i)))) :
    (∀ i, ∀ r ∈ (contactCorePoints P ∩ F) \ {v i,v (finRotate n i)},
      0 < tripleDet (v i) (v (finRotate n i)) r) ∨
    (∀ i, ∀ r ∈ (contactCorePoints P ∩ F) \ {v i,v (finRotate n i)},
      tripleDet (v i) (v (finRotate n i)) r < 0) := by
  classical
  let σ := finRotate n
  have hmem (i : Fin n) : v i ∈ contactCorePoints P ∩ F := by
    rw [← hrange]
    exact ⟨i,rfl⟩
  have hne (i : Fin n) : v i ≠ v (σ i) := by
    intro h
    exact finRotate_ne_self_of_two_le (by omega) i (hinj h).symm
  have hne2 (i : Fin n) : v i ≠ v (σ (σ i)) := by
    intro h
    exact finRotate_twice_ne_self_of_three_le hn i (hinj h).symm
  let a : Fin n → ℝ := fun i => tripleDet (v i) (v (σ i)) (v (σ (σ i)))
  have ha (i : Fin n) : a i ≠ 0 :=
    tripleDet_ne_zero_of_contactCoreFacet P hc hstar hF (hmem i) (hmem (σ i)) (hmem (σ (σ i)))
      (hne i) (hne2 i) (hne (σ i))
  have href (i : Fin n) : v (σ (σ i)) ∈ (contactCorePoints P ∩ F) \ {v i,v (σ i)} := by
    refine ⟨hmem _,?_⟩
    rintro (h | h)
    · exact hne2 i h.symm
    · exact hne (σ i) h.symm
  have hproduct (i : Fin n) : 0 < a i * a (σ i) := by
    have hr : v i ∈ (contactCorePoints P ∩ F) \ {v (σ i),v (σ (σ i))} := by
      refine ⟨hmem i,?_⟩
      rintro (h | h)
      · exact hne i h
      · exact hne2 i h
    have hs : v (σ (σ (σ i))) ∈ (contactCorePoints P ∩ F) \ {v (σ i),v (σ (σ i))} := by
      refine ⟨hmem _,?_⟩
      rintro (h | h)
      · exact hne2 (σ i) h.symm
      · exact hne (σ (σ i)) h.symm
    have h := contactCoreFacet_edge_det_mul_pos P hc hstar hF
      (hmem (σ i)).1 (hmem (σ (σ i))).1 (hne (σ i)) (hedge (σ i)) hr hs
    change 0 < tripleDet (v i) (v (σ i)) (v (σ (σ i))) *
      tripleDet (v (σ i)) (v (σ (σ i))) (v (σ (σ (σ i))))
    rwa [tripleDet_cyclic (v i) (v (σ i)) (v (σ (σ i)))]
  have hpositive (i : Fin n) : 0 < a i ↔ 0 < a (σ i) := by
    rcases mul_pos_iff.mp (hproduct i) with h | h
    · exact ⟨fun _ => h.2,fun _ => h.1⟩
    · exact ⟨fun hi => False.elim (lt_asymm hi h.1),fun hi => False.elim (lt_asymm hi h.2)⟩
  have hall (i : Fin n) : 0 < a i ↔ 0 < a ⟨0,by omega⟩ :=
    iff_zero_of_finRotate_invariant (by omega) (fun j => 0 < a j) hpositive i
  by_cases hzero : 0 < a ⟨0,by omega⟩
  · left
    intro i r hr
    have h := contactCoreFacet_edge_det_mul_pos P hc hstar hF
      (hmem i).1 (hmem (σ i)).1 (hne i) (hedge i) (href i) hr
    exact (mul_pos_iff_of_pos_left ((hall i).mpr hzero)).mp h
  · right
    intro i r hr
    have hai : a i < 0 := lt_of_le_of_ne
      (le_of_not_gt (fun hi => hzero ((hall i).mp hi))) (ha i)
    have h := contactCoreFacet_edge_det_mul_pos P hc hstar hF
      (hmem i).1 (hmem (σ i)).1 (hne i) (hedge i) (href i) hr
    rcases mul_pos_iff.mp h with h | h
    · exact False.elim (lt_asymm hai h.1)
    · exact h.2

end LinePackings
