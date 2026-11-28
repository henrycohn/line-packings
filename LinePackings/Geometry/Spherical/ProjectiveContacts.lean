module

public import LinePackings.Geometry.Contact.ContactConnectedness

/-!
# The projective contact graph and its connected core

The unsigned projective graph uses exactly the absolute-inner-product
contacts of the original line labels. Projection from the actual antipodal
lift preserves adjacency and maps onto the nonisolated projective vertices.
Connectedness therefore descends to the projective contact core.
-/

@[expose] public section

namespace LinePackings

noncomputable def projectiveContactGraph {d N : ℕ} (X : Configuration d N) :
    SimpleGraph (Fin N) where
  Adj i j := j ∈ contactNeighbors X i
  symm := ⟨by
    intro i j h
    obtain ⟨hji, hij⟩ := mem_contactNeighbors.mp h
    exact mem_contactNeighbors.mpr ⟨hji.symm, by simpa only [real_inner_comm] using hij⟩⟩
  loopless := ⟨fun _ h => (mem_contactNeighbors.mp h).1 rfl⟩

theorem projectiveContactGraph_adj_iff {d N : ℕ} (X : Configuration d N) (i j : Fin N) :
    (projectiveContactGraph X).Adj i j ↔
      j ≠ i ∧ |inner ℝ (X i) (X j)| = coherence X := mem_contactNeighbors

theorem lifted_contact_projective_adj {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) {u v : LiftedVertex N}
    (huv : (liftedContactGraph X).Adj u v) :
    (projectiveContactGraph X).Adj u.1 v.1 :=
  liftedContactGraph_adj_contactNeighbor (u := u) (v := v) hunit huv

theorem exists_positive_lift_neighbor {d N : ℕ} {X : Configuration d N} {i j : Fin N}
    (hij : (projectiveContactGraph X).Adj i j) :
    ∃ v : LiftedVertex N, v.1 = j ∧ (liftedContactGraph X).Adj (i, false) v := by
  obtain ⟨hji, habs⟩ := (projectiveContactGraph_adj_iff X i j).mp hij
  rcases (abs_eq (coherence_nonneg X)).mp habs with h | h
  · refine ⟨(j, false), rfl, ?_, h⟩
    exact fun heq => hji (congrArg Prod.fst heq).symm
  · refine ⟨(j, true), rfl, ?_, ?_⟩
    · exact fun heq => hji (congrArg Prod.fst heq).symm
    · change inner ℝ (X i) (-X j) = coherence X
      rw [inner_neg_right, h, neg_neg]

theorem lifted_support_fst_mem {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) {u : LiftedVertex N}
    (hu : u ∈ (liftedContactGraph X).support) :
    u.1 ∈ (projectiveContactGraph X).support := by
  obtain ⟨v, hv⟩ := (SimpleGraph.mem_support _).mp hu
  exact (SimpleGraph.mem_support _).mpr
    ⟨v.1, lifted_contact_projective_adj (u := u) (v := v) hunit hv⟩

theorem projective_contact_core_connected {N : ℕ} {X : Configuration 3 N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc0 : 0 < coherence X) (hc1 : coherence X < 1)
    (hstar : StrictContactStars X) :
    ((projectiveContactGraph X).induce (projectiveContactGraph X).support).Connected := by
  let f : ((liftedContactGraph X).induce (liftedContactGraph X).support) →g
      ((projectiveContactGraph X).induce (projectiveContactGraph X).support) :=
    { toFun := fun u => ⟨u.val.1, lifted_support_fst_mem hunit u.property⟩
      map_rel' := by
        intro u v huv
        exact lifted_contact_projective_adj (u := u.val) (v := v.val) hunit huv }
  have hsurj : Function.Surjective f := by
    intro i
    obtain ⟨j, hj⟩ := (SimpleGraph.mem_support _).mp i.property
    obtain ⟨v, _, hv⟩ := exists_positive_lift_neighbor hj
    refine ⟨⟨(i.val, false), hv.mem_support_left⟩, ?_⟩
    exact Subtype.ext rfl
  exact SimpleGraph.Connected.map f hsurj
    (lifted_contact_core_connected hunit hc0 hc1 hstar)

end LinePackings
