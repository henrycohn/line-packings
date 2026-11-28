module

public import LinePackings.Geometry.Spherical.ProjectiveContacts
public import Mathlib.Combinatorics.SimpleGraph.Finite
import LinePackings.Geometry.Circles.TangentCircleBound
import Mathlib.Data.Fintype.EquivFin

/-!
# Actual contact degrees in three dimensions

Six distinct lifted neighbors would give the six forbidden tangent-circle
points. Projection of the entire lifted neighbor set onto line labels gives
the projective bound as well; only an image-cardinality inequality is used,
so the coherence-zero case with two signs of a neighbor remains valid.
-/

public section

namespace LinePackings

theorem card_le_five_of_lifted_contacts {N : ℕ} {X : Configuration 3 N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1) {u : LiftedVertex N}
    (s : Finset (LiftedVertex N)) (hs : ∀ v ∈ s, (liftedContactGraph X).Adj u v) :
    s.card ≤ 5 := by
  classical
  by_contra hcard
  have hsize : Fintype.card (Fin 6) ≤ s.card := by simpa using (show 6 ≤ s.card by omega)
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset hsize
  have hcontact (i : Fin 6) : (liftedContactGraph X).Adj u (e i) := hs _ (he ⟨i, rfl⟩)
  exact not_six_common_contacts (fun i => liftedPoint X (e i))
    (norm_liftedPoint hunit u) (fun i => norm_liftedPoint hunit (e i))
    (coherence_nonneg X) hc (fun i => (hcontact i).2)
    (fun i j hij => liftedPoint_inner_le_coherence hunit (e.injective.ne hij))

theorem ncard_lifted_contact_neighbors_le_five {N : ℕ} {X : Configuration 3 N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1) (u : LiftedVertex N) :
    ((liftedContactGraph X).neighborSet u).ncard ≤ 5 := by
  classical
  rw [SimpleGraph.ncard_neighborSet]
  exact card_le_five_of_lifted_contacts hunit hc ((liftedContactGraph X).neighborFinset u)
    (fun v hv => (SimpleGraph.mem_neighborFinset _ _ _).mp hv)

theorem card_contactNeighbors_le_five {N : ℕ} {X : Configuration 3 N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1) (i : Fin N) :
    (contactNeighbors X i).card ≤ 5 := by
  classical
  let s := (liftedContactGraph X).neighborFinset (i, false)
  have himage : s.image Prod.fst = contactNeighbors X i := by
    ext j
    constructor
    · intro hj
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
      exact liftedContactGraph_adj_contactNeighbor (u := (i, false)) (v := v) hunit
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hv)
    · intro hj
      obtain ⟨v, hv, hadj⟩ := exists_positive_lift_neighbor
        (show (projectiveContactGraph X).Adj i j from hj)
      exact Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hv⟩
  rw [← himage]
  exact Finset.card_image_le.trans (card_le_five_of_lifted_contacts hunit hc s
    (fun v hv => (SimpleGraph.mem_neighborFinset _ _ _).mp hv))

theorem contactNeighbors_card_bounds {N : ℕ} {X : Configuration 3 N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1) (hstar : StrictContactStars X)
    (i : Fin N) :
    (contactNeighbors X i).card = 0 ∨
      3 ≤ (contactNeighbors X i).card ∧ (contactNeighbors X i).card ≤ 5 := by
  by_cases hne : (contactNeighbors X i).Nonempty
  · exact Or.inr ⟨three_le_card_contactNeighbors i hne (hstar i hne),
      card_contactNeighbors_le_five hunit hc i⟩
  · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne))

end LinePackings
