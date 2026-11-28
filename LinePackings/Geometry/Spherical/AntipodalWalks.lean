module

public import LinePackings.Geometry.Contact.ContactConnectedness
public import LinePackings.Geometry.Contact.ContactGirth
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Antipodal contact walks

The antipodal action is a literal graph homomorphism. Continuing a walk
by its antipodal image gives a closed walk, with no claim yet of simplicity
or complementary disks. Positive coherence excludes two-edge antipodal
walks; it is essential in that lower bound.
-/

@[expose] public section

namespace LinePackings

def liftedAntipodeHom {d N : ℕ} (X : Configuration d N) :
    liftedContactGraph X →g liftedContactGraph X where
  toFun := liftedAntipode
  map_rel' := fun {u v} h => (liftedContactGraph_antipodal_iff X u v).mpr h

theorem liftedAntipodeHom_apply {d N : ℕ} (X : Configuration d N) (u : LiftedVertex N) :
    liftedAntipodeHom X u = liftedAntipode u := rfl

noncomputable def antipodalDoubleWalk {d N : ℕ} {X : Configuration d N} {u : LiftedVertex N}
    (p : (liftedContactGraph X).Walk u (liftedAntipode u)) :
    (liftedContactGraph X).Walk u u :=
  p.append ((p.map (liftedAntipodeHom X)).copy (liftedAntipodeHom_apply X u)
    ((liftedAntipodeHom_apply X (liftedAntipode u)).trans (liftedAntipode_involutive u)))

theorem antipodalDoubleWalk_length {d N : ℕ} {X : Configuration d N} {u : LiftedVertex N}
    (p : (liftedContactGraph X).Walk u (liftedAntipode u)) :
    (antipodalDoubleWalk p).length = 2*p.length := by
  unfold antipodalDoubleWalk
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
    SimpleGraph.Walk.length_map]
  omega

theorem three_le_lifted_antipodal_walk_length {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X) {u : LiftedVertex N}
    (p : (liftedContactGraph X).Walk u (liftedAntipode u)) : 3 ≤ p.length := by
  by_contra h
  have hlen : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 := by omega
  rcases hlen with hlen | hlen | hlen
  · exact liftedAntipode_ne u (SimpleGraph.Walk.eq_of_length_eq_zero hlen).symm
  · exact liftedContactGraph_not_adj_antipode hunit u
      (SimpleGraph.Walk.adj_of_length_eq_one hlen)
  · have h0 := p.adj_getVert_succ (show 0 < p.length by omega)
    have h1 := p.adj_getVert_succ (show 1 < p.length by omega)
    simp only [SimpleGraph.Walk.getVert_zero] at h0
    rw [p.getVert_of_length_le (by omega : p.length ≤ 2)] at h1
    exact lifted_contact_two_step_not_antipode hc h0 h1

theorem exists_lifted_antipodal_walk {N : ℕ} {X : Configuration 3 N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc0 : 0 < coherence X) (hc1 : coherence X < 1)
    (hstar : StrictContactStars X) :
    ∃ u : LiftedVertex N, Nonempty ((liftedContactGraph X).Walk u (liftedAntipode u)) := by
  obtain ⟨u, v, huv⟩ := exists_lifted_contact_edge hc0
  have hanti := (liftedContactGraph_antipodal_iff X u v).mpr huv
  exact ⟨u, lifted_contact_reachable_of_strict_stars hunit hc0 hc1 hstar
    ⟨v, huv⟩ ⟨liftedAntipode v, hanti⟩⟩

end LinePackings
