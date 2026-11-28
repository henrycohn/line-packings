module

public import LinePackings.Geometry.Contact.LiftedContacts
public import LinePackings.Geometry.Contact.ContactStars
import Mathlib.Tactic.Linarith

/-! # Strict contact stars on the actual antipodal lift

The projective star condition supplied by compact selection is transported to
the actual short edges on the sphere. The chosen lifted neighbor has positive
inner product with the given tangent direction; no independent spherical
star hypothesis is needed.
-/

public section

namespace LinePackings

theorem liftedVertex_eq_or_antipode_of_fst_eq {N : ℕ} {u v : LiftedVertex N}
    (h : u.1 = v.1) : v = u ∨ v = liftedAntipode u := by
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  dsimp at h
  subst j
  cases a <;> cases b <;> simp [liftedAntipode]

theorem liftedContactGraph_adj_fst_ne {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) {u v : LiftedVertex N}
    (huv : (liftedContactGraph X).Adj u v) : u.1 ≠ v.1 := by
  intro h
  rcases liftedVertex_eq_or_antipode_of_fst_eq h with rfl | rfl
  · exact huv.1 rfl
  · exact liftedContactGraph_not_adj_antipode hunit u huv

theorem liftedContactGraph_adj_contactNeighbor {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) {u v : LiftedVertex N}
    (huv : (liftedContactGraph X).Adj u v) : v.1 ∈ contactNeighbors X u.1 := by
  refine mem_contactNeighbors.mpr ⟨(liftedContactGraph_adj_fst_ne hunit huv).symm, ?_⟩
  have h := congrArg abs huv.2
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  cases a <;> cases b <;>
    simpa [liftedPoint, abs_of_nonneg (coherence_nonneg X)] using h

private theorem positive_lift_strict_star {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X) (hstar : StrictContactStars X)
    (i : Fin N) (hne : ∃ v, (liftedContactGraph X).Adj (i, false) v)
    (w : Space d) (hw : ‖w‖ = 1) (hperp : inner ℝ (X i) w = 0) :
    ∃ v, (liftedContactGraph X).Adj (i, false) v ∧ 0 < inner ℝ w (liftedPoint X v) := by
  obtain ⟨v, hv⟩ := hne
  have hcontact : (contactNeighbors X i).Nonempty :=
    ⟨v.1, liftedContactGraph_adj_contactNeighbor (u := (i, false)) (v := v) hunit hv⟩
  obtain ⟨j, hj, hpos⟩ := hstar i hcontact w hw hperp
  obtain ⟨hji, habs⟩ := mem_contactNeighbors.mp hj
  rcases (abs_eq hc.le).mp habs with hg | hg
  · refine ⟨(j, false), ?_, ?_⟩
    · change (i, false) ≠ (j, false) ∧ inner ℝ (X i) (X j) = coherence X
      exact ⟨fun h => hji (congrArg Prod.fst h).symm, hg⟩
    · change 0 < inner ℝ w (X j)
      rw [hg] at hpos
      exact (mul_pos_iff_of_pos_left hc).mp hpos
  · refine ⟨(j, true), ?_, ?_⟩
    · change (i, false) ≠ (j, true) ∧ inner ℝ (X i) (-X j) = coherence X
      refine ⟨fun h => hji (congrArg Prod.fst h).symm, ?_⟩
      rw [inner_neg_right, hg, neg_neg]
    · change 0 < inner ℝ w (-X j)
      rw [inner_neg_right]
      rw [hg] at hpos
      apply (mul_pos_iff_of_pos_left hc).mp
      simpa only [neg_mul, mul_neg] using hpos

/-- At every nonisolated lifted vertex, each unit tangent direction points
toward at least one actual lifted neighbor. -/
theorem liftedContactGraph_strict_star {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X) (hstar : StrictContactStars X)
    (u : LiftedVertex N) (hne : ∃ v, (liftedContactGraph X).Adj u v)
    (w : Space d) (hw : ‖w‖ = 1) (hperp : inner ℝ (liftedPoint X u) w = 0) :
    ∃ v, (liftedContactGraph X).Adj u v ∧ 0 < inner ℝ w (liftedPoint X v) := by
  rcases u with ⟨i, a⟩
  cases a
  · exact positive_lift_strict_star hunit hc hstar i hne w hw hperp
  · have hne' : ∃ v, (liftedContactGraph X).Adj (i, false) v := by
      obtain ⟨v, hv⟩ := hne
      refine ⟨liftedAntipode v, ?_⟩
      simpa [liftedAntipode] using
        (liftedContactGraph_antipodal_iff X (i, true) v).mpr hv
    obtain ⟨v, hv, hpos⟩ := positive_lift_strict_star hunit hc hstar i hne' (-w)
      (by simpa using hw) (by simpa [liftedPoint] using hperp)
    refine ⟨liftedAntipode v, ?_, ?_⟩
    · simpa [liftedAntipode] using
        (liftedContactGraph_antipodal_iff X (i, false) v).mpr hv
    · simpa only [liftedPoint_antipode, inner_neg_right, inner_neg_left] using hpos

end LinePackings
