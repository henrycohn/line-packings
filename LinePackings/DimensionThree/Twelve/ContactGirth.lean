module

public import LinePackings.DimensionThree.Twelve.CoherenceBound
public import LinePackings.Geometry.Spherical.ProjectiveCycles

/-! # The unconditional five-edge cutoff for twelve-line configurations -/

public section

namespace LinePackings

theorem five_le_lifted_antipodal_walk_length_of_twelve {X : Configuration 3 12}
    (hX : ∀ i, ‖X i‖ = 1) {u : LiftedVertex 12}
    (p : (liftedContactGraph X).Walk u (liftedAntipode u)) : 5 ≤ p.length :=
  five_le_length_lifted_antipodal_walk hX (twelve_coherence_sq_gt_half X hX) p

theorem exists_shortest_projective_contact_cycle_for_twelve {X : Configuration 3 12}
    (hX : ∀ i, ‖X i‖ = 1) (hc1 : coherence X < 1) (hstar : StrictContactStars X) :
    ∃ u : LiftedVertex 12, ∃ p : (liftedContactGraph X).Walk u (liftedAntipode u),
      (∀ v : LiftedVertex 12, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
        p.length ≤ q.length) ∧
      5 ≤ p.length ∧ p.length ≤ 12 ∧
      (projectedAntipodalWalk hX p).IsCycle ∧ (antipodalDoubleWalk p).IsCycle :=
  exists_shortest_projective_contact_cycle_of_sq_gt_half hX
    (twelve_coherence_sq_gt_half X hX) hc1 hstar

end LinePackings
