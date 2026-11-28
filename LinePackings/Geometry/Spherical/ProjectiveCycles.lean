module

public import LinePackings.Geometry.Spherical.AntipodalCycles
public import LinePackings.Geometry.Spherical.ProjectiveContacts

/-!
# The projective cycle of a shortest antipodal walk

Projection keeps the first `k` distinct line labels and identifies the
two endpoints. Thus a globally shortest antipodal walk gives a simple
projective cycle of length `k ≤ N` as well as a simple lifted cycle of
length `2k`. These are graph cycles; complementary disks and rotations
remain separate geometric obligations.
-/

@[expose] public section

namespace LinePackings

noncomputable def projectiveContactHom {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) : liftedContactGraph X →g projectiveContactGraph X where
  toFun := Prod.fst
  map_rel' := fun {u v} h => lifted_contact_projective_adj (u := u) (v := v) hunit h

theorem projectiveContactHom_apply {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (u : LiftedVertex N) :
    projectiveContactHom hunit u = u.1 := rfl

theorem projectiveContactHom_antipode {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (u : LiftedVertex N) :
    projectiveContactHom hunit (liftedAntipode u) = u.1 := rfl

noncomputable def projectedAntipodalWalk {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) {u : LiftedVertex N}
    (p : (liftedContactGraph X).Walk u (liftedAntipode u)) :
    (projectiveContactGraph X).Walk u.1 u.1 :=
  (p.map (projectiveContactHom hunit)).copy (projectiveContactHom_apply hunit u)
    (projectiveContactHom_antipode hunit u)

theorem projectedAntipodalWalk_length {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) {u : LiftedVertex N}
    (p : (liftedContactGraph X).Walk u (liftedAntipode u)) :
    (projectedAntipodalWalk hunit p).length = p.length := by
  unfold projectedAntipodalWalk
  rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]

theorem projectedAntipodalWalk_getVert {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) {u : LiftedVertex N}
    (p : (liftedContactGraph X).Walk u (liftedAntipode u)) (i : ℕ) :
    (projectedAntipodalWalk hunit p).getVert i = (p.getVert i).1 := by
  unfold projectedAntipodalWalk
  rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map,
    projectiveContactHom_apply]

theorem projectedAntipodalWalk_isCycle_of_shortest {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) {u : LiftedVertex N}
    (p : (liftedContactGraph X).Walk u (liftedAntipode u))
    (hmin : ∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
      p.length ≤ q.length) (hlen : 3 ≤ p.length) :
    (projectedAntipodalWalk hunit p).IsCycle := by
  apply SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
  refine ⟨?_, by simpa only [projectedAntipodalWalk_length] using hlen⟩
  apply (SimpleGraph.Walk.IsPath.getVert_injOn_iff _).mp
  intro i hi j hj hij
  change i ≤ (projectedAntipodalWalk hunit p).dropLast.length at hi
  change j ≤ (projectedAntipodalWalk hunit p).dropLast.length at hj
  rw [SimpleGraph.Walk.length_dropLast, projectedAntipodalWalk_length] at hi hj
  have hi' : i < p.length := by omega
  have hj' : j < p.length := by omega
  rw [SimpleGraph.Walk.getVert_dropLast (by simpa only [projectedAntipodalWalk_length] using hi'),
    SimpleGraph.Walk.getVert_dropLast (by simpa only [projectedAntipodalWalk_length] using hj'),
    projectedAntipodalWalk_getVert, projectedAntipodalWalk_getVert] at hij
  exact congrArg Fin.val (shortest_antipodal_projected_injective p hmin
    (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) hij)

/-- The same globally shortest walk supplies both actual graph cycles. -/
theorem exists_shortest_projective_contact_cycle {N : ℕ} {X : Configuration 3 N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc0 : 0 < coherence X) (hc1 : coherence X < 1)
    (hstar : StrictContactStars X) :
    ∃ u : LiftedVertex N, ∃ p : (liftedContactGraph X).Walk u (liftedAntipode u),
      (∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
        p.length ≤ q.length) ∧
      3 ≤ p.length ∧ p.length ≤ N ∧
      (projectedAntipodalWalk hunit p).IsCycle ∧ (antipodalDoubleWalk p).IsCycle := by
  obtain ⟨u, p, hmin, _, hlo, hhi, hdouble, _⟩ :=
    exists_shortest_antipodal_contact_cycle hunit hc0 hc1 hstar
  exact ⟨u, p, hmin, hlo, hhi,
    projectedAntipodalWalk_isCycle_of_shortest hunit p hmin hlo, hdouble⟩

theorem exists_shortest_projective_contact_cycle_of_seven_le {N : ℕ} (hN : 7 ≤ N)
    {X : Configuration 3 N} (hunit : ∀ i, ‖X i‖ = 1) (hc1 : coherence X < 1)
    (hstar : StrictContactStars X) :
    ∃ u : LiftedVertex N, ∃ p : (liftedContactGraph X).Walk u (liftedAntipode u),
      (∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
        p.length ≤ q.length) ∧
      4 ≤ p.length ∧ p.length ≤ N ∧
      (projectedAntipodalWalk hunit p).IsCycle ∧ (antipodalDoubleWalk p).IsCycle := by
  have hc0 : 0 < coherence X := lt_trans (by norm_num) (half_lt_coherence_of_seven_le hN X hunit)
  obtain ⟨u, p, hmin, _, hhi, hproj, hdouble⟩ :=
    exists_shortest_projective_contact_cycle hunit hc0 hc1 hstar
  exact ⟨u, p, hmin, four_le_lifted_antipodal_walk_length_of_seven_le hN hunit p,
    hhi, hproj, hdouble⟩

/-- The five-edge bound remains conditional on the stronger coherence estimate. -/
theorem exists_shortest_projective_contact_cycle_of_sq_gt_half {N : ℕ}
    {X : Configuration 3 N} (hunit : ∀ i, ‖X i‖ = 1)
    (hsq : (1:ℝ)/2 < (coherence X)^2) (hc1 : coherence X < 1)
    (hstar : StrictContactStars X) :
    ∃ u : LiftedVertex N, ∃ p : (liftedContactGraph X).Walk u (liftedAntipode u),
      (∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
        p.length ≤ q.length) ∧
      5 ≤ p.length ∧ p.length ≤ N ∧
      (projectedAntipodalWalk hunit p).IsCycle ∧ (antipodalDoubleWalk p).IsCycle := by
  have hc0 : 0 < coherence X := by
    have hc := coherence_nonneg X
    nlinarith only [hc, hsq]
  obtain ⟨u, p, hmin, _, hhi, hproj, hdouble⟩ :=
    exists_shortest_projective_contact_cycle hunit hc0 hc1 hstar
  exact ⟨u, p, hmin, five_le_length_lifted_antipodal_walk hunit hsq p, hhi, hproj, hdouble⟩

end LinePackings
