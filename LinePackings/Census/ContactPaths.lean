module

public import LinePackings.Census.ContactEdges
public import LinePackings.Geometry.Contact.ContactGirth

/-!
# Soundness of the census's bounded lifted-path test

Every successful Boolean path test in a geometrically realized partial edge
list produces an actual lifted contact walk of at most the tested length.
Thus the proved geometric negative-girth bounds apply to the executable
test. This does not supply the separate map-to-peeling coverage theorem.
-/

public section

namespace LinePackings.Census

theorem exists_walk_of_pathWithin {d N : ℕ} {X : Configuration d N}
    {edges : List SignedEdge} (hreal : RealizesContactEdges X edges)
    {length : ℕ} {u v : LiftedVertex N}
    (hpath : pathWithin edges length (encodeLiftedVertex u) (encodeLiftedVertex v) = true) :
    ∃ p : (liftedContactGraph X).Walk u v, p.length ≤ length := by
  induction length generalizing u v with
  | zero =>
    have huv : encodeLiftedVertex u = encodeLiftedVertex v := by simpa [pathWithin] using hpath
    have huv' := encodeLiftedVertex_injective huv
    subst v
    exact ⟨.nil, Nat.zero_le _⟩
  | succ n ih =>
    simp only [pathWithin, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hpath
    rcases hpath with huv | ⟨w, hw, hwpath⟩
    · have huv' := encodeLiftedVertex_injective huv
      subst v
      exact ⟨.nil, Nat.zero_le _⟩
    · obtain ⟨a, ha, hua⟩ := exists_lifted_neighbor_of_mem hreal u hw
      rw [← ha] at hwpath
      obtain ⟨p, hp⟩ := ih hwpath
      exact ⟨p.cons hua, by simpa only [SimpleGraph.Walk.length_cons] using Nat.succ_le_succ hp⟩

theorem pathWithin_antipode_eq_false_of_seven_le {N : ℕ} (hN : 7 ≤ N)
    {X : Configuration 3 N} (hunit : ∀ i, ‖X i‖ = 1)
    {edges : List SignedEdge} (hreal : RealizesContactEdges X edges)
    (u : LiftedVertex N) {length : ℕ} (hlen : length < 4) :
    pathWithin edges length (encodeLiftedVertex u) (encodeLiftedVertex (liftedAntipode u)) = false := by
  apply Bool.eq_false_iff.mpr
  intro hpath
  obtain ⟨p, hp⟩ := exists_walk_of_pathWithin hreal hpath
  have hfour := four_le_lifted_antipodal_walk_length_of_seven_le hN hunit p
  omega

theorem pathWithin_antipode_eq_false_of_sq_coherence_gt_half {d N : ℕ}
    {X : Configuration d N} (hunit : ∀ i, ‖X i‖ = 1) (hc : 1/2 < coherence X ^ 2)
    {edges : List SignedEdge} (hreal : RealizesContactEdges X edges)
    (u : LiftedVertex N) {length : ℕ} (hlen : length < 5) :
    pathWithin edges length (encodeLiftedVertex u) (encodeLiftedVertex (liftedAntipode u)) = false := by
  apply Bool.eq_false_iff.mpr
  intro hpath
  obtain ⟨p, hp⟩ := exists_walk_of_pathWithin hreal hpath
  have hfive := five_le_length_lifted_antipodal_walk hunit hc p
  omega

/-- The unconditional four-edge cutoff for the configuration's own finite contact list. -/
theorem actualContactEdges_short_antipodal_path_false {N : ℕ} (hN : 7 ≤ N)
    {X : Configuration 3 N} (hunit : ∀ i, ‖X i‖ = 1)
    (u : LiftedVertex N) {length : ℕ} (hlen : length < 4) :
    pathWithin (actualContactEdges X) length
      (encodeLiftedVertex u) (encodeLiftedVertex (liftedAntipode u)) = false :=
  pathWithin_antipode_eq_false_of_seven_le hN hunit (realizes_actualContactEdges X) u hlen

/-- A genuine new contact cannot close a forbidden short negative walk.
For a four-edge minimum, this is exactly the `cycle - 2` edge-insertion test. -/
theorem pathWithin_opposite_contact_false_of_seven_le {N : ℕ} (hN : 7 ≤ N)
    {X : Configuration 3 N} (hunit : ∀ i, ‖X i‖ = 1)
    {edges : List SignedEdge} (hreal : RealizesContactEdges X edges)
    {u v : LiftedVertex N} (huv : (liftedContactGraph X).Adj u v)
    {length : ℕ} (hlen : length+1 < 4) :
    pathWithin edges length (encodeLiftedVertex u) (encodeLiftedVertex (liftedAntipode v)) = false := by
  apply Bool.eq_false_iff.mpr
  intro hpath
  obtain ⟨p, hp⟩ := exists_walk_of_pathWithin hreal hpath
  have hclose := (liftedContactGraph_antipodal_iff X v u).mpr huv.symm
  have hfour := four_le_lifted_antipodal_walk_length_of_seven_le hN hunit (p.concat hclose)
  simp only [SimpleGraph.Walk.length_concat] at hfour
  omega

theorem pathWithin_opposite_contact_false_of_sq_coherence_gt_half {d N : ℕ}
    {X : Configuration d N} (hunit : ∀ i, ‖X i‖ = 1) (hc : 1/2 < coherence X ^ 2)
    {edges : List SignedEdge} (hreal : RealizesContactEdges X edges)
    {u v : LiftedVertex N} (huv : (liftedContactGraph X).Adj u v)
    {length : ℕ} (hlen : length+1 < 5) :
    pathWithin edges length (encodeLiftedVertex u) (encodeLiftedVertex (liftedAntipode v)) = false := by
  apply Bool.eq_false_iff.mpr
  intro hpath
  obtain ⟨p, hp⟩ := exists_walk_of_pathWithin hreal hpath
  have hclose := (liftedContactGraph_antipodal_iff X v u).mpr huv.symm
  have hfive := five_le_length_lifted_antipodal_walk hunit hc (p.concat hclose)
  simp only [SimpleGraph.Walk.length_concat] at hfive
  omega

end LinePackings.Census
