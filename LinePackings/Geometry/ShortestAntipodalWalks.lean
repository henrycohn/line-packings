module

public import LinePackings.Geometry.Spherical.AntipodalWalks
import Mathlib.Data.Nat.Find

/-!
# Globally shortest antipodal walks

The minimum ranges over all starting vertices. Every proper antipodal
segment would contradict that global minimum. Hence the first `length`
vertices have distinct projective labels, giving the bound by `N`, not `2N`.
-/

public section

namespace LinePackings

theorem exists_shortest_antipodal_walk_of_exists {d N : ℕ} {X : Configuration d N}
    (hne : ∃ u : LiftedVertex N, Nonempty ((liftedContactGraph X).Walk u (liftedAntipode u))) :
    ∃ u : LiftedVertex N, ∃ p : (liftedContactGraph X).Walk u (liftedAntipode u),
      ∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
        p.length ≤ q.length := by
  classical
  let P (n : ℕ) := ∃ u : LiftedVertex N,
    ∃ p : (liftedContactGraph X).Walk u (liftedAntipode u), p.length = n
  have hP : ∃ n, P n := by
    obtain ⟨u, ⟨p⟩⟩ := hne
    exact ⟨p.length, u, p, rfl⟩
  obtain ⟨u, p, hp⟩ := Nat.find_spec hP
  refine ⟨u, p, ?_⟩
  intro v q
  rw [hp]
  exact Nat.find_min' hP ⟨v, q, rfl⟩

theorem shortest_antipodal_isPath {d N : ℕ} {X : Configuration d N} {u : LiftedVertex N}
    (p : (liftedContactGraph X).Walk u (liftedAntipode u))
    (hmin : ∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
      p.length ≤ q.length) : p.IsPath := by
  exact SimpleGraph.Walk.bypass_eq_self_iff_isPath.mp
    (p.length_le_bypass_length_iff.mp (hmin u p.bypass))

theorem shortest_antipodal_segment_bound {d N : ℕ} {X : Configuration d N}
    {u : LiftedVertex N} (p : (liftedContactGraph X).Walk u (liftedAntipode u))
    (hmin : ∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
      p.length ≤ q.length)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length)
    (hanti : p.getVert j = liftedAntipode (p.getVert i)) : p.length ≤ j-i := by
  let q : (liftedContactGraph X).Walk (p.getVert i) (liftedAntipode (p.getVert i)) :=
    ((p.drop i).take (j-i)).copy rfl (by
      rw [SimpleGraph.Walk.drop_getVert, show i+(j-i) = j by omega, hanti])
  have hlen : q.length = j-i := by
    simp only [q, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.drop_length]
    omega
  simpa only [hlen] using hmin (p.getVert i) q

theorem shortest_antipodal_pair_endpoints {d N : ℕ} {X : Configuration d N}
    {u : LiftedVertex N} (p : (liftedContactGraph X).Walk u (liftedAntipode u))
    (hmin : ∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
      p.length ≤ q.length)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hanti : p.getVert j = liftedAntipode (p.getVert i)) :
    (i = 0 ∧ j = p.length) ∨ (j = 0 ∧ i = p.length) := by
  rcases le_total i j with hij | hji
  · have h := shortest_antipodal_segment_bound p hmin hij hj hanti
    left
    omega
  · have hanti' : p.getVert i = liftedAntipode (p.getVert j) := by
      rw [hanti, liftedAntipode_involutive]
    have h := shortest_antipodal_segment_bound p hmin hji hi hanti'
    right
    omega

theorem shortest_antipodal_projected_injective {d N : ℕ} {X : Configuration d N}
    {u : LiftedVertex N} (p : (liftedContactGraph X).Walk u (liftedAntipode u))
    (hmin : ∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
      p.length ≤ q.length) :
    Function.Injective (fun i : Fin p.length => (p.getVert i.val).1) := by
  intro i j h
  rcases liftedVertex_eq_or_antipode_of_fst_eq h with heq | hanti
  · exact Fin.ext ((shortest_antipodal_isPath p hmin).getVert_injOn
      i.isLt.le j.isLt.le heq.symm)
  · have he := shortest_antipodal_pair_endpoints p hmin i.isLt.le j.isLt.le hanti
    have hi := i.isLt
    have hj := j.isLt
    omega

theorem shortest_antipodal_length_le {d N : ℕ} {X : Configuration d N}
    {u : LiftedVertex N} (p : (liftedContactGraph X).Walk u (liftedAntipode u))
    (hmin : ∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
      p.length ≤ q.length) : p.length ≤ N := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective _ (shortest_antipodal_projected_injective p hmin)

/-- All minimum-walk, simplicity, and cardinality premises are produced from
the same actual strict-star configuration. -/
theorem exists_shortest_contact_walk {N : ℕ} {X : Configuration 3 N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc0 : 0 < coherence X) (hc1 : coherence X < 1)
    (hstar : StrictContactStars X) :
    ∃ u : LiftedVertex N, ∃ p : (liftedContactGraph X).Walk u (liftedAntipode u),
      (∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
        p.length ≤ q.length) ∧ p.IsPath ∧
      Function.Injective (fun i : Fin p.length => (p.getVert i.val).1) ∧
      3 ≤ p.length ∧ p.length ≤ N := by
  obtain ⟨u, p, hmin⟩ := exists_shortest_antipodal_walk_of_exists
    (exists_lifted_antipodal_walk hunit hc0 hc1 hstar)
  exact ⟨u, p, hmin, shortest_antipodal_isPath p hmin,
    shortest_antipodal_projected_injective p hmin,
    three_le_lifted_antipodal_walk_length hunit hc0 p, shortest_antipodal_length_le p hmin⟩

end LinePackings
