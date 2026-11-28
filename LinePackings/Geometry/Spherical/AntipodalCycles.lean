module

public import LinePackings.Geometry.ShortestAntipodalWalks

/-!
# Doubling a shortest antipodal walk

The two path tails are disjoint: an intersection would be an antipodal
pair away from the two endpoints of the original shortest walk. Appending
the antipodal image therefore gives a simple graph cycle of length `2k`.
Its second half is exactly the antipodal image in the same traversal order.
No Jordan separation or disk conclusion is asserted here.
-/

public section

namespace LinePackings

private theorem path_tail_index {N : ℕ} {G : SimpleGraph (LiftedVertex N)}
    {u v x : LiftedVertex N} {p : G.Walk u v} (hp : p.IsPath)
    (hx : x ∈ p.support.tail) :
    ∃ i : ℕ, 0 < i ∧ i ≤ p.length ∧ p.getVert i = x := by
  have hstart : u ∉ p.support.tail := by
    have hnd := hp.support_nodup
    rw [← p.cons_tail_support] at hnd
    exact (List.nodup_cons.mp hnd).1
  obtain ⟨i, hi, hbound⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
    (List.mem_of_mem_tail hx)
  have hi0 : i ≠ 0 := by
    intro hzero
    have heq : u = x := by simpa only [hzero, SimpleGraph.Walk.getVert_zero] using hi
    exact hstart (heq.symm ▸ hx)
  exact ⟨i, Nat.pos_of_ne_zero hi0, hbound, hi⟩

theorem shortest_antipodal_tails_disjoint {d N : ℕ} {X : Configuration d N}
    {u : LiftedVertex N} (p : (liftedContactGraph X).Walk u (liftedAntipode u))
    (hmin : ∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
      p.length ≤ q.length) :
    p.support.tail.Disjoint (p.support.tail.map liftedAntipode) := by
  apply List.disjoint_left.mpr
  intro x hx hxmap
  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hxmap
  have hp := shortest_antipodal_isPath p hmin
  obtain ⟨i, hi, hib, hix⟩ := path_tail_index hp hx
  obtain ⟨j, hj, hjb, hjy⟩ := path_tail_index hp hy
  have hanti : p.getVert i = liftedAntipode (p.getVert j) := by
    rw [hix, hjy]
    exact hyx.symm
  have h := shortest_antipodal_pair_endpoints p hmin hjb hib hanti
  omega

theorem antipodalDoubleWalk_isCycle_of_shortest {d N : ℕ} {X : Configuration d N}
    {u : LiftedVertex N} (p : (liftedContactGraph X).Walk u (liftedAntipode u))
    (hmin : ∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
      p.length ≤ q.length) (hlen : 1 < p.length) :
    (antipodalDoubleWalk p).IsCycle := by
  let q := (p.map (liftedAntipodeHom X)).copy (liftedAntipodeHom_apply X u)
    ((liftedAntipodeHom_apply X (liftedAntipode u)).trans (liftedAntipode_involutive u))
  have hp := shortest_antipodal_isPath p hmin
  have hinj : Function.Injective (liftedAntipodeHom X) := liftedAntipode_involutive.injective
  have hq : q.IsPath := by
    simpa only [q, SimpleGraph.Walk.isPath_copy] using hp.map hinj
  have hfun : (liftedAntipodeHom X : LiftedVertex N → LiftedVertex N) = liftedAntipode := rfl
  have hdisj : p.support.tail.Disjoint q.support.tail := by
    simpa only [q, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map,
      List.map_tail, hfun] using shortest_antipodal_tails_disjoint p hmin
  exact hp.isCycle_append hq hdisj (Or.inl hlen)

theorem antipodalDoubleWalk_half_turn {d N : ℕ} {X : Configuration d N}
    {u : LiftedVertex N} (p : (liftedContactGraph X).Walk u (liftedAntipode u))
    {i : ℕ} (hi : i < p.length) :
    (antipodalDoubleWalk p).getVert (i+p.length) =
      liftedAntipode ((antipodalDoubleWalk p).getVert i) := by
  have hn : ¬ i+p.length < p.length := by omega
  have heq : i+p.length-p.length = i := by omega
  unfold antipodalDoubleWalk
  simp only [SimpleGraph.Walk.getVert_append, ite_eq_right hn, ite_eq_left hi, heq]
  rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map,
    liftedAntipodeHom_apply]

theorem exists_shortest_antipodal_contact_cycle {N : ℕ} {X : Configuration 3 N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc0 : 0 < coherence X) (hc1 : coherence X < 1)
    (hstar : StrictContactStars X) :
    ∃ u : LiftedVertex N, ∃ p : (liftedContactGraph X).Walk u (liftedAntipode u),
      (∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
        p.length ≤ q.length) ∧
      Function.Injective (fun i : Fin p.length => (p.getVert i.val).1) ∧
      3 ≤ p.length ∧ p.length ≤ N ∧ (antipodalDoubleWalk p).IsCycle ∧
      (antipodalDoubleWalk p).length = 2*p.length := by
  obtain ⟨u, p, hmin, _, hinj, hlo, hhi⟩ := exists_shortest_contact_walk hunit hc0 hc1 hstar
  exact ⟨u, p, hmin, hinj, hlo, hhi,
    antipodalDoubleWalk_isCycle_of_shortest p hmin (by omega), antipodalDoubleWalk_length p⟩

end LinePackings
