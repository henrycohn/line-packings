module

public import LinePackings.Geometry.Convex.ExposedChordGraph

/-! # The entire exposed-chord graph of a finite circle hull is one cycle

Intersecting chords have reachable endpoints. Finite unions of compact
chords then separate distinct graph components, contradicting connectedness
of the complete frontier trace. The resulting cycle contains every vertex
and every graph edge.
-/

public section

namespace LinePackings

private theorem chord_reachable_of_generator_mem {K : Set ℂ}
    (hcos : EuclideanGeometry.Cospherical K) {p q s : K}
    (hpq : (exposedChordGraph K).Adj p q) (hs : s.val ∈ segment ℝ p.val q.val) :
    (exposedChordGraph K).Reachable p s := by
  have hpair : s.val ∈ ({p.val,q.val} : Set ℂ) := by
    rw [← cospherical_inter_segment hcos p.property q.property]
    exact ⟨s.property,hs⟩
  rcases hpair with h | h
  · have heq : s = p := Subtype.ext h
    rw [heq]
  · have heq : s = q := Subtype.ext h
    rw [heq]
    exact hpq.reachable

theorem exposedChordGraph_reachable_of_chords_intersect {K : Set ℂ}
    (hcos : EuclideanGeometry.Cospherical K) {p q s t : K}
    (hpq : (exposedChordGraph K).Adj p q) (hst : (exposedChordGraph K).Adj s t)
    {x : ℂ} (hx : x ∈ segment ℝ p.val q.val) (hx' : x ∈ segment ℝ s.val t.val) :
    (exposedChordGraph K).Reachable p s := by
  by_cases hxs : x = s.val
  · apply chord_reachable_of_generator_mem hcos hpq
    rwa [← hxs]
  by_cases hxt : x = t.val
  · have ht : (exposedChordGraph K).Reachable p t := by
      apply chord_reachable_of_generator_mem hcos hpq
      rwa [← hxt]
    exact ht.trans hst.reachable.symm
  have hopen := mem_openSegment_of_ne_left_right (Ne.symm hxs) (Ne.symm hxt) hx'
  have hs : s.val ∈ segment ℝ p.val q.val := hpq.2.isExtreme.left_mem_of_mem_openSegment
    (subset_convexHull ℝ K s.property) (subset_convexHull ℝ K t.property) hx hopen
  exact chord_reachable_of_generator_mem hcos hpq hs

theorem exposedChordGraph_connected {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) :
    (exposedChordGraph K).Connected := by
  classical
  let : Fintype K := hK.fintype
  obtain ⟨z,hz⟩ := (Set.ncard_pos hK).mp (by omega : 0 < K.ncard)
  let v : K := ⟨z,hz⟩
  let G := exposedChordGraph K
  have hcos : EuclideanGeometry.Cospherical K := by
    refine ⟨0,r,?_⟩
    intro x hx
    rw [dist_zero_right]
    exact hnorm x hx
  have hseg (a b : K) : IsCompact (segment ℝ a.val b.val) := by
    rw [← convexHull_pair]
    exact ((Set.finite_singleton b.val).insert a.val).isCompact_convexHull ℝ
  apply (G.connected_iff_exists_forall_reachable).mpr
  refine ⟨v,?_⟩
  intro w
  by_contra hnot
  let A : Set ℂ := ⋃ a : K, ⋃ b : K, ⋃ (_ : G.Adj a b ∧ G.Reachable v a), segment ℝ a.val b.val
  let B : Set ℂ := ⋃ a : K, ⋃ b : K, ⋃ (_ : G.Adj a b ∧ ¬ G.Reachable v a), segment ℝ a.val b.val
  have hA : IsCompact A := isCompact_iUnion (fun a => isCompact_iUnion
    (fun b => isCompact_iUnion (fun _ => hseg a b)))
  have hB : IsCompact B := isCompact_iUnion (fun a => isCompact_iUnion
    (fun b => isCompact_iUnion (fun _ => hseg a b)))
  have hcover : exposedChordTrace K ⊆ A ∪ B := by
    rintro x ⟨a,b,hab,hx⟩
    by_cases hreach : G.Reachable v a
    · left
      exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨⟨hab,hreach⟩,hx⟩⟩⟩
    · right
      exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨⟨hab,hreach⟩,hx⟩⟩⟩
  have hneA : (exposedChordTrace K ∩ A).Nonempty := by
    obtain ⟨a,hva⟩ := exposedChordGraph_neighborSet_nonempty hK hcard hnorm v
    refine ⟨v.val,⟨v,a,hva,left_mem_segment ℝ v.val a.val⟩,?_⟩
    exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr
      ⟨⟨hva,SimpleGraph.Reachable.rfl⟩,left_mem_segment ℝ v.val a.val⟩⟩⟩
  have hneB : (exposedChordTrace K ∩ B).Nonempty := by
    obtain ⟨a,hwa⟩ := exposedChordGraph_neighborSet_nonempty hK hcard hnorm w
    refine ⟨w.val,⟨w,a,hwa,left_mem_segment ℝ w.val a.val⟩,?_⟩
    exact Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr
      ⟨⟨hwa,hnot⟩,left_mem_segment ℝ w.val a.val⟩⟩⟩
  obtain ⟨x,_,hxA,hxB⟩ := (isPreconnected_closed_iff.mp
    (isConnected_exposedChordTrace hK hcard hnorm).isPreconnected) A B hA.isClosed hB.isClosed hcover hneA hneB
  simp only [A,Set.mem_iUnion] at hxA
  simp only [B,Set.mem_iUnion] at hxB
  obtain ⟨a,b,⟨hab,hva⟩,hxab⟩ := hxA
  obtain ⟨c,d,⟨hcd,hvc⟩,hxcd⟩ := hxB
  exact hvc (hva.trans (exposedChordGraph_reachable_of_chords_intersect hcos hab hcd hxab hxcd))

theorem exists_exposedChordGraph_cycle {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) :
    ∃ v : K, ∃ p : (exposedChordGraph K).Walk v v,
      p.IsCycle ∧ p.toSubgraph.verts = Set.univ ∧
      ∀ a b : K, p.toSubgraph.Adj a b ↔ (exposedChordGraph K).Adj a b := by
  classical
  let : Fintype K := hK.fintype
  let G := exposedChordGraph K
  obtain ⟨z,hz⟩ := (Set.ncard_pos hK).mp (by omega : 0 < K.ncard)
  let v : K := ⟨z,hz⟩
  have hcyc := exposedChordGraph_isCycles hK hcard hnorm
  have hconn := exposedChordGraph_connected hK hcard hnorm
  obtain ⟨p,hp,hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (show v ∈ (G.connectedComponentMk v).supp from rfl)
    (exposedChordGraph_neighborSet_nonempty hK hcard hnorm v)
  have hall : p.toSubgraph.verts = Set.univ := by
    rw [hverts]
    apply Set.eq_univ_of_forall
    intro w
    exact SimpleGraph.ConnectedComponent.eq.mpr (hconn w v)
  refine ⟨v,p,hp,hall,?_⟩
  intro a b
  exact hp.adj_toSubgraph_iff_of_isCycles hcyc (hall.symm ▸ Set.mem_univ a) b

end LinePackings
