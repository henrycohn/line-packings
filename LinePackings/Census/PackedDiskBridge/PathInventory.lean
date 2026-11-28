module

public import LinePackings.Census.PackedDiskBridge.BoundaryEdges
public import LinePackings.Census.PackedDiskBridge.PathShape

/-! # Edge inventories during a face path and along the raw traversal

An edge insertion only appends to the signed edge list. Closing a face
preserves that list. Thus every intermediate edge inventory is a prefix
of the final one, including inside a face visit.
-/

public section
namespace LinePackings.Census.PackedDiskBridge

theorem addEdge_edges_prefix {b : Bounds} {K a c : ℕ} {pairs : List (ℕ × ℕ)} {s t : RawState}
    (h : addEdge b K pairs s a c = some t) : s.edges <+: t.edges := by
  rcases addEdge_reuse_or_insert h with ⟨_, rfl⟩ | hnew
  · exact List.prefix_refl _
  · rw [hnew.result]
    exact List.prefix_append _ _

theorem finishFace_edges {b : Bounds} {K first fresh : ℕ} {boundary path : List ℕ}
    {remaining : List (List ℕ)} {positions : List (ℕ × ℕ)} {s t : RawState}
    (h : finishFace b K s boundary remaining first path positions fresh = some t) :
    t.edges = s.edges := by
  unfold finishFace at h
  dsimp only at h
  split at h
  · rw [(Option.some.inj h).symm]
  · contradiction

theorem FacePath.edges_prefix {b : Bounds} {K fuel : ℕ} {D : Disk} {p : Path} {t : RawState}
    (h : FacePath b K D t fuel p) : p.state.edges <+: t.edges := by
  induction h with
  | close _ edge face =>
    rw [finishFace_edges face]
    exact addEdge_edges_prefix edge
  | old _ _ _ edge _ ih => exact (addEdge_edges_prefix edge).trans ih
  | fresh _ edge _ ih => exact (addEdge_edges_prefix edge).trans ih

theorem edges_prefix_of_step {b : Bounds} {K : ℕ} {s t : RawState}
    (h : FiniteSearch.Step terminal (children b K) s t) : s.edges <+: t.edges := by
  obtain ⟨_,_,_,_,_,_,path⟩ := facePath_of_step h
  exact path.edges_prefix

theorem edges_prefix_of_reachable {b : Bounds} {K : ℕ} {s t : RawState}
    (h : Relation.ReflTransGen (FiniteSearch.Step terminal (children b K)) s t) :
    s.edges <+: t.edges := by
  induction h with
  | refl => exact List.prefix_refl _
  | tail _ step ih => exact ih.trans (edges_prefix_of_step step)

theorem degree_le_of_edges_prefix {s t : RawState} (h : s.edges <+: t.edges) (v : ℕ) :
    degree s v ≤ degree t v := by
  obtain ⟨es, he⟩ := h
  simp only [degree, ← he, List.countP_append, Nat.le_add_right]

/-- The information from the beginning of the current face that remains
valid as fresh labels and edges are introduced. -/
structure Inventory (K : ℕ) (pairs : List (ℕ × ℕ)) (faces : List (List ℕ))
    (fresh : ℕ) (s : RawState) : Prop where
  stored : pairs ⊆ s.diskEdges
  disk_lt : ∀ e ∈ s.diskEdges, e.1 < fresh ∧ e.2 < fresh
  vertex_lt : ∀ e ∈ s.edges, e.first < fresh-K ∧ e.second < fresh-K
  completed : s.faces = faces

theorem Inventory.mono {K fresh fresh' : ℕ} {pairs faces} {s : RawState}
    (h : Inventory K pairs faces fresh s) (hf : fresh ≤ fresh') :
    Inventory K pairs faces fresh' s :=
  ⟨h.stored, fun e he => ⟨(h.disk_lt e he).1.trans_le hf, (h.disk_lt e he).2.trans_le hf⟩,
    fun e he => ⟨(h.vertex_lt e he).1.trans_le (Nat.sub_le_sub_right hf K),
      (h.vertex_lt e he).2.trans_le (Nat.sub_le_sub_right hf K)⟩, h.completed⟩

private theorem pair_lt {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (orderedPair a b).1 < n ∧ (orderedPair a b).2 < n :=
  ⟨(min_le_left a b).trans_lt ha, max_lt_iff.mpr ⟨ha,hb⟩⟩

theorem Inventory.addEdge {b : Bounds} {K a c fresh fresh' : ℕ} {pairs faces} {s t : RawState}
    (h : Inventory K pairs faces fresh s) (hk : 2*K ≤ fresh) (hf : fresh ≤ fresh')
    (ha : a < fresh') (hc : c < fresh') (edge : Census.addEdge b K pairs s a c = some t) :
    Inventory K pairs faces fresh' t := by
  have old := h.mono hf
  rcases addEdge_reuse_or_insert edge with ⟨_, rfl⟩ | hnew
  · exact old
  · rw [hnew.result]
    refine ⟨fun _ he => List.mem_append_left _ (old.stored he), ?_, ?_, old.completed⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact old.disk_lt e he
      · obtain rfl := List.mem_singleton.mp he
        exact pair_lt ha hc
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact old.vertex_lt e he
      · obtain rfl := List.mem_singleton.mp he
        exact pair_lt (quotient_lt_fresh (hk.trans hf) ha) (quotient_lt_fresh (hk.trans hf) hc)

/-- If the most recent boundary position is still one at closure, the
suffix of fresh labels is nonempty. Consequently this branch never
closes by reusing the reversed initial boundary edge. -/
theorem PathShape.fresh_pos_at_first_visit {N K cap baseFresh fuel anchor : ℕ} {D : Disk} {p : Path}
    (h : PathShape N K cap baseFresh D p fuel anchor) (hl : 3 ≤ p.word.length)
    (hi : p.lastOld = 1) : 0 < (p.word.drop (anchor+1)).length := by
  rw [List.length_drop, h.first_visit hi]
  omega

/-- At the initial disk the boundary is exactly the stored disk-edge list. -/
theorem Inventory.initial (K : ℕ) :
    Inventory K (boundaryEdges (List.range (2*K))) [] (2*K) (Census.initial K) := by
  refine ⟨fun _ he => he, ?_, ?_, rfl⟩
  · intro e he
    change e ∈ boundaryEdges (List.range (2*K)) at he
    rw [boundaryEdges_range] at he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hi' : i < 2*K := List.mem_range.mp hi
    exact pair_lt hi' (Nat.mod_lt _ (by omega))
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hi' : i < K := List.mem_range.mp hi
    rw [show 2*K-K = K by omega]
    exact pair_lt hi' (Nat.mod_lt _ (by omega))

end LinePackings.Census.PackedDiskBridge
