module

public import LinePackings.Census.EdgePrefixes
public import LinePackings.Census.CyclicEdgeKeys

/-! # A new edge of a simple face cannot collide with its earlier prefix -/

public section

namespace LinePackings.Census

theorem edgePrefix_disk_membership {n : ℕ} (cycle : ℕ) (base : RawState) (word : Fin n → ℕ × ℕ)
    (hKey : Function.Injective (fun i => orderedPair (edgeCode cycle (word i)).first
      (edgeCode cycle (word i)).second)) (i : Fin n) :
    word i ∈ (edgePrefix cycle base (List.ofFn word) i.val).diskEdges ↔ word i ∈ base.diskEdges := by
  have hNotKey := projected_key_not_mem_prefix word
    (fun p => orderedPair (edgeCode cycle p).first (edgeCode cycle p).second) hKey i
  have hNotRaw : word i ∉ (List.ofFn word).take i.val := by
    intro h
    exact hNotKey (List.mem_map.mpr ⟨word i,h,rfl⟩)
  change word i ∈ (base.diskEdges++(List.ofFn word).take i.val).eraseDups ↔ _
  rw [List.mem_eraseDups,List.mem_append]
  exact or_iff_left hNotRaw

theorem edgePrefix_projective_membership {n : ℕ} (cycle : ℕ) (base : RawState) (word : Fin n → ℕ × ℕ)
    (hKey : Function.Injective (fun i => orderedPair (edgeCode cycle (word i)).first
      (edgeCode cycle (word i)).second)) (i : Fin n) :
    orderedPair (edgeCode cycle (word i)).first (edgeCode cycle (word i)).second ∈
        ((edgePrefix cycle base (List.ofFn word) i.val).edges.map (fun e => orderedPair e.first e.second)) ↔
      orderedPair (edgeCode cycle (word i)).first (edgeCode cycle (word i)).second ∈
        base.edges.map (fun e => orderedPair e.first e.second) := by
  have hNotKey := projected_key_not_mem_prefix word
    (fun p => orderedPair (edgeCode cycle p).first (edgeCode cycle p).second) hKey i
  constructor
  · intro h
    obtain ⟨e,he,hEq⟩ := List.mem_map.mp h
    change e ∈ (base.edges++((List.ofFn word).take i.val).map (edgeCode cycle)).eraseDups at he
    rcases List.mem_append.mp (List.mem_eraseDups.mp he) with he | he
    · exact List.mem_map.mpr ⟨e,he,hEq⟩
    · obtain ⟨p,hp,hCode⟩ := List.mem_map.mp he
      exact False.elim (hNotKey (List.mem_map.mpr ⟨p,hp,
        (congrArg (fun e => orderedPair e.first e.second) hCode).trans hEq⟩))
  · intro h
    obtain ⟨e,he,hEq⟩ := List.mem_map.mp h
    apply List.mem_map.mpr
    refine ⟨e,?_,hEq⟩
    exact List.mem_eraseDups.mpr (List.mem_append_left _ he)

theorem edgePrefix_contains_code (cycle : ℕ) (base : RawState) (word : List (ℕ × ℕ))
    (hBase : ∀ p ∈ base.diskEdges, edgeCode cycle p ∈ base.edges) (r : ℕ) :
    ∀ p ∈ (edgePrefix cycle base word r).diskEdges, edgeCode cycle p ∈ (edgePrefix cycle base word r).edges := by
  intro p hp
  change p ∈ (base.diskEdges++word.take r).eraseDups at hp
  apply List.mem_eraseDups.mpr
  rcases List.mem_append.mp (List.mem_eraseDups.mp hp) with hp | hp
  · exact List.mem_append_left _ (hBase p hp)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)

theorem edgePrefix_ordered (cycle : ℕ) (base : RawState) (word : List (ℕ × ℕ))
    (hBase : ∀ e ∈ base.edges, e.first ≤ e.second) (r : ℕ) :
    ∀ e ∈ (edgePrefix cycle base word r).edges, e.first ≤ e.second := by
  intro e he
  change e ∈ (base.edges++(word.take r).map (edgeCode cycle)).eraseDups at he
  rcases List.mem_append.mp (List.mem_eraseDups.mp he) with he | he
  · exact hBase e he
  · obtain ⟨p,_hp,rfl⟩ := List.mem_map.mp he
    exact edgeCode_ordered cycle p

theorem edgePrefix_nodup_endpointPairs {d N : ℕ} {X : Configuration d N}
    (cycle : ℕ) (base : RawState) (word : List (ℕ × ℕ)) (hc : 0 < coherence X)
    (hBase : RealizesContactEdges X base.edges)
    (hWord : RealizesContactEdges X (word.map (edgeCode cycle)))
    (hOrdered : ∀ e ∈ base.edges, e.first ≤ e.second) (r : ℕ) :
    ((edgePrefix cycle base word r).edges.map (fun e => orderedPair e.first e.second)).Nodup :=
  (edgePrefix_realizes cycle base word hBase hWord r).nodup_endpointPairs hc
    (edgePrefix_ordered cycle base word hOrdered r) (edgePrefix_nodup cycle base word r).2

end LinePackings.Census
