module

public import LinePackings.Census.EdgeEncoding
public import LinePackings.Census.SignedEdgeRealizations
public import LinePackings.Geometry.FirstAppearanceAppend

/-! # The literal edge fields while one face path is being read

Regions, completed faces and nextVertex remain the face-start values.
Both edge lists retain first occurrences after the specified edge prefix.
This total formula asserts no unproved acceptance or validity condition.
-/

@[expose] public section

namespace LinePackings.Census

def edgePrefix (cycle : ℕ) (base : RawState) (word : List (ℕ × ℕ)) (r : ℕ) : RawState :=
  { base with
    diskEdges := (base.diskEdges++word.take r).eraseDups
    edges := (base.edges++(word.take r).map (edgeCode cycle)).eraseDups }

theorem edgePrefix_def (cycle : ℕ) (base : RawState) (word : List (ℕ × ℕ)) (r : ℕ) :
    edgePrefix cycle base word r = { base with
      diskEdges := (base.diskEdges++word.take r).eraseDups
      edges := (base.edges++(word.take r).map (edgeCode cycle)).eraseDups } := rfl

@[ext] theorem RawState.ext {a b : RawState}
    (hRegions : a.regions = b.regions) (hNext : a.nextVertex = b.nextVertex)
    (hFaces : a.faces = b.faces) (hDisk : a.diskEdges = b.diskEdges) (hEdges : a.edges = b.edges) : a = b := by
  cases a
  cases b
  simp only [RawState.mk.injEq]
  exact ⟨hRegions,hNext,hFaces,hDisk,hEdges⟩

theorem edgePrefix_zero (cycle : ℕ) (base : RawState) (word : List (ℕ × ℕ))
    (hDisk : base.diskEdges.Nodup) (hEdges : base.edges.Nodup) : edgePrefix cycle base word 0 = base := by
  simp only [edgePrefix,List.take_zero,List.append_nil,List.map_nil,
    eraseDups_eq_self_of_nodup _ hDisk,eraseDups_eq_self_of_nodup _ hEdges]

theorem edgePrefix_nodup (cycle : ℕ) (base : RawState) (word : List (ℕ × ℕ)) (r : ℕ) :
    (edgePrefix cycle base word r).diskEdges.Nodup ∧ (edgePrefix cycle base word r).edges.Nodup :=
  ⟨eraseDups_nodup _,eraseDups_nodup _⟩

theorem edgePrefix_diskEdges_succ (cycle : ℕ) (base : RawState) (word : List (ℕ × ℕ))
    (r : ℕ) (hr : r < word.length) :
    (edgePrefix cycle base word (r+1)).diskEdges =
      if word[r] ∈ (edgePrefix cycle base word r).diskEdges then (edgePrefix cycle base word r).diskEdges
      else (edgePrefix cycle base word r).diskEdges++[word[r]] := by
  have hList : base.diskEdges++word.take (r+1) = (base.diskEdges++word.take r)++[word[r]] := by
    rw [List.take_succ_eq_append_getElem hr,List.append_assoc]
  change (base.diskEdges++word.take (r+1)).eraseDups =
    if word[r] ∈ (base.diskEdges++word.take r).eraseDups then (base.diskEdges++word.take r).eraseDups
    else (base.diskEdges++word.take r).eraseDups++[word[r]]
  rw [hList,eraseDups_append_singleton]
  simp only [List.mem_eraseDups]

theorem edgePrefix_edges_succ (cycle : ℕ) (base : RawState) (word : List (ℕ × ℕ))
    (r : ℕ) (hr : r < word.length) :
    (edgePrefix cycle base word (r+1)).edges =
      if edgeCode cycle word[r] ∈ (edgePrefix cycle base word r).edges then (edgePrefix cycle base word r).edges
      else (edgePrefix cycle base word r).edges++[edgeCode cycle word[r]] := by
  have hList : base.edges++(word.take (r+1)).map (edgeCode cycle) =
      (base.edges++(word.take r).map (edgeCode cycle))++[edgeCode cycle word[r]] := by
    rw [List.take_succ_eq_append_getElem hr,List.map_append,List.map_singleton,List.append_assoc]
  change (base.edges++(word.take (r+1)).map (edgeCode cycle)).eraseDups =
    if edgeCode cycle word[r] ∈ (base.edges++(word.take r).map (edgeCode cycle)).eraseDups
    then (base.edges++(word.take r).map (edgeCode cycle)).eraseDups
    else (base.edges++(word.take r).map (edgeCode cycle)).eraseDups++[edgeCode cycle word[r]]
  rw [hList,eraseDups_append_singleton]
  simp only [List.mem_eraseDups]

theorem edgePrefix_succ_of_old (cycle : ℕ) (base : RawState) (word : List (ℕ × ℕ))
    (r : ℕ) (hr : r < word.length)
    (hDisk : word[r] ∈ (edgePrefix cycle base word r).diskEdges)
    (hCode : edgeCode cycle word[r] ∈ (edgePrefix cycle base word r).edges) :
    edgePrefix cycle base word (r+1) = edgePrefix cycle base word r := by
  apply RawState.ext
  · rfl
  · rfl
  · rfl
  · rw [edgePrefix_diskEdges_succ cycle base word r hr,ite_eq_left hDisk]
  · rw [edgePrefix_edges_succ cycle base word r hr,ite_eq_left hCode]

theorem edgePrefix_succ_of_new (cycle : ℕ) (base : RawState) (word : List (ℕ × ℕ))
    (r : ℕ) (hr : r < word.length)
    (hDisk : word[r] ∉ (edgePrefix cycle base word r).diskEdges)
    (hCode : edgeCode cycle word[r] ∉ (edgePrefix cycle base word r).edges) :
    edgePrefix cycle base word (r+1) = { edgePrefix cycle base word r with
      diskEdges := (edgePrefix cycle base word r).diskEdges++[word[r]]
      edges := (edgePrefix cycle base word r).edges++[edgeCode cycle word[r]] } := by
  apply RawState.ext
  · rfl
  · rfl
  · rfl
  · rw [edgePrefix_diskEdges_succ cycle base word r hr,ite_eq_right hDisk]
  · rw [edgePrefix_edges_succ cycle base word r hr,ite_eq_right hCode]

theorem RealizesContactEdges.of_subset {d N : ℕ} {X : Configuration d N} {xs ys : List SignedEdge}
    (hreal : RealizesContactEdges X ys) (hSub : xs ⊆ ys) : RealizesContactEdges X xs :=
  fun e he => hreal e (hSub he)

theorem edgePrefix_realizes {d N : ℕ} {X : Configuration d N} (cycle : ℕ) (base : RawState)
    (word : List (ℕ × ℕ)) (hBase : RealizesContactEdges X base.edges)
    (hWord : RealizesContactEdges X (word.map (edgeCode cycle))) (r : ℕ) :
    RealizesContactEdges X (edgePrefix cycle base word r).edges := by
  apply RealizesContactEdges.eraseDups
  apply hBase.append
  apply hWord.of_subset
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  exact List.mem_map.mpr ⟨p,List.mem_of_mem_take hp,rfl⟩

end LinePackings.Census
