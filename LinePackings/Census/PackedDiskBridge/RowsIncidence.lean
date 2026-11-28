module

public import LinePackings.Census.GluedDirectedEdges
public import LinePackings.Census.EdgeEncoding
public import LinePackings.Census.LiftedPathMasks
import Mathlib.Data.List.Nodup

/-! # Counting the sectors still on the disk frontier

Each occurrence of a projective vertex in a processed face or a waiting
disk gives one outgoing dart from its positive lift after gluing. Distinct
outgoing darts go to different signed neighbors. Thus a vertex with as
many processed corners as stored edges cannot still be on the frontier.
-/

@[expose] public section
namespace LinePackings.Census.PackedDiskBridge

/-- Occurrences in the waiting regions, counted with multiplicity. -/
def frontierCorners (k : Nat) (s : RawState) (v : Nat) :=
  (s.regions.flatMap (fun f => f.map (quotient k))).count v

private theorem sources {α : Type*} (l : List α) : (directedBoundaryEdges l).map Prod.fst = l := by
  rw [directedBoundaryEdges, cyclicCorners, List.map_map, List.map_ofFn]
  exact List.ofFn_getElem

private theorem count_lifts (k v : Nat) (word : List Nat) :
    let f := word.map (fun j => (quotient k j,sheet k j))
    f.count (v,false) + (f.reverse.map (fun p => (p.1,!p.2))).count (v,false) =
      (word.map (quotient k)).count v := by
  dsimp only
  rw [List.map_reverse, List.count_reverse]
  induction word with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons]
    cases h : sheet k x <;> by_cases eqv : quotient k x = v <;>
      simp [h,eqv] at * <;> omega

private theorem outgoing_count (k v : Nat) (words : List (List Nat)) :
    (((gluedFaceWords k words).flatMap directedBoundaryEdges).map Prod.fst).count (v,false) =
      (words.flatMap (fun f => f.map (quotient k))).count v := by
  induction words with
  | nil => rfl
  | cons f fs ih =>
    let l := f.map (fun j => (quotient k j,sheet k j))
    have split : gluedFaceWords k (f::fs) =
        l :: l.reverse.map (fun p => (p.1,!p.2)) :: gluedFaceWords k fs := rfl
    rw [split]
    simp only [List.flatMap_cons, List.map_append, List.count_append, sources, ih]
    rw [← Nat.add_assoc, count_lifts]

private theorem length_neighbors {es : List SignedEdge} (v : Nat)
    (simple : ∀ e ∈ es, e.first ≠ e.second) :
    (liftNeighbors es (v,false)).length = es.countP (fun e => e.first == v || e.second == v) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hne := simple e List.mem_cons_self
    have ht := ih (fun a ha => simple a (List.mem_cons_of_mem _ ha))
    rw [List.countP_cons]
    change (((if e.first == v then [_] else []) ++ (if e.second == v then [_] else [])) ++
      liftNeighbors es (v,false)).length = _
    simp only [List.length_append, ht]
    by_cases he : e.first = v <;> by_cases hs : e.second = v <;> simp [he,hs] at * <;> omega

private theorem face_dart_in_neighbors {k : Nat} {words : List (List Nat)} {es : List SignedEdge}
    (stored : ∀ a b, (a,b) ∈ words.flatMap directedBoundaryEdges → edgeCode k (orderedPair a b) ∈ es)
    {u w : Nat × Bool} (h : (u,w) ∈ (gluedFaceWords k words).flatMap directedBoundaryEdges) :
    w ∈ liftNeighbors es u := by
  let d := fun j => (quotient k j,sheet k j)
  let normal := (words.flatMap directedBoundaryEdges).map (fun a => (d a.1, d a.2))
  let rev := fun a : (Nat × Bool) × (Nat × Bool) => ((a.2.1,!a.2.2),(a.1.1,!a.1.2))
  have perm := gluedFaceWords_directed_edges_perm k words
  have hn := flatMap_directedBoundaryEdges_map words d
  change ((gluedFaceWords k words).flatMap directedBoundaryEdges).Perm
    (((words.map (List.map d)).flatMap directedBoundaryEdges) ++
      ((words.map (List.map d)).flatMap directedBoundaryEdges).map rev) at perm
  rw [hn] at perm
  have hm : (u,w) ∈ normal ++ normal.map rev := perm.mem_iff.mp h
  rw [LiftedNeighborhoods.mem_liftNeighbors_iff]
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨⟨a,b⟩,hab,he⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have he := stored a b hab
    rw [edgeCode_orderedPair] at he
    refine ⟨_,he,?_,?_⟩
    · dsimp only [d,signedEdge]; omega
    · simp only [d,signedEdge,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  · obtain ⟨q,hq,he⟩ := List.mem_map.mp h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have he := stored a b hab
    rw [edgeCode_orderedPair] at he
    refine ⟨_,he,?_,?_⟩
    · dsimp only [rev,d,signedEdge]; omega
    · cases h₁ : sheet k a <;> cases h₂ : sheet k b <;> simp [d,signedEdge,h₁,h₂]

/-- The stored degree bounds the total number of corners from both parts of the disk
subdivision. The signs and orders of the half-edges are checked before counting. -/
theorem corners_add_frontier_le_degree {k : Nat} (s : RawState) (v : Nat)
    (nodup : ((gluedFaceWords k (s.faces ++ s.regions)).flatMap directedBoundaryEdges).Nodup)
    (simple : ∀ e ∈ s.edges, e.first ≠ e.second)
    (stored : ∀ a b, (a,b) ∈ (s.faces ++ s.regions).flatMap directedBoundaryEdges →
      edgeCode k (orderedPair a b) ∈ s.edges) :
    corners k s v + frontierCorners k s v ≤ degree s v := by
  let allDarts := (gluedFaceWords k (s.faces ++ s.regions)).flatMap directedBoundaryEdges
  let atV := allDarts.filter (fun e => e.1 == (v,false))
  have hinj : (atV.map Prod.snd).Nodup := by
    apply List.Nodup.map_on _ (nodup.filter _)
    intro a ha b hb he
    have ha' := beq_iff_eq.mp (List.mem_filter.mp ha).2
    have hb' := beq_iff_eq.mp (List.mem_filter.mp hb).2
    exact Prod.ext (ha'.trans hb'.symm) he
  have hsub : atV.map Prod.snd ⊆ liftNeighbors s.edges (v,false) := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hm,hv⟩ := List.mem_filter.mp he
    exact beq_iff_eq.mp hv ▸ face_dart_in_neighbors stored hm
  have hle := hinj.length_le_of_subset hsub
  rw [List.length_map, length_neighbors _ simple] at hle
  have he : atV.length = (allDarts.map Prod.fst).count (v,false) := by
    simp only [atV, ← List.countP_eq_length_filter, List.count_eq_countP, List.countP_map]
    rfl
  rw [he, outgoing_count, List.flatMap_append, List.count_append] at hle
  exact hle

/-- Apply the corner count to the original directed trace invariants. A physical
disk edge has one signed image, apart from the two original copies of a cut edge. -/
theorem corners_add_frontier_le_of_trace {k : Nat} (hk : 3 ≤ 2*k) (s : RawState)
    (hregion : (s.regions.flatMap boundaryEdges).Nodup)
    (hdis : List.Disjoint (s.regions.flatMap directedBoundaryEdges) (s.faces.flatMap directedBoundaryEdges))
    (hfaces : (s.faces.flatMap directedBoundaryEdges).Nodup)
    (simple : ∀ e ∈ s.edges, e.first ≠ e.second)
    (stored : ∀ a b, (a,b) ∈ (s.faces ++ s.regions).flatMap directedBoundaryEdges →
      edgeCode k (orderedPair a b) ∈ s.edges)
    (aliases : ∀ a b c d, (a,b) ∈ (s.faces ++ s.regions).flatMap directedBoundaryEdges →
      (c,d) ∈ (s.faces ++ s.regions).flatMap directedBoundaryEdges →
      orderedPair (quotient k a) (quotient k b) = orderedPair (quotient k c) (quotient k d) →
      orderedPair a b = orderedPair c d ∨
        orderedPair a b ∈ (initial k).diskEdges ∧ orderedPair c d ∈ (initial k).diskEdges)
    (hinit : ∀ a b, (a,b) ∈ (s.faces ++ s.regions).flatMap directedBoundaryEdges →
      orderedPair a b ∈ (initial k).diskEdges → (a,b) ∈ directedBoundaryEdges (List.range (2*k)))
    (v : Nat) : corners k s v + frontierCorners k s v ≤ degree s v := by
  apply corners_add_frontier_le_degree s v _ simple stored
  apply gluedFaceWords_directed_edges_nodup k hk _ _ _ aliases hinit
  · have hm : ((s.regions.flatMap directedBoundaryEdges).map (fun p => orderedPair p.1 p.2)) =
        s.regions.flatMap boundaryEdges := by
      rw [List.map_flatMap]
      apply List.flatMap_congr
      exact fun f _ => (boundaryEdges_eq_map_directedBoundaryEdges f).symm
    have hdr := List.Nodup.of_map (f := fun p : Nat × Nat => orderedPair p.1 p.2) (hm.symm ▸ hregion)
    rw [List.flatMap_append]
    refine List.nodup_append.mpr ⟨hfaces,hdr,?_⟩
    intro a ha b hb hab
    exact List.disjoint_left.mp hdis hb (hab ▸ ha)
  · intro a b hab
    have h := simple _ (stored a b hab)
    rw [edgeCode_orderedPair] at h
    intro eqv
    simp only [signedEdge,eqv,Nat.min_self,Nat.max_self] at h
    exact h rfl

/-- The search can treat a vertex as sealed when its corner and degree counts agree. -/
theorem off_frontier_of_corners_eq_degree {k : Nat} {s : RawState} {v : Nat}
    (bound : corners k s v + frontierCorners k s v ≤ degree s v)
    (h : corners k s v = degree s v) :
    v ∉ s.regions.flatMap (fun f => f.map (quotient k)) := by
  intro hmem
  have hpos : 0 < frontierCorners k s v := List.count_pos_iff.mpr hmem
  omega

/-- Data already guaranteed at every whole-face stage of the geometric peeling. -/
structure PrefixBounds (n k : Nat) (s : RawState) : Prop where
  fresh_ge : 2*k ≤ s.nextVertex
  fresh_le : s.nextVertex ≤ n+k
  boundary (word : List Nat) (hw : word ∈ s.regions) :
    3 ≤ word.length ∧ word.Nodup ∧ ∀ a ∈ word, a < s.nextVertex
  boundary_distinct (a b : Nat) (h : (a,b) ∈ s.regions.flatMap directedBoundaryEdges) :
    quotient k a ≠ quotient k b
  endpoints_assigned (e : SignedEdge) (h : e ∈ s.edges) :
    e.first < s.nextVertex-k ∧ e.second < s.nextVertex-k
  disk_endpoints_assigned (e : Nat × Nat) (h : e ∈ s.diskEdges) : e.1 < s.nextVertex ∧ e.2 < s.nextVertex
  boundaryStored (key : Nat × Nat) (h : key ∈ s.regions.flatMap boundaryEdges) : key ∈ s.diskEdges
  degree_le (v : Nat) : degree s v ≤ 5
  corners_le (v : Nat) : corners k s v ≤ 5
  incidence (v : Nat) : corners k s v + frontierCorners k s v ≤ degree s v
  sealed_degree (v : Nat) (used : v < s.nextVertex-k) (closed : corners k s v = degree s v) :
    3 ≤ degree s v

/-- The actual geometric history, retaining the invariants used by the packed recursion. -/
structure PeelingTrace (n k cap : Nat) (leaf : RawState) where
  length : Nat
  state : Fin (length+1) → RawState
  first : state 0 = initial k
  last : state (Fin.last length) = leaf
  step (t : Fin length) : FiniteSearch.Step terminal (children ⟨n,5,cap⟩ k)
    (state t.castSucc) (state t.succ)
  bounds (t : Fin (length+1)) : PrefixBounds n k (state t)

theorem PeelingTrace.reachable {n k cap : Nat} {s : RawState} (trace : PeelingTrace n k cap s) :
    Relation.ReflTransGen (FiniteSearch.Step terminal (children ⟨n,5,cap⟩ k)) (initial k) s := by
  have reach (t : Fin (trace.length+1)) : Relation.ReflTransGen
      (FiniteSearch.Step terminal (children ⟨n,5,cap⟩ k)) (trace.state 0) (trace.state t) := by
    induction t using Fin.induction with
    | zero => exact .refl
    | succ i ih => exact ih.tail (trace.step i)
  have h := reach (Fin.last trace.length)
  simpa only [trace.first, trace.last] using h

end LinePackings.Census.PackedDiskBridge
