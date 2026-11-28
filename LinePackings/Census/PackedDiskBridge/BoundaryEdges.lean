module

public import LinePackings.Census.BoundaryEdgeWords
import Mathlib.Data.List.Nodup

/-! # Reusing a boundary edge during a face visit

Increasing positions on a simple boundary can reuse an edge only when
they are consecutive. Closing at the first position can use the last
boundary edge. The other edge at the first position is the initial edge
of the path, and a simple path of length at least three cannot close by
retracing it.
-/

public section
namespace LinePackings.Census.PackedDiskBridge

private theorem cyclic_successor {n : ℕ} (i j : Fin n) :
    finRotate n i = j ↔ i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0) := by
  let : NeZero n := i.neZero
  rw [Fin.ext_iff, finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  by_cases h : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have hl : i.val+1 = n := by omega
    rw [hl, Nat.mod_self]
    omega

private theorem boundaryEdge_indices {B : List ℕ} (hB : B.Nodup) (i j : Fin B.length) :
    orderedPair (B.get i) (B.get j) ∈ boundaryEdges B ↔
      finRotate B.length i = j ∨ finRotate B.length j = i := by
  have h := mem_boundaryEdges_ofFn B.get (orderedPair (B.get i) (B.get j))
  rw [List.ofFn_get] at h
  rw [h]
  simp only [orderedPair_eq_iff_of_injective B.get hB.injective_get]
  constructor
  · rintro ⟨k, ⟨rfl,hk⟩ | ⟨rfl,hk⟩⟩
    · exact Or.inl hk
    · exact Or.inr hk
  · rintro (hh | hh)
    · exact ⟨i, Or.inl ⟨rfl,hh⟩⟩
    · exact ⟨j, Or.inr ⟨rfl,hh⟩⟩

/-- The next old visit reuses a boundary edge precisely at the next position. -/
theorem old_boundaryEdge_iff {B : List ℕ} (hB : B.Nodup) {lo j : ℕ}
    (hlo : 1 ≤ lo) (hlt : lo < j) (hj : j < B.length) :
    orderedPair (B[lo]'(by omega)) B[j] ∈ boundaryEdges B ↔ j = lo+1 := by
  change orderedPair (B.get ⟨lo, by omega⟩) (B.get ⟨j, hj⟩) ∈ _ ↔ _
  rw [boundaryEdge_indices hB, cyclic_successor, cyclic_successor]
  dsimp only
  omega

/-- At position one the reversed initial edge also leads to position zero. -/
theorem first_boundaryEdge_iff {B : List ℕ} (hB : B.Nodup) {lo : ℕ}
    (hlo : 1 ≤ lo) (hi : lo < B.length) :
    orderedPair B[lo] (B[0]'(by omega)) ∈ boundaryEdges B ↔ lo = 1 ∨ lo+1 = B.length := by
  change orderedPair (B.get ⟨lo, hi⟩) (B.get ⟨0, by omega⟩) ∈ _ ↔ _
  rw [boundaryEdge_indices hB, cyclic_successor, cyclic_successor]
  dsimp only
  omega

theorem closing_boundaryEdge_iff {B : List ℕ} (hB : B.Nodup) {lo : ℕ}
    (hlo : 1 < lo) (hi : lo < B.length) :
    orderedPair B[lo] (B[0]'(by omega)) ∈ boundaryEdges B ↔ lo+1 = B.length := by
  rw [first_boundaryEdge_iff hB (by omega) hi]
  omega

/-- The second label of a path with at least three distinct labels cannot
also be its last. This rules out the reversed initial edge without an
extra test in the packed search. -/
theorem last_ne_second {word : List ℕ} (hnd : word.Nodup) (hlen : 3 ≤ word.length) :
    word[word.length-1]'(by omega) ≠ word[1]'(by omega) := by
  intro h
  have he := hnd.eq_of_getElem_eq (by omega) (by omega) h
  omega

theorem closing_boundaryEdge_iff_of_path {B word : List ℕ}
    (hB : B.Nodup) (hw : word.Nodup) (hlen : 3 ≤ word.length) {lo : ℕ}
    (hlo : 1 ≤ lo) (hi : lo < B.length)
    (hsecond : word[1]'(by omega) = B[1]'(by omega))
    (hlast : word[word.length-1]'(by omega) = B[lo]) :
    orderedPair B[lo] (B[0]'(by omega)) ∈ boundaryEdges B ↔ lo+1 = B.length := by
  apply closing_boundaryEdge_iff hB _ hi
  have hn : lo ≠ 1 := by
    rintro rfl
    exact last_ne_second hw hlen (hlast.trans hsecond.symm)
  omega

theorem endpoints_mem_of_boundaryEdge {B : List ℕ} {a b : ℕ}
    (h : orderedPair a b ∈ boundaryEdges B) : a ∈ B ∧ b ∈ B := by
  have hm := mem_boundaryEdges_ofFn B.get (orderedPair a b)
  rw [List.ofFn_get] at hm
  obtain ⟨i,hi⟩ := hm.mp h
  rcases (orderedPair_eq_iff _ _ _ _).mp hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨B.get_mem _,B.get_mem _⟩
  · exact ⟨B.get_mem _,B.get_mem _⟩

theorem not_boundaryEdge_of_fresh {B : List ℕ} {a b : ℕ} (ha : a ∉ B) :
    orderedPair a b ∉ boundaryEdges B :=
  fun h => ha (endpoints_mem_of_boundaryEdge h).1

/-- The raw acceptance tests and the complete state update for an edge
which does not reuse a stored disk edge. -/
structure NewDiskEdge (bounds : Bounds) (K : ℕ) (s : RawState) (a b : ℕ) (t : RawState) : Prop where
  disk_new : orderedPair a b ∉ s.diskEdges
  distinct : quotient K a ≠ quotient K b
  pair_new : ∀ e ∈ s.edges, orderedPair e.first e.second ≠ orderedPair (quotient K a) (quotient K b)
  first_degree : degree s (quotient K a) < bounds.degree
  second_degree : degree s (quotient K b) < bounds.degree
  no_short_path : pathWithin s.edges (K-2) (quotient K a,false)
    (quotient K b,!((sheet K a).xor (sheet K b))) = false
  result : t = {s with
    diskEdges := s.diskEdges ++ [orderedPair a b]
    edges := s.edges ++ [signedEdge (quotient K a) (quotient K b) ((sheet K a).xor (sheet K b))]}

/-- An accepted edge call either reuses the current boundary or appends
exactly one new edge to each inventory. -/
theorem addEdge_reuse_or_insert {bounds : Bounds} {K a b : ℕ} {pairs : List (ℕ × ℕ)} {s t : RawState}
    (h : addEdge bounds K pairs s a b = some t) :
    (orderedPair a b ∈ pairs ∧ t = s) ∨ NewDiskEdge bounds K s a b t := by
  unfold addEdge at h
  dsimp only at h
  split at h
  · split at h
    next hb => exact Or.inl ⟨List.contains_iff_mem.mp hb, (Option.some.inj h).symm⟩
    next => contradiction
  next hs =>
    have hh : orderedPair a b ∉ s.diskEdges := fun hm => hs (List.contains_iff_mem.mpr hm)
    split at h
    next => contradiction
    next tests =>
      have ok := Bool.eq_false_iff.mpr tests
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_false, beq_iff_eq,
        decide_eq_false_iff_not, Nat.not_le] at ok
      obtain ⟨⟨⟨⟨hne,hpair⟩,hdeg₁⟩,hdeg₂⟩,hpath⟩ := ok
      exact Or.inr ⟨hh,hne,hpair,hdeg₁,hdeg₂,hpath,(Option.some.inj h).symm⟩

/-- When all boundary edges are stored, insertion occurs off the boundary. -/
theorem addEdge_cases {bounds : Bounds} {K a b : ℕ} {pairs : List (ℕ × ℕ)} {s t : RawState}
    (stored : pairs ⊆ s.diskEdges) (h : addEdge bounds K pairs s a b = some t) :
    (orderedPair a b ∈ pairs ∧ t = s) ∨
    (orderedPair a b ∉ pairs ∧ NewDiskEdge bounds K s a b t) :=
  (addEdge_reuse_or_insert h).imp_right (fun hp => ⟨fun he => hp.disk_new (stored he), hp⟩)

end LinePackings.Census.PackedDiskBridge
