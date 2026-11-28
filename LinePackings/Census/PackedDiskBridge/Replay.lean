module

public import LinePackings.Census.PackedDiskBridge.Encoding
public import LinePackings.Census.PackedDisk.Statement

/-! # Replaying the ordered faces of the actual cut in the packed search

A completed face gives a sequence of vertex extensions starting at its
first edge, followed by one closure. At each instruction we take a child
of the packed search itself. The final comparison checks the fresh name,
both signed adjacency matrices and the whole list of oriented face words.
-/

@[expose] public section

namespace LinePackings.Census.PackedDiskBridge
open PackedDisk (PS Par Reach kidsX mkPar root)

inductive Move where
  | visit (v : ℕ)
  | close (face : ℕ)

def faceMoves (face : List ℕ) : List Move := (face.drop 2).map .visit ++ [.close (packFace face)]

def Move.select (move : Move) (parent child : PS) : Bool :=
  match move with
  | .visit v =>
    child.plen == parent.plen + 1 && child.path == parent.path + (v <<< (5 * parent.plen))
  | .close f => child.plen ≤ 2 && child.faces.head? == some f

noncomputable def follow (p : Par) : List Move → PS → Option PS
  | [], s => some s
  | m :: ms, s => ((kidsX p s).find? (m.select s)).bind (follow p ms)

theorem reach_of_follow {p : Par} {s t : PS} {ms : List Move}
    (h : follow p ms s = some t) : Reach p s t := by
  induction ms generalizing s with
  | nil =>
    obtain rfl := Option.some.inj h
    exact .refl _
  | cons m ms ih =>
    obtain ⟨c, hc, ht⟩ := Option.bind_eq_some_iff.mp h
    exact .step (List.mem_of_find?_eq_some hc) (ih ht)

/-- All fields required to transport a terminal disk to the packing's labels. -/
structure SameLeaf (s : RawState) (l : PS) : Prop where
  terminal : l.L = 0
  fresh : l.nx = s.nextVertex
  encoded : l.faces = s.faces.reverse.map packFace
  decoded : l.faces.reverse.map readFace = s.faces
  positive : l.P = edgeMask false s.edges
  negative : l.M = edgeMask true s.edges

def sameLeafB (s : RawState) (l : PS) : Bool :=
  l.L == 0 && l.nx == s.nextVertex && l.faces == s.faces.reverse.map packFace &&
    l.faces.reverse.map readFace == s.faces && l.P == edgeMask false s.edges &&
    l.M == edgeMask true s.edges

private theorem sameLeaf_of_check {s : RawState} {l : PS} (h : sameLeafB s l = true) : SameLeaf s l := by
  simp only [sameLeafB, Bool.and_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨ht, hn⟩, he⟩, hd⟩, hp⟩, hm⟩ := h
  exact ⟨ht, hn, he, hd, hp, hm⟩

noncomputable def replay (p : Par) (s : RawState) : Bool :=
  (follow p (s.faces.flatMap faceMoves) (root p)).any (sameLeafB s)

theorem reachable_of_replay {p : Par} {s : RawState} (h : replay p s = true) :
    ∃ l, Reach p (root p) l ∧ SameLeaf s l := by
  cases ht : follow p (s.faces.flatMap faceMoves) (root p) with
  | none => simp only [replay, ht, Option.any_none, Bool.false_eq_true] at h
  | some t =>
    exact ⟨t, reach_of_follow ht,
      sameLeaf_of_check (by simpa only [replay, ht, Option.any_some] using h)⟩

/-- The result speaks about the literal table entry and the original disk. -/
theorem leafIso_of_replay {N K K₀ : ℕ} {tab : List ℕ} (hC : PackedDisk.Census N K₀ tab)
    (hlo : K₀ ≤ K) (hhi : K ≤ N) {s : RawState} (h : replay (mkPar N K) s = true) :
    ∃ l, SameLeaf s l ∧ PackedDisk.LeafIso tab K l := by
  obtain ⟨l, hr, he⟩ := reachable_of_replay h
  exact ⟨l, he, hC K hlo hhi l hr he.terminal⟩

end LinePackings.Census.PackedDiskBridge
