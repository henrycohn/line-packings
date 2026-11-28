module

public import LinePackings.Census.PackedDiskBridge.Traversal
public import LinePackings.Census.PackedDiskBridge.Replay

/-! # Checking packed rotation witnesses directly on the geometric disk search

Each retained terminal consumes one word containing its table index,
orientation and signed labelling. Lean compares its actual face corners
against the proposed rotation. No traversal of a second search is needed.
-/

@[expose] public section

namespace LinePackings.Census.PackedDiskBridge
open PeelingCount

/-- The fields of a terminal that enter the packed map test. -/
def image (s : RawState) : PackedDisk.PS :=
  ⟨edgeMask false s.edges, edgeMask true s.edges, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, [],
    s.nextVertex, 0, 0, s.faces.reverse.map packFace⟩

def fits (faces : List (List ℕ)) : Bool :=
  faces.all fun f => f.length < 32 && f.all (· < 32)

theorem sameLeaf_image {s : RawState} (h : fits s.faces = true) : SameLeaf s (image s) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  change (s.faces.reverse.map packFace).reverse.map readFace = s.faces
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  exact (List.map_congr_left (l := s.faces) (g := id) (fun f hf => by
    have := List.all_eq_true.mp h f hf
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true] at this
    exact readFace_packFace f this.1 this.2)).trans (List.map_id _)

/-- A successful match names an actual, in-range table row. -/
def Matched (tab : List ℕ) (size K : ℕ) (s : RawState) : Prop :=
  SameLeaf s (image s) ∧ ∃ i < size, PackedDisk.LeafIsoAt tab K (image s) i

noncomputable def consume (tab : List ℕ) (size K fresh : ℕ) (faces : List (List ℕ)) :
    List ℕ → Option (List ℕ)
  | [] => none
  | hint :: rest =>
    if (hint &&& 65535) < size && fits faces &&
        PackedDisk.leafOk tab K fresh (faces.reverse.map packFace) hint then some rest else none

theorem matched_of_consume {tab : List ℕ} {size K : ℕ} {s : RawState} {a z : List ℕ}
    (h : consume tab size K s.nextVertex s.faces a = some z) : Matched tab size K s := by
  cases a with
  | nil => contradiction
  | cons hint rest =>
    simp only [consume] at h
    split at h
    next hh =>
      obtain ⟨⟨hi, hfit⟩, hleaf⟩ := (by simpa only [Bool.and_eq_true_iff, decide_eq_true_eq] using hh :
        ((hint &&& 65535) < size ∧ fits s.faces = true) ∧ _)
      exact ⟨sameLeaf_image hfit, _, hi, _, _, Nat.and_le_right,
        PackedDisk.leafOk2_sound _ _ _ _ _ _ hleaf⟩
    next => contradiction

noncomputable def fastLeaf (tab : List ℕ) (size : ℕ) (c : Config) (s : State) :
    List ℕ → Option (List ℕ) :=
  if s.regions.isEmpty && eligible c s then consume tab size c.cycle s.nextVertex s.processedFaces
  else some

noncomputable def rawLeaf (tab : List ℕ) (size K : ℕ) (s : RawState) : List ℕ → Option (List ℕ) :=
  if terminal s && !failsCornerWeight K s then consume tab size K s.nextVertex s.faces else some

/-- An empty remainder checks that the shard supplied exactly one witness per eligible leaf. -/
noncomputable def check (b : Bounds) (K depth : ℕ) (tab : List ℕ) (size : ℕ) (s : RawState)
    (hints : List ℕ) : Bool :=
  match prepare b K s with
  | none => false
  | some (c, f) => (stream c (fastLeaf tab size c) depth f hints).any List.isEmpty

theorem matched_of_check {b : Bounds} {K depth size : ℕ} {tab : List ℕ} {s t : RawState}
    {hints : List ℕ} (h : check b K depth tab size s hints = true)
    (hr : Relation.ReflTransGen (FiniteSearch.Step terminal (children b K)) s t)
    (ht : terminal t = true) (hw : failsCornerWeight K t = false) : Matched tab size K t := by
  unfold check prepare at h
  by_cases hv : validRoot b K s = true
  · have hc : K ≤ b.order := by
      simp only [validRoot, Bool.and_eq_true_iff, decide_eq_true_eq, and_assoc] at hv
      exact hv.2.1
    simp only [hv, ite_true] at h
    have heq {f r} (hfr : Refines b K f r) :
        fastLeaf tab size (config b K) f = rawLeaf tab size K r := by
      simp only [fastLeaf, rawLeaf, hfr.regions, hfr.eligible_eq, hfr.fresh, hfr.processedFaces, terminal]
      rfl
    rw [stream_eq_foldTree hc _ _ (fun h => heq h) (refines_load hv)] at h
    obtain ⟨z, hz, _⟩ := (Option.any_eq_true _ _).mp h
    obtain ⟨hp, hend, _⟩ := eligibleFrom_polygonBudget ⟨hr, ht, by simp [hw]⟩
    obtain ⟨a, c, hh⟩ := called_of_foldTree hz hp hend
    apply matched_of_consume (s := t) (a := a) (z := c)
    simpa only [rawLeaf, ht, hw, Bool.not_false, Bool.and_self, ite_true] using hh
  · simp only [hv, Bool.false_eq_true, ite_false] at h

end LinePackings.Census.PackedDiskBridge
