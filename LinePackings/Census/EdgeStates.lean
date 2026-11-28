module

public import LinePackings.Census.InitialEdgeEncoding
public import Mathlib.Data.List.OfFn

/-! # Literal ordered edge-prefix records for the cut-disk recursion

This finite bookkeeping constructs every field of RawState from the
waiting words, processed face words and unused-name counter. It does not
assert acceptance by any pruning or reachability test.
-/

public section

namespace LinePackings.Census

theorem exists_edge_states {M : ℕ} (cycle : ℕ) (hn : 3 ≤ 2*cycle)
    (waiting : Fin (M+1) → List (List ℕ)) (paths : Fin M → List ℕ)
    (fresh : Fin (M+1) → ℕ) (hWaiting : waiting 0 = [List.range (2*cycle)])
    (hFresh : fresh 0 = 2*cycle) :
    let faceWords := List.ofFn paths
    let rawAt (t : Fin (M+1)) := (initial cycle).diskEdges++
      ((faceWords.take t.val).flatMap boundaryEdges)
    ∃ states : Fin (M+1) → RawState,
      states 0 = initial cycle ∧
      (∀ t, (states t).regions = waiting t ∧ (states t).nextVertex = fresh t ∧
        (states t).faces = faceWords.take t.val ∧ (states t).diskEdges = (rawAt t).eraseDups ∧
        (states t).edges = ((rawAt t).map (edgeCode cycle)).eraseDups) ∧
      (∀ t, (states t).diskEdges.Nodup ∧ (states t).edges.Nodup) ∧
      ∀ t : Fin M,
        (states t.succ).diskEdges =
          ((states t.castSucc).diskEdges++boundaryEdges (paths t)).eraseDups ∧
        (states t.succ).edges =
          ((states t.castSucc).edges++(boundaryEdges (paths t)).map (edgeCode cycle)).eraseDups := by
  let faceWords := List.ofFn paths
  let rawAt (t : Fin (M+1)) := (initial cycle).diskEdges++
    ((faceWords.take t.val).flatMap boundaryEdges)
  let states (t : Fin (M+1)) : RawState := {
    regions := waiting t
    nextVertex := fresh t
    faces := faceWords.take t.val
    diskEdges := (rawAt t).eraseDups
    edges := ((rawAt t).map (edgeCode cycle)).eraseDups }
  have hRawSucc (t : Fin M) : rawAt t.succ = rawAt t.castSucc++boundaryEdges (paths t) := by
    have hTake : faceWords.take (t.val+1) = faceWords.take t.val++[paths t] := by
      have h := List.take_succ_eq_append_getElem (l := List.ofFn paths)
        (by rw [List.length_ofFn]; exact t.isLt)
      simpa only [List.getElem_ofFn] using h
    change (initial cycle).diskEdges++((faceWords.take (t.val+1)).flatMap boundaryEdges) =
      ((initial cycle).diskEdges++((faceWords.take t.val).flatMap boundaryEdges))++boundaryEdges (paths t)
    rw [hTake,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  refine ⟨states,?_,(fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩),?_,?_⟩
  · dsimp only [states,rawAt,Fin.val_zero]
    simp only [List.take_zero,List.flatMap_nil,List.append_nil,hWaiting,hFresh]
    rw [eraseDups_eq_self_of_nodup _ (initial_diskEdges_nodup cycle hn),eraseDups_edgeCode_initial_boundary]
    rfl
  · intro t
    exact ⟨eraseDups_nodup _,eraseDups_nodup _⟩
  · intro t
    constructor
    · change (rawAt t.succ).eraseDups = ((rawAt t.castSucc).eraseDups++boundaryEdges (paths t)).eraseDups
      rw [hRawSucc,eraseDups_append_action]
    · change ((rawAt t.succ).map (edgeCode cycle)).eraseDups =
        (((rawAt t.castSucc).map (edgeCode cycle)).eraseDups++(boundaryEdges (paths t)).map (edgeCode cycle)).eraseDups
      rw [hRawSucc,List.map_append,eraseDups_append_action]

end LinePackings.Census
