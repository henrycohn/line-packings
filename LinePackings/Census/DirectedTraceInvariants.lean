module

public import LinePackings.Census.DirectedQueueOrigins
import Mathlib.Data.List.Nodup

/-! # Directed edge invariants of a complete peeling trace

Consumption of old keys and preservation of their direction give unique
processed darts. Waiting darts are disjoint from processed darts, and
every surviving or processed original-boundary edge keeps its direction.
-/

public section

namespace LinePackings.Census

theorem directed_trace_invariants {M : ℕ}
    (regions faces : Fin (M+1) → List (List ℕ)) (paths : Fin M → List ℕ)
    (stored : Fin (M+1) → List (ℕ × ℕ)) (initial : List ℕ)
    (hQueueZero : regions 0 = [initial]) (hFaceZero : faces 0 = [])
    (hFaceStep : ∀ t : Fin M, faces t.succ = faces t.castSucc++[paths t])
    (hOrigin : ∀ t : Fin M, ∀ a b, (a,b) ∈ (regions t.succ).flatMap directedBoundaryEdges →
      (a,b) ∈ (regions t.castSucc).flatMap directedBoundaryEdges ∨ (b,a) ∈ directedBoundaryEdges (paths t))
    (hConsume : ∀ t : Fin M, ∀ key, key ∈ stored t.castSucc → key ∈ boundaryEdges (paths t) →
      key ∉ (regions t.succ).flatMap boundaryEdges)
    (hOldDirection : ∀ t : Fin M, ∀ a b, (a,b) ∈ directedBoundaryEdges (paths t) →
      orderedPair a b ∈ stored t.castSucc → (a,b) ∈ (regions t.castSucc).flatMap directedBoundaryEdges)
    (hStored : ∀ t : Fin (M+1), ∀ a b,
      ((a,b) ∈ (regions t).flatMap directedBoundaryEdges ∨ (a,b) ∈ (faces t).flatMap directedBoundaryEdges) →
        orderedPair a b ∈ stored t)
    (hInitialStored : ∀ t : Fin (M+1), ∀ key, key ∈ boundaryEdges initial → key ∈ stored t)
    (hSimple : ∀ t : Fin M, (directedBoundaryEdges (paths t)).Nodup ∧
      ∀ a b, (a,b) ∈ directedBoundaryEdges (paths t) → (b,a) ∉ directedBoundaryEdges (paths t)) :
    ∀ t : Fin (M+1),
      List.Disjoint ((regions t).flatMap directedBoundaryEdges) ((faces t).flatMap directedBoundaryEdges) ∧
      ((faces t).flatMap directedBoundaryEdges).Nodup ∧
      (∀ a b, (a,b) ∈ (regions t).flatMap directedBoundaryEdges → orderedPair a b ∈ boundaryEdges initial →
        (a,b) ∈ directedBoundaryEdges initial) ∧
      (∀ a b, (a,b) ∈ (faces t).flatMap directedBoundaryEdges → orderedPair a b ∈ boundaryEdges initial →
        (a,b) ∈ directedBoundaryEdges initial) := by
  apply Fin.induction
  · refine ⟨?_,?_,?_,?_⟩
    · rw [hFaceZero,List.flatMap_nil]
      exact List.disjoint_nil_right _
    · rw [hFaceZero,List.flatMap_nil]
      exact List.nodup_nil
    · intro a b h _hKey
      simpa only [hQueueZero,List.flatMap_cons,List.flatMap_nil,List.append_nil] using h
    · intro a b h _hKey
      rw [hFaceZero,List.flatMap_nil] at h
      exact False.elim (List.not_mem_nil h)
  · intro t ih
    have hFaces : (faces t.succ).flatMap directedBoundaryEdges =
        (faces t.castSucc).flatMap directedBoundaryEdges++directedBoundaryEdges (paths t) := by
      rw [hFaceStep t,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have hKill (a b : ℕ) (hQueue : (a,b) ∈ (regions t.succ).flatMap directedBoundaryEdges)
        (hOld : orderedPair a b ∈ stored t.castSucc) (hFace : orderedPair a b ∈ boundaryEdges (paths t)) : False :=
      hConsume t _ hOld hFace
        (orderedPair_mem_flatMap_boundaryEdges_of_mem_flatMap_directedBoundaryEdges _ a b hQueue)
    have hDisjoint : List.Disjoint ((regions t.succ).flatMap directedBoundaryEdges)
        ((faces t.succ).flatMap directedBoundaryEdges) := by
      apply List.disjoint_left.mpr
      rintro ⟨a,b⟩ hQueue hFace
      rw [hFaces,List.mem_append] at hFace
      rcases hOrigin t a b hQueue with hOld | hReverse
      · rcases hFace with hEarlier | hNew
        · exact List.disjoint_left.mp ih.1 hOld hEarlier
        · exact hKill a b hQueue (hStored _ a b (Or.inl hOld))
            (orderedPair_mem_boundaryEdges_of_mem_directedBoundaryEdges _ a b hNew)
      · rcases hFace with hEarlier | hNew
        · have hKey := orderedPair_mem_boundaryEdges_of_mem_directedBoundaryEdges _ b a hReverse
          rw [orderedPair_comm b a] at hKey
          exact hKill a b hQueue (hStored _ a b (Or.inr hEarlier)) hKey
        · exact (hSimple t).2 a b hNew hReverse
    have hNodup : ((faces t.succ).flatMap directedBoundaryEdges).Nodup := by
      rw [hFaces]
      apply List.nodup_append.mpr
      refine ⟨ih.2.1,(hSimple t).1,?_⟩
      rintro ⟨a,b⟩ hEarlier pair hNew hEq
      have hNew' : (a,b) ∈ directedBoundaryEdges (paths t) := hEq.symm ▸ hNew
      exact List.disjoint_left.mp ih.1
        (hOldDirection t a b hNew' (hStored _ a b (Or.inr hEarlier))) hEarlier
    refine ⟨hDisjoint,hNodup,?_,?_⟩
    · intro a b hQueue hInitial
      rcases hOrigin t a b hQueue with hOld | hReverse
      · exact ih.2.2.1 a b hOld hInitial
      · have hKey := orderedPair_mem_boundaryEdges_of_mem_directedBoundaryEdges _ b a hReverse
        rw [orderedPair_comm b a] at hKey
        exact False.elim (hKill a b hQueue (hInitialStored _ _ hInitial) hKey)
    · intro a b hFace hInitial
      rw [hFaces,List.mem_append] at hFace
      rcases hFace with hEarlier | hNew
      · exact ih.2.2.2 a b hEarlier hInitial
      · exact ih.2.2.1 a b
          (hOldDirection t a b hNew (hInitialStored _ _ hInitial)) hInitial

end LinePackings.Census
