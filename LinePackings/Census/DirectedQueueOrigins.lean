module

public import LinePackings.Census.GapDirectedEdges

/-! # Directed waiting edges retain their exact source ancestry

Every surviving edge comes from the original queue or the reverse of an
already processed face edge. The processed list is its literal prefix.
-/

public section

namespace LinePackings.Census

theorem directedBoundaryEdge_origin_of_steps {α : Type*} {M : ℕ}
    (regions : Fin (M+1) → List (List α)) (paths : Fin M → List α)
    (hStep : ∀ t : Fin M, ∀ a b,
      (a,b) ∈ (regions t.succ).flatMap directedBoundaryEdges →
        (a,b) ∈ (regions t.castSucc).flatMap directedBoundaryEdges ∨
          (b,a) ∈ directedBoundaryEdges (paths t)) :
    ∀ t : Fin (M+1), ∀ a b,
      (a,b) ∈ (regions t).flatMap directedBoundaryEdges →
        (a,b) ∈ (regions 0).flatMap directedBoundaryEdges ∨
          (b,a) ∈ ((List.ofFn paths).take t.val).flatMap directedBoundaryEdges := by
  apply Fin.induction
  · intro a b h
    exact Or.inl h
  · intro t ih a b h
    have hPrefix : ((List.ofFn paths).take t.succ.val).flatMap directedBoundaryEdges =
        ((List.ofFn paths).take t.castSucc.val).flatMap directedBoundaryEdges ++
          directedBoundaryEdges (paths t) := by
      rw [Fin.val_succ,Fin.val_castSucc,List.take_succ_eq_append_getElem
        (by simpa only [List.length_ofFn] using t.isLt),List.getElem_ofFn,
        List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rcases hStep t a b h with hOld | hNew
    · rcases ih a b hOld with hInitial | hEarlier
      · exact Or.inl hInitial
      · exact Or.inr (hPrefix.symm ▸ List.mem_append_left _ hEarlier)
    · exact Or.inr (hPrefix.symm ▸ List.mem_append_right _ hNew)

end LinePackings.Census
