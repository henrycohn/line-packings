module

public import LinePackings.Census.GapBoundaryWords

/-! # The exact source visit pairs that leave a genuine gap

Only the original word-length filter is used. The visit pairs stay in
source order, and changing vertex labels changes neither the pairs nor
their number. The complete word operation is their literal word map.
-/

@[expose] public section

namespace LinePackings.Census

/-- Consecutive source visit pairs whose literal gap word has length above two. -/
def gapBoundaryEntries {α : Type*} (boundary path : List α) (positions : List (ℕ × ℕ)) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (positions.zip (positions.drop 1)).filter (fun ends =>
    2 < (gapBoundaryWord boundary path ends.1 ends.2).length)

theorem gapBoundaryWords_eq_entries_map {α : Type*} (boundary path : List α)
    (positions : List (ℕ × ℕ)) :
    gapBoundaryWords boundary path positions =
      (gapBoundaryEntries boundary path positions).map (fun ends => gapBoundaryWord boundary path ends.1 ends.2) := by
  unfold gapBoundaryWords gapBoundaryEntries
  rw [List.filter_map]
  rfl

theorem gapBoundaryEntries_cons_cons {α : Type*} (boundary path : List α)
    (a b : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    gapBoundaryEntries boundary path (a::b::rest) =
      if 2 < (gapBoundaryWord boundary path a b).length then
        (a,b) :: gapBoundaryEntries boundary path (b::rest)
      else gapBoundaryEntries boundary path (b::rest) := by
  by_cases h : 2 < (gapBoundaryWord boundary path a b).length <;>
    simp only [gapBoundaryEntries,List.drop_succ_cons,List.drop_zero,List.zip_cons_cons,
      List.filter_cons,h,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false]

theorem gapBoundaryEntries_singleton {α : Type*} (boundary path : List α) (a : ℕ × ℕ) :
    gapBoundaryEntries boundary path [a] = [] := rfl

theorem gapBoundaryEntries_map {α β : Type*} (f : α → β) (boundary path : List α)
    (positions : List (ℕ × ℕ)) :
    gapBoundaryEntries (boundary.map f) (path.map f) positions = gapBoundaryEntries boundary path positions := by
  simp only [gapBoundaryEntries,← gapBoundaryWord_map f boundary path,List.length_map]

theorem length_gapBoundaryEntries {α : Type*} (boundary path : List α) (positions : List (ℕ × ℕ)) :
    (gapBoundaryEntries boundary path positions).length = (gapBoundaryWords boundary path positions).length := by
  rw [gapBoundaryWords_eq_entries_map,List.length_map]

end LinePackings.Census
