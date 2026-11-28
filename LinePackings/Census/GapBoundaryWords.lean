module

public import LinePackings.Census.Peeling
import Mathlib.Data.List.TakeDrop

/-! # Literal gap boundary words before choosing vertex names

These are the source's old boundary interval and reversed internal face
path, on arbitrary labels. On natural labels the complete operation is
definitionally the existing `gapDisks`, including its length filter.
-/

@[expose] public section

namespace LinePackings.Census

/-- The full source word for one consecutive pair of old visits. -/
def gapBoundaryWord {α : Type*} (boundary closedPath : List α)
    (left right : ℕ × ℕ) : List α :=
  (((boundary ++ boundary.take 1).drop left.2).take (right.2-left.2+1)) ++
    (((closedPath.drop (left.1+1)).take (right.1-left.1-1)).reverse)

/-- The source's ordered nondegenerate gap words, with every label retained. -/
def gapBoundaryWords {α : Type*} (boundary closedPath : List α)
    (positions : List (ℕ × ℕ)) : List (List α) :=
  ((positions.zip (positions.drop 1)).map (fun ends =>
    gapBoundaryWord boundary closedPath ends.1 ends.2)).filter (fun gap => 2 < gap.length)

theorem gapBoundaryWords_nat (boundary closedPath : List ℕ) (positions : List (ℕ × ℕ)) :
    gapBoundaryWords boundary closedPath positions = gapDisks boundary closedPath positions := rfl

theorem gapBoundaryWord_map {α β : Type*} (f : α → β) (boundary closedPath : List α)
    (left right : ℕ × ℕ) :
    (gapBoundaryWord boundary closedPath left right).map f =
      gapBoundaryWord (boundary.map f) (closedPath.map f) left right := by
  simp only [gapBoundaryWord,List.map_append,List.map_take,List.map_drop,List.map_reverse]

theorem gapBoundaryWord_length {α : Type*} (boundary closedPath : List α) (left right : ℕ × ℕ) :
    (gapBoundaryWord boundary closedPath left right).length =
      min (right.2-left.2+1) (boundary.length+min 1 boundary.length-left.2) +
        min (right.1-left.1-1) (closedPath.length-(left.1+1)) := by
  simp only [gapBoundaryWord,List.length_append,List.length_take,List.length_drop,List.length_reverse]

theorem gapBoundaryWords_map {α β : Type*} (f : α → β) (boundary closedPath : List α)
    (positions : List (ℕ × ℕ)) :
    (gapBoundaryWords boundary closedPath positions).map (List.map f) =
      gapBoundaryWords (boundary.map f) (closedPath.map f) positions := by
  simp only [gapBoundaryWords,List.filter_map,List.map_map,Function.comp_def,
    ← gapBoundaryWord_map f boundary closedPath,List.length_map]

theorem gapBoundaryWords_map_nat {α : Type*} (f : α → ℕ) (boundary closedPath : List α)
    (positions : List (ℕ × ℕ)) :
    (gapBoundaryWords boundary closedPath positions).map (List.map f) =
      gapDisks (boundary.map f) (closedPath.map f) positions := by
  rw [gapBoundaryWords_map,gapBoundaryWords_nat]

end LinePackings.Census
