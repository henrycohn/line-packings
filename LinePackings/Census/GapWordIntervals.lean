module

public import LinePackings.Census.GapBoundaryWords
public import Mathlib.Data.List.FinRange
import Lean.Elab.Tactic.Omega

/-! # Exact lengths and entries of the literal source gap word

The old endpoint is retained before the reversed INTERNAL face path.
Bounds are the actual increasing visit bounds, including the closing index.
The length-two old-edge case is discarded by the original source filter.
-/

public section

namespace LinePackings.Census

theorem gapBoundaryWords_cons_cons {α : Type*} (boundary path : List α)
    (a b : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    gapBoundaryWords boundary path (a::b::rest) =
      if 2 < (gapBoundaryWord boundary path a b).length then
        gapBoundaryWord boundary path a b :: gapBoundaryWords boundary path (b::rest)
      else gapBoundaryWords boundary path (b::rest) := by
  by_cases h : 2 < (gapBoundaryWord boundary path a b).length <;>
    simp only [gapBoundaryWords,List.drop_succ_cons,List.drop_zero,List.zip_cons_cons,
      List.map_cons,List.filter_cons,h,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false]

theorem gapBoundaryWords_singleton {α : Type*} (boundary path : List α) (a : ℕ × ℕ) :
    gapBoundaryWords boundary path [a] = [] := rfl

theorem gapBoundaryWord_length_of_bounds {α : Type*} (boundary path : List α)
    (left right : ℕ × ℕ) (hb : left.2 < right.2) (hbn : right.2 ≤ boundary.length)
    (hp : left.1 < right.1) (hpn : right.1 < path.length) :
    (gapBoundaryWord boundary path left right).length = (right.2-left.2)+(right.1-left.1) := by
  rw [gapBoundaryWord_length,Nat.min_eq_left (show 1 ≤ boundary.length from by omega)]
  rw [Nat.min_eq_left (by omega : right.2-left.2+1 ≤ boundary.length+1-left.2),
    Nat.min_eq_left (by omega : right.1-left.1-1 ≤ path.length-(left.1+1))]
  omega

theorem gapBoundaryWord_get_old {α : Type*} (boundary path : List α)
    (left right : ℕ × ℕ) (hb : left.2 < right.2) (hbn : right.2 ≤ boundary.length)
    (hp : left.1 < right.1) (hpn : right.1 < path.length)
    (i : ℕ) (hi : i ≤ right.2-left.2) :
    (gapBoundaryWord boundary path left right)[i]'(by
      rw [gapBoundaryWord_length_of_bounds boundary path left right hb hbn hp hpn]; omega) =
      (boundary ++ boundary.take 1)[left.2+i]'(by
        rw [List.length_append,List.length_take]
        rw [Nat.min_eq_left (by omega : 1 ≤ boundary.length)]
        omega) := by
  have hlen : (((boundary ++ boundary.take 1).drop left.2).take (right.2-left.2+1)).length = right.2-left.2+1 := by
    rw [List.length_take,List.length_drop,List.length_append,List.length_take,
      Nat.min_eq_left (show 1 ≤ boundary.length from by omega),Nat.min_eq_left (by omega)]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem]
  rw [gapBoundaryWord,List.getElem?_append_left (l₁ := (((boundary ++ boundary.take 1).drop left.2).take (right.2-left.2+1)))
    (by rw [hlen]; omega),List.getElem?_take_of_lt (by omega : i < right.2-left.2+1),List.getElem?_drop]

theorem gapBoundaryWord_get_fresh {α : Type*} (boundary path : List α)
    (left right : ℕ × ℕ) (hb : left.2 < right.2) (hbn : right.2 ≤ boundary.length)
    (hp : left.1 < right.1) (hpn : right.1 < path.length)
    (i : ℕ) (hi : right.2-left.2 < i)
    (hin : i < (right.2-left.2)+(right.1-left.1)) :
    (gapBoundaryWord boundary path left right)[i]'(by
      rw [gapBoundaryWord_length_of_bounds boundary path left right hb hbn hp hpn]; exact hin) =
      path[right.1-(i-(right.2-left.2))]'(by omega) := by
  have hOld : (((boundary ++ boundary.take 1).drop left.2).take (right.2-left.2+1)).length = right.2-left.2+1 := by
    rw [List.length_take,List.length_drop,List.length_append,List.length_take,
      Nat.min_eq_left (show 1 ≤ boundary.length from by omega),Nat.min_eq_left (by omega)]
  have hFresh : ((path.drop (left.1+1)).take (right.1-left.1-1)).length = right.1-left.1-1 := by
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem,← List.getElem?_eq_getElem]
  rw [gapBoundaryWord,List.getElem?_append_right (l₁ := (((boundary ++ boundary.take 1).drop left.2).take (right.2-left.2+1)))
    (by rw [hOld]; omega)]
  rw [List.getElem?_reverse (by rw [hOld,hFresh]; omega)]
  rw [hOld,hFresh]
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  congr 1
  omega

theorem ofFn_gapBoundaryWord {α : Type*} (boundary path : List α) (left right : ℕ × ℕ)
    (hb : left.2 < right.2) (hbn : right.2 ≤ boundary.length)
    (hp : left.1 < right.1) (hpn : right.1 < path.length)
    (g : Fin ((right.2-left.2)+(right.1-left.1)) → α)
    (hold : ∀ i, ∀ hi : i.val ≤ right.2-left.2,
      g i = (boundary ++ boundary.take 1)[left.2+i.val]'(by
        rw [List.length_append,List.length_take]
        rw [Nat.min_eq_left (by omega : 1 ≤ boundary.length)]
        omega))
    (hfresh : ∀ i, ∀ _hi : right.2-left.2 < i.val,
      g i = path[right.1-(i.val-(right.2-left.2))]'(by have := i.isLt; omega)) :
    List.ofFn g = gapBoundaryWord boundary path left right := by
  apply List.ext_getElem
  · rw [List.length_ofFn,gapBoundaryWord_length_of_bounds boundary path left right hb hbn hp hpn]
  · intro i hi₁ hi₂
    rw [List.getElem_ofFn]
    by_cases hi : i ≤ right.2-left.2
    · exact (hold ⟨i,by simpa only [List.length_ofFn] using hi₁⟩ hi).trans
        (gapBoundaryWord_get_old boundary path left right hb hbn hp hpn i hi).symm
    · have hip : right.2-left.2 < i := by omega
      exact (hfresh ⟨i,by simpa only [List.length_ofFn] using hi₁⟩ hip).trans
        (gapBoundaryWord_get_fresh boundary path left right hb hbn hp hpn i hip (by
          simpa only [List.length_ofFn] using hi₁)).symm

end LinePackings.Census
