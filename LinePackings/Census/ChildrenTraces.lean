module

public import LinePackings.Census.Peeling

/-! # The exact initialization of a nonempty bounded child expansion -/

public section

namespace LinePackings.Census

theorem take_two_eq_getElem {α : Type*} (xs : List α) (h : 2 ≤ xs.length) :
    xs.take 2 = [xs[0]'(by omega),xs[1]'(by omega)] := by
  rw [List.take_succ_eq_append_getElem (i := 1) (by omega),
    List.take_succ_eq_append_getElem (i := 0) (by omega),List.take_zero,List.nil_append]
  rfl

theorem children_eq_some_of_head (bounds : Bounds) (cycle : ℕ) (state : RawState)
    (first second : ℕ) (tail : List ℕ) (remaining : List (List ℕ))
    (hRegions : state.regions = (first::second::tail)::remaining) (hFace : 3 ≤ bounds.face) :
    children bounds cycle state = some (extendPath bounds cycle (first::second::tail) remaining first
      (boundaryEdges (first::second::tail)) (bounds.face-2) state [first,second] [(1,1)] second 1
      state.nextVertex [quotient cycle first,quotient cycle second]) := by
  have hNot : ¬ bounds.face < 3 := Nat.not_lt_of_ge hFace
  simp only [children,hRegions,hNot,ite_false]

end LinePackings.Census
