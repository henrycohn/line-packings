module

public import LinePackings.Census.Peeling

/-! # Membership in each literal branch of the bounded path recursion

Closing, an old boundary visit and a fresh name use the unchanged code.
The geometric producer must establish every branch condition itself.
-/

public section

namespace LinePackings.Census

theorem mem_extendPath_closed (bounds : Bounds) (cycle : ℕ) (boundary : List ℕ)
    (remaining : List (List ℕ)) (first : ℕ) (pairs : List (ℕ × ℕ))
    (fuel : ℕ) (state next target : RawState) (path : List ℕ) (positions : List (ℕ × ℕ))
    (last lastOld fresh : ℕ) (seen : List ℕ) (hLength : 3 ≤ path.length)
    (hEdge : addEdge bounds cycle pairs state last first = some next)
    (hFinish : finishFace bounds cycle next boundary remaining first path positions fresh = some target) :
    target ∈ extendPath bounds cycle boundary remaining first pairs fuel state path positions last lastOld fresh seen := by
  cases fuel with
  | zero =>
      rw [extendPath]
      simp only [hLength,ite_true,hEdge,Option.bind_some,hFinish,Option.toList_some,List.mem_singleton]
  | succ fuel =>
      rw [extendPath]
      simp only [List.mem_append]
      apply Or.inl
      apply Or.inl
      simp only [hLength,ite_true,hEdge,Option.bind_some,hFinish,Option.toList_some,List.mem_singleton]

theorem mem_extendPath_old_branch (bounds : Bounds) (cycle : ℕ) (boundary : List ℕ)
    (remaining : List (List ℕ)) (first : ℕ) (pairs : List (ℕ × ℕ))
    (fuel : ℕ) (state next target : RawState) (path : List ℕ) (positions : List (ℕ × ℕ))
    (last lastOld fresh index vertex : ℕ) (seen : List ℕ)
    (hIndex : index ∈ (List.range boundary.length).drop (lastOld+1))
    (hGet : boundary[index]? = some vertex)
    (hUnseen : seen.contains (quotient cycle vertex) = false)
    (hEdge : addEdge bounds cycle pairs state last vertex = some next)
    (hNext : target ∈ extendPath bounds cycle boundary remaining first pairs fuel next
      (path++[vertex]) (positions++[(path.length,index)]) vertex index fresh
      (seen++[quotient cycle vertex])) :
    target ∈ extendPath bounds cycle boundary remaining first pairs (fuel+1) state
      path positions last lastOld fresh seen := by
  rw [extendPath]
  simp only [List.mem_append]
  apply Or.inl
  apply Or.inr
  apply List.mem_flatMap.mpr
  refine ⟨index,hIndex,?_⟩
  simp only [hGet,hUnseen,Bool.false_eq_true,ite_false,hEdge,Option.toList_some,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact hNext

theorem mem_extendPath_fresh_branch (bounds : Bounds) (cycle : ℕ) (boundary : List ℕ)
    (remaining : List (List ℕ)) (first : ℕ) (pairs : List (ℕ × ℕ))
    (fuel : ℕ) (state next target : RawState) (path : List ℕ) (positions : List (ℕ × ℕ))
    (last lastOld fresh : ℕ) (seen : List ℕ) (hFresh : fresh < bounds.order+cycle)
    (hEdge : addEdge bounds cycle pairs state last fresh = some next)
    (hNext : target ∈ extendPath bounds cycle boundary remaining first pairs fuel next
      (path++[fresh]) positions fresh lastOld (fresh+1) (seen++[quotient cycle fresh])) :
    target ∈ extendPath bounds cycle boundary remaining first pairs (fuel+1) state
      path positions last lastOld fresh seen := by
  rw [extendPath]
  simp only [List.mem_append]
  apply Or.inr
  simp only [hFresh,ite_true,hEdge,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact hNext

end LinePackings.Census
