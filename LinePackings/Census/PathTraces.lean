module

public import LinePackings.Census.PathBranches
public import LinePackings.Geometry.OrderedTraversalPrefixes
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range

/-! # A complete scheduled face path belongs to the bounded recursion

With r path vertices the state has consumed r-1 edges. Every scheduled
old or fresh step is one literal branch, and closing uses the last edge.
The schedule records the successive visits of the face path.
-/

public section

namespace LinePackings.Census

theorem mem_dropped_range_of_lt {n previous index : ℕ}
    (hBefore : previous < index) (hBound : index < n) :
    index ∈ (List.range n).drop (previous+1) := by
  apply List.mem_iff_getElem.mpr
  refine ⟨index-(previous+1),?_,?_⟩
  · simp only [List.length_drop,List.length_range]
    omega
  · rw [List.getElem_drop,List.getElem_range]
    omega

theorem mem_extendPath_of_trace (bounds : Bounds) (cycle : ℕ) (boundary : List ℕ)
    (remaining : List (List ℕ)) (first : ℕ) (pairs : List (ℕ × ℕ))
    (word : List ℕ) (states : ℕ → RawState) (positions : ℕ → List (ℕ × ℕ))
    (lastOld fresh : ℕ → ℕ) (target : RawState)
    (hMin : 3 ≤ word.length) (hNodup : (word.map (quotient cycle)).Nodup)
    (hEdges : ∀ r, ∀ hr : 2 ≤ r, ∀ hlt : r < word.length,
      addEdge bounds cycle pairs (states (r-1)) (word[r-1]'(by omega)) word[r] = some (states r))
    (hChoices : ∀ r, ∀ _hr : 2 ≤ r, ∀ hlt : r < word.length,
      (∃ index, lastOld r < index ∧ index < boundary.length ∧ boundary[index]? = some word[r] ∧
        positions (r+1) = positions r++[(r,index)] ∧ lastOld (r+1) = index ∧ fresh (r+1) = fresh r) ∨
      (word[r] = fresh r ∧ fresh r < bounds.order+cycle ∧
        positions (r+1) = positions r ∧ lastOld (r+1) = lastOld r ∧ fresh (r+1) = fresh r+1))
    (hClose : addEdge bounds cycle pairs (states (word.length-1))
      (word[word.length-1]'(by omega)) first = some (states word.length))
    (hFinish : finishFace bounds cycle (states word.length) boundary remaining first word
      (positions word.length) (fresh word.length) = some target)
    (r fuel : ℕ) (hr : 2 ≤ r) (hEnd : r ≤ word.length) (hFuel : word.length-r ≤ fuel) :
    target ∈ extendPath bounds cycle boundary remaining first pairs fuel (states (r-1))
      (word.take r) (positions r) (word[r-1]'(by omega)) (lastOld r) (fresh r)
      ((word.take r).map (quotient cycle)) := by
  have hClosed (fuel : ℕ) : target ∈ extendPath bounds cycle boundary remaining first pairs fuel
      (states (word.length-1)) (word.take word.length) (positions word.length)
      (word[word.length-1]'(by omega)) (lastOld word.length) (fresh word.length)
      ((word.take word.length).map (quotient cycle)) := by
    simpa only [List.take_length] using mem_extendPath_closed bounds cycle boundary remaining first pairs
      fuel (states (word.length-1)) (states word.length) target word (positions word.length)
      (word[word.length-1]'(by omega)) (lastOld word.length) (fresh word.length)
      (word.map (quotient cycle)) hMin hClose hFinish
  induction fuel generalizing r with
  | zero =>
    have hEq : r = word.length := by omega
    subst r
    exact hClosed 0
  | succ fuel ih =>
    by_cases hEq : r = word.length
    · subst r
      exact hClosed (fuel+1)
    · have hlt : r < word.length := by omega
      have hNext := ih (r+1) (by omega) (by omega) (by omega) hClosed
      have hTake : word.take (r+1) = word.take r++[word[r]] := List.take_succ_eq_append_getElem hlt
      rcases hChoices r hr hlt with ⟨index,hBefore,hBound,hGet,hPos,hOld,hFresh⟩ | ⟨hName,hBound,hPos,hOld,hFresh⟩
      · apply mem_extendPath_old_branch bounds cycle boundary remaining first pairs fuel
          (states (r-1)) (states r) target (word.take r) (positions r)
          (word[r-1]'(by omega)) (lastOld r) (fresh r) index word[r]
          ((word.take r).map (quotient cycle)) (mem_dropped_range_of_lt hBefore hBound) hGet
        · apply Bool.eq_false_iff.mpr
          intro hSeen
          exact projected_entry_not_mem_prefix (quotient cycle) word hNodup r hlt
            (List.contains_iff_mem.mp hSeen)
        · exact hEdges r hr hlt
        · simpa only [Nat.add_sub_cancel,hTake,List.map_append,List.map_singleton,hPos,hOld,hFresh,
            List.length_take,Nat.min_eq_left hEnd] using hNext
      · apply mem_extendPath_fresh_branch bounds cycle boundary remaining first pairs fuel
          (states (r-1)) (states r) target (word.take r) (positions r)
          (word[r-1]'(by omega)) (lastOld r) (fresh r) ((word.take r).map (quotient cycle)) hBound
        · simpa only [← hName] using hEdges r hr hlt
        · simpa only [Nat.add_sub_cancel,hTake,List.map_append,List.map_singleton,hPos,hOld,hFresh,
            ← hName] using hNext

end LinePackings.Census
