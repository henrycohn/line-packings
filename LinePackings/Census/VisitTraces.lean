module

public import LinePackings.Census.PathTraces
public import LinePackings.Census.VisitPrefixes

/-! # Ordered old visits determine a path accepted by extendPath

The visited-position prefix and last old index are literal list filters
and a left fold. Old visits and fresh first appearances establish the
step schedule required by PathTraces; no alternative recursion is used.
-/

public section

namespace LinePackings.Census

theorem mem_extendPath_of_visits (bounds : Bounds) (cycle : ℕ) (boundary : List ℕ)
    (remaining : List (List ℕ)) (first : ℕ) (pairs : List (ℕ × ℕ))
    (word : List ℕ) (states : ℕ → RawState) (visits : List (ℕ × ℕ))
    (fresh : ℕ → ℕ) (target : RawState)
    (hMin : 3 ≤ word.length) (hFace : word.length ≤ bounds.face)
    (hNodup : (word.map (quotient cycle)).Nodup)
    (hOrder : visits.Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2))
    (hFirst : visits.head? = some (1,1))
    (hVisitBound : ∀ p ∈ visits, p.1 < word.length → p.2 < boundary.length)
    (hLookup : ∀ p ∈ visits, ∀ hp : p.1 < word.length, boundary[p.2]? = some word[p.1])
    (hOldCounter : ∀ r, 2 ≤ r → r < word.length →
      (∃ p ∈ visits, p.1 = r) → fresh (r+1) = fresh r)
    (hNewCounter : ∀ r, ∀ _hr : 2 ≤ r, ∀ hlt : r < word.length,
      (∀ p ∈ visits, p.1 ≠ r) →
        word[r] = fresh r ∧ fresh r < bounds.order+cycle ∧ fresh (r+1) = fresh r+1)
    (hEdges : ∀ r, ∀ hr : 2 ≤ r, ∀ hlt : r < word.length,
      addEdge bounds cycle pairs (states (r-1)) (word[r-1]'(by omega)) word[r] = some (states r))
    (hClose : addEdge bounds cycle pairs (states (word.length-1))
      (word[word.length-1]'(by omega)) first = some (states word.length))
    (hFinish : finishFace bounds cycle (states word.length) boundary remaining first word
      (visits.filter (fun p => p.1 < word.length)) (fresh word.length) = some target) :
    target ∈ extendPath bounds cycle boundary remaining first pairs (bounds.face-2) (states 1)
      (word.take 2) [(1,1)] (word[1]'(by omega)) 1 (fresh 2)
      ((word.take 2).map (quotient cycle)) := by
  let positions (r : ℕ) := visits.filter (fun p => p.1 < r)
  let lastOld (r : ℕ) := (positions r).foldl (fun _ p => p.2) 1
  have hChoices (r : ℕ) (_hr : 2 ≤ r) (hlt : r < word.length) :
      (∃ index, lastOld r < index ∧ index < boundary.length ∧ boundary[index]? = some word[r] ∧
        positions (r+1) = positions r++[(r,index)] ∧ lastOld (r+1) = index ∧ fresh (r+1) = fresh r) ∨
      (word[r] = fresh r ∧ fresh r < bounds.order+cycle ∧
        positions (r+1) = positions r ∧ lastOld (r+1) = lastOld r ∧ fresh (r+1) = fresh r+1) := by
    by_cases hOld : ∃ p ∈ visits, p.1 = r
    · obtain ⟨⟨r0,index⟩,hp,hFirstEq⟩ := hOld
      have hr0 : r0 = r := hFirstEq
      subst r0
      have hStart : 1 < index := visit_second_lt_of_first_lt visits hOrder (1,1) (r,index)
        (List.mem_of_head? hFirst) hp (by dsimp only; omega)
      have hBefore : lastOld r < index := by
        apply fold_visit_index_lt (positions r) 1 index hStart
        intro p hpPos
        obtain ⟨hpMem,hpFirst⟩ := List.mem_filter.mp hpPos
        exact visit_second_lt_of_first_lt visits hOrder p (r,index) hpMem hp
          (of_decide_eq_true hpFirst)
      have hPos : positions (r+1) = positions r++[(r,index)] :=
        filter_visits_succ_of_mem visits hOrder (r,index) hp
      refine Or.inl ⟨index,hBefore,hVisitBound _ hp hlt,hLookup _ hp hlt,hPos,?_,
        hOldCounter r _hr hlt ⟨(r,index),hp,rfl⟩⟩
      change (positions (r+1)).foldl (fun _ p => p.2) 1 = index
      rw [hPos,List.foldl_append]
      rfl
    · have hAbsent : ∀ p ∈ visits, p.1 ≠ r := fun p hp hEq => hOld ⟨p,hp,hEq⟩
      have hPos : positions (r+1) = positions r := filter_visits_succ_of_absent visits r hAbsent
      obtain ⟨hName,hBound,hFresh⟩ := hNewCounter r _hr hlt hAbsent
      refine Or.inr ⟨hName,hBound,hPos,?_,hFresh⟩
      change (positions (r+1)).foldl (fun _ p => p.2) 1 = (positions r).foldl (fun _ p => p.2) 1
      rw [hPos]
  have hPos2 : positions 2 = [(1,1)] := filter_visits_initial visits hOrder hFirst
  have hOld2 : lastOld 2 = 1 := by
    change (positions 2).foldl (fun _ p => p.2) 1 = 1
    rw [hPos2]
    rfl
  have hMem := mem_extendPath_of_trace bounds cycle boundary remaining first pairs word states
    positions lastOld fresh target hMin hNodup hEdges hChoices hClose hFinish 2 (bounds.face-2)
    (by omega) (by omega) (Nat.sub_le_sub_right hFace 2)
  simpa only [hPos2,hOld2] using hMem

end LinePackings.Census
