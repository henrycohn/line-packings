module

public import LinePackings.Census.DirectedBoundaryEdges
public import LinePackings.Census.GapWordIntervals

/-! # Directed edges of the literal old interval and reversed face path

The gap word follows its old boundary interval forward and its
internal face path backward, including both junctions and the closing edge.
-/

public section

namespace LinePackings.Census

theorem gapBoundaryWord_mod_get_old {α : Type*} (boundary path : List α)
    (left right : ℕ × ℕ) (hb : left.2 < right.2) (hbn : right.2 ≤ boundary.length)
    (hp : left.1 < right.1) (hpn : right.1 < path.length)
    (i : ℕ) (hi : i ≤ right.2-left.2) :
    (gapBoundaryWord boundary path left right)[i%((right.2-left.2)+(right.1-left.1))]'(by
      rw [gapBoundaryWord_length_of_bounds boundary path left right hb hbn hp hpn]
      apply Nat.mod_lt
      omega) =
      (boundary++boundary.take 1)[left.2+i]'(by
        rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]
        omega) := by
  have him : i < (right.2-left.2)+(right.1-left.1) := by omega
  simpa only [Nat.mod_eq_of_lt him] using
    gapBoundaryWord_get_old boundary path left right hb hbn hp hpn i hi

theorem gapBoundaryWord_mod_get_path {α : Type*} (boundary path : List α)
    (left right : ℕ × ℕ) (hb : left.2 < right.2) (hbn : right.2 ≤ boundary.length)
    (hp : left.1 < right.1) (hpn : right.1 < path.length)
    (hLeft : (boundary++boundary.take 1)[left.2]'(by
      rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]
      omega) = path[left.1]'(by omega))
    (hRight : (boundary++boundary.take 1)[right.2]'(by
      rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]
      omega) = path[right.1])
    (i : ℕ) (hi : right.2-left.2 ≤ i) (him : i ≤ (right.2-left.2)+(right.1-left.1)) :
    (gapBoundaryWord boundary path left right)[i%((right.2-left.2)+(right.1-left.1))]'(by
      rw [gapBoundaryWord_length_of_bounds boundary path left right hb hbn hp hpn]
      apply Nat.mod_lt
      omega) = path[right.1-(i-(right.2-left.2))]'(by omega) := by
  by_cases hEnd : i = (right.2-left.2)+(right.1-left.1)
  · subst i
    have hIndex : right.1-(((right.2-left.2)+(right.1-left.1))-(right.2-left.2)) = left.1 := by omega
    have hZero := gapBoundaryWord_get_old boundary path left right hb hbn hp hpn 0 (by omega)
    have hZero' : (gapBoundaryWord boundary path left right)[0]'(by
        rw [gapBoundaryWord_length_of_bounds boundary path left right hb hbn hp hpn]; omega) =
        (boundary++boundary.take 1)[left.2]'(by
          rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]; omega) := by
      simpa only [Nat.add_zero] using hZero
    simpa only [Nat.mod_self,hIndex] using hZero'.trans hLeft
  · have hlt : i < (right.2-left.2)+(right.1-left.1) := by omega
    by_cases hStart : i = right.2-left.2
    · subst i
      have hIndex : left.2+(right.2-left.2) = right.2 := by omega
      have hOld := gapBoundaryWord_get_old boundary path left right hb hbn hp hpn (right.2-left.2) le_rfl
      have hOld' : (gapBoundaryWord boundary path left right)[right.2-left.2]'(by
          rw [gapBoundaryWord_length_of_bounds boundary path left right hb hbn hp hpn]; omega) =
          (boundary++boundary.take 1)[right.2]'(by
            rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]; omega) := by
        simpa only [hIndex] using hOld
      simpa only [Nat.mod_eq_of_lt hlt,Nat.sub_self,Nat.sub_zero] using hOld'.trans hRight
    · simpa only [Nat.mod_eq_of_lt hlt] using
        gapBoundaryWord_get_fresh boundary path left right hb hbn hp hpn i (by omega) hlt

theorem mem_directedBoundaryEdges_gapBoundaryWord_iff {α : Type*} (boundary path : List α)
    (left right : ℕ × ℕ) (hb : left.2 < right.2) (hbn : right.2 ≤ boundary.length)
    (hp : left.1 < right.1) (hpn : right.1 < path.length)
    (hLeft : (boundary++boundary.take 1)[left.2]'(by
      rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]
      omega) = path[left.1]'(by omega))
    (hRight : (boundary++boundary.take 1)[right.2]'(by
      rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]
      omega) = path[right.1])
    (a b : α) :
    (a,b) ∈ directedBoundaryEdges (gapBoundaryWord boundary path left right) ↔
      (∃ r : ℕ, ∃ hr : left.2 ≤ r ∧ r < right.2,
        (boundary++boundary.take 1)[r]'(by
          rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]; omega) = a ∧
        (boundary++boundary.take 1)[r+1]'(by
          rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]; omega) = b) ∨
      (∃ r : ℕ, ∃ hr : left.1 ≤ r ∧ r < right.1,
        path[r+1]'(by omega) = a ∧ path[r]'(by omega) = b) := by
  let nb := right.2-left.2
  let np := right.1-left.1
  let m := nb+np
  let gap := gapBoundaryWord boundary path left right
  let old := boundary++boundary.take 1
  have hLen : gap.length = m := gapBoundaryWord_length_of_bounds boundary path left right hb hbn hp hpn
  have hOldLen : old.length = boundary.length+1 := by
    rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]
  have hm : 0 < m := by dsimp only [m,nb,np]; omega
  have hGetOld (i : ℕ) (hi : i ≤ nb) : gap[i%m]'(by rw [hLen]; exact Nat.mod_lt _ hm) =
      old[left.2+i]'(by rw [hOldLen]; dsimp only [nb] at hi; omega) :=
    gapBoundaryWord_mod_get_old boundary path left right hb hbn hp hpn i hi
  have hGetPath (i : ℕ) (hi : nb ≤ i) (him : i ≤ m) :
      gap[i%m]'(by rw [hLen]; exact Nat.mod_lt _ hm) = path[right.1-(i-nb)]'(by
        dsimp only [nb] at hi ⊢; omega) :=
    gapBoundaryWord_mod_get_path boundary path left right hb hbn hp hpn hLeft hRight i hi him
  constructor
  · intro h
    obtain ⟨i,hi,hga,hgb⟩ := (mem_directedBoundaryEdges_iff_getElem gap a b).mp h
    have him : i < m := hLen ▸ hi
    have hga' : gap[i%m]'(by rw [hLen]; exact Nat.mod_lt _ hm) = a := by
      simpa only [Nat.mod_eq_of_lt him] using hga
    have hgb' : gap[(i+1)%m]'(by rw [hLen]; exact Nat.mod_lt _ hm) = b := by
      simpa only [hLen] using hgb
    by_cases hOld : i < nb
    · refine Or.inl ⟨left.2+i,⟨by omega,by dsimp only [nb] at hOld; omega⟩,?_,?_⟩
      · exact (hGetOld i (by omega)).symm.trans hga'
      · simpa only [Nat.add_assoc] using (hGetOld (i+1) (by omega)).symm.trans hgb'
    · let r := right.1-(i-nb)-1
      have hr : left.1 ≤ r ∧ r < right.1 := by dsimp only [r,m,nb,np] at *; omega
      have hFirst : right.1-(i-nb) = r+1 := by dsimp only [r,m,nb,np] at *; omega
      have hNext : right.1-((i+1)-nb) = r := by dsimp only [r,m,nb,np] at *; omega
      refine Or.inr ⟨r,hr,?_,?_⟩
      · simpa only [hFirst] using (hGetPath i (by omega) (by omega)).symm.trans hga'
      · simpa only [hNext] using (hGetPath (i+1) (by omega) (by omega)).symm.trans hgb'
  · rintro (⟨r,hr,ha,hb'⟩ | ⟨r,hr,ha,hb'⟩)
    · let i := r-left.2
      have him : i < m := by dsimp only [i,m,nb,np]; omega
      have hOld : i+1 ≤ nb := by dsimp only [i,nb]; omega
      have hFirst : left.2+i = r := by dsimp only [i]; omega
      have hNext : left.2+(i+1) = r+1 := by dsimp only [i]; omega
      have hga : gap[i%m]'(by rw [hLen]; exact Nat.mod_lt _ hm) = a :=
        (hGetOld i (by omega)).trans (by simpa only [hFirst] using ha)
      have hgb : gap[(i+1)%m]'(by rw [hLen]; exact Nat.mod_lt _ hm) = b :=
        (hGetOld (i+1) hOld).trans (by simpa only [hNext] using hb')
      apply (mem_directedBoundaryEdges_iff_getElem gap a b).mpr
      refine ⟨i,hLen.symm ▸ him,?_,?_⟩
      · simpa only [Nat.mod_eq_of_lt him] using hga
      · simpa only [hLen] using hgb
    · let i := nb+(right.1-r-1)
      have him : i < m := by dsimp only [i,m,nb,np]; omega
      have hOld : nb ≤ i := by dsimp only [i]; omega
      have hFirst : right.1-(i-nb) = r+1 := by dsimp only [i,nb]; omega
      have hNext : right.1-((i+1)-nb) = r := by dsimp only [i,nb]; omega
      have hga : gap[i%m]'(by rw [hLen]; exact Nat.mod_lt _ hm) = a :=
        (hGetPath i hOld (by omega)).trans (by simpa only [hFirst] using ha)
      have hgb : gap[(i+1)%m]'(by rw [hLen]; exact Nat.mod_lt _ hm) = b :=
        (hGetPath (i+1) (by omega) (by omega)).trans (by simpa only [hNext] using hb')
      apply (mem_directedBoundaryEdges_iff_getElem gap a b).mpr
      refine ⟨i,hLen.symm ▸ him,?_,?_⟩
      · simpa only [Nat.mod_eq_of_lt him] using hga
      · simpa only [hLen] using hgb

theorem directedBoundaryEdges_gapBoundaryWord_subset {α : Type*} (boundary face : List α)
    (left right : ℕ × ℕ) (hb : left.2 < right.2) (hbn : right.2 ≤ boundary.length)
    (hp : left.1 < right.1) (hfn : right.1 ≤ face.length)
    (hLeft : (boundary++boundary.take 1)[left.2]'(by
      rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]; omega) =
      (face++face.take 1)[left.1]'(by
        rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ face.length)]; omega))
    (hRight : (boundary++boundary.take 1)[right.2]'(by
      rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]; omega) =
      (face++face.take 1)[right.1]'(by
        rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ face.length)]; omega))
    (a b : α) (h : (a,b) ∈ directedBoundaryEdges
      (gapBoundaryWord boundary (face++face.take 1) left right)) :
    (a,b) ∈ directedBoundaryEdges boundary ∨ (b,a) ∈ directedBoundaryEdges face := by
  have hpn : right.1 < (face++face.take 1).length := by
    rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ face.length)]
    omega
  rcases (mem_directedBoundaryEdges_gapBoundaryWord_iff boundary (face++face.take 1)
    left right hb hbn hp hpn hLeft hRight a b).mp h with ⟨r,hr,ha,hb'⟩ | ⟨r,hr,ha,hb'⟩
  · have hPair := closed_pair_mem_directedBoundaryEdges boundary (by omega) r (by omega)
    exact Or.inl (by simpa only [ha,hb'] using hPair)
  · have hPair := closed_pair_mem_directedBoundaryEdges face (by omega) r (by omega)
    exact Or.inr (by simpa only [ha,hb'] using hPair)

private theorem pairwise_of_mem_zip_drop {α : Type*} {R : α → α → Prop}
    {xs : List α} (h : xs.Pairwise R) : ∀ a b, (a,b) ∈ xs.zip (xs.drop 1) → R a b := by
  induction h with
  | nil => intro a b h; exact False.elim (List.not_mem_nil h)
  | @cons x xs hHead _hTail ih =>
    cases xs with
    | nil => intro a b h; exact False.elim (List.not_mem_nil h)
    | cons y ys =>
      intro a b h
      change (a,b) ∈ (x,y)::((y::ys).zip ys) at h
      rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact hHead _ (List.mem_cons_self ..)
      · exact ih a b h

theorem directedBoundaryEdges_gapBoundaryWords_subset {α : Type*} (boundary face : List α)
    (hb : 0 < boundary.length) (hf : 0 < face.length) (positions : List (ℕ × ℕ))
    (hOrder : positions.Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2))
    (hBounds : ∀ p ∈ positions, p.1 ≤ face.length ∧ p.2 ≤ boundary.length)
    (hMatch : ∀ p, ∀ hp : p ∈ positions,
      (boundary++boundary.take 1)[p.2]'(by
        have := (hBounds p hp).2
        rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ boundary.length)]; omega) =
      (face++face.take 1)[p.1]'(by
        have := (hBounds p hp).1
        rw [List.length_append,List.length_take,Nat.min_eq_left (by omega : 1 ≤ face.length)]; omega))
    (a b : α) (h : (a,b) ∈ (gapBoundaryWords boundary (face++face.take 1) positions).flatMap directedBoundaryEdges) :
    (a,b) ∈ directedBoundaryEdges boundary ∨ (b,a) ∈ directedBoundaryEdges face := by
  obtain ⟨word,hWord,hEdge⟩ := List.mem_flatMap.mp h
  obtain ⟨hWord,_hLength⟩ := List.mem_filter.mp hWord
  obtain ⟨⟨left,right⟩,hPair,hWord⟩ := List.mem_map.mp hWord
  dsimp only at hWord
  subst word
  have hLeftMem := (List.of_mem_zip hPair).1
  have hRightMem := List.mem_of_mem_drop (List.of_mem_zip hPair).2
  have hOrderPair := pairwise_of_mem_zip_drop hOrder left right hPair
  exact directedBoundaryEdges_gapBoundaryWord_subset boundary face left right hOrderPair.2
    (hBounds right hRightMem).2 hOrderPair.1 (hBounds right hRightMem).1
    (hMatch left hLeftMem) (hMatch right hRightMem) a b hEdge

end LinePackings.Census
