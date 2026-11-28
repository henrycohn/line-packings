module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn

/-! # The source's shifted old visits, with their explicit closing pair

Visit zero is omitted, while the snoc value supplies the closing visit.
All regular positive-index visits occur, and every entry is of one of
these two literal forms. No scheduling validity is built into a type.
-/

public section

namespace LinePackings.Census

theorem shifted_visit_mem_of_pos {q : ℕ} (s v : Fin q → ℕ) (faceLength boundaryLength : ℕ)
    (i : Fin q) (hi : 0 < i.val) :
    (s i,v i) ∈ List.ofFn (fun j : Fin q =>
      ((Fin.snoc s faceLength : Fin (q+1) → ℕ) j.succ,
       (Fin.snoc v boundaryLength : Fin (q+1) → ℕ) j.succ)) := by
  let j : Fin q := ⟨i.val-1,by omega⟩
  have hIndex : j.succ = i.castSucc := Fin.ext (by dsimp only [j,Fin.val_succ,Fin.val_castSucc]; omega)
  apply List.mem_ofFn.mpr
  refine ⟨j,?_⟩
  rw [hIndex,Fin.snoc_castSucc,Fin.snoc_castSucc]

theorem mem_shifted_visits_cases {q : ℕ} (s v : Fin q → ℕ) (faceLength boundaryLength : ℕ)
    (p : ℕ × ℕ)
    (hp : p ∈ List.ofFn (fun j : Fin q =>
      ((Fin.snoc s faceLength : Fin (q+1) → ℕ) j.succ,
       (Fin.snoc v boundaryLength : Fin (q+1) → ℕ) j.succ))) :
    (∃ i : Fin q, 0 < i.val ∧ (s i,v i) = p) ∨ (faceLength,boundaryLength) = p := by
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hp
  by_cases hlt : j.val+1 < q
  · let i : Fin q := ⟨j.val+1,hlt⟩
    have hIndex : j.succ = i.castSucc := Fin.ext rfl
    rw [hIndex,Fin.snoc_castSucc,Fin.snoc_castSucc] at hj
    exact Or.inl ⟨i,by dsimp only [i]; omega,hj⟩
  · have hIndex : j.succ = Fin.last q := Fin.ext (by dsimp only [Fin.val_succ,Fin.val_last]; omega)
    rw [hIndex,Fin.snoc_last,Fin.snoc_last] at hj
    exact Or.inr hj

theorem shifted_visits_ordered {q : ℕ} (s v : Fin q → ℕ) (faceLength boundaryLength : ℕ)
    (hFace : StrictMono (Fin.snoc s faceLength : Fin (q+1) → ℕ))
    (hBoundary : StrictMono (Fin.snoc v boundaryLength : Fin (q+1) → ℕ)) :
    (List.ofFn (fun j : Fin q =>
      ((Fin.snoc s faceLength : Fin (q+1) → ℕ) j.succ,
       (Fin.snoc v boundaryLength : Fin (q+1) → ℕ) j.succ))).Pairwise
        (fun p q => p.1 < q.1 ∧ p.2 < q.2) := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  exact ⟨hFace (Nat.succ_lt_succ hij),hBoundary (Nat.succ_lt_succ hij)⟩

theorem shifted_visits_head {q : ℕ} (hq : 2 ≤ q) (s v : Fin q → ℕ) (faceLength boundaryLength : ℕ)
    (hFace : s ⟨1,by omega⟩ = 1) (hBoundary : v ⟨1,by omega⟩ = 1) :
    (List.ofFn (fun j : Fin q =>
      ((Fin.snoc s faceLength : Fin (q+1) → ℕ) j.succ,
       (Fin.snoc v boundaryLength : Fin (q+1) → ℕ) j.succ))).head? = some (1,1) := by
  rw [List.head?_eq_getElem?,List.getElem?_ofFn,dite_eq_left (by omega : 0 < q)]
  have hIndex : (⟨0,by omega⟩ : Fin q).succ = (⟨1,by omega⟩ : Fin q).castSucc := Fin.ext rfl
  rw [hIndex,Fin.snoc_castSucc,Fin.snoc_castSucc,hFace,hBoundary]

end LinePackings.Census
