module

public import LinePackings.Census.Peeling
public import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn

/-! # The literal corner count counts incident faces once

A projectively simple face contributes exactly one corner at a label it
contains. The correspondence with geometric faces is kept in list order,
including each finite prefix of a complete peeling history.
-/

public section

namespace LinePackings.Census

theorem corners_eq_countP (cycle : ℕ) (state : RawState)
    (hNodup : ∀ face ∈ state.faces, (face.map (quotient cycle)).Nodup) (v : ℕ) :
    corners cycle state v = state.faces.countP (fun face => (face.map (quotient cycle)).contains v) := by
  have hCount (faces : List (List ℕ))
      (h : ∀ face ∈ faces, (face.map (quotient cycle)).Nodup) :
      (faces.flatMap (fun face => face.map (quotient cycle))).count v =
        faces.countP (fun face => (face.map (quotient cycle)).contains v) := by
    induction faces with
    | nil => rfl
    | cons face faces ih =>
      have hHead := h face (List.mem_cons_self ..)
      have hTail : ∀ word ∈ faces, (word.map (quotient cycle)).Nodup :=
        fun word hw => h word (List.mem_cons_of_mem _ hw)
      rw [List.flatMap_cons,List.count_append,ih hTail,List.countP_cons]
      by_cases hv : v ∈ face.map (quotient cycle)
      · rw [List.count_eq_one_of_mem hHead hv]
        simp only [List.contains_iff_mem,hv,ite_true,Nat.add_comm]
      · rw [List.count_eq_zero_of_not_mem hv]
        simp only [List.contains_iff_mem,hv,ite_false,Nat.zero_add,Nat.add_zero]
  exact hCount state.faces hNodup

theorem corners_eq_countP_of_forall₂ {α : Type*} (cycle : ℕ) (state : RawState)
    (faces : List α) (v : ℕ) (incident : α → Bool)
    (hMatch : List.Forall₂ (fun word x => (word.map (quotient cycle)).Nodup ∧
      (word.map (quotient cycle)).contains v = incident x) state.faces faces) :
    corners cycle state v = faces.countP incident := by
  have hCount {words : List (List ℕ)} {xs : List α}
      (h : List.Forall₂ (fun word x => (word.map (quotient cycle)).Nodup ∧
        (word.map (quotient cycle)).contains v = incident x) words xs) :
      (words.flatMap (fun word => word.map (quotient cycle))).count v = xs.countP incident := by
    induction h with
    | nil => rfl
    | @cons word x words xs hHead hTail ih =>
      rw [List.flatMap_cons,List.count_append,ih,List.countP_cons]
      by_cases hv : v ∈ word.map (quotient cycle)
      · have hi : incident x = true := hHead.2.symm.trans (List.contains_iff_mem.mpr hv)
        rw [List.count_eq_one_of_mem hHead.1 hv,hi]
        simp only [ite_true,Nat.add_comm]
      · have hi : incident x = false := by
          apply Bool.eq_false_iff.mpr
          intro hi
          exact hv (List.contains_iff_mem.mp (hHead.2.trans hi))
        rw [List.count_eq_zero_of_not_mem hv,hi]
        simp only [Bool.false_eq_true,ite_false,Nat.zero_add,Nat.add_zero]
  exact hCount hMatch

theorem forall₂_take_of_face_steps {α β : Type*} {M : ℕ} (R : α → β → Prop)
    (words : Fin M → α) (done : Fin (M+1) → List β) (hZero : done 0 = [])
    (hStep : ∀ t : Fin M, ∃ x, done t.succ = done t.castSucc++[x] ∧ R (words t) x) :
    ∀ t : Fin (M+1), List.Forall₂ R ((List.ofFn words).take t.val) (done t) := by
  apply Fin.induction
  · rw [Fin.val_zero,List.take_zero,hZero]
    exact List.Forall₂.nil
  · intro t ih
    obtain ⟨x,hNext,hR⟩ := hStep t
    rw [Fin.val_succ,List.take_succ_eq_append_getElem (by simpa only [List.length_ofFn] using t.isLt),
      List.getElem_ofFn,hNext]
    exact List.rel_append ih (List.Forall₂.cons hR List.Forall₂.nil)

end LinePackings.Census
