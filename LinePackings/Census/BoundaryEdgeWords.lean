module

public import LinePackings.Census.OrderedPairs
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Rotate
import Lean.Elab.Tactic.Omega

/-! # Cyclic edge inventories of the boundary words -/

public section

namespace LinePackings.Census

private theorem zip_ofFn {α β : Type*} {n : ℕ} (a : Fin n → α) (b : Fin n → β) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun i => (a i,b i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ,List.zip_cons_cons,ih]

private theorem drop_one_append_take_one_ofFn {α : Type*} {n : ℕ} (v : Fin n → α) :
    (List.ofFn v).drop 1++(List.ofFn v).take 1 = List.ofFn (fun i => v (finRotate n i)) := by
  cases n with
  | zero => rfl
  | succ n =>
    calc
      (List.ofFn v).drop 1++(List.ofFn v).take 1 =
          List.ofFn (fun i : Fin n => v i.succ)++[v 0] := by
        rw [List.ofFn_succ]
        rfl
      _ = List.ofFn (fun i => v (finRotate (n+1) i)) := by
        rw [List.ofFn_succ',List.concat_eq_append]
        congr 1
        · apply congrArg List.ofFn
          funext i
          exact congrArg v (finRotate_of_lt i.isLt).symm
        · rw [finRotate_last]

theorem boundaryEdges_ofFn {n : ℕ} (v : Fin n → ℕ) :
    boundaryEdges (List.ofFn v) = List.ofFn (fun i => orderedPair (v i) (v (finRotate n i))) := by
  rw [boundaryEdges,drop_one_append_take_one_ofFn,zip_ofFn,List.map_ofFn]
  rfl

theorem mem_boundaryEdges_ofFn {n : ℕ} (v : Fin n → ℕ) (p : ℕ × ℕ) :
    p ∈ boundaryEdges (List.ofFn v) ↔ ∃ i, orderedPair (v i) (v (finRotate n i)) = p := by
  rw [boundaryEdges_ofFn,List.mem_ofFn]

theorem boundaryEdges_ofFn_map {α : Type*} {n : ℕ} (v : Fin n → α) (name : α → ℕ) :
    boundaryEdges ((List.ofFn v).map name) =
      List.ofFn (fun i => orderedPair (name (v i)) (name (v (finRotate n i)))) := by
  rw [List.map_ofFn,boundaryEdges_ofFn]
  rfl

theorem ofFn_finVal (n : ℕ) : List.ofFn (fun i : Fin n => i.val) = List.range n := by
  simpa only [List.length_range,List.getElem_range,Fin.val_cast] using (List.ofFn_getElem (xs := List.range n))

theorem boundaryEdges_range (n : ℕ) :
    boundaryEdges (List.range n) = (List.range n).map (fun i => orderedPair i ((i+1)%n)) := by
  cases n with
  | zero => rfl
  | succ n =>
    calc
      boundaryEdges (List.range (n+1)) =
          List.ofFn (fun i : Fin (n+1) => orderedPair i.val (finRotate (n+1) i).val) := by
        rw [← ofFn_finVal,boundaryEdges_ofFn]
      _ = (List.range (n+1)).map (fun i => orderedPair i ((i+1)%(n+1))) := by
        rw [← ofFn_finVal,List.map_ofFn]
        apply congrArg List.ofFn
        funext i
        dsimp only [Function.comp_def]
        congr 1
        by_cases h : i.val < n
        · rw [finRotate_of_lt h,Nat.mod_eq_of_lt (Nat.succ_lt_succ h)]
        · have hi : i = Fin.last n := Fin.ext (by change i.val = n; omega)
          subst i
          simp only [finRotate_last,Fin.val_zero,Fin.val_last,Nat.mod_self]

end LinePackings.Census
