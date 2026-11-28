module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.List.ChainOfFn
public import Mathlib.Data.List.FinRange
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # A genuine graph cycle from a closed injective-prefix vertex sequence

The supplied closing vertex is retained in the actual support list.
Endpoint transport gives a closed walk without changing its support,
length, or any getVert value, including the closing index.
-/

public section

namespace LinePackings

theorem finRotate_val_eq_mod {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val+1)%n := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    split_ifs with hi
    · subst i
      simp only [Fin.val_last,Nat.mod_self]
    · have hlt := Fin.val_lt_last hi
      exact (Nat.mod_eq_of_lt (by omega : i.val+1 < n+1)).symm

theorem closed_walk_getVert_finRotate {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (i : Fin p.length) :
    p.getVert (finRotate p.length i).val = p.getVert (i.val+1) := by
  rw [finRotate_val_eq_mod]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with h | h
  · rw [Nat.mod_eq_of_lt h]
  · change i.val+1 = p.length at h
    rw [h,Nat.mod_self]
    simp only [SimpleGraph.Walk.getVert_zero,SimpleGraph.Walk.getVert_length]

theorem exists_cycle_walk_of_closed_sequence {V : Type*} (G : SimpleGraph V)
    {n : ℕ} (hn : 3 ≤ n) (v : Fin (n+1) → V)
    (hclose : v (Fin.last n) = v 0)
    (hstep : ∀ i : Fin n, G.Adj (v i.castSucc) (v i.succ))
    (hinj : Function.Injective (fun i : Fin n => v i.castSucc)) :
    ∃ p : G.Walk (v 0) (v 0), p.IsCycle ∧ p.length = n ∧
      p.support = List.ofFn v ∧ ∀ i : Fin (n+1), p.getVert i.val = v i := by
  have hne : List.ofFn v ≠ [] := by
    intro h
    exact Nat.succ_ne_zero n (List.ofFn_eq_nil_iff.mp h)
  have hchain : (List.ofFn v).IsChain G.Adj := by
    apply List.isChain_ofFn.mpr
    intro i hi
    exact hstep ⟨i,Nat.lt_of_succ_lt_succ hi⟩
  have hfirst : (List.ofFn v).head hne = v 0 := List.head_ofFn hne
  have hlast : (List.ofFn v).getLast hne = v 0 := (List.getLast_ofFn_succ v).trans hclose
  let p : G.Walk (v 0) (v 0) := (SimpleGraph.Walk.ofSupport (List.ofFn v) hne hchain).copy hfirst hlast
  have hlength : p.length = n := by
    rw [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.length_ofSupport,List.length_ofFn,Nat.add_sub_cancel]
  have hsupport : p.support = List.ofFn v := by
    rw [SimpleGraph.Walk.support_copy,SimpleGraph.Walk.support_ofSupport]
  have hget (i : Fin (n+1)) : p.getVert i.val = v i := by
    have h := p.getVert_eq_support_getElem (n := i.val) (by rw [hlength]; exact Nat.le_of_lt_succ i.isLt)
    simpa only [hsupport,List.getElem_ofFn] using h
  have hnotnil : ¬p.Nil := by
    intro h
    have hzero := h.length_eq_zero
    rw [hlength] at hzero
    omega
  have hcycle : p.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
    refine ⟨?_,by simpa only [hlength] using hn⟩
    apply (SimpleGraph.Walk.isPath_def p.dropLast).mpr
    rw [SimpleGraph.Walk.support_dropLast hnotnil,hsupport,List.ofFn_succ_last,List.dropLast_concat]
    exact List.nodup_ofFn_ofInjective hinj
  exact ⟨p,hcycle,hlength,hsupport,hget⟩

end LinePackings
