module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Induction

/-! # Literal first-appearance order and its next unused index

The standard eraseDups operation keeps FIRST occurrences. Every processed
prefix gives a prefix of the final enumeration, and a genuinely new next
entry has index equal to the number of distinct earlier entries.
-/

public section

namespace LinePackings

theorem eraseDups_append_singleton {α : Type*} [DecidableEq α] (xs : List α) (a : α) :
    (xs++[a]).eraseDups = if a ∈ xs then xs.eraseDups else xs.eraseDups++[a] := by
  by_cases h : a ∈ xs <;> simp [List.eraseDups_append,List.removeAll,List.eraseDups_cons,h]

theorem eraseDups_nodup {α : Type*} [DecidableEq α] (xs : List α) : xs.eraseDups.Nodup := by
  induction xs using List.reverseRecOn with
  | nil => exact List.nodup_nil
  | append_singleton xs a ih =>
    rw [eraseDups_append_singleton]
    by_cases h : a ∈ xs
    · rw [ite_eq_left h]
      exact ih
    · rw [ite_eq_right h]
      simpa only [List.concat_eq_append] using
        (List.Nodup.concat (fun ha => h (List.mem_eraseDups.mp ha)) ih)

theorem eraseDups_eq_self_of_nodup {α : Type*} [DecidableEq α] (xs : List α) (hxs : xs.Nodup) :
    xs.eraseDups = xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih =>
    obtain ⟨hnd,_hndLast,hcross⟩ := List.nodup_append.mp hxs
    have hnot : a ∉ xs := fun ha => hcross a ha a (List.mem_singleton_self _) rfl
    rw [eraseDups_append_singleton,ite_eq_right hnot,ih hnd]

theorem eraseDups_prefix {α : Type*} [DecidableEq α] (xs ys : List α) :
    xs.eraseDups <+: (xs++ys).eraseDups := by
  rw [List.eraseDups_append]
  exact List.prefix_append _ _

theorem idxOf_first_new_eraseDups {α : Type*} [DecidableEq α]
    (before after : List α) (a : α) (hnew : a ∉ before) :
    ((before++a::after).eraseDups).idxOf a = before.eraseDups.length := by
  have hnot : a ∉ before.eraseDups := fun h => hnew (List.mem_eraseDups.mp h)
  have hContains : before.contains a = false := by
    cases h : before.contains a with
    | false => rfl
    | true => exact False.elim (hnew (List.contains_iff_mem.mp h))
  rw [List.eraseDups_append,List.cons_removeAll,ite_eq_left hContains,List.eraseDups_cons,
    List.idxOf_append_of_notMem hnot,List.idxOf_cons_self,Nat.add_zero]

theorem mem_prefix_iff_first_name_lt {α : Type*} [DecidableEq α]
    (before after : List α) (a : α) :
    a ∈ before ↔ ((before++after).eraseDups).idxOf a < before.eraseDups.length := by
  simpa only [List.mem_eraseDups] using (eraseDups_prefix before after).mem_iff_idxOf_lt_length a

end LinePackings
