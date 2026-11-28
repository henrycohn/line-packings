module

public import LinePackings.Geometry.FirstAppearanceLists
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fintype.Card

/-! # One permutation numbers labels by first appearance

The traversal is completed by the unused original labels in increasing
order. The resulting permutation is defined on every original label.
Every traversal prefix occupies exactly the first distinct-prefix slots;
a new next label receives the next unused slot.
-/

public section

namespace LinePackings

theorem exists_first_appearance_permutation {N : ℕ} (trace : List (Fin N)) :
    ∃ ν : Equiv.Perm (Fin N),
      (∀ a, (ν a).val = ((trace++List.finRange N).eraseDups).idxOf a) ∧
      (∀ (before after : List (Fin N)), trace = before++after → ∀ a,
        a ∈ before ↔ (ν a).val < before.eraseDups.length) ∧
      ∀ (before after : List (Fin N)) a, trace = before++a::after → a ∉ before →
        (ν a).val = before.eraseDups.length := by
  let entries := (trace++List.finRange N).eraseDups
  have hComplete (a : Fin N) : a ∈ entries :=
    List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_finRange a))
  let e : Fin entries.length ≃ Fin N :=
    List.Nodup.getEquivOfForallMemList entries (eraseDups_nodup _) hComplete
  have hLength : entries.length = N := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  let name (a : Fin N) : Fin N := Fin.cast hLength (e.symm a)
  have hNameInj : Function.Injective name := by
    intro a b hab
    apply e.symm.injective
    apply Fin.ext
    have hval : (name a).val = (name b).val := congrArg Fin.val hab
    exact hval
  have hNameSurj : Function.Surjective name := by
    intro b
    refine ⟨e (Fin.cast hLength.symm b),?_⟩
    apply Fin.ext
    change (e.symm (e (Fin.cast hLength.symm b))).val = b.val
    rw [e.symm_apply_apply]
    rfl
  let ν : Equiv.Perm (Fin N) := Equiv.ofBijective name ⟨hNameInj,hNameSurj⟩
  have hν (a : Fin N) : (ν a).val = entries.idxOf a := rfl
  refine ⟨ν,hν,?_,?_⟩
  · intro before after hTrace a
    rw [hν]
    change a ∈ before ↔ (((trace++List.finRange N).eraseDups).idxOf a) < before.eraseDups.length
    rw [hTrace,List.append_assoc]
    exact mem_prefix_iff_first_name_lt before (after++List.finRange N) a
  · intro before after a hTrace hNew
    rw [hν]
    change (((trace++List.finRange N).eraseDups).idxOf a) = before.eraseDups.length
    rw [hTrace,List.append_assoc,List.cons_append]
    exact idxOf_first_new_eraseDups before (after++List.finRange N) a hNew

theorem exists_first_appearance_permutation_with_initial {N k : ℕ}
    (first : Fin k → Fin N) (hfirst : Function.Injective first) (trace : List (Fin N)) :
    ∃ ν : Equiv.Perm (Fin N),
      (∀ a, (ν a).val = ((List.ofFn first++trace++List.finRange N).eraseDups).idxOf a) ∧
      (∀ i, (ν (first i)).val = i.val) ∧
      (∀ (before after : List (Fin N)), trace = before++after → ∀ a,
        a ∈ List.ofFn first++before ↔ (ν a).val < (List.ofFn first++before).eraseDups.length) ∧
      ∀ (before after : List (Fin N)) a, trace = before++a::after → a ∉ List.ofFn first++before →
        (ν a).val = (List.ofFn first++before).eraseDups.length := by
  let boundary := List.ofFn first
  obtain ⟨ν,hν,hPrefix,hNew⟩ := exists_first_appearance_permutation (boundary++trace)
  have hBoundary : boundary.Nodup := List.nodup_ofFn.mpr hfirst
  have hBoundaryErase : boundary.eraseDups = boundary := eraseDups_eq_self_of_nodup _ hBoundary
  have hBoundaryPrefix : boundary <+: (boundary++trace++List.finRange N).eraseDups := by
    rw [List.append_assoc,List.eraseDups_append,hBoundaryErase]
    exact List.prefix_append _ _
  refine ⟨ν,hν,?_,?_,?_⟩
  · intro i
    have hmem : first i ∈ boundary := List.mem_ofFn.mpr ⟨i,rfl⟩
    have hIndex : boundary.idxOf (first i) = i.val := by
      have h := hBoundary.idxOf_getElem i.val (by rw [List.length_ofFn]; exact i.isLt)
      simpa only [boundary,List.getElem_ofFn] using h
    exact (hν _).trans ((hBoundaryPrefix.idxOf_eq_of_mem hmem).symm.trans hIndex)
  · intro before after hTrace a
    have hSplit : boundary++trace = (boundary++before)++after := by rw [hTrace,List.append_assoc]
    exact hPrefix (boundary++before) after hSplit a
  · intro before after a hTrace hFresh
    have hSplit : boundary++trace = (boundary++before)++a::after := by rw [hTrace,List.append_assoc]
    exact hNew (boundary++before) after a hSplit hFresh

end LinePackings
