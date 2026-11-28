module

public import LinePackings.Geometry.FirstAppearanceLists

/-! # First-occurrence inventories under ordered append -/

public section

namespace LinePackings

theorem eraseDups_idempotent {α : Type*} [DecidableEq α] (xs : List α) :
    xs.eraseDups.eraseDups = xs.eraseDups :=
  eraseDups_eq_self_of_nodup _ (eraseDups_nodup xs)

theorem eraseDups_append_self {α : Type*} [DecidableEq α] (xs : List α) :
    (xs++xs).eraseDups = xs.eraseDups := by
  have hRemove : xs.removeAll xs = [] := by
    rw [List.removeAll,List.filter_eq_nil_iff]
    intro a ha
    have hContains : xs.contains a = true := List.contains_iff_mem.mpr ha
    simp only [hContains,Bool.not_true,Bool.false_eq_true,not_false_eq_true]
  rw [List.eraseDups_append,hRemove,List.eraseDups_nil,List.append_nil]

theorem eraseDups_append_action {α : Type*} [DecidableEq α] (xs ys : List α) :
    (xs.eraseDups++ys).eraseDups = (xs++ys).eraseDups := by
  have hRemove : ys.removeAll xs.eraseDups = ys.removeAll xs := by
    unfold List.removeAll
    congr 1
    funext a
    apply congrArg Bool.not
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,List.mem_eraseDups]
  rw [List.eraseDups_append,List.eraseDups_append,eraseDups_idempotent,hRemove]

end LinePackings
