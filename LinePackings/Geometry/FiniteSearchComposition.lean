module

public import LinePackings.Geometry.FiniteSearch

/-! # Composing checked subtrees at a computed frontier -/

public section

namespace LinePackings.FiniteSearch

theorem checkTree_succ_iff_of_children {α : Type*} {terminal : α → Bool}
    {children : α → Option (List α)} {accept : α → Bool} {depth : Nat} {root : α}
    {next : List α} (hroot : terminal root = false) (hexpand : children root = some next) :
    checkTree terminal children accept (depth+1) root = true ↔
      ∀ child ∈ next, checkTree terminal children accept depth child = true := by
  simp only [checkTree, hroot, Bool.false_eq_true, ite_false, hexpand, List.all_eq_true]

/-- Stop a checked traversal at a finite frontier of already covered states.
All intervening expansions still use the original children. -/
theorem terminal_property_of_cut_check {α : Type*} {terminal cut : α → Bool}
    {children : α → Option (List α)} {P : α → Prop} {depth : Nat} {a b : α}
    (hcheck : checkTree (fun s => terminal s || cut s) children cut depth a = true)
    (hcut : ∀ s, cut s = true → ∀ t, Relation.ReflTransGen (Step terminal children) s t →
      terminal t = true → P t)
    (hpath : Relation.ReflTransGen (Step terminal children) a b) (hb : terminal b = true) : P b := by
  induction depth generalizing a with
  | zero =>
    have ha : cut a = true := (Bool.and_eq_true_iff.mp hcheck).2
    exact hcut a ha b hpath hb
  | succ depth ih =>
    cases hc : cut a with
    | true => exact hcut a hc b hpath hb
    | false =>
      cases ha : terminal a with
      | true => simp only [checkTree,ha,Bool.true_or,ite_true,hc,Bool.false_eq_true] at hcheck
      | false =>
        rcases hpath.cases_head with rfl | ⟨child,hstep,htail⟩
        · simp only [ha,Bool.false_eq_true] at hb
        · obtain ⟨_,next,hnext,hmem⟩ := hstep
          have hall : next.all (checkTree (fun s => terminal s || cut s) children cut depth) = true := by
            simpa only [checkTree,ha,hc,Bool.false_or,Bool.false_eq_true,ite_false,hnext] using hcheck
          exact ih ((List.all_eq_true.mp hall) child hmem) htail

end LinePackings.FiniteSearch
