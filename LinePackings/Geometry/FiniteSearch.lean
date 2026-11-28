module

public import Mathlib.Logic.Relation
import Mathlib.Data.List.Basic

/-!
# Complete finite search with explicit failure

The checker verifies every child of every nonterminal state. Running out of
depth, or failing to expand a nonterminal state, rejects the certificate.
Thus successful checking covers every reachable terminal state, without an
assumption that a chosen depth already bounds the search. Geometric coverage
of a particular transition system is a separate obligation.
-/

@[expose] public section

namespace LinePackings.FiniteSearch

variable {α : Type*}

/-- One transition of a search that stops at its terminal states. -/
def Step (terminal : α → Bool) (children : α → Option (List α)) (a b : α) : Prop :=
  terminal a = false ∧ ∃ next, children a = some next ∧ b ∈ next

/-- A bounded checker with no silently truncated or failed branch. -/
def checkTree (terminal : α → Bool) (children : α → Option (List α))
    (accept : α → Bool) : ℕ → α → Bool
  | 0, a => terminal a && accept a
  | depth + 1, a =>
      if terminal a then accept a
      else match children a with
        | none => false
        | some next => next.all (checkTree terminal children accept depth)

theorem eq_of_terminal_reachable {terminal : α → Bool}
    {children : α → Option (List α)} {a b : α}
    (ha : terminal a = true) (h : Relation.ReflTransGen (Step terminal children) a b) :
    a = b := by
  rcases h.cases_head with h | ⟨c, hc, _⟩
  · exact h
  · simp only [Step, ha, Bool.true_eq_false, false_and] at hc

/-- Success checks every reachable leaf, regardless of the length of its path. -/
theorem accept_of_checkTree {terminal : α → Bool}
    {children : α → Option (List α)} {accept : α → Bool}
    {depth : ℕ} {a b : α}
    (hcheck : checkTree terminal children accept depth a = true)
    (hpath : Relation.ReflTransGen (Step terminal children) a b)
    (hb : terminal b = true) : accept b = true := by
  induction depth generalizing a with
  | zero =>
      have h : terminal a = true ∧ accept a = true := by
        simpa only [checkTree, Bool.and_eq_true_iff] using hcheck
      obtain rfl := eq_of_terminal_reachable h.1 hpath
      exact h.2
  | succ depth ih =>
      cases ha : terminal a with
      | true =>
          obtain rfl := eq_of_terminal_reachable ha hpath
          simpa only [checkTree, ha, ite_true] using hcheck
      | false =>
          rcases hpath.cases_head with rfl | ⟨c, hc, hcb⟩
          · simp only [ha, Bool.false_eq_true] at hb
          · obtain ⟨_, next, hnext, hmem⟩ := hc
            have hall : next.all (checkTree terminal children accept depth) = true := by
              simpa only [checkTree, ha, Bool.false_eq_true, ite_false, hnext] using hcheck
            exact ih ((List.all_eq_true.mp hall) c hmem) hcb

/-- A Boolean leaf test may be replaced by any property it has been proved to imply. -/
theorem sound {terminal : α → Bool} {children : α → Option (List α)}
    {accept : α → Bool} {P : α → Prop}
    (haccept : ∀ a, accept a = true → P a) {depth : ℕ} {a b : α}
    (hcheck : checkTree terminal children accept depth a = true)
    (hpath : Relation.ReflTransGen (Step terminal children) a b)
    (hb : terminal b = true) : P b :=
  haccept b (accept_of_checkTree hcheck hpath hb)

end LinePackings.FiniteSearch
