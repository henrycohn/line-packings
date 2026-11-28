module

public import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Omega

/-! # A finite labelled path from a strictly decreasing natural rank

Every transition retains both of its supplied labels and its full relation.
The initial state is fixed and the final state satisfies the terminal
condition. The path length is at most the initial rank.
-/

public section

namespace LinePackings

theorem exists_finite_descending_path {α β γ : Type*} (rank : α → ℕ)
    (valid terminal : α → Prop) (R : α → α → β → γ → Prop)
    (hnext : ∀ q, valid q → terminal q ∨
      ∃ d g a, valid d ∧ rank d < rank q ∧ R q d g a)
    (q : α) (hq : valid q) :
    ∃ k, k ≤ rank q ∧
    ∃ D : Fin (k+1) → α, ∃ G : Fin k → β, ∃ A : Fin k → γ,
      D 0 = q ∧ terminal (D (Fin.last k)) ∧ (∀ i, valid (D i)) ∧
      ∀ i, R (D i.castSucc) (D i.succ) (G i) (A i) ∧
        rank (D i.succ) < rank (D i.castSucc) := by
  generalize heq : rank q = m
  induction m using Nat.strong_induction_on generalizing q with
  | ind m ih =>
    rcases hnext q hq with hdone | ⟨d,g,a,hd,hrank,hR⟩
    · exact ⟨0,Nat.zero_le _,fun _ => q,Fin.elim0,Fin.elim0,rfl,hdone,
        fun _ => hq,fun i => Fin.elim0 i⟩
    · obtain ⟨k,hk,D,G,A,hD0,hDlast,hvalid,hsteps⟩ :=
        ih (rank d) (heq ▸ hrank) d hd rfl
      refine ⟨k+1,by omega,Fin.cases q D,Fin.cases g G,Fin.cases a A,rfl,?_,?_,?_⟩
      · change terminal (D (Fin.last k))
        exact hDlast
      · intro i
        exact Fin.cases hq (fun j => hvalid j) i
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change R q (D 0) g a ∧ rank (D 0) < rank q
          rw [hD0]
          exact ⟨hR,hrank⟩
        · change R (D j.castSucc) (D j.succ) (G j) (A j) ∧
            rank (D j.succ) < rank (D j.castSucc)
          exact hsteps j

end LinePackings
