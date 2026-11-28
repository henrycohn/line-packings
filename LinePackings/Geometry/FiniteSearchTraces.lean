module

public import LinePackings.Geometry.FiniteSearch
import Mathlib.Data.Fin.Basic

/-! # Every prefix of a finite actual transition trace is reachable -/

public section

namespace LinePackings.FiniteSearch

theorem reachable_of_fin_trace {α : Type*} {M : ℕ} (terminal : α → Bool)
    (children : α → Option (List α)) (states : Fin (M+1) → α)
    (hStep : ∀ t : Fin M, Step terminal children (states t.castSucc) (states t.succ)) :
    ∀ t : Fin (M+1), Relation.ReflTransGen (Step terminal children) (states 0) (states t) := by
  apply Fin.induction
  · exact Relation.ReflTransGen.refl
  · intro t ih
    exact ih.tail (hStep t)

end LinePackings.FiniteSearch
