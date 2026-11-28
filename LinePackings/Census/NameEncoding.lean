module

public import LinePackings.Census.Peeling
import Lean.Elab.Tactic.Omega

/-! # The literal source name code, quotient and sheet

Boundary projective slots have two raw names. Interior slots use the
single sheet-zero name. These statements use the unchanged raw operations.
-/

public section

namespace LinePackings.Census

theorem quotient_sheet_name_code (cycle slot : ℕ) (b : Bool) :
    let name := if slot < cycle then if b then cycle+slot else slot else cycle+slot
    quotient cycle name = slot ∧ sheet cycle name = (if slot < cycle then b else false) := by
  dsimp only
  by_cases h : slot < cycle
  · cases b with
    | false =>
      simp only [h,ite_true,Bool.false_eq_true,ite_false]
      have hnot : ¬ cycle ≤ slot := by omega
      simp only [quotient,h,ite_true,sheet,hnot,false_and,decide_false,and_self]
    | true =>
      simp only [h,ite_true]
      have hnot : ¬ cycle+slot < cycle := by omega
      have hlow : cycle ≤ cycle+slot := by omega
      have hhigh : cycle+slot < 2*cycle := by omega
      have hsub : cycle+slot-cycle = slot := by omega
      simp only [quotient,hnot,ite_false,hsub,sheet,hlow,hhigh,decide_true,and_self]
  · simp only [h,ite_false]
    have hnot : ¬ cycle+slot < cycle := by omega
    have hhigh : ¬ cycle+slot < 2*cycle := by omega
    have hsub : cycle+slot-cycle = slot := by omega
    simp only [quotient,hnot,ite_false,hsub,sheet,hhigh,and_false,decide_false,and_self]

theorem name_code_lt_order_cycle (cycle slot order : ℕ) (hslot : slot < order) (b : Bool) :
    (if slot < cycle then if b then cycle+slot else slot else cycle+slot) < order+cycle := by
  split
  · split <;> omega
  · omega

end LinePackings.Census
