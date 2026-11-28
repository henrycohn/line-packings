module

public import LinePackings.Constructions
public import LinePackings.Arithmetic.DyadicBounds
import LinePackings.DimensionThree.Eight.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Coherence interval for the eight-line numerical certificates -/

@[expose] public section
namespace LinePackings

def eightGramCoherenceInterval : RationalBounds.Interval :=
  RationalBounds.rounded (121/200,647589/1000000)

theorem eight_coherence_mem_gramInterval {X : Configuration 3 8} (hunit : ∀ i, ‖X i‖ = 1)
    {r : ℝ} (hr : IsRoot8 r) (hc : coherence X ≤ r) :
    RationalBounds.Mem eightGramCoherenceInterval (coherence X) := by
  apply RationalBounds.mem_rounded
  constructor
  · norm_num
    exact (eight_coherence_gt_121_div_200 X hunit).le
  · norm_num
    exact hc.trans hr.2.1.le

end LinePackings
