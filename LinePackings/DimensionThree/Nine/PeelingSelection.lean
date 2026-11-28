module

public import LinePackings.Geometry.Peeling.SelectedPeeling
public import LinePackings.DimensionThree.Nine.Selection
import LinePackings.Geometry.Contact.ContactPolygonPerimeter
import Mathlib.Tactic.Linarith

/-! # The nine-line two-class selector reaches a literal terminal state -/

public section

namespace LinePackings

abbrev NinePeelingCounterexample (r : ℝ) :=
  SelectedPeeling 9 7 r {X | GramMatches X (gram9a r) ∨ GramMatches X (gram9b r)}

theorem IsRoot9.lt_sqrt_two_div_two {r : ℝ} (hr : IsRoot9 r) : r < Real.sqrt 2 / 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2:ℝ)
  have hl : (7/10:ℝ) < Real.sqrt 2 / 2 := by nlinarith only [hs,hn]
  linarith only [hr.2.1,hl]

theorem exists_nine_peeling_counterexample {r : ℝ} (hr : IsRoot9 r)
    (hne : ({X : Configuration 3 9 | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ r} \
      {X | GramMatches X (gram9a r) ∨ GramMatches X (gram9b r)}).Nonempty) :
    Nonempty (NinePeelingCounterexample r) := by
  exact exists_selected_peeling (by decide) (by decide) (by linarith only [hr.2.1]) _
    (isCompact_nine_classes hr) (isOpen_competitive_nine_classes hr)
    (fun P hbound hc hs => contactFace_ncard_le_seven P hc hs (hbound.trans_lt hr.lt_sqrt_two_div_two)) hne

end LinePackings
