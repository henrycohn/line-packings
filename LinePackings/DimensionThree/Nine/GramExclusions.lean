module

public import LinePackings.DimensionThree.Nine.GramObstructions
public import LinePackings.Constructions
import LinePackings.DimensionThree.Nine.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Shared Gram exclusions on competitive nine-line packings -/

public section

namespace LinePackings.NineGramObstructions

theorem coherence_mem {r : ℝ} (hr : IsRoot9 r) (X : Configuration 3 9)
    (hu : ∀ i, ‖X i‖ = 1) (hc : coherence X ≤ r) :
    RationalBounds.Mem (ScaledIntervals.interval bounds) (coherence X) := by
  have hl : (ScaledIntervals.interval bounds).1 ≤ 63/100 := by decide +kernel
  have hh : (669363/1000000 : ℚ) ≤ (ScaledIntervals.interval bounds).2 := by decide +kernel
  constructor
  · exact (Rat.cast_le.mpr hl).trans (by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (nine_coherence_gt_63_div_100 X hu).le)
  · exact (hc.trans hr.2.1.le).trans (by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using
        (Rat.cast_le.mpr hh : ((669363/1000000 : ℚ) : ℝ) ≤ ((ScaledIntervals.interval bounds).2 : ℝ)))

/-- Every listed signed graph is excluded for an arbitrary competitive packing. -/
theorem not_realizes {r : ℝ} (hr : IsRoot9 r) (X : Configuration 3 9)
    (hX : IsLinePacking X) (hc : coherence X ≤ r) {hit : PackedGram.Hit} (hh : hit ∈ hits) :
    ¬ RealizesSignedGraph X (coherence X) (PackedGram.pattern hit.edges) :=
  fun he => hit.impossible checked (List.all_eq_true.mp hits_valid _ hh) X hX he
    (coherence_mem hr X hX.1 hc)

end LinePackings.NineGramObstructions
