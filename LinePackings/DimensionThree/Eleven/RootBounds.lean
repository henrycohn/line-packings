module

public import LinePackings.DimensionThree.Eleven.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A refined interval for the prescribed eleven-line root -/

@[expose] public section

namespace LinePackings

abbrev ElevenRoot := {c : ℝ // IsRoot11 c}

theorem root11_narrow {c : ℝ} (hc : IsRoot11 c) :
    714434497394/1000000000000 < c ∧ c < 714434497395/1000000000000 := by
  have hc0 : (71/100:ℝ) ≤ c := by linarith only [hc.1]
  have hl0 : (71/100:ℝ) ≤ 714434497394/1000000000000 := by norm_num
  have hu0 : (71/100:ℝ) ≤ 714434497395/1000000000000 := by norm_num
  have hl : polynomial11 (714434497394/1000000000000) < 0 := by norm_num [polynomial11]
  have hu : 0 < polynomial11 (714434497395/1000000000000) := by norm_num [polynomial11]
  constructor
  · by_contra h
    have hm := strictMonoOn_polynomial11.monotoneOn hc0 hl0 (le_of_not_gt h)
    rw [hc.2.2] at hm
    exact (not_le_of_gt hl) hm
  · by_contra h
    have hm := strictMonoOn_polynomial11.monotoneOn hu0 hc0 (le_of_not_gt h)
    rw [hc.2.2] at hm
    exact (not_le_of_gt hu) hm

end LinePackings
