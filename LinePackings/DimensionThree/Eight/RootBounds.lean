module

public import LinePackings.Arithmetic.AlgebraicParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A rational refinement of the prescribed eight-line root interval -/

public section

namespace LinePackings

theorem root8_narrow {c : ℝ} (hc : IsRoot8 c) :
    647588978734/1000000000000 < c ∧ c < 647588978735/1000000000000 := by
  have hc0 : (16/25:ℝ) ≤ c := by linarith only [hc.1]
  have hl0 : (16/25:ℝ) ≤ 647588978734/1000000000000 := by norm_num
  have hu0 : (16/25:ℝ) ≤ 647588978735/1000000000000 := by norm_num
  have hl : polynomial8 (647588978734/1000000000000) < 0 := by norm_num [polynomial8]
  have hu : 0 < polynomial8 (647588978735/1000000000000) := by norm_num [polynomial8]
  constructor
  · by_contra h
    have hm := strictMonoOn_polynomial8.monotoneOn hc0 hl0 (le_of_not_gt h)
    rw [hc.2.2] at hm
    exact (not_le_of_gt hl) hm
  · by_contra h
    have hm := strictMonoOn_polynomial8.monotoneOn hu0 hc0 (le_of_not_gt h)
    rw [hc.2.2] at hm
    exact (not_le_of_gt hu) hm

end LinePackings
