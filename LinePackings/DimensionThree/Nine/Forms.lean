module

public import LinePackings.DimensionThree.Nine.Construction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two literal nine-line Gram forms and their prescribed root -/

@[expose] public section

namespace LinePackings

abbrev NineRoot := {c : ℝ // IsRoot9 c}

/-- `false` denotes the first displayed Gram form; `true` denotes the second. -/
noncomputable def nineGram (second : Bool) (c : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  if second then gram9b c else gram9a c

theorem root9_narrow {c : ℝ} (hc : IsRoot9 c) :
    669362319281/1000000000000 < c ∧ c < 669362319282/1000000000000 := by
  have hc0 : (33/50:ℝ) ≤ c := by linarith only [hc.1]
  have hl0 : (33/50:ℝ) ≤ 669362319281/1000000000000 := by norm_num
  have hu0 : (33/50:ℝ) ≤ 669362319282/1000000000000 := by norm_num
  have hl : polynomial9 (669362319281/1000000000000) < 0 := by norm_num [polynomial9]
  have hu : 0 < polynomial9 (669362319282/1000000000000) := by norm_num [polynomial9]
  constructor
  · by_contra h
    have hm := strictMonoOn_polynomial9.monotoneOn hc0 hl0 (le_of_not_gt h)
    rw [hc.2.2] at hm
    exact (not_le_of_gt hl) hm
  · by_contra h
    have hm := strictMonoOn_polynomial9.monotoneOn hu0 hc0 (le_of_not_gt h)
    rw [hc.2.2] at hm
    exact (not_le_of_gt hu) hm

theorem exists_nineLines (second : Bool) {c : ℝ} (hc : IsRoot9 c) :
    ∃ P : Configuration 3 9, IsLinePacking P ∧ gram P = nineGram second c ∧ coherence P = c := by
  cases second
  · exact exists_nineLinesA hc
  · exact exists_nineLinesB hc

end LinePackings
