module

public import LinePackings.DimensionThree.Ten.Core
public import LinePackings.Congruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The fixed ten-line core in the order used for local isolation -/

@[expose] public section

namespace LinePackings

theorem coherence10_narrow :
    686140661634/1000000000000 < coherence10 ∧ coherence10 < 686140661635/1000000000000 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  have hp := Real.sqrt_nonneg (33:ℝ)
  unfold coherence10
  constructor <;> nlinarith only [hs,hp]

/-- Source order `(h0,-h2,-h1,-h5,e1,-e2,-h3,-e0,-h4)`, before signs. -/
def core10Order : Equiv.Perm (Fin 9) where
  toFun := ![0,2,1,5,7,8,3,6,4]
  invFun := ![0,2,1,6,8,3,7,4,5]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def core10Signs : Fin 9 → ℝ := ![1,-1,-1,-1,1,-1,-1,-1,-1]

theorem core10Signs_eq (i : Fin 9) : core10Signs i = 1 ∨ core10Signs i = -1 := by
  fin_cases i <;> norm_num [core10Signs]

noncomputable def core10OrderedLines : Configuration 3 9 :=
  fun i => core10Signs i • core10 (core10Order i)

noncomputable def core10OrderedGram : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j => core10Signs i*core10Signs j*core10Gram (core10Order i) (core10Order j)

theorem congruent_core10OrderedLines : Congruent core10 core10OrderedLines :=
  (congruent_reindex core10 core10Order).trans
    (congruent_signs (core10 ∘ core10Order) core10Signs core10Signs_eq)

theorem core10OrderedLines_unit (i : Fin 9) : ‖core10OrderedLines i‖ = 1 := by
  unfold core10OrderedLines
  rcases core10Signs_eq i with h | h <;>
    simp only [h,one_smul,neg_one_smul,norm_neg,core10_unit]

theorem coherence_core10OrderedLines : coherence core10OrderedLines = coherence10 :=
  congruent_core10OrderedLines.coherence_eq.symm.trans coherence_core10

theorem gram_core10OrderedLines : gram core10OrderedLines = core10OrderedGram := by
  ext i j
  change inner ℝ (core10Signs i • core10 (core10Order i))
    (core10Signs j • core10 (core10Order j)) = _
  rw [real_inner_smul_left,real_inner_smul_right,core10_inner]
  unfold core10OrderedGram
  ring

theorem core10OrderedGram_seed :
    core10OrderedGram 0 1 = 2-3*coherence10 ∧ core10OrderedGram 0 2 = -coherence10 ∧
      core10OrderedGram 1 2 = coherence10 := by
  norm_num [core10OrderedGram,core10Gram,core10Order,core10Signs]

end LinePackings
