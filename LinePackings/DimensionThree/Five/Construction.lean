module

public import LinePackings.DimensionThree.Six.Icosahedron
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The five-line icosahedral deletion in the coordinate order of `fiveLines` -/

public section

namespace LinePackings

theorem fiveLines_unit (i : Fin 5) : ‖fiveLines i‖ = 1 :=
  icosahedralLines_unit _

theorem fiveLines_abs_inner {i j : Fin 5} (hij : i ≠ j) :
    |inner ℝ (fiveLines i) (fiveLines j)| = 1 / Real.sqrt 5 := by
  apply icosahedralLines_abs_inner
  exact fun h => hij (Fin.ext (congrArg (fun z : Fin 6 => z.val) h))

theorem coherence_fiveLines : coherence fiveLines = 1 / Real.sqrt 5 :=
  coherence_eq_of_pairwise_abs_inner fiveLines
    (fun _ _ hij => fiveLines_abs_inner hij) (by decide : (0 : Fin 5) ≠ 1)

theorem fiveLines_isLinePacking : IsLinePacking fiveLines := by
  refine ⟨fiveLines_unit, ?_⟩
  intro i j hij
  exact icosahedralLines_isLinePacking.2 _ _
    (fun h => hij (Fin.ext (congrArg (fun z : Fin 6 => z.val) h)))

theorem fiveLines_gram :
    gram fiveLines =
      let c : ℝ := 1 / Real.sqrt 5
      !![1,-c,c,-c,c; -c,1,c,-c,-c; c,c,1,-c,c;
         -c,-c,-c,1,c; c,-c,c,c,1] := by
  ext i j
  change gram icosahedralLines (Fin.castLE (by decide : 5 ≤ 6) i)
    (Fin.castLE (by decide : 5 ≤ 6) j) = _
  rw [icosahedralLines_gram]
  fin_cases i <;> fin_cases j <;> rfl

end LinePackings
