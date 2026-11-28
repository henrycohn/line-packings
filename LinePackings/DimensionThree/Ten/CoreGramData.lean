module

public import LinePackings.DimensionThree.Ten.CoreGram
public import LinePackings.Arithmetic.PolynomialSums
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Literal polynomial coefficients for the actual fixed ten-line core
All source equalities are proved.
-/

@[expose] public section
namespace LinePackings
namespace TenCorePolynomialData

def gramCoefficients : Matrix (Fin 9) (Fin 9) (List ℚ) :=
  !![[1], [2, -3], [0, -1], [0, -1], [], [0, 1], [3, -4], [0, -1], [2, -3];
     [2, -3], [1], [0, 1], [-3, 4], [0, -1], [0, 1], [0, 1], [], [-2, 3];
     [0, -1], [0, 1], [1], [-2, 3], [0, -1], [], [-2, 3], [0, 1], [-3, 4];
     [0, -1], [-3, 4], [-2, 3], [1], [0, 1], [0, -1], [-2, 3], [], [0, 1];
     [], [0, -1], [0, -1], [0, 1], [1], [-1/2], [], [-1/2], [0, 1];
     [0, 1], [0, 1], [], [0, -1], [-1/2], [1], [0, 1], [-1/2], [];
     [3, -4], [0, 1], [-2, 3], [-2, 3], [], [0, 1], [1], [0, -1], [0, 1];
     [0, -1], [], [0, 1], [], [-1/2], [-1/2], [0, -1], [1], [0, -1];
     [2, -3], [-2, 3], [-3, 4], [0, 1], [0, 1], [], [0, 1], [0, -1], [1]]

end TenCorePolynomialData

open PolynomialCertificate

private theorem gram_row0 (j : Fin 9) :
    core10OrderedGram 0 j = value (TenCorePolynomialData.gramCoefficients 0 j) coherence10 := by
  fin_cases j <;> norm_num [core10OrderedGram,core10Gram,core10Order,core10Signs,
    TenCorePolynomialData.gramCoefficients,value_cons] <;> ring

private theorem gram_row1 (j : Fin 9) :
    core10OrderedGram 1 j = value (TenCorePolynomialData.gramCoefficients 1 j) coherence10 := by
  fin_cases j <;> norm_num [core10OrderedGram,core10Gram,core10Order,core10Signs,
    TenCorePolynomialData.gramCoefficients,value_cons] <;> ring

private theorem gram_row2 (j : Fin 9) :
    core10OrderedGram 2 j = value (TenCorePolynomialData.gramCoefficients 2 j) coherence10 := by
  fin_cases j <;> norm_num [core10OrderedGram,core10Gram,core10Order,core10Signs,
    TenCorePolynomialData.gramCoefficients,value_cons] <;> ring

private theorem gram_row3 (j : Fin 9) :
    core10OrderedGram 3 j = value (TenCorePolynomialData.gramCoefficients 3 j) coherence10 := by
  fin_cases j <;> norm_num [core10OrderedGram,core10Gram,core10Order,core10Signs,
    TenCorePolynomialData.gramCoefficients,value_cons] <;> ring

private theorem gram_row4 (j : Fin 9) :
    core10OrderedGram 4 j = value (TenCorePolynomialData.gramCoefficients 4 j) coherence10 := by
  fin_cases j <;> norm_num [core10OrderedGram,core10Gram,core10Order,core10Signs,
    TenCorePolynomialData.gramCoefficients,value_cons]

private theorem gram_row5 (j : Fin 9) :
    core10OrderedGram 5 j = value (TenCorePolynomialData.gramCoefficients 5 j) coherence10 := by
  fin_cases j <;> norm_num [core10OrderedGram,core10Gram,core10Order,core10Signs,
    TenCorePolynomialData.gramCoefficients,value_cons]

private theorem gram_row6 (j : Fin 9) :
    core10OrderedGram 6 j = value (TenCorePolynomialData.gramCoefficients 6 j) coherence10 := by
  fin_cases j <;> norm_num [core10OrderedGram,core10Gram,core10Order,core10Signs,
    TenCorePolynomialData.gramCoefficients,value_cons] <;> ring

private theorem gram_row7 (j : Fin 9) :
    core10OrderedGram 7 j = value (TenCorePolynomialData.gramCoefficients 7 j) coherence10 := by
  fin_cases j <;> norm_num [core10OrderedGram,core10Gram,core10Order,core10Signs,
    TenCorePolynomialData.gramCoefficients,value_cons]

private theorem gram_row8 (j : Fin 9) :
    core10OrderedGram 8 j = value (TenCorePolynomialData.gramCoefficients 8 j) coherence10 := by
  fin_cases j <;> norm_num [core10OrderedGram,core10Gram,core10Order,core10Signs,
    TenCorePolynomialData.gramCoefficients,value_cons] <;> ring

theorem core10OrderedGram_eq_value (i j : Fin 9) :
    core10OrderedGram i j = value (TenCorePolynomialData.gramCoefficients i j) coherence10 := by
  fin_cases i
  · exact gram_row0 j
  · exact gram_row1 j
  · exact gram_row2 j
  · exact gram_row3 j
  · exact gram_row4 j
  · exact gram_row5 j
  · exact gram_row6 j
  · exact gram_row7 j
  · exact gram_row8 j

end LinePackings
