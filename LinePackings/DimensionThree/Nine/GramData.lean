module

public import LinePackings.DimensionThree.Nine.Forms
public import LinePackings.Arithmetic.PolynomialSums
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Literal polynomial coefficients for both nine-line Gram forms
Every source identity is proved.
-/

@[expose] public section
namespace LinePackings
namespace NinePolynomialData

def coefficientsA : Matrix (Fin 9) (Fin 9) (List ℚ) :=
  !![[1], [0, -1], [3/2, 2, -13/2], [0, -1], [-3/2, -2, 13/2], [0, 1], [0, -1], [0, -1], [3/2, 2, -13/2];
     [0, -1], [1], [0, 1], [0, 1], [-3/2, -2, 13/2], [0, -1], [-3/2, -2, 13/2], [-3/2, -2, 13/2], [0, -1];
     [3/2, 2, -13/2], [0, 1], [1], [0, 1], [0, 1], [-3/2, -2, 13/2], [0, -1], [3/2, 2, -13/2], [0, -1];
     [0, -1], [0, 1], [0, 1], [1], [0, 1], [3/2, 2, -13/2], [3/2, 2, -13/2], [0, 1], [3/2, 2, -13/2];
     [-3/2, -2, 13/2], [-3/2, -2, 13/2], [0, 1], [0, 1], [1], [0, 1], [0, -1], [-1/2, -3, 13/2], [-3/2, -2, 13/2];
     [0, 1], [0, -1], [-3/2, -2, 13/2], [3/2, 2, -13/2], [0, 1], [1], [0, -1], [-3/2, -2, 13/2], [-1/2, -3, 13/2];
     [0, -1], [-3/2, -2, 13/2], [0, -1], [3/2, 2, -13/2], [0, -1], [0, -1], [1], [-1/2, -3, 13/2], [-1/2, -3, 13/2];
     [0, -1], [-3/2, -2, 13/2], [3/2, 2, -13/2], [0, 1], [-1/2, -3, 13/2], [-3/2, -2, 13/2], [-1/2, -3, 13/2], [1], [0, 1];
     [3/2, 2, -13/2], [0, -1], [0, -1], [3/2, 2, -13/2], [-3/2, -2, 13/2], [-1/2, -3, 13/2], [-1/2, -3, 13/2], [0, 1], [1]]

def coefficientsB : Matrix (Fin 9) (Fin 9) (List ℚ) :=
  !![[1], [0, 1], [0, 1], [0, 1], [-3/2, -2, 13/2], [-1/2, -3, 13/2], [-3/2, -2, 13/2], [-1/2, -3, 13/2], [-1/2, -3, 13/2];
     [0, 1], [1], [-3/2, -2, 13/2], [0, 1], [0, 1], [0, 1], [3/2, 2, -13/2], [1/2, 3, -13/2], [3/2, 2, -13/2];
     [0, 1], [-3/2, -2, 13/2], [1], [3/2, 2, -13/2], [0, -1], [-1/2, -3, 13/2], [0, 1], [0, 1], [-3/2, -2, 13/2];
     [0, 1], [0, 1], [3/2, 2, -13/2], [1], [0, 1], [3/2, 2, -13/2], [0, -1], [-3/2, -2, 13/2], [0, 1];
     [-3/2, -2, 13/2], [0, 1], [0, -1], [0, 1], [1], [-3/2, -2, 13/2], [0, -1], [0, -1], [-3/2, -2, 13/2];
     [-1/2, -3, 13/2], [0, 1], [-1/2, -3, 13/2], [3/2, 2, -13/2], [-3/2, -2, 13/2], [1], [0, 1], [1/2, 3, -13/2], [0, -1];
     [-3/2, -2, 13/2], [3/2, 2, -13/2], [0, 1], [0, -1], [0, -1], [0, 1], [1], [-3/2, -2, 13/2], [0, -1];
     [-1/2, -3, 13/2], [1/2, 3, -13/2], [0, 1], [-3/2, -2, 13/2], [0, -1], [1/2, 3, -13/2], [-3/2, -2, 13/2], [1], [0, 1];
     [-1/2, -3, 13/2], [3/2, 2, -13/2], [-3/2, -2, 13/2], [0, 1], [-3/2, -2, 13/2], [0, -1], [0, -1], [0, 1], [1]]

def gramCoefficients (second : Bool) : Matrix (Fin 9) (Fin 9) (List ℚ) :=
  if second then coefficientsB else coefficientsA

end NinePolynomialData

open PolynomialCertificate

private theorem gram_rowA0 (c : ℝ) (j : Fin 9) :
    nineGram false c 0 j = value (NinePolynomialData.gramCoefficients false 0 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9a, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsA, value_cons] <;> ring

private theorem gram_rowA1 (c : ℝ) (j : Fin 9) :
    nineGram false c 1 j = value (NinePolynomialData.gramCoefficients false 1 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9a, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsA, value_cons] <;> ring

private theorem gram_rowA2 (c : ℝ) (j : Fin 9) :
    nineGram false c 2 j = value (NinePolynomialData.gramCoefficients false 2 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9a, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsA, value_cons] <;> ring

private theorem gram_rowA3 (c : ℝ) (j : Fin 9) :
    nineGram false c 3 j = value (NinePolynomialData.gramCoefficients false 3 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9a, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsA, value_cons] <;> ring

private theorem gram_rowA4 (c : ℝ) (j : Fin 9) :
    nineGram false c 4 j = value (NinePolynomialData.gramCoefficients false 4 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9a, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsA, value_cons] <;> ring

private theorem gram_rowA5 (c : ℝ) (j : Fin 9) :
    nineGram false c 5 j = value (NinePolynomialData.gramCoefficients false 5 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9a, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsA, value_cons] <;> ring

private theorem gram_rowA6 (c : ℝ) (j : Fin 9) :
    nineGram false c 6 j = value (NinePolynomialData.gramCoefficients false 6 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9a, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsA, value_cons] <;> ring

private theorem gram_rowA7 (c : ℝ) (j : Fin 9) :
    nineGram false c 7 j = value (NinePolynomialData.gramCoefficients false 7 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9a, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsA, value_cons] <;> ring

private theorem gram_rowA8 (c : ℝ) (j : Fin 9) :
    nineGram false c 8 j = value (NinePolynomialData.gramCoefficients false 8 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9a, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsA, value_cons] <;> ring

private theorem gram_rowB0 (c : ℝ) (j : Fin 9) :
    nineGram true c 0 j = value (NinePolynomialData.gramCoefficients true 0 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9b, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsB, value_cons] <;> ring

private theorem gram_rowB1 (c : ℝ) (j : Fin 9) :
    nineGram true c 1 j = value (NinePolynomialData.gramCoefficients true 1 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9b, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsB, value_cons] <;> ring

private theorem gram_rowB2 (c : ℝ) (j : Fin 9) :
    nineGram true c 2 j = value (NinePolynomialData.gramCoefficients true 2 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9b, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsB, value_cons] <;> ring

private theorem gram_rowB3 (c : ℝ) (j : Fin 9) :
    nineGram true c 3 j = value (NinePolynomialData.gramCoefficients true 3 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9b, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsB, value_cons] <;> ring

private theorem gram_rowB4 (c : ℝ) (j : Fin 9) :
    nineGram true c 4 j = value (NinePolynomialData.gramCoefficients true 4 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9b, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsB, value_cons] <;> ring

private theorem gram_rowB5 (c : ℝ) (j : Fin 9) :
    nineGram true c 5 j = value (NinePolynomialData.gramCoefficients true 5 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9b, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsB, value_cons] <;> ring

private theorem gram_rowB6 (c : ℝ) (j : Fin 9) :
    nineGram true c 6 j = value (NinePolynomialData.gramCoefficients true 6 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9b, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsB, value_cons] <;> ring

private theorem gram_rowB7 (c : ℝ) (j : Fin 9) :
    nineGram true c 7 j = value (NinePolynomialData.gramCoefficients true 7 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9b, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsB, value_cons] <;> ring

private theorem gram_rowB8 (c : ℝ) (j : Fin 9) :
    nineGram true c 8 j = value (NinePolynomialData.gramCoefficients true 8 j) c := by
  fin_cases j <;> norm_num [nineGram, gram9b, NinePolynomialData.gramCoefficients,
    NinePolynomialData.coefficientsB, value_cons] <;> ring

theorem nineGram_eq_value (second : Bool) (c : ℝ) (i j : Fin 9) :
    nineGram second c i j = value (NinePolynomialData.gramCoefficients second i j) c := by
  cases second <;> fin_cases i
  · exact gram_rowA0 c j
  · exact gram_rowA1 c j
  · exact gram_rowA2 c j
  · exact gram_rowA3 c j
  · exact gram_rowA4 c j
  · exact gram_rowA5 c j
  · exact gram_rowA6 c j
  · exact gram_rowA7 c j
  · exact gram_rowA8 c j
  · exact gram_rowB0 c j
  · exact gram_rowB1 c j
  · exact gram_rowB2 c j
  · exact gram_rowB3 c j
  · exact gram_rowB4 c j
  · exact gram_rowB5 c j
  · exact gram_rowB6 c j
  · exact gram_rowB7 c j
  · exact gram_rowB8 c j

end LinePackings
