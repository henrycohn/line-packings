module

public import LinePackings.DimensionThree.Ten.CoreGramData
import Mathlib.Tactic.FinCases

/-! # Positive-stress data for the fixed nine-line core of the ten-line family
All 81 scalar equations and eighteen positive signs are checked in Lean.
-/

@[expose] public section
namespace LinePackings.TenCoreStress
open PolynomialCertificate

def edgeLeft : Fin 18 → Fin 9 := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 3, 3, 4, 5, 6, 6, 7]

def edgeRight : Fin 18 → Fin 9 := ![2, 3, 5, 7, 2, 4, 5, 6, 4, 7, 4, 5, 8, 8, 6, 7, 8, 8]

def edgeSign : Fin 18 → ℤ := ![-1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1]

noncomputable def sign (e : Fin 18) : ℝ := (edgeSign e : ℝ)

def weightCoefficients : Fin 18 → List ℚ :=
  ![[63/67, 40/67],
    [63/67, 40/67],
    [40/67, 2/67],
    [40/67, 2/67],
    [63/67, 40/67],
    [40/67, 2/67],
    [40/67, 2/67],
    [63/67, 40/67],
    [40/67, 2/67],
    [40/67, 2/67],
    [40/67, 2/67],
    [40/67, 2/67],
    [63/67, 40/67],
    [40/67, 2/67],
    [40/67, 2/67],
    [40/67, 2/67],
    [63/67, 40/67],
    [40/67, 2/67]]

noncomputable def weight (c : ℝ) (e : Fin 18) : ℝ := value (weightCoefficients e) c

def minimalPolynomial : List ℚ := [-3, 3, 2]

def degreeCoefficients (i : Fin 9) : List ℚ :=
  sumCoefficients (fun e : Fin 18 => add
    (if i = edgeLeft e then weightCoefficients e else [])
    (if i = edgeRight e then weightCoefficients e else []))

def equilibriumResidual (i j : Fin 9) : List ℚ :=
  add (sumCoefficients (fun e : Fin 18 =>
    mul (mul (weightCoefficients e) [(edgeSign e : ℚ)])
      (add (if i = edgeLeft e then TenCorePolynomialData.gramCoefficients (edgeRight e) j else [])
           (if i = edgeRight e then TenCorePolynomialData.gramCoefficients (edgeLeft e) j else []))))
    (neg (mul [0,1] (mul (degreeCoefficients i) (TenCorePolynomialData.gramCoefficients i j))))

def equilibriumQuotients : Matrix (Fin 9) (Fin 9) (List ℚ) :=
  !![[], [-63/67, 126/67], [-21/67, 42/67], [-21/67, 42/67], [], [-20/67, -42/67], [-84/67, 168/67], [20/67, 42/67], [-63/67, 126/67];
     [-63/67, 126/67], [], [21/67, -42/67], [84/67, -168/67], [20/67, 42/67], [-20/67, -42/67], [21/67, -42/67], [], [63/67, -126/67];
     [-21/67, 42/67], [21/67, -42/67], [], [63/67, -126/67], [20/67, 42/67], [], [63/67, -126/67], [-20/67, -42/67], [84/67, -168/67];
     [-21/67, 42/67], [84/67, -168/67], [63/67, -126/67], [], [-20/67, -42/67], [20/67, 42/67], [63/67, -126/67], [], [21/67, -42/67];
     [], [80/67, 4/67], [80/67, 4/67], [-80/67, -4/67], [], [], [], [], [-80/67, -4/67];
     [-80/67, -4/67], [-80/67, -4/67], [], [80/67, 4/67], [], [], [-80/67, -4/67], [], [];
     [-84/67, 168/67], [21/67, -42/67], [63/67, -126/67], [63/67, -126/67], [], [-20/67, -42/67], [], [20/67, 42/67], [21/67, -42/67];
     [80/67, 4/67], [], [-80/67, -4/67], [], [], [], [80/67, 4/67], [], [80/67, 4/67];
     [-63/67, 126/67], [63/67, -126/67], [84/67, -168/67], [21/67, -42/67], [-20/67, -42/67], [], [21/67, -42/67], [20/67, 42/67], []]

private theorem certificate_row0 (j : Fin 9) :
    isZero (add (equilibriumResidual 0 j)
      (neg (mul minimalPolynomial (equilibriumQuotients 0 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem certificate_row1 (j : Fin 9) :
    isZero (add (equilibriumResidual 1 j)
      (neg (mul minimalPolynomial (equilibriumQuotients 1 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem certificate_row2 (j : Fin 9) :
    isZero (add (equilibriumResidual 2 j)
      (neg (mul minimalPolynomial (equilibriumQuotients 2 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem certificate_row3 (j : Fin 9) :
    isZero (add (equilibriumResidual 3 j)
      (neg (mul minimalPolynomial (equilibriumQuotients 3 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem certificate_row4 (j : Fin 9) :
    isZero (add (equilibriumResidual 4 j)
      (neg (mul minimalPolynomial (equilibriumQuotients 4 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem certificate_row5 (j : Fin 9) :
    isZero (add (equilibriumResidual 5 j)
      (neg (mul minimalPolynomial (equilibriumQuotients 5 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem certificate_row6 (j : Fin 9) :
    isZero (add (equilibriumResidual 6 j)
      (neg (mul minimalPolynomial (equilibriumQuotients 6 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem certificate_row7 (j : Fin 9) :
    isZero (add (equilibriumResidual 7 j)
      (neg (mul minimalPolynomial (equilibriumQuotients 7 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem certificate_row8 (j : Fin 9) :
    isZero (add (equilibriumResidual 8 j)
      (neg (mul minimalPolynomial (equilibriumQuotients 8 j)))) = true := by
  fin_cases j <;> decide +kernel

theorem equilibrium_certificate (i j : Fin 9) :
    isZero (add (equilibriumResidual i j)
      (neg (mul minimalPolynomial (equilibriumQuotients i j)))) = true := by
  fin_cases i
  · exact certificate_row0 j
  · exact certificate_row1 j
  · exact certificate_row2 j
  · exact certificate_row3 j
  · exact certificate_row4 j
  · exact certificate_row5 j
  · exact certificate_row6 j
  · exact certificate_row7 j
  · exact certificate_row8 j

theorem weight_interval_positive (e : Fin 18) :
    0 < (interval (weightCoefficients e) (343070330817/500000000000) (137228132327/200000000000)).1 := by
  fin_cases e <;> decide +kernel

end LinePackings.TenCoreStress
