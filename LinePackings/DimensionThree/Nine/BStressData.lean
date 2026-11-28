module

public import LinePackings.DimensionThree.Nine.GramData
import Mathlib.Tactic.FinCases

/-! # Polynomial equilibrium data for nine-line form B
Exact elimination proposes
the weights; all 81 identities and all positive signs are checked in Lean.
No canonical-projection or kernel-dimension theorem is asserted.
-/

@[expose] public section
namespace LinePackings.NineBStress
open PolynomialCertificate

def edgeLeft : Fin 18 → Fin 9 := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5, 6, 7]

def edgeRight : Fin 18 → Fin 9 := ![1, 2, 3, 3, 4, 5, 4, 6, 7, 4, 6, 8, 6, 7, 6, 8, 8, 8]

def edgeSign : Fin 18 → ℤ := ![1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1, 1]

noncomputable def sign (e : Fin 18) : ℝ := (edgeSign e : ℝ)

def weightCoefficients : Fin 18 → List ℚ :=
  ![[25437/42956, 6457/21478, -29003/42956],
    [23377/21478, 30111/21478, -15613/10739],
    [-4745/10739, 4397/10739, 30459/10739],
    [-3715/10739, -8403/21478, 63141/21478],
    [25437/21478, 6457/10739, -29003/21478],
    [23377/21478, 30111/21478, -15613/10739],
    [-3715/10739, -8403/21478, 63141/21478],
    [25437/21478, 6457/10739, -29003/21478],
    [25437/42956, 6457/21478, -29003/42956],
    [14697/42956, -19143/21478, 101725/42956],
    [14697/42956, -19143/21478, 101725/42956],
    [25437/21478, 6457/10739, -29003/21478],
    [14697/42956, -19143/21478, 101725/42956],
    [-4745/10739, 4397/10739, 30459/10739],
    [-4745/10739, 4397/10739, 30459/10739],
    [25437/42956, 6457/21478, -29003/42956],
    [-3715/10739, -8403/21478, 63141/21478],
    [23377/21478, 30111/21478, -15613/10739]]

noncomputable def weight (c : ℝ) (e : Fin 18) : ℝ := value (weightCoefficients e) c

def minimalPolynomial : List ℚ := [-1, -5, 1, 13]

def degreeCoefficients (i : Fin 9) : List ℚ :=
  sumCoefficients (fun e : Fin 18 => add
    (if i = edgeLeft e then weightCoefficients e else [])
    (if i = edgeRight e then weightCoefficients e else []))

def equilibriumResidual (i j : Fin 9) : List ℚ :=
  add (sumCoefficients (fun e : Fin 18 =>
    mul (mul (weightCoefficients e) [(edgeSign e : ℚ)])
      (add (if i = edgeLeft e then NinePolynomialData.gramCoefficients true (edgeRight e) j else [])
           (if i = edgeRight e then NinePolynomialData.gramCoefficients true (edgeLeft e) j else []))))
    (neg (mul [0,1] (mul (degreeCoefficients i) (NinePolynomialData.gramCoefficients true i j))))

def equilibriumQuotients : Matrix (Fin 9) (Fin 9) (List ℚ) :=
  !![[], [22347/21478, -33563/42956], [39743/85912, -155513/85912], [-51151/42956, 28889/42956], [0, -79039/85912, -30381/85912], [51847/42956, -258653/85912, -30381/85912], [-76311/85912, -12509/21478, -30381/85912], [-82377/85912, 38237/42956, -30381/85912], [63951/85912, -53907/42956, -30381/85912];
     [74251/42956, -29223/21478], [], [45667/42956, -279807/85912, 23179/85912], [-55271/42956, 33009/42956], [114825/85912, -87889/85912], [129131/85912, -209725/85912], [76311/85912, 31035/42956, -23179/85912], [-65897/85912, 127185/42956, -23179/85912], [178059/85912, 508/10739, -23179/85912];
     [129131/85912, -209725/85912], [-178059/85912, -508/10739, 23179/85912], [], [76311/85912, 31035/42956, -23179/85912], [55271/42956, -33009/42956], [65897/85912, -127185/42956, 23179/85912], [114825/85912, -87889/85912], [74251/42956, -29223/21478], [45667/42956, -279807/85912, 23179/85912];
     [44417/42956, -59277/42956], [-78811/85912, 99183/85912], [54021/42956, -16632/10739, 196781/42956], [], [8286/10739, 1641/42956], [25111/85912, 22229/85912, 196781/42956], [8517/42956, 28051/42956], [-48211/85912, 95161/85912, -196781/42956], [-32057/85912, 36731/85912];
     [-25111/85912, -22229/85912, -196781/42956], [-32057/85912, 36731/85912], [78811/85912, -99183/85912], [-8517/42956, -28051/42956], [], [-48211/85912, 95161/85912, -196781/42956], [-8286/10739, -1641/42956], [-44417/42956, 59277/42956], [-54021/42956, 16632/10739, -196781/42956];
     [-82377/85912, 38237/42956, -30381/85912], [39743/85912, -155513/85912], [63951/85912, -53907/42956, -30381/85912], [0, 79039/85912, 30381/85912], [-76311/85912, -12509/21478, -30381/85912], [], [-51151/42956, 28889/42956], [-51847/42956, 258653/85912, 30381/85912], [-22347/21478, 33563/42956];
     [-48211/85912, 95161/85912, -196781/42956], [54021/42956, -16632/10739, 196781/42956], [-32057/85912, 36731/85912], [-8286/10739, -1641/42956], [8517/42956, 28051/42956], [44417/42956, -59277/42956], [], [-25111/85912, -22229/85912, -196781/42956], [78811/85912, -99183/85912];
     [51847/42956, -258653/85912, -30381/85912], [-63951/85912, 53907/42956, 30381/85912], [22347/21478, -33563/42956], [-76311/85912, -12509/21478, -30381/85912], [51151/42956, -28889/42956], [82377/85912, -38237/42956, 30381/85912], [0, -79039/85912, -30381/85912], [], [39743/85912, -155513/85912];
     [65897/85912, -127185/42956, 23179/85912], [-45667/42956, 279807/85912, -23179/85912], [-178059/85912, -508/10739, 23179/85912], [114825/85912, -87889/85912], [-76311/85912, -31035/42956, 23179/85912], [-74251/42956, 29223/21478], [55271/42956, -33009/42956], [129131/85912, -209725/85912], []]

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
    0 < (interval (weightCoefficients e) (669362319281/1000000000000) (334681159641/500000000000)).1 := by
  fin_cases e <;> decide +kernel

end LinePackings.NineBStress
