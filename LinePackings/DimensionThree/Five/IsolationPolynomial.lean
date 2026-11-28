module

public import LinePackings.Census.FiveDeterminants
public import LinePackings.Geometry.OrthantIsolation
public import LinePackings.Arithmetic.PolynomialDividedDifferences
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Isolation by the principal Gram minors for five lines

The constraint is the negative sum of the five principal four-by-four
minors. On the diagonal its ten partial derivatives have just two values.
Their positivity isolates each constant signed Gram matrix in its lower orthant.
-/

@[expose] public section
namespace LinePackings
open Filter PolynomialCertificate
open scoped Topology

noncomputable section

def fiveSignedMatrix (z : Fin 10 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, -z 0, z 1, -z 2, z 3;
     -z 0, 1, z 4, -z 5, -z 6;
     z 1, z 4, 1, -z 7, z 8;
     -z 2, -z 5, -z 7, 1, z 9;
     z 3, -z 6, z 8, z 9, 1]

def fiveIsolationPolynomial (z : Fin 10 → ℝ) : ℝ :=
  -∑ i : Fin 5, Census.minor4 (fiveSignedMatrix z) i i

namespace FiveIsolationCertificate

def entries : Matrix (Fin 5) (Fin 5) (PolynomialExpr 10) :=
  let x := PolynomialExpr.var (n := 10)
  let neg (i : Fin 10) := PolynomialExpr.mul (.const (-1)) (x i)
  let one := PolynomialExpr.const 1
  !![one, neg 0, x 1, neg 2, x 3;
     neg 0, one, x 4, neg 5, neg 6;
     x 1, x 4, one, neg 7, x 8;
     neg 2, neg 5, neg 7, one, x 9;
     x 3, neg 6, x 8, x 9, one]

def expression : PolynomialExpr 10 :=
  .mul (.const (-1)) (PolynomialExpr.sum fun i : Fin 5 =>
    PolynomialExpr.det (entries.submatrix i.succAbove i.succAbove))

theorem eval_expression (z : Fin 10 → ℝ) :
    expression.eval z = fiveIsolationPolynomial z := by
  have hentries (i j : Fin 5) : (entries i j).eval z = fiveSignedMatrix z i j := by
    fin_cases i <;> fin_cases j <;> simp [entries, PolynomialExpr.eval, fiveSignedMatrix]
  simp only [expression, PolynomialExpr.eval, PolynomialExpr.eval_sum, PolynomialExpr.eval_det,
    Matrix.submatrix_apply, hentries, Int.cast_neg, Int.cast_one, neg_one_mul, fiveIsolationPolynomial,
    Census.minor4]
  rfl

end FiveIsolationCertificate

open FiveIsolationCertificate

private theorem value_eq_of_check {p q : List ℚ} (h : isZero (add p (neg q)) = true) (c : ℝ) :
    value p c = value q c := by
  simpa only [value_add, value_neg, ← sub_eq_add_neg, sub_eq_zero] using value_eq_zero_of_isZero h c

theorem fiveIsolationPolynomial_constant (c : ℝ) :
    fiveIsolationPolynomial (fun _ => c) = -5*(c-1)*(c+1)*(5*c^2-1) := by
  have h : isZero (add expression.diagonal (neg [-5,0,30,0,-25])) = true := by decide +kernel
  rw [← eval_expression, ← PolynomialExpr.value_diagonal, value_eq_of_check h]
  norm_num [value_cons]
  ring

private theorem slope_pos {c : ℝ} (hc : 0 < c) (hupper : c < 3/5) (i : Fin 10) :
    0 < expression.slope (fun _ => c) (fun _ => c) i := by
  have h : ∀ j : Fin 10,
      isZero (add (expression.derivative j) (neg [0,6,4,-10])) = true ∨
      isZero (add (expression.derivative j) (neg [0,6,-4,-10])) = true := by decide +kernel
  rw [← PolynomialExpr.value_derivative]
  rcases h i with ha | hb
  · rw [value_eq_of_check ha]
    have h₁ : 0 < 1 - c := by linarith only [hupper]
    have h₂ : 0 < 5*c + 3 := by positivity
    have e : value [0,6,4,-10] c = 2*c*(1-c)*(5*c+3) := by
      norm_num [value_cons]
      ring
    rw [e]
    positivity
  · rw [value_eq_of_check hb]
    have h₁ : 0 < 3 - 5*c := by linarith only [hupper]
    have e : value [0,6,-4,-10] c = 2*c*(1+c)*(3-5*c) := by
      norm_num [value_cons]
      ring
    rw [e]
    positivity

/-- The constant signed Gram entries are locally isolated in their lower orthant
on the same determinant level set. -/
theorem eventually_eq_of_fiveIsolationPolynomial {c : ℝ}
    (hc : 0 < c) (hupper : c < 3/5) :
    ∀ᶠ z in 𝓝 (fun _ : Fin 10 => c),
      z ≤ (fun _ => c) →
      fiveIsolationPolynomial z = fiveIsolationPolynomial (fun _ => c) →
      z = (fun _ => c) := by
  apply eventually_eq_of_positive_factorization _ _ (fun i z => expression.slope (fun _ => c) z i)
    (fun i => (expression.continuous_slope _ i).continuousAt) (slope_pos hc hupper)
  intro z
  simpa only [eval_expression] using expression.difference (fun _ => c) z

end
end LinePackings
