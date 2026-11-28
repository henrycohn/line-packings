module

public import LinePackings.Arithmetic.PolynomialCertificates
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # Continuous divided differences of polynomial expressions

The product rule uses values at the two endpoints, so the expansion of a
finite difference is exact. At coincident endpoints it gives the usual
partial derivative. On a diagonal the expression and these derivatives are
univariate polynomials with rational coefficients.
-/

@[expose] public section
namespace LinePackings

inductive PolynomialExpr (n : ℕ)
  | const (a : ℤ)
  | var (i : Fin n)
  | add (a b : PolynomialExpr n)
  | mul (a b : PolynomialExpr n)

namespace PolynomialExpr
variable {n : ℕ}

def eval : PolynomialExpr n → (Fin n → ℝ) → ℝ
  | .const a, _ => a
  | .var i, x => x i
  | .add a b, x => a.eval x + b.eval x
  | .mul a b, x => a.eval x * b.eval x

def slope : PolynomialExpr n → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ
  | .const _, _, _, _ => 0
  | .var j, _, _, i => if i = j then 1 else 0
  | .add a b, p, x, i => a.slope p x i + b.slope p x i
  | .mul a b, p, x, i => a.eval x * b.slope p x i + a.slope p x i * b.eval p

theorem difference (f : PolynomialExpr n) (p x : Fin n → ℝ) :
    f.eval x - f.eval p = ∑ i, (x i - p i) * f.slope p x i := by
  induction f with
  | const a => simp [eval, slope]
  | var j => simp [eval, slope, mul_ite]
  | add a b ha hb =>
    simp only [eval, slope, mul_add, Finset.sum_add_distrib, ← ha, ← hb]
    ring
  | mul a b ha hb =>
    simp only [eval, slope, mul_add, Finset.sum_add_distrib]
    simp_rw [mul_left_comm (_ - _) (a.eval x), ← mul_assoc (_ - _) (a.slope p x _)]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← ha, ← hb]
    ring

theorem continuous_eval (f : PolynomialExpr n) : Continuous f.eval := by
  induction f with
  | const => exact continuous_const
  | var i => exact continuous_apply i
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb

theorem continuous_slope (f : PolynomialExpr n) (p : Fin n → ℝ) (i : Fin n) :
    Continuous (fun x => f.slope p x i) := by
  induction f with
  | const | var => exact continuous_const
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact (a.continuous_eval.mul hb).add (ha.mul continuous_const)

open PolynomialCertificate in
def diagonal : PolynomialExpr n → List ℚ
  | .const a => [a]
  | .var _ => [0,1]
  | .add a b => PolynomialCertificate.add a.diagonal b.diagonal
  | .mul a b => PolynomialCertificate.mul a.diagonal b.diagonal

def derivative : PolynomialExpr n → Fin n → List ℚ
  | .const _, _ => []
  | .var j, i => if i = j then [1] else []
  | .add a b, i => PolynomialCertificate.add (a.derivative i) (b.derivative i)
  | .mul a b, i => PolynomialCertificate.add (PolynomialCertificate.mul a.diagonal (b.derivative i))
      (PolynomialCertificate.mul (a.derivative i) b.diagonal)

theorem value_diagonal (f : PolynomialExpr n) (c : ℝ) :
    PolynomialCertificate.value f.diagonal c = f.eval (fun _ => c) := by
  induction f <;> simp [diagonal, eval, *]

theorem value_derivative (f : PolynomialExpr n) (c : ℝ) (i : Fin n) :
    PolynomialCertificate.value (f.derivative i) c = f.slope (fun _ => c) (fun _ => c) i := by
  induction f with
  | const a => simp [derivative, slope]
  | var j => by_cases h : i = j <;> simp [derivative, slope, h]
  | add a b ha hb => simp [derivative, slope, ha, hb]
  | mul a b ha hb => simp [derivative, slope, value_diagonal, ha, hb]

def sum : {k : ℕ} → (Fin k → PolynomialExpr n) → PolynomialExpr n
  | 0, _ => .const 0
  | k+1, a => .add (a 0) (sum (fun i : Fin k => a i.succ))

theorem eval_sum {k : ℕ} (a : Fin k → PolynomialExpr n) (x : Fin n → ℝ) :
    (sum a).eval x = ∑ i, (a i).eval x := by
  induction k with
  | zero => simp [sum, eval]
  | succ k ih => rw [sum, eval, Fin.sum_univ_succ, ih]

def det : {k : ℕ} → Matrix (Fin k) (Fin k) (PolynomialExpr n) → PolynomialExpr n
  | 0, _ => .const 1
  | _+1, A => sum (fun j => .mul (.mul (.const ((-1) ^ (j : ℕ))) (A 0 j))
      (det (A.submatrix Fin.succ j.succAbove)))

theorem eval_det {k : ℕ} (A : Matrix (Fin k) (Fin k) (PolynomialExpr n)) (x : Fin n → ℝ) :
    (det A).eval x = (Matrix.of (fun i j => (A i j).eval x)).det := by
  induction k with
  | zero => simp [det, eval, Matrix.det_isEmpty]
  | succ k ih =>
    rw [det, eval_sum, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    simp only [eval, ih, Int.cast_pow, Int.cast_neg, Int.cast_one, Matrix.of_apply]
    rfl

end PolynomialExpr
end LinePackings
