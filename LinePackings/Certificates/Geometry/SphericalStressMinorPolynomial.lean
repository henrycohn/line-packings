module

public import LinePackings.Arithmetic.RationalPolynomialIdentity
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! # Sparse symbolic determinants and their signs on positive variables

Laplace expansion skips literal zero entries. Lean's commutative-ring normalizer
collects the resulting integer monomials. A positive leading coefficient and
nonnegative remaining coefficients give a strict sign on every positive input.
-/

@[expose] public section
namespace LinePackings.Certificates.StressMinor
open Lean.Grind.CommRing Matrix

def monomialNonnegative : Poly → Bool
  | .num a => decide (0 ≤ a)
  | .add a _ p => decide (0 ≤ a) && monomialNonnegative p

def positivePolynomial : Poly → Bool
  | .num a => decide (0 < a)
  | .add a _ p => decide (0 < a) && monomialNonnegative p

private theorem monomial_pos (ctx : Lean.RArray ℝ) (h : ∀ i, 0 < ctx.get i) :
    ∀ (m : Mon), 0 < m.denote ctx
  | .unit => zero_lt_one
  | .mult pow m => by
    change 0 < pow.denote ctx * m.denote ctx
    rw [Power.denote_eq]
    exact mul_pos (pow_pos (h _) _) (monomial_pos ctx h m)

theorem nonnegative_of_check (ctx : Lean.RArray ℝ) (h : ∀ i, 0 < ctx.get i)
    (p : Poly) (hp : monomialNonnegative p = true) : 0 ≤ p.denote ctx := by
  induction p with
  | num k =>
    change (0 : ℝ) ≤ (k : ℝ)
    exact_mod_cast (of_decide_eq_true hp : 0 ≤ k)
  | add k m p ih =>
    obtain ⟨hk,ht⟩ := Bool.and_eq_true_iff.mp hp
    change 0 ≤ k • m.denote ctx + p.denote ctx
    rw [zsmul_eq_mul]
    exact add_nonneg (mul_nonneg (by exact_mod_cast (of_decide_eq_true hk : 0 ≤ k))
      (monomial_pos _ h m).le) (ih ht)

theorem positive_of_check (ctx : Lean.RArray ℝ) (h : ∀ i, 0 < ctx.get i)
    (e : Expr) (he : positivePolynomial e.toPoly = true) : 0 < e.denote ctx := by
  rw [← Expr.denote_toPoly ctx e]
  cases hp : e.toPoly with
  | num k =>
    rw [hp] at he
    change (0 : ℝ) < (k : ℝ)
    exact_mod_cast (of_decide_eq_true he : 0 < k)
  | add k m p =>
    rw [hp] at he
    obtain ⟨hk,ht⟩ := Bool.and_eq_true_iff.mp he
    change 0 < k • m.denote ctx + p.denote ctx
    rw [zsmul_eq_mul]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by exact_mod_cast (of_decide_eq_true hk : 0 < k)) (monomial_pos _ h m))
      (nonnegative_of_check ctx h p ht)

def sumExpr : (k : ℕ) → (Fin k → Expr) → Expr
  | 0, _ => .intCast 0
  | k+1, f => .add (f 0) (sumExpr k (fun i => f i.succ))

theorem eval_sumExpr (ctx : Lean.RArray ℝ) (k : ℕ) (f : Fin k → Expr) :
    (sumExpr k f).denote ctx = ∑ i, (f i).denote ctx := by
  induction k with
  | zero => simp [sumExpr,Expr.denote]
  | succ k ih =>
    change (f 0).denote ctx + (sumExpr k _).denote ctx = _
    rw [ih, Fin.sum_univ_succ]

def isLiteralZero : Expr → Bool
  | .intCast k => k == 0
  | _ => false

private theorem zero_of_literal {a : Expr} (ctx : Lean.RArray ℝ) (h : isLiteralZero a = true) :
    a.denote ctx = 0 := by
  cases a <;> simp_all [isLiteralZero, Expr.denote]

def determinant : (k : ℕ) → Matrix (Fin k) (Fin k) Expr → Expr
  | 0, _ => .intCast 1
  | k+1, a => sumExpr (k+1) fun j =>
    if isLiteralZero (a 0 j) then .intCast 0 else
      .mul (.mul (.pow (.intCast (-1)) j.val) (a 0 j))
        (determinant k (a.submatrix Fin.succ j.succAbove))

theorem eval_determinant (ctx : Lean.RArray ℝ) (k : ℕ) (a : Matrix (Fin k) (Fin k) Expr) :
    (determinant k a).denote ctx = (a.map fun e => e.denote ctx).det := by
  induction k with
  | zero => simp [determinant, Expr.denote, Matrix.det_fin_zero]
  | succ k ih =>
    rw [determinant, eval_sumExpr, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.map_apply]
    split
    · rw [zero_of_literal (a := a 0 j) ctx ‹_›, mul_zero, zero_mul]
      exact Int.cast_zero
    · change ((-1 : ℤ) : ℝ)^j.val * (a 0 j).denote ctx *
        (determinant k (a.submatrix Fin.succ j.succAbove)).denote ctx = _
      rw [ih, Int.cast_neg, Int.cast_one]
      rfl

/-- Switching the coefficient test between `p` and `-p` records both signs. -/
def hasSign (negative : Bool) (k : ℕ) (a : Matrix (Fin k) (Fin k) Expr) : Bool :=
  let e := determinant k a
  positivePolynomial (if negative then .neg e else e).toPoly

theorem hasSign_sound {negative : Bool} {k : ℕ} (a : Matrix (Fin k) (Fin k) Expr)
    (ctx : Lean.RArray ℝ) (pos : ∀ i, 0 < ctx.get i) (h : hasSign negative k a = true) :
    if negative then (a.map fun e => e.denote ctx).det < 0 else 0 < (a.map fun e => e.denote ctx).det := by
  cases negative
  · exact (eval_determinant ctx k a) ▸ positive_of_check ctx pos _ h
  · have hh := positive_of_check ctx pos (.neg (determinant k a)) h
    change 0 < -((determinant k a).denote ctx) at hh
    exact (eval_determinant ctx k a) ▸ neg_pos.mp hh

end LinePackings.Certificates.StressMinor
