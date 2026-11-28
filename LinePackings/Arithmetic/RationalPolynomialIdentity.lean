module

public import Init.Grind.Ring.CommSolver
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Reflecting rational polynomial identities into integer coefficient comparisons -/

@[expose] public section

namespace LinePackings.RationalPolynomialIdentity
open Lean.Grind.CommRing

structure Form where
  numerator : Expr
  denominator : ℕ
  positive : 0 < denominator

def constant (n : ℤ) (d : ℕ) (h : 0 < d := by decide) : Form := ⟨.intCast n,d,h⟩
def variableAt (i : ℕ) : Form := ⟨.var i,1,by decide⟩

def timesNat (e : Expr) (n : ℕ) : Expr := if n = 1 then e else .mul e (.natCast n)

def add (a b : Form) : Form :=
  let d := Nat.lcm a.denominator b.denominator
  ⟨.add (timesNat a.numerator (d/a.denominator)) (timesNat b.numerator (d/b.denominator)),
    d,Nat.lcm_pos a.positive b.positive⟩

def mul (a b : Form) : Form :=
  ⟨.mul a.numerator b.numerator,a.denominator*b.denominator,Nat.mul_pos a.positive b.positive⟩
def neg (a : Form) : Form := ⟨.neg a.numerator,a.denominator,a.positive⟩
def sub (a b : Form) : Form := add a (neg b)
def pow (a : Form) (n : ℕ) : Form := ⟨.pow a.numerator n,a.denominator^n,Nat.pow_pos a.positive⟩

noncomputable def eval (ctx : Lean.RArray ℝ) (p : Form) : ℝ := p.numerator.denote ctx / p.denominator

theorem eval_constant (ctx : Lean.RArray ℝ) (n : ℤ) (d : ℕ) (h) :
    eval ctx (constant n d h) = (n:ℝ)/d := rfl

theorem eval_variable (ctx : Lean.RArray ℝ) (i : ℕ) : eval ctx (variableAt i) = ctx.get i := by
  change ctx.get i / (1:ℕ) = _
  simp

private theorem denote_timesNat (ctx : Lean.RArray ℝ) (a : Expr) (d : ℕ) :
    (timesNat a d).denote ctx = a.denote ctx * d := by
  unfold timesNat
  split
  next hd => simp [hd]
  next => rfl

private theorem rescale (x : ℝ) {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (h : d ∣ n) :
    x * (n/d : ℕ) / n = x/d := by
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hd.ne')).mpr
  rw [mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel h]

theorem eval_add (ctx : Lean.RArray ℝ) (a b : Form) : eval ctx (add a b) = eval ctx a + eval ctx b := by
  let d := Nat.lcm a.denominator b.denominator
  have hd := Nat.lcm_pos a.positive b.positive
  change ((timesNat a.numerator (d/a.denominator)).denote ctx + (timesNat b.numerator (d/b.denominator)).denote ctx)/d = _
  rw [denote_timesNat,denote_timesNat,add_div,rescale _ a.positive hd (Nat.dvd_lcm_left ..),
    rescale _ b.positive hd (Nat.dvd_lcm_right ..)]
  rfl

theorem eval_mul (ctx : Lean.RArray ℝ) (a b : Form) : eval ctx (mul a b) = eval ctx a * eval ctx b := by
  change (a.numerator.denote ctx*b.numerator.denote ctx)/(a.denominator*b.denominator : ℕ) = _ / _ * (_ / _)
  rw [Nat.cast_mul,div_mul_div_comm]

theorem eval_neg (ctx : Lean.RArray ℝ) (a : Form) : eval ctx (neg a) = -eval ctx a := by
  change -a.numerator.denote ctx/a.denominator = -(_ / _)
  rw [neg_div]

theorem eval_sub (ctx : Lean.RArray ℝ) (a b : Form) : eval ctx (sub a b) = eval ctx a - eval ctx b := by
  simp only [sub,eval_add,eval_neg,sub_eq_add_neg]

theorem eval_pow (ctx : Lean.RArray ℝ) (a : Form) (n : ℕ) : eval ctx (pow a n) = eval ctx a ^ n := by
  change a.numerator.denote ctx ^ n / (a.denominator^n : ℕ) = (_ / _)^n
  rw [Nat.cast_pow,div_pow]

def agrees (a b : Form) : Bool :=
  (timesNat a.numerator b.denominator).toPoly == (timesNat b.numerator a.denominator).toPoly

theorem eval_eq_of_agrees (ctx : Lean.RArray ℝ) (a b : Form) (h : agrees a b = true) :
    eval ctx a = eval ctx b := by
  have he := Expr.eq_of_toPoly_eq ctx (timesNat a.numerator b.denominator)
    (timesNat b.numerator a.denominator) h
  rw [denote_timesNat,denote_timesNat] at he
  exact (div_eq_div_iff (Nat.cast_ne_zero.mpr a.positive.ne') (Nat.cast_ne_zero.mpr b.positive.ne')).mpr he

def context (a b s : ℝ) : Lean.RArray ℝ := .branch 1 (.leaf a) (.branch 2 (.leaf b) (.leaf s))
theorem context_zero (a b s : ℝ) : (context a b s).get 0 = a := rfl
theorem context_one (a b s : ℝ) : (context a b s).get 1 = b := rfl
theorem context_two (a b s : ℝ) : (context a b s).get 2 = s := rfl

end LinePackings.RationalPolynomialIdentity
