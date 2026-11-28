module

public import LinePackings.Arithmetic.LegendreKernels
public import LinePackings.Arithmetic.RationalPolynomialIdentity

/-! # Checking a Legendre addition formula by its integer coefficients -/

@[expose] public section
namespace LinePackings.LegendreCertificate
open RationalPolynomialIdentity

abbrev Coefficients := List (ℕ × ℚ)

def scalar (r : ℚ) : Form := constant r.num r.den r.den_pos
def one : Form := constant 1 1

def polynomial : Coefficients → Form → Form
  | [], _ => constant 0 1
  | (k,r)::rest,x => add (mul (scalar r) (pow x k)) (polynomial rest x)

noncomputable def value : Coefficients → ℝ → ℝ
  | [], _ => 0
  | (k,r)::rest,x => (r:ℝ)*x^k + value rest x

theorem eval_scalar (ctx : Lean.RArray ℝ) (r : ℚ) : eval ctx (scalar r) = (r:ℝ) := by
  rw [scalar,eval_constant,Rat.cast_def]

theorem eval_polynomial (ctx : Lean.RArray ℝ) (cs : Coefficients) (x : Form) :
    eval ctx (polynomial cs x) = value cs (eval ctx x) := by
  induction cs with
  | nil => simp [polynomial,value,eval_constant]
  | cons c cs ih =>
    rcases c with ⟨k,r⟩
    simp only [polynomial,value,eval_add,eval_mul,eval_scalar,eval_pow,ih]

def legendre : ℕ → Form → Form
  | 0, _ => one
  | 1, x => x
  | n+2, x => mul (constant 1 (n+2) (by omega))
      (sub (mul (mul (constant (2*n+3 : ℕ) 1) x) (legendre (n+1) x))
        (mul (constant (n+1 : ℕ) 1) (legendre n x)))

theorem eval_legendre (ctx : Lean.RArray ℝ) (n : ℕ) (x : Form) :
    eval ctx (legendre n x) = legendreValue n (eval ctx x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [legendre,one,eval_constant,legendreValue_zero]
  | one => simp [legendre,legendreValue_one]
  | more n h h' =>
    simp only [legendre,eval_mul,eval_sub,eval_constant,h,h',legendreValue_add_two,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one,div_one]

def realPower : ℕ → Form → Form → Form
  | 0, _, _ => one
  | 1, s, _ => s
  | n+2,s,t => sub (mul (mul (constant 2 1) s) (realPower (n+1) s t)) (mul t (realPower n s t))

theorem eval_realPower (ctx : Lean.RArray ℝ) (m : ℕ) (s t : Form) :
    eval ctx (realPower m s t) = realPowerPolynomial m (eval ctx s) (eval ctx t) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [realPower,one,eval_constant,realPowerPolynomial_zero]
  | one => simp [realPower,realPowerPolynomial_one]
  | more n h h' =>
    simp only [realPower,eval_mul,eval_sub,eval_constant,h,h',realPowerPolynomial_add_two,
      Nat.cast_one,Int.cast_ofNat,div_one]

def sumForms : (n : ℕ) → (Fin n → Form) → Form
  | 0,_ => constant 0 1
  | n+1,f => add (f 0) (sumForms n fun i => f i.succ)

theorem eval_sumForms (ctx : Lean.RArray ℝ) (n : ℕ) (f : Fin n → Form) :
    eval ctx (sumForms n f) = ∑ i, eval ctx (f i) := by
  induction n with
  | zero => simp [sumForms,eval_constant]
  | succ n ih => rw [sumForms,eval_add,ih,Fin.sum_univ_succ]

structure Row where
  weight : ℚ
  nonnegative : 0 ≤ weight
  coefficients : Coefficients

def sides (k : ℕ) (r : Fin (k+1) → Row) : Form × Form :=
  let a := variableAt 0
  let b := variableAt 1
  let s := variableAt 2
  let d := mul (sub one (pow a 2)) (sub one (pow b 2))
  (legendre k (add s (mul a b)), sumForms (k+1) fun m =>
    mul (mul (mul (scalar (r m).weight)
      (polynomial (r m).coefficients a)) (polynomial (r m).coefficients b))
      (realPower m.val s d))

/-- A closed normalization check supplies the full addition formula at all
real arguments, and hence positivity on arbitrary finite weighted configurations. -/
theorem weighted_nonneg {k : ℕ} (r : Fin (k+1) → Row)
    (h : agrees (sides k r).1 (sides k r).2 = true)
    {ι : Type*} [Fintype ι] (X : ι → Space 3) (hu : ∀ i, ‖X i‖ = 1) (w : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, w i*w j*legendreValue k (inner ℝ (X i) (X j)) := by
  apply sum_weighted_legendre_nonneg_of_addition (fun m => value (r m).coefficients)
    (fun m => ((r m).weight : ℝ)) (fun m => Rat.cast_nonneg.mpr (r m).nonnegative) _ X hu w
  intro a b s
  have e := eval_eq_of_agrees (context a b s) _ _ h
  simpa only [sides,eval_legendre,eval_add,eval_mul,eval_variable,context_zero,context_one,
    context_two,eval_sumForms,eval_scalar,eval_constant,eval_polynomial,eval_realPower,eval_sub,eval_pow,
    one,Int.cast_one,Nat.cast_one,div_one] using e

/-- The coefficient of degree `k - 2*j` in the Legendre polynomial,
multiplied by the falling factorial for its `m`-th derivative. -/
def derivative (k m : ℕ) : Coefficients := (List.range (k/2+1)).filterMap fun j =>
  let d := k-2*j
  if m ≤ d then
    let c : ℚ := (-1:ℚ)^j * k.choose j * (2*k-2*j).choose k * (d.factorial / (d-m).factorial : ℕ) / 2^k
    some (d-m,c)
  else none

def row (k : ℕ) (m : Fin (k+1)) : Row :=
  let a := (if m.val = 0 then 1 else 2) * (k-m.val).factorial
  let b := (k+m.val).factorial
  ⟨(a:ℚ)/b,div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),derivative k m.val⟩

def check (k : ℕ) : Bool :=
  let pair := sides k (row k)
  agrees pair.1 pair.2

theorem weighted_nonneg_of_check (k : ℕ) (h : check k = true)
    {ι : Type*} [Fintype ι] (X : ι → Space 3) (hu : ∀ i, ‖X i‖ = 1) (w : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, w i*w j*legendreValue k (inner ℝ (X i) (X j)) :=
  weighted_nonneg (row k) h X hu w

end LinePackings.LegendreCertificate
