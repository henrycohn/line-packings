module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact certificates for univariate algebraic calculations

Coefficient lists are in increasing degree order and are interpreted using
Mathlib's `Polynomial.ofCoeffList`. The executable operations below merely
provide coefficient arithmetic for kernel-checked certificate equalities.
An identity modulo a polynomial is checked by supplying the quotient; neither
irreducibility nor a trusted polynomial-division algorithm is needed.
-/

@[expose] public section

namespace LinePackings
namespace PolynomialCertificate

def add (p q : List ℚ) : List ℚ :=
  List.zipWithAll (fun a b => a.getD 0 + b.getD 0) p q

def neg (p : List ℚ) : List ℚ := p.map (- ·)

def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => add (q.map (a * ·)) (0 :: mul p q)

def pow (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => mul p (pow p n)

def isZero (p : List ℚ) : Bool := p.all (· == 0)

noncomputable def value (p : List ℚ) (x : ℝ) : ℝ :=
  (Polynomial.ofCoeffList p).eval₂ (Rat.castHom ℝ) x

@[simp] theorem value_nil (x : ℝ) : value [] x = 0 := by
  simp [value]

theorem value_cons (a : ℚ) (p : List ℚ) (x : ℝ) :
    value (a :: p) x = a + x * value p x := by
  simp [value, Polynomial.ofCoeffList_cons]

@[simp] theorem value_singleton (a : ℚ) (x : ℝ) : value [a] x = a := by
  simp [value_cons]

@[simp] theorem value_variable (x : ℝ) : value [0,1] x = x := by
  simp [value_cons]

@[simp] theorem value_add (p q : List ℚ) (x : ℝ) :
    value (add p q) x = value p x + value q x := by
  simp [value, add]

@[simp] theorem value_neg (p : List ℚ) (x : ℝ) :
    value (neg p) x = -value p x := by
  simp [value, neg]

private theorem polynomial_mul (p q : List ℚ) :
    Polynomial.ofCoeffList (mul p q) =
      Polynomial.ofCoeffList p * Polynomial.ofCoeffList q := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    simp only [mul, add, Polynomial.ofCoeffList_zipWithAll_add,
      Polynomial.ofCoeffList_map_mul, Polynomial.ofCoeffList_cons, ih, map_zero, zero_add]
    ring

@[simp] theorem value_mul (p q : List ℚ) (x : ℝ) :
    value (mul p q) x = value p x * value q x := by
  simp [value, polynomial_mul]

@[simp] theorem value_pow (p : List ℚ) (n : ℕ) (x : ℝ) :
    value (pow p n) x = value p x ^ n := by
  induction n with
  | zero => simp [pow, value_cons]
  | succ n ih => simp [pow, ih, pow_succ, mul_comm]

theorem value_eq_zero_of_isZero {p : List ℚ} (h : isZero p = true) (x : ℝ) :
    value p x = 0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [value_cons, h.1, ih h.2]
    simp

/-- A literal quotient is a certificate, not an assumption about the root.
The caller proves the finite coefficient test by ordinary kernel reduction. -/
theorem value_eq_zero_of_certificate (p divisor quotient : List ℚ) (x : ℝ)
    (hcheck : isZero (add p (neg (mul divisor quotient))) = true)
    (hroot : value divisor x = 0) : value p x = 0 := by
  have h := value_eq_zero_of_isZero hcheck x
  simpa [hroot] using h

/-- Horner interval evaluation on a nonnegative parameter interval. -/
def interval : List ℚ → ℚ → ℚ → ℚ × ℚ
  | [], _, _ => (0, 0)
  | a :: p, l, u =>
    let b := interval p l u
    (a + min (l*b.1) (u*b.1), a + max (l*b.2) (u*b.2))

private theorem between_products {l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) (v : ℝ) :
    min (l*v) (u*v) ≤ x*v ∧ x*v ≤ max (l*v) (u*v) := by
  by_cases hv : 0 ≤ v
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl hv),
      (mul_le_mul_of_nonneg_right hu hv).trans (le_max_right _ _)⟩
  · have hv' : v ≤ 0 := (lt_of_not_ge hv).le
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu hv'),
      (mul_le_mul_of_nonpos_right hl hv').trans (le_max_left _ _)⟩

theorem value_mem_interval (p : List ℚ) (l u : ℚ) (x : ℝ)
    (hl : 0 ≤ l) (hxl : (l : ℝ) ≤ x) (hxu : x ≤ (u : ℝ)) :
    ((interval p l u).1 : ℝ) ≤ value p x ∧
      value p x ≤ ((interval p l u).2 : ℝ) := by
  have hx : 0 ≤ x := (by exact_mod_cast hl : (0 : ℝ) ≤ l).trans hxl
  induction p with
  | nil => simp [interval]
  | cons a p ih =>
    obtain ⟨hlo, hhi⟩ := ih
    have hleft := (between_products hxl hxu ((interval p l u).1 : ℝ)).1
    have hright := (between_products hxl hxu ((interval p l u).2 : ℝ)).2
    simp only [interval, value_cons, Rat.cast_add, Rat.cast_min, Rat.cast_max,
      Rat.cast_mul]
    exact ⟨add_le_add (le_refl _) (hleft.trans (mul_le_mul_of_nonneg_left hlo hx)),
      add_le_add (le_refl _) ((mul_le_mul_of_nonneg_left hhi hx).trans hright)⟩

end PolynomialCertificate
end LinePackings
