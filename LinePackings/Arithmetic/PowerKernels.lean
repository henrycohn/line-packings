module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-part power polynomials and positive complex kernels

The literal recurrence `T₀=1`, `T₁=s`, `Tₘ₊₂=2sTₘ₊₁-tTₘ`
evaluates to the real part of a complex power when `s = re z` and
`t = normSq z`. It therefore gives a positive kernel without choosing
angles, dividing by a radius, or excluding the zero complex number.
-/

@[expose] public section

namespace LinePackings

open scoped ComplexConjugate

noncomputable def realPowerPolynomial : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, s, _ => s
  | n+2, s, t => 2*s*realPowerPolynomial (n+1) s t - t*realPowerPolynomial n s t

theorem realPowerPolynomial_zero (s t : ℝ) : realPowerPolynomial 0 s t = 1 := rfl

theorem realPowerPolynomial_one (s t : ℝ) : realPowerPolynomial 1 s t = s := rfl

theorem realPowerPolynomial_add_two (n : ℕ) (s t : ℝ) :
    realPowerPolynomial (n+2) s t =
      2*s*realPowerPolynomial (n+1) s t - t*realPowerPolynomial n s t := rfl

theorem realPowerPolynomial_eq_re_pow (z : ℂ) (n : ℕ) :
    realPowerPolynomial n z.re (Complex.normSq z) = (z^n).re := by
  have hrec (k : ℕ) : (z^(k+2)).re + Complex.normSq z * (z^k).re =
      2*z.re*(z^(k+1)).re := by
    have h : z^(k+2) + (Complex.normSq z : ℂ)*z^k =
        ((2*z.re : ℝ):ℂ)*z^(k+1) := by
      calc
        _ = z^k*(z*z+z*conj z) := by rw [Complex.mul_conj]; ring
        _ = z^k*(z*(z+conj z)) := by ring
        _ = _ := by rw [Complex.add_conj]; ring
    have hr := congrArg Complex.re h
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hr
  induction n using Nat.twoStepInduction with
  | zero => simp only [realPowerPolynomial_zero, pow_zero, Complex.one_re]
  | one => simp only [realPowerPolynomial_one, pow_one]
  | more n hn hn1 =>
    rw [realPowerPolynomial_add_two, hn, hn1]
    linarith only [hrec n]

theorem realPowerPolynomial_inner (z w : ℂ) (n : ℕ) :
    realPowerPolynomial n (inner ℝ z w) (Complex.normSq z * Complex.normSq w) =
      inner ℝ (z^n) (w^n) := by
  rw [Complex.inner, Complex.inner]
  have hnorm : Complex.normSq (w*conj z) = Complex.normSq z*Complex.normSq w := by
    simp only [map_mul, Complex.normSq_conj, mul_comm]
  rw [← hnorm, realPowerPolynomial_eq_re_pow, mul_pow, map_pow]

theorem sum_weighted_realPowerPolynomial_nonneg {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (a : ι → ℝ) (n : ℕ) :
    0 ≤ ∑ i, ∑ j, a i*a j *
      realPowerPolynomial n (inner ℝ (z i) (z j))
        (Complex.normSq (z i)*Complex.normSq (z j)) := by
  simp_rw [realPowerPolynomial_inner]
  have h : 0 ≤ inner ℝ (∑ i, a i • z i^n) (∑ j, a j • z j^n) := real_inner_self_nonneg
  simpa only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    mul_assoc, mul_left_comm, mul_comm, real_inner_comm] using h

end LinePackings
