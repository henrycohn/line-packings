module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive Chebyshev kernels on the unit circle

The first-kind Chebyshev kernel is the real Gram kernel of complex powers.
The unit equation gives the recurrence algebraically, so neither harmonic
analysis nor a choice of angular coordinates is required.
-/

public section

namespace LinePackings

open Polynomial Polynomial.Chebyshev
open scoped ComplexConjugate

theorem chebyshev_eval_re_pow_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    (T ℝ (n : ℤ)).eval z.re = (z^n).re := by
  have hconj : z*conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hrec (k : ℕ) : (z^(k+2)).re + (z^k).re = 2*z.re*(z^(k+1)).re := by
    have h : z^(k+2)+z^k = ((2*z.re : ℝ) : ℂ)*z^(k+1) := by
      calc
        z^(k+2)+z^k = z^k*(z*z+1) := by ring
        _ = z^k*(z*(z+conj z)) := by congr 1; rw [mul_add, hconj]
        _ = _ := by rw [Complex.add_conj]; ring
    have hr := congrArg Complex.re h
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hr
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n hn hn1 =>
    simp only [Nat.cast_add, Nat.cast_ofNat, T_add_two, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    have hn1' : (T ℝ ((n : ℤ)+1)).eval z.re = (z^(n+1)).re := by simpa using hn1
    rw [hn, hn1']
    linarith only [hrec n]

theorem chebyshev_inner_complex_pow {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (n : ℕ) :
    (T ℝ (n : ℤ)).eval (inner ℝ z w) = inner ℝ (z^n) (w^n) := by
  have hunit : ‖w*conj z‖ = 1 := by simp only [norm_mul, Complex.norm_conj, hz, hw, one_mul]
  rw [Complex.inner, chebyshev_eval_re_pow_of_norm_one hunit,
    Complex.inner, mul_pow, map_pow]

theorem sum_chebyshev_inner_complex_nonneg {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (n : ℕ) :
    0 ≤ ∑ i, ∑ j, (T ℝ (n : ℤ)).eval (inner ℝ (z i) (z j)) := by
  simp_rw [chebyshev_inner_complex_pow (hz _) (hz _)]
  have h : 0 ≤ inner ℝ (∑ i, z i^n) (∑ j, z j^n) := real_inner_self_nonneg
  rw [sum_inner] at h
  simpa only [inner_sum] using h

end LinePackings
