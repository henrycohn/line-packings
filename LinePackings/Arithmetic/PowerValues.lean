module

public import LinePackings.Arithmetic.PowerKernels
import Mathlib.Tactic.Ring

/-!
# Exact real-part power polynomials through degree fourteen
Every identity is proved in Lean.
-/

@[expose] public section

namespace LinePackings

theorem realPowerPolynomial_2 (s t : ℝ) :
    realPowerPolynomial 2 s t = (2)*s^2*t^0 + (-1)*s^0*t^1 := by
  rw [realPowerPolynomial_add_two 0, realPowerPolynomial_one, realPowerPolynomial_zero]
  ring

theorem realPowerPolynomial_3 (s t : ℝ) :
    realPowerPolynomial 3 s t = (4)*s^3*t^0 + (-3)*s^1*t^1 := by
  rw [realPowerPolynomial_add_two 1, realPowerPolynomial_2, realPowerPolynomial_one]
  ring

theorem realPowerPolynomial_4 (s t : ℝ) :
    realPowerPolynomial 4 s t = (8)*s^4*t^0 + (-8)*s^2*t^1 + (1)*s^0*t^2 := by
  rw [realPowerPolynomial_add_two 2, realPowerPolynomial_3, realPowerPolynomial_2]
  ring

theorem realPowerPolynomial_5 (s t : ℝ) :
    realPowerPolynomial 5 s t = (16)*s^5*t^0 + (-20)*s^3*t^1 + (5)*s^1*t^2 := by
  rw [realPowerPolynomial_add_two 3, realPowerPolynomial_4, realPowerPolynomial_3]
  ring

theorem realPowerPolynomial_6 (s t : ℝ) :
    realPowerPolynomial 6 s t = (32)*s^6*t^0 + (-48)*s^4*t^1 + (18)*s^2*t^2 + (-1)*s^0*t^3 := by
  rw [realPowerPolynomial_add_two 4, realPowerPolynomial_5, realPowerPolynomial_4]
  ring

theorem realPowerPolynomial_7 (s t : ℝ) :
    realPowerPolynomial 7 s t = (64)*s^7*t^0 + (-112)*s^5*t^1 + (56)*s^3*t^2 + (-7)*s^1*t^3 := by
  rw [realPowerPolynomial_add_two 5, realPowerPolynomial_6, realPowerPolynomial_5]
  ring

theorem realPowerPolynomial_8 (s t : ℝ) :
    realPowerPolynomial 8 s t = (128)*s^8*t^0 + (-256)*s^6*t^1 + (160)*s^4*t^2 + (-32)*s^2*t^3 + (1)*s^0*t^4 := by
  rw [realPowerPolynomial_add_two 6, realPowerPolynomial_7, realPowerPolynomial_6]
  ring

theorem realPowerPolynomial_9 (s t : ℝ) :
    realPowerPolynomial 9 s t = (256)*s^9*t^0 + (-576)*s^7*t^1 + (432)*s^5*t^2 + (-120)*s^3*t^3 + (9)*s^1*t^4 := by
  rw [realPowerPolynomial_add_two 7, realPowerPolynomial_8, realPowerPolynomial_7]
  ring

theorem realPowerPolynomial_10 (s t : ℝ) :
    realPowerPolynomial 10 s t = (512)*s^10*t^0 + (-1280)*s^8*t^1 + (1120)*s^6*t^2 + (-400)*s^4*t^3 + (50)*s^2*t^4 + (-1)*s^0*t^5 := by
  rw [realPowerPolynomial_add_two 8, realPowerPolynomial_9, realPowerPolynomial_8]
  ring

theorem realPowerPolynomial_11 (s t : ℝ) :
    realPowerPolynomial 11 s t = (1024)*s^11*t^0 + (-2816)*s^9*t^1 + (2816)*s^7*t^2 + (-1232)*s^5*t^3 + (220)*s^3*t^4 + (-11)*s^1*t^5 := by
  rw [realPowerPolynomial_add_two 9, realPowerPolynomial_10, realPowerPolynomial_9]
  ring

theorem realPowerPolynomial_12 (s t : ℝ) :
    realPowerPolynomial 12 s t = (2048)*s^12*t^0 + (-6144)*s^10*t^1 + (6912)*s^8*t^2 + (-3584)*s^6*t^3 + (840)*s^4*t^4 + (-72)*s^2*t^5 + (1)*s^0*t^6 := by
  rw [realPowerPolynomial_add_two 10, realPowerPolynomial_11, realPowerPolynomial_10]
  ring

theorem realPowerPolynomial_13 (s t : ℝ) :
    realPowerPolynomial 13 s t = (4096)*s^13*t^0 + (-13312)*s^11*t^1 + (16640)*s^9*t^2 + (-9984)*s^7*t^3 + (2912)*s^5*t^4 + (-364)*s^3*t^5 + (13)*s^1*t^6 := by
  rw [realPowerPolynomial_add_two 11, realPowerPolynomial_12, realPowerPolynomial_11]
  ring

theorem realPowerPolynomial_14 (s t : ℝ) :
    realPowerPolynomial 14 s t = (8192)*s^14*t^0 + (-28672)*s^12*t^1 + (39424)*s^10*t^2 + (-26880)*s^8*t^3 + (9408)*s^6*t^4 + (-1568)*s^4*t^5 + (98)*s^2*t^6 + (-1)*s^0*t^7 := by
  rw [realPowerPolynomial_add_two 12, realPowerPolynomial_13, realPowerPolynomial_12]
  ring

end LinePackings
