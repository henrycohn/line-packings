module

public import LinePackings.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact scalar identities for the ten-line construction -/

public section

namespace LinePackings

theorem coherence10_bounds : (17/25 : ℝ) < coherence10 ∧ coherence10 < 7/10 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)
  have hp := Real.sqrt_nonneg (33 : ℝ)
  unfold coherence10
  constructor <;> nlinarith only [hs, hp]

theorem coherence10_quadratic : 2*coherence10^2+3*coherence10-3 = 0 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)
  unfold coherence10
  nlinarith only [hs]

theorem latitude10_sq : latitude10^2 = 2*coherence10-1 :=
  Real.sq_sqrt (by linarith only [coherence10_bounds.1])

theorem radius10_sq : radius10^2 = 2-2*coherence10 :=
  Real.sq_sqrt (by linarith only [coherence10_bounds.2])

theorem latitude10_bounds : (3/5 : ℝ) < latitude10 ∧ latitude10 < coherence10 := by
  have ht : 0 ≤ latitude10 := Real.sqrt_nonneg _
  have hc := coherence10_bounds
  constructor
  · nlinarith only [latitude10_sq, ht, hc.1]
  · have hs : 0 < (1-coherence10)^2 := sq_pos_of_pos (by linarith only [hc.2])
    nlinarith only [latitude10_sq, ht, hc.1, hs]

theorem radius10_pos : 0 < radius10 :=
  Real.sqrt_pos.mpr (by linarith only [coherence10_bounds.2])

theorem radius10_sq_add_latitude10_sq : radius10^2+latitude10^2 = 1 := by
  rw [radius10_sq, latitude10_sq]
  ring

theorem radius10_mul_sqrt_three : radius10 * Real.sqrt 3 / 2 = coherence10 := by
  have h3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h : (radius10 * Real.sqrt 3 / 2)^2 = coherence10^2 := by
    calc
      _ = radius10^2 * (Real.sqrt 3)^2 / 4 := by ring
      _ = coherence10^2 := by rw [h3, radius10_sq]; nlinarith only [coherence10_quadratic]
  exact (sq_eq_sq₀
    (div_nonneg (mul_nonneg radius10_pos.le (Real.sqrt_nonneg _)) (by norm_num))
    (by linarith only [coherence10_bounds.1])).mp h

end LinePackings
