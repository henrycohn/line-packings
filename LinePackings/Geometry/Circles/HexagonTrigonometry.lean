module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The regular hexagon and its three equatorial bisectors -/

public section

namespace LinePackings

theorem hexagon_cos (k : Fin 6) :
    Real.cos ((k : ℝ)*Real.pi/3) = ![1,1/2,-1/2,-1,-1/2,1/2] k := by
  have h2 : Real.cos (2*Real.pi/3) = -(1/2 : ℝ) := by
    rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have h4 : Real.cos (4*Real.pi/3) = -(1/2 : ℝ) := by
    rw [show 4*Real.pi/3 = Real.pi/3+Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have h5 : Real.cos (5*Real.pi/3) = (1/2 : ℝ) := by
    rw [show 5*Real.pi/3 = 2*Real.pi-Real.pi/3 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_three]
  fin_cases k <;> norm_num [Real.cos_pi_div_three, h2, h4, h5]

theorem hexagon_sin (k : Fin 6) :
    Real.sin ((k : ℝ)*Real.pi/3) =
      ![0,Real.sqrt 3/2,Real.sqrt 3/2,0,-Real.sqrt 3/2,-Real.sqrt 3/2] k := by
  have h2 : Real.sin (2*Real.pi/3) = Real.sqrt 3/2 := by
    rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have h4 : Real.sin (4*Real.pi/3) = -Real.sqrt 3/2 := by
    rw [show 4*Real.pi/3 = Real.pi/3+Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three, neg_div]
  have h5 : Real.sin (5*Real.pi/3) = -Real.sqrt 3/2 := by
    rw [show 5*Real.pi/3 = 2*Real.pi-Real.pi/3 by ring, Real.sin_two_pi_sub,
      Real.sin_pi_div_three, neg_div]
  fin_cases k <;> norm_num [Real.sin_pi_div_three, h2, h4, h5]

theorem equator_three_cos (k : Fin 3) :
    Real.cos ((2*(k : ℝ)+1)*Real.pi/6) = ![Real.sqrt 3/2,0,-Real.sqrt 3/2] k := by
  have h1 : 3*Real.pi/6 = Real.pi/2 := by ring
  have h2 : Real.cos (5*Real.pi/6) = -Real.sqrt 3/2 := by
    rw [show 5*Real.pi/6 = Real.pi-Real.pi/6 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_six, neg_div]
  fin_cases k <;> norm_num [Real.cos_pi_div_six, h1, h2]

theorem equator_three_sin (k : Fin 3) :
    Real.sin ((2*(k : ℝ)+1)*Real.pi/6) = ![1/2,1,1/2] k := by
  have h1 : 3*Real.pi/6 = Real.pi/2 := by ring
  have h2 : Real.sin (5*Real.pi/6) = (1/2 : ℝ) := by
    rw [show 5*Real.pi/6 = Real.pi-Real.pi/6 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_six]
  fin_cases k <;> norm_num [Real.sin_pi_div_six, h1, h2]

theorem sector_cos_lower {φ : ℝ} (hφ0 : 0 ≤ φ) (hφhi : φ ≤ Real.pi/6) :
    Real.sqrt 3/2 ≤ Real.cos φ := by
  simpa only [Real.cos_pi_div_six] using Real.cos_le_cos_of_nonneg_of_le_pi hφ0
    (show Real.pi/6 ≤ Real.pi by linarith only [Real.pi_pos]) hφhi

theorem hexagon_cos_abs_le {φ : ℝ} (hφ0 : 0 ≤ φ) (hφhi : φ ≤ Real.pi/6)
    (k : Fin 6) : |Real.cos (φ-(k : ℝ)*Real.pi/3)| ≤ Real.cos φ := by
  have hsin : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0
    (by linarith only [hφhi, Real.pi_pos])
  have hsqrt : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hcos : 0 ≤ Real.cos φ := (by positivity : (0 : ℝ) ≤ Real.sqrt 3/2).trans
    (sector_cos_lower hφ0 hφhi)
  have hgap := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ Real.pi/6-φ by linarith only [hφhi])
    (show Real.pi/6-φ ≤ Real.pi by linarith only [hφ0, Real.pi_pos])
  rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six] at hgap
  rw [Real.cos_sub, hexagon_cos, hexagon_sin, abs_le]
  fin_cases k <;> norm_num
  all_goals
    first
    | exact hcos
    | constructor <;> nlinarith only [hgap, hcos, mul_nonneg hsin hsqrt]

end LinePackings
