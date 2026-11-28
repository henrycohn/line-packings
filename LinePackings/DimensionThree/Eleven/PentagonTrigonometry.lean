module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Scalar-product bounds for two staggered regular pentagons -/

public section

namespace LinePackings

theorem cos_two_pi_div_five : Real.cos (2*Real.pi/5) = (Real.sqrt 5-1)/4 := by
  rw [show 2*Real.pi/5 = 2*(Real.pi/5) by ring, Real.cos_two_mul,
    Real.cos_pi_div_five]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem pentagon_even_cosine_bounds {i j : Fin 5} (hij : i ≠ j) :
    -(1+Real.sqrt 5)/4 ≤ Real.cos (2*(i : ℝ)*Real.pi/5-2*(j : ℝ)*Real.pi/5) ∧
      Real.cos (2*(i : ℝ)*Real.pi/5-2*(j : ℝ)*Real.pi/5) ≤ (Real.sqrt 5-1)/4 := by
  have h2 := cos_two_pi_div_five
  have h4 : Real.cos (4*Real.pi/5) = -(1+Real.sqrt 5)/4 := by
    rw [show 4*Real.pi/5 = Real.pi-Real.pi/5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five, neg_div]
  have h6 : Real.cos (6*Real.pi/5) = -(1+Real.sqrt 5)/4 := by
    rw [show 6*Real.pi/5 = Real.pi/5+Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_five, neg_div]
  have h8 : Real.cos (8*Real.pi/5) = (Real.sqrt 5-1)/4 := by
    rw [show 8*Real.pi/5 = 2*Real.pi-2*Real.pi/5 by ring, Real.cos_two_pi_sub, h2]
  have hn2 : Real.cos (-(2*Real.pi/5)) = (Real.sqrt 5-1)/4 := by rw [Real.cos_neg, h2]
  have hn4 : Real.cos (-(4*Real.pi/5)) = -(1+Real.sqrt 5)/4 := by rw [Real.cos_neg, h4]
  have hn6 : Real.cos (-(6*Real.pi/5)) = -(1+Real.sqrt 5)/4 := by rw [Real.cos_neg, h6]
  have hn8 : Real.cos (-(8*Real.pi/5)) = (Real.sqrt 5-1)/4 := by rw [Real.cos_neg, h8]
  ring_nf at h2 h4 h6 h8 hn2 hn4 hn6 hn8
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    norm_num
    ring_nf
    simp only [h2, h4, h6, h8, hn2, hn4, hn6]
    constructor <;> linarith only [Real.sqrt_nonneg (5 : ℝ)]

theorem pentagon_odd_cosine_le (i j : Fin 5) :
    Real.cos (2*(i : ℝ)*Real.pi/5-(2*(j : ℝ)+1)*Real.pi/5) ≤ (1+Real.sqrt 5)/4 := by
  have h2 := cos_two_pi_div_five
  have h4 : Real.cos (4*Real.pi/5) = -(1+Real.sqrt 5)/4 := by
    rw [show 4*Real.pi/5 = Real.pi-Real.pi/5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five, neg_div]
  have h6 : Real.cos (6*Real.pi/5) = -(1+Real.sqrt 5)/4 := by
    rw [show 6*Real.pi/5 = Real.pi/5+Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_five, neg_div]
  have h8 : Real.cos (8*Real.pi/5) = (Real.sqrt 5-1)/4 := by
    rw [show 8*Real.pi/5 = 2*Real.pi-2*Real.pi/5 by ring, Real.cos_two_pi_sub, h2]
  have h1 := Real.cos_pi_div_five
  have h3 : Real.cos (3*Real.pi/5) = -(Real.sqrt 5-1)/4 := by
    rw [show 3*Real.pi/5 = Real.pi-2*Real.pi/5 by ring, Real.cos_pi_sub,
      cos_two_pi_div_five, neg_div]
  have h5 : Real.cos (5*Real.pi/5) = -1 := by
    rw [show 5*Real.pi/5 = Real.pi by ring, Real.cos_pi]
  have h7 : Real.cos (7*Real.pi/5) = -(Real.sqrt 5-1)/4 := by
    rw [show 7*Real.pi/5 = 2*Real.pi/5+Real.pi by ring, Real.cos_add_pi,
      cos_two_pi_div_five, neg_div]
  have h9 : Real.cos (9*Real.pi/5) = (1+Real.sqrt 5)/4 := by
    rw [show 9*Real.pi/5 = 2*Real.pi-Real.pi/5 by ring, Real.cos_two_pi_sub, h1]
  have hn1 : Real.cos (-(Real.pi/5)) = (1+Real.sqrt 5)/4 := by rw [Real.cos_neg, h1]
  have hn3 : Real.cos (-(3*Real.pi/5)) = -(Real.sqrt 5-1)/4 := by rw [Real.cos_neg, h3]
  have hn5 : Real.cos (-(5*Real.pi/5)) = -1 := by rw [Real.cos_neg, h5]
  have hn7 : Real.cos (-(7*Real.pi/5)) = -(Real.sqrt 5-1)/4 := by rw [Real.cos_neg, h7]
  have hn9 : Real.cos (-(9*Real.pi/5)) = (1+Real.sqrt 5)/4 := by rw [Real.cos_neg, h9]
  ring_nf at h1 h2 h3 h4 h5 h6 h7 h8 h9 hn1 hn3 hn5 hn7 hn9
  fin_cases i <;> fin_cases j
  all_goals norm_num
  all_goals ring_nf
  all_goals try simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, hn1, hn3, hn5, hn7]
  all_goals linarith only [Real.sqrt_nonneg (5 : ℝ)]

end LinePackings
