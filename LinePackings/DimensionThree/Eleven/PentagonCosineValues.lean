module

public import LinePackings.DimensionThree.Eleven.PentagonTrigonometry
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact scalar-product cosine tables for two staggered pentagons -/

@[expose] public section

namespace LinePackings

noncomputable def pentagonEvenCosines : Matrix (Fin 5) (Fin 5) ℝ :=
  let q := (Real.sqrt 5-1)/4
  let v := (1+Real.sqrt 5)/4
  !![1,q,-v,-v,q; q,1,q,-v,-v; -v,q,1,q,-v; -v,-v,q,1,q; q,-v,-v,q,1]

noncomputable def pentagonOddCosines : Matrix (Fin 5) (Fin 5) ℝ :=
  let q := (Real.sqrt 5-1)/4
  let v := (1+Real.sqrt 5)/4
  !![v,-q,-1,-q,v; v,v,-q,-1,-q; -q,v,v,-q,-1;
    -1,-q,v,v,-q; -q,-1,-q,v,v]

theorem pentagon_even_cosine_values (i j : Fin 5) :
    Real.cos (2*(i : ℝ)*Real.pi/5-2*(j : ℝ)*Real.pi/5) = pentagonEvenCosines i j := by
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
  ring_nf at h2 h4 h6 h8 hn2 hn4 hn6
  fin_cases i <;> fin_cases j <;> norm_num [pentagonEvenCosines]
  all_goals ring_nf
  all_goals simp only [h2,h4,h6,h8,hn2,hn4,hn6]

theorem pentagon_odd_cosine_values (i j : Fin 5) :
    Real.cos (2*(i : ℝ)*Real.pi/5-(2*(j : ℝ)+1)*Real.pi/5) = pentagonOddCosines i j := by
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
  ring_nf at h1 h2 h3 h4 h5 h6 h7 h8 h9 hn1 hn3 hn5 hn7
  fin_cases i <;> fin_cases j <;> norm_num [pentagonOddCosines]
  all_goals ring_nf
  all_goals simp only [h1,h2,h3,h4,h5,h6,h7,h8,h9,hn1,hn3,hn5,hn7]
  all_goals ring

end LinePackings
