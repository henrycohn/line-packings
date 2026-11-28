module

public import LinePackings.DimensionThree.Twelve.IsolationData
public import LinePackings.Geometry.PositiveStress
public import LinePackings.DimensionThree.Twelve.Rhombicuboctahedron
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The positive stress of the actual twelve-line construction -/

@[expose] public section

namespace LinePackings
namespace TwelveStress

open TwelveIsolationData

noncomputable def raw : Configuration 3 12 := fun i =>
  WithLp.toLp 2 (fun k => (points0 i k : ℝ)+(points1 i k : ℝ)*Real.sqrt 2)

noncomputable def radius : ℝ := Real.sqrt ((1+Real.sqrt 2)^2+2)

noncomputable def sign (e : Fin 24) : ℝ := edgeSign e

noncomputable def weight (e : Fin 24) : ℝ :=
  if (edgeLeft e).val/4 = (edgeRight e).val/4 then 2-Real.sqrt 2/2 else 1

theorem radius_pos : 0 < radius := by unfold radius; positivity

theorem radius_sq : radius^2 = 5+2*Real.sqrt 2 := by
  rw [radius, Real.sq_sqrt (by positivity)]
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith only [hs]

theorem raw_eq_scaled (i : Fin 12) : raw i = radius • rhombicuboctahedralLines i := by
  have hr : radius ≠ 0 := radius_pos.ne'
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [raw, radius, rhombicuboctahedralLines, points0, points1, vector3,
      PiLp.smul_apply, ← mul_assoc, mul_inv_cancel₀ (show
        Real.sqrt ((1+Real.sqrt 2)^2+2) ≠ 0 from hr)]

theorem raw_norm (i : Fin 12) : ‖raw i‖ = radius := by
  rw [raw_eq_scaled, norm_smul, rhombicuboctahedralLines_unit, mul_one,
    Real.norm_eq_abs, abs_of_pos radius_pos]

theorem sign_eq (e : Fin 24) : sign e = 1 ∨ sign e = -1 := by
  fin_cases e <;> norm_num [sign, edgeSign]

theorem endpoints_ne (e : Fin 24) : edgeLeft e ≠ edgeRight e := by
  fin_cases e <;> decide

theorem contact (e : Fin 24) :
    sign e*inner ℝ (raw (edgeLeft e)) (raw (edgeRight e)) = 3+2*Real.sqrt 2 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases e <;>
    norm_num [sign, edgeSign, edgeLeft, edgeRight, raw, points0, points1,
      PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ] <;>
    nlinarith only [hs]

theorem weight_ge_one (e : Fin 24) : 1 ≤ weight e := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  unfold weight
  split_ifs <;> nlinarith only [hs, hp]

theorem degree (i : Fin 12) :
    stressDegree edgeLeft edgeRight weight i = 6-Real.sqrt 2 := by
  fin_cases i <;>
    norm_num [stressDegree, weight, edgeLeft, edgeRight, Fin.sum_univ_succ] <;> ring

private theorem equilibrium_0 :
    stressNeighbor raw edgeLeft edgeRight sign weight 0 = (2+Real.sqrt 2) • raw 0 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  ext k
  fin_cases k <;>
    norm_num [stressNeighbor, weight, sign, edgeSign, edgeLeft, edgeRight,
      raw, points0, points1, Fin.sum_univ_succ, PiLp.smul_apply] <;>
    nlinarith only [hs]

private theorem equilibrium_1 :
    stressNeighbor raw edgeLeft edgeRight sign weight 1 = (2+Real.sqrt 2) • raw 1 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  ext k
  fin_cases k <;>
    norm_num [stressNeighbor, weight, sign, edgeSign, edgeLeft, edgeRight,
      raw, points0, points1, Fin.sum_univ_succ, PiLp.smul_apply] <;>
    nlinarith only [hs]

private theorem equilibrium_2 :
    stressNeighbor raw edgeLeft edgeRight sign weight 2 = (2+Real.sqrt 2) • raw 2 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  ext k
  fin_cases k <;>
    norm_num [stressNeighbor, weight, sign, edgeSign, edgeLeft, edgeRight,
      raw, points0, points1, Fin.sum_univ_succ, PiLp.smul_apply] <;>
    nlinarith only [hs]

private theorem equilibrium_3 :
    stressNeighbor raw edgeLeft edgeRight sign weight 3 = (2+Real.sqrt 2) • raw 3 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  ext k
  fin_cases k <;>
    norm_num [stressNeighbor, weight, sign, edgeSign, edgeLeft, edgeRight,
      raw, points0, points1, Fin.sum_univ_succ, PiLp.smul_apply] <;>
    nlinarith only [hs]

private theorem equilibrium_4 :
    stressNeighbor raw edgeLeft edgeRight sign weight 4 = (2+Real.sqrt 2) • raw 4 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  ext k
  fin_cases k <;>
    norm_num [stressNeighbor, weight, sign, edgeSign, edgeLeft, edgeRight,
      raw, points0, points1, Fin.sum_univ_succ, PiLp.smul_apply] <;>
    nlinarith only [hs]

private theorem equilibrium_5 :
    stressNeighbor raw edgeLeft edgeRight sign weight 5 = (2+Real.sqrt 2) • raw 5 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  ext k
  fin_cases k <;>
    norm_num [stressNeighbor, weight, sign, edgeSign, edgeLeft, edgeRight,
      raw, points0, points1, Fin.sum_univ_succ, PiLp.smul_apply] <;>
    nlinarith only [hs]

private theorem equilibrium_6 :
    stressNeighbor raw edgeLeft edgeRight sign weight 6 = (2+Real.sqrt 2) • raw 6 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  ext k
  fin_cases k <;>
    norm_num [stressNeighbor, weight, sign, edgeSign, edgeLeft, edgeRight,
      raw, points0, points1, Fin.sum_univ_succ, PiLp.smul_apply] <;>
    nlinarith only [hs]

private theorem equilibrium_7 :
    stressNeighbor raw edgeLeft edgeRight sign weight 7 = (2+Real.sqrt 2) • raw 7 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  ext k
  fin_cases k <;>
    norm_num [stressNeighbor, weight, sign, edgeSign, edgeLeft, edgeRight,
      raw, points0, points1, Fin.sum_univ_succ, PiLp.smul_apply] <;>
    nlinarith only [hs]

private theorem equilibrium_8 :
    stressNeighbor raw edgeLeft edgeRight sign weight 8 = (2+Real.sqrt 2) • raw 8 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  ext k
  fin_cases k <;>
    norm_num [stressNeighbor, weight, sign, edgeSign, edgeLeft, edgeRight,
      raw, points0, points1, Fin.sum_univ_succ, PiLp.smul_apply] <;>
    nlinarith only [hs]

private theorem equilibrium_9 :
    stressNeighbor raw edgeLeft edgeRight sign weight 9 = (2+Real.sqrt 2) • raw 9 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  ext k
  fin_cases k <;>
    norm_num [stressNeighbor, weight, sign, edgeSign, edgeLeft, edgeRight,
      raw, points0, points1, Fin.sum_univ_succ, PiLp.smul_apply] <;>
    nlinarith only [hs]

private theorem equilibrium_10 :
    stressNeighbor raw edgeLeft edgeRight sign weight 10 = (2+Real.sqrt 2) • raw 10 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  ext k
  fin_cases k <;>
    norm_num [stressNeighbor, weight, sign, edgeSign, edgeLeft, edgeRight,
      raw, points0, points1, Fin.sum_univ_succ, PiLp.smul_apply] <;>
    nlinarith only [hs]

private theorem equilibrium_11 :
    stressNeighbor raw edgeLeft edgeRight sign weight 11 = (2+Real.sqrt 2) • raw 11 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  ext k
  fin_cases k <;>
    norm_num [stressNeighbor, weight, sign, edgeSign, edgeLeft, edgeRight,
      raw, points0, points1, Fin.sum_univ_succ, PiLp.smul_apply] <;>
    nlinarith only [hs]

theorem equilibrium (i : Fin 12) :
    stressNeighbor raw edgeLeft edgeRight sign weight i = (2+Real.sqrt 2) • raw i := by
  fin_cases i
  · exact equilibrium_0
  · exact equilibrium_1
  · exact equilibrium_2
  · exact equilibrium_3
  · exact equilibrium_4
  · exact equilibrium_5
  · exact equilibrium_6
  · exact equilibrium_7
  · exact equilibrium_8
  · exact equilibrium_9
  · exact equilibrium_10
  · exact equilibrium_11


end TwelveStress
end LinePackings
