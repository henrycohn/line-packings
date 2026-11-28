module

public import LinePackings.Geometry.EquilateralQuadrilaterals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One-corner bounds for actual equal-side spherical quadrilaterals

The packing bound on the other diagonal and the proved four-vector Gram
identity bound a corner by twice the triangle contact angle. No convexity,
face realization or angle assignment is assumed.
-/

public section

namespace LinePackings

theorem equilateral_quadrilateral_corner_le_twice_triangle (X : Configuration 3 4)
    {c : ℝ} (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < c) (hc1 : c < 1)
    (h01 : inner ℝ (X 0) (X 1) = c) (h12 : inner ℝ (X 1) (X 2) = c)
    (h23 : inner ℝ (X 2) (X 3) = c) (h30 : inner ℝ (X 3) (X 0) = c)
    (h02 : X 0 ≠ X 2) (h13 : X 1 ≠ X 3)
    (h02le : inner ℝ (X 0) (X 2) ≤ c) :
    InnerProductGeometry.angle (X 1-c • X 0) (X 3-c • X 0) ≤
      2 * Real.arccos (c / (1 + c)) := by
  have hdiag := equilateral_quadrilateral_diagonal_identity X hunit h01 h12 h23 h30 h02 h13
  have hnonneg : 0 ≤ 1 + inner ℝ (X 1) (X 3) := by
    linarith only [neg_one_le_real_inner_of_norm_eq_one (hunit 1) (hunit 3)]
  have hproduct : 4*c^2 ≤ (1+c)*(1+inner ℝ (X 1) (X 3)) := by
    calc
      _ = (1+inner ℝ (X 0) (X 2))*(1+inner ℝ (X 1) (X 3)) := hdiag.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add le_rfl h02le) hnonneg
  have hplus : 0 < 1 + c := by linarith only [hc]
  have hden : 0 < 1 - c^2 := by
    have h := mul_pos (sub_pos.mpr hc1) hplus
    nlinarith only [h]
  have hlower : 4*c^2/(1+c) ≤ 1+inner ℝ (X 1) (X 3) := by
    apply (div_le_iff₀ hplus).mpr
    simpa only [mul_comm] using hproduct
  have halgebra : (2*(c/(1+c))^2-1)*(1-c^2) = 4*c^2/(1+c)-1-c^2 := by
    field_simp
    ring
  have hcosBound : 2*(c/(1+c))^2-1 ≤ (inner ℝ (X 1) (X 3)-c^2)/(1-c^2) := by
    apply (le_div_iff₀ hden).mpr
    rw [halgebra]
    linarith only [hlower]
  have hfrac0 : 0 ≤ c/(1+c) := div_nonneg hc.le hplus.le
  have hfrac1 : c/(1+c) ≤ 1 := (div_le_iff₀ hplus).mpr (by linarith)
  have harccos := Real.cos_arccos (by linarith only [hfrac0] : -1 ≤ c/(1+c)) hfrac1
  have htwice : Real.cos (2*Real.arccos (c/(1+c))) = 2*(c/(1+c))^2-1 := by
    rw [Real.cos_two_mul, harccos]
  have h03 := (real_inner_comm (X 3) (X 0)).trans h30
  have hcorner := cos_equal_contact_corner (hunit 0) (hunit 1) (hunit 3) h01 h03
  rw [← htwice, ← hcorner] at hcosBound
  have h := Real.arccos_le_arccos hcosBound
  rw [Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _),
    Real.arccos_cos (mul_nonneg (by norm_num) (Real.arccos_nonneg _)) (by
      have hα := Real.arccos_le_pi_div_two.mpr hfrac0
      linarith only [hα])] at h
  exact h

end LinePackings
