module

public import LinePackings.Geometry.SignedQuadrilateralIdentities
public import LinePackings.Geometry.SpatialDeterminant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational expressions for the first four contact-sector multiples -/

@[expose] public section

namespace LinePackings

def contactFanValue {K : Type*} [Field K] (c : K) (j : Fin 5) : K :=
  ![1,c,(4*c^2-c-1)/(1+c),c*(9*c^2-2*c-3)/(1+c)^2,
    (16*c^4-7*c^3-5*c^2+3*c+1)/(1+c)^3] j

theorem ratCast_contactFanValue (c : ℚ) (j : Fin 5) :
    ((contactFanValue c j : ℚ) : ℝ) = contactFanValue (c : ℝ) j := by
  fin_cases j <;> norm_num [contactFanValue]

theorem contactFanValue_eq_cos {c : ℝ} (hc : 0 ≤ c) (j : Fin 5) :
    contactFanValue c j = c^2+(1-c^2)*Real.cos ((j.val : ℝ)*Real.arccos (c/(1+c))) := by
  let α := Real.arccos (c/(1+c))
  have hden : 0 < 1+c := by linarith only [hc]
  have hcos : Real.cos α = c/(1+c) := Real.cos_arccos
    ((by norm_num : (-1:ℝ) ≤ 0).trans (div_nonneg hc hden.le)) ((div_le_iff₀ hden).mpr (by linarith))
  change contactFanValue c j = c^2+(1-c^2)*Real.cos ((j.val : ℝ)*α)
  fin_cases j
  · norm_num [contactFanValue]
  · norm_num [contactFanValue,hcos]
    field_simp
    ring
  · change (4*c^2-c-1)/(1+c) = c^2+(1-c^2)*Real.cos (2*α)
    rw [Real.cos_two_mul,hcos]
    field_simp
    ring
  · change c*(9*c^2-2*c-3)/(1+c)^2 = c^2+(1-c^2)*Real.cos (3*α)
    rw [Real.cos_three_mul,hcos]
    field_simp
    ring
  · change (16*c^4-7*c^3-5*c^2+3*c+1)/(1+c)^3 = c^2+(1-c^2)*Real.cos (4*α)
    rw [show (4:ℝ)*α = 2*(2*α) by ring,Real.cos_two_mul,Real.cos_two_mul,hcos]
    field_simp
    ring

/-- Each fan bound increases above `3/5`. The cleared differences are
nonnegative polynomials in `5*x-3` and `5*(y-x)`. -/
theorem contactFanValue_mono {x y : ℝ} (hx : 3/5 ≤ x) (hxy : x ≤ y) (j : Fin 5) :
    contactFanValue x j ≤ contactFanValue y j := by
  let u := 5*x-3
  let v := 5*(y-x)
  have hu : 0 ≤ u := by linarith only [hx]
  have hv : 0 ≤ v := by linarith only [hxy]
  have hx₁ : 0 < 1+x := by linarith only [hx]
  have hy₁ : 0 < 1+y := by linarith only [hx,hxy]
  fin_cases j
  · exact le_rfl
  · exact hxy
  · change (4*x^2-x-1)/(1+x) ≤ (4*y^2-y-1)/(1+y)
    apply (div_le_div_iff₀ hx₁ hy₁).mpr
    apply sub_nonneg.mp
    calc
      0 ≤ (y-x)*(156+64*u+4*u^2+v*(32+4*u))/25 := by positivity
      _ = _ := by dsimp only [u,v]; ring
  · change x*(9*x^2-2*x-3)/(1+x)^2 ≤ y*(9*y^2-2*y-3)/(1+y)^2
    apply (div_le_div_iff₀ (pow_pos hx₁ 2) (pow_pos hy₁ 2)).mpr
    apply sub_nonneg.mp
    calc
      0 ≤ (y-x)*(8064+9232*u+2756*u^2+288*u^3+9*u^4+
          v*(4616+2756*u+432*u^2+18*u^3)+v^2*(576+144*u+9*u^2))/625 := by positivity
      _ = _ := by dsimp only [u,v]; ring
  · change (16*x^4-7*x^3-5*x^2+3*x+1)/(1+x)^3 ≤ (16*y^4-7*y^3-5*y^2+3*y+1)/(1+y)^3
    apply (div_le_div_iff₀ (pow_pos hx₁ 3) (pow_pos hy₁ 3)).mpr
    apply sub_nonneg.mp
    calc
      0 ≤ (y-x)*(21504+387328*u+309840*u^2+92240*u^3+12560*u^4+768*u^5+16*u^6+
          v*(193664+309840*u+138360*u^2+25120*u^3+1920*u^4+48*u^5)+
          v^2*(79408+62504*u+15632*u^2+1536*u^3+48*u^4)+v^3*(8192+3072*u+384*u^2+16*u^3))/15625 := by
        positivity
      _ = _ := by dsimp only [u,v]; ring

/-- The signed four-cycle on the center and a two-triangle fan determines
both the endpoint inner product and the oriented determinant. -/
theorem two_triangle_fan_metric {c : ℝ} (hc : 0 < c)
    (X : Configuration 3 4) (hunit : ∀ i, ‖X i‖ = 1)
    (h01 : inner ℝ (X 0) (X 1) = c) (h12 : inner ℝ (X 1) (X 2) = c)
    (h23 : inner ℝ (X 2) (X 3) = c) (h30 : inner ℝ (X 3) (X 0) = c)
    (h02 : inner ℝ (X 0) (X 2) = c) (hne₀ : X 0 ≠ X 2) (hne₁ : X 1 ≠ X 3) :
    inner ℝ (X 1) (X 3) = contactFanValue c 2 ∧
      tripleDet (X 0) (X 1) (X 3) = (2*c/(1+c))*tripleDet (X 0) (X 1) (X 2) := by
  have hd : 0 < 1+c := by linarith only [hc]
  constructor
  · have h := equilateral_quadrilateral_diagonal_identity X hunit h01 h12 h23 h30 hne₀ hne₁
    rw [h02] at h
    change inner ℝ (X 1) (X 3) = (4*c^2-c-1)/(1+c)
    apply (eq_div_iff hd.ne').mpr
    linarith only [h]
  · have h := equilateral_quadrilateral_reflection X hunit h01 h12 h23 h30 hne₀ hne₁
    rw [h02] at h
    have he := congrArg (tripleDetForm (X 0) (X 1)) h
    simp only [map_add,map_smul,tripleDetForm_apply,tripleDet_self_left,tripleDet_self_right,
      zero_add,smul_eq_mul] at he
    field_simp
    linarith only [he]

end LinePackings
