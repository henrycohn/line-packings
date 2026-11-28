module

public import LinePackings.DimensionThree.Eleven.StressParameters
public import LinePackings.DimensionThree.Eleven.PolynomialData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial values equal the actual eleven-line radical parameters -/

public section

namespace LinePackings

open PolynomialCertificate ElevenPolynomialData

private def vCoefficients : List ℚ := mul [1/4] (add [1] (parameters 0))

private def denominators : Fin 5 → List ℚ :=
  let x := [0,1]
  let d := mul (add [1] (neg (pow x 2))) (pow vCoefficients 2)
  ![[-9,-20,45],add (pow x 2) d,vCoefficients,
    add [1] (neg (pow x 2)),mul (parameters 1) (add [1] x)]

private def numerators : Fin 5 → List ℚ :=
  let x := [0,1]
  let d := mul (add [1] (neg (pow x 2))) (pow vCoefficients 2)
  ![[20,45,-100,-5],add (pow x 2) (neg d),mul x (add [1] (neg (parameters 1))),
    mul [2] (add (pow x 2) (neg (parameters 1))),mul x (add [1] (neg (parameters 1)))]

private theorem parameter_checks : ∀ i : Fin 5,
    isZero (add (add (mul (denominators i) (parameters i)) (neg (numerators i)))
      (neg (mul rootPolynomial (parameterQuotients i)))) = true := by decide +kernel

theorem value_eleven_rootPolynomial (c : ℝ) : value rootPolynomial c = polynomial11 c := by
  norm_num [rootPolynomial,value_cons,value_nil,polynomial11]
  ring

private theorem parameter_identity {c : ℝ} (hc : IsRoot11 c) (i : Fin 5) :
    value (denominators i) c*value (parameters i) c = value (numerators i) c := by
  have h := value_eq_zero_of_certificate
    (add (mul (denominators i) (parameters i)) (neg (numerators i))) rootPolynomial
    (parameterQuotients i) c (parameter_checks i) (by rw [value_eleven_rootPolynomial]; exact hc.2.2)
  simp only [value_add,value_mul,value_neg] at h
  linarith only [h]

theorem sqrt_five_eq_eleven_value {c : ℝ} (hc : IsRoot11 c) :
    Real.sqrt 5 = value (parameters 0) c := by
  have h := parameter_identity hc 0
  norm_num [denominators,numerators,value_cons,value_nil] at h
  have heq := root11_sqrt_five_equation hc
  have hm : (45*c^2-20*c-9)*(Real.sqrt 5-value (parameters 0) c) = 0 := by
    nlinarith only [h,heq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (ne_of_lt (root11_sqrt_five_den_neg hc)))

theorem elevenLatitude_eq_value {c : ℝ} (hc : IsRoot11 c) :
    elevenLatitude c = value (parameters 1) c := by
  have h := parameter_identity hc 1
  norm_num [denominators,numerators,vCoefficients,value_cons,value_nil] at h
  rw [← sqrt_five_eq_eleven_value hc] at h
  have heq := elevenLatitude_linear_equation hc
  have hm : (c^2+(1-c^2)*((1+Real.sqrt 5)/4)^2)*
      (elevenLatitude c-value (parameters 1) c) = 0 := by
    nlinarith only [h,heq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (ne_of_gt (elevenLatitude_den_pos hc)))

theorem eleven_radii_product_eq_value {c : ℝ} (hc : IsRoot11 c) :
    Real.sqrt (1-(elevenLatitude c)^2)*Real.sqrt (1-c^2) = value (parameters 2) c := by
  have h := parameter_identity hc 2
  norm_num [denominators,numerators,vCoefficients,value_cons,value_nil] at h
  rw [← sqrt_five_eq_eleven_value hc,← elevenLatitude_eq_value hc] at h
  have heq := eleven_cross_radius_equation hc
  have hm : ((1+Real.sqrt 5)/4)*
      (Real.sqrt (1-(elevenLatitude c)^2)*Real.sqrt (1-c^2)-value (parameters 2) c) = 0 := by
    nlinarith only [h,heq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (by positivity))

theorem elevenPoleWeight_eq_value (r : ElevenRoot) :
    elevenPoleWeight r = value (parameters 3) r.val := by
  have h := parameter_identity r.property 3
  norm_num [denominators,numerators,value_cons,value_nil] at h
  rw [← elevenLatitude_eq_value r.property] at h
  have hb := root11_bounds r.property
  have hd : 1-r.val^2 ≠ 0 := by nlinarith only [hb.1,hb.2]
  apply (div_eq_iff hd).mpr
  nlinarith only [h]

theorem elevenDiagonalWeight_eq_value (r : ElevenRoot) :
    elevenDiagonalWeight r = value (parameters 4) r.val := by
  have h := parameter_identity r.property 4
  norm_num [denominators,numerators,value_cons,value_nil] at h
  rw [← elevenLatitude_eq_value r.property] at h
  have hb := root11_bounds r.property
  have ha := elevenLatitude_bounds r.property
  have hd : elevenLatitude r.val*(1+r.val) ≠ 0 :=
    ne_of_gt (mul_pos (by linarith only [ha.1]) (by linarith only [hb.1]))
  apply (div_eq_iff hd).mpr
  nlinarith only [h]

end LinePackings
