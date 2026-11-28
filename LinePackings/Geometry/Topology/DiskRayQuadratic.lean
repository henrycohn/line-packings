module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The exact quadratic root used by the boundary-ray construction

The scalar formula is checked directly. Its denominator is proved positive,
its discriminant nonnegative, and its value at every boundary point is one.
-/

public section

namespace LinePackings

theorem disk_ray_discriminant_nonneg {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 1) (b : ℝ) :
    0 ≤ b^2+a*(1-c) := add_nonneg (sq_nonneg b) (mul_nonneg ha (sub_nonneg.mpr hc))

theorem disk_ray_quadratic_identity {a c : ℝ} (ha : 0 < a) (hc : c ≤ 1) (b : ℝ) :
    let t := (-b+Real.sqrt (b^2+a*(1-c)))/a
    c+2*t*b+t^2*a = 1 := by
  dsimp only
  let t := (-b+Real.sqrt (b^2+a*(1-c)))/a
  have hd := disk_ray_discriminant_nonneg ha.le hc b
  have ht : a*t+b = Real.sqrt (b^2+a*(1-c)) := by
    dsimp only [t]
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ ha.ne']
    ring
  have hpoly : a*(c+2*t*b+t^2*a-1) = (a*t+b)^2-(b^2+a*(1-c)) := by ring
  rw [ht,Real.sq_sqrt hd,sub_self] at hpoly
  have hzero := (mul_eq_zero.mp hpoly).resolve_left ha.ne'
  change c+2*t*b+t^2*a = 1
  exact sub_eq_zero.mp hzero

theorem disk_ray_parameter_eq_one {a b c : ℝ} (ha : 0 < a) (hc : c ≤ 1)
    (hboundary : c+2*b+a = 1) :
    (-b+Real.sqrt (b^2+a*(1-c)))/a = 1 := by
  have hab : 0 ≤ a+b := by linarith only [ha,hc,hboundary]
  have hdisc : b^2+a*(1-c) = (a+b)^2 := by
    have h : 1-c = 2*b+a := by linarith only [hboundary]
    rw [h]
    ring
  rw [hdisc,Real.sqrt_sq hab]
  have hn : -b+(a+b) = a := by ring
  rw [hn,div_self ha.ne']

end LinePackings
