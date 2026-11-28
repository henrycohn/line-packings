module

public import LinePackings.Geometry.Spherical.SphericalAngularLengths
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Complex.Angle

/-! # The period-`2π` circle carries the exact angular metric

This identifies Mathlib's quotient-circle distance with the unoriented angle
between its canonical unit complex points, including at the period seam.
-/

public section

namespace LinePackings

theorem norm_angle_eq_abs_toReal (θ : Real.Angle) : ‖θ‖ = |θ.toReal| := by
  conv_lhs => rw [← Real.Angle.coe_toReal θ]
  apply (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr
  simpa only [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ Real.pi two_ne_zero] using
    Real.Angle.abs_toReal_le_pi θ

theorem angle_toCircle_eq_dist (θ φ : Real.Angle) :
    InnerProductGeometry.angle (θ.toCircle : ℂ) (φ.toCircle : ℂ) = dist θ φ := by
  have harg : ((θ - φ).toCircle : ℂ).arg = (θ - φ).toReal := by
    calc
      _ = (((((θ - φ).toCircle : ℂ).arg) : Real.Angle).toReal) :=
        (Complex.arg_coe_angle_toReal_eq_arg _).symm
      _ = _ := congrArg Real.Angle.toReal (Real.Angle.arg_toCircle (θ - φ))
  have hdiv : ((θ - φ).toCircle : ℂ) = (θ.toCircle : ℂ) / (φ.toCircle : ℂ) := by
    simp only [sub_eq_add_neg, Real.Angle.toCircle_add, Real.Angle.toCircle_neg,
      Circle.coe_mul, Circle.coe_inv, div_eq_mul_inv]
  rw [Complex.angle_eq_abs_arg θ.toCircle.coe_ne_zero φ.toCircle.coe_ne_zero,
    ← hdiv, harg, dist_eq_norm, norm_angle_eq_abs_toReal]

theorem angle_addCircle_toCircle_eq_dist (θ φ : AddCircle (2 * Real.pi)) :
    InnerProductGeometry.angle (AddCircle.toCircle θ : ℂ) (AddCircle.toCircle φ : ℂ) =
      dist θ φ := by
  induction θ using QuotientAddGroup.induction_on with
  | H a =>
    induction φ using QuotientAddGroup.induction_on with
    | H b =>
      rw [AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk,
        div_self Real.two_pi_pos.ne', one_mul, one_mul,
        Circle.coe_exp, Circle.coe_exp, Complex.angle_exp_exp,
        dist_eq_norm, ← QuotientAddGroup.mk_sub]
      exact (norm_angle_eq_abs_toReal ((a - b : ℝ) : Real.Angle)).symm

end LinePackings
