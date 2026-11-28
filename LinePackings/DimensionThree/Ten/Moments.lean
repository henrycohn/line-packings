module

public import LinePackings.DimensionThree.Ten.Construction
public import LinePackings.Geometry.Gram.GramExtensionMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Second and sixth moments distinguish the rattler parameters -/

public section

namespace LinePackings

theorem core10_moment_two_cartesian (x y z : ℝ) :
    (∑ i, (inner ℝ (core10 i) (vector3 x y z))^2) =
      (3*radius10^2+3/2)*(x^2+y^2)+6*latitude10^2*z^2 := by
  rw [Fin.sum_univ_add (a := 6) (b := 3)]
  simp_rw [core10_hexagon, core10_equator, hexagon_cos, hexagon_sin,
    equator_three_cos, equator_three_sin, inner_vector3]
  norm_num [Fin.sum_univ_succ]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem core10_moment_six_cartesian (x y z : ℝ) :
    (∑ i, (inner ℝ (core10 i) (vector3 x y z))^6) =
      6*latitude10^6*z^6+45*radius10^2*latitude10^4*(x^2+y^2)*z^4+
      (135/4)*radius10^4*latitude10^2*(x^2+y^2)^2*z^2+
      ((15/8)*radius10^6+15/16)*(x^2+y^2)^3+
      (3/32)*(2*radius10^6-1)*(x^6-15*x^4*y^2+15*x^2*y^4-y^6) := by
  rw [Fin.sum_univ_add (a := 6) (b := 3)]
  simp_rw [core10_hexagon, core10_equator, hexagon_cos, hexagon_sin,
    equator_three_cos, equator_three_sin, inner_vector3]
  norm_num [Fin.sum_univ_succ]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs4 : (Real.sqrt (3 : ℝ))^4 = 9 := by
    calc _ = ((Real.sqrt 3)^2)^2 := by ring
         _ = 9 := by rw [hs]; norm_num
  have hs6 : (Real.sqrt (3 : ℝ))^6 = 27 := by
    calc _ = ((Real.sqrt 3)^2)^3 := by ring
         _ = 27 := by rw [hs]; norm_num
  ring_nf
  rw [hs, hs4, hs6]
  ring

theorem core10_moment_two_polar (θ φ : ℝ) :
    (∑ i, (inner ℝ (core10 i) (polarVector θ φ))^2) =
      (15/2-6*coherence10)+(18*coherence10-27/2)*(Real.cos θ)^2 := by
  rw [polarVector, core10_moment_two_cartesian, radius10_sq, latitude10_sq]
  have hφ : (Real.sin θ*Real.cos φ)^2+(Real.sin θ*Real.sin φ)^2 = (Real.sin θ)^2 := by
    nlinarith only [congrArg (fun x : ℝ => (Real.sin θ)^2*x) (Real.sin_sq_add_cos_sq φ)]
  rw [hφ]
  nlinarith only [Real.sin_sq_add_cos_sq θ,
    congrArg (fun x : ℝ => coherence10*x) (Real.sin_sq_add_cos_sq θ)]

/-- The degree-six real harmonic polynomial on a circle. -/
theorem harmonic_six_polar (θ φ : ℝ) :
    (Real.sin θ*Real.cos φ)^6-15*(Real.sin θ*Real.cos φ)^4*(Real.sin θ*Real.sin φ)^2+
      15*(Real.sin θ*Real.cos φ)^2*(Real.sin θ*Real.sin φ)^4-(Real.sin θ*Real.sin φ)^6 =
        (Real.sin θ)^6*Real.cos (6*φ) := by
  rw [show 6*φ = 2*(3*φ) by ring, Real.cos_two_mul, Real.cos_three_mul]
  have hs : (Real.sin φ)^2 = 1-(Real.cos φ)^2 := by
    nlinarith only [Real.sin_sq_add_cos_sq φ]
  have hs4 : (Real.sin φ)^4 = (1-(Real.cos φ)^2)^2 := by
    calc _ = ((Real.sin φ)^2)^2 := by ring
         _ = _ := by rw [hs]
  have hs6 : (Real.sin φ)^6 = (1-(Real.cos φ)^2)^3 := by
    calc _ = ((Real.sin φ)^2)^3 := by ring
         _ = _ := by rw [hs]
  simp only [mul_pow, hs, hs4, hs6]
  ring

theorem core10_moment_six_polar (θ φ : ℝ) :
    (∑ i, (inner ℝ (core10 i) (polarVector θ φ))^6) =
      6*latitude10^6*(Real.cos θ)^6+
      45*radius10^2*latitude10^4*(Real.sin θ)^2*(Real.cos θ)^4+
      (135/4)*radius10^4*latitude10^2*(Real.sin θ)^4*(Real.cos θ)^2+
      ((15/8)*radius10^6+15/16)*(Real.sin θ)^6+
      (3/32)*(2*radius10^6-1)*(Real.sin θ)^6*Real.cos (6*φ) := by
  rw [polarVector, core10_moment_six_cartesian, harmonic_six_polar]
  have hφ : (Real.sin θ*Real.cos φ)^2+(Real.sin θ*Real.sin φ)^2 = (Real.sin θ)^2 := by
    nlinarith only [congrArg (fun x : ℝ => (Real.sin θ)^2*x) (Real.sin_sq_add_cos_sq φ)]
  rw [hφ]
  ring

end LinePackings
