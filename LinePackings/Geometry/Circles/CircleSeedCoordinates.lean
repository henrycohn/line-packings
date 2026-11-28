module

public import LinePackings.Geometry.Spherical.SphericalCoordinates
public import LinePackings.Geometry.Gram.GramCongruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The two-axis gauge and both possible heights for a circle seed

The first two representatives fix two coordinate axes. The third may lie
in their span, in which case either sign produces the same zero height.
-/

public section

namespace LinePackings

theorem vector3_coordinates (x : Space 3) : vector3 (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

theorem inner_vector3_left (a b c : ℝ) (x : Space 3) :
    inner ℝ (vector3 a b c) x = a*x 0+b*x 1+c*x 2 := by
  conv_lhs => rw [← vector3_coordinates x]
  exact inner_vector3 _ _ _ _ _ _

theorem exists_isometry_pair_coordinates (x y : Space 3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : |inner ℝ x y| < 1) :
    ∃ U : Space 3 ≃ₗᵢ[ℝ] Space 3,
      U x = vector3 1 0 0 ∧
      U y = vector3 (inner ℝ x y) (Real.sqrt (1-(inner ℝ x y)^2)) 0 := by
  let g := inner ℝ x y
  let q := Real.sqrt (1-g^2)
  have hqpos : 0 < 1-g^2 := by
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hxy
    change -1 < g at hlo
    change g < 1 at hhi
    have h := mul_pos (sub_pos.mpr hhi) (show 0 < 1+g by linarith only [hlo])
    linarith only [h]
  have hq : q^2 = 1-g^2 := Real.sq_sqrt hqpos.le
  let A : Configuration 3 2 := ![x,y]
  let B : Configuration 3 2 := ![vector3 1 0 0,vector3 g q 0]
  have hgram (i j : Fin 2) : inner ℝ (A i) (A j) = inner ℝ (B i) (B j) := by
    fin_cases i <;> fin_cases j
    · change inner ℝ x x = inner ℝ (vector3 1 0 0) (vector3 1 0 0)
      rw [real_inner_self_eq_norm_sq,hx,inner_vector3]
      norm_num
    · change g = inner ℝ (vector3 1 0 0) (vector3 g q 0)
      rw [inner_vector3]
      ring
    · change inner ℝ y x = inner ℝ (vector3 g q 0) (vector3 1 0 0)
      rw [real_inner_comm x y,inner_vector3]
      change g = _
      ring
    · change inner ℝ y y = inner ℝ (vector3 g q 0) (vector3 g q 0)
      rw [real_inner_self_eq_norm_sq,hy,inner_vector3]
      linarith only [hq]
  obtain ⟨U,hU⟩ := exists_linearIsometryEquiv_of_gram_eq A B hgram
  exact ⟨U,hU 0,hU 1⟩

/-- Every unit third seed has one of the two formula heights in the same
pair gauge. Zero is included by the positive sign branch. -/
theorem exists_seed_coordinates_of_pair (x y z : Space 3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hxy : |inner ℝ x y| < 1) :
    let g := inner ℝ x y
    let q := Real.sqrt (1-g^2)
    let a := inner ℝ x z
    let b := (inner ℝ y z-g*a)/q
    ∃ U : Space 3 ≃ₗᵢ[ℝ] Space 3, U x = vector3 1 0 0 ∧ U y = vector3 g q 0 ∧
      0 ≤ 1-a^2-b^2 ∧
      ∃ negative : Bool, U z = vector3 a b
        (if negative then -Real.sqrt (1-a^2-b^2) else Real.sqrt (1-a^2-b^2)) := by
  dsimp only
  let g := inner ℝ x y
  let q := Real.sqrt (1-g^2)
  let a := inner ℝ x z
  let b := (inner ℝ y z-g*a)/q
  obtain ⟨U,hUx,hUy⟩ := exists_isometry_pair_coordinates x y hx hy hxy
  have hq : 0 < q := by
    apply Real.sqrt_pos.mpr
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hxy
    change -1 < g at hlo
    change g < 1 at hhi
    have h := mul_pos (sub_pos.mpr hhi) (show 0 < 1+g by linarith only [hlo])
    linarith only [h]
  have h0 : (U z) 0 = a := by
    have h := U.inner_map_map x z
    rw [hUx,inner_vector3_left] at h
    simpa only [one_mul,zero_mul,add_zero] using h
  have h1 : (U z) 1 = b := by
    have h := U.inner_map_map y z
    rw [hUy,inner_vector3_left,h0] at h
    change (U z) 1 = (inner ℝ y z-g*a)/q
    apply (eq_div_iff hq.ne').mpr
    linarith only [h]
  have hnorm : inner ℝ (U z) (U z) = 1 := by
    rw [real_inner_self_eq_norm_sq,U.norm_map,hz,one_pow]
  have hdot := inner_vector3_left ((U z) 0) ((U z) 1) ((U z) 2) (U z)
  rw [vector3_coordinates,hnorm,h0,h1] at hdot
  have htwo : ((U z) 2)^2 = 1-a^2-b^2 := by linarith only [hdot]
  have hrad : 0 ≤ 1-a^2-b^2 := htwo ▸ sq_nonneg _
  have hsqrt : Real.sqrt (1-a^2-b^2) = |(U z) 2| := by
    rw [← htwo,Real.sqrt_sq_eq_abs]
  refine ⟨U,hUx,hUy,hrad,?_⟩
  have hcoord : U z = vector3 a b ((U z) 2) := by
    rw [← h0,← h1,vector3_coordinates]
  by_cases hsign : 0 ≤ (U z) 2
  · refine ⟨false,?_⟩
    change U z = vector3 a b (if false then -Real.sqrt (1-a^2-b^2) else Real.sqrt (1-a^2-b^2))
    simpa only [Bool.false_eq_true,ite_false,hsqrt,abs_of_nonneg hsign] using hcoord
  · refine ⟨true,?_⟩
    change U z = vector3 a b (if true then -Real.sqrt (1-a^2-b^2) else Real.sqrt (1-a^2-b^2))
    simpa only [ite_true,hsqrt,abs_of_neg (lt_of_not_ge hsign),neg_neg] using hcoord

end LinePackings
