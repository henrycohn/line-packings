module

public import LinePackings.Geometry.Spherical.SphericalAngularLengths
public import LinePackings.Geometry.PositivePairSectors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short plane sectors as angular caps

For two independent unit rays, their normalized sum is their short-arc
midpoint. On the unit circle, the literal positive two-ray sector is exactly
the angular cap of radius half the angle between the endpoints.
-/

public section

namespace LinePackings

open InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem normalized_add_angle_halves {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hlo : -1 < inner ℝ p q) :
    ‖NormedSpace.normalize (p + q)‖ = 1 ∧
      angle p (NormedSpace.normalize (p + q)) = angle p q / 2 ∧
      angle (NormedSpace.normalize (p + q)) q = angle p q / 2 := by
  have hsum : p + q ≠ 0 := by
    intro h
    have hn := norm_sq_smul_add_of_unit hp hq (1 : ℝ) 1
    simp only [one_smul, one_pow, h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hn
    linarith only [hn, hlo]
  have hm := NormedSpace.norm_normalize hsum
  have hmem : NormedSpace.normalize (p + q) ∈ sphericalSegment p q := by
    refine ⟨hm, ‖p + q‖⁻¹, ‖p + q‖⁻¹, by positivity, by positivity, ?_⟩
    exact smul_add _ p q
  have hadd := angle_add_angle_eq_of_mem_sphericalSegment hmem
  have hsym : angle p (NormedSpace.normalize (p + q)) =
      angle (NormedSpace.normalize (p + q)) q := by
    rw [angle_normalize_right, angle_normalize_left, angle, angle]
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
      hp, hq, one_pow, real_inner_comm q p, one_mul, mul_one, add_comm]
  exact ⟨hm, by linarith only [hadd, hsym], by linarith only [hadd, hsym]⟩

theorem mem_positivePairSector_iff_angle_midpoint_lt
    (hdim : Module.finrank ℝ E = 2) {p q z : E}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hz : ‖z‖ = 1)
    (hli : LinearIndependent ℝ ![p, q])
    (hlo : -1 < inner ℝ p q) (hhi : inner ℝ p q < 1) :
    z ∈ positivePairSector p q ↔
      angle (NormedSpace.normalize (p + q)) z < angle p q / 2 := by
  obtain ⟨U, hU, _, _⟩ := exists_pair_coefficient_homeomorph hdim hli
  let s := (U.symm z) 0
  let t := (U.symm z) 1
  have heq : z = s • p + t • q := (U.apply_symm_apply z).symm.trans (hU _)
  have hcoeff : z ∈ positivePairSector p q ↔ 0 < s ∧ 0 < t := by
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      have hvec : ![a, b] = U.symm z := U.injective ((hU _).trans hab |>.trans (U.apply_symm_apply z).symm)
      have haeq : a = s := congrFun hvec 0
      have hbeq : b = t := congrFun hvec 1
      exact ⟨haeq ▸ ha, hbeq ▸ hb⟩
    · rintro ⟨hs, ht⟩
      exact ⟨s, t, hs, ht, heq.symm⟩
  have hmid := normalized_add_angle_halves hp hq hlo
  let m := NormedSpace.normalize (p + q)
  have hmn : ‖m‖ = 1 := hmid.1
  have hnz : ‖p + q‖ ≠ 0 := by
    intro h
    have hm := hmn
    simp only [m, NormedSpace.normalize, h, inv_zero, zero_smul, norm_zero] at hm
    exact zero_ne_one hm
  have hscale : 0 < ‖p + q‖⁻¹ * (1 + inner ℝ p q) :=
    mul_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnz))) (by linarith only [hlo])
  have hmp : inner ℝ m p = ‖p + q‖⁻¹ * (1 + inner ℝ p q) := by
    simp only [m, NormedSpace.normalize, real_inner_smul_left, inner_add_left,
      real_inner_self_eq_norm_sq, hp, one_pow, real_inner_comm q p]
  have hmz : inner ℝ m z = ‖p + q‖⁻¹ * (1 + inner ℝ p q) * (s + t) := by
    rw [heq]
    simp only [m, NormedSpace.normalize, real_inner_smul_left, inner_add_left,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hp, hq, one_pow, real_inner_comm q p]
    ring
  have hcompare : angle m z < angle p q / 2 ↔ 1 < s + t := by
    rw [← hmid.2.1, angle_comm p m]
    rw [← Real.strictAntiOn_cos.lt_iff_gt
      ⟨angle_nonneg m p, angle_le_pi m p⟩ ⟨angle_nonneg m z, angle_le_pi m z⟩]
    rw [cos_angle, cos_angle, hmn, hp, hz, one_mul, div_one, div_one, hmp, hmz]
    simpa only [mul_one] using
      (mul_lt_mul_iff_right₀ hscale :
        ‖p + q‖⁻¹ * (1 + inner ℝ p q) * 1 <
          ‖p + q‖⁻¹ * (1 + inner ℝ p q) * (s + t) ↔ 1 < s + t)
  rw [hcoeff, hcompare]
  have hn := norm_sq_smul_add_of_unit hp hq s t
  rw [← heq, hz, one_pow] at hn
  have hfactor : 0 < 2 * (1 - inner ℝ p q) := by linarith only [hhi]
  have hrel : (s + t)^2 = 1 + (2 * (1 - inner ℝ p q)) * (s * t) := by
    nlinarith only [hn]
  constructor
  · rintro ⟨hs, ht⟩
    have hprod := mul_pos hfactor (mul_pos hs ht)
    have hsum := add_pos hs ht
    nlinarith only [hrel, hprod, hsum]
  · intro hsum
    have hsquare : 1 < (s + t)^2 := by nlinarith only [hsum, sq_nonneg (s + t - 1)]
    have hprod : 0 < s * t := by
      by_contra h
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos hfactor.le (le_of_not_gt h)
      linarith only [hrel, hsquare, hnonpos]
    constructor
    · by_contra h
      have hs := le_of_not_gt h
      have ht : 0 < t := by linarith only [hsum, hs]
      exact (not_le_of_gt hprod) (mul_nonpos_of_nonpos_of_nonneg hs ht.le)
    · by_contra h
      have ht := le_of_not_gt h
      have hs : 0 < s := by linarith only [hsum, ht]
      exact (not_le_of_gt hprod) (mul_nonpos_of_nonneg_of_nonpos hs.le ht)

end LinePackings
