module

public import LinePackings.Basic
import LinePackings.Geometry.Circles.CircleDegree
import LinePackings.Geometry.Topology.ArcTangents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Excluding six contacts at a three-dimensional unit vector

The actual tangent projections have a common positive norm. An orthonormal
basis identifies their real two-dimensional carrier isometrically with the
complex plane. Their pair inner products are at most `c/(1+c) < 1/2`, so the
proved circle certificate excludes six neighbors. The isometry and every
normalization/separation premise are constructed inside the proof.
-/

public section

namespace LinePackings

theorem not_six_common_contacts {p : Space 3} (q : Fin 6 → Space 3) {c : ℝ}
    (hp : ‖p‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hpq : ∀ i, inner ℝ p (q i) = c)
    (hsep : ∀ i j, i ≠ j → inner ℝ (q i) (q j) ≤ c) : False := by
  have hplus : 0 < 1+c := by linarith only [hc0]
  have hD : 0 < 1-c^2 := by
    have h := mul_pos hplus (sub_pos.mpr hc1)
    nlinarith only [h]
  let r := Real.sqrt (1-c^2)
  have hr : 0 < r := Real.sqrt_pos.mpr hD
  have hrsq : r^2 = 1-c^2 := Real.sq_sqrt hD.le
  have hnorm (i : Fin 6) : ‖q i-c • p‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [hrsq]
    simpa only [hpq i] using norm_sq_tangentProjection hp (hq i)
  let v : Fin 6 → (ℝ ∙ p)ᗮ := fun i =>
    ⟨r⁻¹ • (q i-c • p), by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      simp only [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
        hpq, hp, one_pow, mul_one, sub_self, mul_zero]⟩
  have hvnorm (i : Fin 6) : ‖v i‖ = 1 := by
    change ‖r⁻¹ • (q i-c • p)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, hnorm,
      inv_mul_cancel₀ hr.ne']
  have hvinner (i j : Fin 6) :
      inner ℝ (v i) (v j) = (inner ℝ (q i) (q j)-c^2)/(1-c^2) := by
    have hqip : inner ℝ (q i) p = c := (real_inner_comm _ _).trans (hpq i)
    have hnum : inner ℝ (q i-c • p) (q j-c • p) = inner ℝ (q i) (q j)-c^2 := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hpq, hqip, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_eq_abs, hp, mul_one, sq_abs]
      ring
    change inner ℝ (r⁻¹ • (q i-c • p)) (r⁻¹ • (q j-c • p)) = _
    rw [real_inner_smul_left, real_inner_smul_right, hnum, ← mul_assoc,
      ← pow_two, inv_pow, hrsq]
    ring
  have hvsep (i j : Fin 6) (hij : i ≠ j) : inner ℝ (v i) (v j) ≤ c/(1+c) := by
    rw [hvinner]
    apply (div_le_div_iff₀ hD hplus).mpr
    have h := mul_le_mul_of_nonneg_right (hsep i j hij) hplus.le
    nlinarith only [h]
  have hpne : p ≠ 0 := by intro h; simp [h] at hp
  let : Fact (Module.finrank ℝ (Space 3) = 2+1) := ⟨by simp [Space]⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (E := Space 3) 2 hpne
  let U : (ℝ ∙ p)ᗮ ≃ₗᵢ[ℝ] ℂ := (Complex.isometryOfOrthonormal b).symm
  have hs : c/(1+c) < 1/2 := (div_lt_iff₀ hplus).mpr (by linarith only [hc1])
  apply not_six_separated_unit_complex (fun i => U (v i))
    (fun i => by rw [U.norm_map, hvnorm]) hs
  intro i j hij
  rw [U.inner_map_map]
  exact hvsep i j hij

end LinePackings
