module

public import LinePackings.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A normalized tangent motion, with explicit strict improvement of contacts. -/

@[expose] public section

namespace LinePackings

open Filter
open scoped Topology

/-- For orthogonal unit vectors `x,u`, this is their great-circle motion with
parameter `t = tan θ`. The denominator is positive for every real `t`. -/
noncomputable def tangentMotion {d : ℕ} (x u : Space d) (t : ℝ) : Space d :=
  (Real.sqrt (1 + t ^ 2))⁻¹ • (x + t • u)

theorem tangentMotion_zero {d : ℕ} (x u : Space d) : tangentMotion x u 0 = x := by
  simp [tangentMotion]

theorem continuous_tangentMotion {d : ℕ} (x u : Space d) :
    Continuous (tangentMotion x u) := by
  have hpos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity
  exact (((continuous_const.add (continuous_id.pow 2)).sqrt).inv₀
    (fun t => ne_of_gt (Real.sqrt_pos.mpr (hpos t)))).smul
      (continuous_const.add (continuous_id.smul continuous_const))

theorem norm_tangentMotion {d : ℕ} {x u : Space d}
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hxu : inner ℝ x u = 0) (t : ℝ) :
    ‖tangentMotion x u t‖ = 1 := by
  have hpos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnorm : ‖x + t • u‖ = Real.sqrt (1 + t ^ 2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) hpos.le).mp
    rw [Real.sq_sqrt (by positivity), norm_add_sq_real, hx, norm_smul, hu,
      real_inner_smul_right, hxu, Real.norm_eq_abs]
    simp only [one_pow, mul_zero, add_zero, mul_one, sq_abs]
  rw [tangentMotion, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    hnorm, inv_mul_cancel₀ (ne_of_gt hpos)]

theorem inner_tangentMotion_lt {d : ℕ} {x u y : Space d} {c t : ℝ}
    (hc : 0 < c) (hxy : inner ℝ x y = c) (huy : inner ℝ u y ≤ 0)
    (ht : 0 < t) : inner ℝ (tangentMotion x u t) y < c := by
  have hden : 1 < Real.sqrt (1 + t ^ 2) := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)
      (show (1 : ℝ) < 1 + t ^ 2 by nlinarith)
    simpa only [Real.sqrt_one] using h
  have hpos := zero_lt_one.trans hden
  have hnum : c + t * inner ℝ u y ≤ c := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le huy]
  calc
    inner ℝ (tangentMotion x u t) y =
        (c + t * inner ℝ u y) / Real.sqrt (1 + t ^ 2) := by
      simp only [tangentMotion, real_inner_smul_left, inner_add_left, hxy]
      ring
    _ ≤ c / Real.sqrt (1 + t ^ 2) := div_le_div_of_nonneg_right hnum hpos.le
    _ < c := (div_lt_iff₀ hpos).mpr (by nlinarith)

/-- A contact with nonpositive tangent derivative becomes strict for every
sufficiently small positive parameter. Continuity also controls its opposite sign. -/
theorem eventually_abs_inner_tangentMotion_lt {d : ℕ} {x u y : Space d} {c : ℝ}
    (hc : 0 < c) (hxy : |inner ℝ x y| = c)
    (huy : inner ℝ x y * inner ℝ u y ≤ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → |inner ℝ (tangentMotion x u t) y| < c := by
  have hsign : inner ℝ x y = c ∨ inner ℝ x y = -c :=
    abs_eq_abs.mp (hxy.trans (abs_of_pos hc).symm)
  have hpositive {z : Space d} (hxz : inner ℝ x z = c) (huz : inner ℝ u z ≤ 0) :
      ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → |inner ℝ (tangentMotion x u t) z| < c := by
    have hlo : ∀ᶠ t in 𝓝 (0 : ℝ), -c < inner ℝ (tangentMotion x u t) z :=
      continuousAt_const.eventually_lt
        ((continuous_tangentMotion x u).inner continuous_const).continuousAt (by
          rw [tangentMotion_zero, hxz]
          linarith)
    filter_upwards [hlo] with t htlo htp
    exact abs_lt.mpr ⟨htlo, inner_tangentMotion_lt hc hxz huz htp⟩
  rcases hsign with hplus | hminus
  · apply hpositive hplus
    rw [hplus] at huy
    nlinarith
  · have hxneg : inner ℝ x (-y) = c := by rw [inner_neg_right, hminus, neg_neg]
    have huneg : inner ℝ u (-y) ≤ 0 := by
      rw [inner_neg_right]
      rw [hminus] at huy
      nlinarith
    simpa only [inner_neg_right, abs_neg] using hpositive hxneg huneg

end LinePackings
