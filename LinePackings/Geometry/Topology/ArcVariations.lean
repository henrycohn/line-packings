module

public import LinePackings.Geometry.Spherical.SphericalArcTopology
public import LinePackings.Optimality.TangentMotion
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local variations on actual spherical arcs

The normalized tangent motion has the expected first derivative, even when
the scalar product being maximized is zero or negative. Positive cone
coefficients keep an interior motion on its actual arc in both directions;
an outgoing endpoint direction gives one-sided containment. A simultaneous
motion with a common unit tangent strictly increases every scalar product
below one.
-/

public section

namespace LinePackings

open Filter
open scoped Topology

theorem hasDerivAt_tangentMotion_zero {d : ℕ} (x u : Space d) :
    HasDerivAt (tangentMotion x u) u 0 := by
  have hp : HasDerivAt (fun t : ℝ => 1+t^2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (1+t^2)) 0 0 := by
    simpa using hp.sqrt (by norm_num)
  have hi : HasDerivAt (fun t : ℝ => (Real.sqrt (1+t^2))⁻¹) 0 0 := by
    convert! hs.inv (by norm_num) using 1
    simp
  have hv : HasDerivAt (fun t : ℝ => x+t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  convert! hi.smul hv using 1
  simp

theorem hasDerivAt_inner_tangentMotion_zero {d : ℕ} (x u y : Space d) :
    HasDerivAt (fun t => inner ℝ (tangentMotion x u t) y) (inner ℝ u y) 0 := by
  simpa only [inner_zero_right, zero_add] using
    (hasDerivAt_tangentMotion_zero x u).inner ℝ (hasDerivAt_const (0 : ℝ) y)

theorem eventually_inner_tangentMotion_gt {d : ℕ} {x u y : Space d}
    (hpos : 0 < inner ℝ u y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), inner ℝ x y < inner ℝ (tangentMotion x u t) y := by
  have hs := (hasDerivAt_inner_tangentMotion_zero x u y).tendsto_slope_zero_right.eventually
    (Ioi_mem_nhds hpos)
  filter_upwards [hs, self_mem_nhdsWithin] with t ht htpos
  simp only [zero_add, tangentMotion_zero, smul_eq_mul] at ht
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (inv_pos.mpr htpos)).mp ht)

theorem inner_eq_zero_of_localMax_tangentMotion {d : ℕ} {x u y : Space d}
    (hmax : IsLocalMax (fun t => inner ℝ (tangentMotion x u t) y) 0) :
    inner ℝ u y = 0 :=
  hmax.hasDerivAt_eq_zero (hasDerivAt_inner_tangentMotion_zero x u y)

theorem tangentMotion_neg_direction {d : ℕ} (x u : Space d) (t : ℝ) :
    tangentMotion x (-u) t = tangentMotion x u (-t) := by
  simp only [tangentMotion, neg_sq, smul_neg, neg_smul]

theorem eventually_tangentMotion_neg_mem {d : ℕ} {x u : Space d} {S : Set (Space d)}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), tangentMotion x u t ∈ S) :
    ∀ᶠ t in 𝓝 (0 : ℝ), tangentMotion x (-u) t ∈ S := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, neg_zero] using continuous_neg.continuousAt (x := (0 : ℝ))
  simpa only [tangentMotion_neg_direction] using hn.eventually h

theorem sphericalSegment_positive_coefficients {d : ℕ} {p q x : Space d}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx : x ∈ sphericalSegment p q)
    (hxp : x ≠ p) (hxq : x ≠ q) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x = a • p + b • q := by
  obtain ⟨hn, a, b, ha, hb, heq⟩ := hx
  have ha0 : a ≠ 0 := by
    intro hzero
    have hb1 : b = 1 := by
      simpa only [heq, hzero, zero_smul, zero_add, norm_smul, hq, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hb] using hn
    exact hxq (by simpa only [hzero, hb1, zero_smul, one_smul, zero_add] using heq)
  have hb0 : b ≠ 0 := by
    intro hzero
    have ha1 : a = 1 := by
      simpa only [heq, hzero, zero_smul, add_zero, norm_smul, hp, mul_one,
        Real.norm_eq_abs, abs_of_nonneg ha] using hn
    exact hxp (by simpa only [hzero, ha1, zero_smul, one_smul, add_zero] using heq)
  exact ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0), heq⟩

theorem eventually_tangentMotion_mem_arc_of_coefficients {d : ℕ} {p q x u : Space d}
    {a b α β : ℝ} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hxu : inner ℝ x u = 0)
    (ha : 0 < a) (hb : 0 < b) (hrep : x = a • p + b • q)
    (hurep : u = α • p + β • q) :
    ∀ᶠ t in 𝓝 (0 : ℝ), tangentMotion x u t ∈ sphericalSegment p q := by
  have hapos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < a+t*α :=
    continuousAt_const.eventually_lt (by fun_prop) (by simpa using ha)
  have hbpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < b+t*β :=
    continuousAt_const.eventually_lt (by fun_prop) (by simpa using hb)
  filter_upwards [hapos, hbpos] with t hat hbt
  refine ⟨norm_tangentMotion hx hu hxu t,
    (Real.sqrt (1+t^2))⁻¹*(a+t*α), (Real.sqrt (1+t^2))⁻¹*(b+t*β),
    by positivity, by positivity, ?_⟩
  rw [tangentMotion, hrep, hurep]
  module

theorem eventually_tangentMotion_mem_arc_endpoint {d : ℕ} {p q u : Space d}
    {α β : ℝ} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hpu : inner ℝ p u = 0)
    (hβ : 0 ≤ β) (hurep : u = α • p + β • q) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), tangentMotion p u t ∈ sphericalSegment p q := by
  have hapos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1+t*α :=
    continuousAt_const.eventually_lt (by fun_prop) (by norm_num)
  filter_upwards [hapos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t hat ht
  refine ⟨norm_tangentMotion hp hu hpu t,
    (Real.sqrt (1+t^2))⁻¹*(1+t*α), (Real.sqrt (1+t^2))⁻¹*(t*β),
    by positivity, mul_nonneg (by positivity) (mul_nonneg ht.le hβ), ?_⟩
  rw [tangentMotion, hurep]
  module

theorem inner_tangentMotion_same_direction {d : ℕ} {x y u : Space d}
    (hu : ‖u‖ = 1) (hxu : inner ℝ x u = 0) (hyu : inner ℝ y u = 0) (t : ℝ) :
    inner ℝ (tangentMotion x u t) (tangentMotion y u t) =
      (inner ℝ x y + t^2)/(1+t^2) := by
  have huy : inner ℝ u y = 0 := by rwa [real_inner_comm]
  calc
    inner ℝ (tangentMotion x u t) (tangentMotion y u t) =
        ((Real.sqrt (1+t^2))⁻¹)^2*(inner ℝ x y+t^2) := by
      simp only [tangentMotion, real_inner_smul_left, real_inner_smul_right,
        inner_add_left, inner_add_right, hxu, huy, real_inner_self_eq_norm_sq,
        hu, one_pow, mul_zero, mul_one, add_zero, zero_add]
      ring
    _ = _ := by
      rw [inv_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_comm]

theorem inner_lt_inner_tangentMotion_same_direction {d : ℕ} {x y u : Space d}
    (hu : ‖u‖ = 1) (hxu : inner ℝ x u = 0) (hyu : inner ℝ y u = 0)
    (hxy : inner ℝ x y < 1) {t : ℝ} (ht : t ≠ 0) :
    inner ℝ x y < inner ℝ (tangentMotion x u t) (tangentMotion y u t) := by
  rw [inner_tangentMotion_same_direction hu hxu hyu]
  apply (lt_div_iff₀ (by positivity : 0 < 1+t^2)).mpr
  have hp := mul_pos (sq_pos_of_ne_zero ht) (sub_pos.mpr hxy)
  nlinarith only [hp]

end LinePackings
