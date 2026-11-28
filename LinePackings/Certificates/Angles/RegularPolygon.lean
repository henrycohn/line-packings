module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Convexity of the regular spherical polygon angle

For a regular polygon with equal contact sides the angle is
`arccos (1 - A * (1 - cos α))`, with `A = 4 cos²(π/k)`.
On its geometric domain its derivative is nonnegative and the square
of that derivative is `1 + 2*(A-1)/(1 + cos γ)`. This expression
increases with α. Thus the endpoint tests give bounds on an entire chord.
-/

@[expose] public section
namespace LinePackings

open Set Real

noncomputable def regularAngleCos (A x : ℝ) : ℝ := 1 - A*(1-cos x)
noncomputable def regularAngle (A x : ℝ) : ℝ := arccos (regularAngleCos A x)

private theorem regularAngleCos_antitone {A : ℝ} (hA : 0 ≤ A) :
    AntitoneOn (regularAngleCos A) (Icc 0 π) := by
  intro x hx y hy hxy
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy) 1) hA) 1

private theorem regularAngle_hasDerivAt {A x : ℝ}
    (hm : -1 < regularAngleCos A x) (hp : regularAngleCos A x < 1) :
    HasDerivAt (regularAngle A)
      (A * sin x / sqrt (1 - regularAngleCos A x ^ 2)) x := by
  have hc := (((hasDerivAt_cos x).const_sub 1).const_mul A).const_sub 1
  convert (hasDerivAt_arccos hm.ne' hp.ne).comp x hc using 1 <;>
    first | rfl | (dsimp only [regularAngleCos]; ring)

private theorem sq_regularAngle_deriv {A x : ℝ}
    (hm : -1 < regularAngleCos A x) (hp : regularAngleCos A x < 1) :
    (deriv (regularAngle A) x)^2 = 1 + 2*(A-1)/(1+regularAngleCos A x) := by
  let u := regularAngleCos A x
  have hp' : 0 < 1+u := by linarith only [hm]
  have hm' : 0 < 1-u := by linarith only [hp]
  have hs : 0 < 1-u^2 := by nlinarith only [mul_pos hp' hm']
  rw [(regularAngle_hasDerivAt hm hp).deriv, div_pow, sq_sqrt hs.le]
  change (A * sin x)^2 / (1-u^2) = 1 + 2*(A-1)/(1+u)
  field_simp [hs.ne',hp'.ne']
  rw [sin_sq]
  dsimp only [u, regularAngleCos]
  ring

theorem convexOn_regularAngle {A l r : ℝ} (hA : 1 ≤ A) (hl : 0 < l)
    (hr : r ≤ π) (hdom : -1 < regularAngleCos A r) :
    ConvexOn ℝ (Icc l r) (regularAngle A) := by
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have domain {x : ℝ} (hx : x ∈ Icc l r) :
      -1 < regularAngleCos A x ∧ regularAngleCos A x < 1 := by
    have hx0 := hl.trans_le hx.1
    have hxπ := hx.2.trans hr
    have hc := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hxπ hx0
    rw [cos_zero] at hc
    exact ⟨hdom.trans_le (regularAngleCos_antitone hA'.le ⟨hx0.le,hxπ⟩
      ⟨hx0.le.trans hx.2,hr⟩ hx.2), sub_lt_self _ (mul_pos hA' (sub_pos.mpr hc))⟩
  apply MonotoneOn.convexOn_of_deriv (convex_Icc ..)
  · unfold regularAngle regularAngleCos
    fun_prop
  · intro x hx
    obtain ⟨hm,hp⟩ := domain (interior_subset hx)
    exact (regularAngle_hasDerivAt hm hp).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' : x ∈ Icc l r := interior_subset hx
    have hy' : y ∈ Icc l r := interior_subset hy
    obtain ⟨xm,xp⟩ := domain hx'
    obtain ⟨ym,yp⟩ := domain hy'
    have hpos {z : ℝ} (hz : z ∈ Icc l r) : 0 ≤ deriv (regularAngle A) z := by
      rw [(regularAngle_hasDerivAt (domain hz).1 (domain hz).2).deriv]
      exact div_nonneg (mul_nonneg hA'.le (sin_nonneg_of_nonneg_of_le_pi
        (hl.le.trans hz.1) (hz.2.trans hr))) (sqrt_nonneg _)
    apply (sq_le_sq₀ (hpos hx') (hpos hy')).mp
    rw [sq_regularAngle_deriv xm xp, sq_regularAngle_deriv ym yp]
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr hA))
      (by linarith only [ym])
    exact add_le_add le_rfl (regularAngleCos_antitone hA'.le ⟨hl.le.trans hx'.1,hx'.2.trans hr⟩
      ⟨hl.le.trans hy'.1,hy'.2.trans hr⟩ hxy)

end LinePackings
