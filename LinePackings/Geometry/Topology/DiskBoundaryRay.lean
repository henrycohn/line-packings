module

public import LinePackings.Geometry.Topology.DiskRayQuadratic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # The literal boundary-ray formula on every pair of distinct points

The formula is continuous wherever the two points differ. If the second
point lies in the closed unit disk it lands on the unit sphere; if the first
point is already on the sphere it fixes that point. No fallback is selected.
-/

public section

namespace LinePackings

open scoped InnerProductSpace

theorem norm_add_real_smul_sq (y d : ℂ) (t : ℝ) :
    ‖y+t • d‖^2 = ‖y‖^2+2*t*⟪y,d⟫_ℝ+t^2*‖d‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem disk_boundary_ray_point_norm (x y : ℂ) (hy : ‖y‖ ≤ 1) (hne : x ≠ y) :
    let d := x-y
    let a := ‖d‖^2
    let b := ⟪y,d⟫_ℝ
    let c := ‖y‖^2
    ‖y+((-b+Real.sqrt (b^2+a*(1-c)))/a) • d‖ = 1 := by
  dsimp only
  have ha : 0 < ‖x-y‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hc : ‖y‖^2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg y)).mpr hy
  have hs := disk_ray_quadratic_identity ha hc ⟪y,x-y⟫_ℝ
  dsimp only at hs
  have hn := norm_nonneg (y+((-⟪y,x-y⟫_ℝ+Real.sqrt (⟪y,x-y⟫_ℝ^2+‖x-y‖^2*(1-‖y‖^2)))/‖x-y‖^2) • (x-y))
  have hnormsq : ‖y+((-⟪y,x-y⟫_ℝ+Real.sqrt (⟪y,x-y⟫_ℝ^2+‖x-y‖^2*(1-‖y‖^2)))/‖x-y‖^2) • (x-y)‖^2 = 1 := by
    rw [norm_add_real_smul_sq]
    exact hs
  exact (sq_eq_sq₀ hn zero_le_one).mp (by simpa only [one_pow] using hnormsq)

theorem disk_boundary_ray_point_of_norm_eq_one (x y : ℂ) (hy : ‖y‖ ≤ 1) (hne : x ≠ y)
    (hx : ‖x‖ = 1) :
    let d := x-y
    let a := ‖d‖^2
    let b := ⟪y,d⟫_ℝ
    let c := ‖y‖^2
    y+((-b+Real.sqrt (b^2+a*(1-c)))/a) • d = x := by
  dsimp only
  have ha : 0 < ‖x-y‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hc : ‖y‖^2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg y)).mpr hy
  have hb : ‖y‖^2+2*⟪y,x-y⟫_ℝ+‖x-y‖^2 = 1 := by
    rw [← norm_add_sq_real,add_sub_cancel,hx,one_pow]
  rw [disk_ray_parameter_eq_one ha hc hb,one_smul,add_sub_cancel]

theorem continuous_disk_boundary_ray {X : Type*} [TopologicalSpace X]
    (f g : X → ℂ) (hf : Continuous f) (hg : Continuous g) (hne : ∀ z, f z ≠ g z) :
    Continuous (fun z =>
      let d := f z-g z
      let a := ‖d‖^2
      let b := ⟪g z,d⟫_ℝ
      let c := ‖g z‖^2
      g z+((-b+Real.sqrt (b^2+a*(1-c)))/a) • d) := by
  have hd : Continuous (fun z => f z-g z) := hf.sub hg
  have ha : Continuous (fun z => ‖f z-g z‖^2) := hd.norm.pow 2
  have hb : Continuous (fun z => ⟪g z,f z-g z⟫_ℝ) := hg.inner hd
  have hc : Continuous (fun z => ‖g z‖^2) := hg.norm.pow 2
  have hroot : Continuous (fun z => Real.sqrt
      (⟪g z,f z-g z⟫_ℝ^2+‖f z-g z‖^2*(1-‖g z‖^2))) :=
    ((hb.pow 2).add (ha.mul (continuous_const.sub hc))).sqrt
  have ht := (hb.neg.add hroot).div ha (fun z => pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne z))))
  exact hg.add (ht.smul hd)

end LinePackings
