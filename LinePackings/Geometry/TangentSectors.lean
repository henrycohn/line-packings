module

public import LinePackings.Geometry.Convex.ConeGluing
public import LinePackings.Geometry.Spherical.Gnomonic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Local spherical sectors control whole convex cones

The affine path `p+t*(x-<p,x>p)` stays in the gnomonic plane for all real
parameters. For small positive parameters it is a nonnegative combination
of `p` and `x`. Its normalized image therefore supplies actual local points
of the old cone, allowing a local sector condition to control every `x`.
-/

@[expose] public section

namespace LinePackings

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def tangentProjectionMap (p : UnitSphere E) : E →ₗ[ℝ] E :=
  LinearMap.id-(innerSL ℝ p.val).toLinearMap.smulRight p.val

theorem tangentProjectionMap_apply (p : UnitSphere E) (x : E) :
    tangentProjectionMap p x = x-inner ℝ p.val x • p.val := rfl

theorem inner_tangentProjectionMap (p : UnitSphere E) (x : E) :
    inner ℝ p.val (tangentProjectionMap p x) = 0 := by
  rw [tangentProjectionMap_apply,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,unitSphere_norm,one_pow,mul_one,sub_self]

theorem tangentProjectionMap_self (p : UnitSphere E) : tangentProjectionMap p p.val = 0 := by
  rw [tangentProjectionMap_apply,real_inner_self_eq_norm_sq,unitSphere_norm,one_pow,one_smul,sub_self]

theorem tangentProjectionMap_eq_zero_iff (p : UnitSphere E) (x : E) :
    tangentProjectionMap p x = 0 ↔ x = inner ℝ p.val x • p.val := by
  rw [tangentProjectionMap_apply,sub_eq_zero]

theorem inner_tangentProjectionMap_of_perp (p : UnitSphere E) {w : E}
    (hw : inner ℝ p.val w = 0) (x : E) :
    inner ℝ w (tangentProjectionMap p x) = inner ℝ w x := by
  have hw' : inner ℝ w p.val = 0 := by rw [real_inner_comm]; exact hw
  rw [tangentProjectionMap_apply,inner_sub_right,real_inner_smul_right,hw',mul_zero,sub_zero]

theorem tangentProjectionMap_ne_zero (p q : UnitSphere E)
    (hlo : -1 < inner ℝ p.val q.val) (hhi : inner ℝ p.val q.val < 1) :
    tangentProjectionMap p q.val ≠ 0 := by
  have hn : ‖tangentProjectionMap p q.val‖^2 = 1-(inner ℝ p.val q.val)^2 := by
    rw [tangentProjectionMap_apply,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
      unitSphere_norm,unitSphere_norm,mul_one,real_inner_smul_right,
      real_inner_comm q.val p.val,sq_abs]
    ring
  have hpos := mul_pos (by linarith only [hlo] : 0 < 1+inner ℝ p.val q.val) (sub_pos.mpr hhi)
  intro hzero
  rw [hzero,norm_zero,zero_pow (by decide)] at hn
  nlinarith only [hn,hpos]

theorem inner_sector_sum_pos (u v : UnitSphere E) (huv : -1 < inner ℝ u.val v.val)
    {x : E} (hx : x ∈ PointedCone.hull ℝ ({u.val,v.val} : Set E)) (hx0 : x ≠ 0) :
    0 < inner ℝ (u.val+v.val) x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := mem_coneHull_pair.mp hx
  have hab : 0 < a+b := by
    by_contra! h
    have ha0 : a = 0 := by linarith only [ha,hb,h]
    have hb0 : b = 0 := by linarith only [ha,hb,h]
    exact hx0 (by rw [ha0,hb0,zero_smul,zero_smul,zero_add])
  have hh : 0 < 1+inner ℝ u.val v.val := by linarith only [huv]
  have heq : inner ℝ (u.val+v.val) (a • u.val+b • v.val) =
      (a+b)*(1+inner ℝ u.val v.val) := by
    simp only [inner_add_left,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,unitSphere_norm,one_pow,mul_one,real_inner_comm v.val u.val]
    ring
  rw [heq]
  exact mul_pos hab hh

theorem inner_sector_sum_nonneg (u v : UnitSphere E) (huv : -1 < inner ℝ u.val v.val)
    {x : E} (hx : x ∈ PointedCone.hull ℝ ({u.val,v.val} : Set E)) :
    0 ≤ inner ℝ (u.val+v.val) x := by
  by_cases hx0 : x = 0
  · rw [hx0,inner_zero_right]
  · exact (inner_sector_sum_pos u v huv hx hx0).le

theorem tangentProjection_mem_of_local_sector (p : UnitSphere E) (C S : PointedCone ℝ E)
    (hp : p.val ∈ C)
    (hlocal : ∀ᶠ z : OpenHemisphere p in 𝓝 (⟨p,self_mem_hemisphere p⟩ : OpenHemisphere p),
      z.val.val ∈ C → (gnomonicProjection p z).val-p.val ∈ S)
    {x : E} (hx : x ∈ C) : tangentProjectionMap p x ∈ S := by
  let z : ℝ → GnomonicPlane p := fun t => ⟨p.val+t • tangentProjectionMap p x,by
    rw [inner_add_right,real_inner_smul_right,inner_tangentProjectionMap,mul_zero,add_zero,
      real_inner_self_eq_norm_sq,unitSphere_norm,one_pow]⟩
  let y : ℝ → OpenHemisphere p := fun t => gnomonicNormalization p (z t)
  have hycont : Continuous y := (continuous_gnomonicNormalization p).comp
    ((continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _)
  have hyzero : y 0 = ⟨p,self_mem_hemisphere p⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    change NormedSpace.normalize (p.val+(0:ℝ) • tangentProjectionMap p x) = p.val
    rw [zero_smul,add_zero,NormedSpace.normalize_eq_self_of_norm_eq_one (unitSphere_norm p)]
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), (y t).val.val ∈ C →
      (gnomonicProjection p (y t)).val-p.val ∈ S :=
    (hycont.continuousAt (x := (0 : ℝ))).eventually (by simpa only [hyzero] using hlocal)
  have hcoef : ∀ᶠ t in 𝓝 (0 : ℝ), t*inner ℝ p.val x < 1 :=
    (continuous_id.mul continuous_const).continuousAt.eventually_lt_const (by simp)
  have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((y t).val.val ∈ C → (gnomonicProjection p (y t)).val-p.val ∈ S) ∧
        t*inner ℝ p.val x < 1 ∧ 0 < t :=
    (hnear.filter_mono nhdsWithin_le_nhds).and
      ((hcoef.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨t,ht,hcoef,ht0⟩ := hevent.exists
  have hz : (z t).val ∈ C := by
    have hm := C.add_mem (PointedCone.smul_mem C (sub_pos.mpr hcoef).le hp)
      (PointedCone.smul_mem C ht0.le hx)
    have heq : (1-t*inner ℝ p.val x) • p.val+t • x = (z t).val := by
      dsimp only [z]
      rw [tangentProjectionMap_apply]
      module
    exact heq ▸ hm
  have hy : (y t).val.val ∈ C :=
    PointedCone.smul_mem C (inv_nonneg.mpr (norm_nonneg _)) hz
  have hs := ht hy
  change (gnomonicProjection p (gnomonicNormalization p (z t))).val-p.val ∈ S at hs
  rw [gnomonicProjection_normalization] at hs
  change p.val+t • tangentProjectionMap p x-p.val ∈ S at hs
  rw [add_sub_cancel_left] at hs
  exact (PointedCone.smul_mem_iff S ht0).mp hs

end LinePackings
