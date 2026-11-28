module

public import LinePackings.Geometry.Spherical.UnitSphere
public import LinePackings.Geometry.UnitRadialCoordinates
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Whole closed-disk coordinates from unit directions and closed radii

The target is the independently defined standard closed unit ball.
The exact fibers identify the directions only at radius zero. Every disk
point is represented, and the projection is continuous on the whole compact
product, including the collapsed zero-radius circle.
-/

public section

namespace LinePackings

/-- The literal point of the standard closed disk at direction `u` and radius `r`. -/
@[expose] noncomputable def closedBallRadialPoint (u : UnitSphere ℂ) (r : unitInterval) :
    Metric.closedBall (0 : ℂ) 1 :=
  ⟨(r : ℝ) • u.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_unitInterval_smul r (unitSphere_norm u)]
    exact r.property.2⟩

theorem norm_closedBallRadialPoint (u : UnitSphere ℂ) (r : unitInterval) :
    ‖(closedBallRadialPoint u r).val‖ = (r : ℝ) :=
  norm_unitInterval_smul r (unitSphere_norm u)

theorem closedBallRadialPoint_zero (u : UnitSphere ℂ) :
    (closedBallRadialPoint u 0).val = 0 := by
  change (0 : ℝ) • u.val = 0
  exact zero_smul ℝ u.val

theorem closedBallRadialPoint_one (u : UnitSphere ℂ) :
    (closedBallRadialPoint u 1).val = u.val := by
  change (1 : ℝ) • u.val = u.val
  exact one_smul ℝ u.val

theorem closedBallRadialPoint_eq_iff (u v : UnitSphere ℂ) (r s : unitInterval) :
    closedBallRadialPoint u r = closedBallRadialPoint v s ↔ r = s ∧ (r = 0 ∨ u = v) := by
  constructor
  · intro h
    have hval := congrArg Subtype.val h
    obtain ⟨hrs,hrest⟩ := (unitInterval_smul_eq_iff r s (unitSphere_norm u) (unitSphere_norm v)).mp hval
    exact ⟨hrs,hrest.elim Or.inl (fun h => Or.inr (Subtype.ext h))⟩
  · rintro ⟨rfl,hzero | rfl⟩
    · subst r
      exact Subtype.ext ((closedBallRadialPoint_zero u).trans (closedBallRadialPoint_zero v).symm)
    · rfl

theorem continuous_closedBallRadialPoint :
    Continuous (fun p : UnitSphere ℂ × unitInterval => closedBallRadialPoint p.1 p.2) :=
  (continuous_snd.subtype_val.smul continuous_fst.subtype_val).subtype_mk _

theorem closedBallRadialPoint_surjective :
    Function.Surjective (fun p : UnitSphere ℂ × unitInterval => closedBallRadialPoint p.1 p.2) := by
  intro z
  by_cases hz : z.val = 0
  · let u : UnitSphere ℂ := ⟨1,by simp only [mem_sphere_zero_iff_norm,norm_one]⟩
    exact ⟨(u,0),Subtype.ext ((closedBallRadialPoint_zero u).trans hz.symm)⟩
  · let u : UnitSphere ℂ := ⟨NormedSpace.normalize z.val,
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz)⟩
    let r : unitInterval := ⟨‖z.val‖,norm_nonneg _,by
      simpa only [Metric.mem_closedBall,dist_zero_right] using z.property⟩
    refine ⟨(u,r),Subtype.ext ?_⟩
    exact NormedSpace.norm_smul_normalize z.val

end LinePackings
