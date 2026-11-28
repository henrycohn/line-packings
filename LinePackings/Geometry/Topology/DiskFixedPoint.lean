module

public import LinePackings.Geometry.Topology.DiskBoundaryRay
public import LinePackings.Geometry.Topology.DiskNoRetraction

/-! # A proved fixed-point theorem on the entire ordinary closed unit disk

A fixed-point-free continuous self-map would give the literal continuous
boundary-ray retraction. Its entire boundary is fixed, contradicting the
proved winding-number no-retraction theorem. No contraction is assumed.
-/

public section

namespace LinePackings

open scoped InnerProductSpace

theorem exists_fixedPoint_closed_disk (f : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1)
    (hf : Continuous f) : ∃ x, f x = x := by
  classical
  by_contra hfixed
  have hne (x : Metric.closedBall (0 : ℂ) 1) : x.val ≠ (f x).val := by
    intro hx
    exact hfixed ⟨x,Subtype.ext hx.symm⟩
  have hnorm (x : Metric.closedBall (0 : ℂ) 1) : ‖(f x).val‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (f x).property
  let r₀ (x : Metric.closedBall (0 : ℂ) 1) : ℂ :=
    let d := x.val-(f x).val
    let a := ‖d‖^2
    let b := ⟪(f x).val,d⟫_ℝ
    let c := ‖(f x).val‖^2
    (f x).val+((-b+Real.sqrt (b^2+a*(1-c)))/a) • d
  have hr₀ (x : Metric.closedBall (0 : ℂ) 1) : ‖r₀ x‖ = 1 :=
    disk_boundary_ray_point_norm x.val (f x).val (hnorm x) (hne x)
  have hr₀cont : Continuous r₀ := continuous_disk_boundary_ray
    Subtype.val (fun x => (f x).val) continuous_subtype_val (continuous_subtype_val.comp hf) hne
  let r : Metric.closedBall (0 : ℂ) 1 → UnitSphere ℂ :=
    fun x => ⟨r₀ x,mem_sphere_zero_iff_norm.mpr (hr₀ x)⟩
  have hrcont : Continuous r := hr₀cont.subtype_mk _
  apply not_continuous_disk_boundary_retract r hrcont
  intro u
  apply Subtype.ext
  change r₀ (closedBallRadialPoint u 1) = u.val
  have hpoint := disk_boundary_ray_point_of_norm_eq_one
    (closedBallRadialPoint u 1).val (f (closedBallRadialPoint u 1)).val
    (hnorm _) (hne _) (norm_closedBallRadialPoint u 1)
  exact hpoint.trans (closedBallRadialPoint_one u)

end LinePackings
