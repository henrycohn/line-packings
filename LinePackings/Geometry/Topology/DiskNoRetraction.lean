module

public import LinePackings.Geometry.Circles.CircleNoRetraction
public import LinePackings.Geometry.Circles.StandardCircleClocks

/-! # No continuous retraction from the whole standard disk to its boundary

The disk's actual convex contraction makes it simply connected. Its full
canonical circle inclusion would turn a boundary retraction into the
impossible circle retraction. Zero and the entire boundary are retained.
-/

public section

namespace LinePackings

theorem continuous_standardDiskBoundaryPoint (p : ℝ) (hp : p ≠ 0) :
    Continuous (standardDiskBoundaryPoint p hp) :=
  continuous_closedBallRadialPoint.comp
    ((standardCircleClock p hp).continuous.prodMk continuous_const)

theorem not_continuous_disk_boundary_retract
    (r : Metric.closedBall (0 : ℂ) 1 → UnitSphere ℂ) (hr : Continuous r) :
    ¬ ∀ u : UnitSphere ℂ, r (closedBallRadialPoint u 1) = u := by
  intro hfix
  let : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0,by norm_num⟩
  let e := standardCircleClock 1 (by norm_num)
  let r' : Metric.closedBall (0 : ℂ) 1 → AddCircle (1 : ℝ) := e.symm ∘ r
  have hr' : Continuous r' := e.symm.continuous.comp hr
  apply not_continuous_circle_retract (1 : ℝ) (by norm_num)
    (standardDiskBoundaryPoint 1 (by norm_num)) (continuous_standardDiskBoundaryPoint 1 (by norm_num)) r' hr'
  intro t
  change e.symm (r (closedBallRadialPoint (e t) 1)) = t
  rw [hfix,e.symm_apply_apply]

end LinePackings
