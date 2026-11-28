module

public import LinePackings.Geometry.Topology.RadialDiskCoordinates
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Canonical boundary clocks independent of the geometric curve

The additive-circle clock is Mathlib's canonical circle homeomorphism.
Its whole carrier and closed-disk boundary inclusion are fixed before any
target polygon, image or disk chart is selected.
-/

public section

namespace LinePackings

/-- Mathlib's canonical homeomorphism from the period-`p` circle to the unit sphere in `ℂ`. -/
@[expose] noncomputable def standardCircleClock (p : ℝ) (hp : p ≠ 0) :
    AddCircle p ≃ₜ UnitSphere ℂ :=
  AddCircle.homeomorphCircle hp

theorem standardCircleClock_apply (p : ℝ) (hp : p ≠ 0) (x : AddCircle p) :
    (standardCircleClock p hp x).val = (AddCircle.toCircle x : ℂ) := by
  exact congrArg (fun z : Circle => (z : ℂ)) (AddCircle.homeomorphCircle_apply hp x)

/-- The same canonical boundary point in the independently defined standard closed disk. -/
@[expose] noncomputable def standardDiskBoundaryPoint (p : ℝ) (hp : p ≠ 0) (x : AddCircle p) :
    Metric.closedBall (0 : ℂ) 1 :=
  closedBallRadialPoint (standardCircleClock p hp x) 1

theorem standardDiskBoundaryPoint_val (p : ℝ) (hp : p ≠ 0) (x : AddCircle p) :
    (standardDiskBoundaryPoint p hp x).val = (AddCircle.toCircle x : ℂ) := by
  rw [standardDiskBoundaryPoint,closedBallRadialPoint_one,standardCircleClock_apply]

theorem norm_standardDiskBoundaryPoint (p : ℝ) (hp : p ≠ 0) (x : AddCircle p) :
    ‖(standardDiskBoundaryPoint p hp x).val‖ = 1 := by
  exact norm_closedBallRadialPoint (standardCircleClock p hp x) 1

end LinePackings
