module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part297.Row30205Box297.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part297.Row30205Box297.Bounds

/-! # Gram and frame checks on coherence interval 297
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box297_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box297_gram13_left.bind (run signs 19 0x432042b943b832b840b882b6b496b296b096b2868653b4536453658290525431319082303120))).map Grid.toRows)
private def box297_gram14_run0 : Option (Grid 12) := box297_gram14_run0Rows.map Grid.ofRows
private theorem box297_gram14_run0_eq : (box297_gram13_left.bind (run signs 19 0x432042b943b832b840b882b6b496b296b096b2868653b4536453658290525431319082303120)) = box297_gram14_run0 := by decide +kernel

private theorem box297_gram14_run : box297_gram13_left.bind (run signs 19 0x432042b943b832b840b882b6b496b296b096b2868653b4536453658290525431319082303120) = box297_gram14_run0 :=
  box297_gram14_run0_eq

def box297_gram14 : Tree 12 := .close 19 0x432042b943b832b840b882b6b496b296b096b2868653b4536453658290525431319082303120
theorem box297_gram14_checked : box297_gram14.checkToFrom signs ((TwelveFrame.finish placements) bounds297) box297_gram13_left = true :=
  Tree.checkToFrom_close_eq box297_gram14_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
