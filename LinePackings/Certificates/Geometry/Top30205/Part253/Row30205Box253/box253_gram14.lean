module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part253.Row30205Box253.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part253.Row30205Box253.Bounds

/-! # Gram and frame checks on coherence interval 253
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box253_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram13_left.bind (run signs 16 0x842042b940b882b6b496b296b096b28686536453658290525431319082303120))).map Grid.toRows)
private def box253_gram14_run0 : Option (Grid 12) := box253_gram14_run0Rows.map Grid.ofRows
private theorem box253_gram14_run0_eq : (box253_gram13_left.bind (run signs 16 0x842042b940b882b6b496b296b096b28686536453658290525431319082303120)) = box253_gram14_run0 := by decide +kernel

private theorem box253_gram14_run : box253_gram13_left.bind (run signs 16 0x842042b940b882b6b496b296b096b28686536453658290525431319082303120) = box253_gram14_run0 :=
  box253_gram14_run0_eq

def box253_gram14 : Tree 12 := .close 16 0x842042b940b882b6b496b296b096b28686536453658290525431319082303120
theorem box253_gram14_checked : box253_gram14.checkToFrom signs ((TwelveFrame.finish placements) bounds253) box253_gram13_left = true :=
  Tree.checkToFrom_close_eq box253_gram14_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
