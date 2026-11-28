module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part248.Row30205Box248.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part248.Row30205Box248.Bounds

/-! # Gram and frame checks on coherence interval 248
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box248_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram13_left.bind (run signs 17 0x842042b940b940b882b6b496b296b096b28686536453658290525431319082303120))).map Grid.toRows)
private def box248_gram14_run0 : Option (Grid 12) := box248_gram14_run0Rows.map Grid.ofRows
private theorem box248_gram14_run0_eq : (box248_gram13_left.bind (run signs 17 0x842042b940b940b882b6b496b296b096b28686536453658290525431319082303120)) = box248_gram14_run0 := by decide +kernel

private theorem box248_gram14_run : box248_gram13_left.bind (run signs 17 0x842042b940b940b882b6b496b296b096b28686536453658290525431319082303120) = box248_gram14_run0 :=
  box248_gram14_run0_eq

def box248_gram14 : Tree 12 := .close 17 0x842042b940b940b882b6b496b296b096b28686536453658290525431319082303120
theorem box248_gram14_checked : box248_gram14.checkToFrom signs ((TwelveFrame.finish placements) bounds248) box248_gram13_left = true :=
  Tree.checkToFrom_close_eq box248_gram14_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
