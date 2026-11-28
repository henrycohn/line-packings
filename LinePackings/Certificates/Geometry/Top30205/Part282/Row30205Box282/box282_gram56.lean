module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part282.Row30205Box282.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part282.Row30205Box282.Bounds

/-! # Gram and frame checks on coherence interval 282
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box282_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box282_gram55_left.bind (run signs 3 0x605265b360b3))).map Grid.toRows)
private def box282_gram56_run0 : Option (Grid 12) := box282_gram56_run0Rows.map Grid.ofRows
private theorem box282_gram56_run0_eq : (box282_gram55_left.bind (run signs 3 0x605265b360b3)) = box282_gram56_run0 := by decide +kernel

private theorem box282_gram56_run : box282_gram55_left.bind (run signs 3 0x605265b360b3) = box282_gram56_run0 :=
  box282_gram56_run0_eq

def box282_gram56 : Tree 12 := .close 3 0x605265b360b3
theorem box282_gram56_checked : box282_gram56.checkToFrom signs ((TwelveFrame.finish placements) bounds282) box282_gram55_left = true :=
  Tree.checkToFrom_close_eq box282_gram56_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
