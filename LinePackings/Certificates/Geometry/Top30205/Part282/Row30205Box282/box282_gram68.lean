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

private def box282_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box282_gram2_right.bind (run signs 11 0xb083b0535062605253b7b3a665b360b3b093b083b391))).map Grid.toRows)
private def box282_gram68_run0 : Option (Grid 12) := box282_gram68_run0Rows.map Grid.ofRows
private theorem box282_gram68_run0_eq : (box282_gram2_right.bind (run signs 11 0xb083b0535062605253b7b3a665b360b3b093b083b391)) = box282_gram68_run0 := by decide +kernel

private theorem box282_gram68_run : box282_gram2_right.bind (run signs 11 0xb083b0535062605253b7b3a665b360b3b093b083b391) = box282_gram68_run0 :=
  box282_gram68_run0_eq

def box282_gram68 : Tree 12 := .close 11 0xb083b0535062605253b7b3a665b360b3b093b083b391
theorem box282_gram68_checked : box282_gram68.checkToFrom signs ((TwelveFrame.finish placements) bounds282) box282_gram2_right = true :=
  Tree.checkToFrom_close_eq box282_gram68_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
