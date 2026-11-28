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

private def box282_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box282_gram51_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120))).map Grid.toRows)
private def box282_gram67_run0 : Option (Grid 12) := box282_gram67_run0Rows.map Grid.ofRows
private theorem box282_gram67_run0_eq : (box282_gram51_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120)) = box282_gram67_run0 := by decide +kernel

private theorem box282_gram67_run : box282_gram51_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120) = box282_gram67_run0 :=
  box282_gram67_run0_eq

def box282_gram67 : Tree 12 := .close 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120
theorem box282_gram67_checked : box282_gram67.checkToFrom signs ((TwelveFrame.finish placements) bounds282) box282_gram51_right = true :=
  Tree.checkToFrom_close_eq box282_gram67_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
