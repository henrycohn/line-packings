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

private def box282_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box282_gram31_left.bind (run signs 17 0x605365825062823085b753b732b6b2868265326587b385b365b360b3b08386538230))).map Grid.toRows)
private def box282_gram32_run0 : Option (Grid 12) := box282_gram32_run0Rows.map Grid.ofRows
private theorem box282_gram32_run0_eq : (box282_gram31_left.bind (run signs 17 0x605365825062823085b753b732b6b2868265326587b385b365b360b3b08386538230)) = box282_gram32_run0 := by decide +kernel

private theorem box282_gram32_run : box282_gram31_left.bind (run signs 17 0x605365825062823085b753b732b6b2868265326587b385b365b360b3b08386538230) = box282_gram32_run0 :=
  box282_gram32_run0_eq

def box282_gram32 : Tree 12 := .close 17 0x605365825062823085b753b732b6b2868265326587b385b365b360b3b08386538230
theorem box282_gram32_checked : box282_gram32.checkToFrom signs ((TwelveFrame.finish placements) bounds282) box282_gram31_left = true :=
  Tree.checkToFrom_close_eq box282_gram32_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
