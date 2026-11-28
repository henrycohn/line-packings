module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part266.Row30205Box266.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part266.Row30205Box266.Bounds

/-! # Gram and frame checks on coherence interval 266
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box266_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box266_gram66_right.bind (run signs 10 0x206565b360b35093b0835083b6539543b0729052))).map Grid.toRows)
private def box266_gram82_run0 : Option (Grid 12) := box266_gram82_run0Rows.map Grid.ofRows
private theorem box266_gram82_run0_eq : (box266_gram66_right.bind (run signs 10 0x206565b360b35093b0835083b6539543b0729052)) = box266_gram82_run0 := by decide +kernel

private theorem box266_gram82_run : box266_gram66_right.bind (run signs 10 0x206565b360b35093b0835083b6539543b0729052) = box266_gram82_run0 :=
  box266_gram82_run0_eq

def box266_gram82 : Tree 12 := .close 10 0x206565b360b35093b0835083b6539543b0729052
theorem box266_gram82_checked : box266_gram82.checkToFrom signs ((TwelveFrame.finish placements) bounds266) box266_gram66_right = true :=
  Tree.checkToFrom_close_eq box266_gram82_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
