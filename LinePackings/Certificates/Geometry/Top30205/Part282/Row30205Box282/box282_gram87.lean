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

private def box282_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box282_gram81_right.bind (run signs 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210))).map Grid.toRows)
private def box282_gram87_run0 : Option (Grid 12) := box282_gram87_run0Rows.map Grid.ofRows
private theorem box282_gram87_run0_eq : (box282_gram81_right.bind (run signs 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210)) = box282_gram87_run0 := by decide +kernel

private theorem box282_gram87_run : box282_gram81_right.bind (run signs 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210) = box282_gram87_run0 :=
  box282_gram87_run0_eq

def box282_gram87 : Tree 12 := .close 31 0x645265425431312042b921b943b853b732b6b2966485b265926542653265b1652165918495b385b365b361b3b493b45364539543658293b1543131208210
theorem box282_gram87_checked : box282_gram87.checkToFrom signs ((TwelveFrame.finish placements) bounds282) box282_gram81_right = true :=
  Tree.checkToFrom_close_eq box282_gram87_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
