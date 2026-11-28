module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part310.Row30205Box310.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part310.Row30205Box310.Bounds

/-! # Gram and frame checks on coherence interval 310
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box310_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box310_gram115_right.bind (run signs 13 0x635253b732b6b296926595b365b39543658293b1543131208210))).map Grid.toRows)
private def box310_gram121_run0 : Option (Grid 12) := box310_gram121_run0Rows.map Grid.ofRows
private theorem box310_gram121_run0_eq : (box310_gram115_right.bind (run signs 13 0x635253b732b6b296926595b365b39543658293b1543131208210)) = box310_gram121_run0 := by decide +kernel

private theorem box310_gram121_run : box310_gram115_right.bind (run signs 13 0x635253b732b6b296926595b365b39543658293b1543131208210) = box310_gram121_run0 :=
  box310_gram121_run0_eq

def box310_gram121 : Tree 12 := .close 13 0x635253b732b6b296926595b365b39543658293b1543131208210
theorem box310_gram121_checked : box310_gram121.checkToFrom signs ((TwelveFrame.finish placements) bounds310) box310_gram115_right = true :=
  Tree.checkToFrom_close_eq box310_gram121_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
