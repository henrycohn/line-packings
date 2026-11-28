module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part301.Row30205Box301.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part301.Row30205Box301.Bounds

/-! # Gram and frame checks on coherence interval 301
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box301_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box301_gram38_left.bind (run signs 11 0x62b992b6b296b265926565b395436582543131208210))).map Grid.toRows)
private def box301_gram39_run0 : Option (Grid 12) := box301_gram39_run0Rows.map Grid.ofRows
private theorem box301_gram39_run0_eq : (box301_gram38_left.bind (run signs 11 0x62b992b6b296b265926565b395436582543131208210)) = box301_gram39_run0 := by decide +kernel

private theorem box301_gram39_run : box301_gram38_left.bind (run signs 11 0x62b992b6b296b265926565b395436582543131208210) = box301_gram39_run0 :=
  box301_gram39_run0_eq

def box301_gram39 : Tree 12 := .close 11 0x62b992b6b296b265926565b395436582543131208210
theorem box301_gram39_checked : box301_gram39.checkToFrom signs ((TwelveFrame.finish placements) bounds301) box301_gram38_left = true :=
  Tree.checkToFrom_close_eq box301_gram39_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
