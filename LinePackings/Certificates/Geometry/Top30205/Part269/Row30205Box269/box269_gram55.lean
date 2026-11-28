module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part269.Row30205Box269.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part269.Row30205Box269.Bounds

/-! # Gram and frame checks on coherence interval 269
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box269_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box269_gram54_left.bind (run signs 10 0x605365825062823085b632b6826565b360b3b083))).map Grid.toRows)
private def box269_gram55_run0 : Option (Grid 12) := box269_gram55_run0Rows.map Grid.ofRows
private theorem box269_gram55_run0_eq : (box269_gram54_left.bind (run signs 10 0x605365825062823085b632b6826565b360b3b083)) = box269_gram55_run0 := by decide +kernel

private theorem box269_gram55_run : box269_gram54_left.bind (run signs 10 0x605365825062823085b632b6826565b360b3b083) = box269_gram55_run0 :=
  box269_gram55_run0_eq

def box269_gram55 : Tree 12 := .close 10 0x605365825062823085b632b6826565b360b3b083
theorem box269_gram55_checked : box269_gram55.checkToFrom signs ((TwelveFrame.finish placements) bounds269) box269_gram54_left = true :=
  Tree.checkToFrom_close_eq box269_gram55_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
