module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part268.Row30205Box268.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part268.Row30205Box268.Bounds

/-! # Gram and frame checks on coherence interval 268
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box268_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box268_gram54_left.bind (run signs 10 0x605365825062823085b632b6826565b360b3b083))).map Grid.toRows)
private def box268_gram55_run0 : Option (Grid 12) := box268_gram55_run0Rows.map Grid.ofRows
private theorem box268_gram55_run0_eq : (box268_gram54_left.bind (run signs 10 0x605365825062823085b632b6826565b360b3b083)) = box268_gram55_run0 := by decide +kernel

private theorem box268_gram55_run : box268_gram54_left.bind (run signs 10 0x605365825062823085b632b6826565b360b3b083) = box268_gram55_run0 :=
  box268_gram55_run0_eq

def box268_gram55 : Tree 12 := .close 10 0x605365825062823085b632b6826565b360b3b083
theorem box268_gram55_checked : box268_gram55.checkToFrom signs ((TwelveFrame.finish placements) bounds268) box268_gram54_left = true :=
  Tree.checkToFrom_close_eq box268_gram55_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
