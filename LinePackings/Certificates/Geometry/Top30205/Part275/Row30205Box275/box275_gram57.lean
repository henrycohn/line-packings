module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part275.Row30205Box275.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part275.Row30205Box275.Bounds

/-! # Gram and frame checks on coherence interval 275
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box275_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box275_gram56_left.bind (run signs 14 0x605365825062823053b785b632b632b5b265826585b365b360b3b083))).map Grid.toRows)
private def box275_gram57_run0 : Option (Grid 12) := box275_gram57_run0Rows.map Grid.ofRows
private theorem box275_gram57_run0_eq : (box275_gram56_left.bind (run signs 14 0x605365825062823053b785b632b632b5b265826585b365b360b3b083)) = box275_gram57_run0 := by decide +kernel

private theorem box275_gram57_run : box275_gram56_left.bind (run signs 14 0x605365825062823053b785b632b632b5b265826585b365b360b3b083) = box275_gram57_run0 :=
  box275_gram57_run0_eq

def box275_gram57 : Tree 12 := .close 14 0x605365825062823053b785b632b632b5b265826585b365b360b3b083
theorem box275_gram57_checked : box275_gram57.checkToFrom signs ((TwelveFrame.finish placements) bounds275) box275_gram56_left = true :=
  Tree.checkToFrom_close_eq box275_gram57_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
