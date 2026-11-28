module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part281.Row30205Box281.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part281.Row30205Box281.Bounds

/-! # Gram and frame checks on coherence interval 281
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box281_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box281_gram56_left.bind (run signs 19 0x605365825062823085b753b785b632b6b2868265326587b385b365b360b3b083865365828230))).map Grid.toRows)
private def box281_gram57_run0 : Option (Grid 12) := box281_gram57_run0Rows.map Grid.ofRows
private theorem box281_gram57_run0_eq : (box281_gram56_left.bind (run signs 19 0x605365825062823085b753b785b632b6b2868265326587b385b365b360b3b083865365828230)) = box281_gram57_run0 := by decide +kernel

private theorem box281_gram57_run : box281_gram56_left.bind (run signs 19 0x605365825062823085b753b785b632b6b2868265326587b385b365b360b3b083865365828230) = box281_gram57_run0 :=
  box281_gram57_run0_eq

def box281_gram57 : Tree 12 := .close 19 0x605365825062823085b753b785b632b6b2868265326587b385b365b360b3b083865365828230
theorem box281_gram57_checked : box281_gram57.checkToFrom signs ((TwelveFrame.finish placements) bounds281) box281_gram56_left = true :=
  Tree.checkToFrom_close_eq box281_gram57_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
