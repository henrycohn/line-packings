module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part303.Row30205Box303.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part303.Row30205Box303.Bounds

/-! # Gram and frame checks on coherence interval 303
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box303_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box303_gram33_left.bind (run signs 10 0x30b770b55083b053506253b785b365b360b3b083))).map Grid.toRows)
private def box303_gram34_run0 : Option (Grid 12) := box303_gram34_run0Rows.map Grid.ofRows
private theorem box303_gram34_run0_eq : (box303_gram33_left.bind (run signs 10 0x30b770b55083b053506253b785b365b360b3b083)) = box303_gram34_run0 := by decide +kernel

private theorem box303_gram34_run : box303_gram33_left.bind (run signs 10 0x30b770b55083b053506253b785b365b360b3b083) = box303_gram34_run0 :=
  box303_gram34_run0_eq

def box303_gram34 : Tree 12 := .close 10 0x30b770b55083b053506253b785b365b360b3b083
theorem box303_gram34_checked : box303_gram34.checkToFrom signs ((TwelveFrame.finish placements) bounds303) box303_gram33_left = true :=
  Tree.checkToFrom_close_eq box303_gram34_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
