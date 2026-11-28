module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part311.Row30205Box311.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part311.Row30205Box311.Bounds

/-! # Gram and frame checks on coherence interval 311
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box311_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box311_gram92_left.bind (run signs 12 0x70b5b075708350838053506285b753b787b365b360b3b083))).map Grid.toRows)
private def box311_gram93_run0 : Option (Grid 12) := box311_gram93_run0Rows.map Grid.ofRows
private theorem box311_gram93_run0_eq : (box311_gram92_left.bind (run signs 12 0x70b5b075708350838053506285b753b787b365b360b3b083)) = box311_gram93_run0 := by decide +kernel

private theorem box311_gram93_run : box311_gram92_left.bind (run signs 12 0x70b5b075708350838053506285b753b787b365b360b3b083) = box311_gram93_run0 :=
  box311_gram93_run0_eq

def box311_gram93 : Tree 12 := .close 12 0x70b5b075708350838053506285b753b787b365b360b3b083
theorem box311_gram93_checked : box311_gram93.checkToFrom signs ((TwelveFrame.finish placements) bounds311) box311_gram92_left = true :=
  Tree.checkToFrom_close_eq box311_gram93_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
