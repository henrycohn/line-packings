module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part253.Row30205Box253.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part253.Row30205Box253.Bounds

/-! # Gram and frame checks on coherence interval 253
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box253_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram2_right.bind (run signs 11 0xb083b0535062605253b7b3a665b360b3b093b083b391))).map Grid.toRows)
private def box253_gram54_run0 : Option (Grid 12) := box253_gram54_run0Rows.map Grid.ofRows
private theorem box253_gram54_run0_eq : (box253_gram2_right.bind (run signs 11 0xb083b0535062605253b7b3a665b360b3b093b083b391)) = box253_gram54_run0 := by decide +kernel

private theorem box253_gram54_run : box253_gram2_right.bind (run signs 11 0xb083b0535062605253b7b3a665b360b3b093b083b391) = box253_gram54_run0 :=
  box253_gram54_run0_eq

def box253_gram54 : Tree 12 := .close 11 0xb083b0535062605253b7b3a665b360b3b093b083b391
theorem box253_gram54_checked : box253_gram54.checkToFrom signs ((TwelveFrame.finish placements) bounds253) box253_gram2_right = true :=
  Tree.checkToFrom_close_eq box253_gram54_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
