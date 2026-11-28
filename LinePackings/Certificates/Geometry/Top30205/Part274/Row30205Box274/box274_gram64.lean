module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part274.Row30205Box274.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part274.Row30205Box274.Bounds

/-! # Gram and frame checks on coherence interval 274
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box274_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box274_gram2_right.bind (run signs 11 0xb083b0535062605253b7b3a665b360b3b093b083b391))).map Grid.toRows)
private def box274_gram64_run0 : Option (Grid 12) := box274_gram64_run0Rows.map Grid.ofRows
private theorem box274_gram64_run0_eq : (box274_gram2_right.bind (run signs 11 0xb083b0535062605253b7b3a665b360b3b093b083b391)) = box274_gram64_run0 := by decide +kernel

private theorem box274_gram64_run : box274_gram2_right.bind (run signs 11 0xb083b0535062605253b7b3a665b360b3b093b083b391) = box274_gram64_run0 :=
  box274_gram64_run0_eq

def box274_gram64 : Tree 12 := .close 11 0xb083b0535062605253b7b3a665b360b3b093b083b391
theorem box274_gram64_checked : box274_gram64.checkToFrom signs ((TwelveFrame.finish placements) bounds274) box274_gram2_right = true :=
  Tree.checkToFrom_close_eq box274_gram64_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
