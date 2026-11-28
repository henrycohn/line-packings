module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part307.Row30205Box307.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part307.Row30205Box307.Bounds

/-! # Gram and frame checks on coherence interval 307
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box307_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box307_gram2_right.bind (run signs 10 0xb083b0535062605253b7b3a665b360b3b083b391))).map Grid.toRows)
private def box307_gram94_run0 : Option (Grid 12) := box307_gram94_run0Rows.map Grid.ofRows
private theorem box307_gram94_run0_eq : (box307_gram2_right.bind (run signs 10 0xb083b0535062605253b7b3a665b360b3b083b391)) = box307_gram94_run0 := by decide +kernel

private theorem box307_gram94_run : box307_gram2_right.bind (run signs 10 0xb083b0535062605253b7b3a665b360b3b083b391) = box307_gram94_run0 :=
  box307_gram94_run0_eq

def box307_gram94 : Tree 12 := .close 10 0xb083b0535062605253b7b3a665b360b3b083b391
theorem box307_gram94_checked : box307_gram94.checkToFrom signs ((TwelveFrame.finish placements) bounds307) box307_gram2_right = true :=
  Tree.checkToFrom_close_eq box307_gram94_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
