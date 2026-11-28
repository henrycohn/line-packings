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

private def box301_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box301_gram2_right.bind (run signs 10 0xb083b0535062605253b7b3a665b360b3b083b391))).map Grid.toRows)
private def box301_gram80_run0 : Option (Grid 12) := box301_gram80_run0Rows.map Grid.ofRows
private theorem box301_gram80_run0_eq : (box301_gram2_right.bind (run signs 10 0xb083b0535062605253b7b3a665b360b3b083b391)) = box301_gram80_run0 := by decide +kernel

private theorem box301_gram80_run : box301_gram2_right.bind (run signs 10 0xb083b0535062605253b7b3a665b360b3b083b391) = box301_gram80_run0 :=
  box301_gram80_run0_eq

def box301_gram80 : Tree 12 := .close 10 0xb083b0535062605253b7b3a665b360b3b083b391
theorem box301_gram80_checked : box301_gram80.checkToFrom signs ((TwelveFrame.finish placements) bounds301) box301_gram2_right = true :=
  Tree.checkToFrom_close_eq box301_gram80_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
