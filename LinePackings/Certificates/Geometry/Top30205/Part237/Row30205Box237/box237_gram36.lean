module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part237.Row30205Box237.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part237.Row30205Box237.Bounds

/-! # Gram and frame checks on coherence interval 237
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box237_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram2_right.bind (run signs 14 0x80535062605253b785b6b3a665b360b3b083867386536582b3918230))).map Grid.toRows)
private def box237_gram36_run0 : Option (Grid 12) := box237_gram36_run0Rows.map Grid.ofRows
private theorem box237_gram36_run0_eq : (box237_gram2_right.bind (run signs 14 0x80535062605253b785b6b3a665b360b3b083867386536582b3918230)) = box237_gram36_run0 := by decide +kernel

private theorem box237_gram36_run : box237_gram2_right.bind (run signs 14 0x80535062605253b785b6b3a665b360b3b083867386536582b3918230) = box237_gram36_run0 :=
  box237_gram36_run0_eq

def box237_gram36 : Tree 12 := .close 14 0x80535062605253b785b6b3a665b360b3b083867386536582b3918230
theorem box237_gram36_checked : box237_gram36.checkToFrom signs ((TwelveFrame.finish placements) bounds237) box237_gram2_right = true :=
  Tree.checkToFrom_close_eq box237_gram36_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
