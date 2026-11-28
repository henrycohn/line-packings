module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part235.Row30205Box235.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part235.Row30205Box235.Bounds

/-! # Gram and frame checks on coherence interval 235
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box235_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box235_gram2_right.bind (run signs 14 0x80535062605253b785b6b3a665b360b3b083867386536582b3918230))).map Grid.toRows)
private def box235_gram32_run0 : Option (Grid 12) := box235_gram32_run0Rows.map Grid.ofRows
private theorem box235_gram32_run0_eq : (box235_gram2_right.bind (run signs 14 0x80535062605253b785b6b3a665b360b3b083867386536582b3918230)) = box235_gram32_run0 := by decide +kernel

private theorem box235_gram32_run : box235_gram2_right.bind (run signs 14 0x80535062605253b785b6b3a665b360b3b083867386536582b3918230) = box235_gram32_run0 :=
  box235_gram32_run0_eq

def box235_gram32 : Tree 12 := .close 14 0x80535062605253b785b6b3a665b360b3b083867386536582b3918230
theorem box235_gram32_checked : box235_gram32.checkToFrom signs ((TwelveFrame.finish placements) bounds235) box235_gram2_right = true :=
  Tree.checkToFrom_close_eq box235_gram32_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
