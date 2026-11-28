module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part285.Row30205Box285.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part285.Row30205Box285.Bounds

/-! # Gram and frame checks on coherence interval 285
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box285_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box285_gram23_left.bind (run signs 3 0x206565b360b3))).map Grid.toRows)
private def box285_gram24_run0 : Option (Grid 12) := box285_gram24_run0Rows.map Grid.ofRows
private theorem box285_gram24_run0_eq : (box285_gram23_left.bind (run signs 3 0x206565b360b3)) = box285_gram24_run0 := by decide +kernel

private theorem box285_gram24_run : box285_gram23_left.bind (run signs 3 0x206565b360b3) = box285_gram24_run0 :=
  box285_gram24_run0_eq

def box285_gram24 : Tree 12 := .close 3 0x206565b360b3
theorem box285_gram24_checked : box285_gram24.checkToFrom signs ((TwelveFrame.finish placements) bounds285) box285_gram23_left = true :=
  Tree.checkToFrom_close_eq box285_gram24_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
