module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part284.Row30205Box284.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part284.Row30205Box284.Bounds

/-! # Gram and frame checks on coherence interval 284
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box284_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box284_gram57_left.bind (run signs 3 0x605265b360b3))).map Grid.toRows)
private def box284_gram58_run0 : Option (Grid 12) := box284_gram58_run0Rows.map Grid.ofRows
private theorem box284_gram58_run0_eq : (box284_gram57_left.bind (run signs 3 0x605265b360b3)) = box284_gram58_run0 := by decide +kernel

private theorem box284_gram58_run : box284_gram57_left.bind (run signs 3 0x605265b360b3) = box284_gram58_run0 :=
  box284_gram58_run0_eq

def box284_gram58 : Tree 12 := .close 3 0x605265b360b3
theorem box284_gram58_checked : box284_gram58.checkToFrom signs ((TwelveFrame.finish placements) bounds284) box284_gram57_left = true :=
  Tree.checkToFrom_close_eq box284_gram58_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
