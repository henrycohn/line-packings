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

private def box311_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box311_gram91_right.bind (run signs 3 0x605265b360b3))).map Grid.toRows)
private def box311_gram103_run0 : Option (Grid 12) := box311_gram103_run0Rows.map Grid.ofRows
private theorem box311_gram103_run0_eq : (box311_gram91_right.bind (run signs 3 0x605265b360b3)) = box311_gram103_run0 := by decide +kernel

private theorem box311_gram103_run : box311_gram91_right.bind (run signs 3 0x605265b360b3) = box311_gram103_run0 :=
  box311_gram103_run0_eq

def box311_gram103 : Tree 12 := .close 3 0x605265b360b3
theorem box311_gram103_checked : box311_gram103.checkToFrom signs ((TwelveFrame.finish placements) bounds311) box311_gram91_right = true :=
  Tree.checkToFrom_close_eq box311_gram103_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
