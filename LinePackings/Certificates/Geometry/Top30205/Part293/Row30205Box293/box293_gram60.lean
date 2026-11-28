module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part293.Row30205Box293.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part293.Row30205Box293.Bounds

/-! # Gram and frame checks on coherence interval 293
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box293_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box293_gram59_left.bind (run signs 3 0x605265b360b3))).map Grid.toRows)
private def box293_gram60_run0 : Option (Grid 12) := box293_gram60_run0Rows.map Grid.ofRows
private theorem box293_gram60_run0_eq : (box293_gram59_left.bind (run signs 3 0x605265b360b3)) = box293_gram60_run0 := by decide +kernel

private theorem box293_gram60_run : box293_gram59_left.bind (run signs 3 0x605265b360b3) = box293_gram60_run0 :=
  box293_gram60_run0_eq

def box293_gram60 : Tree 12 := .close 3 0x605265b360b3
theorem box293_gram60_checked : box293_gram60.checkToFrom signs ((TwelveFrame.finish placements) bounds293) box293_gram59_left = true :=
  Tree.checkToFrom_close_eq box293_gram60_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
