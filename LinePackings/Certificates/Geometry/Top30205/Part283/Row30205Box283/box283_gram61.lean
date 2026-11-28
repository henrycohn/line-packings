module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part283.Row30205Box283.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part283.Row30205Box283.Bounds

/-! # Gram and frame checks on coherence interval 283
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box283_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box283_gram60_left.bind (run signs 7 0x8053506285b753b787b365b360b3))).map Grid.toRows)
private def box283_gram61_run0 : Option (Grid 12) := box283_gram61_run0Rows.map Grid.ofRows
private theorem box283_gram61_run0_eq : (box283_gram60_left.bind (run signs 7 0x8053506285b753b787b365b360b3)) = box283_gram61_run0 := by decide +kernel

private theorem box283_gram61_run : box283_gram60_left.bind (run signs 7 0x8053506285b753b787b365b360b3) = box283_gram61_run0 :=
  box283_gram61_run0_eq

def box283_gram61 : Tree 12 := .close 7 0x8053506285b753b787b365b360b3
theorem box283_gram61_checked : box283_gram61.checkToFrom signs ((TwelveFrame.finish placements) bounds283) box283_gram60_left = true :=
  Tree.checkToFrom_close_eq box283_gram61_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
