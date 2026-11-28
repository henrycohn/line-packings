module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part254.Row30205Box254.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part254.Row30205Box254.Bounds

/-! # Gram and frame checks on coherence interval 254
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box254_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram44_left.bind (run signs 7 0x6320326565b360b3b08365828230))).map Grid.toRows)
private def box254_gram45_run0 : Option (Grid 12) := box254_gram45_run0Rows.map Grid.ofRows
private theorem box254_gram45_run0_eq : (box254_gram44_left.bind (run signs 7 0x6320326565b360b3b08365828230)) = box254_gram45_run0 := by decide +kernel

private theorem box254_gram45_run : box254_gram44_left.bind (run signs 7 0x6320326565b360b3b08365828230) = box254_gram45_run0 :=
  box254_gram45_run0_eq

def box254_gram45 : Tree 12 := .close 7 0x6320326565b360b3b08365828230
theorem box254_gram45_checked : box254_gram45.checkToFrom signs ((TwelveFrame.finish placements) bounds254) box254_gram44_left = true :=
  Tree.checkToFrom_close_eq box254_gram45_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
