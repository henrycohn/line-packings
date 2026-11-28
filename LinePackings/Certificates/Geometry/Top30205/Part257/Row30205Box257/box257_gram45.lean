module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part257.Row30205Box257.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part257.Row30205Box257.Bounds

/-! # Gram and frame checks on coherence interval 257
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box257_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box257_gram44_left.bind (run signs 7 0x6320326565b360b3b08365828230))).map Grid.toRows)
private def box257_gram45_run0 : Option (Grid 12) := box257_gram45_run0Rows.map Grid.ofRows
private theorem box257_gram45_run0_eq : (box257_gram44_left.bind (run signs 7 0x6320326565b360b3b08365828230)) = box257_gram45_run0 := by decide +kernel

private theorem box257_gram45_run : box257_gram44_left.bind (run signs 7 0x6320326565b360b3b08365828230) = box257_gram45_run0 :=
  box257_gram45_run0_eq

def box257_gram45 : Tree 12 := .close 7 0x6320326565b360b3b08365828230
theorem box257_gram45_checked : box257_gram45.checkToFrom signs ((TwelveFrame.finish placements) bounds257) box257_gram44_left = true :=
  Tree.checkToFrom_close_eq box257_gram45_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
