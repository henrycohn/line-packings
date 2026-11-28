module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part270.Row30205Box270.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part270.Row30205Box270.Bounds

/-! # Gram and frame checks on coherence interval 270
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box270_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box270_gram48_left.bind (run signs 7 0x6320326565b360b3b08365828230))).map Grid.toRows)
private def box270_gram49_run0 : Option (Grid 12) := box270_gram49_run0Rows.map Grid.ofRows
private theorem box270_gram49_run0_eq : (box270_gram48_left.bind (run signs 7 0x6320326565b360b3b08365828230)) = box270_gram49_run0 := by decide +kernel

private theorem box270_gram49_run : box270_gram48_left.bind (run signs 7 0x6320326565b360b3b08365828230) = box270_gram49_run0 :=
  box270_gram49_run0_eq

def box270_gram49 : Tree 12 := .close 7 0x6320326565b360b3b08365828230
theorem box270_gram49_checked : box270_gram49.checkToFrom signs ((TwelveFrame.finish placements) bounds270) box270_gram48_left = true :=
  Tree.checkToFrom_close_eq box270_gram49_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
