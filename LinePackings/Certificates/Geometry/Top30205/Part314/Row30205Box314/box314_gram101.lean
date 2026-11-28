module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part314.Row30205Box314.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part314.Row30205Box314.Bounds

/-! # Gram and frame checks on coherence interval 314
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box314_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box314_gram100_left.bind (run signs 7 0x6320326565b360b3b08365828230))).map Grid.toRows)
private def box314_gram101_run0 : Option (Grid 12) := box314_gram101_run0Rows.map Grid.ofRows
private theorem box314_gram101_run0_eq : (box314_gram100_left.bind (run signs 7 0x6320326565b360b3b08365828230)) = box314_gram101_run0 := by decide +kernel

private theorem box314_gram101_run : box314_gram100_left.bind (run signs 7 0x6320326565b360b3b08365828230) = box314_gram101_run0 :=
  box314_gram101_run0_eq

def box314_gram101 : Tree 12 := .close 7 0x6320326565b360b3b08365828230
theorem box314_gram101_checked : box314_gram101.checkToFrom signs ((TwelveFrame.finish placements) bounds314) box314_gram100_left = true :=
  Tree.checkToFrom_close_eq box314_gram101_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
