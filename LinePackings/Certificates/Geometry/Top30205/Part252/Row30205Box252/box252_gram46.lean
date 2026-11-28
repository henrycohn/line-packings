module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part252.Row30205Box252.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part252.Row30205Box252.Bounds

/-! # Gram and frame checks on coherence interval 252
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box252_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram45_left.bind (run signs 7 0x6320326565b360b3b08365828230))).map Grid.toRows)
private def box252_gram46_run0 : Option (Grid 12) := box252_gram46_run0Rows.map Grid.ofRows
private theorem box252_gram46_run0_eq : (box252_gram45_left.bind (run signs 7 0x6320326565b360b3b08365828230)) = box252_gram46_run0 := by decide +kernel

private theorem box252_gram46_run : box252_gram45_left.bind (run signs 7 0x6320326565b360b3b08365828230) = box252_gram46_run0 :=
  box252_gram46_run0_eq

def box252_gram46 : Tree 12 := .close 7 0x6320326565b360b3b08365828230
theorem box252_gram46_checked : box252_gram46.checkToFrom signs ((TwelveFrame.finish placements) bounds252) box252_gram45_left = true :=
  Tree.checkToFrom_close_eq box252_gram46_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
