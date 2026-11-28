module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part245.Row30205Box245.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part245.Row30205Box245.Bounds

/-! # Gram and frame checks on coherence interval 245
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box245_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram30_left.bind (run signs 7 0x6320326565b360b3b08365828230))).map Grid.toRows)
private def box245_gram31_run0 : Option (Grid 12) := box245_gram31_run0Rows.map Grid.ofRows
private theorem box245_gram31_run0_eq : (box245_gram30_left.bind (run signs 7 0x6320326565b360b3b08365828230)) = box245_gram31_run0 := by decide +kernel

private theorem box245_gram31_run : box245_gram30_left.bind (run signs 7 0x6320326565b360b3b08365828230) = box245_gram31_run0 :=
  box245_gram31_run0_eq

def box245_gram31 : Tree 12 := .close 7 0x6320326565b360b3b08365828230
theorem box245_gram31_checked : box245_gram31.checkToFrom signs ((TwelveFrame.finish placements) bounds245) box245_gram30_left = true :=
  Tree.checkToFrom_close_eq box245_gram31_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
