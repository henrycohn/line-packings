module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part291.Row30205Box291.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part291.Row30205Box291.Bounds

/-! # Gram and frame checks on coherence interval 291
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box291_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box291_gram98_right.bind (run signs 11 0x60436052405165b964b954b943b895b6b49665b36453))).map Grid.toRows)
private def box291_gram102_run0 : Option (Grid 12) := box291_gram102_run0Rows.map Grid.ofRows
private theorem box291_gram102_run0_eq : (box291_gram98_right.bind (run signs 11 0x60436052405165b964b954b943b895b6b49665b36453)) = box291_gram102_run0 := by decide +kernel

private theorem box291_gram102_run : box291_gram98_right.bind (run signs 11 0x60436052405165b964b954b943b895b6b49665b36453) = box291_gram102_run0 :=
  box291_gram102_run0_eq

def box291_gram102 : Tree 12 := .close 11 0x60436052405165b964b954b943b895b6b49665b36453
theorem box291_gram102_checked : box291_gram102.checkToFrom signs ((TwelveFrame.finish placements) bounds291) box291_gram98_right = true :=
  Tree.checkToFrom_close_eq box291_gram102_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
