module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part292.Row30205Box292.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part292.Row30205Box292.Bounds

/-! # Gram and frame checks on coherence interval 292
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box292_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box292_gram74_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1))).map Grid.toRows)
private def box292_gram92_run0 : Option (Grid 12) := box292_gram92_run0Rows.map Grid.ofRows
private theorem box292_gram92_run0_eq : (box292_gram74_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1)) = box292_gram92_run0 := by decide +kernel

private theorem box292_gram92_run : box292_gram74_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1) = box292_gram92_run0 :=
  box292_gram92_run0_eq

def box292_gram92 : Tree 12 := .close 9 0x206565b360b3509350839543b072905260b1
theorem box292_gram92_checked : box292_gram92.checkToFrom signs ((TwelveFrame.finish placements) bounds292) box292_gram74_right = true :=
  Tree.checkToFrom_close_eq box292_gram92_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
