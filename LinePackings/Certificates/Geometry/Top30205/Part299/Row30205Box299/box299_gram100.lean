module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part299.Row30205Box299.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part299.Row30205Box299.Bounds

/-! # Gram and frame checks on coherence interval 299
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box299_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box299_gram82_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1))).map Grid.toRows)
private def box299_gram100_run0 : Option (Grid 12) := box299_gram100_run0Rows.map Grid.ofRows
private theorem box299_gram100_run0_eq : (box299_gram82_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1)) = box299_gram100_run0 := by decide +kernel

private theorem box299_gram100_run : box299_gram82_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1) = box299_gram100_run0 :=
  box299_gram100_run0_eq

def box299_gram100 : Tree 12 := .close 9 0x206565b360b3509350839543b072905260b1
theorem box299_gram100_checked : box299_gram100.checkToFrom signs ((TwelveFrame.finish placements) bounds299) box299_gram82_right = true :=
  Tree.checkToFrom_close_eq box299_gram100_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
