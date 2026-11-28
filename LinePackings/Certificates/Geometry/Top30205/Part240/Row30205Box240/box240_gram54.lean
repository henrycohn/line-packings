module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part240.Row30205Box240.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part240.Row30205Box240.Bounds

/-! # Gram and frame checks on coherence interval 240
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box240_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram42_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1))).map Grid.toRows)
private def box240_gram54_run0 : Option (Grid 12) := box240_gram54_run0Rows.map Grid.ofRows
private theorem box240_gram54_run0_eq : (box240_gram42_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1)) = box240_gram54_run0 := by decide +kernel

private theorem box240_gram54_run : box240_gram42_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1) = box240_gram54_run0 :=
  box240_gram54_run0_eq

def box240_gram54 : Tree 12 := .close 9 0x206565b360b3509350839543b072905260b1
theorem box240_gram54_checked : box240_gram54.checkToFrom signs ((TwelveFrame.finish placements) bounds240) box240_gram42_right = true :=
  Tree.checkToFrom_close_eq box240_gram54_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
