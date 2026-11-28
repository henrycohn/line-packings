module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part244.Row30205Box244.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part244.Row30205Box244.Bounds

/-! # Gram and frame checks on coherence interval 244
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box244_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram42_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1))).map Grid.toRows)
private def box244_gram56_run0 : Option (Grid 12) := box244_gram56_run0Rows.map Grid.ofRows
private theorem box244_gram56_run0_eq : (box244_gram42_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1)) = box244_gram56_run0 := by decide +kernel

private theorem box244_gram56_run : box244_gram42_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1) = box244_gram56_run0 :=
  box244_gram56_run0_eq

def box244_gram56 : Tree 12 := .close 9 0x206565b360b3509350839543b072905260b1
theorem box244_gram56_checked : box244_gram56.checkToFrom signs ((TwelveFrame.finish placements) bounds244) box244_gram42_right = true :=
  Tree.checkToFrom_close_eq box244_gram56_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
