module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part297.Row30205Box297.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part297.Row30205Box297.Bounds

/-! # Gram and frame checks on coherence interval 297
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box297_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box297_gram78_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1))).map Grid.toRows)
private def box297_gram96_run0 : Option (Grid 12) := box297_gram96_run0Rows.map Grid.ofRows
private theorem box297_gram96_run0_eq : (box297_gram78_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1)) = box297_gram96_run0 := by decide +kernel

private theorem box297_gram96_run : box297_gram78_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1) = box297_gram96_run0 :=
  box297_gram96_run0_eq

def box297_gram96 : Tree 12 := .close 9 0x206565b360b3509350839543b072905260b1
theorem box297_gram96_checked : box297_gram96.checkToFrom signs ((TwelveFrame.finish placements) bounds297) box297_gram78_right = true :=
  Tree.checkToFrom_close_eq box297_gram96_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
