module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part312.Row30205Box312.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part312.Row30205Box312.Bounds

/-! # Gram and frame checks on coherence interval 312
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box312_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box312_gram96_right.bind (run signs 6 0x6320326565b360b365828230))).map Grid.toRows)
private def box312_gram112_run0 : Option (Grid 12) := box312_gram112_run0Rows.map Grid.ofRows
private theorem box312_gram112_run0_eq : (box312_gram96_right.bind (run signs 6 0x6320326565b360b365828230)) = box312_gram112_run0 := by decide +kernel

private theorem box312_gram112_run : box312_gram96_right.bind (run signs 6 0x6320326565b360b365828230) = box312_gram112_run0 :=
  box312_gram112_run0_eq

def box312_gram112 : Tree 12 := .close 6 0x6320326565b360b365828230
theorem box312_gram112_checked : box312_gram112.checkToFrom signs ((TwelveFrame.finish placements) bounds312) box312_gram96_right = true :=
  Tree.checkToFrom_close_eq box312_gram112_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
