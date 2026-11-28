module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part259.Row30205Box259.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part259.Row30205Box259.Bounds

/-! # Gram and frame checks on coherence interval 259
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box259_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box259_gram70_right.bind (run signs 7 0xb296b265926595b365b365828230))).map Grid.toRows)
private def box259_gram78_run0 : Option (Grid 12) := box259_gram78_run0Rows.map Grid.ofRows
private theorem box259_gram78_run0_eq : (box259_gram70_right.bind (run signs 7 0xb296b265926595b365b365828230)) = box259_gram78_run0 := by decide +kernel

private theorem box259_gram78_run : box259_gram70_right.bind (run signs 7 0xb296b265926595b365b365828230) = box259_gram78_run0 :=
  box259_gram78_run0_eq

def box259_gram78 : Tree 12 := .close 7 0xb296b265926595b365b365828230
theorem box259_gram78_checked : box259_gram78.checkToFrom signs ((TwelveFrame.finish placements) bounds259) box259_gram70_right = true :=
  Tree.checkToFrom_close_eq box259_gram78_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
