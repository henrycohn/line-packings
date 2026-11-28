module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part261.Row30205Box261.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part261.Row30205Box261.Bounds

/-! # Gram and frame checks on coherence interval 261
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box261_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box261_gram70_right.bind (run signs 7 0xb296b265926595b365b365828230))).map Grid.toRows)
private def box261_gram78_run0 : Option (Grid 12) := box261_gram78_run0Rows.map Grid.ofRows
private theorem box261_gram78_run0_eq : (box261_gram70_right.bind (run signs 7 0xb296b265926595b365b365828230)) = box261_gram78_run0 := by decide +kernel

private theorem box261_gram78_run : box261_gram70_right.bind (run signs 7 0xb296b265926595b365b365828230) = box261_gram78_run0 :=
  box261_gram78_run0_eq

def box261_gram78 : Tree 12 := .close 7 0xb296b265926595b365b365828230
theorem box261_gram78_checked : box261_gram78.checkToFrom signs ((TwelveFrame.finish placements) bounds261) box261_gram70_right = true :=
  Tree.checkToFrom_close_eq box261_gram78_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
