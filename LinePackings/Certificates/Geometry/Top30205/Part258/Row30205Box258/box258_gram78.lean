module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part258.Row30205Box258.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part258.Row30205Box258.Bounds

/-! # Gram and frame checks on coherence interval 258
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box258_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box258_gram70_right.bind (run signs 7 0xb296b265926595b365b365828230))).map Grid.toRows)
private def box258_gram78_run0 : Option (Grid 12) := box258_gram78_run0Rows.map Grid.ofRows
private theorem box258_gram78_run0_eq : (box258_gram70_right.bind (run signs 7 0xb296b265926595b365b365828230)) = box258_gram78_run0 := by decide +kernel

private theorem box258_gram78_run : box258_gram70_right.bind (run signs 7 0xb296b265926595b365b365828230) = box258_gram78_run0 :=
  box258_gram78_run0_eq

def box258_gram78 : Tree 12 := .close 7 0xb296b265926595b365b365828230
theorem box258_gram78_checked : box258_gram78.checkToFrom signs ((TwelveFrame.finish placements) bounds258) box258_gram70_right = true :=
  Tree.checkToFrom_close_eq box258_gram78_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
