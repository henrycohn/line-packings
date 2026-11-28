module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part316.Row30205Box316.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part316.Row30205Box316.Bounds

/-! # Gram and frame checks on coherence interval 316
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box316_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box316_gram81_right.bind (run signs 11 0xb296b265926595b365b39543658293b1543131208210))).map Grid.toRows)
private def box316_gram87_run0 : Option (Grid 12) := box316_gram87_run0Rows.map Grid.ofRows
private theorem box316_gram87_run0_eq : (box316_gram81_right.bind (run signs 11 0xb296b265926595b365b39543658293b1543131208210)) = box316_gram87_run0 := by decide +kernel

private theorem box316_gram87_run : box316_gram81_right.bind (run signs 11 0xb296b265926595b365b39543658293b1543131208210) = box316_gram87_run0 :=
  box316_gram87_run0_eq

def box316_gram87 : Tree 12 := .close 11 0xb296b265926595b365b39543658293b1543131208210
theorem box316_gram87_checked : box316_gram87.checkToFrom signs ((TwelveFrame.finish placements) bounds316) box316_gram81_right = true :=
  Tree.checkToFrom_close_eq box316_gram87_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
