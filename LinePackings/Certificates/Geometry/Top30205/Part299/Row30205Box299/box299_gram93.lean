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

private def box299_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box299_gram92_left.bind (run signs 4 0xb296b265926565b3))).map Grid.toRows)
private def box299_gram93_run0 : Option (Grid 12) := box299_gram93_run0Rows.map Grid.ofRows
private theorem box299_gram93_run0_eq : (box299_gram92_left.bind (run signs 4 0xb296b265926565b3)) = box299_gram93_run0 := by decide +kernel

private theorem box299_gram93_run : box299_gram92_left.bind (run signs 4 0xb296b265926565b3) = box299_gram93_run0 :=
  box299_gram93_run0_eq

def box299_gram93 : Tree 12 := .close 4 0xb296b265926565b3
theorem box299_gram93_checked : box299_gram93.checkToFrom signs ((TwelveFrame.finish placements) bounds299) box299_gram92_left = true :=
  Tree.checkToFrom_close_eq box299_gram93_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
