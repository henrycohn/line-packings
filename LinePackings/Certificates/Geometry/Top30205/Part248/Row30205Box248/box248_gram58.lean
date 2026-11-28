module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part248.Row30205Box248.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part248.Row30205Box248.Bounds

/-! # Gram and frame checks on coherence interval 248
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box248_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram57_left.bind (run signs 4 0xb296b265926565b3))).map Grid.toRows)
private def box248_gram58_run0 : Option (Grid 12) := box248_gram58_run0Rows.map Grid.ofRows
private theorem box248_gram58_run0_eq : (box248_gram57_left.bind (run signs 4 0xb296b265926565b3)) = box248_gram58_run0 := by decide +kernel

private theorem box248_gram58_run : box248_gram57_left.bind (run signs 4 0xb296b265926565b3) = box248_gram58_run0 :=
  box248_gram58_run0_eq

def box248_gram58 : Tree 12 := .close 4 0xb296b265926565b3
theorem box248_gram58_checked : box248_gram58.checkToFrom signs ((TwelveFrame.finish placements) bounds248) box248_gram57_left = true :=
  Tree.checkToFrom_close_eq box248_gram58_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
