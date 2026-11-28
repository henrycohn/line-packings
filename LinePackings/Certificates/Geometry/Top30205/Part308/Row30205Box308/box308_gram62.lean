module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part308.Row30205Box308.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part308.Row30205Box308.Bounds

/-! # Gram and frame checks on coherence interval 308
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box308_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box308_gram61_left.bind (run signs 6 0xb296b265926565b3b361b631))).map Grid.toRows)
private def box308_gram62_run0 : Option (Grid 12) := box308_gram62_run0Rows.map Grid.ofRows
private theorem box308_gram62_run0_eq : (box308_gram61_left.bind (run signs 6 0xb296b265926565b3b361b631)) = box308_gram62_run0 := by decide +kernel

private theorem box308_gram62_run : box308_gram61_left.bind (run signs 6 0xb296b265926565b3b361b631) = box308_gram62_run0 :=
  box308_gram62_run0_eq

def box308_gram62 : Tree 12 := .close 6 0xb296b265926565b3b361b631
theorem box308_gram62_checked : box308_gram62.checkToFrom signs ((TwelveFrame.finish placements) bounds308) box308_gram61_left = true :=
  Tree.checkToFrom_close_eq box308_gram62_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
