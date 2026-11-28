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

private def box312_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box312_gram84_left.bind (run signs 6 0x926565b39543658254313120))).map Grid.toRows)
private def box312_gram85_run0 : Option (Grid 12) := box312_gram85_run0Rows.map Grid.ofRows
private theorem box312_gram85_run0_eq : (box312_gram84_left.bind (run signs 6 0x926565b39543658254313120)) = box312_gram85_run0 := by decide +kernel

private theorem box312_gram85_run : box312_gram84_left.bind (run signs 6 0x926565b39543658254313120) = box312_gram85_run0 :=
  box312_gram85_run0_eq

def box312_gram85 : Tree 12 := .close 6 0x926565b39543658254313120
theorem box312_gram85_checked : box312_gram85.checkToFrom signs ((TwelveFrame.finish placements) bounds312) box312_gram84_left = true :=
  Tree.checkToFrom_close_eq box312_gram85_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
