module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part310.Row30205Box310.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part310.Row30205Box310.Bounds

/-! # Gram and frame checks on coherence interval 310
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box310_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box310_gram106_right.bind (run signs 6 0x206565b360b35093b0729052))).map Grid.toRows)
private def box310_gram124_run0 : Option (Grid 12) := box310_gram124_run0Rows.map Grid.ofRows
private theorem box310_gram124_run0_eq : (box310_gram106_right.bind (run signs 6 0x206565b360b35093b0729052)) = box310_gram124_run0 := by decide +kernel

private theorem box310_gram124_run : box310_gram106_right.bind (run signs 6 0x206565b360b35093b0729052) = box310_gram124_run0 :=
  box310_gram124_run0_eq

def box310_gram124 : Tree 12 := .close 6 0x206565b360b35093b0729052
theorem box310_gram124_checked : box310_gram124.checkToFrom signs ((TwelveFrame.finish placements) bounds310) box310_gram106_right = true :=
  Tree.checkToFrom_close_eq box310_gram124_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
