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

private def box310_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box310_gram64_right.bind (run signs 6 0x635253b732b772b5b26565b3))).map Grid.toRows)
private def box310_gram68_run0 : Option (Grid 12) := box310_gram68_run0Rows.map Grid.ofRows
private theorem box310_gram68_run0_eq : (box310_gram64_right.bind (run signs 6 0x635253b732b772b5b26565b3)) = box310_gram68_run0 := by decide +kernel

private theorem box310_gram68_run : box310_gram64_right.bind (run signs 6 0x635253b732b772b5b26565b3) = box310_gram68_run0 :=
  box310_gram68_run0_eq

def box310_gram68 : Tree 12 := .close 6 0x635253b732b772b5b26565b3
theorem box310_gram68_checked : box310_gram68.checkToFrom signs ((TwelveFrame.finish placements) bounds310) box310_gram64_right = true :=
  Tree.checkToFrom_close_eq box310_gram68_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
