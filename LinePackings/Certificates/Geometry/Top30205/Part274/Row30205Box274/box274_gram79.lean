module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part274.Row30205Box274.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part274.Row30205Box274.Bounds

/-! # Gram and frame checks on coherence interval 274
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box274_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box274_gram78_left.bind (run signs 6 0x62b992b6b296b26565b36582))).map Grid.toRows)
private def box274_gram79_run0 : Option (Grid 12) := box274_gram79_run0Rows.map Grid.ofRows
private theorem box274_gram79_run0_eq : (box274_gram78_left.bind (run signs 6 0x62b992b6b296b26565b36582)) = box274_gram79_run0 := by decide +kernel

private theorem box274_gram79_run : box274_gram78_left.bind (run signs 6 0x62b992b6b296b26565b36582) = box274_gram79_run0 :=
  box274_gram79_run0_eq

def box274_gram79 : Tree 12 := .close 6 0x62b992b6b296b26565b36582
theorem box274_gram79_checked : box274_gram79.checkToFrom signs ((TwelveFrame.finish placements) bounds274) box274_gram78_left = true :=
  Tree.checkToFrom_close_eq box274_gram79_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
