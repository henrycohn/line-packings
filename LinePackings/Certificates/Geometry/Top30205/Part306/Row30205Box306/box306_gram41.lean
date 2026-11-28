module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part306.Row30205Box306.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part306.Row30205Box306.Bounds

/-! # Gram and frame checks on coherence interval 306
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box306_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box306_gram40_left.bind (run signs 6 0x62b992b6b296b26565b36582))).map Grid.toRows)
private def box306_gram41_run0 : Option (Grid 12) := box306_gram41_run0Rows.map Grid.ofRows
private theorem box306_gram41_run0_eq : (box306_gram40_left.bind (run signs 6 0x62b992b6b296b26565b36582)) = box306_gram41_run0 := by decide +kernel

private theorem box306_gram41_run : box306_gram40_left.bind (run signs 6 0x62b992b6b296b26565b36582) = box306_gram41_run0 :=
  box306_gram41_run0_eq

def box306_gram41 : Tree 12 := .close 6 0x62b992b6b296b26565b36582
theorem box306_gram41_checked : box306_gram41.checkToFrom signs ((TwelveFrame.finish placements) bounds306) box306_gram40_left = true :=
  Tree.checkToFrom_close_eq box306_gram41_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
