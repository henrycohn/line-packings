module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part290.Row30205Box290.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part290.Row30205Box290.Bounds

/-! # Gram and frame checks on coherence interval 290
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box290_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box290_gram29_left.bind (run signs 22 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868673765365828230))).map Grid.toRows)
private def box290_gram30_run0 : Option (Grid 12) := box290_gram30_run0Rows.map Grid.ofRows
private theorem box290_gram30_run0_eq : (box290_gram29_left.bind (run signs 22 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868673765365828230)) = box290_gram30_run0 := by decide +kernel

private theorem box290_gram30_run : box290_gram29_left.bind (run signs 22 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868673765365828230) = box290_gram30_run0 :=
  box290_gram30_run0_eq

def box290_gram30 : Tree 12 := .close 22 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868673765365828230
theorem box290_gram30_checked : box290_gram30.checkToFrom signs ((TwelveFrame.finish placements) bounds290) box290_gram29_left = true :=
  Tree.checkToFrom_close_eq box290_gram30_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
