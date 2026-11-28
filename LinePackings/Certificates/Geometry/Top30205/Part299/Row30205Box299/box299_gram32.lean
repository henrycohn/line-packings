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

private def box299_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box299_gram31_left.bind (run signs 22 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868673765365828230))).map Grid.toRows)
private def box299_gram32_run0 : Option (Grid 12) := box299_gram32_run0Rows.map Grid.ofRows
private theorem box299_gram32_run0_eq : (box299_gram31_left.bind (run signs 22 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868673765365828230)) = box299_gram32_run0 := by decide +kernel

private theorem box299_gram32_run : box299_gram31_left.bind (run signs 22 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868673765365828230) = box299_gram32_run0 :=
  box299_gram32_run0_eq

def box299_gram32 : Tree 12 := .close 22 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868673765365828230
theorem box299_gram32_checked : box299_gram32.checkToFrom signs ((TwelveFrame.finish placements) bounds299) box299_gram31_left = true :=
  Tree.checkToFrom_close_eq box299_gram32_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
