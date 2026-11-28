module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part300.Row30205Box300.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part300.Row30205Box300.Bounds

/-! # Gram and frame checks on coherence interval 300
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box300_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box300_gram31_left.bind (run signs 22 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868673765365828230))).map Grid.toRows)
private def box300_gram32_run0 : Option (Grid 12) := box300_gram32_run0Rows.map Grid.ofRows
private theorem box300_gram32_run0_eq : (box300_gram31_left.bind (run signs 22 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868673765365828230)) = box300_gram32_run0 := by decide +kernel

private theorem box300_gram32_run : box300_gram31_left.bind (run signs 22 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868673765365828230) = box300_gram32_run0 :=
  box300_gram32_run0_eq

def box300_gram32 : Tree 12 := .close 22 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868673765365828230
theorem box300_gram32_checked : box300_gram32.checkToFrom signs ((TwelveFrame.finish placements) bounds300) box300_gram31_left = true :=
  Tree.checkToFrom_close_eq box300_gram32_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
