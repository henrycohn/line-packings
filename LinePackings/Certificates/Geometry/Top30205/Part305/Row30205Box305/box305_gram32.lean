module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part305.Row30205Box305.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part305.Row30205Box305.Bounds

/-! # Gram and frame checks on coherence interval 305
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box305_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box305_gram31_left.bind (run signs 19 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868230))).map Grid.toRows)
private def box305_gram32_run0 : Option (Grid 12) := box305_gram32_run0Rows.map Grid.ofRows
private theorem box305_gram32_run0_eq : (box305_gram31_left.bind (run signs 19 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868230)) = box305_gram32_run0 := by decide +kernel

private theorem box305_gram32_run : box305_gram31_left.bind (run signs 19 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868230) = box305_gram32_run0 :=
  box305_gram32_run0_eq

def box305_gram32 : Tree 12 := .close 19 0x705272b0b29672b5708370635063765360b26582b0628062823092b682b632b6b296b2868230
theorem box305_gram32_checked : box305_gram32.checkToFrom signs ((TwelveFrame.finish placements) bounds305) box305_gram31_left = true :=
  Tree.checkToFrom_close_eq box305_gram32_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
