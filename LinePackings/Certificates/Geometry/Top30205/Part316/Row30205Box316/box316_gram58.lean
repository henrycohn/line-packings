module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part316.Row30205Box316.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part316.Row30205Box316.Bounds

/-! # Gram and frame checks on coherence interval 316
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box316_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box316_gram57_left.bind (run signs 28 0x705272b0b29672b57083508370635063765360b26582b0628062821085b692b682b681b621b6b296b286b17565b360b37153615365823120))).map Grid.toRows)
private def box316_gram58_run0 : Option (Grid 12) := box316_gram58_run0Rows.map Grid.ofRows
private theorem box316_gram58_run0_eq : (box316_gram57_left.bind (run signs 28 0x705272b0b29672b57083508370635063765360b26582b0628062821085b692b682b681b621b6b296b286b17565b360b37153615365823120)) = box316_gram58_run0 := by decide +kernel

private theorem box316_gram58_run : box316_gram57_left.bind (run signs 28 0x705272b0b29672b57083508370635063765360b26582b0628062821085b692b682b681b621b6b296b286b17565b360b37153615365823120) = box316_gram58_run0 :=
  box316_gram58_run0_eq

def box316_gram58 : Tree 12 := .close 28 0x705272b0b29672b57083508370635063765360b26582b0628062821085b692b682b681b621b6b296b286b17565b360b37153615365823120
theorem box316_gram58_checked : box316_gram58.checkToFrom signs ((TwelveFrame.finish placements) bounds316) box316_gram57_left = true :=
  Tree.checkToFrom_close_eq box316_gram58_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
