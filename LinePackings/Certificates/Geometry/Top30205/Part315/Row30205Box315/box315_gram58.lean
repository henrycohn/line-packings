module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part315.Row30205Box315.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part315.Row30205Box315.Bounds

/-! # Gram and frame checks on coherence interval 315
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box315_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box315_gram57_left.bind (run signs 32 0x705272b0b29672b57083508370635063765360b26582b0628062821060ba85b692b682b681b621b6b296ba86b286b175a89465b361b371536582a051ba70a970983031208210))).map Grid.toRows)
private def box315_gram58_run0 : Option (Grid 12) := box315_gram58_run0Rows.map Grid.ofRows
private theorem box315_gram58_run0_eq : (box315_gram57_left.bind (run signs 32 0x705272b0b29672b57083508370635063765360b26582b0628062821060ba85b692b682b681b621b6b296ba86b286b175a89465b361b371536582a051ba70a970983031208210)) = box315_gram58_run0 := by decide +kernel

private def box315_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box315_gram58_run0.bind (run signs 3 0x705272b0b296))).map Grid.toRows)
private def box315_gram58_run32 : Option (Grid 12) := box315_gram58_run32Rows.map Grid.ofRows
private theorem box315_gram58_run32_eq : (box315_gram58_run0.bind (run signs 3 0x705272b0b296)) = box315_gram58_run32 := by decide +kernel

private theorem box315_gram58_run : box315_gram57_left.bind (run signs 35 0x705272b0b29672b57083508370635063765360b26582b0628062821060ba85b692b682b681b621b6b296ba86b286b175a89465b361b371536582a051ba70a970983031208210) = box315_gram58_run32 :=
  run_from_eq signs 32 3 0x705272b0b29672b57083508370635063765360b26582b0628062821060ba85b692b682b681b621b6b296ba86b286b175a89465b361b371536582a051ba70a970983031208210 box315_gram58_run0_eq (box315_gram58_run32_eq)

def box315_gram58 : Tree 12 := .close 35 0x705272b0b29672b57083508370635063765360b26582b0628062821060ba85b692b682b681b621b6b296ba86b286b175a89465b361b371536582a051ba70a970983031208210
theorem box315_gram58_checked : box315_gram58.checkToFrom signs ((TwelveFrame.finish placements) bounds315) box315_gram57_left = true :=
  Tree.checkToFrom_close_eq box315_gram58_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
