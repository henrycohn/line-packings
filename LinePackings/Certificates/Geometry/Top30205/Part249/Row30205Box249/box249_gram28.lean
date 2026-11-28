module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part249.Row30205Box249.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part249.Row30205Box249.Bounds

/-! # Gram and frame checks on coherence interval 249
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box249_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram27_left.bind (run signs 32 0xb0a7ba86a8947083867387a2b0a298628062a051a9b0a2b0ba70821082ba92b681b6a0b6b2962196ba86a586b286a28676b572b5b165a89491847083508386737063865365829862b06280629052a051821061ba60ba60b9a9b698b685b692b682b681b690b6b296))).map Grid.toRows)
private def box249_gram28_run0 : Option (Grid 12) := box249_gram28_run0Rows.map Grid.ofRows
private theorem box249_gram28_run0_eq : (box249_gram27_left.bind (run signs 32 0xb0a7ba86a8947083867387a2b0a298628062a051a9b0a2b0ba70821082ba92b681b6a0b6b2962196ba86a586b286a28676b572b5b165a89491847083508386737063865365829862b06280629052a051821061ba60ba60b9a9b698b685b692b682b681b690b6b296)) = box249_gram28_run0 := by decide +kernel

private def box249_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram28_run0.bind (run signs 20 0xb0a7ba86a8947083867387a2b0a298628062a051a9b0a2b0ba70821082ba92b681b6a0b6b2962196))).map Grid.toRows)
private def box249_gram28_run32 : Option (Grid 12) := box249_gram28_run32Rows.map Grid.ofRows
private theorem box249_gram28_run32_eq : (box249_gram28_run0.bind (run signs 20 0xb0a7ba86a8947083867387a2b0a298628062a051a9b0a2b0ba70821082ba92b681b6a0b6b2962196)) = box249_gram28_run32 := by decide +kernel

private theorem box249_gram28_run : box249_gram27_left.bind (run signs 52 0xb0a7ba86a8947083867387a2b0a298628062a051a9b0a2b0ba70821082ba92b681b6a0b6b2962196ba86a586b286a28676b572b5b165a89491847083508386737063865365829862b06280629052a051821061ba60ba60b9a9b698b685b692b682b681b690b6b296) = box249_gram28_run32 :=
  run_from_eq signs 32 20 0xb0a7ba86a8947083867387a2b0a298628062a051a9b0a2b0ba70821082ba92b681b6a0b6b2962196ba86a586b286a28676b572b5b165a89491847083508386737063865365829862b06280629052a051821061ba60ba60b9a9b698b685b692b682b681b690b6b296 box249_gram28_run0_eq (box249_gram28_run32_eq)

def box249_gram28 : Tree 12 := .close 52 0xb0a7ba86a8947083867387a2b0a298628062a051a9b0a2b0ba70821082ba92b681b6a0b6b2962196ba86a586b286a28676b572b5b165a89491847083508386737063865365829862b06280629052a051821061ba60ba60b9a9b698b685b692b682b681b690b6b296
theorem box249_gram28_checked : box249_gram28.checkToFrom signs ((TwelveFrame.finish placements) bounds249) box249_gram27_left = true :=
  Tree.checkToFrom_close_eq box249_gram28_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
