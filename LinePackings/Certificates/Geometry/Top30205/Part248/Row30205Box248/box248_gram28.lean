module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part248.Row30205Box248.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part248.Row30205Box248.Bounds

/-! # Gram and frame checks on coherence interval 248
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box248_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram27_left.bind (run signs 32 0xb3a7ba86a894865365829862a9b0ba70821082baa3b885b692b681b6b2962196b096ba86b16592a4a89491847083608386739143804387a26582a072905240526032a05165315431b2a0ba70a970983031208210))).map Grid.toRows)
private def box248_gram28_run0 : Option (Grid 12) := box248_gram28_run0Rows.map Grid.ofRows
private theorem box248_gram28_run0_eq : (box248_gram27_left.bind (run signs 32 0xb3a7ba86a894865365829862a9b0ba70821082baa3b885b692b681b6b2962196b096ba86b16592a4a89491847083608386739143804387a26582a072905240526032a05165315431b2a0ba70a970983031208210)) = box248_gram28_run0 := by decide +kernel

private def box248_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram28_run0.bind (run signs 10 0xb3a7ba86a894865365829862a9b0ba70821082ba))).map Grid.toRows)
private def box248_gram28_run32 : Option (Grid 12) := box248_gram28_run32Rows.map Grid.ofRows
private theorem box248_gram28_run32_eq : (box248_gram28_run0.bind (run signs 10 0xb3a7ba86a894865365829862a9b0ba70821082ba)) = box248_gram28_run32 := by decide +kernel

private theorem box248_gram28_run : box248_gram27_left.bind (run signs 42 0xb3a7ba86a894865365829862a9b0ba70821082baa3b885b692b681b6b2962196b096ba86b16592a4a89491847083608386739143804387a26582a072905240526032a05165315431b2a0ba70a970983031208210) = box248_gram28_run32 :=
  run_from_eq signs 32 10 0xb3a7ba86a894865365829862a9b0ba70821082baa3b885b692b681b6b2962196b096ba86b16592a4a89491847083608386739143804387a26582a072905240526032a05165315431b2a0ba70a970983031208210 box248_gram28_run0_eq (box248_gram28_run32_eq)

def box248_gram28 : Tree 12 := .close 42 0xb3a7ba86a894865365829862a9b0ba70821082baa3b885b692b681b6b2962196b096ba86b16592a4a89491847083608386739143804387a26582a072905240526032a05165315431b2a0ba70a970983031208210
theorem box248_gram28_checked : box248_gram28.checkToFrom signs ((TwelveFrame.finish placements) bounds248) box248_gram27_left = true :=
  Tree.checkToFrom_close_eq box248_gram28_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
