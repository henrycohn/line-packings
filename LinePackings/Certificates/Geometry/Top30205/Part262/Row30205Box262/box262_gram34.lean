module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part262.Row30205Box262.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part262.Row30205Box262.Bounds

/-! # Gram and frame checks on coherence interval 262
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box262_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box262_gram33_left.bind (run signs 32 0x73a8a3b7ba86a8948673765387a26582a9b0ba709830821082ba76a853a785b681b690b693a6b2962196b096ba86a586a286a37672b5b16592a4a894a96482547083608386736573706376536453b25361539143804387a26582a872a072905240526032a0515431b2a0ba70a970983082303120))).map Grid.toRows)
private def box262_gram34_run0 : Option (Grid 12) := box262_gram34_run0Rows.map Grid.ofRows
private theorem box262_gram34_run0_eq : (box262_gram33_left.bind (run signs 32 0x73a8a3b7ba86a8948673765387a26582a9b0ba709830821082ba76a853a785b681b690b693a6b2962196b096ba86a586a286a37672b5b16592a4a894a96482547083608386736573706376536453b25361539143804387a26582a872a072905240526032a0515431b2a0ba70a970983082303120)) = box262_gram34_run0 := by decide +kernel

private def box262_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box262_gram34_run0.bind (run signs 26 0x73a8a3b7ba86a8948673765387a26582a9b0ba709830821082ba76a853a785b681b690b693a6b2962196b096ba86a586a286a376))).map Grid.toRows)
private def box262_gram34_run32 : Option (Grid 12) := box262_gram34_run32Rows.map Grid.ofRows
private theorem box262_gram34_run32_eq : (box262_gram34_run0.bind (run signs 26 0x73a8a3b7ba86a8948673765387a26582a9b0ba709830821082ba76a853a785b681b690b693a6b2962196b096ba86a586a286a376)) = box262_gram34_run32 := by decide +kernel

private theorem box262_gram34_run : box262_gram33_left.bind (run signs 58 0x73a8a3b7ba86a8948673765387a26582a9b0ba709830821082ba76a853a785b681b690b693a6b2962196b096ba86a586a286a37672b5b16592a4a894a96482547083608386736573706376536453b25361539143804387a26582a872a072905240526032a0515431b2a0ba70a970983082303120) = box262_gram34_run32 :=
  run_from_eq signs 32 26 0x73a8a3b7ba86a8948673765387a26582a9b0ba709830821082ba76a853a785b681b690b693a6b2962196b096ba86a586a286a37672b5b16592a4a894a96482547083608386736573706376536453b25361539143804387a26582a872a072905240526032a0515431b2a0ba70a970983082303120 box262_gram34_run0_eq (box262_gram34_run32_eq)

def box262_gram34 : Tree 12 := .close 58 0x73a8a3b7ba86a8948673765387a26582a9b0ba709830821082ba76a853a785b681b690b693a6b2962196b096ba86a586a286a37672b5b16592a4a894a96482547083608386736573706376536453b25361539143804387a26582a872a072905240526032a0515431b2a0ba70a970983082303120
theorem box262_gram34_checked : box262_gram34.checkToFrom signs ((TwelveFrame.finish placements) bounds262) box262_gram33_left = true :=
  Tree.checkToFrom_close_eq box262_gram34_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
