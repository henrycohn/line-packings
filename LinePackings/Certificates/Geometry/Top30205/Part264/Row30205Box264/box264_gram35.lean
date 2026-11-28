module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part264.Row30205Box264.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part264.Row30205Box264.Bounds

/-! # Gram and frame checks on coherence interval 264
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box264_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box264_gram33_right.bind (run signs 32 0x30b7b08670b5b07560b3b0837083508386737063b6538653805387a2658250626052a270823053b785b632b6b286a28676b572b5b365b26582653265a89465b360b370835083867370638653804387a26582a87240526032a0515431b2a0ba70a970983082303120))).map Grid.toRows)
private def box264_gram35_run0 : Option (Grid 12) := box264_gram35_run0Rows.map Grid.ofRows
private theorem box264_gram35_run0_eq : (box264_gram33_right.bind (run signs 32 0x30b7b08670b5b07560b3b0837083508386737063b6538653805387a2658250626052a270823053b785b632b6b286a28676b572b5b365b26582653265a89465b360b370835083867370638653804387a26582a87240526032a0515431b2a0ba70a970983082303120)) = box264_gram35_run0 := by decide +kernel

private def box264_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box264_gram35_run0.bind (run signs 20 0x30b7b08670b5b07560b3b0837083508386737063b6538653805387a2658250626052a270823053b7))).map Grid.toRows)
private def box264_gram35_run32 : Option (Grid 12) := box264_gram35_run32Rows.map Grid.ofRows
private theorem box264_gram35_run32_eq : (box264_gram35_run0.bind (run signs 20 0x30b7b08670b5b07560b3b0837083508386737063b6538653805387a2658250626052a270823053b7)) = box264_gram35_run32 := by decide +kernel

private theorem box264_gram35_run : box264_gram33_right.bind (run signs 52 0x30b7b08670b5b07560b3b0837083508386737063b6538653805387a2658250626052a270823053b785b632b6b286a28676b572b5b365b26582653265a89465b360b370835083867370638653804387a26582a87240526032a0515431b2a0ba70a970983082303120) = box264_gram35_run32 :=
  run_from_eq signs 32 20 0x30b7b08670b5b07560b3b0837083508386737063b6538653805387a2658250626052a270823053b785b632b6b286a28676b572b5b365b26582653265a89465b360b370835083867370638653804387a26582a87240526032a0515431b2a0ba70a970983082303120 box264_gram35_run0_eq (box264_gram35_run32_eq)

def box264_gram35 : Tree 12 := .close 52 0x30b7b08670b5b07560b3b0837083508386737063b6538653805387a2658250626052a270823053b785b632b6b286a28676b572b5b365b26582653265a89465b360b370835083867370638653804387a26582a87240526032a0515431b2a0ba70a970983082303120
theorem box264_gram35_checked : box264_gram35.checkToFrom signs ((TwelveFrame.finish placements) bounds264) box264_gram33_right = true :=
  Tree.checkToFrom_close_eq box264_gram35_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
