module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12446_10_start : Option (Grid 12) := box12446_10_startRows.map Grid.ofRows
private theorem box12446_10_start_eq : (some (angleStart row12446Pattern row12446Cuts (207482242207841, 207851678114774))) = box12446_10_start := by decide +kernel

private def box12446_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_start.bind (run row12446Orientation.signs 6 0xa276a3b463b4b1a461a4a072))).map Grid.toRows)
private def box12446_10_gram0_run0 : Option (Grid 12) := box12446_10_gram0_run0Rows.map Grid.ofRows
private theorem box12446_10_gram0_run0_eq : (box12446_10_start.bind (run row12446Orientation.signs 6 0xa276a3b463b4b1a461a4a072)) = box12446_10_gram0_run0 := by decide +kernel

private theorem box12446_10_gram0_run : box12446_10_start.bind (run row12446Orientation.signs 6 0xa276a3b463b4b1a461a4a072) = box12446_10_gram0_run0 :=
  box12446_10_gram0_run0_eq

private def box12446_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram0_run0 0 0 3 4 (104534014942024) false).map Grid.toRows)
private def box12446_10_gram0_left : Option (Grid 12) := box12446_10_gram0_leftRows.map Grid.ofRows
private theorem box12446_10_gram0_left_eq : splitChild? row12446Orientation.signs box12446_10_gram0_run0 0 0 3 4 (104534014942024) false = box12446_10_gram0_left := by decide +kernel

private def box12446_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram0_run0 0 0 3 4 (104534014942024) true).map Grid.toRows)
private def box12446_10_gram0_right : Option (Grid 12) := box12446_10_gram0_rightRows.map Grid.ofRows
private theorem box12446_10_gram0_right_eq : splitChild? row12446Orientation.signs box12446_10_gram0_run0 0 0 3 4 (104534014942024) true = box12446_10_gram0_right := by decide +kernel

private theorem box12446_10_gram1_run : box12446_10_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_10_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_10_gram0_left

private def box12446_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram0_left 0 0 3 10 (-105069561530746) false).map Grid.toRows)
private def box12446_10_gram1_left : Option (Grid 12) := box12446_10_gram1_leftRows.map Grid.ofRows
private theorem box12446_10_gram1_left_eq : splitChild? row12446Orientation.signs box12446_10_gram0_left 0 0 3 10 (-105069561530746) false = box12446_10_gram1_left := by decide +kernel

private def box12446_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram0_left 0 0 3 10 (-105069561530746) true).map Grid.toRows)
private def box12446_10_gram1_right : Option (Grid 12) := box12446_10_gram1_rightRows.map Grid.ofRows
private theorem box12446_10_gram1_right_eq : splitChild? row12446Orientation.signs box12446_10_gram0_left 0 0 3 10 (-105069561530746) true = box12446_10_gram1_right := by decide +kernel

private def box12446_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram1_left.bind (run row12446Orientation.signs 7 0x84a953a7b3a481a3a083a543a831))).map Grid.toRows)
private def box12446_10_gram2_run0 : Option (Grid 12) := box12446_10_gram2_run0Rows.map Grid.ofRows
private theorem box12446_10_gram2_run0_eq : (box12446_10_gram1_left.bind (run row12446Orientation.signs 7 0x84a953a7b3a481a3a083a543a831)) = box12446_10_gram2_run0 := by decide +kernel

private theorem box12446_10_gram2_run : box12446_10_gram1_left.bind (run row12446Orientation.signs 7 0x84a953a7b3a481a3a083a543a831) = box12446_10_gram2_run0 :=
  box12446_10_gram2_run0_eq

private def box12446_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram2_run0 0 0 3 4 (64469866903137) false).map Grid.toRows)
private def box12446_10_gram2_left : Option (Grid 12) := box12446_10_gram2_leftRows.map Grid.ofRows
private theorem box12446_10_gram2_left_eq : splitChild? row12446Orientation.signs box12446_10_gram2_run0 0 0 3 4 (64469866903137) false = box12446_10_gram2_left := by decide +kernel

private def box12446_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram2_run0 0 0 3 4 (64469866903137) true).map Grid.toRows)
private def box12446_10_gram2_right : Option (Grid 12) := box12446_10_gram2_rightRows.map Grid.ofRows
private theorem box12446_10_gram2_right_eq : splitChild? row12446Orientation.signs box12446_10_gram2_run0 0 0 3 4 (64469866903137) true = box12446_10_gram2_right := by decide +kernel

private def box12446_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram2_left.bind (run row12446Orientation.signs 1 0x63a4))).map Grid.toRows)
private def box12446_10_gram3_run0 : Option (Grid 12) := box12446_10_gram3_run0Rows.map Grid.ofRows
private theorem box12446_10_gram3_run0_eq : (box12446_10_gram2_left.bind (run row12446Orientation.signs 1 0x63a4)) = box12446_10_gram3_run0 := by decide +kernel

private theorem box12446_10_gram3_run : box12446_10_gram2_left.bind (run row12446Orientation.signs 1 0x63a4) = box12446_10_gram3_run0 :=
  box12446_10_gram3_run0_eq

private def box12446_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram3_run0 0 0 3 10 (-134863153424822) false).map Grid.toRows)
private def box12446_10_gram3_left : Option (Grid 12) := box12446_10_gram3_leftRows.map Grid.ofRows
private theorem box12446_10_gram3_left_eq : splitChild? row12446Orientation.signs box12446_10_gram3_run0 0 0 3 10 (-134863153424822) false = box12446_10_gram3_left := by decide +kernel

private def box12446_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram3_run0 0 0 3 10 (-134863153424822) true).map Grid.toRows)
private def box12446_10_gram3_right : Option (Grid 12) := box12446_10_gram3_rightRows.map Grid.ofRows
private theorem box12446_10_gram3_right_eq : splitChild? row12446Orientation.signs box12446_10_gram3_run0 0 0 3 10 (-134863153424822) true = box12446_10_gram3_right := by decide +kernel

private def box12446_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram3_left.bind (run row12446Orientation.signs 24 0x312021bab1a8a27632b5a89476a3b2712130321021ba84a9b1a853a7a276b2a5b3a463a4a89476a384a381a3ba43a543))).map Grid.toRows)
private def box12446_10_gram4_run0 : Option (Grid 12) := box12446_10_gram4_run0Rows.map Grid.ofRows
private theorem box12446_10_gram4_run0_eq : (box12446_10_gram3_left.bind (run row12446Orientation.signs 24 0x312021bab1a8a27632b5a89476a3b2712130321021ba84a9b1a853a7a276b2a5b3a463a4a89476a384a381a3ba43a543)) = box12446_10_gram4_run0 := by decide +kernel

private theorem box12446_10_gram4_run : box12446_10_gram3_left.bind (run row12446Orientation.signs 24 0x312021bab1a8a27632b5a89476a3b2712130321021ba84a9b1a853a7a276b2a5b3a463a4a89476a384a381a3ba43a543) = box12446_10_gram4_run0 :=
  box12446_10_gram4_run0_eq

def box12446_10_gram4 : Tree 12 := .close 24 0x312021bab1a8a27632b5a89476a3b2712130321021ba84a9b1a853a7a276b2a5b3a463a4a89476a384a381a3ba43a543
private theorem box12446_10_gram4_checked : box12446_10_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_10_gram4_run (by decide +kernel)

private def box12446_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram3_right.bind (run row12446Orientation.signs 4 0x2130327070a3a031))).map Grid.toRows)
private def box12446_10_gram5_run0 : Option (Grid 12) := box12446_10_gram5_run0Rows.map Grid.ofRows
private theorem box12446_10_gram5_run0_eq : (box12446_10_gram3_right.bind (run row12446Orientation.signs 4 0x2130327070a3a031)) = box12446_10_gram5_run0 := by decide +kernel

private theorem box12446_10_gram5_run : box12446_10_gram3_right.bind (run row12446Orientation.signs 4 0x2130327070a3a031) = box12446_10_gram5_run0 :=
  box12446_10_gram5_run0_eq

private def box12446_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram5_run0 0 0 3 4 (44437792883693) false).map Grid.toRows)
private def box12446_10_gram5_left : Option (Grid 12) := box12446_10_gram5_leftRows.map Grid.ofRows
private theorem box12446_10_gram5_left_eq : splitChild? row12446Orientation.signs box12446_10_gram5_run0 0 0 3 4 (44437792883693) false = box12446_10_gram5_left := by decide +kernel

private def box12446_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram5_run0 0 0 3 4 (44437792883693) true).map Grid.toRows)
private def box12446_10_gram5_right : Option (Grid 12) := box12446_10_gram5_rightRows.map Grid.ofRows
private theorem box12446_10_gram5_right_eq : splitChild? row12446Orientation.signs box12446_10_gram5_run0 0 0 3 4 (44437792883693) true = box12446_10_gram5_right := by decide +kernel

private def box12446_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram5_left.bind (run row12446Orientation.signs 29 0x84a9a8433240421084a9a84321303240421084a9213032404210a84321303240421084a9213032404210a84321303240421063a4b06460434031))).map Grid.toRows)
private def box12446_10_gram6_run0 : Option (Grid 12) := box12446_10_gram6_run0Rows.map Grid.ofRows
private theorem box12446_10_gram6_run0_eq : (box12446_10_gram5_left.bind (run row12446Orientation.signs 29 0x84a9a8433240421084a9a84321303240421084a9213032404210a84321303240421084a9213032404210a84321303240421063a4b06460434031)) = box12446_10_gram6_run0 := by decide +kernel

private theorem box12446_10_gram6_run : box12446_10_gram5_left.bind (run row12446Orientation.signs 29 0x84a9a8433240421084a9a84321303240421084a9213032404210a84321303240421084a9213032404210a84321303240421063a4b06460434031) = box12446_10_gram6_run0 :=
  box12446_10_gram6_run0_eq

private def box12446_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram6_run0 0 0 3 10 (-119966357477784) false).map Grid.toRows)
private def box12446_10_gram6_left : Option (Grid 12) := box12446_10_gram6_leftRows.map Grid.ofRows
private theorem box12446_10_gram6_left_eq : splitChild? row12446Orientation.signs box12446_10_gram6_run0 0 0 3 10 (-119966357477784) false = box12446_10_gram6_left := by decide +kernel

private def box12446_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram6_run0 0 0 3 10 (-119966357477784) true).map Grid.toRows)
private def box12446_10_gram6_right : Option (Grid 12) := box12446_10_gram6_rightRows.map Grid.ofRows
private theorem box12446_10_gram6_right_eq : splitChild? row12446Orientation.signs box12446_10_gram6_run0 0 0 3 10 (-119966357477784) true = box12446_10_gram6_right := by decide +kernel

private def box12446_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram6_left.bind (run row12446Orientation.signs 32 0x2140423021304320321021bab1a842b632a663b44253ba43b1a2a2b1b2a1b340324021304210321021bab1a8a27632b576a3b1a3ba43a843b062b2a1b340213084a9b1a8a27632b563b476a3b1a3ba43b062b2a1b34032404210b1a8a27663b476a3b1a3ba43a843b062b2a1b340213084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b3403240421084a9b1a863b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b043b062b2a13240421084a9b1a853a7a276b3a463a476a384a381a3ba43a843a5432130))).map Grid.toRows)
private def box12446_10_gram7_run0 : Option (Grid 12) := box12446_10_gram7_run0Rows.map Grid.ofRows
private theorem box12446_10_gram7_run0_eq : (box12446_10_gram6_left.bind (run row12446Orientation.signs 32 0x2140423021304320321021bab1a842b632a663b44253ba43b1a2a2b1b2a1b340324021304210321021bab1a8a27632b576a3b1a3ba43a843b062b2a1b340213084a9b1a8a27632b563b476a3b1a3ba43b062b2a1b34032404210b1a8a27663b476a3b1a3ba43a843b062b2a1b340213084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b3403240421084a9b1a863b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b043b062b2a13240421084a9b1a853a7a276b3a463a476a384a381a3ba43a843a5432130)) = box12446_10_gram7_run0 := by decide +kernel

private def box12446_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram7_run0.bind (run row12446Orientation.signs 32 0x2140423021304320321021bab1a842b632a663b44253ba43b1a2a2b1b2a1b340324021304210321021bab1a8a27632b576a3b1a3ba43a843b062b2a1b340213084a9b1a8a27632b563b476a3b1a3ba43b062b2a1b34032404210b1a8a27663b476a3b1a3ba43a843b062b2a1b340213084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34032404210))).map Grid.toRows)
private def box12446_10_gram7_run32 : Option (Grid 12) := box12446_10_gram7_run32Rows.map Grid.ofRows
private theorem box12446_10_gram7_run32_eq : (box12446_10_gram7_run0.bind (run row12446Orientation.signs 32 0x2140423021304320321021bab1a842b632a663b44253ba43b1a2a2b1b2a1b340324021304210321021bab1a8a27632b576a3b1a3ba43a843b062b2a1b340213084a9b1a8a27632b563b476a3b1a3ba43b062b2a1b34032404210b1a8a27663b476a3b1a3ba43a843b062b2a1b340213084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34032404210)) = box12446_10_gram7_run32 := by decide +kernel

private def box12446_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram7_run32.bind (run row12446Orientation.signs 32 0x2140423021304320321021bab1a842b632a663b44253ba43b1a2a2b1b2a1b340324021304210321021bab1a8a27632b576a3b1a3ba43a843b062b2a1b340213084a9b1a8a27632b563b4))).map Grid.toRows)
private def box12446_10_gram7_run64 : Option (Grid 12) := box12446_10_gram7_run64Rows.map Grid.ofRows
private theorem box12446_10_gram7_run64_eq : (box12446_10_gram7_run32.bind (run row12446Orientation.signs 32 0x2140423021304320321021bab1a842b632a663b44253ba43b1a2a2b1b2a1b340324021304210321021bab1a8a27632b576a3b1a3ba43a843b062b2a1b340213084a9b1a8a27632b563b4)) = box12446_10_gram7_run64 := by decide +kernel

private def box12446_10_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram7_run64.bind (run row12446Orientation.signs 5 0x21404230213043203210))).map Grid.toRows)
private def box12446_10_gram7_run96 : Option (Grid 12) := box12446_10_gram7_run96Rows.map Grid.ofRows
private theorem box12446_10_gram7_run96_eq : (box12446_10_gram7_run64.bind (run row12446Orientation.signs 5 0x21404230213043203210)) = box12446_10_gram7_run96 := by decide +kernel

private theorem box12446_10_gram7_run : box12446_10_gram6_left.bind (run row12446Orientation.signs 101 0x2140423021304320321021bab1a842b632a663b44253ba43b1a2a2b1b2a1b340324021304210321021bab1a8a27632b576a3b1a3ba43a843b062b2a1b340213084a9b1a8a27632b563b476a3b1a3ba43b062b2a1b34032404210b1a8a27663b476a3b1a3ba43a843b062b2a1b340213084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b3403240421084a9b1a863b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b043b062b2a13240421084a9b1a853a7a276b3a463a476a384a381a3ba43a843a5432130) = box12446_10_gram7_run96 :=
  run_from_eq row12446Orientation.signs 32 69 0x2140423021304320321021bab1a842b632a663b44253ba43b1a2a2b1b2a1b340324021304210321021bab1a8a27632b576a3b1a3ba43a843b062b2a1b340213084a9b1a8a27632b563b476a3b1a3ba43b062b2a1b34032404210b1a8a27663b476a3b1a3ba43a843b062b2a1b340213084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b3403240421084a9b1a863b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b043b062b2a13240421084a9b1a853a7a276b3a463a476a384a381a3ba43a843a5432130 box12446_10_gram7_run0_eq (run_from_eq row12446Orientation.signs 32 37 0x2140423021304320321021bab1a842b632a663b44253ba43b1a2a2b1b2a1b340324021304210321021bab1a8a27632b576a3b1a3ba43a843b062b2a1b340213084a9b1a8a27632b563b476a3b1a3ba43b062b2a1b34032404210b1a8a27663b476a3b1a3ba43a843b062b2a1b340213084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b34032404210 box12446_10_gram7_run32_eq (run_from_eq row12446Orientation.signs 32 5 0x2140423021304320321021bab1a842b632a663b44253ba43b1a2a2b1b2a1b340324021304210321021bab1a8a27632b576a3b1a3ba43a843b062b2a1b340213084a9b1a8a27632b563b4 box12446_10_gram7_run64_eq (box12446_10_gram7_run96_eq)))

def box12446_10_gram7 : Tree 12 := .close 101 0x2140423021304320321021bab1a842b632a663b44253ba43b1a2a2b1b2a1b340324021304210321021bab1a8a27632b576a3b1a3ba43a843b062b2a1b340213084a9b1a8a27632b563b476a3b1a3ba43b062b2a1b34032404210b1a8a27663b476a3b1a3ba43a843b062b2a1b340213084a9b1a8a27663b476a3b1a3ba43a843b062b2a1b3403240421084a9b1a863b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b043b062b2a13240421084a9b1a853a7a276b3a463a476a384a381a3ba43a843a5432130
private theorem box12446_10_gram7_checked : box12446_10_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box12446_10_gram7_run (by decide +kernel)

private def box12446_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram6_right.bind (run row12446Orientation.signs 14 0x324042102130324042102130324042102130324042102130a27676a3))).map Grid.toRows)
private def box12446_10_gram8_run0 : Option (Grid 12) := box12446_10_gram8_run0Rows.map Grid.ofRows
private theorem box12446_10_gram8_run0_eq : (box12446_10_gram6_right.bind (run row12446Orientation.signs 14 0x324042102130324042102130324042102130324042102130a27676a3)) = box12446_10_gram8_run0 := by decide +kernel

private theorem box12446_10_gram8_run : box12446_10_gram6_right.bind (run row12446Orientation.signs 14 0x324042102130324042102130324042102130324042102130a27676a3) = box12446_10_gram8_run0 :=
  box12446_10_gram8_run0_eq

private def box12446_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram8_run0 0 0 3 4 (34421755873971) false).map Grid.toRows)
private def box12446_10_gram8_left : Option (Grid 12) := box12446_10_gram8_leftRows.map Grid.ofRows
private theorem box12446_10_gram8_left_eq : splitChild? row12446Orientation.signs box12446_10_gram8_run0 0 0 3 4 (34421755873971) false = box12446_10_gram8_left := by decide +kernel

private def box12446_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram8_run0 0 0 3 4 (34421755873971) true).map Grid.toRows)
private def box12446_10_gram8_right : Option (Grid 12) := box12446_10_gram8_rightRows.map Grid.ofRows
private theorem box12446_10_gram8_right_eq : splitChild? row12446Orientation.signs box12446_10_gram8_run0 0 0 3 4 (34421755873971) true = box12446_10_gram8_right := by decide +kernel

private def box12446_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram8_left.bind (run row12446Orientation.signs 32 0x312021ba32b5b183a263ba43b1a2b352b1526340b240324021402130b39842b6a27632b563b476a3b2534253ba43b943b2435143b0436043b062b340b2403240b39853a763b44253b943a543b043b052b340b240324053a7b384b08484934253a543b0435043b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1435043403132402130))).map Grid.toRows)
private def box12446_10_gram9_run0 : Option (Grid 12) := box12446_10_gram9_run0Rows.map Grid.ofRows
private theorem box12446_10_gram9_run0_eq : (box12446_10_gram8_left.bind (run row12446Orientation.signs 32 0x312021ba32b5b183a263ba43b1a2b352b1526340b240324021402130b39842b6a27632b563b476a3b2534253ba43b943b2435143b0436043b062b340b2403240b39853a763b44253b943a543b043b052b340b240324053a7b384b08484934253a543b0435043b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1435043403132402130)) = box12446_10_gram9_run0 := by decide +kernel

private def box12446_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram9_run0.bind (run row12446Orientation.signs 32 0x312021ba32b5b183a263ba43b1a2b352b1526340b240324021402130b39842b6a27632b563b476a3b2534253ba43b943b2435143b0436043b062b340b2403240b39853a763b44253b943))).map Grid.toRows)
private def box12446_10_gram9_run32 : Option (Grid 12) := box12446_10_gram9_run32Rows.map Grid.ofRows
private theorem box12446_10_gram9_run32_eq : (box12446_10_gram9_run0.bind (run row12446Orientation.signs 32 0x312021ba32b5b183a263ba43b1a2b352b1526340b240324021402130b39842b6a27632b563b476a3b2534253ba43b943b2435143b0436043b062b340b2403240b39853a763b44253b943)) = box12446_10_gram9_run32 := by decide +kernel

private def box12446_10_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram9_run32.bind (run row12446Orientation.signs 5 0x312021ba32b5b183a263))).map Grid.toRows)
private def box12446_10_gram9_run64 : Option (Grid 12) := box12446_10_gram9_run64Rows.map Grid.ofRows
private theorem box12446_10_gram9_run64_eq : (box12446_10_gram9_run32.bind (run row12446Orientation.signs 5 0x312021ba32b5b183a263)) = box12446_10_gram9_run64 := by decide +kernel

private theorem box12446_10_gram9_run : box12446_10_gram8_left.bind (run row12446Orientation.signs 69 0x312021ba32b5b183a263ba43b1a2b352b1526340b240324021402130b39842b6a27632b563b476a3b2534253ba43b943b2435143b0436043b062b340b2403240b39853a763b44253b943a543b043b052b340b240324053a7b384b08484934253a543b0435043b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1435043403132402130) = box12446_10_gram9_run64 :=
  run_from_eq row12446Orientation.signs 32 37 0x312021ba32b5b183a263ba43b1a2b352b1526340b240324021402130b39842b6a27632b563b476a3b2534253ba43b943b2435143b0436043b062b340b2403240b39853a763b44253b943a543b043b052b340b240324053a7b384b08484934253a543b0435043b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1435043403132402130 box12446_10_gram9_run0_eq (run_from_eq row12446Orientation.signs 32 5 0x312021ba32b5b183a263ba43b1a2b352b1526340b240324021402130b39842b6a27632b563b476a3b2534253ba43b943b2435143b0436043b062b340b2403240b39853a763b44253b943 box12446_10_gram9_run32_eq (box12446_10_gram9_run64_eq))

def box12446_10_gram9 : Tree 12 := .close 69 0x312021ba32b5b183a263ba43b1a2b352b1526340b240324021402130b39842b6a27632b563b476a3b2534253ba43b943b2435143b0436043b062b340b2403240b39853a763b44253b943a543b043b052b340b240324053a7b384b08484934253a543b0435043b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1435043403132402130
private theorem box12446_10_gram9_checked : box12446_10_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box12446_10_gram9_run (by decide +kernel)

private def box12446_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram8_right.bind (run row12446Orientation.signs 8 0x4063603263403240421063a460434031))).map Grid.toRows)
private def box12446_10_gram10_run0 : Option (Grid 12) := box12446_10_gram10_run0Rows.map Grid.ofRows
private theorem box12446_10_gram10_run0_eq : (box12446_10_gram8_right.bind (run row12446Orientation.signs 8 0x4063603263403240421063a460434031)) = box12446_10_gram10_run0 := by decide +kernel

private theorem box12446_10_gram10_run : box12446_10_gram8_right.bind (run row12446Orientation.signs 8 0x4063603263403240421063a460434031) = box12446_10_gram10_run0 :=
  box12446_10_gram10_run0_eq

def box12446_10_gram10 : Tree 12 := .close 8 0x4063603263403240421063a460434031
private theorem box12446_10_gram10_checked : box12446_10_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box12446_10_gram10_run (by decide +kernel)

def box12446_10_gram8 : Tree 12 := .split 14 0x324042102130324042102130324042102130324042102130a27676a3 3 4 (34421755873971) box12446_10_gram9 box12446_10_gram10
private theorem box12446_10_gram8_checked : box12446_10_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box12446_10_gram8_run box12446_10_gram8_left_eq box12446_10_gram8_right_eq box12446_10_gram9_checked box12446_10_gram10_checked

def box12446_10_gram6 : Tree 12 := .split 29 0x84a9a8433240421084a9a84321303240421084a9213032404210a84321303240421084a9213032404210a84321303240421063a4b06460434031 3 10 (-119966357477784) box12446_10_gram7 box12446_10_gram8
private theorem box12446_10_gram6_checked : box12446_10_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_10_gram6_run box12446_10_gram6_left_eq box12446_10_gram6_right_eq box12446_10_gram7_checked box12446_10_gram8_checked

private def box12446_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram5_right.bind (run row12446Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box12446_10_gram11_run0 : Option (Grid 12) := box12446_10_gram11_run0Rows.map Grid.ofRows
private theorem box12446_10_gram11_run0_eq : (box12446_10_gram5_right.bind (run row12446Orientation.signs 3 0x432042534031)) = box12446_10_gram11_run0 := by decide +kernel

private theorem box12446_10_gram11_run : box12446_10_gram5_right.bind (run row12446Orientation.signs 3 0x432042534031) = box12446_10_gram11_run0 :=
  box12446_10_gram11_run0_eq

def box12446_10_gram11 : Tree 12 := .close 3 0x432042534031
private theorem box12446_10_gram11_checked : box12446_10_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_10_gram11_run (by decide +kernel)

def box12446_10_gram5 : Tree 12 := .split 4 0x2130327070a3a031 3 4 (44437792883693) box12446_10_gram6 box12446_10_gram11
private theorem box12446_10_gram5_checked : box12446_10_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_10_gram5_run box12446_10_gram5_left_eq box12446_10_gram5_right_eq box12446_10_gram6_checked box12446_10_gram11_checked

def box12446_10_gram3 : Tree 12 := .split 1 0x63a4 3 10 (-134863153424822) box12446_10_gram4 box12446_10_gram5
private theorem box12446_10_gram3_checked : box12446_10_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_10_gram3_run box12446_10_gram3_left_eq box12446_10_gram3_right_eq box12446_10_gram4_checked box12446_10_gram5_checked

private def box12446_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram2_right.bind (run row12446Orientation.signs 11 0x312021bab1a832b5b2a5b3a4a89484a3ba43a5438143))).map Grid.toRows)
private def box12446_10_gram12_run0 : Option (Grid 12) := box12446_10_gram12_run0Rows.map Grid.ofRows
private theorem box12446_10_gram12_run0_eq : (box12446_10_gram2_right.bind (run row12446Orientation.signs 11 0x312021bab1a832b5b2a5b3a4a89484a3ba43a5438143)) = box12446_10_gram12_run0 := by decide +kernel

private theorem box12446_10_gram12_run : box12446_10_gram2_right.bind (run row12446Orientation.signs 11 0x312021bab1a832b5b2a5b3a4a89484a3ba43a5438143) = box12446_10_gram12_run0 :=
  box12446_10_gram12_run0_eq

def box12446_10_gram12 : Tree 12 := .close 11 0x312021bab1a832b5b2a5b3a4a89484a3ba43a5438143
private theorem box12446_10_gram12_checked : box12446_10_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_10_gram12_run (by decide +kernel)

def box12446_10_gram2 : Tree 12 := .split 7 0x84a953a7b3a481a3a083a543a831 3 4 (64469866903137) box12446_10_gram3 box12446_10_gram12
private theorem box12446_10_gram2_checked : box12446_10_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_10_gram2_run box12446_10_gram2_left_eq box12446_10_gram2_right_eq box12446_10_gram3_checked box12446_10_gram12_checked

private def box12446_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7))).map Grid.toRows)
private def box12446_10_gram13_run0 : Option (Grid 12) := box12446_10_gram13_run0Rows.map Grid.ofRows
private theorem box12446_10_gram13_run0_eq : (box12446_10_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7)) = box12446_10_gram13_run0 := by decide +kernel

private theorem box12446_10_gram13_run : box12446_10_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7) = box12446_10_gram13_run0 :=
  box12446_10_gram13_run0_eq

private def box12446_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram13_run0 0 0 3 4 (64469866903137) false).map Grid.toRows)
private def box12446_10_gram13_left : Option (Grid 12) := box12446_10_gram13_leftRows.map Grid.ofRows
private theorem box12446_10_gram13_left_eq : splitChild? row12446Orientation.signs box12446_10_gram13_run0 0 0 3 4 (64469866903137) false = box12446_10_gram13_left := by decide +kernel

private def box12446_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram13_run0 0 0 3 4 (64469866903137) true).map Grid.toRows)
private def box12446_10_gram13_right : Option (Grid 12) := box12446_10_gram13_rightRows.map Grid.ofRows
private theorem box12446_10_gram13_right_eq : splitChild? row12446Orientation.signs box12446_10_gram13_run0 0 0 3 4 (64469866903137) true = box12446_10_gram13_right := by decide +kernel

private theorem box12446_10_gram14_run : box12446_10_gram13_left.bind (run row12446Orientation.signs 0 0x0) = box12446_10_gram13_left :=
  run_from_zero row12446Orientation.signs 0 box12446_10_gram13_left

private def box12446_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram13_left 0 0 3 10 (-71171667929763) false).map Grid.toRows)
private def box12446_10_gram14_left : Option (Grid 12) := box12446_10_gram14_leftRows.map Grid.ofRows
private theorem box12446_10_gram14_left_eq : splitChild? row12446Orientation.signs box12446_10_gram13_left 0 0 3 10 (-71171667929763) false = box12446_10_gram14_left := by decide +kernel

private def box12446_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram13_left 0 0 3 10 (-71171667929763) true).map Grid.toRows)
private def box12446_10_gram14_right : Option (Grid 12) := box12446_10_gram14_rightRows.map Grid.ofRows
private theorem box12446_10_gram14_right_eq : splitChild? row12446Orientation.signs box12446_10_gram13_left 0 0 3 10 (-71171667929763) true = box12446_10_gram14_right := by decide +kernel

private def box12446_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram14_left.bind (run row12446Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12446_10_gram15_run0 : Option (Grid 12) := box12446_10_gram15_run0Rows.map Grid.ofRows
private theorem box12446_10_gram15_run0_eq : (box12446_10_gram14_left.bind (run row12446Orientation.signs 1 0xa083)) = box12446_10_gram15_run0 := by decide +kernel

private theorem box12446_10_gram15_run : box12446_10_gram14_left.bind (run row12446Orientation.signs 1 0xa083) = box12446_10_gram15_run0 :=
  box12446_10_gram15_run0_eq

private def box12446_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram15_run0 0 0 3 4 (44437792883693) false).map Grid.toRows)
private def box12446_10_gram15_left : Option (Grid 12) := box12446_10_gram15_leftRows.map Grid.ofRows
private theorem box12446_10_gram15_left_eq : splitChild? row12446Orientation.signs box12446_10_gram15_run0 0 0 3 4 (44437792883693) false = box12446_10_gram15_left := by decide +kernel

private def box12446_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram15_run0 0 0 3 4 (44437792883693) true).map Grid.toRows)
private def box12446_10_gram15_right : Option (Grid 12) := box12446_10_gram15_rightRows.map Grid.ofRows
private theorem box12446_10_gram15_right_eq : splitChild? row12446Orientation.signs box12446_10_gram15_run0 0 0 3 4 (44437792883693) true = box12446_10_gram15_right := by decide +kernel

private def box12446_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031))).map Grid.toRows)
private def box12446_10_gram16_run0 : Option (Grid 12) := box12446_10_gram16_run0Rows.map Grid.ofRows
private theorem box12446_10_gram16_run0_eq : (box12446_10_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031)) = box12446_10_gram16_run0 := by decide +kernel

private theorem box12446_10_gram16_run : box12446_10_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031) = box12446_10_gram16_run0 :=
  box12446_10_gram16_run0_eq

private def box12446_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram16_run0 0 0 3 10 (-88120614730255) false).map Grid.toRows)
private def box12446_10_gram16_left : Option (Grid 12) := box12446_10_gram16_leftRows.map Grid.ofRows
private theorem box12446_10_gram16_left_eq : splitChild? row12446Orientation.signs box12446_10_gram16_run0 0 0 3 10 (-88120614730255) false = box12446_10_gram16_left := by decide +kernel

private def box12446_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram16_run0 0 0 3 10 (-88120614730255) true).map Grid.toRows)
private def box12446_10_gram16_right : Option (Grid 12) := box12446_10_gram16_rightRows.map Grid.ofRows
private theorem box12446_10_gram16_right_eq : splitChild? row12446Orientation.signs box12446_10_gram16_run0 0 0 3 10 (-88120614730255) true = box12446_10_gram16_right := by decide +kernel

private def box12446_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram16_left.bind (run row12446Orientation.signs 3 0xb3a493a4a031))).map Grid.toRows)
private def box12446_10_gram17_run0 : Option (Grid 12) := box12446_10_gram17_run0Rows.map Grid.ofRows
private theorem box12446_10_gram17_run0_eq : (box12446_10_gram16_left.bind (run row12446Orientation.signs 3 0xb3a493a4a031)) = box12446_10_gram17_run0 := by decide +kernel

private theorem box12446_10_gram17_run : box12446_10_gram16_left.bind (run row12446Orientation.signs 3 0xb3a493a4a031) = box12446_10_gram17_run0 :=
  box12446_10_gram17_run0_eq

private def box12446_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram17_run0 0 0 3 4 (34421755873971) false).map Grid.toRows)
private def box12446_10_gram17_left : Option (Grid 12) := box12446_10_gram17_leftRows.map Grid.ofRows
private theorem box12446_10_gram17_left_eq : splitChild? row12446Orientation.signs box12446_10_gram17_run0 0 0 3 4 (34421755873971) false = box12446_10_gram17_left := by decide +kernel

private def box12446_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_10_gram17_run0 0 0 3 4 (34421755873971) true).map Grid.toRows)
private def box12446_10_gram17_right : Option (Grid 12) := box12446_10_gram17_rightRows.map Grid.ofRows
private theorem box12446_10_gram17_right_eq : splitChild? row12446Orientation.signs box12446_10_gram17_run0 0 0 3 4 (34421755873971) true = box12446_10_gram17_right := by decide +kernel

private def box12446_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram17_left.bind (run row12446Orientation.signs 29 0xb43040b8b398b943b062b340b2404210b398b943b0436043b062213063b4b3848493b243604332a04210b39893a463a4b064b943a04360434031))).map Grid.toRows)
private def box12446_10_gram18_run0 : Option (Grid 12) := box12446_10_gram18_run0Rows.map Grid.ofRows
private theorem box12446_10_gram18_run0_eq : (box12446_10_gram17_left.bind (run row12446Orientation.signs 29 0xb43040b8b398b943b062b340b2404210b398b943b0436043b062213063b4b3848493b243604332a04210b39893a463a4b064b943a04360434031)) = box12446_10_gram18_run0 := by decide +kernel

private theorem box12446_10_gram18_run : box12446_10_gram17_left.bind (run row12446Orientation.signs 29 0xb43040b8b398b943b062b340b2404210b398b943b0436043b062213063b4b3848493b243604332a04210b39893a463a4b064b943a04360434031) = box12446_10_gram18_run0 :=
  box12446_10_gram18_run0_eq

def box12446_10_gram18 : Tree 12 := .close 29 0xb43040b8b398b943b062b340b2404210b398b943b0436043b062213063b4b3848493b243604332a04210b39893a463a4b064b943a04360434031
private theorem box12446_10_gram18_checked : box12446_10_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box12446_10_gram18_run (by decide +kernel)

private def box12446_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram17_right.bind (run row12446Orientation.signs 7 0x312032a62140a23063a4a0434031))).map Grid.toRows)
private def box12446_10_gram19_run0 : Option (Grid 12) := box12446_10_gram19_run0Rows.map Grid.ofRows
private theorem box12446_10_gram19_run0_eq : (box12446_10_gram17_right.bind (run row12446Orientation.signs 7 0x312032a62140a23063a4a0434031)) = box12446_10_gram19_run0 := by decide +kernel

private theorem box12446_10_gram19_run : box12446_10_gram17_right.bind (run row12446Orientation.signs 7 0x312032a62140a23063a4a0434031) = box12446_10_gram19_run0 :=
  box12446_10_gram19_run0_eq

def box12446_10_gram19 : Tree 12 := .close 7 0x312032a62140a23063a4a0434031
private theorem box12446_10_gram19_checked : box12446_10_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box12446_10_gram19_run (by decide +kernel)

def box12446_10_gram17 : Tree 12 := .split 3 0xb3a493a4a031 3 4 (34421755873971) box12446_10_gram18 box12446_10_gram19
private theorem box12446_10_gram17_checked : box12446_10_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box12446_10_gram17_run box12446_10_gram17_left_eq box12446_10_gram17_right_eq box12446_10_gram18_checked box12446_10_gram19_checked

private def box12446_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram16_right.bind (run row12446Orientation.signs 32 0xa162a261a23121306120321021a660a2a1326071a261a23121306120321021a3a073703276a16071a261a23121306120321021a3703276a16071a261a23121306120321021a3703276a16071a26121306120321021a3a2736043703276a163a021306120321021a3a273a0736043703263a02130321021a3a273a2302130321071a321a3a03121303210a276a19421a370a39143604376a232a0a230213032a793a4a043a031))).map Grid.toRows)
private def box12446_10_gram20_run0 : Option (Grid 12) := box12446_10_gram20_run0Rows.map Grid.ofRows
private theorem box12446_10_gram20_run0_eq : (box12446_10_gram16_right.bind (run row12446Orientation.signs 32 0xa162a261a23121306120321021a660a2a1326071a261a23121306120321021a3a073703276a16071a261a23121306120321021a3703276a16071a261a23121306120321021a3703276a16071a26121306120321021a3a2736043703276a163a021306120321021a3a273a0736043703263a02130321021a3a273a2302130321071a321a3a03121303210a276a19421a370a39143604376a232a0a230213032a793a4a043a031)) = box12446_10_gram20_run0 := by decide +kernel

private def box12446_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram20_run0.bind (run row12446Orientation.signs 32 0xa162a261a23121306120321021a660a2a1326071a261a23121306120321021a3a073703276a16071a261a23121306120321021a3703276a16071a261a23121306120321021a3703276a16071a26121306120321021a3a2736043703276a163a0213061203210))).map Grid.toRows)
private def box12446_10_gram20_run32 : Option (Grid 12) := box12446_10_gram20_run32Rows.map Grid.ofRows
private theorem box12446_10_gram20_run32_eq : (box12446_10_gram20_run0.bind (run row12446Orientation.signs 32 0xa162a261a23121306120321021a660a2a1326071a261a23121306120321021a3a073703276a16071a261a23121306120321021a3703276a16071a261a23121306120321021a3703276a16071a26121306120321021a3a2736043703276a163a0213061203210)) = box12446_10_gram20_run32 := by decide +kernel

private def box12446_10_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram20_run32.bind (run row12446Orientation.signs 19 0xa162a261a23121306120321021a660a2a1326071a261a23121306120321021a3a073703276a1))).map Grid.toRows)
private def box12446_10_gram20_run64 : Option (Grid 12) := box12446_10_gram20_run64Rows.map Grid.ofRows
private theorem box12446_10_gram20_run64_eq : (box12446_10_gram20_run32.bind (run row12446Orientation.signs 19 0xa162a261a23121306120321021a660a2a1326071a261a23121306120321021a3a073703276a1)) = box12446_10_gram20_run64 := by decide +kernel

private theorem box12446_10_gram20_run : box12446_10_gram16_right.bind (run row12446Orientation.signs 83 0xa162a261a23121306120321021a660a2a1326071a261a23121306120321021a3a073703276a16071a261a23121306120321021a3703276a16071a261a23121306120321021a3703276a16071a26121306120321021a3a2736043703276a163a021306120321021a3a273a0736043703263a02130321021a3a273a2302130321071a321a3a03121303210a276a19421a370a39143604376a232a0a230213032a793a4a043a031) = box12446_10_gram20_run64 :=
  run_from_eq row12446Orientation.signs 32 51 0xa162a261a23121306120321021a660a2a1326071a261a23121306120321021a3a073703276a16071a261a23121306120321021a3703276a16071a261a23121306120321021a3703276a16071a26121306120321021a3a2736043703276a163a021306120321021a3a273a0736043703263a02130321021a3a273a2302130321071a321a3a03121303210a276a19421a370a39143604376a232a0a230213032a793a4a043a031 box12446_10_gram20_run0_eq (run_from_eq row12446Orientation.signs 32 19 0xa162a261a23121306120321021a660a2a1326071a261a23121306120321021a3a073703276a16071a261a23121306120321021a3703276a16071a261a23121306120321021a3703276a16071a26121306120321021a3a2736043703276a163a0213061203210 box12446_10_gram20_run32_eq (box12446_10_gram20_run64_eq))

def box12446_10_gram20 : Tree 12 := .close 83 0xa162a261a23121306120321021a660a2a1326071a261a23121306120321021a3a073703276a16071a261a23121306120321021a3703276a16071a261a23121306120321021a3703276a16071a26121306120321021a3a2736043703276a163a021306120321021a3a273a0736043703263a02130321021a3a273a2302130321071a321a3a03121303210a276a19421a370a39143604376a232a0a230213032a793a4a043a031
private theorem box12446_10_gram20_checked : box12446_10_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box12446_10_gram20_run (by decide +kernel)

def box12446_10_gram16 : Tree 12 := .split 2 0x63a44031 3 10 (-88120614730255) box12446_10_gram17 box12446_10_gram20
private theorem box12446_10_gram16_checked : box12446_10_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_10_gram16_run box12446_10_gram16_left_eq box12446_10_gram16_right_eq box12446_10_gram17_checked box12446_10_gram20_checked

private def box12446_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram15_right.bind (run row12446Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box12446_10_gram21_run0 : Option (Grid 12) := box12446_10_gram21_run0Rows.map Grid.ofRows
private theorem box12446_10_gram21_run0_eq : (box12446_10_gram15_right.bind (run row12446Orientation.signs 3 0x432042534031)) = box12446_10_gram21_run0 := by decide +kernel

private theorem box12446_10_gram21_run : box12446_10_gram15_right.bind (run row12446Orientation.signs 3 0x432042534031) = box12446_10_gram21_run0 :=
  box12446_10_gram21_run0_eq

def box12446_10_gram21 : Tree 12 := .close 3 0x432042534031
private theorem box12446_10_gram21_checked : box12446_10_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_10_gram21_run (by decide +kernel)

def box12446_10_gram15 : Tree 12 := .split 1 0xa083 3 4 (44437792883693) box12446_10_gram16 box12446_10_gram21
private theorem box12446_10_gram15_checked : box12446_10_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box12446_10_gram15_run box12446_10_gram15_left_eq box12446_10_gram15_right_eq box12446_10_gram16_checked box12446_10_gram21_checked

private def box12446_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram14_right.bind (run row12446Orientation.signs 19 0xa261a231a13021306120321021a3a273a073a37260727032a2312130321021a370a3a273a031))).map Grid.toRows)
private def box12446_10_gram22_run0 : Option (Grid 12) := box12446_10_gram22_run0Rows.map Grid.ofRows
private theorem box12446_10_gram22_run0_eq : (box12446_10_gram14_right.bind (run row12446Orientation.signs 19 0xa261a231a13021306120321021a3a273a073a37260727032a2312130321021a370a3a273a031)) = box12446_10_gram22_run0 := by decide +kernel

private theorem box12446_10_gram22_run : box12446_10_gram14_right.bind (run row12446Orientation.signs 19 0xa261a231a13021306120321021a3a273a073a37260727032a2312130321021a370a3a273a031) = box12446_10_gram22_run0 :=
  box12446_10_gram22_run0_eq

def box12446_10_gram22 : Tree 12 := .close 19 0xa261a231a13021306120321021a3a273a073a37260727032a2312130321021a370a3a273a031
private theorem box12446_10_gram22_checked : box12446_10_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box12446_10_gram22_run (by decide +kernel)

def box12446_10_gram14 : Tree 12 := .split 0 0x0 3 10 (-71171667929763) box12446_10_gram15 box12446_10_gram22
private theorem box12446_10_gram14_checked : box12446_10_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box12446_10_gram14_run box12446_10_gram14_left_eq box12446_10_gram14_right_eq box12446_10_gram15_checked box12446_10_gram22_checked

private def box12446_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram13_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_10_gram23_run0 : Option (Grid 12) := box12446_10_gram23_run0Rows.map Grid.ofRows
private theorem box12446_10_gram23_run0_eq : (box12446_10_gram13_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_10_gram23_run0 := by decide +kernel

private theorem box12446_10_gram23_run : box12446_10_gram13_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_10_gram23_run0 :=
  box12446_10_gram23_run0_eq

def box12446_10_gram23 : Tree 12 := .close 2 0x43204031
private theorem box12446_10_gram23_checked : box12446_10_gram23.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box12446_10_gram23_run (by decide +kernel)

def box12446_10_gram13 : Tree 12 := .split 2 0x213032a7 3 4 (64469866903137) box12446_10_gram14 box12446_10_gram23
private theorem box12446_10_gram13_checked : box12446_10_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_10_gram13_run box12446_10_gram13_left_eq box12446_10_gram13_right_eq box12446_10_gram14_checked box12446_10_gram23_checked

def box12446_10_gram1 : Tree 12 := .split 0 0x0 3 10 (-105069561530746) box12446_10_gram2 box12446_10_gram13
private theorem box12446_10_gram1_checked : box12446_10_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_10_gram1_run box12446_10_gram1_left_eq box12446_10_gram1_right_eq box12446_10_gram2_checked box12446_10_gram13_checked

private def box12446_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_10_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_10_gram24_run0 : Option (Grid 12) := box12446_10_gram24_run0Rows.map Grid.ofRows
private theorem box12446_10_gram24_run0_eq : (box12446_10_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_10_gram24_run0 := by decide +kernel

private theorem box12446_10_gram24_run : box12446_10_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_10_gram24_run0 :=
  box12446_10_gram24_run0_eq

def box12446_10_gram24 : Tree 12 := .close 1 0x3041
private theorem box12446_10_gram24_checked : box12446_10_gram24.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_10_gram24_run (by decide +kernel)

def box12446_10_gram0 : Tree 12 := .split 6 0xa276a3b463b4b1a461a4a072 3 4 (104534014942024) box12446_10_gram1 box12446_10_gram24
private theorem box12446_10_gram0_checked : box12446_10_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_10_start = true :=
  Tree.checkToFrom_split_eq box12446_10_gram0_run box12446_10_gram0_left_eq box12446_10_gram0_right_eq box12446_10_gram1_checked box12446_10_gram24_checked

def box12446_10 : CoherenceTree 12 := .box box12446_10_gram0

theorem box12446_10_checked : box12446_10.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12446_10_gram0)
    box12446_10_start_eq box12446_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
