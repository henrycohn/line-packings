module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12446_11_start : Option (Grid 12) := box12446_11_startRows.map Grid.ofRows
private theorem box12446_11_start_eq : (some (angleStart row12446Pattern row12446Cuts (207851678114774, 208221114021707))) = box12446_11_start := by decide +kernel

private def box12446_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_start.bind (run row12446Orientation.signs 8 0xa3b463b4b1a461a4a564b2644253a072))).map Grid.toRows)
private def box12446_11_gram0_run0 : Option (Grid 12) := box12446_11_gram0_run0Rows.map Grid.ofRows
private theorem box12446_11_gram0_run0_eq : (box12446_11_start.bind (run row12446Orientation.signs 8 0xa3b463b4b1a461a4a564b2644253a072)) = box12446_11_gram0_run0 := by decide +kernel

private theorem box12446_11_gram0_run : box12446_11_start.bind (run row12446Orientation.signs 8 0xa3b463b4b1a461a4a564b2644253a072) = box12446_11_gram0_run0 :=
  box12446_11_gram0_run0_eq

private def box12446_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram0_run0 0 0 3 4 (104621508048946) false).map Grid.toRows)
private def box12446_11_gram0_left : Option (Grid 12) := box12446_11_gram0_leftRows.map Grid.ofRows
private theorem box12446_11_gram0_left_eq : splitChild? row12446Orientation.signs box12446_11_gram0_run0 0 0 3 4 (104621508048946) false = box12446_11_gram0_left := by decide +kernel

private def box12446_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram0_run0 0 0 3 4 (104621508048946) true).map Grid.toRows)
private def box12446_11_gram0_right : Option (Grid 12) := box12446_11_gram0_rightRows.map Grid.ofRows
private theorem box12446_11_gram0_right_eq : splitChild? row12446Orientation.signs box12446_11_gram0_run0 0 0 3 4 (104621508048946) true = box12446_11_gram0_right := by decide +kernel

private theorem box12446_11_gram1_run : box12446_11_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_11_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_11_gram0_left

private def box12446_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram0_left 0 0 3 10 (-105171804034839) false).map Grid.toRows)
private def box12446_11_gram1_left : Option (Grid 12) := box12446_11_gram1_leftRows.map Grid.ofRows
private theorem box12446_11_gram1_left_eq : splitChild? row12446Orientation.signs box12446_11_gram0_left 0 0 3 10 (-105171804034839) false = box12446_11_gram1_left := by decide +kernel

private def box12446_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram0_left 0 0 3 10 (-105171804034839) true).map Grid.toRows)
private def box12446_11_gram1_right : Option (Grid 12) := box12446_11_gram1_rightRows.map Grid.ofRows
private theorem box12446_11_gram1_right_eq : splitChild? row12446Orientation.signs box12446_11_gram0_left 0 0 3 10 (-105171804034839) true = box12446_11_gram1_right := by decide +kernel

private def box12446_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram1_left.bind (run row12446Orientation.signs 7 0x84a953a7b3a481a3a083a543a831))).map Grid.toRows)
private def box12446_11_gram2_run0 : Option (Grid 12) := box12446_11_gram2_run0Rows.map Grid.ofRows
private theorem box12446_11_gram2_run0_eq : (box12446_11_gram1_left.bind (run row12446Orientation.signs 7 0x84a953a7b3a481a3a083a543a831)) = box12446_11_gram2_run0 := by decide +kernel

private theorem box12446_11_gram2_run : box12446_11_gram1_left.bind (run row12446Orientation.signs 7 0x84a953a7b3a481a3a083a543a831) = box12446_11_gram2_run0 :=
  box12446_11_gram2_run0_eq

private def box12446_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram2_run0 0 0 3 4 (65058739227022) false).map Grid.toRows)
private def box12446_11_gram2_left : Option (Grid 12) := box12446_11_gram2_leftRows.map Grid.ofRows
private theorem box12446_11_gram2_left_eq : splitChild? row12446Orientation.signs box12446_11_gram2_run0 0 0 3 4 (65058739227022) false = box12446_11_gram2_left := by decide +kernel

private def box12446_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram2_run0 0 0 3 4 (65058739227022) true).map Grid.toRows)
private def box12446_11_gram2_right : Option (Grid 12) := box12446_11_gram2_rightRows.map Grid.ofRows
private theorem box12446_11_gram2_right_eq : splitChild? row12446Orientation.signs box12446_11_gram2_run0 0 0 3 4 (65058739227022) true = box12446_11_gram2_right := by decide +kernel

private def box12446_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram2_left.bind (run row12446Orientation.signs 3 0x213063a4a394))).map Grid.toRows)
private def box12446_11_gram3_run0 : Option (Grid 12) := box12446_11_gram3_run0Rows.map Grid.ofRows
private theorem box12446_11_gram3_run0_eq : (box12446_11_gram2_left.bind (run row12446Orientation.signs 3 0x213063a4a394)) = box12446_11_gram3_run0 := by decide +kernel

private theorem box12446_11_gram3_run : box12446_11_gram2_left.bind (run row12446Orientation.signs 3 0x213063a4a394) = box12446_11_gram3_run0 :=
  box12446_11_gram3_run0_eq

private def box12446_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram3_run0 0 0 3 10 (-134149771580664) false).map Grid.toRows)
private def box12446_11_gram3_left : Option (Grid 12) := box12446_11_gram3_leftRows.map Grid.ofRows
private theorem box12446_11_gram3_left_eq : splitChild? row12446Orientation.signs box12446_11_gram3_run0 0 0 3 10 (-134149771580664) false = box12446_11_gram3_left := by decide +kernel

private def box12446_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram3_run0 0 0 3 10 (-134149771580664) true).map Grid.toRows)
private def box12446_11_gram3_right : Option (Grid 12) := box12446_11_gram3_rightRows.map Grid.ofRows
private theorem box12446_11_gram3_right_eq : splitChild? row12446Orientation.signs box12446_11_gram3_run0 0 0 3 10 (-134149771580664) true = box12446_11_gram3_right := by decide +kernel

private def box12446_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram3_left.bind (run row12446Orientation.signs 27 0x321021bab1a8a27632b5a89476a3b253a2b1b2a12130321021ba84a9b1a853a7a27632b5b2a5b3a463a4a89476a384a381a3ba43a543))).map Grid.toRows)
private def box12446_11_gram4_run0 : Option (Grid 12) := box12446_11_gram4_run0Rows.map Grid.ofRows
private theorem box12446_11_gram4_run0_eq : (box12446_11_gram3_left.bind (run row12446Orientation.signs 27 0x321021bab1a8a27632b5a89476a3b253a2b1b2a12130321021ba84a9b1a853a7a27632b5b2a5b3a463a4a89476a384a381a3ba43a543)) = box12446_11_gram4_run0 := by decide +kernel

private theorem box12446_11_gram4_run : box12446_11_gram3_left.bind (run row12446Orientation.signs 27 0x321021bab1a8a27632b5a89476a3b253a2b1b2a12130321021ba84a9b1a853a7a27632b5b2a5b3a463a4a89476a384a381a3ba43a543) = box12446_11_gram4_run0 :=
  box12446_11_gram4_run0_eq

def box12446_11_gram4 : Tree 12 := .close 27 0x321021bab1a8a27632b5a89476a3b253a2b1b2a12130321021ba84a9b1a853a7a27632b5b2a5b3a463a4a89476a384a381a3ba43a543
private theorem box12446_11_gram4_checked : box12446_11_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_11_gram4_run (by decide +kernel)

private def box12446_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram3_right.bind (run row12446Orientation.signs 3 0x327070a3a031))).map Grid.toRows)
private def box12446_11_gram5_run0 : Option (Grid 12) := box12446_11_gram5_run0Rows.map Grid.ofRows
private theorem box12446_11_gram5_run0_eq : (box12446_11_gram3_right.bind (run row12446Orientation.signs 3 0x327070a3a031)) = box12446_11_gram5_run0 := by decide +kernel

private theorem box12446_11_gram5_run : box12446_11_gram3_right.bind (run row12446Orientation.signs 3 0x327070a3a031) = box12446_11_gram5_run0 :=
  box12446_11_gram5_run0_eq

private def box12446_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram5_run0 0 0 3 4 (45277354816060) false).map Grid.toRows)
private def box12446_11_gram5_left : Option (Grid 12) := box12446_11_gram5_leftRows.map Grid.ofRows
private theorem box12446_11_gram5_left_eq : splitChild? row12446Orientation.signs box12446_11_gram5_run0 0 0 3 4 (45277354816060) false = box12446_11_gram5_left := by decide +kernel

private def box12446_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram5_run0 0 0 3 4 (45277354816060) true).map Grid.toRows)
private def box12446_11_gram5_right : Option (Grid 12) := box12446_11_gram5_rightRows.map Grid.ofRows
private theorem box12446_11_gram5_right_eq : splitChild? row12446Orientation.signs box12446_11_gram5_run0 0 0 3 4 (45277354816060) true = box12446_11_gram5_right := by decide +kernel

private def box12446_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram5_left.bind (run row12446Orientation.signs 22 0x84a9a8433240421084a9a8432130324042102130324042102130324042102130324042102130b06460434031))).map Grid.toRows)
private def box12446_11_gram6_run0 : Option (Grid 12) := box12446_11_gram6_run0Rows.map Grid.ofRows
private theorem box12446_11_gram6_run0_eq : (box12446_11_gram5_left.bind (run row12446Orientation.signs 22 0x84a9a8433240421084a9a8432130324042102130324042102130324042102130324042102130b06460434031)) = box12446_11_gram6_run0 := by decide +kernel

private theorem box12446_11_gram6_run : box12446_11_gram5_left.bind (run row12446Orientation.signs 22 0x84a9a8433240421084a9a8432130324042102130324042102130324042102130324042102130b06460434031) = box12446_11_gram6_run0 :=
  box12446_11_gram6_run0_eq

private def box12446_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram6_run0 0 0 3 10 (-119660787807752) false).map Grid.toRows)
private def box12446_11_gram6_left : Option (Grid 12) := box12446_11_gram6_leftRows.map Grid.ofRows
private theorem box12446_11_gram6_left_eq : splitChild? row12446Orientation.signs box12446_11_gram6_run0 0 0 3 10 (-119660787807752) false = box12446_11_gram6_left := by decide +kernel

private def box12446_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram6_run0 0 0 3 10 (-119660787807752) true).map Grid.toRows)
private def box12446_11_gram6_right : Option (Grid 12) := box12446_11_gram6_rightRows.map Grid.ofRows
private theorem box12446_11_gram6_right_eq : splitChild? row12446Orientation.signs box12446_11_gram6_run0 0 0 3 10 (-119660787807752) true = box12446_11_gram6_right := by decide +kernel

private def box12446_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram6_left.bind (run row12446Orientation.signs 32 0x4320421042b632a6a2b1b2a12130b1a8a27632b563b476a3b1a3ba43a843b2a1b34032402130421084a9b1a832b563b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b043b062b2a13240421084a9b1a853a7a276b3a463a476a384a381a3ba43a843a5432130))).map Grid.toRows)
private def box12446_11_gram7_run0 : Option (Grid 12) := box12446_11_gram7_run0Rows.map Grid.ofRows
private theorem box12446_11_gram7_run0_eq : (box12446_11_gram6_left.bind (run row12446Orientation.signs 32 0x4320421042b632a6a2b1b2a12130b1a8a27632b563b476a3b1a3ba43a843b2a1b34032402130421084a9b1a832b563b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b043b062b2a13240421084a9b1a853a7a276b3a463a476a384a381a3ba43a843a5432130)) = box12446_11_gram7_run0 := by decide +kernel

private def box12446_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram7_run0.bind (run row12446Orientation.signs 21 0x4320421042b632a6a2b1b2a12130b1a8a27632b563b476a3b1a3ba43a843b2a1b34032402130421084a9))).map Grid.toRows)
private def box12446_11_gram7_run32 : Option (Grid 12) := box12446_11_gram7_run32Rows.map Grid.ofRows
private theorem box12446_11_gram7_run32_eq : (box12446_11_gram7_run0.bind (run row12446Orientation.signs 21 0x4320421042b632a6a2b1b2a12130b1a8a27632b563b476a3b1a3ba43a843b2a1b34032402130421084a9)) = box12446_11_gram7_run32 := by decide +kernel

private theorem box12446_11_gram7_run : box12446_11_gram6_left.bind (run row12446Orientation.signs 53 0x4320421042b632a6a2b1b2a12130b1a8a27632b563b476a3b1a3ba43a843b2a1b34032402130421084a9b1a832b563b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b043b062b2a13240421084a9b1a853a7a276b3a463a476a384a381a3ba43a843a5432130) = box12446_11_gram7_run32 :=
  run_from_eq row12446Orientation.signs 32 21 0x4320421042b632a6a2b1b2a12130b1a8a27632b563b476a3b1a3ba43a843b2a1b34032402130421084a9b1a832b563b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b043b062b2a13240421084a9b1a853a7a276b3a463a476a384a381a3ba43a843a5432130 box12446_11_gram7_run0_eq (box12446_11_gram7_run32_eq)

def box12446_11_gram7 : Tree 12 := .close 53 0x4320421042b632a6a2b1b2a12130b1a8a27632b563b476a3b1a3ba43a843b2a1b34032402130421084a9b1a832b563b4ba43a843b062b2a1b340213084a9b1a8a27676a3a843b043b062b2a13240421084a9b1a853a7a276b3a463a476a384a381a3ba43a843a5432130
private theorem box12446_11_gram7_checked : box12446_11_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box12446_11_gram7_run (by decide +kernel)

private def box12446_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram6_right.bind (run row12446Orientation.signs 17 0x32404210213032404210213032404210213032404210213032404210a27676a32130))).map Grid.toRows)
private def box12446_11_gram8_run0 : Option (Grid 12) := box12446_11_gram8_run0Rows.map Grid.ofRows
private theorem box12446_11_gram8_run0_eq : (box12446_11_gram6_right.bind (run row12446Orientation.signs 17 0x32404210213032404210213032404210213032404210213032404210a27676a32130)) = box12446_11_gram8_run0 := by decide +kernel

private theorem box12446_11_gram8_run : box12446_11_gram6_right.bind (run row12446Orientation.signs 17 0x32404210213032404210213032404210213032404210213032404210a27676a32130) = box12446_11_gram8_run0 :=
  box12446_11_gram8_run0_eq

private def box12446_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram8_run0 0 0 3 4 (35386662610579) false).map Grid.toRows)
private def box12446_11_gram8_left : Option (Grid 12) := box12446_11_gram8_leftRows.map Grid.ofRows
private theorem box12446_11_gram8_left_eq : splitChild? row12446Orientation.signs box12446_11_gram8_run0 0 0 3 4 (35386662610579) false = box12446_11_gram8_left := by decide +kernel

private def box12446_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram8_run0 0 0 3 4 (35386662610579) true).map Grid.toRows)
private def box12446_11_gram8_right : Option (Grid 12) := box12446_11_gram8_rightRows.map Grid.ofRows
private theorem box12446_11_gram8_right_eq : splitChild? row12446Orientation.signs box12446_11_gram8_run0 0 0 3 4 (35386662610579) true = box12446_11_gram8_right := by decide +kernel

private def box12446_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram8_left.bind (run row12446Orientation.signs 32 0xb394b384938484b3b983b943b352b4323240b39832b542634253b943b35263403240b39853a742b663b4b2534253b943a543b2436043b352b340b2403240b39853a74253b943a543b052b340b240324053a7b38484934253a543b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1438143b0435043403132402130))).map Grid.toRows)
private def box12446_11_gram9_run0 : Option (Grid 12) := box12446_11_gram9_run0Rows.map Grid.ofRows
private theorem box12446_11_gram9_run0_eq : (box12446_11_gram8_left.bind (run row12446Orientation.signs 32 0xb394b384938484b3b983b943b352b4323240b39832b542634253b943b35263403240b39853a742b663b4b2534253b943a543b2436043b352b340b2403240b39853a74253b943a543b052b340b240324053a7b38484934253a543b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1438143b0435043403132402130)) = box12446_11_gram9_run0 := by decide +kernel

private def box12446_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram9_run0.bind (run row12446Orientation.signs 32 0xb394b384938484b3b983b943b352b4323240b39832b542634253b943b35263403240b39853a742b663b4b2534253b943a543b2436043b352b340b2403240b39853a7))).map Grid.toRows)
private def box12446_11_gram9_run32 : Option (Grid 12) := box12446_11_gram9_run32Rows.map Grid.ofRows
private theorem box12446_11_gram9_run32_eq : (box12446_11_gram9_run0.bind (run row12446Orientation.signs 32 0xb394b384938484b3b983b943b352b4323240b39832b542634253b943b35263403240b39853a742b663b4b2534253b943a543b2436043b352b340b2403240b39853a7)) = box12446_11_gram9_run32 := by decide +kernel

private def box12446_11_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram9_run32.bind (run row12446Orientation.signs 1 0xb394))).map Grid.toRows)
private def box12446_11_gram9_run64 : Option (Grid 12) := box12446_11_gram9_run64Rows.map Grid.ofRows
private theorem box12446_11_gram9_run64_eq : (box12446_11_gram9_run32.bind (run row12446Orientation.signs 1 0xb394)) = box12446_11_gram9_run64 := by decide +kernel

private theorem box12446_11_gram9_run : box12446_11_gram8_left.bind (run row12446Orientation.signs 65 0xb394b384938484b3b983b943b352b4323240b39832b542634253b943b35263403240b39853a742b663b4b2534253b943a543b2436043b352b340b2403240b39853a74253b943a543b052b340b240324053a7b38484934253a543b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1438143b0435043403132402130) = box12446_11_gram9_run64 :=
  run_from_eq row12446Orientation.signs 32 33 0xb394b384938484b3b983b943b352b4323240b39832b542634253b943b35263403240b39853a742b663b4b2534253b943a543b2436043b352b340b2403240b39853a74253b943a543b052b340b240324053a7b38484934253a543b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1438143b0435043403132402130 box12446_11_gram9_run0_eq (run_from_eq row12446Orientation.signs 32 1 0xb394b384938484b3b983b943b352b4323240b39832b542634253b943b35263403240b39853a742b663b4b2534253b943a543b2436043b352b340b2403240b39853a7 box12446_11_gram9_run32_eq (box12446_11_gram9_run64_eq))

def box12446_11_gram9 : Tree 12 := .close 65 0xb394b384938484b3b983b943b352b4323240b39832b542634253b943b35263403240b39853a742b663b4b2534253b943a543b2436043b352b340b2403240b39853a74253b943a543b052b340b240324053a7b38484934253a543b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1438143b0435043403132402130
private theorem box12446_11_gram9_checked : box12446_11_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box12446_11_gram9_run (by decide +kernel)

private def box12446_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram8_right.bind (run row12446Orientation.signs 14 0x20644263645342536043653263403240421053a763a4a54360434031))).map Grid.toRows)
private def box12446_11_gram10_run0 : Option (Grid 12) := box12446_11_gram10_run0Rows.map Grid.ofRows
private theorem box12446_11_gram10_run0_eq : (box12446_11_gram8_right.bind (run row12446Orientation.signs 14 0x20644263645342536043653263403240421053a763a4a54360434031)) = box12446_11_gram10_run0 := by decide +kernel

private theorem box12446_11_gram10_run : box12446_11_gram8_right.bind (run row12446Orientation.signs 14 0x20644263645342536043653263403240421053a763a4a54360434031) = box12446_11_gram10_run0 :=
  box12446_11_gram10_run0_eq

def box12446_11_gram10 : Tree 12 := .close 14 0x20644263645342536043653263403240421053a763a4a54360434031
private theorem box12446_11_gram10_checked : box12446_11_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box12446_11_gram10_run (by decide +kernel)

def box12446_11_gram8 : Tree 12 := .split 17 0x32404210213032404210213032404210213032404210213032404210a27676a32130 3 4 (35386662610579) box12446_11_gram9 box12446_11_gram10
private theorem box12446_11_gram8_checked : box12446_11_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box12446_11_gram8_run box12446_11_gram8_left_eq box12446_11_gram8_right_eq box12446_11_gram9_checked box12446_11_gram10_checked

def box12446_11_gram6 : Tree 12 := .split 22 0x84a9a8433240421084a9a8432130324042102130324042102130324042102130324042102130b06460434031 3 10 (-119660787807752) box12446_11_gram7 box12446_11_gram8
private theorem box12446_11_gram6_checked : box12446_11_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_11_gram6_run box12446_11_gram6_left_eq box12446_11_gram6_right_eq box12446_11_gram7_checked box12446_11_gram8_checked

private def box12446_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram5_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_11_gram11_run0 : Option (Grid 12) := box12446_11_gram11_run0Rows.map Grid.ofRows
private theorem box12446_11_gram11_run0_eq : (box12446_11_gram5_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_11_gram11_run0 := by decide +kernel

private theorem box12446_11_gram11_run : box12446_11_gram5_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_11_gram11_run0 :=
  box12446_11_gram11_run0_eq

def box12446_11_gram11 : Tree 12 := .close 2 0x43204031
private theorem box12446_11_gram11_checked : box12446_11_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_11_gram11_run (by decide +kernel)

def box12446_11_gram5 : Tree 12 := .split 3 0x327070a3a031 3 4 (45277354816060) box12446_11_gram6 box12446_11_gram11
private theorem box12446_11_gram5_checked : box12446_11_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_11_gram5_run box12446_11_gram5_left_eq box12446_11_gram5_right_eq box12446_11_gram6_checked box12446_11_gram11_checked

def box12446_11_gram3 : Tree 12 := .split 3 0x213063a4a394 3 10 (-134149771580664) box12446_11_gram4 box12446_11_gram5
private theorem box12446_11_gram3_checked : box12446_11_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_11_gram3_run box12446_11_gram3_left_eq box12446_11_gram3_right_eq box12446_11_gram4_checked box12446_11_gram5_checked

private def box12446_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram2_right.bind (run row12446Orientation.signs 11 0x312021bab1a832b5b2a5a275b3a4ba43a843a5438143))).map Grid.toRows)
private def box12446_11_gram12_run0 : Option (Grid 12) := box12446_11_gram12_run0Rows.map Grid.ofRows
private theorem box12446_11_gram12_run0_eq : (box12446_11_gram2_right.bind (run row12446Orientation.signs 11 0x312021bab1a832b5b2a5a275b3a4ba43a843a5438143)) = box12446_11_gram12_run0 := by decide +kernel

private theorem box12446_11_gram12_run : box12446_11_gram2_right.bind (run row12446Orientation.signs 11 0x312021bab1a832b5b2a5a275b3a4ba43a843a5438143) = box12446_11_gram12_run0 :=
  box12446_11_gram12_run0_eq

def box12446_11_gram12 : Tree 12 := .close 11 0x312021bab1a832b5b2a5a275b3a4ba43a843a5438143
private theorem box12446_11_gram12_checked : box12446_11_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_11_gram12_run (by decide +kernel)

def box12446_11_gram2 : Tree 12 := .split 7 0x84a953a7b3a481a3a083a543a831 3 4 (65058739227022) box12446_11_gram3 box12446_11_gram12
private theorem box12446_11_gram2_checked : box12446_11_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_11_gram2_run box12446_11_gram2_left_eq box12446_11_gram2_right_eq box12446_11_gram3_checked box12446_11_gram12_checked

private def box12446_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7))).map Grid.toRows)
private def box12446_11_gram13_run0 : Option (Grid 12) := box12446_11_gram13_run0Rows.map Grid.ofRows
private theorem box12446_11_gram13_run0_eq : (box12446_11_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7)) = box12446_11_gram13_run0 := by decide +kernel

private theorem box12446_11_gram13_run : box12446_11_gram1_right.bind (run row12446Orientation.signs 2 0x213032a7) = box12446_11_gram13_run0 :=
  box12446_11_gram13_run0_eq

private def box12446_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram13_run0 0 0 3 4 (65058739227022) false).map Grid.toRows)
private def box12446_11_gram13_left : Option (Grid 12) := box12446_11_gram13_leftRows.map Grid.ofRows
private theorem box12446_11_gram13_left_eq : splitChild? row12446Orientation.signs box12446_11_gram13_run0 0 0 3 4 (65058739227022) false = box12446_11_gram13_left := by decide +kernel

private def box12446_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram13_run0 0 0 3 4 (65058739227022) true).map Grid.toRows)
private def box12446_11_gram13_right : Option (Grid 12) := box12446_11_gram13_rightRows.map Grid.ofRows
private theorem box12446_11_gram13_right_eq : splitChild? row12446Orientation.signs box12446_11_gram13_run0 0 0 3 4 (65058739227022) true = box12446_11_gram13_right := by decide +kernel

private theorem box12446_11_gram14_run : box12446_11_gram13_left.bind (run row12446Orientation.signs 0 0x0) = box12446_11_gram13_left :=
  run_from_zero row12446Orientation.signs 0 box12446_11_gram13_left

private def box12446_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram13_left 0 0 3 10 (-72371079617205) false).map Grid.toRows)
private def box12446_11_gram14_left : Option (Grid 12) := box12446_11_gram14_leftRows.map Grid.ofRows
private theorem box12446_11_gram14_left_eq : splitChild? row12446Orientation.signs box12446_11_gram13_left 0 0 3 10 (-72371079617205) false = box12446_11_gram14_left := by decide +kernel

private def box12446_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram13_left 0 0 3 10 (-72371079617205) true).map Grid.toRows)
private def box12446_11_gram14_right : Option (Grid 12) := box12446_11_gram14_rightRows.map Grid.ofRows
private theorem box12446_11_gram14_right_eq : splitChild? row12446Orientation.signs box12446_11_gram13_left 0 0 3 10 (-72371079617205) true = box12446_11_gram14_right := by decide +kernel

private def box12446_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram14_left.bind (run row12446Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12446_11_gram15_run0 : Option (Grid 12) := box12446_11_gram15_run0Rows.map Grid.ofRows
private theorem box12446_11_gram15_run0_eq : (box12446_11_gram14_left.bind (run row12446Orientation.signs 1 0xa083)) = box12446_11_gram15_run0 := by decide +kernel

private theorem box12446_11_gram15_run : box12446_11_gram14_left.bind (run row12446Orientation.signs 1 0xa083) = box12446_11_gram15_run0 :=
  box12446_11_gram15_run0_eq

private def box12446_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram15_run0 0 0 3 4 (45277354816060) false).map Grid.toRows)
private def box12446_11_gram15_left : Option (Grid 12) := box12446_11_gram15_leftRows.map Grid.ofRows
private theorem box12446_11_gram15_left_eq : splitChild? row12446Orientation.signs box12446_11_gram15_run0 0 0 3 4 (45277354816060) false = box12446_11_gram15_left := by decide +kernel

private def box12446_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram15_run0 0 0 3 4 (45277354816060) true).map Grid.toRows)
private def box12446_11_gram15_right : Option (Grid 12) := box12446_11_gram15_rightRows.map Grid.ofRows
private theorem box12446_11_gram15_right_eq : splitChild? row12446Orientation.signs box12446_11_gram15_run0 0 0 3 4 (45277354816060) true = box12446_11_gram15_right := by decide +kernel

private def box12446_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031))).map Grid.toRows)
private def box12446_11_gram16_run0 : Option (Grid 12) := box12446_11_gram16_run0Rows.map Grid.ofRows
private theorem box12446_11_gram16_run0_eq : (box12446_11_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031)) = box12446_11_gram16_run0 := by decide +kernel

private theorem box12446_11_gram16_run : box12446_11_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031) = box12446_11_gram16_run0 :=
  box12446_11_gram16_run0_eq

private def box12446_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram16_run0 0 0 3 10 (-88771441826022) false).map Grid.toRows)
private def box12446_11_gram16_left : Option (Grid 12) := box12446_11_gram16_leftRows.map Grid.ofRows
private theorem box12446_11_gram16_left_eq : splitChild? row12446Orientation.signs box12446_11_gram16_run0 0 0 3 10 (-88771441826022) false = box12446_11_gram16_left := by decide +kernel

private def box12446_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram16_run0 0 0 3 10 (-88771441826022) true).map Grid.toRows)
private def box12446_11_gram16_right : Option (Grid 12) := box12446_11_gram16_rightRows.map Grid.ofRows
private theorem box12446_11_gram16_right_eq : splitChild? row12446Orientation.signs box12446_11_gram16_run0 0 0 3 10 (-88771441826022) true = box12446_11_gram16_right := by decide +kernel

private def box12446_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram16_left.bind (run row12446Orientation.signs 10 0x42102130a27676a332a0a276b3a463a4a043a031))).map Grid.toRows)
private def box12446_11_gram17_run0 : Option (Grid 12) := box12446_11_gram17_run0Rows.map Grid.ofRows
private theorem box12446_11_gram17_run0_eq : (box12446_11_gram16_left.bind (run row12446Orientation.signs 10 0x42102130a27676a332a0a276b3a463a4a043a031)) = box12446_11_gram17_run0 := by decide +kernel

private theorem box12446_11_gram17_run : box12446_11_gram16_left.bind (run row12446Orientation.signs 10 0x42102130a27676a332a0a276b3a463a4a043a031) = box12446_11_gram17_run0 :=
  box12446_11_gram17_run0_eq

private def box12446_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram17_run0 0 0 3 4 (35386662610579) false).map Grid.toRows)
private def box12446_11_gram17_left : Option (Grid 12) := box12446_11_gram17_leftRows.map Grid.ofRows
private theorem box12446_11_gram17_left_eq : splitChild? row12446Orientation.signs box12446_11_gram17_run0 0 0 3 4 (35386662610579) false = box12446_11_gram17_left := by decide +kernel

private def box12446_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram17_run0 0 0 3 4 (35386662610579) true).map Grid.toRows)
private def box12446_11_gram17_right : Option (Grid 12) := box12446_11_gram17_rightRows.map Grid.ofRows
private theorem box12446_11_gram17_right_eq : splitChild? row12446Orientation.signs box12446_11_gram17_run0 0 0 3 4 (35386662610579) true = box12446_11_gram17_right := by decide +kernel

private def box12446_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram17_left.bind (run row12446Orientation.signs 32 0xb483b340b430b398b943b043b062b340b2404210b39860b4b943b043b062b24021304210b384b0848493b0436043b062b2a132402130421093a463a4b064ba43b143a143604340313240))).map Grid.toRows)
private def box12446_11_gram18_run0 : Option (Grid 12) := box12446_11_gram18_run0Rows.map Grid.ofRows
private theorem box12446_11_gram18_run0_eq : (box12446_11_gram17_left.bind (run row12446Orientation.signs 32 0xb483b340b430b398b943b043b062b340b2404210b39860b4b943b043b062b24021304210b384b0848493b0436043b062b2a132402130421093a463a4b064ba43b143a143604340313240)) = box12446_11_gram18_run0 := by decide +kernel

private def box12446_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram18_run0.bind (run row12446Orientation.signs 5 0xb483b340b430b398b943))).map Grid.toRows)
private def box12446_11_gram18_run32 : Option (Grid 12) := box12446_11_gram18_run32Rows.map Grid.ofRows
private theorem box12446_11_gram18_run32_eq : (box12446_11_gram18_run0.bind (run row12446Orientation.signs 5 0xb483b340b430b398b943)) = box12446_11_gram18_run32 := by decide +kernel

private theorem box12446_11_gram18_run : box12446_11_gram17_left.bind (run row12446Orientation.signs 37 0xb483b340b430b398b943b043b062b340b2404210b39860b4b943b043b062b24021304210b384b0848493b0436043b062b2a132402130421093a463a4b064ba43b143a143604340313240) = box12446_11_gram18_run32 :=
  run_from_eq row12446Orientation.signs 32 5 0xb483b340b430b398b943b043b062b340b2404210b39860b4b943b043b062b24021304210b384b0848493b0436043b062b2a132402130421093a463a4b064ba43b143a143604340313240 box12446_11_gram18_run0_eq (box12446_11_gram18_run32_eq)

def box12446_11_gram18 : Tree 12 := .close 37 0xb483b340b430b398b943b043b062b340b2404210b39860b4b943b043b062b24021304210b384b0848493b0436043b062b2a132402130421093a463a4b064ba43b143a143604340313240
private theorem box12446_11_gram18_checked : box12446_11_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box12446_11_gram18_run (by decide +kernel)

private def box12446_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram17_right.bind (run row12446Orientation.signs 12 0x32a663a4a36263403240a230421063b463a4a04360434031))).map Grid.toRows)
private def box12446_11_gram19_run0 : Option (Grid 12) := box12446_11_gram19_run0Rows.map Grid.ofRows
private theorem box12446_11_gram19_run0_eq : (box12446_11_gram17_right.bind (run row12446Orientation.signs 12 0x32a663a4a36263403240a230421063b463a4a04360434031)) = box12446_11_gram19_run0 := by decide +kernel

private theorem box12446_11_gram19_run : box12446_11_gram17_right.bind (run row12446Orientation.signs 12 0x32a663a4a36263403240a230421063b463a4a04360434031) = box12446_11_gram19_run0 :=
  box12446_11_gram19_run0_eq

def box12446_11_gram19 : Tree 12 := .close 12 0x32a663a4a36263403240a230421063b463a4a04360434031
private theorem box12446_11_gram19_checked : box12446_11_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box12446_11_gram19_run (by decide +kernel)

def box12446_11_gram17 : Tree 12 := .split 10 0x42102130a27676a332a0a276b3a463a4a043a031 3 4 (35386662610579) box12446_11_gram18 box12446_11_gram19
private theorem box12446_11_gram17_checked : box12446_11_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box12446_11_gram17_run box12446_11_gram17_left_eq box12446_11_gram17_right_eq box12446_11_gram18_checked box12446_11_gram19_checked

private def box12446_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram16_right.bind (run row12446Orientation.signs 32 0x21a3a273a0737032607121306120321021a3a2732130321021a3a273703276a121306120321021a3a2732130321021a3a273321021a3a273604376a2a2302130321071a321a370a3a03132a7a276a1949143a230213032a793a4a031))).map Grid.toRows)
private def box12446_11_gram20_run0 : Option (Grid 12) := box12446_11_gram20_run0Rows.map Grid.ofRows
private theorem box12446_11_gram20_run0_eq : (box12446_11_gram16_right.bind (run row12446Orientation.signs 32 0x21a3a273a0737032607121306120321021a3a2732130321021a3a273703276a121306120321021a3a2732130321021a3a273321021a3a273604376a2a2302130321071a321a370a3a03132a7a276a1949143a230213032a793a4a031)) = box12446_11_gram20_run0 := by decide +kernel

private def box12446_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram20_run0.bind (run row12446Orientation.signs 14 0x21a3a273a0737032607121306120321021a3a2732130321021a3a273))).map Grid.toRows)
private def box12446_11_gram20_run32 : Option (Grid 12) := box12446_11_gram20_run32Rows.map Grid.ofRows
private theorem box12446_11_gram20_run32_eq : (box12446_11_gram20_run0.bind (run row12446Orientation.signs 14 0x21a3a273a0737032607121306120321021a3a2732130321021a3a273)) = box12446_11_gram20_run32 := by decide +kernel

private theorem box12446_11_gram20_run : box12446_11_gram16_right.bind (run row12446Orientation.signs 46 0x21a3a273a0737032607121306120321021a3a2732130321021a3a273703276a121306120321021a3a2732130321021a3a273321021a3a273604376a2a2302130321071a321a370a3a03132a7a276a1949143a230213032a793a4a031) = box12446_11_gram20_run32 :=
  run_from_eq row12446Orientation.signs 32 14 0x21a3a273a0737032607121306120321021a3a2732130321021a3a273703276a121306120321021a3a2732130321021a3a273321021a3a273604376a2a2302130321071a321a370a3a03132a7a276a1949143a230213032a793a4a031 box12446_11_gram20_run0_eq (box12446_11_gram20_run32_eq)

private def box12446_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram20_run32 0 0 3 4 (35386662610579) false).map Grid.toRows)
private def box12446_11_gram20_left : Option (Grid 12) := box12446_11_gram20_leftRows.map Grid.ofRows
private theorem box12446_11_gram20_left_eq : splitChild? row12446Orientation.signs box12446_11_gram20_run32 0 0 3 4 (35386662610579) false = box12446_11_gram20_left := by decide +kernel

private def box12446_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_11_gram20_run32 0 0 3 4 (35386662610579) true).map Grid.toRows)
private def box12446_11_gram20_right : Option (Grid 12) := box12446_11_gram20_rightRows.map Grid.ofRows
private theorem box12446_11_gram20_right_eq : splitChild? row12446Orientation.signs box12446_11_gram20_run32 0 0 3 4 (35386662610579) true = box12446_11_gram20_right := by decide +kernel

private def box12446_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram20_left.bind (run row12446Orientation.signs 29 0xa261a23121306120321032a663b4a194b38421a3849391436043a26163a021306120321093a463a421a3a273a143a0436043403163a021303210))).map Grid.toRows)
private def box12446_11_gram21_run0 : Option (Grid 12) := box12446_11_gram21_run0Rows.map Grid.ofRows
private theorem box12446_11_gram21_run0_eq : (box12446_11_gram20_left.bind (run row12446Orientation.signs 29 0xa261a23121306120321032a663b4a194b38421a3849391436043a26163a021306120321093a463a421a3a273a143a0436043403163a021303210)) = box12446_11_gram21_run0 := by decide +kernel

private theorem box12446_11_gram21_run : box12446_11_gram20_left.bind (run row12446Orientation.signs 29 0xa261a23121306120321032a663b4a194b38421a3849391436043a26163a021306120321093a463a421a3a273a143a0436043403163a021303210) = box12446_11_gram21_run0 :=
  box12446_11_gram21_run0_eq

def box12446_11_gram21 : Tree 12 := .close 29 0xa261a23121306120321032a663b4a194b38421a3849391436043a26163a021306120321093a463a421a3a273a143a0436043403163a021303210
private theorem box12446_11_gram21_checked : box12446_11_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box12446_11_gram21_run (by decide +kernel)

private def box12446_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram20_right.bind (run row12446Orientation.signs 7 0x64326340324042106043403163a0))).map Grid.toRows)
private def box12446_11_gram22_run0 : Option (Grid 12) := box12446_11_gram22_run0Rows.map Grid.ofRows
private theorem box12446_11_gram22_run0_eq : (box12446_11_gram20_right.bind (run row12446Orientation.signs 7 0x64326340324042106043403163a0)) = box12446_11_gram22_run0 := by decide +kernel

private theorem box12446_11_gram22_run : box12446_11_gram20_right.bind (run row12446Orientation.signs 7 0x64326340324042106043403163a0) = box12446_11_gram22_run0 :=
  box12446_11_gram22_run0_eq

def box12446_11_gram22 : Tree 12 := .close 7 0x64326340324042106043403163a0
private theorem box12446_11_gram22_checked : box12446_11_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box12446_11_gram22_run (by decide +kernel)

def box12446_11_gram20 : Tree 12 := .split 46 0x21a3a273a0737032607121306120321021a3a2732130321021a3a273703276a121306120321021a3a2732130321021a3a273321021a3a273604376a2a2302130321071a321a370a3a03132a7a276a1949143a230213032a793a4a031 3 4 (35386662610579) box12446_11_gram21 box12446_11_gram22
private theorem box12446_11_gram20_checked : box12446_11_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box12446_11_gram20_run box12446_11_gram20_left_eq box12446_11_gram20_right_eq box12446_11_gram21_checked box12446_11_gram22_checked

def box12446_11_gram16 : Tree 12 := .split 2 0x63a44031 3 10 (-88771441826022) box12446_11_gram17 box12446_11_gram20
private theorem box12446_11_gram16_checked : box12446_11_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_11_gram16_run box12446_11_gram16_left_eq box12446_11_gram16_right_eq box12446_11_gram17_checked box12446_11_gram20_checked

private def box12446_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram15_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_11_gram23_run0 : Option (Grid 12) := box12446_11_gram23_run0Rows.map Grid.ofRows
private theorem box12446_11_gram23_run0_eq : (box12446_11_gram15_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_11_gram23_run0 := by decide +kernel

private theorem box12446_11_gram23_run : box12446_11_gram15_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_11_gram23_run0 :=
  box12446_11_gram23_run0_eq

def box12446_11_gram23 : Tree 12 := .close 2 0x43204031
private theorem box12446_11_gram23_checked : box12446_11_gram23.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_11_gram23_run (by decide +kernel)

def box12446_11_gram15 : Tree 12 := .split 1 0xa083 3 4 (45277354816060) box12446_11_gram16 box12446_11_gram23
private theorem box12446_11_gram15_checked : box12446_11_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box12446_11_gram15_run box12446_11_gram15_left_eq box12446_11_gram15_right_eq box12446_11_gram16_checked box12446_11_gram23_checked

private def box12446_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram14_right.bind (run row12446Orientation.signs 21 0xa632a231632163a021306120321063a421a3a273a073a37260727032a2312130321021a370a3a273a031))).map Grid.toRows)
private def box12446_11_gram24_run0 : Option (Grid 12) := box12446_11_gram24_run0Rows.map Grid.ofRows
private theorem box12446_11_gram24_run0_eq : (box12446_11_gram14_right.bind (run row12446Orientation.signs 21 0xa632a231632163a021306120321063a421a3a273a073a37260727032a2312130321021a370a3a273a031)) = box12446_11_gram24_run0 := by decide +kernel

private theorem box12446_11_gram24_run : box12446_11_gram14_right.bind (run row12446Orientation.signs 21 0xa632a231632163a021306120321063a421a3a273a073a37260727032a2312130321021a370a3a273a031) = box12446_11_gram24_run0 :=
  box12446_11_gram24_run0_eq

def box12446_11_gram24 : Tree 12 := .close 21 0xa632a231632163a021306120321063a421a3a273a073a37260727032a2312130321021a370a3a273a031
private theorem box12446_11_gram24_checked : box12446_11_gram24.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box12446_11_gram24_run (by decide +kernel)

def box12446_11_gram14 : Tree 12 := .split 0 0x0 3 10 (-72371079617205) box12446_11_gram15 box12446_11_gram24
private theorem box12446_11_gram14_checked : box12446_11_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box12446_11_gram14_run box12446_11_gram14_left_eq box12446_11_gram14_right_eq box12446_11_gram15_checked box12446_11_gram24_checked

private def box12446_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram13_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_11_gram25_run0 : Option (Grid 12) := box12446_11_gram25_run0Rows.map Grid.ofRows
private theorem box12446_11_gram25_run0_eq : (box12446_11_gram13_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_11_gram25_run0 := by decide +kernel

private theorem box12446_11_gram25_run : box12446_11_gram13_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_11_gram25_run0 :=
  box12446_11_gram25_run0_eq

def box12446_11_gram25 : Tree 12 := .close 2 0x43204031
private theorem box12446_11_gram25_checked : box12446_11_gram25.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box12446_11_gram25_run (by decide +kernel)

def box12446_11_gram13 : Tree 12 := .split 2 0x213032a7 3 4 (65058739227022) box12446_11_gram14 box12446_11_gram25
private theorem box12446_11_gram13_checked : box12446_11_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_11_gram13_run box12446_11_gram13_left_eq box12446_11_gram13_right_eq box12446_11_gram14_checked box12446_11_gram25_checked

def box12446_11_gram1 : Tree 12 := .split 0 0x0 3 10 (-105171804034839) box12446_11_gram2 box12446_11_gram13
private theorem box12446_11_gram1_checked : box12446_11_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_11_gram1_run box12446_11_gram1_left_eq box12446_11_gram1_right_eq box12446_11_gram2_checked box12446_11_gram13_checked

private def box12446_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_11_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_11_gram26_run0 : Option (Grid 12) := box12446_11_gram26_run0Rows.map Grid.ofRows
private theorem box12446_11_gram26_run0_eq : (box12446_11_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_11_gram26_run0 := by decide +kernel

private theorem box12446_11_gram26_run : box12446_11_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_11_gram26_run0 :=
  box12446_11_gram26_run0_eq

def box12446_11_gram26 : Tree 12 := .close 1 0x3041
private theorem box12446_11_gram26_checked : box12446_11_gram26.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_11_gram26_run (by decide +kernel)

def box12446_11_gram0 : Tree 12 := .split 8 0xa3b463b4b1a461a4a564b2644253a072 3 4 (104621508048946) box12446_11_gram1 box12446_11_gram26
private theorem box12446_11_gram0_checked : box12446_11_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_11_start = true :=
  Tree.checkToFrom_split_eq box12446_11_gram0_run box12446_11_gram0_left_eq box12446_11_gram0_right_eq box12446_11_gram1_checked box12446_11_gram26_checked

def box12446_11 : CoherenceTree 12 := .box box12446_11_gram0

theorem box12446_11_checked : box12446_11.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12446_11_gram0)
    box12446_11_start_eq box12446_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
