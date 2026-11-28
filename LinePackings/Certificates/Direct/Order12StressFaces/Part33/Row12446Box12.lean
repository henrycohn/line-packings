module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12446_12_start : Option (Grid 12) := box12446_12_startRows.map Grid.ofRows
private theorem box12446_12_start_eq : (some (angleStart row12446Pattern row12446Cuts (208221114021707, 208590549928640))) = box12446_12_start := by decide +kernel

private def box12446_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_start.bind (run row12446Orientation.signs 10 0x2130a3b463b4b1a461a4b2644253a372a0723270))).map Grid.toRows)
private def box12446_12_gram0_run0 : Option (Grid 12) := box12446_12_gram0_run0Rows.map Grid.ofRows
private theorem box12446_12_gram0_run0_eq : (box12446_12_start.bind (run row12446Orientation.signs 10 0x2130a3b463b4b1a461a4b2644253a372a0723270)) = box12446_12_gram0_run0 := by decide +kernel

private theorem box12446_12_gram0_run : box12446_12_start.bind (run row12446Orientation.signs 10 0x2130a3b463b4b1a461a4b2644253a372a0723270) = box12446_12_gram0_run0 :=
  box12446_12_gram0_run0_eq

private def box12446_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram0_run0 0 0 3 4 (104702738867982) false).map Grid.toRows)
private def box12446_12_gram0_left : Option (Grid 12) := box12446_12_gram0_leftRows.map Grid.ofRows
private theorem box12446_12_gram0_left_eq : splitChild? row12446Orientation.signs box12446_12_gram0_run0 0 0 3 4 (104702738867982) false = box12446_12_gram0_left := by decide +kernel

private def box12446_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram0_run0 0 0 3 4 (104702738867982) true).map Grid.toRows)
private def box12446_12_gram0_right : Option (Grid 12) := box12446_12_gram0_rightRows.map Grid.ofRows
private theorem box12446_12_gram0_right_eq : splitChild? row12446Orientation.signs box12446_12_gram0_run0 0 0 3 4 (104702738867982) true = box12446_12_gram0_right := by decide +kernel

private theorem box12446_12_gram1_run : box12446_12_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_12_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_12_gram0_left

private def box12446_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram0_left 0 0 3 10 (-105271805805849) false).map Grid.toRows)
private def box12446_12_gram1_left : Option (Grid 12) := box12446_12_gram1_leftRows.map Grid.ofRows
private theorem box12446_12_gram1_left_eq : splitChild? row12446Orientation.signs box12446_12_gram0_left 0 0 3 10 (-105271805805849) false = box12446_12_gram1_left := by decide +kernel

private def box12446_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram0_left 0 0 3 10 (-105271805805849) true).map Grid.toRows)
private def box12446_12_gram1_right : Option (Grid 12) := box12446_12_gram1_rightRows.map Grid.ofRows
private theorem box12446_12_gram1_right_eq : splitChild? row12446Orientation.signs box12446_12_gram0_left 0 0 3 10 (-105271805805849) true = box12446_12_gram1_right := by decide +kernel

private def box12446_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram1_left.bind (run row12446Orientation.signs 7 0x84a9a85353a7b3a481a3a083a543))).map Grid.toRows)
private def box12446_12_gram2_run0 : Option (Grid 12) := box12446_12_gram2_run0Rows.map Grid.ofRows
private theorem box12446_12_gram2_run0_eq : (box12446_12_gram1_left.bind (run row12446Orientation.signs 7 0x84a9a85353a7b3a481a3a083a543)) = box12446_12_gram2_run0 := by decide +kernel

private theorem box12446_12_gram2_run : box12446_12_gram1_left.bind (run row12446Orientation.signs 7 0x84a9a85353a7b3a481a3a083a543) = box12446_12_gram2_run0 :=
  box12446_12_gram2_run0_eq

private def box12446_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram2_run0 0 0 3 4 (65645450176220) false).map Grid.toRows)
private def box12446_12_gram2_left : Option (Grid 12) := box12446_12_gram2_leftRows.map Grid.ofRows
private theorem box12446_12_gram2_left_eq : splitChild? row12446Orientation.signs box12446_12_gram2_run0 0 0 3 4 (65645450176220) false = box12446_12_gram2_left := by decide +kernel

private def box12446_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram2_run0 0 0 3 4 (65645450176220) true).map Grid.toRows)
private def box12446_12_gram2_right : Option (Grid 12) := box12446_12_gram2_rightRows.map Grid.ofRows
private theorem box12446_12_gram2_right_eq : splitChild? row12446Orientation.signs box12446_12_gram2_run0 0 0 3 4 (65645450176220) true = box12446_12_gram2_right := by decide +kernel

private def box12446_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram2_left.bind (run row12446Orientation.signs 1 0x63a4))).map Grid.toRows)
private def box12446_12_gram3_run0 : Option (Grid 12) := box12446_12_gram3_run0Rows.map Grid.ofRows
private theorem box12446_12_gram3_run0_eq : (box12446_12_gram2_left.bind (run row12446Orientation.signs 1 0x63a4)) = box12446_12_gram3_run0 := by decide +kernel

private theorem box12446_12_gram3_run : box12446_12_gram2_left.bind (run row12446Orientation.signs 1 0x63a4) = box12446_12_gram3_run0 :=
  box12446_12_gram3_run0_eq

private def box12446_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram3_run0 0 0 3 10 (-133430585991102) false).map Grid.toRows)
private def box12446_12_gram3_left : Option (Grid 12) := box12446_12_gram3_leftRows.map Grid.ofRows
private theorem box12446_12_gram3_left_eq : splitChild? row12446Orientation.signs box12446_12_gram3_run0 0 0 3 10 (-133430585991102) false = box12446_12_gram3_left := by decide +kernel

private def box12446_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram3_run0 0 0 3 10 (-133430585991102) true).map Grid.toRows)
private def box12446_12_gram3_right : Option (Grid 12) := box12446_12_gram3_rightRows.map Grid.ofRows
private theorem box12446_12_gram3_right_eq : splitChild? row12446Orientation.signs box12446_12_gram3_run0 0 0 3 10 (-133430585991102) true = box12446_12_gram3_right := by decide +kernel

private def box12446_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram3_left.bind (run row12446Orientation.signs 17 0xa052a2b1b2a12130321021bab1a8a27632b5b2a5b3a4a89476a384a381a3ba43a543))).map Grid.toRows)
private def box12446_12_gram4_run0 : Option (Grid 12) := box12446_12_gram4_run0Rows.map Grid.ofRows
private theorem box12446_12_gram4_run0_eq : (box12446_12_gram3_left.bind (run row12446Orientation.signs 17 0xa052a2b1b2a12130321021bab1a8a27632b5b2a5b3a4a89476a384a381a3ba43a543)) = box12446_12_gram4_run0 := by decide +kernel

private theorem box12446_12_gram4_run : box12446_12_gram3_left.bind (run row12446Orientation.signs 17 0xa052a2b1b2a12130321021bab1a8a27632b5b2a5b3a4a89476a384a381a3ba43a543) = box12446_12_gram4_run0 :=
  box12446_12_gram4_run0_eq

def box12446_12_gram4 : Tree 12 := .close 17 0xa052a2b1b2a12130321021bab1a8a27632b5b2a5b3a4a89476a384a381a3ba43a543
private theorem box12446_12_gram4_checked : box12446_12_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_12_gram4_run (by decide +kernel)

private def box12446_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram3_right.bind (run row12446Orientation.signs 4 0x2130327070a3a031))).map Grid.toRows)
private def box12446_12_gram5_run0 : Option (Grid 12) := box12446_12_gram5_run0Rows.map Grid.ofRows
private theorem box12446_12_gram5_run0_eq : (box12446_12_gram3_right.bind (run row12446Orientation.signs 4 0x2130327070a3a031)) = box12446_12_gram5_run0 := by decide +kernel

private theorem box12446_12_gram5_run : box12446_12_gram3_right.bind (run row12446Orientation.signs 4 0x2130327070a3a031) = box12446_12_gram5_run0 :=
  box12446_12_gram5_run0_eq

private def box12446_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram5_run0 0 0 3 4 (46116805830339) false).map Grid.toRows)
private def box12446_12_gram5_left : Option (Grid 12) := box12446_12_gram5_leftRows.map Grid.ofRows
private theorem box12446_12_gram5_left_eq : splitChild? row12446Orientation.signs box12446_12_gram5_run0 0 0 3 4 (46116805830339) false = box12446_12_gram5_left := by decide +kernel

private def box12446_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram5_run0 0 0 3 4 (46116805830339) true).map Grid.toRows)
private def box12446_12_gram5_right : Option (Grid 12) := box12446_12_gram5_rightRows.map Grid.ofRows
private theorem box12446_12_gram5_right_eq : splitChild? row12446Orientation.signs box12446_12_gram5_run0 0 0 3 4 (46116805830339) true = box12446_12_gram5_right := by decide +kernel

private def box12446_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram5_left.bind (run row12446Orientation.signs 20 0x32404210213032404210213032404210213032404210213032404210213032404210b06460434031))).map Grid.toRows)
private def box12446_12_gram6_run0 : Option (Grid 12) := box12446_12_gram6_run0Rows.map Grid.ofRows
private theorem box12446_12_gram6_run0_eq : (box12446_12_gram5_left.bind (run row12446Orientation.signs 20 0x32404210213032404210213032404210213032404210213032404210213032404210b06460434031)) = box12446_12_gram6_run0 := by decide +kernel

private theorem box12446_12_gram6_run : box12446_12_gram5_left.bind (run row12446Orientation.signs 20 0x32404210213032404210213032404210213032404210213032404210213032404210b06460434031) = box12446_12_gram6_run0 :=
  box12446_12_gram6_run0_eq

private def box12446_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram6_run0 0 0 3 10 (-119351195898476) false).map Grid.toRows)
private def box12446_12_gram6_left : Option (Grid 12) := box12446_12_gram6_leftRows.map Grid.ofRows
private theorem box12446_12_gram6_left_eq : splitChild? row12446Orientation.signs box12446_12_gram6_run0 0 0 3 10 (-119351195898476) false = box12446_12_gram6_left := by decide +kernel

private def box12446_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram6_run0 0 0 3 10 (-119351195898476) true).map Grid.toRows)
private def box12446_12_gram6_right : Option (Grid 12) := box12446_12_gram6_rightRows.map Grid.ofRows
private theorem box12446_12_gram6_right_eq : splitChild? row12446Orientation.signs box12446_12_gram6_run0 0 0 3 10 (-119351195898476) true = box12446_12_gram6_right := by decide +kernel

private def box12446_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram6_left.bind (run row12446Orientation.signs 32 0x32a663b4b352a2b1b2a132412130b1a832b5ba43a843b2a1b3403240213032b54253b062b2a13240421084a9b1a853a7a276b3a463a4a89476a384a381a3ba43a5432130))).map Grid.toRows)
private def box12446_12_gram7_run0 : Option (Grid 12) := box12446_12_gram7_run0Rows.map Grid.ofRows
private theorem box12446_12_gram7_run0_eq : (box12446_12_gram6_left.bind (run row12446Orientation.signs 32 0x32a663b4b352a2b1b2a132412130b1a832b5ba43a843b2a1b3403240213032b54253b062b2a13240421084a9b1a853a7a276b3a463a4a89476a384a381a3ba43a5432130)) = box12446_12_gram7_run0 := by decide +kernel

private def box12446_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram7_run0.bind (run row12446Orientation.signs 2 0x32a663b4))).map Grid.toRows)
private def box12446_12_gram7_run32 : Option (Grid 12) := box12446_12_gram7_run32Rows.map Grid.ofRows
private theorem box12446_12_gram7_run32_eq : (box12446_12_gram7_run0.bind (run row12446Orientation.signs 2 0x32a663b4)) = box12446_12_gram7_run32 := by decide +kernel

private theorem box12446_12_gram7_run : box12446_12_gram6_left.bind (run row12446Orientation.signs 34 0x32a663b4b352a2b1b2a132412130b1a832b5ba43a843b2a1b3403240213032b54253b062b2a13240421084a9b1a853a7a276b3a463a4a89476a384a381a3ba43a5432130) = box12446_12_gram7_run32 :=
  run_from_eq row12446Orientation.signs 32 2 0x32a663b4b352a2b1b2a132412130b1a832b5ba43a843b2a1b3403240213032b54253b062b2a13240421084a9b1a853a7a276b3a463a4a89476a384a381a3ba43a5432130 box12446_12_gram7_run0_eq (box12446_12_gram7_run32_eq)

def box12446_12_gram7 : Tree 12 := .close 34 0x32a663b4b352a2b1b2a132412130b1a832b5ba43a843b2a1b3403240213032b54253b062b2a13240421084a9b1a853a7a276b3a463a4a89476a384a381a3ba43a5432130
private theorem box12446_12_gram7_checked : box12446_12_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box12446_12_gram7_run (by decide +kernel)

private def box12446_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram6_right.bind (run row12446Orientation.signs 20 0x32404210213032404210213032404210213032404210213032404210213032404210a27676a32130))).map Grid.toRows)
private def box12446_12_gram8_run0 : Option (Grid 12) := box12446_12_gram8_run0Rows.map Grid.ofRows
private theorem box12446_12_gram8_run0_eq : (box12446_12_gram6_right.bind (run row12446Orientation.signs 20 0x32404210213032404210213032404210213032404210213032404210213032404210a27676a32130)) = box12446_12_gram8_run0 := by decide +kernel

private theorem box12446_12_gram8_run : box12446_12_gram6_right.bind (run row12446Orientation.signs 20 0x32404210213032404210213032404210213032404210213032404210213032404210a27676a32130) = box12446_12_gram8_run0 :=
  box12446_12_gram8_run0_eq

private def box12446_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram8_run0 0 0 3 4 (36352483657398) false).map Grid.toRows)
private def box12446_12_gram8_left : Option (Grid 12) := box12446_12_gram8_leftRows.map Grid.ofRows
private theorem box12446_12_gram8_left_eq : splitChild? row12446Orientation.signs box12446_12_gram8_run0 0 0 3 4 (36352483657398) false = box12446_12_gram8_left := by decide +kernel

private def box12446_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram8_run0 0 0 3 4 (36352483657398) true).map Grid.toRows)
private def box12446_12_gram8_right : Option (Grid 12) := box12446_12_gram8_rightRows.map Grid.ofRows
private theorem box12446_12_gram8_right_eq : splitChild? row12446Orientation.signs box12446_12_gram8_run0 0 0 3 4 (36352483657398) true = box12446_12_gram8_right := by decide +kernel

private def box12446_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram8_left.bind (run row12446Orientation.signs 32 0xb25442b3b493b9834253b943b24343b2b352b432321021ba93b8b1a8b39853a781b3b183a26342634253ba43b943a843a543b243b1a2b35284b03240213021bab1a8b39853a7b26563b4a26342634253ba43b943a543b043b352b042653263403240b39853a763b44253b943a543b352b2403240b39853a74253b943a543b340324053a7a19484934253a543654391436043b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1438143b0435043403132402130))).map Grid.toRows)
private def box12446_12_gram9_run0 : Option (Grid 12) := box12446_12_gram9_run0Rows.map Grid.ofRows
private theorem box12446_12_gram9_run0_eq : (box12446_12_gram8_left.bind (run row12446Orientation.signs 32 0xb25442b3b493b9834253b943b24343b2b352b432321021ba93b8b1a8b39853a781b3b183a26342634253ba43b943a843a543b243b1a2b35284b03240213021bab1a8b39853a7b26563b4a26342634253ba43b943a543b043b352b042653263403240b39853a763b44253b943a543b352b2403240b39853a74253b943a543b340324053a7a19484934253a543654391436043b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1438143b0435043403132402130)) = box12446_12_gram9_run0 := by decide +kernel

private def box12446_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram9_run0.bind (run row12446Orientation.signs 32 0xb25442b3b493b9834253b943b24343b2b352b432321021ba93b8b1a8b39853a781b3b183a26342634253ba43b943a843a543b243b1a2b35284b03240213021bab1a8b39853a7b26563b4a26342634253ba43b943a543b043b352b042653263403240b39853a763b44253b943a543b352b2403240b39853a74253))).map Grid.toRows)
private def box12446_12_gram9_run32 : Option (Grid 12) := box12446_12_gram9_run32Rows.map Grid.ofRows
private theorem box12446_12_gram9_run32_eq : (box12446_12_gram9_run0.bind (run row12446Orientation.signs 32 0xb25442b3b493b9834253b943b24343b2b352b432321021ba93b8b1a8b39853a781b3b183a26342634253ba43b943a843a543b243b1a2b35284b03240213021bab1a8b39853a7b26563b4a26342634253ba43b943a543b043b352b042653263403240b39853a763b44253b943a543b352b2403240b39853a74253)) = box12446_12_gram9_run32 := by decide +kernel

private def box12446_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram9_run32.bind (run row12446Orientation.signs 29 0xb25442b3b493b9834253b943b24343b2b352b432321021ba93b8b1a8b39853a781b3b183a26342634253ba43b943a843a543b243b1a2b35284b0))).map Grid.toRows)
private def box12446_12_gram9_run64 : Option (Grid 12) := box12446_12_gram9_run64Rows.map Grid.ofRows
private theorem box12446_12_gram9_run64_eq : (box12446_12_gram9_run32.bind (run row12446Orientation.signs 29 0xb25442b3b493b9834253b943b24343b2b352b432321021ba93b8b1a8b39853a781b3b183a26342634253ba43b943a843a543b243b1a2b35284b0)) = box12446_12_gram9_run64 := by decide +kernel

private theorem box12446_12_gram9_run : box12446_12_gram8_left.bind (run row12446Orientation.signs 93 0xb25442b3b493b9834253b943b24343b2b352b432321021ba93b8b1a8b39853a781b3b183a26342634253ba43b943a843a543b243b1a2b35284b03240213021bab1a8b39853a7b26563b4a26342634253ba43b943a543b043b352b042653263403240b39853a763b44253b943a543b352b2403240b39853a74253b943a543b340324053a7a19484934253a543654391436043b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1438143b0435043403132402130) = box12446_12_gram9_run64 :=
  run_from_eq row12446Orientation.signs 32 61 0xb25442b3b493b9834253b943b24343b2b352b432321021ba93b8b1a8b39853a781b3b183a26342634253ba43b943a843a543b243b1a2b35284b03240213021bab1a8b39853a7b26563b4a26342634253ba43b943a543b043b352b042653263403240b39853a763b44253b943a543b352b2403240b39853a74253b943a543b340324053a7a19484934253a543654391436043b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1438143b0435043403132402130 box12446_12_gram9_run0_eq (run_from_eq row12446Orientation.signs 32 29 0xb25442b3b493b9834253b943b24343b2b352b432321021ba93b8b1a8b39853a781b3b183a26342634253ba43b943a843a543b243b1a2b35284b03240213021bab1a8b39853a7b26563b4a26342634253ba43b943a543b043b352b042653263403240b39853a763b44253b943a543b352b2403240b39853a74253 box12446_12_gram9_run32_eq (box12446_12_gram9_run64_eq))

def box12446_12_gram9 : Tree 12 := .close 93 0xb25442b3b493b9834253b943b24343b2b352b432321021ba93b8b1a8b39853a781b3b183a26342634253ba43b943a843a543b243b1a2b35284b03240213021bab1a8b39853a7b26563b4a26342634253ba43b943a543b043b352b042653263403240b39853a763b44253b943a543b352b2403240b39853a74253b943a543b340324053a7a19484934253a543654391436043b052b2a1324021304210b1a853a793a463a4ba43a843a543b143a1438143b0435043403132402130
private theorem box12446_12_gram9_checked : box12446_12_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box12446_12_gram9_run (by decide +kernel)

private def box12446_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram8_right.bind (run row12446Orientation.signs 10 0xb652653263403240421053a763a4a54360434031))).map Grid.toRows)
private def box12446_12_gram10_run0 : Option (Grid 12) := box12446_12_gram10_run0Rows.map Grid.ofRows
private theorem box12446_12_gram10_run0_eq : (box12446_12_gram8_right.bind (run row12446Orientation.signs 10 0xb652653263403240421053a763a4a54360434031)) = box12446_12_gram10_run0 := by decide +kernel

private theorem box12446_12_gram10_run : box12446_12_gram8_right.bind (run row12446Orientation.signs 10 0xb652653263403240421053a763a4a54360434031) = box12446_12_gram10_run0 :=
  box12446_12_gram10_run0_eq

def box12446_12_gram10 : Tree 12 := .close 10 0xb652653263403240421053a763a4a54360434031
private theorem box12446_12_gram10_checked : box12446_12_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box12446_12_gram10_run (by decide +kernel)

def box12446_12_gram8 : Tree 12 := .split 20 0x32404210213032404210213032404210213032404210213032404210213032404210a27676a32130 3 4 (36352483657398) box12446_12_gram9 box12446_12_gram10
private theorem box12446_12_gram8_checked : box12446_12_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box12446_12_gram8_run box12446_12_gram8_left_eq box12446_12_gram8_right_eq box12446_12_gram9_checked box12446_12_gram10_checked

def box12446_12_gram6 : Tree 12 := .split 20 0x32404210213032404210213032404210213032404210213032404210213032404210b06460434031 3 10 (-119351195898476) box12446_12_gram7 box12446_12_gram8
private theorem box12446_12_gram6_checked : box12446_12_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_12_gram6_run box12446_12_gram6_left_eq box12446_12_gram6_right_eq box12446_12_gram7_checked box12446_12_gram8_checked

private def box12446_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram5_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_12_gram11_run0 : Option (Grid 12) := box12446_12_gram11_run0Rows.map Grid.ofRows
private theorem box12446_12_gram11_run0_eq : (box12446_12_gram5_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_12_gram11_run0 := by decide +kernel

private theorem box12446_12_gram11_run : box12446_12_gram5_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_12_gram11_run0 :=
  box12446_12_gram11_run0_eq

def box12446_12_gram11 : Tree 12 := .close 2 0x43204031
private theorem box12446_12_gram11_checked : box12446_12_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_12_gram11_run (by decide +kernel)

def box12446_12_gram5 : Tree 12 := .split 4 0x2130327070a3a031 3 4 (46116805830339) box12446_12_gram6 box12446_12_gram11
private theorem box12446_12_gram5_checked : box12446_12_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_12_gram5_run box12446_12_gram5_left_eq box12446_12_gram5_right_eq box12446_12_gram6_checked box12446_12_gram11_checked

def box12446_12_gram3 : Tree 12 := .split 1 0x63a4 3 10 (-133430585991102) box12446_12_gram4 box12446_12_gram5
private theorem box12446_12_gram3_checked : box12446_12_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_12_gram3_run box12446_12_gram3_left_eq box12446_12_gram3_right_eq box12446_12_gram4_checked box12446_12_gram5_checked

private def box12446_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram2_right.bind (run row12446Orientation.signs 12 0x321021bab1a8a2b532b5b2a5b3a4a89484a3ba43a5438143))).map Grid.toRows)
private def box12446_12_gram12_run0 : Option (Grid 12) := box12446_12_gram12_run0Rows.map Grid.ofRows
private theorem box12446_12_gram12_run0_eq : (box12446_12_gram2_right.bind (run row12446Orientation.signs 12 0x321021bab1a8a2b532b5b2a5b3a4a89484a3ba43a5438143)) = box12446_12_gram12_run0 := by decide +kernel

private theorem box12446_12_gram12_run : box12446_12_gram2_right.bind (run row12446Orientation.signs 12 0x321021bab1a8a2b532b5b2a5b3a4a89484a3ba43a5438143) = box12446_12_gram12_run0 :=
  box12446_12_gram12_run0_eq

def box12446_12_gram12 : Tree 12 := .close 12 0x321021bab1a8a2b532b5b2a5b3a4a89484a3ba43a5438143
private theorem box12446_12_gram12_checked : box12446_12_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_12_gram12_run (by decide +kernel)

def box12446_12_gram2 : Tree 12 := .split 7 0x84a9a85353a7b3a481a3a083a543 3 4 (65645450176220) box12446_12_gram3 box12446_12_gram12
private theorem box12446_12_gram2_checked : box12446_12_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_12_gram2_run box12446_12_gram2_left_eq box12446_12_gram2_right_eq box12446_12_gram3_checked box12446_12_gram12_checked

private def box12446_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram1_right.bind (run row12446Orientation.signs 1 0x32a7))).map Grid.toRows)
private def box12446_12_gram13_run0 : Option (Grid 12) := box12446_12_gram13_run0Rows.map Grid.ofRows
private theorem box12446_12_gram13_run0_eq : (box12446_12_gram1_right.bind (run row12446Orientation.signs 1 0x32a7)) = box12446_12_gram13_run0 := by decide +kernel

private theorem box12446_12_gram13_run : box12446_12_gram1_right.bind (run row12446Orientation.signs 1 0x32a7) = box12446_12_gram13_run0 :=
  box12446_12_gram13_run0_eq

private def box12446_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram13_run0 0 0 3 4 (65645450176220) false).map Grid.toRows)
private def box12446_12_gram13_left : Option (Grid 12) := box12446_12_gram13_leftRows.map Grid.ofRows
private theorem box12446_12_gram13_left_eq : splitChild? row12446Orientation.signs box12446_12_gram13_run0 0 0 3 4 (65645450176220) false = box12446_12_gram13_left := by decide +kernel

private def box12446_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram13_run0 0 0 3 4 (65645450176220) true).map Grid.toRows)
private def box12446_12_gram13_right : Option (Grid 12) := box12446_12_gram13_rightRows.map Grid.ofRows
private theorem box12446_12_gram13_right_eq : splitChild? row12446Orientation.signs box12446_12_gram13_run0 0 0 3 4 (65645450176220) true = box12446_12_gram13_right := by decide +kernel

private theorem box12446_12_gram14_run : box12446_12_gram13_left.bind (run row12446Orientation.signs 0 0x0) = box12446_12_gram13_left :=
  run_from_zero row12446Orientation.signs 0 box12446_12_gram13_left

private def box12446_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram13_left 0 0 3 10 (-73600118359729) false).map Grid.toRows)
private def box12446_12_gram14_left : Option (Grid 12) := box12446_12_gram14_leftRows.map Grid.ofRows
private theorem box12446_12_gram14_left_eq : splitChild? row12446Orientation.signs box12446_12_gram13_left 0 0 3 10 (-73600118359729) false = box12446_12_gram14_left := by decide +kernel

private def box12446_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram13_left 0 0 3 10 (-73600118359729) true).map Grid.toRows)
private def box12446_12_gram14_right : Option (Grid 12) := box12446_12_gram14_rightRows.map Grid.ofRows
private theorem box12446_12_gram14_right_eq : splitChild? row12446Orientation.signs box12446_12_gram13_left 0 0 3 10 (-73600118359729) true = box12446_12_gram14_right := by decide +kernel

private def box12446_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram14_left.bind (run row12446Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12446_12_gram15_run0 : Option (Grid 12) := box12446_12_gram15_run0Rows.map Grid.ofRows
private theorem box12446_12_gram15_run0_eq : (box12446_12_gram14_left.bind (run row12446Orientation.signs 1 0xa083)) = box12446_12_gram15_run0 := by decide +kernel

private theorem box12446_12_gram15_run : box12446_12_gram14_left.bind (run row12446Orientation.signs 1 0xa083) = box12446_12_gram15_run0 :=
  box12446_12_gram15_run0_eq

private def box12446_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram15_run0 0 0 3 4 (46116805830339) false).map Grid.toRows)
private def box12446_12_gram15_left : Option (Grid 12) := box12446_12_gram15_leftRows.map Grid.ofRows
private theorem box12446_12_gram15_left_eq : splitChild? row12446Orientation.signs box12446_12_gram15_run0 0 0 3 4 (46116805830339) false = box12446_12_gram15_left := by decide +kernel

private def box12446_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram15_run0 0 0 3 4 (46116805830339) true).map Grid.toRows)
private def box12446_12_gram15_right : Option (Grid 12) := box12446_12_gram15_rightRows.map Grid.ofRows
private theorem box12446_12_gram15_right_eq : splitChild? row12446Orientation.signs box12446_12_gram15_run0 0 0 3 4 (46116805830339) true = box12446_12_gram15_right := by decide +kernel

private def box12446_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031))).map Grid.toRows)
private def box12446_12_gram16_run0 : Option (Grid 12) := box12446_12_gram16_run0Rows.map Grid.ofRows
private theorem box12446_12_gram16_run0_eq : (box12446_12_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031)) = box12446_12_gram16_run0 := by decide +kernel

private theorem box12446_12_gram16_run : box12446_12_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031) = box12446_12_gram16_run0 :=
  box12446_12_gram16_run0_eq

private def box12446_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram16_run0 0 0 3 10 (-89435962082789) false).map Grid.toRows)
private def box12446_12_gram16_left : Option (Grid 12) := box12446_12_gram16_leftRows.map Grid.ofRows
private theorem box12446_12_gram16_left_eq : splitChild? row12446Orientation.signs box12446_12_gram16_run0 0 0 3 10 (-89435962082789) false = box12446_12_gram16_left := by decide +kernel

private def box12446_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram16_run0 0 0 3 10 (-89435962082789) true).map Grid.toRows)
private def box12446_12_gram16_right : Option (Grid 12) := box12446_12_gram16_rightRows.map Grid.ofRows
private theorem box12446_12_gram16_right_eq : splitChild? row12446Orientation.signs box12446_12_gram16_run0 0 0 3 10 (-89435962082789) true = box12446_12_gram16_right := by decide +kernel

private def box12446_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram16_left.bind (run row12446Orientation.signs 11 0x42102130a27676a332a0a276b3a463a476a3a043a031))).map Grid.toRows)
private def box12446_12_gram17_run0 : Option (Grid 12) := box12446_12_gram17_run0Rows.map Grid.ofRows
private theorem box12446_12_gram17_run0_eq : (box12446_12_gram16_left.bind (run row12446Orientation.signs 11 0x42102130a27676a332a0a276b3a463a476a3a043a031)) = box12446_12_gram17_run0 := by decide +kernel

private theorem box12446_12_gram17_run : box12446_12_gram16_left.bind (run row12446Orientation.signs 11 0x42102130a27676a332a0a276b3a463a476a3a043a031) = box12446_12_gram17_run0 :=
  box12446_12_gram17_run0_eq

private def box12446_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram17_run0 0 0 3 4 (36352483657398) false).map Grid.toRows)
private def box12446_12_gram17_left : Option (Grid 12) := box12446_12_gram17_leftRows.map Grid.ofRows
private theorem box12446_12_gram17_left_eq : splitChild? row12446Orientation.signs box12446_12_gram17_run0 0 0 3 4 (36352483657398) false = box12446_12_gram17_left := by decide +kernel

private def box12446_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram17_run0 0 0 3 4 (36352483657398) true).map Grid.toRows)
private def box12446_12_gram17_right : Option (Grid 12) := box12446_12_gram17_rightRows.map Grid.ofRows
private theorem box12446_12_gram17_right_eq : splitChild? row12446Orientation.signs box12446_12_gram17_run0 0 0 3 4 (36352483657398) true = box12446_12_gram17_right := by decide +kernel

private def box12446_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram17_left.bind (run row12446Orientation.signs 32 0xb430b398b943b062b340b39860b4b943b243b043b062b340b24032404210b39860b4b943b043b062b24021304210b384b0848493b0436043b062b2a132402130421093a463a4b064ba43b143a143604340313240))).map Grid.toRows)
private def box12446_12_gram18_run0 : Option (Grid 12) := box12446_12_gram18_run0Rows.map Grid.ofRows
private theorem box12446_12_gram18_run0_eq : (box12446_12_gram17_left.bind (run row12446Orientation.signs 32 0xb430b398b943b062b340b39860b4b943b243b043b062b340b24032404210b39860b4b943b043b062b24021304210b384b0848493b0436043b062b2a132402130421093a463a4b064ba43b143a143604340313240)) = box12446_12_gram18_run0 := by decide +kernel

private def box12446_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram18_run0.bind (run row12446Orientation.signs 10 0xb430b398b943b062b340b39860b4b943b243b043))).map Grid.toRows)
private def box12446_12_gram18_run32 : Option (Grid 12) := box12446_12_gram18_run32Rows.map Grid.ofRows
private theorem box12446_12_gram18_run32_eq : (box12446_12_gram18_run0.bind (run row12446Orientation.signs 10 0xb430b398b943b062b340b39860b4b943b243b043)) = box12446_12_gram18_run32 := by decide +kernel

private theorem box12446_12_gram18_run : box12446_12_gram17_left.bind (run row12446Orientation.signs 42 0xb430b398b943b062b340b39860b4b943b243b043b062b340b24032404210b39860b4b943b043b062b24021304210b384b0848493b0436043b062b2a132402130421093a463a4b064ba43b143a143604340313240) = box12446_12_gram18_run32 :=
  run_from_eq row12446Orientation.signs 32 10 0xb430b398b943b062b340b39860b4b943b243b043b062b340b24032404210b39860b4b943b043b062b24021304210b384b0848493b0436043b062b2a132402130421093a463a4b064ba43b143a143604340313240 box12446_12_gram18_run0_eq (box12446_12_gram18_run32_eq)

def box12446_12_gram18 : Tree 12 := .close 42 0xb430b398b943b062b340b39860b4b943b243b043b062b340b24032404210b39860b4b943b043b062b24021304210b384b0848493b0436043b062b2a132402130421093a463a4b064ba43b143a143604340313240
private theorem box12446_12_gram18_checked : box12446_12_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box12446_12_gram18_run (by decide +kernel)

private def box12446_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram17_right.bind (run row12446Orientation.signs 11 0x32a663a4a36263403240a230421063a4a04360434031))).map Grid.toRows)
private def box12446_12_gram19_run0 : Option (Grid 12) := box12446_12_gram19_run0Rows.map Grid.ofRows
private theorem box12446_12_gram19_run0_eq : (box12446_12_gram17_right.bind (run row12446Orientation.signs 11 0x32a663a4a36263403240a230421063a4a04360434031)) = box12446_12_gram19_run0 := by decide +kernel

private theorem box12446_12_gram19_run : box12446_12_gram17_right.bind (run row12446Orientation.signs 11 0x32a663a4a36263403240a230421063a4a04360434031) = box12446_12_gram19_run0 :=
  box12446_12_gram19_run0_eq

def box12446_12_gram19 : Tree 12 := .close 11 0x32a663a4a36263403240a230421063a4a04360434031
private theorem box12446_12_gram19_checked : box12446_12_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box12446_12_gram19_run (by decide +kernel)

def box12446_12_gram17 : Tree 12 := .split 11 0x42102130a27676a332a0a276b3a463a476a3a043a031 3 4 (36352483657398) box12446_12_gram18 box12446_12_gram19
private theorem box12446_12_gram17_checked : box12446_12_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box12446_12_gram17_run box12446_12_gram17_left_eq box12446_12_gram17_right_eq box12446_12_gram18_checked box12446_12_gram19_checked

private def box12446_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram16_right.bind (run row12446Orientation.signs 32 0x21a3a273a07370322130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a273321021a3a273213032a7a230a031))).map Grid.toRows)
private def box12446_12_gram20_run0 : Option (Grid 12) := box12446_12_gram20_run0Rows.map Grid.ofRows
private theorem box12446_12_gram20_run0_eq : (box12446_12_gram16_right.bind (run row12446Orientation.signs 32 0x21a3a273a07370322130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a273321021a3a273213032a7a230a031)) = box12446_12_gram20_run0 := by decide +kernel

private def box12446_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram20_run0.bind (run row12446Orientation.signs 3 0x21a3a273a073))).map Grid.toRows)
private def box12446_12_gram20_run32 : Option (Grid 12) := box12446_12_gram20_run32Rows.map Grid.ofRows
private theorem box12446_12_gram20_run32_eq : (box12446_12_gram20_run0.bind (run row12446Orientation.signs 3 0x21a3a273a073)) = box12446_12_gram20_run32 := by decide +kernel

private theorem box12446_12_gram20_run : box12446_12_gram16_right.bind (run row12446Orientation.signs 35 0x21a3a273a07370322130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a273321021a3a273213032a7a230a031) = box12446_12_gram20_run32 :=
  run_from_eq row12446Orientation.signs 32 3 0x21a3a273a07370322130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a273321021a3a273213032a7a230a031 box12446_12_gram20_run0_eq (box12446_12_gram20_run32_eq)

private def box12446_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram20_run32 0 0 3 4 (36352483657398) false).map Grid.toRows)
private def box12446_12_gram20_left : Option (Grid 12) := box12446_12_gram20_leftRows.map Grid.ofRows
private theorem box12446_12_gram20_left_eq : splitChild? row12446Orientation.signs box12446_12_gram20_run32 0 0 3 4 (36352483657398) false = box12446_12_gram20_left := by decide +kernel

private def box12446_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_12_gram20_run32 0 0 3 4 (36352483657398) true).map Grid.toRows)
private def box12446_12_gram20_right : Option (Grid 12) := box12446_12_gram20_rightRows.map Grid.ofRows
private theorem box12446_12_gram20_right_eq : splitChild? row12446Orientation.signs box12446_12_gram20_run32 0 0 3 4 (36352483657398) true = box12446_12_gram20_right := by decide +kernel

private def box12446_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram20_left.bind (run row12446Orientation.signs 32 0x43204210321032b442b321a3a263b24363a0b34021304210321063b4b384b06421a38493a2736043b062b2a1a03163a02130321093a463a421a3a273ba43b143a143a0436043b342403163a0213042103210))).map Grid.toRows)
private def box12446_12_gram21_run0 : Option (Grid 12) := box12446_12_gram21_run0Rows.map Grid.ofRows
private theorem box12446_12_gram21_run0_eq : (box12446_12_gram20_left.bind (run row12446Orientation.signs 32 0x43204210321032b442b321a3a263b24363a0b34021304210321063b4b384b06421a38493a2736043b062b2a1a03163a02130321093a463a421a3a273ba43b143a143a0436043b342403163a0213042103210)) = box12446_12_gram21_run0 := by decide +kernel

private def box12446_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram21_run0.bind (run row12446Orientation.signs 9 0x43204210321032b442b321a3a263b24363a0))).map Grid.toRows)
private def box12446_12_gram21_run32 : Option (Grid 12) := box12446_12_gram21_run32Rows.map Grid.ofRows
private theorem box12446_12_gram21_run32_eq : (box12446_12_gram21_run0.bind (run row12446Orientation.signs 9 0x43204210321032b442b321a3a263b24363a0)) = box12446_12_gram21_run32 := by decide +kernel

private theorem box12446_12_gram21_run : box12446_12_gram20_left.bind (run row12446Orientation.signs 41 0x43204210321032b442b321a3a263b24363a0b34021304210321063b4b384b06421a38493a2736043b062b2a1a03163a02130321093a463a421a3a273ba43b143a143a0436043b342403163a0213042103210) = box12446_12_gram21_run32 :=
  run_from_eq row12446Orientation.signs 32 9 0x43204210321032b442b321a3a263b24363a0b34021304210321063b4b384b06421a38493a2736043b062b2a1a03163a02130321093a463a421a3a273ba43b143a143a0436043b342403163a0213042103210 box12446_12_gram21_run0_eq (box12446_12_gram21_run32_eq)

def box12446_12_gram21 : Tree 12 := .close 41 0x43204210321032b442b321a3a263b24363a0b34021304210321063b4b384b06421a38493a2736043b062b2a1a03163a02130321093a463a421a3a273ba43b143a143a0436043b342403163a0213042103210
private theorem box12446_12_gram21_checked : box12446_12_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box12446_12_gram21_run (by decide +kernel)

private def box12446_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram20_right.bind (run row12446Orientation.signs 7 0x64326340324042106043403163a0))).map Grid.toRows)
private def box12446_12_gram22_run0 : Option (Grid 12) := box12446_12_gram22_run0Rows.map Grid.ofRows
private theorem box12446_12_gram22_run0_eq : (box12446_12_gram20_right.bind (run row12446Orientation.signs 7 0x64326340324042106043403163a0)) = box12446_12_gram22_run0 := by decide +kernel

private theorem box12446_12_gram22_run : box12446_12_gram20_right.bind (run row12446Orientation.signs 7 0x64326340324042106043403163a0) = box12446_12_gram22_run0 :=
  box12446_12_gram22_run0_eq

def box12446_12_gram22 : Tree 12 := .close 7 0x64326340324042106043403163a0
private theorem box12446_12_gram22_checked : box12446_12_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box12446_12_gram22_run (by decide +kernel)

def box12446_12_gram20 : Tree 12 := .split 35 0x21a3a273a07370322130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a2732130321021a3a273321021a3a273213032a7a230a031 3 4 (36352483657398) box12446_12_gram21 box12446_12_gram22
private theorem box12446_12_gram20_checked : box12446_12_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box12446_12_gram20_run box12446_12_gram20_left_eq box12446_12_gram20_right_eq box12446_12_gram21_checked box12446_12_gram22_checked

def box12446_12_gram16 : Tree 12 := .split 2 0x63a44031 3 10 (-89435962082789) box12446_12_gram17 box12446_12_gram20
private theorem box12446_12_gram16_checked : box12446_12_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_12_gram16_run box12446_12_gram16_left_eq box12446_12_gram16_right_eq box12446_12_gram17_checked box12446_12_gram20_checked

private def box12446_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram15_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_12_gram23_run0 : Option (Grid 12) := box12446_12_gram23_run0Rows.map Grid.ofRows
private theorem box12446_12_gram23_run0_eq : (box12446_12_gram15_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_12_gram23_run0 := by decide +kernel

private theorem box12446_12_gram23_run : box12446_12_gram15_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_12_gram23_run0 :=
  box12446_12_gram23_run0_eq

def box12446_12_gram23 : Tree 12 := .close 2 0x43204031
private theorem box12446_12_gram23_checked : box12446_12_gram23.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_12_gram23_run (by decide +kernel)

def box12446_12_gram15 : Tree 12 := .split 1 0xa083 3 4 (46116805830339) box12446_12_gram16 box12446_12_gram23
private theorem box12446_12_gram15_checked : box12446_12_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box12446_12_gram15_run box12446_12_gram15_left_eq box12446_12_gram15_right_eq box12446_12_gram16_checked box12446_12_gram23_checked

private def box12446_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram14_right.bind (run row12446Orientation.signs 25 0xa63232a1a261a231632163a021306120321021a3a273a073a37263726072703232a1a23172302130321021a370a3a273a031))).map Grid.toRows)
private def box12446_12_gram24_run0 : Option (Grid 12) := box12446_12_gram24_run0Rows.map Grid.ofRows
private theorem box12446_12_gram24_run0_eq : (box12446_12_gram14_right.bind (run row12446Orientation.signs 25 0xa63232a1a261a231632163a021306120321021a3a273a073a37263726072703232a1a23172302130321021a370a3a273a031)) = box12446_12_gram24_run0 := by decide +kernel

private theorem box12446_12_gram24_run : box12446_12_gram14_right.bind (run row12446Orientation.signs 25 0xa63232a1a261a231632163a021306120321021a3a273a073a37263726072703232a1a23172302130321021a370a3a273a031) = box12446_12_gram24_run0 :=
  box12446_12_gram24_run0_eq

def box12446_12_gram24 : Tree 12 := .close 25 0xa63232a1a261a231632163a021306120321021a3a273a073a37263726072703232a1a23172302130321021a370a3a273a031
private theorem box12446_12_gram24_checked : box12446_12_gram24.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box12446_12_gram24_run (by decide +kernel)

def box12446_12_gram14 : Tree 12 := .split 0 0x0 3 10 (-73600118359729) box12446_12_gram15 box12446_12_gram24
private theorem box12446_12_gram14_checked : box12446_12_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box12446_12_gram14_run box12446_12_gram14_left_eq box12446_12_gram14_right_eq box12446_12_gram15_checked box12446_12_gram24_checked

private def box12446_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram13_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_12_gram25_run0 : Option (Grid 12) := box12446_12_gram25_run0Rows.map Grid.ofRows
private theorem box12446_12_gram25_run0_eq : (box12446_12_gram13_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_12_gram25_run0 := by decide +kernel

private theorem box12446_12_gram25_run : box12446_12_gram13_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_12_gram25_run0 :=
  box12446_12_gram25_run0_eq

def box12446_12_gram25 : Tree 12 := .close 2 0x43204031
private theorem box12446_12_gram25_checked : box12446_12_gram25.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box12446_12_gram25_run (by decide +kernel)

def box12446_12_gram13 : Tree 12 := .split 1 0x32a7 3 4 (65645450176220) box12446_12_gram14 box12446_12_gram25
private theorem box12446_12_gram13_checked : box12446_12_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_12_gram13_run box12446_12_gram13_left_eq box12446_12_gram13_right_eq box12446_12_gram14_checked box12446_12_gram25_checked

def box12446_12_gram1 : Tree 12 := .split 0 0x0 3 10 (-105271805805849) box12446_12_gram2 box12446_12_gram13
private theorem box12446_12_gram1_checked : box12446_12_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_12_gram1_run box12446_12_gram1_left_eq box12446_12_gram1_right_eq box12446_12_gram2_checked box12446_12_gram13_checked

private def box12446_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_12_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_12_gram26_run0 : Option (Grid 12) := box12446_12_gram26_run0Rows.map Grid.ofRows
private theorem box12446_12_gram26_run0_eq : (box12446_12_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_12_gram26_run0 := by decide +kernel

private theorem box12446_12_gram26_run : box12446_12_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_12_gram26_run0 :=
  box12446_12_gram26_run0_eq

def box12446_12_gram26 : Tree 12 := .close 1 0x3041
private theorem box12446_12_gram26_checked : box12446_12_gram26.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_12_gram26_run (by decide +kernel)

def box12446_12_gram0 : Tree 12 := .split 10 0x2130a3b463b4b1a461a4b2644253a372a0723270 3 4 (104702738867982) box12446_12_gram1 box12446_12_gram26
private theorem box12446_12_gram0_checked : box12446_12_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_12_start = true :=
  Tree.checkToFrom_split_eq box12446_12_gram0_run box12446_12_gram0_left_eq box12446_12_gram0_right_eq box12446_12_gram1_checked box12446_12_gram26_checked

def box12446_12 : CoherenceTree 12 := .box box12446_12_gram0

theorem box12446_12_checked : box12446_12.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12446_12_gram0)
    box12446_12_start_eq box12446_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
