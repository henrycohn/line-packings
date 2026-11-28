module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12446_3_start : Option (Grid 12) := box12446_3_startRows.map Grid.ofRows
private theorem box12446_3_start_eq : (some (angleStart row12446Pattern row12446Cuts (204896190859312, 205265626766245))) = box12446_3_start := by decide +kernel

private def box12446_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_start.bind (run row12446Orientation.signs 6 0x2130a27663b461a4a0723270))).map Grid.toRows)
private def box12446_3_gram0_run0 : Option (Grid 12) := box12446_3_gram0_run0Rows.map Grid.ofRows
private theorem box12446_3_gram0_run0_eq : (box12446_3_start.bind (run row12446Orientation.signs 6 0x2130a27663b461a4a0723270)) = box12446_3_gram0_run0 := by decide +kernel

private theorem box12446_3_gram0_run : box12446_3_start.bind (run row12446Orientation.signs 6 0x2130a27663b461a4a0723270) = box12446_3_gram0_run0 :=
  box12446_3_gram0_run0_eq

private def box12446_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram0_run0 0 0 3 4 (103760822277108) false).map Grid.toRows)
private def box12446_3_gram0_left : Option (Grid 12) := box12446_3_gram0_leftRows.map Grid.ofRows
private theorem box12446_3_gram0_left_eq : splitChild? row12446Orientation.signs box12446_3_gram0_run0 0 0 3 4 (103760822277108) false = box12446_3_gram0_left := by decide +kernel

private def box12446_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram0_run0 0 0 3 4 (103760822277108) true).map Grid.toRows)
private def box12446_3_gram0_right : Option (Grid 12) := box12446_3_gram0_rightRows.map Grid.ofRows
private theorem box12446_3_gram0_right_eq : splitChild? row12446Orientation.signs box12446_3_gram0_run0 0 0 3 4 (103760822277108) true = box12446_3_gram0_right := by decide +kernel

private theorem box12446_3_gram1_run : box12446_3_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_3_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_3_gram0_left

private def box12446_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram0_left 0 0 3 10 (-104313967404892) false).map Grid.toRows)
private def box12446_3_gram1_left : Option (Grid 12) := box12446_3_gram1_leftRows.map Grid.ofRows
private theorem box12446_3_gram1_left_eq : splitChild? row12446Orientation.signs box12446_3_gram0_left 0 0 3 10 (-104313967404892) false = box12446_3_gram1_left := by decide +kernel

private def box12446_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram0_left 0 0 3 10 (-104313967404892) true).map Grid.toRows)
private def box12446_3_gram1_right : Option (Grid 12) := box12446_3_gram1_rightRows.map Grid.ofRows
private theorem box12446_3_gram1_right_eq : splitChild? row12446Orientation.signs box12446_3_gram0_left 0 0 3 10 (-104313967404892) true = box12446_3_gram1_right := by decide +kernel

private def box12446_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831))).map Grid.toRows)
private def box12446_3_gram2_run0 : Option (Grid 12) := box12446_3_gram2_run0Rows.map Grid.ofRows
private theorem box12446_3_gram2_run0_eq : (box12446_3_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831)) = box12446_3_gram2_run0 := by decide +kernel

private theorem box12446_3_gram2_run : box12446_3_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831) = box12446_3_gram2_run0 :=
  box12446_3_gram2_run0_eq

private def box12446_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram2_run0 0 0 3 4 (60294543716875) false).map Grid.toRows)
private def box12446_3_gram2_left : Option (Grid 12) := box12446_3_gram2_leftRows.map Grid.ofRows
private theorem box12446_3_gram2_left_eq : splitChild? row12446Orientation.signs box12446_3_gram2_run0 0 0 3 4 (60294543716875) false = box12446_3_gram2_left := by decide +kernel

private def box12446_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram2_run0 0 0 3 4 (60294543716875) true).map Grid.toRows)
private def box12446_3_gram2_right : Option (Grid 12) := box12446_3_gram2_rightRows.map Grid.ofRows
private theorem box12446_3_gram2_right_eq : splitChild? row12446Orientation.signs box12446_3_gram2_run0 0 0 3 4 (60294543716875) true = box12446_3_gram2_right := by decide +kernel

private def box12446_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031))).map Grid.toRows)
private def box12446_3_gram3_run0 : Option (Grid 12) := box12446_3_gram3_run0Rows.map Grid.ofRows
private theorem box12446_3_gram3_run0_eq : (box12446_3_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031)) = box12446_3_gram3_run0 := by decide +kernel

private theorem box12446_3_gram3_run : box12446_3_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031) = box12446_3_gram3_run0 :=
  box12446_3_gram3_run0_eq

private def box12446_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram3_run0 0 0 3 10 (-139707612340337) false).map Grid.toRows)
private def box12446_3_gram3_left : Option (Grid 12) := box12446_3_gram3_leftRows.map Grid.ofRows
private theorem box12446_3_gram3_left_eq : splitChild? row12446Orientation.signs box12446_3_gram3_run0 0 0 3 10 (-139707612340337) false = box12446_3_gram3_left := by decide +kernel

private def box12446_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram3_run0 0 0 3 10 (-139707612340337) true).map Grid.toRows)
private def box12446_3_gram3_right : Option (Grid 12) := box12446_3_gram3_rightRows.map Grid.ofRows
private theorem box12446_3_gram3_right_eq : splitChild? row12446Orientation.signs box12446_3_gram3_run0 0 0 3 10 (-139707612340337) true = box12446_3_gram3_right := by decide +kernel

private def box12446_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram3_left.bind (run row12446Orientation.signs 23 0xba212130321021bab1a8a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543))).map Grid.toRows)
private def box12446_3_gram4_run0 : Option (Grid 12) := box12446_3_gram4_run0Rows.map Grid.ofRows
private theorem box12446_3_gram4_run0_eq : (box12446_3_gram3_left.bind (run row12446Orientation.signs 23 0xba212130321021bab1a8a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543)) = box12446_3_gram4_run0 := by decide +kernel

private theorem box12446_3_gram4_run : box12446_3_gram3_left.bind (run row12446Orientation.signs 23 0xba212130321021bab1a8a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543) = box12446_3_gram4_run0 :=
  box12446_3_gram4_run0_eq

def box12446_3_gram4 : Tree 12 := .close 23 0xba212130321021bab1a8a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543
private theorem box12446_3_gram4_checked : box12446_3_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_3_gram4_run (by decide +kernel)

private theorem box12446_3_gram5_run : box12446_3_gram3_right.bind (run row12446Orientation.signs 0 0x0) = box12446_3_gram3_right :=
  run_from_zero row12446Orientation.signs 0 box12446_3_gram3_right

private def box12446_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram3_right 0 0 3 4 (38561404436758) false).map Grid.toRows)
private def box12446_3_gram5_left : Option (Grid 12) := box12446_3_gram5_leftRows.map Grid.ofRows
private theorem box12446_3_gram5_left_eq : splitChild? row12446Orientation.signs box12446_3_gram3_right 0 0 3 4 (38561404436758) false = box12446_3_gram5_left := by decide +kernel

private def box12446_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram3_right 0 0 3 4 (38561404436758) true).map Grid.toRows)
private def box12446_3_gram5_right : Option (Grid 12) := box12446_3_gram5_rightRows.map Grid.ofRows
private theorem box12446_3_gram5_right_eq : splitChild? row12446Orientation.signs box12446_3_gram3_right 0 0 3 4 (38561404436758) true = box12446_3_gram5_right := by decide +kernel

private def box12446_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram5_left.bind (run row12446Orientation.signs 6 0xb943b364b06493a460434031))).map Grid.toRows)
private def box12446_3_gram6_run0 : Option (Grid 12) := box12446_3_gram6_run0Rows.map Grid.ofRows
private theorem box12446_3_gram6_run0_eq : (box12446_3_gram5_left.bind (run row12446Orientation.signs 6 0xb943b364b06493a460434031)) = box12446_3_gram6_run0 := by decide +kernel

private theorem box12446_3_gram6_run : box12446_3_gram5_left.bind (run row12446Orientation.signs 6 0xb943b364b06493a460434031) = box12446_3_gram6_run0 :=
  box12446_3_gram6_run0_eq

private def box12446_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram6_run0 0 0 3 10 (-122010789872615) false).map Grid.toRows)
private def box12446_3_gram6_left : Option (Grid 12) := box12446_3_gram6_leftRows.map Grid.ofRows
private theorem box12446_3_gram6_left_eq : splitChild? row12446Orientation.signs box12446_3_gram6_run0 0 0 3 10 (-122010789872615) false = box12446_3_gram6_left := by decide +kernel

private def box12446_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram6_run0 0 0 3 10 (-122010789872615) true).map Grid.toRows)
private def box12446_3_gram6_right : Option (Grid 12) := box12446_3_gram6_rightRows.map Grid.ofRows
private theorem box12446_3_gram6_right_eq : splitChild? row12446Orientation.signs box12446_3_gram6_run0 0 0 3 10 (-122010789872615) true = box12446_3_gram6_right := by decide +kernel

private theorem box12446_3_gram7_run : box12446_3_gram6_left.bind (run row12446Orientation.signs 0 0x0) = box12446_3_gram6_left :=
  run_from_zero row12446Orientation.signs 0 box12446_3_gram6_left

private def box12446_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram6_left 0 0 3 4 (27694834796700) false).map Grid.toRows)
private def box12446_3_gram7_left : Option (Grid 12) := box12446_3_gram7_leftRows.map Grid.ofRows
private theorem box12446_3_gram7_left_eq : splitChild? row12446Orientation.signs box12446_3_gram6_left 0 0 3 4 (27694834796700) false = box12446_3_gram7_left := by decide +kernel

private def box12446_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram6_left 0 0 3 4 (27694834796700) true).map Grid.toRows)
private def box12446_3_gram7_right : Option (Grid 12) := box12446_3_gram7_rightRows.map Grid.ofRows
private theorem box12446_3_gram7_right_eq : splitChild? row12446Orientation.signs box12446_3_gram6_left 0 0 3 4 (27694834796700) true = box12446_3_gram7_right := by decide +kernel

private def box12446_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram7_left.bind (run row12446Orientation.signs 13 0xb2644253b2433240b3984253b9433240421053a793a4a5434031))).map Grid.toRows)
private def box12446_3_gram8_run0 : Option (Grid 12) := box12446_3_gram8_run0Rows.map Grid.ofRows
private theorem box12446_3_gram8_run0_eq : (box12446_3_gram7_left.bind (run row12446Orientation.signs 13 0xb2644253b2433240b3984253b9433240421053a793a4a5434031)) = box12446_3_gram8_run0 := by decide +kernel

private theorem box12446_3_gram8_run : box12446_3_gram7_left.bind (run row12446Orientation.signs 13 0xb2644253b2433240b3984253b9433240421053a793a4a5434031) = box12446_3_gram8_run0 :=
  box12446_3_gram8_run0_eq

def box12446_3_gram8 : Tree 12 := .close 13 0xb2644253b2433240b3984253b9433240421053a793a4a5434031
private theorem box12446_3_gram8_checked : box12446_3_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box12446_3_gram8_run (by decide +kernel)

private def box12446_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031))).map Grid.toRows)
private def box12446_3_gram9_run0 : Option (Grid 12) := box12446_3_gram9_run0Rows.map Grid.ofRows
private theorem box12446_3_gram9_run0_eq : (box12446_3_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031)) = box12446_3_gram9_run0 := by decide +kernel

private theorem box12446_3_gram9_run : box12446_3_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031) = box12446_3_gram9_run0 :=
  box12446_3_gram9_run0_eq

def box12446_3_gram9 : Tree 12 := .close 4 0x643063a460434031
private theorem box12446_3_gram9_checked : box12446_3_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box12446_3_gram9_run (by decide +kernel)

def box12446_3_gram7 : Tree 12 := .split 0 0x0 3 4 (27694834796700) box12446_3_gram8 box12446_3_gram9
private theorem box12446_3_gram7_checked : box12446_3_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box12446_3_gram7_run box12446_3_gram7_left_eq box12446_3_gram7_right_eq box12446_3_gram8_checked box12446_3_gram9_checked

private def box12446_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram6_right.bind (run row12446Orientation.signs 32 0xb39853a7b943a543b340b39853a7b943a543b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062b340b39853a760b44253b943a543b243b043b062b39853a7b943a543b243b39853a74253b943a5434210b398b9432130b398b9433270b39893a470a3a043a031))).map Grid.toRows)
private def box12446_3_gram10_run0 : Option (Grid 12) := box12446_3_gram10_run0Rows.map Grid.ofRows
private theorem box12446_3_gram10_run0_eq : (box12446_3_gram6_right.bind (run row12446Orientation.signs 32 0xb39853a7b943a543b340b39853a7b943a543b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062b340b39853a760b44253b943a543b243b043b062b39853a7b943a543b243b39853a74253b943a5434210b398b9432130b398b9433270b39893a470a3a043a031)) = box12446_3_gram10_run0 := by decide +kernel

private def box12446_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram10_run0.bind (run row12446Orientation.signs 32 0xb39853a7b943a543b340b39853a7b943a543b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062))).map Grid.toRows)
private def box12446_3_gram10_run32 : Option (Grid 12) := box12446_3_gram10_run32Rows.map Grid.ofRows
private theorem box12446_3_gram10_run32_eq : (box12446_3_gram10_run0.bind (run row12446Orientation.signs 32 0xb39853a7b943a543b340b39853a7b943a543b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062)) = box12446_3_gram10_run32 := by decide +kernel

private def box12446_3_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram10_run32.bind (run row12446Orientation.signs 13 0xb39853a7b943a543b340b39853a7b943a543b043b062b340b398))).map Grid.toRows)
private def box12446_3_gram10_run64 : Option (Grid 12) := box12446_3_gram10_run64Rows.map Grid.ofRows
private theorem box12446_3_gram10_run64_eq : (box12446_3_gram10_run32.bind (run row12446Orientation.signs 13 0xb39853a7b943a543b340b39853a7b943a543b043b062b340b398)) = box12446_3_gram10_run64 := by decide +kernel

private theorem box12446_3_gram10_run : box12446_3_gram6_right.bind (run row12446Orientation.signs 77 0xb39853a7b943a543b340b39853a7b943a543b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062b340b39853a760b44253b943a543b243b043b062b39853a7b943a543b243b39853a74253b943a5434210b398b9432130b398b9433270b39893a470a3a043a031) = box12446_3_gram10_run64 :=
  run_from_eq row12446Orientation.signs 32 45 0xb39853a7b943a543b340b39853a7b943a543b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062b340b39853a760b44253b943a543b243b043b062b39853a7b943a543b243b39853a74253b943a5434210b398b9432130b398b9433270b39893a470a3a043a031 box12446_3_gram10_run0_eq (run_from_eq row12446Orientation.signs 32 13 0xb39853a7b943a543b340b39853a7b943a543b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062 box12446_3_gram10_run32_eq (box12446_3_gram10_run64_eq))

private def box12446_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram10_run64 0 0 3 4 (27694834796700) false).map Grid.toRows)
private def box12446_3_gram10_left : Option (Grid 12) := box12446_3_gram10_leftRows.map Grid.ofRows
private theorem box12446_3_gram10_left_eq : splitChild? row12446Orientation.signs box12446_3_gram10_run64 0 0 3 4 (27694834796700) false = box12446_3_gram10_left := by decide +kernel

private def box12446_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram10_run64 0 0 3 4 (27694834796700) true).map Grid.toRows)
private def box12446_3_gram10_right : Option (Grid 12) := box12446_3_gram10_rightRows.map Grid.ofRows
private theorem box12446_3_gram10_right_eq : splitChild? row12446Orientation.signs box12446_3_gram10_run64 0 0 3 4 (27694834796700) true = box12446_3_gram10_right := by decide +kernel

private def box12446_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram10_left.bind (run row12446Orientation.signs 14 0x40b840b38493b062b2a12130b39832b593a4b183ba43b243b1438143))).map Grid.toRows)
private def box12446_3_gram11_run0 : Option (Grid 12) := box12446_3_gram11_run0Rows.map Grid.ofRows
private theorem box12446_3_gram11_run0_eq : (box12446_3_gram10_left.bind (run row12446Orientation.signs 14 0x40b840b38493b062b2a12130b39832b593a4b183ba43b243b1438143)) = box12446_3_gram11_run0 := by decide +kernel

private theorem box12446_3_gram11_run : box12446_3_gram10_left.bind (run row12446Orientation.signs 14 0x40b840b38493b062b2a12130b39832b593a4b183ba43b243b1438143) = box12446_3_gram11_run0 :=
  box12446_3_gram11_run0_eq

def box12446_3_gram11 : Tree 12 := .close 14 0x40b840b38493b062b2a12130b39832b593a4b183ba43b243b1438143
private theorem box12446_3_gram11_checked : box12446_3_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box12446_3_gram11_run (by decide +kernel)

private def box12446_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram10_right.bind (run row12446Orientation.signs 9 0x6430632032b560b4b064b243b0434031b340))).map Grid.toRows)
private def box12446_3_gram12_run0 : Option (Grid 12) := box12446_3_gram12_run0Rows.map Grid.ofRows
private theorem box12446_3_gram12_run0_eq : (box12446_3_gram10_right.bind (run row12446Orientation.signs 9 0x6430632032b560b4b064b243b0434031b340)) = box12446_3_gram12_run0 := by decide +kernel

private theorem box12446_3_gram12_run : box12446_3_gram10_right.bind (run row12446Orientation.signs 9 0x6430632032b560b4b064b243b0434031b340) = box12446_3_gram12_run0 :=
  box12446_3_gram12_run0_eq

def box12446_3_gram12 : Tree 12 := .close 9 0x6430632032b560b4b064b243b0434031b340
private theorem box12446_3_gram12_checked : box12446_3_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box12446_3_gram12_run (by decide +kernel)

def box12446_3_gram10 : Tree 12 := .split 77 0xb39853a7b943a543b340b39853a7b943a543b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062b340b39853a74253b943a543b243b043b062b340b39853a7b943a543b243b043b062b340b39853a760b44253b943a543b243b043b062b39853a7b943a543b243b39853a74253b943a5434210b398b9432130b398b9433270b39893a470a3a043a031 3 4 (27694834796700) box12446_3_gram11 box12446_3_gram12
private theorem box12446_3_gram10_checked : box12446_3_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box12446_3_gram10_run box12446_3_gram10_left_eq box12446_3_gram10_right_eq box12446_3_gram11_checked box12446_3_gram12_checked

def box12446_3_gram6 : Tree 12 := .split 6 0xb943b364b06493a460434031 3 10 (-122010789872615) box12446_3_gram7 box12446_3_gram10
private theorem box12446_3_gram6_checked : box12446_3_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_3_gram6_run box12446_3_gram6_left_eq box12446_3_gram6_right_eq box12446_3_gram7_checked box12446_3_gram10_checked

private def box12446_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram5_right.bind (run row12446Orientation.signs 8 0x43606340432063b463a4425360434031))).map Grid.toRows)
private def box12446_3_gram13_run0 : Option (Grid 12) := box12446_3_gram13_run0Rows.map Grid.ofRows
private theorem box12446_3_gram13_run0_eq : (box12446_3_gram5_right.bind (run row12446Orientation.signs 8 0x43606340432063b463a4425360434031)) = box12446_3_gram13_run0 := by decide +kernel

private theorem box12446_3_gram13_run : box12446_3_gram5_right.bind (run row12446Orientation.signs 8 0x43606340432063b463a4425360434031) = box12446_3_gram13_run0 :=
  box12446_3_gram13_run0_eq

def box12446_3_gram13 : Tree 12 := .close 8 0x43606340432063b463a4425360434031
private theorem box12446_3_gram13_checked : box12446_3_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_3_gram13_run (by decide +kernel)

def box12446_3_gram5 : Tree 12 := .split 0 0x0 3 4 (38561404436758) box12446_3_gram6 box12446_3_gram13
private theorem box12446_3_gram5_checked : box12446_3_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_3_gram5_run box12446_3_gram5_left_eq box12446_3_gram5_right_eq box12446_3_gram6_checked box12446_3_gram13_checked

def box12446_3_gram3 : Tree 12 := .split 4 0x63a4a39460844031 3 10 (-139707612340337) box12446_3_gram4 box12446_3_gram5
private theorem box12446_3_gram3_checked : box12446_3_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_3_gram3_run box12446_3_gram3_left_eq box12446_3_gram3_right_eq box12446_3_gram4_checked box12446_3_gram5_checked

private def box12446_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram2_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_3_gram14_run0 : Option (Grid 12) := box12446_3_gram14_run0Rows.map Grid.ofRows
private theorem box12446_3_gram14_run0_eq : (box12446_3_gram2_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_3_gram14_run0 := by decide +kernel

private theorem box12446_3_gram14_run : box12446_3_gram2_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_3_gram14_run0 :=
  box12446_3_gram14_run0_eq

def box12446_3_gram14 : Tree 12 := .close 2 0x43204031
private theorem box12446_3_gram14_checked : box12446_3_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_3_gram14_run (by decide +kernel)

def box12446_3_gram2 : Tree 12 := .split 3 0x84a9a083a831 3 4 (60294543716875) box12446_3_gram3 box12446_3_gram14
private theorem box12446_3_gram2_checked : box12446_3_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_3_gram2_run box12446_3_gram2_left_eq box12446_3_gram2_right_eq box12446_3_gram3_checked box12446_3_gram14_checked

private theorem box12446_3_gram15_run : box12446_3_gram1_right.bind (run row12446Orientation.signs 0 0x0) = box12446_3_gram1_right :=
  run_from_zero row12446Orientation.signs 0 box12446_3_gram1_right

private def box12446_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram1_right 0 0 3 4 (60294543716875) false).map Grid.toRows)
private def box12446_3_gram15_left : Option (Grid 12) := box12446_3_gram15_leftRows.map Grid.ofRows
private theorem box12446_3_gram15_left_eq : splitChild? row12446Orientation.signs box12446_3_gram1_right 0 0 3 4 (60294543716875) false = box12446_3_gram15_left := by decide +kernel

private def box12446_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram1_right 0 0 3 4 (60294543716875) true).map Grid.toRows)
private def box12446_3_gram15_right : Option (Grid 12) := box12446_3_gram15_rightRows.map Grid.ofRows
private theorem box12446_3_gram15_right_eq : splitChild? row12446Orientation.signs box12446_3_gram1_right 0 0 3 4 (60294543716875) true = box12446_3_gram15_right := by decide +kernel

private theorem box12446_3_gram16_run : box12446_3_gram15_left.bind (run row12446Orientation.signs 0 0x0) = box12446_3_gram15_left :=
  run_from_zero row12446Orientation.signs 0 box12446_3_gram15_left

private def box12446_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram15_left 0 0 3 10 (-63585857711460) false).map Grid.toRows)
private def box12446_3_gram16_left : Option (Grid 12) := box12446_3_gram16_leftRows.map Grid.ofRows
private theorem box12446_3_gram16_left_eq : splitChild? row12446Orientation.signs box12446_3_gram15_left 0 0 3 10 (-63585857711460) false = box12446_3_gram16_left := by decide +kernel

private def box12446_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram15_left 0 0 3 10 (-63585857711460) true).map Grid.toRows)
private def box12446_3_gram16_right : Option (Grid 12) := box12446_3_gram16_rightRows.map Grid.ofRows
private theorem box12446_3_gram16_right_eq : splitChild? row12446Orientation.signs box12446_3_gram15_left 0 0 3 10 (-63585857711460) true = box12446_3_gram16_right := by decide +kernel

private def box12446_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram16_left.bind (run row12446Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12446_3_gram17_run0 : Option (Grid 12) := box12446_3_gram17_run0Rows.map Grid.ofRows
private theorem box12446_3_gram17_run0_eq : (box12446_3_gram16_left.bind (run row12446Orientation.signs 1 0xa083)) = box12446_3_gram17_run0 := by decide +kernel

private theorem box12446_3_gram17_run : box12446_3_gram16_left.bind (run row12446Orientation.signs 1 0xa083) = box12446_3_gram17_run0 :=
  box12446_3_gram17_run0_eq

private def box12446_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram17_run0 0 0 3 4 (38561404436758) false).map Grid.toRows)
private def box12446_3_gram17_left : Option (Grid 12) := box12446_3_gram17_leftRows.map Grid.ofRows
private theorem box12446_3_gram17_left_eq : splitChild? row12446Orientation.signs box12446_3_gram17_run0 0 0 3 4 (38561404436758) false = box12446_3_gram17_left := by decide +kernel

private def box12446_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram17_run0 0 0 3 4 (38561404436758) true).map Grid.toRows)
private def box12446_3_gram17_right : Option (Grid 12) := box12446_3_gram17_rightRows.map Grid.ofRows
private theorem box12446_3_gram17_right_eq : splitChild? row12446Orientation.signs box12446_3_gram17_run0 0 0 3 4 (38561404436758) true = box12446_3_gram17_right := by decide +kernel

private def box12446_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram17_left.bind (run row12446Orientation.signs 5 0x6084849393a463a44031))).map Grid.toRows)
private def box12446_3_gram18_run0 : Option (Grid 12) := box12446_3_gram18_run0Rows.map Grid.ofRows
private theorem box12446_3_gram18_run0_eq : (box12446_3_gram17_left.bind (run row12446Orientation.signs 5 0x6084849393a463a44031)) = box12446_3_gram18_run0 := by decide +kernel

private theorem box12446_3_gram18_run : box12446_3_gram17_left.bind (run row12446Orientation.signs 5 0x6084849393a463a44031) = box12446_3_gram18_run0 :=
  box12446_3_gram18_run0_eq

private def box12446_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram18_run0 0 0 3 10 (-83949912558176) false).map Grid.toRows)
private def box12446_3_gram18_left : Option (Grid 12) := box12446_3_gram18_leftRows.map Grid.ofRows
private theorem box12446_3_gram18_left_eq : splitChild? row12446Orientation.signs box12446_3_gram18_run0 0 0 3 10 (-83949912558176) false = box12446_3_gram18_left := by decide +kernel

private def box12446_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_3_gram18_run0 0 0 3 10 (-83949912558176) true).map Grid.toRows)
private def box12446_3_gram18_right : Option (Grid 12) := box12446_3_gram18_rightRows.map Grid.ofRows
private theorem box12446_3_gram18_right_eq : splitChild? row12446Orientation.signs box12446_3_gram18_run0 0 0 3 10 (-83949912558176) true = box12446_3_gram18_right := by decide +kernel

private def box12446_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram18_left.bind (run row12446Orientation.signs 32 0x312032a663b421a3324142b0b340a2302130b39842b632a6a27663b476a3b943b243b043b062b340b398b943b243b043b062b398b083b943b243604363a04210b39863b4b384b94332a0a2302130b398b943a03132a0a230b398a1948493b94391436043a03193a463a4a083a043))).map Grid.toRows)
private def box12446_3_gram19_run0 : Option (Grid 12) := box12446_3_gram19_run0Rows.map Grid.ofRows
private theorem box12446_3_gram19_run0_eq : (box12446_3_gram18_left.bind (run row12446Orientation.signs 32 0x312032a663b421a3324142b0b340a2302130b39842b632a6a27663b476a3b943b243b043b062b340b398b943b243b043b062b398b083b943b243604363a04210b39863b4b384b94332a0a2302130b398b943a03132a0a230b398a1948493b94391436043a03193a463a4a083a043)) = box12446_3_gram19_run0 := by decide +kernel

private def box12446_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram19_run0.bind (run row12446Orientation.signs 23 0x312032a663b421a3324142b0b340a2302130b39842b632a6a27663b476a3b943b243b043b062b340b398b943b243))).map Grid.toRows)
private def box12446_3_gram19_run32 : Option (Grid 12) := box12446_3_gram19_run32Rows.map Grid.ofRows
private theorem box12446_3_gram19_run32_eq : (box12446_3_gram19_run0.bind (run row12446Orientation.signs 23 0x312032a663b421a3324142b0b340a2302130b39842b632a6a27663b476a3b943b243b043b062b340b398b943b243)) = box12446_3_gram19_run32 := by decide +kernel

private theorem box12446_3_gram19_run : box12446_3_gram18_left.bind (run row12446Orientation.signs 55 0x312032a663b421a3324142b0b340a2302130b39842b632a6a27663b476a3b943b243b043b062b340b398b943b243b043b062b398b083b943b243604363a04210b39863b4b384b94332a0a2302130b398b943a03132a0a230b398a1948493b94391436043a03193a463a4a083a043) = box12446_3_gram19_run32 :=
  run_from_eq row12446Orientation.signs 32 23 0x312032a663b421a3324142b0b340a2302130b39842b632a6a27663b476a3b943b243b043b062b340b398b943b243b043b062b398b083b943b243604363a04210b39863b4b384b94332a0a2302130b398b943a03132a0a230b398a1948493b94391436043a03193a463a4a083a043 box12446_3_gram19_run0_eq (box12446_3_gram19_run32_eq)

def box12446_3_gram19 : Tree 12 := .close 55 0x312032a663b421a3324142b0b340a2302130b39842b632a6a27663b476a3b943b243b043b062b340b398b943b243b043b062b398b083b943b243604363a04210b39863b4b384b94332a0a2302130b398b943a03132a0a230b398a1948493b94391436043a03193a463a4a083a043
private theorem box12446_3_gram19_checked : box12446_3_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box12446_3_gram19_run (by decide +kernel)

private def box12446_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram18_right.bind (run row12446Orientation.signs 11 0x32a663b4b384849363a032a0a230b39893a4a043a031))).map Grid.toRows)
private def box12446_3_gram20_run0 : Option (Grid 12) := box12446_3_gram20_run0Rows.map Grid.ofRows
private theorem box12446_3_gram20_run0_eq : (box12446_3_gram18_right.bind (run row12446Orientation.signs 11 0x32a663b4b384849363a032a0a230b39893a4a043a031)) = box12446_3_gram20_run0 := by decide +kernel

private theorem box12446_3_gram20_run : box12446_3_gram18_right.bind (run row12446Orientation.signs 11 0x32a663b4b384849363a032a0a230b39893a4a043a031) = box12446_3_gram20_run0 :=
  box12446_3_gram20_run0_eq

def box12446_3_gram20 : Tree 12 := .close 11 0x32a663b4b384849363a032a0a230b39893a4a043a031
private theorem box12446_3_gram20_checked : box12446_3_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box12446_3_gram20_run (by decide +kernel)

def box12446_3_gram18 : Tree 12 := .split 5 0x6084849393a463a44031 3 10 (-83949912558176) box12446_3_gram19 box12446_3_gram20
private theorem box12446_3_gram18_checked : box12446_3_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box12446_3_gram18_run box12446_3_gram18_left_eq box12446_3_gram18_right_eq box12446_3_gram19_checked box12446_3_gram20_checked

private def box12446_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram17_right.bind (run row12446Orientation.signs 11 0x32b4b364b26463424231324021404320421063a44031))).map Grid.toRows)
private def box12446_3_gram21_run0 : Option (Grid 12) := box12446_3_gram21_run0Rows.map Grid.ofRows
private theorem box12446_3_gram21_run0_eq : (box12446_3_gram17_right.bind (run row12446Orientation.signs 11 0x32b4b364b26463424231324021404320421063a44031)) = box12446_3_gram21_run0 := by decide +kernel

private theorem box12446_3_gram21_run : box12446_3_gram17_right.bind (run row12446Orientation.signs 11 0x32b4b364b26463424231324021404320421063a44031) = box12446_3_gram21_run0 :=
  box12446_3_gram21_run0_eq

def box12446_3_gram21 : Tree 12 := .close 11 0x32b4b364b26463424231324021404320421063a44031
private theorem box12446_3_gram21_checked : box12446_3_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box12446_3_gram21_run (by decide +kernel)

def box12446_3_gram17 : Tree 12 := .split 1 0xa083 3 4 (38561404436758) box12446_3_gram18 box12446_3_gram21
private theorem box12446_3_gram17_checked : box12446_3_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box12446_3_gram17_run box12446_3_gram17_left_eq box12446_3_gram17_right_eq box12446_3_gram18_checked box12446_3_gram21_checked

private def box12446_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram16_right.bind (run row12446Orientation.signs 11 0xa27676a2a2317621723021306120321021a370a3a031))).map Grid.toRows)
private def box12446_3_gram22_run0 : Option (Grid 12) := box12446_3_gram22_run0Rows.map Grid.ofRows
private theorem box12446_3_gram22_run0_eq : (box12446_3_gram16_right.bind (run row12446Orientation.signs 11 0xa27676a2a2317621723021306120321021a370a3a031)) = box12446_3_gram22_run0 := by decide +kernel

private theorem box12446_3_gram22_run : box12446_3_gram16_right.bind (run row12446Orientation.signs 11 0xa27676a2a2317621723021306120321021a370a3a031) = box12446_3_gram22_run0 :=
  box12446_3_gram22_run0_eq

def box12446_3_gram22 : Tree 12 := .close 11 0xa27676a2a2317621723021306120321021a370a3a031
private theorem box12446_3_gram22_checked : box12446_3_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box12446_3_gram22_run (by decide +kernel)

def box12446_3_gram16 : Tree 12 := .split 0 0x0 3 10 (-63585857711460) box12446_3_gram17 box12446_3_gram22
private theorem box12446_3_gram16_checked : box12446_3_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_3_gram16_run box12446_3_gram16_left_eq box12446_3_gram16_right_eq box12446_3_gram17_checked box12446_3_gram22_checked

private def box12446_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram15_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_3_gram23_run0 : Option (Grid 12) := box12446_3_gram23_run0Rows.map Grid.ofRows
private theorem box12446_3_gram23_run0_eq : (box12446_3_gram15_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_3_gram23_run0 := by decide +kernel

private theorem box12446_3_gram23_run : box12446_3_gram15_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_3_gram23_run0 :=
  box12446_3_gram23_run0_eq

def box12446_3_gram23 : Tree 12 := .close 2 0x43204031
private theorem box12446_3_gram23_checked : box12446_3_gram23.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_3_gram23_run (by decide +kernel)

def box12446_3_gram15 : Tree 12 := .split 0 0x0 3 4 (60294543716875) box12446_3_gram16 box12446_3_gram23
private theorem box12446_3_gram15_checked : box12446_3_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_3_gram15_run box12446_3_gram15_left_eq box12446_3_gram15_right_eq box12446_3_gram16_checked box12446_3_gram23_checked

def box12446_3_gram1 : Tree 12 := .split 0 0x0 3 10 (-104313967404892) box12446_3_gram2 box12446_3_gram15
private theorem box12446_3_gram1_checked : box12446_3_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_3_gram1_run box12446_3_gram1_left_eq box12446_3_gram1_right_eq box12446_3_gram2_checked box12446_3_gram15_checked

private def box12446_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_3_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_3_gram24_run0 : Option (Grid 12) := box12446_3_gram24_run0Rows.map Grid.ofRows
private theorem box12446_3_gram24_run0_eq : (box12446_3_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_3_gram24_run0 := by decide +kernel

private theorem box12446_3_gram24_run : box12446_3_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_3_gram24_run0 :=
  box12446_3_gram24_run0_eq

def box12446_3_gram24 : Tree 12 := .close 1 0x3041
private theorem box12446_3_gram24_checked : box12446_3_gram24.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_3_gram24_run (by decide +kernel)

def box12446_3_gram0 : Tree 12 := .split 6 0x2130a27663b461a4a0723270 3 4 (103760822277108) box12446_3_gram1 box12446_3_gram24
private theorem box12446_3_gram0_checked : box12446_3_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_3_start = true :=
  Tree.checkToFrom_split_eq box12446_3_gram0_run box12446_3_gram0_left_eq box12446_3_gram0_right_eq box12446_3_gram1_checked box12446_3_gram24_checked

def box12446_3 : CoherenceTree 12 := .box box12446_3_gram0

theorem box12446_3_checked : box12446_3.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12446_3_gram0)
    box12446_3_start_eq box12446_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
