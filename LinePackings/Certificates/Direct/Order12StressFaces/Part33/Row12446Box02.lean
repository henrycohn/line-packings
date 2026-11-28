module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12446_2_start : Option (Grid 12) := box12446_2_startRows.map Grid.ofRows
private theorem box12446_2_start_eq : (some (angleStart row12446Pattern row12446Cuts (204526754952379, 204896190859312))) = box12446_2_start := by decide +kernel

private def box12446_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_start.bind (run row12446Orientation.signs 8 0x213092a7a27663b461a4a372a0723270))).map Grid.toRows)
private def box12446_2_gram0_run0 : Option (Grid 12) := box12446_2_gram0_run0Rows.map Grid.ofRows
private theorem box12446_2_gram0_run0_eq : (box12446_2_start.bind (run row12446Orientation.signs 8 0x213092a7a27663b461a4a372a0723270)) = box12446_2_gram0_run0 := by decide +kernel

private theorem box12446_2_gram0_run : box12446_2_start.bind (run row12446Orientation.signs 8 0x213092a7a27663b461a4a372a0723270) = box12446_2_gram0_run0 :=
  box12446_2_gram0_run0_eq

private def box12446_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram0_run0 0 0 3 4 (103629267156896) false).map Grid.toRows)
private def box12446_2_gram0_left : Option (Grid 12) := box12446_2_gram0_leftRows.map Grid.ofRows
private theorem box12446_2_gram0_left_eq : splitChild? row12446Orientation.signs box12446_2_gram0_run0 0 0 3 4 (103629267156896) false = box12446_2_gram0_left := by decide +kernel

private def box12446_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram0_run0 0 0 3 4 (103629267156896) true).map Grid.toRows)
private def box12446_2_gram0_right : Option (Grid 12) := box12446_2_gram0_rightRows.map Grid.ofRows
private theorem box12446_2_gram0_right_eq : splitChild? row12446Orientation.signs box12446_2_gram0_run0 0 0 3 4 (103629267156896) true = box12446_2_gram0_right := by decide +kernel

private theorem box12446_2_gram1_run : box12446_2_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_2_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_2_gram0_left

private def box12446_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram0_left 0 0 3 10 (-104203303537462) false).map Grid.toRows)
private def box12446_2_gram1_left : Option (Grid 12) := box12446_2_gram1_leftRows.map Grid.ofRows
private theorem box12446_2_gram1_left_eq : splitChild? row12446Orientation.signs box12446_2_gram0_left 0 0 3 10 (-104203303537462) false = box12446_2_gram1_left := by decide +kernel

private def box12446_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram0_left 0 0 3 10 (-104203303537462) true).map Grid.toRows)
private def box12446_2_gram1_right : Option (Grid 12) := box12446_2_gram1_rightRows.map Grid.ofRows
private theorem box12446_2_gram1_right_eq : splitChild? row12446Orientation.signs box12446_2_gram0_left 0 0 3 10 (-104203303537462) true = box12446_2_gram1_right := by decide +kernel

private def box12446_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831))).map Grid.toRows)
private def box12446_2_gram2_run0 : Option (Grid 12) := box12446_2_gram2_run0Rows.map Grid.ofRows
private theorem box12446_2_gram2_run0_eq : (box12446_2_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831)) = box12446_2_gram2_run0 := by decide +kernel

private theorem box12446_2_gram2_run : box12446_2_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831) = box12446_2_gram2_run0 :=
  box12446_2_gram2_run0_eq

private def box12446_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram2_run0 0 0 3 4 (59691398540391) false).map Grid.toRows)
private def box12446_2_gram2_left : Option (Grid 12) := box12446_2_gram2_leftRows.map Grid.ofRows
private theorem box12446_2_gram2_left_eq : splitChild? row12446Orientation.signs box12446_2_gram2_run0 0 0 3 4 (59691398540391) false = box12446_2_gram2_left := by decide +kernel

private def box12446_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram2_run0 0 0 3 4 (59691398540391) true).map Grid.toRows)
private def box12446_2_gram2_right : Option (Grid 12) := box12446_2_gram2_rightRows.map Grid.ofRows
private theorem box12446_2_gram2_right_eq : splitChild? row12446Orientation.signs box12446_2_gram2_run0 0 0 3 4 (59691398540391) true = box12446_2_gram2_right := by decide +kernel

private def box12446_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031))).map Grid.toRows)
private def box12446_2_gram3_run0 : Option (Grid 12) := box12446_2_gram3_run0Rows.map Grid.ofRows
private theorem box12446_2_gram3_run0_eq : (box12446_2_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031)) = box12446_2_gram3_run0 := by decide +kernel

private theorem box12446_2_gram3_run : box12446_2_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031) = box12446_2_gram3_run0 :=
  box12446_2_gram3_run0_eq

private def box12446_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram3_run0 0 0 3 10 (-140380095312482) false).map Grid.toRows)
private def box12446_2_gram3_left : Option (Grid 12) := box12446_2_gram3_leftRows.map Grid.ofRows
private theorem box12446_2_gram3_left_eq : splitChild? row12446Orientation.signs box12446_2_gram3_run0 0 0 3 10 (-140380095312482) false = box12446_2_gram3_left := by decide +kernel

private def box12446_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram3_run0 0 0 3 10 (-140380095312482) true).map Grid.toRows)
private def box12446_2_gram3_right : Option (Grid 12) := box12446_2_gram3_rightRows.map Grid.ofRows
private theorem box12446_2_gram3_right_eq : splitChild? row12446Orientation.signs box12446_2_gram3_run0 0 0 3 10 (-140380095312482) true = box12446_2_gram3_right := by decide +kernel

private def box12446_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram3_left.bind (run row12446Orientation.signs 23 0xba212130321021bab1a8a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543))).map Grid.toRows)
private def box12446_2_gram4_run0 : Option (Grid 12) := box12446_2_gram4_run0Rows.map Grid.ofRows
private theorem box12446_2_gram4_run0_eq : (box12446_2_gram3_left.bind (run row12446Orientation.signs 23 0xba212130321021bab1a8a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543)) = box12446_2_gram4_run0 := by decide +kernel

private theorem box12446_2_gram4_run : box12446_2_gram3_left.bind (run row12446Orientation.signs 23 0xba212130321021bab1a8a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543) = box12446_2_gram4_run0 :=
  box12446_2_gram4_run0_eq

def box12446_2_gram4 : Tree 12 := .close 23 0xba212130321021bab1a8a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543
private theorem box12446_2_gram4_checked : box12446_2_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_2_gram4_run (by decide +kernel)

private theorem box12446_2_gram5_run : box12446_2_gram3_right.bind (run row12446Orientation.signs 0 0x0) = box12446_2_gram3_right :=
  run_from_zero row12446Orientation.signs 0 box12446_2_gram3_right

private def box12446_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram3_right 0 0 3 4 (37722464232138) false).map Grid.toRows)
private def box12446_2_gram5_left : Option (Grid 12) := box12446_2_gram5_leftRows.map Grid.ofRows
private theorem box12446_2_gram5_left_eq : splitChild? row12446Orientation.signs box12446_2_gram3_right 0 0 3 4 (37722464232138) false = box12446_2_gram5_left := by decide +kernel

private def box12446_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram3_right 0 0 3 4 (37722464232138) true).map Grid.toRows)
private def box12446_2_gram5_right : Option (Grid 12) := box12446_2_gram5_rightRows.map Grid.ofRows
private theorem box12446_2_gram5_right_eq : splitChild? row12446Orientation.signs box12446_2_gram3_right 0 0 3 4 (37722464232138) true = box12446_2_gram5_right := by decide +kernel

private def box12446_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram5_left.bind (run row12446Orientation.signs 7 0xb943b364b06493a463a460434031))).map Grid.toRows)
private def box12446_2_gram6_run0 : Option (Grid 12) := box12446_2_gram6_run0Rows.map Grid.ofRows
private theorem box12446_2_gram6_run0_eq : (box12446_2_gram5_left.bind (run row12446Orientation.signs 7 0xb943b364b06493a463a460434031)) = box12446_2_gram6_run0 := by decide +kernel

private theorem box12446_2_gram6_run : box12446_2_gram5_left.bind (run row12446Orientation.signs 7 0xb943b364b06493a463a460434031) = box12446_2_gram6_run0 :=
  box12446_2_gram6_run0_eq

private def box12446_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram6_run0 0 0 3 10 (-122291699424972) false).map Grid.toRows)
private def box12446_2_gram6_left : Option (Grid 12) := box12446_2_gram6_leftRows.map Grid.ofRows
private theorem box12446_2_gram6_left_eq : splitChild? row12446Orientation.signs box12446_2_gram6_run0 0 0 3 10 (-122291699424972) false = box12446_2_gram6_left := by decide +kernel

private def box12446_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram6_run0 0 0 3 10 (-122291699424972) true).map Grid.toRows)
private def box12446_2_gram6_right : Option (Grid 12) := box12446_2_gram6_rightRows.map Grid.ofRows
private theorem box12446_2_gram6_right_eq : splitChild? row12446Orientation.signs box12446_2_gram6_run0 0 0 3 10 (-122291699424972) true = box12446_2_gram6_right := by decide +kernel

private def box12446_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram6_left.bind (run row12446Orientation.signs 6 0x2130b364327093a463a470a3))).map Grid.toRows)
private def box12446_2_gram7_run0 : Option (Grid 12) := box12446_2_gram7_run0Rows.map Grid.ofRows
private theorem box12446_2_gram7_run0_eq : (box12446_2_gram6_left.bind (run row12446Orientation.signs 6 0x2130b364327093a463a470a3)) = box12446_2_gram7_run0 := by decide +kernel

private theorem box12446_2_gram7_run : box12446_2_gram6_left.bind (run row12446Orientation.signs 6 0x2130b364327093a463a470a3) = box12446_2_gram7_run0 :=
  box12446_2_gram7_run0_eq

private def box12446_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram7_run0 0 0 3 4 (26737997078012) false).map Grid.toRows)
private def box12446_2_gram7_left : Option (Grid 12) := box12446_2_gram7_leftRows.map Grid.ofRows
private theorem box12446_2_gram7_left_eq : splitChild? row12446Orientation.signs box12446_2_gram7_run0 0 0 3 4 (26737997078012) false = box12446_2_gram7_left := by decide +kernel

private def box12446_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram7_run0 0 0 3 4 (26737997078012) true).map Grid.toRows)
private def box12446_2_gram7_right : Option (Grid 12) := box12446_2_gram7_rightRows.map Grid.ofRows
private theorem box12446_2_gram7_right_eq : splitChild? row12446Orientation.signs box12446_2_gram7_run0 0 0 3 4 (26737997078012) true = box12446_2_gram7_right := by decide +kernel

private def box12446_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram7_left.bind (run row12446Orientation.signs 22 0x42b3b4834253b243b3523240b39853a742b684934253b943a543b24332404210b39853a793a4b943a5434031))).map Grid.toRows)
private def box12446_2_gram8_run0 : Option (Grid 12) := box12446_2_gram8_run0Rows.map Grid.ofRows
private theorem box12446_2_gram8_run0_eq : (box12446_2_gram7_left.bind (run row12446Orientation.signs 22 0x42b3b4834253b243b3523240b39853a742b684934253b943a543b24332404210b39853a793a4b943a5434031)) = box12446_2_gram8_run0 := by decide +kernel

private theorem box12446_2_gram8_run : box12446_2_gram7_left.bind (run row12446Orientation.signs 22 0x42b3b4834253b243b3523240b39853a742b684934253b943a543b24332404210b39853a793a4b943a5434031) = box12446_2_gram8_run0 :=
  box12446_2_gram8_run0_eq

def box12446_2_gram8 : Tree 12 := .close 22 0x42b3b4834253b243b3523240b39853a742b684934253b943a543b24332404210b39853a793a4b943a5434031
private theorem box12446_2_gram8_checked : box12446_2_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box12446_2_gram8_run (by decide +kernel)

private def box12446_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031))).map Grid.toRows)
private def box12446_2_gram9_run0 : Option (Grid 12) := box12446_2_gram9_run0Rows.map Grid.ofRows
private theorem box12446_2_gram9_run0_eq : (box12446_2_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031)) = box12446_2_gram9_run0 := by decide +kernel

private theorem box12446_2_gram9_run : box12446_2_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031) = box12446_2_gram9_run0 :=
  box12446_2_gram9_run0_eq

def box12446_2_gram9 : Tree 12 := .close 4 0x643063a460434031
private theorem box12446_2_gram9_checked : box12446_2_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box12446_2_gram9_run (by decide +kernel)

def box12446_2_gram7 : Tree 12 := .split 6 0x2130b364327093a463a470a3 3 4 (26737997078012) box12446_2_gram8 box12446_2_gram9
private theorem box12446_2_gram7_checked : box12446_2_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box12446_2_gram7_run box12446_2_gram7_left_eq box12446_2_gram7_right_eq box12446_2_gram8_checked box12446_2_gram9_checked

private def box12446_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram6_right.bind (run row12446Orientation.signs 32 0x3120219792a6a27632b576a39643b2a1a2719271762161302130b39832b563b460b4b183ba43b943b243b1438143b043b340b39853a7b943b062b340b398b943a543b243b062b340b39853a760b4b943a543b243b043b062b39853a7b943a543b2434210b39853a7b943a5432130b3984253b9433270b39893a470a3a043a031))).map Grid.toRows)
private def box12446_2_gram10_run0 : Option (Grid 12) := box12446_2_gram10_run0Rows.map Grid.ofRows
private theorem box12446_2_gram10_run0_eq : (box12446_2_gram6_right.bind (run row12446Orientation.signs 32 0x3120219792a6a27632b576a39643b2a1a2719271762161302130b39832b563b460b4b183ba43b943b243b1438143b043b340b39853a7b943b062b340b398b943a543b243b062b340b39853a760b4b943a543b243b043b062b39853a7b943a543b2434210b39853a7b943a5432130b3984253b9433270b39893a470a3a043a031)) = box12446_2_gram10_run0 := by decide +kernel

private def box12446_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram10_run0.bind (run row12446Orientation.signs 32 0x3120219792a6a27632b576a39643b2a1a2719271762161302130b39832b563b460b4b183ba43b943b243b1438143b043b340b39853a7b943b062b340b398b943))).map Grid.toRows)
private def box12446_2_gram10_run32 : Option (Grid 12) := box12446_2_gram10_run32Rows.map Grid.ofRows
private theorem box12446_2_gram10_run32_eq : (box12446_2_gram10_run0.bind (run row12446Orientation.signs 32 0x3120219792a6a27632b576a39643b2a1a2719271762161302130b39832b563b460b4b183ba43b943b243b1438143b043b340b39853a7b943b062b340b398b943)) = box12446_2_gram10_run32 := by decide +kernel

private theorem box12446_2_gram10_run : box12446_2_gram6_right.bind (run row12446Orientation.signs 64 0x3120219792a6a27632b576a39643b2a1a2719271762161302130b39832b563b460b4b183ba43b943b243b1438143b043b340b39853a7b943b062b340b398b943a543b243b062b340b39853a760b4b943a543b243b043b062b39853a7b943a543b2434210b39853a7b943a5432130b3984253b9433270b39893a470a3a043a031) = box12446_2_gram10_run32 :=
  run_from_eq row12446Orientation.signs 32 32 0x3120219792a6a27632b576a39643b2a1a2719271762161302130b39832b563b460b4b183ba43b943b243b1438143b043b340b39853a7b943b062b340b398b943a543b243b062b340b39853a760b4b943a543b243b043b062b39853a7b943a543b2434210b39853a7b943a5432130b3984253b9433270b39893a470a3a043a031 box12446_2_gram10_run0_eq (box12446_2_gram10_run32_eq)

def box12446_2_gram10 : Tree 12 := .close 64 0x3120219792a6a27632b576a39643b2a1a2719271762161302130b39832b563b460b4b183ba43b943b243b1438143b043b340b39853a7b943b062b340b398b943a543b243b062b340b39853a760b4b943a543b243b043b062b39853a7b943a543b2434210b39853a7b943a5432130b3984253b9433270b39893a470a3a043a031
private theorem box12446_2_gram10_checked : box12446_2_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box12446_2_gram10_run (by decide +kernel)

def box12446_2_gram6 : Tree 12 := .split 7 0xb943b364b06493a463a460434031 3 10 (-122291699424972) box12446_2_gram7 box12446_2_gram10
private theorem box12446_2_gram6_checked : box12446_2_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_2_gram6_run box12446_2_gram6_left_eq box12446_2_gram6_right_eq box12446_2_gram7_checked box12446_2_gram10_checked

private def box12446_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram5_right.bind (run row12446Orientation.signs 10 0x4062423140313240214043204210425360434031))).map Grid.toRows)
private def box12446_2_gram11_run0 : Option (Grid 12) := box12446_2_gram11_run0Rows.map Grid.ofRows
private theorem box12446_2_gram11_run0_eq : (box12446_2_gram5_right.bind (run row12446Orientation.signs 10 0x4062423140313240214043204210425360434031)) = box12446_2_gram11_run0 := by decide +kernel

private theorem box12446_2_gram11_run : box12446_2_gram5_right.bind (run row12446Orientation.signs 10 0x4062423140313240214043204210425360434031) = box12446_2_gram11_run0 :=
  box12446_2_gram11_run0_eq

def box12446_2_gram11 : Tree 12 := .close 10 0x4062423140313240214043204210425360434031
private theorem box12446_2_gram11_checked : box12446_2_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_2_gram11_run (by decide +kernel)

def box12446_2_gram5 : Tree 12 := .split 0 0x0 3 4 (37722464232138) box12446_2_gram6 box12446_2_gram11
private theorem box12446_2_gram5_checked : box12446_2_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_2_gram5_run box12446_2_gram5_left_eq box12446_2_gram5_right_eq box12446_2_gram6_checked box12446_2_gram11_checked

def box12446_2_gram3 : Tree 12 := .split 4 0x63a4a39460844031 3 10 (-140380095312482) box12446_2_gram4 box12446_2_gram5
private theorem box12446_2_gram3_checked : box12446_2_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_2_gram3_run box12446_2_gram3_left_eq box12446_2_gram3_right_eq box12446_2_gram4_checked box12446_2_gram5_checked

private def box12446_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram2_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_2_gram12_run0 : Option (Grid 12) := box12446_2_gram12_run0Rows.map Grid.ofRows
private theorem box12446_2_gram12_run0_eq : (box12446_2_gram2_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_2_gram12_run0 := by decide +kernel

private theorem box12446_2_gram12_run : box12446_2_gram2_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_2_gram12_run0 :=
  box12446_2_gram12_run0_eq

def box12446_2_gram12 : Tree 12 := .close 2 0x43204031
private theorem box12446_2_gram12_checked : box12446_2_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_2_gram12_run (by decide +kernel)

def box12446_2_gram2 : Tree 12 := .split 3 0x84a9a083a831 3 4 (59691398540391) box12446_2_gram3 box12446_2_gram12
private theorem box12446_2_gram2_checked : box12446_2_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_2_gram2_run box12446_2_gram2_left_eq box12446_2_gram2_right_eq box12446_2_gram3_checked box12446_2_gram12_checked

private theorem box12446_2_gram13_run : box12446_2_gram1_right.bind (run row12446Orientation.signs 0 0x0) = box12446_2_gram1_right :=
  run_from_zero row12446Orientation.signs 0 box12446_2_gram1_right

private def box12446_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram1_right 0 0 3 4 (59691398540391) false).map Grid.toRows)
private def box12446_2_gram13_left : Option (Grid 12) := box12446_2_gram13_leftRows.map Grid.ofRows
private theorem box12446_2_gram13_left_eq : splitChild? row12446Orientation.signs box12446_2_gram1_right 0 0 3 4 (59691398540391) false = box12446_2_gram13_left := by decide +kernel

private def box12446_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram1_right 0 0 3 4 (59691398540391) true).map Grid.toRows)
private def box12446_2_gram13_right : Option (Grid 12) := box12446_2_gram13_rightRows.map Grid.ofRows
private theorem box12446_2_gram13_right_eq : splitChild? row12446Orientation.signs box12446_2_gram1_right 0 0 3 4 (59691398540391) true = box12446_2_gram13_right := by decide +kernel

private theorem box12446_2_gram14_run : box12446_2_gram13_left.bind (run row12446Orientation.signs 0 0x0) = box12446_2_gram13_left :=
  run_from_zero row12446Orientation.signs 0 box12446_2_gram13_left

private def box12446_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram13_left 0 0 3 10 (-62615200629803) false).map Grid.toRows)
private def box12446_2_gram14_left : Option (Grid 12) := box12446_2_gram14_leftRows.map Grid.ofRows
private theorem box12446_2_gram14_left_eq : splitChild? row12446Orientation.signs box12446_2_gram13_left 0 0 3 10 (-62615200629803) false = box12446_2_gram14_left := by decide +kernel

private def box12446_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram13_left 0 0 3 10 (-62615200629803) true).map Grid.toRows)
private def box12446_2_gram14_right : Option (Grid 12) := box12446_2_gram14_rightRows.map Grid.ofRows
private theorem box12446_2_gram14_right_eq : splitChild? row12446Orientation.signs box12446_2_gram13_left 0 0 3 10 (-62615200629803) true = box12446_2_gram14_right := by decide +kernel

private def box12446_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram14_left.bind (run row12446Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12446_2_gram15_run0 : Option (Grid 12) := box12446_2_gram15_run0Rows.map Grid.ofRows
private theorem box12446_2_gram15_run0_eq : (box12446_2_gram14_left.bind (run row12446Orientation.signs 1 0xa083)) = box12446_2_gram15_run0 := by decide +kernel

private theorem box12446_2_gram15_run : box12446_2_gram14_left.bind (run row12446Orientation.signs 1 0xa083) = box12446_2_gram15_run0 :=
  box12446_2_gram15_run0_eq

private def box12446_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram15_run0 0 0 3 4 (37722464232138) false).map Grid.toRows)
private def box12446_2_gram15_left : Option (Grid 12) := box12446_2_gram15_leftRows.map Grid.ofRows
private theorem box12446_2_gram15_left_eq : splitChild? row12446Orientation.signs box12446_2_gram15_run0 0 0 3 4 (37722464232138) false = box12446_2_gram15_left := by decide +kernel

private def box12446_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram15_run0 0 0 3 4 (37722464232138) true).map Grid.toRows)
private def box12446_2_gram15_right : Option (Grid 12) := box12446_2_gram15_rightRows.map Grid.ofRows
private theorem box12446_2_gram15_right_eq : splitChild? row12446Orientation.signs box12446_2_gram15_run0 0 0 3 4 (37722464232138) true = box12446_2_gram15_right := by decide +kernel

private def box12446_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031))).map Grid.toRows)
private def box12446_2_gram16_run0 : Option (Grid 12) := box12446_2_gram16_run0Rows.map Grid.ofRows
private theorem box12446_2_gram16_run0_eq : (box12446_2_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031)) = box12446_2_gram16_run0 := by decide +kernel

private theorem box12446_2_gram16_run : box12446_2_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031) = box12446_2_gram16_run0 :=
  box12446_2_gram16_run0_eq

private def box12446_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram16_run0 0 0 3 10 (-83409252083633) false).map Grid.toRows)
private def box12446_2_gram16_left : Option (Grid 12) := box12446_2_gram16_leftRows.map Grid.ofRows
private theorem box12446_2_gram16_left_eq : splitChild? row12446Orientation.signs box12446_2_gram16_run0 0 0 3 10 (-83409252083633) false = box12446_2_gram16_left := by decide +kernel

private def box12446_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_2_gram16_run0 0 0 3 10 (-83409252083633) true).map Grid.toRows)
private def box12446_2_gram16_right : Option (Grid 12) := box12446_2_gram16_rightRows.map Grid.ofRows
private theorem box12446_2_gram16_right_eq : splitChild? row12446Orientation.signs box12446_2_gram16_run0 0 0 3 10 (-83409252083633) true = box12446_2_gram16_right := by decide +kernel

private def box12446_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram16_left.bind (run row12446Orientation.signs 30 0xb43242a132a13241a2302130b39832a663b4b943b398a27676a3b94363a032a0a23063b4b3846084a031b39886b4a1948493b943914393a4a083a043))).map Grid.toRows)
private def box12446_2_gram17_run0 : Option (Grid 12) := box12446_2_gram17_run0Rows.map Grid.ofRows
private theorem box12446_2_gram17_run0_eq : (box12446_2_gram16_left.bind (run row12446Orientation.signs 30 0xb43242a132a13241a2302130b39832a663b4b943b398a27676a3b94363a032a0a23063b4b3846084a031b39886b4a1948493b943914393a4a083a043)) = box12446_2_gram17_run0 := by decide +kernel

private theorem box12446_2_gram17_run : box12446_2_gram16_left.bind (run row12446Orientation.signs 30 0xb43242a132a13241a2302130b39832a663b4b943b398a27676a3b94363a032a0a23063b4b3846084a031b39886b4a1948493b943914393a4a083a043) = box12446_2_gram17_run0 :=
  box12446_2_gram17_run0_eq

def box12446_2_gram17 : Tree 12 := .close 30 0xb43242a132a13241a2302130b39832a663b4b943b398a27676a3b94363a032a0a23063b4b3846084a031b39886b4a1948493b943914393a4a083a043
private theorem box12446_2_gram17_checked : box12446_2_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box12446_2_gram17_run (by decide +kernel)

private def box12446_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram16_right.bind (run row12446Orientation.signs 11 0x32a663b4b384849363a032a0a230b39893a4a043a031))).map Grid.toRows)
private def box12446_2_gram18_run0 : Option (Grid 12) := box12446_2_gram18_run0Rows.map Grid.ofRows
private theorem box12446_2_gram18_run0_eq : (box12446_2_gram16_right.bind (run row12446Orientation.signs 11 0x32a663b4b384849363a032a0a230b39893a4a043a031)) = box12446_2_gram18_run0 := by decide +kernel

private theorem box12446_2_gram18_run : box12446_2_gram16_right.bind (run row12446Orientation.signs 11 0x32a663b4b384849363a032a0a230b39893a4a043a031) = box12446_2_gram18_run0 :=
  box12446_2_gram18_run0_eq

def box12446_2_gram18 : Tree 12 := .close 11 0x32a663b4b384849363a032a0a230b39893a4a043a031
private theorem box12446_2_gram18_checked : box12446_2_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box12446_2_gram18_run (by decide +kernel)

def box12446_2_gram16 : Tree 12 := .split 2 0x63a44031 3 10 (-83409252083633) box12446_2_gram17 box12446_2_gram18
private theorem box12446_2_gram16_checked : box12446_2_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_2_gram16_run box12446_2_gram16_left_eq box12446_2_gram16_right_eq box12446_2_gram17_checked box12446_2_gram18_checked

private def box12446_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram15_right.bind (run row12446Orientation.signs 12 0xb264b243b36263424231324021404320421063a442534031))).map Grid.toRows)
private def box12446_2_gram19_run0 : Option (Grid 12) := box12446_2_gram19_run0Rows.map Grid.ofRows
private theorem box12446_2_gram19_run0_eq : (box12446_2_gram15_right.bind (run row12446Orientation.signs 12 0xb264b243b36263424231324021404320421063a442534031)) = box12446_2_gram19_run0 := by decide +kernel

private theorem box12446_2_gram19_run : box12446_2_gram15_right.bind (run row12446Orientation.signs 12 0xb264b243b36263424231324021404320421063a442534031) = box12446_2_gram19_run0 :=
  box12446_2_gram19_run0_eq

def box12446_2_gram19 : Tree 12 := .close 12 0xb264b243b36263424231324021404320421063a442534031
private theorem box12446_2_gram19_checked : box12446_2_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_2_gram19_run (by decide +kernel)

def box12446_2_gram15 : Tree 12 := .split 1 0xa083 3 4 (37722464232138) box12446_2_gram16 box12446_2_gram19
private theorem box12446_2_gram15_checked : box12446_2_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box12446_2_gram15_run box12446_2_gram15_left_eq box12446_2_gram15_right_eq box12446_2_gram16_checked box12446_2_gram19_checked

private def box12446_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram14_right.bind (run row12446Orientation.signs 16 0x726474a372a342a3a27376a2a372743232a1a23172302130321021a370a3a031))).map Grid.toRows)
private def box12446_2_gram20_run0 : Option (Grid 12) := box12446_2_gram20_run0Rows.map Grid.ofRows
private theorem box12446_2_gram20_run0_eq : (box12446_2_gram14_right.bind (run row12446Orientation.signs 16 0x726474a372a342a3a27376a2a372743232a1a23172302130321021a370a3a031)) = box12446_2_gram20_run0 := by decide +kernel

private theorem box12446_2_gram20_run : box12446_2_gram14_right.bind (run row12446Orientation.signs 16 0x726474a372a342a3a27376a2a372743232a1a23172302130321021a370a3a031) = box12446_2_gram20_run0 :=
  box12446_2_gram20_run0_eq

def box12446_2_gram20 : Tree 12 := .close 16 0x726474a372a342a3a27376a2a372743232a1a23172302130321021a370a3a031
private theorem box12446_2_gram20_checked : box12446_2_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box12446_2_gram20_run (by decide +kernel)

def box12446_2_gram14 : Tree 12 := .split 0 0x0 3 10 (-62615200629803) box12446_2_gram15 box12446_2_gram20
private theorem box12446_2_gram14_checked : box12446_2_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box12446_2_gram14_run box12446_2_gram14_left_eq box12446_2_gram14_right_eq box12446_2_gram15_checked box12446_2_gram20_checked

private def box12446_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram13_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_2_gram21_run0 : Option (Grid 12) := box12446_2_gram21_run0Rows.map Grid.ofRows
private theorem box12446_2_gram21_run0_eq : (box12446_2_gram13_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_2_gram21_run0 := by decide +kernel

private theorem box12446_2_gram21_run : box12446_2_gram13_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_2_gram21_run0 :=
  box12446_2_gram21_run0_eq

def box12446_2_gram21 : Tree 12 := .close 2 0x43204031
private theorem box12446_2_gram21_checked : box12446_2_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box12446_2_gram21_run (by decide +kernel)

def box12446_2_gram13 : Tree 12 := .split 0 0x0 3 4 (59691398540391) box12446_2_gram14 box12446_2_gram21
private theorem box12446_2_gram13_checked : box12446_2_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_2_gram13_run box12446_2_gram13_left_eq box12446_2_gram13_right_eq box12446_2_gram14_checked box12446_2_gram21_checked

def box12446_2_gram1 : Tree 12 := .split 0 0x0 3 10 (-104203303537462) box12446_2_gram2 box12446_2_gram13
private theorem box12446_2_gram1_checked : box12446_2_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_2_gram1_run box12446_2_gram1_left_eq box12446_2_gram1_right_eq box12446_2_gram2_checked box12446_2_gram13_checked

private def box12446_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_2_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_2_gram22_run0 : Option (Grid 12) := box12446_2_gram22_run0Rows.map Grid.ofRows
private theorem box12446_2_gram22_run0_eq : (box12446_2_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_2_gram22_run0 := by decide +kernel

private theorem box12446_2_gram22_run : box12446_2_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_2_gram22_run0 :=
  box12446_2_gram22_run0_eq

def box12446_2_gram22 : Tree 12 := .close 1 0x3041
private theorem box12446_2_gram22_checked : box12446_2_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_2_gram22_run (by decide +kernel)

def box12446_2_gram0 : Tree 12 := .split 8 0x213092a7a27663b461a4a372a0723270 3 4 (103629267156896) box12446_2_gram1 box12446_2_gram22
private theorem box12446_2_gram0_checked : box12446_2_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_2_start = true :=
  Tree.checkToFrom_split_eq box12446_2_gram0_run box12446_2_gram0_left_eq box12446_2_gram0_right_eq box12446_2_gram1_checked box12446_2_gram22_checked

def box12446_2 : CoherenceTree 12 := .box box12446_2_gram0

theorem box12446_2_checked : box12446_2.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12446_2_gram0)
    box12446_2_start_eq box12446_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
