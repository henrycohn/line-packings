module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12446_1_start : Option (Grid 12) := box12446_1_startRows.map Grid.ofRows
private theorem box12446_1_start_eq : (some (angleStart row12446Pattern row12446Cuts (204157319045446, 204526754952379))) = box12446_1_start := by decide +kernel

private def box12446_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_start.bind (run row12446Orientation.signs 8 0x6120213092a7a27663b461a4a3723270))).map Grid.toRows)
private def box12446_1_gram0_run0 : Option (Grid 12) := box12446_1_gram0_run0Rows.map Grid.ofRows
private theorem box12446_1_gram0_run0_eq : (box12446_1_start.bind (run row12446Orientation.signs 8 0x6120213092a7a27663b461a4a3723270)) = box12446_1_gram0_run0 := by decide +kernel

private theorem box12446_1_gram0_run : box12446_1_start.bind (run row12446Orientation.signs 8 0x6120213092a7a27663b461a4a3723270) = box12446_1_gram0_run0 :=
  box12446_1_gram0_run0_eq

private def box12446_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram0_run0 0 0 3 4 (103492855224870) false).map Grid.toRows)
private def box12446_1_gram0_left : Option (Grid 12) := box12446_1_gram0_leftRows.map Grid.ofRows
private theorem box12446_1_gram0_left_eq : splitChild? row12446Orientation.signs box12446_1_gram0_run0 0 0 3 4 (103492855224870) false = box12446_1_gram0_left := by decide +kernel

private def box12446_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram0_run0 0 0 3 4 (103492855224870) true).map Grid.toRows)
private def box12446_1_gram0_right : Option (Grid 12) := box12446_1_gram0_rightRows.map Grid.ofRows
private theorem box12446_1_gram0_right_eq : splitChild? row12446Orientation.signs box12446_1_gram0_run0 0 0 3 4 (103492855224870) true = box12446_1_gram0_right := by decide +kernel

private theorem box12446_1_gram1_run : box12446_1_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_1_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_1_gram0_left

private def box12446_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram0_left 0 0 3 10 (-104092640699859) false).map Grid.toRows)
private def box12446_1_gram1_left : Option (Grid 12) := box12446_1_gram1_leftRows.map Grid.ofRows
private theorem box12446_1_gram1_left_eq : splitChild? row12446Orientation.signs box12446_1_gram0_left 0 0 3 10 (-104092640699859) false = box12446_1_gram1_left := by decide +kernel

private def box12446_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram0_left 0 0 3 10 (-104092640699859) true).map Grid.toRows)
private def box12446_1_gram1_right : Option (Grid 12) := box12446_1_gram1_rightRows.map Grid.ofRows
private theorem box12446_1_gram1_right_eq : splitChild? row12446Orientation.signs box12446_1_gram0_left 0 0 3 10 (-104092640699859) true = box12446_1_gram1_right := by decide +kernel

private def box12446_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831))).map Grid.toRows)
private def box12446_1_gram2_run0 : Option (Grid 12) := box12446_1_gram2_run0Rows.map Grid.ofRows
private theorem box12446_1_gram2_run0_eq : (box12446_1_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831)) = box12446_1_gram2_run0 := by decide +kernel

private theorem box12446_1_gram2_run : box12446_1_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831) = box12446_1_gram2_run0 :=
  box12446_1_gram2_run0_eq

private def box12446_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram2_run0 0 0 3 4 (59086794727255) false).map Grid.toRows)
private def box12446_1_gram2_left : Option (Grid 12) := box12446_1_gram2_leftRows.map Grid.ofRows
private theorem box12446_1_gram2_left_eq : splitChild? row12446Orientation.signs box12446_1_gram2_run0 0 0 3 4 (59086794727255) false = box12446_1_gram2_left := by decide +kernel

private def box12446_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram2_run0 0 0 3 4 (59086794727255) true).map Grid.toRows)
private def box12446_1_gram2_right : Option (Grid 12) := box12446_1_gram2_rightRows.map Grid.ofRows
private theorem box12446_1_gram2_right_eq : splitChild? row12446Orientation.signs box12446_1_gram2_run0 0 0 3 4 (59086794727255) true = box12446_1_gram2_right := by decide +kernel

private def box12446_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031))).map Grid.toRows)
private def box12446_1_gram3_run0 : Option (Grid 12) := box12446_1_gram3_run0Rows.map Grid.ofRows
private theorem box12446_1_gram3_run0_eq : (box12446_1_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031)) = box12446_1_gram3_run0 := by decide +kernel

private theorem box12446_1_gram3_run : box12446_1_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031) = box12446_1_gram3_run0 :=
  box12446_1_gram3_run0_eq

private def box12446_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram3_run0 0 0 3 10 (-141048079793760) false).map Grid.toRows)
private def box12446_1_gram3_left : Option (Grid 12) := box12446_1_gram3_leftRows.map Grid.ofRows
private theorem box12446_1_gram3_left_eq : splitChild? row12446Orientation.signs box12446_1_gram3_run0 0 0 3 10 (-141048079793760) false = box12446_1_gram3_left := by decide +kernel

private def box12446_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram3_run0 0 0 3 10 (-141048079793760) true).map Grid.toRows)
private def box12446_1_gram3_right : Option (Grid 12) := box12446_1_gram3_rightRows.map Grid.ofRows
private theorem box12446_1_gram3_right_eq : splitChild? row12446Orientation.signs box12446_1_gram3_run0 0 0 3 10 (-141048079793760) true = box12446_1_gram3_right := by decide +kernel

private def box12446_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram3_left.bind (run row12446Orientation.signs 28 0xa16261525132a2b12130321021ba65a9b1a85197a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543))).map Grid.toRows)
private def box12446_1_gram4_run0 : Option (Grid 12) := box12446_1_gram4_run0Rows.map Grid.ofRows
private theorem box12446_1_gram4_run0_eq : (box12446_1_gram3_left.bind (run row12446Orientation.signs 28 0xa16261525132a2b12130321021ba65a9b1a85197a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543)) = box12446_1_gram4_run0 := by decide +kernel

private theorem box12446_1_gram4_run : box12446_1_gram3_left.bind (run row12446Orientation.signs 28 0xa16261525132a2b12130321021ba65a9b1a85197a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543) = box12446_1_gram4_run0 :=
  box12446_1_gram4_run0_eq

def box12446_1_gram4 : Tree 12 := .close 28 0xa16261525132a2b12130321021ba65a9b1a85197a27632b5a894b36476a3b2a184a9b1a8b19853a7b9a463a4a89484a391a381a3ba43a543
private theorem box12446_1_gram4_checked : box12446_1_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_1_gram4_run (by decide +kernel)

private def box12446_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram3_right.bind (run row12446Orientation.signs 3 0x2130327070a3))).map Grid.toRows)
private def box12446_1_gram5_run0 : Option (Grid 12) := box12446_1_gram5_run0Rows.map Grid.ofRows
private theorem box12446_1_gram5_run0_eq : (box12446_1_gram3_right.bind (run row12446Orientation.signs 3 0x2130327070a3)) = box12446_1_gram5_run0 := by decide +kernel

private theorem box12446_1_gram5_run : box12446_1_gram3_right.bind (run row12446Orientation.signs 3 0x2130327070a3) = box12446_1_gram5_run0 :=
  box12446_1_gram5_run0_eq

private def box12446_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram5_run0 0 0 3 4 (36883764478447) false).map Grid.toRows)
private def box12446_1_gram5_left : Option (Grid 12) := box12446_1_gram5_leftRows.map Grid.ofRows
private theorem box12446_1_gram5_left_eq : splitChild? row12446Orientation.signs box12446_1_gram5_run0 0 0 3 4 (36883764478447) false = box12446_1_gram5_left := by decide +kernel

private def box12446_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram5_run0 0 0 3 4 (36883764478447) true).map Grid.toRows)
private def box12446_1_gram5_right : Option (Grid 12) := box12446_1_gram5_rightRows.map Grid.ofRows
private theorem box12446_1_gram5_right_eq : splitChild? row12446Orientation.signs box12446_1_gram5_run0 0 0 3 4 (36883764478447) true = box12446_1_gram5_right := by decide +kernel

private def box12446_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram5_left.bind (run row12446Orientation.signs 9 0xb943b3646043421093a463a4b06460434031))).map Grid.toRows)
private def box12446_1_gram6_run0 : Option (Grid 12) := box12446_1_gram6_run0Rows.map Grid.ofRows
private theorem box12446_1_gram6_run0_eq : (box12446_1_gram5_left.bind (run row12446Orientation.signs 9 0xb943b3646043421093a463a4b06460434031)) = box12446_1_gram6_run0 := by decide +kernel

private theorem box12446_1_gram6_run : box12446_1_gram5_left.bind (run row12446Orientation.signs 9 0xb943b3646043421093a463a4b06460434031) = box12446_1_gram6_run0 :=
  box12446_1_gram6_run0_eq

private def box12446_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram6_run0 0 0 3 10 (-122570360246810) false).map Grid.toRows)
private def box12446_1_gram6_left : Option (Grid 12) := box12446_1_gram6_leftRows.map Grid.ofRows
private theorem box12446_1_gram6_left_eq : splitChild? row12446Orientation.signs box12446_1_gram6_run0 0 0 3 10 (-122570360246810) false = box12446_1_gram6_left := by decide +kernel

private def box12446_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram6_run0 0 0 3 10 (-122570360246810) true).map Grid.toRows)
private def box12446_1_gram6_right : Option (Grid 12) := box12446_1_gram6_rightRows.map Grid.ofRows
private theorem box12446_1_gram6_right_eq : splitChild? row12446Orientation.signs box12446_1_gram6_run0 0 0 3 10 (-122570360246810) true = box12446_1_gram6_right := by decide +kernel

private def box12446_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram6_left.bind (run row12446Orientation.signs 14 0xb052b243421050622130b36460435043327053a793a463a470a3a543))).map Grid.toRows)
private def box12446_1_gram7_run0 : Option (Grid 12) := box12446_1_gram7_run0Rows.map Grid.ofRows
private theorem box12446_1_gram7_run0_eq : (box12446_1_gram6_left.bind (run row12446Orientation.signs 14 0xb052b243421050622130b36460435043327053a793a463a470a3a543)) = box12446_1_gram7_run0 := by decide +kernel

private theorem box12446_1_gram7_run : box12446_1_gram6_left.bind (run row12446Orientation.signs 14 0xb052b243421050622130b36460435043327053a793a463a470a3a543) = box12446_1_gram7_run0 :=
  box12446_1_gram7_run0_eq

private def box12446_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram7_run0 0 0 3 4 (25782249354043) false).map Grid.toRows)
private def box12446_1_gram7_left : Option (Grid 12) := box12446_1_gram7_leftRows.map Grid.ofRows
private theorem box12446_1_gram7_left_eq : splitChild? row12446Orientation.signs box12446_1_gram7_run0 0 0 3 4 (25782249354043) false = box12446_1_gram7_left := by decide +kernel

private def box12446_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram7_run0 0 0 3 4 (25782249354043) true).map Grid.toRows)
private def box12446_1_gram7_right : Option (Grid 12) := box12446_1_gram7_rightRows.map Grid.ofRows
private theorem box12446_1_gram7_right_eq : splitChild? row12446Orientation.signs box12446_1_gram7_run0 0 0 3 4 (25782249354043) true = box12446_1_gram7_right := by decide +kernel

private def box12446_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram7_left.bind (run row12446Orientation.signs 16 0xb4323240b39842b64253b943b243b34032404210b39893a4b064b94360434031))).map Grid.toRows)
private def box12446_1_gram8_run0 : Option (Grid 12) := box12446_1_gram8_run0Rows.map Grid.ofRows
private theorem box12446_1_gram8_run0_eq : (box12446_1_gram7_left.bind (run row12446Orientation.signs 16 0xb4323240b39842b64253b943b243b34032404210b39893a4b064b94360434031)) = box12446_1_gram8_run0 := by decide +kernel

private theorem box12446_1_gram8_run : box12446_1_gram7_left.bind (run row12446Orientation.signs 16 0xb4323240b39842b64253b943b243b34032404210b39893a4b064b94360434031) = box12446_1_gram8_run0 :=
  box12446_1_gram8_run0_eq

def box12446_1_gram8 : Tree 12 := .close 16 0xb4323240b39842b64253b943b243b34032404210b39893a4b064b94360434031
private theorem box12446_1_gram8_checked : box12446_1_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box12446_1_gram8_run (by decide +kernel)

private def box12446_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram7_right.bind (run row12446Orientation.signs 4 0x643063b463a44031))).map Grid.toRows)
private def box12446_1_gram9_run0 : Option (Grid 12) := box12446_1_gram9_run0Rows.map Grid.ofRows
private theorem box12446_1_gram9_run0_eq : (box12446_1_gram7_right.bind (run row12446Orientation.signs 4 0x643063b463a44031)) = box12446_1_gram9_run0 := by decide +kernel

private theorem box12446_1_gram9_run : box12446_1_gram7_right.bind (run row12446Orientation.signs 4 0x643063b463a44031) = box12446_1_gram9_run0 :=
  box12446_1_gram9_run0_eq

def box12446_1_gram9 : Tree 12 := .close 4 0x643063b463a44031
private theorem box12446_1_gram9_checked : box12446_1_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box12446_1_gram9_run (by decide +kernel)

def box12446_1_gram7 : Tree 12 := .split 14 0xb052b243421050622130b36460435043327053a793a463a470a3a543 3 4 (25782249354043) box12446_1_gram8 box12446_1_gram9
private theorem box12446_1_gram7_checked : box12446_1_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box12446_1_gram7_run box12446_1_gram7_left_eq box12446_1_gram7_right_eq box12446_1_gram8_checked box12446_1_gram9_checked

private def box12446_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram6_right.bind (run row12446Orientation.signs 32 0x3210219792a672a632a6a27663b476a39643a27192717621b340613021306320b39832b563b460b4b943b243b043b062b340b39853a7b943a543b243b062b340b39853a760b4b943a543b243b043b0624210b39853a7b943a543b2432130b398b9433270b39853a793a470a3a543a043a031))).map Grid.toRows)
private def box12446_1_gram10_run0 : Option (Grid 12) := box12446_1_gram10_run0Rows.map Grid.ofRows
private theorem box12446_1_gram10_run0_eq : (box12446_1_gram6_right.bind (run row12446Orientation.signs 32 0x3210219792a672a632a6a27663b476a39643a27192717621b340613021306320b39832b563b460b4b943b243b043b062b340b39853a7b943a543b243b062b340b39853a760b4b943a543b243b043b0624210b39853a7b943a543b2432130b398b9433270b39853a793a470a3a543a043a031)) = box12446_1_gram10_run0 := by decide +kernel

private def box12446_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram10_run0.bind (run row12446Orientation.signs 25 0x3210219792a672a632a6a27663b476a39643a27192717621b340613021306320b39832b563b460b4b943b243b043b062b340))).map Grid.toRows)
private def box12446_1_gram10_run32 : Option (Grid 12) := box12446_1_gram10_run32Rows.map Grid.ofRows
private theorem box12446_1_gram10_run32_eq : (box12446_1_gram10_run0.bind (run row12446Orientation.signs 25 0x3210219792a672a632a6a27663b476a39643a27192717621b340613021306320b39832b563b460b4b943b243b043b062b340)) = box12446_1_gram10_run32 := by decide +kernel

private theorem box12446_1_gram10_run : box12446_1_gram6_right.bind (run row12446Orientation.signs 57 0x3210219792a672a632a6a27663b476a39643a27192717621b340613021306320b39832b563b460b4b943b243b043b062b340b39853a7b943a543b243b062b340b39853a760b4b943a543b243b043b0624210b39853a7b943a543b2432130b398b9433270b39853a793a470a3a543a043a031) = box12446_1_gram10_run32 :=
  run_from_eq row12446Orientation.signs 32 25 0x3210219792a672a632a6a27663b476a39643a27192717621b340613021306320b39832b563b460b4b943b243b043b062b340b39853a7b943a543b243b062b340b39853a760b4b943a543b243b043b0624210b39853a7b943a543b2432130b398b9433270b39853a793a470a3a543a043a031 box12446_1_gram10_run0_eq (box12446_1_gram10_run32_eq)

def box12446_1_gram10 : Tree 12 := .close 57 0x3210219792a672a632a6a27663b476a39643a27192717621b340613021306320b39832b563b460b4b943b243b043b062b340b39853a7b943a543b243b062b340b39853a760b4b943a543b243b043b0624210b39853a7b943a543b2432130b398b9433270b39853a793a470a3a543a043a031
private theorem box12446_1_gram10_checked : box12446_1_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box12446_1_gram10_run (by decide +kernel)

def box12446_1_gram6 : Tree 12 := .split 9 0xb943b3646043421093a463a4b06460434031 3 10 (-122570360246810) box12446_1_gram7 box12446_1_gram10
private theorem box12446_1_gram6_checked : box12446_1_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_1_gram6_run box12446_1_gram6_left_eq box12446_1_gram6_right_eq box12446_1_gram7_checked box12446_1_gram10_checked

private def box12446_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram5_right.bind (run row12446Orientation.signs 9 0x406242314031324021404320421060434031))).map Grid.toRows)
private def box12446_1_gram11_run0 : Option (Grid 12) := box12446_1_gram11_run0Rows.map Grid.ofRows
private theorem box12446_1_gram11_run0_eq : (box12446_1_gram5_right.bind (run row12446Orientation.signs 9 0x406242314031324021404320421060434031)) = box12446_1_gram11_run0 := by decide +kernel

private theorem box12446_1_gram11_run : box12446_1_gram5_right.bind (run row12446Orientation.signs 9 0x406242314031324021404320421060434031) = box12446_1_gram11_run0 :=
  box12446_1_gram11_run0_eq

def box12446_1_gram11 : Tree 12 := .close 9 0x406242314031324021404320421060434031
private theorem box12446_1_gram11_checked : box12446_1_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_1_gram11_run (by decide +kernel)

def box12446_1_gram5 : Tree 12 := .split 3 0x2130327070a3 3 4 (36883764478447) box12446_1_gram6 box12446_1_gram11
private theorem box12446_1_gram5_checked : box12446_1_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_1_gram5_run box12446_1_gram5_left_eq box12446_1_gram5_right_eq box12446_1_gram6_checked box12446_1_gram11_checked

def box12446_1_gram3 : Tree 12 := .split 4 0x63a4a39460844031 3 10 (-141048079793760) box12446_1_gram4 box12446_1_gram5
private theorem box12446_1_gram3_checked : box12446_1_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_1_gram3_run box12446_1_gram3_left_eq box12446_1_gram3_right_eq box12446_1_gram4_checked box12446_1_gram5_checked

private def box12446_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram2_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_1_gram12_run0 : Option (Grid 12) := box12446_1_gram12_run0Rows.map Grid.ofRows
private theorem box12446_1_gram12_run0_eq : (box12446_1_gram2_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_1_gram12_run0 := by decide +kernel

private theorem box12446_1_gram12_run : box12446_1_gram2_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_1_gram12_run0 :=
  box12446_1_gram12_run0_eq

def box12446_1_gram12 : Tree 12 := .close 2 0x43204031
private theorem box12446_1_gram12_checked : box12446_1_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_1_gram12_run (by decide +kernel)

def box12446_1_gram2 : Tree 12 := .split 3 0x84a9a083a831 3 4 (59086794727255) box12446_1_gram3 box12446_1_gram12
private theorem box12446_1_gram2_checked : box12446_1_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_1_gram2_run box12446_1_gram2_left_eq box12446_1_gram2_right_eq box12446_1_gram3_checked box12446_1_gram12_checked

private theorem box12446_1_gram13_run : box12446_1_gram1_right.bind (run row12446Orientation.signs 0 0x0) = box12446_1_gram1_right :=
  run_from_zero row12446Orientation.signs 0 box12446_1_gram1_right

private def box12446_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram1_right 0 0 3 4 (59086794727255) false).map Grid.toRows)
private def box12446_1_gram13_left : Option (Grid 12) := box12446_1_gram13_leftRows.map Grid.ofRows
private theorem box12446_1_gram13_left_eq : splitChild? row12446Orientation.signs box12446_1_gram1_right 0 0 3 4 (59086794727255) false = box12446_1_gram13_left := by decide +kernel

private def box12446_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram1_right 0 0 3 4 (59086794727255) true).map Grid.toRows)
private def box12446_1_gram13_right : Option (Grid 12) := box12446_1_gram13_rightRows.map Grid.ofRows
private theorem box12446_1_gram13_right_eq : splitChild? row12446Orientation.signs box12446_1_gram1_right 0 0 3 4 (59086794727255) true = box12446_1_gram13_right := by decide +kernel

private def box12446_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram13_left.bind (run row12446Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box12446_1_gram14_run0 : Option (Grid 12) := box12446_1_gram14_run0Rows.map Grid.ofRows
private theorem box12446_1_gram14_run0_eq : (box12446_1_gram13_left.bind (run row12446Orientation.signs 2 0xa0414031)) = box12446_1_gram14_run0 := by decide +kernel

private theorem box12446_1_gram14_run : box12446_1_gram13_left.bind (run row12446Orientation.signs 2 0xa0414031) = box12446_1_gram14_run0 :=
  box12446_1_gram14_run0_eq

private def box12446_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram14_run0 0 0 3 10 (-61672151111701) false).map Grid.toRows)
private def box12446_1_gram14_left : Option (Grid 12) := box12446_1_gram14_leftRows.map Grid.ofRows
private theorem box12446_1_gram14_left_eq : splitChild? row12446Orientation.signs box12446_1_gram14_run0 0 0 3 10 (-61672151111701) false = box12446_1_gram14_left := by decide +kernel

private def box12446_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram14_run0 0 0 3 10 (-61672151111701) true).map Grid.toRows)
private def box12446_1_gram14_right : Option (Grid 12) := box12446_1_gram14_rightRows.map Grid.ofRows
private theorem box12446_1_gram14_right_eq : splitChild? row12446Orientation.signs box12446_1_gram14_run0 0 0 3 10 (-61672151111701) true = box12446_1_gram14_right := by decide +kernel

private def box12446_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram14_left.bind (run row12446Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12446_1_gram15_run0 : Option (Grid 12) := box12446_1_gram15_run0Rows.map Grid.ofRows
private theorem box12446_1_gram15_run0_eq : (box12446_1_gram14_left.bind (run row12446Orientation.signs 1 0xa083)) = box12446_1_gram15_run0 := by decide +kernel

private theorem box12446_1_gram15_run : box12446_1_gram14_left.bind (run row12446Orientation.signs 1 0xa083) = box12446_1_gram15_run0 :=
  box12446_1_gram15_run0_eq

private def box12446_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram15_run0 0 0 3 4 (36883764478447) false).map Grid.toRows)
private def box12446_1_gram15_left : Option (Grid 12) := box12446_1_gram15_leftRows.map Grid.ofRows
private theorem box12446_1_gram15_left_eq : splitChild? row12446Orientation.signs box12446_1_gram15_run0 0 0 3 4 (36883764478447) false = box12446_1_gram15_left := by decide +kernel

private def box12446_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram15_run0 0 0 3 4 (36883764478447) true).map Grid.toRows)
private def box12446_1_gram15_right : Option (Grid 12) := box12446_1_gram15_rightRows.map Grid.ofRows
private theorem box12446_1_gram15_right_eq : splitChild? row12446Orientation.signs box12446_1_gram15_run0 0 0 3 4 (36883764478447) true = box12446_1_gram15_right := by decide +kernel

private def box12446_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031))).map Grid.toRows)
private def box12446_1_gram16_run0 : Option (Grid 12) := box12446_1_gram16_run0Rows.map Grid.ofRows
private theorem box12446_1_gram16_run0_eq : (box12446_1_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031)) = box12446_1_gram16_run0 := by decide +kernel

private theorem box12446_1_gram16_run : box12446_1_gram15_left.bind (run row12446Orientation.signs 2 0x63a44031) = box12446_1_gram16_run0 :=
  box12446_1_gram16_run0_eq

private def box12446_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram16_run0 0 0 3 10 (-82882395905780) false).map Grid.toRows)
private def box12446_1_gram16_left : Option (Grid 12) := box12446_1_gram16_leftRows.map Grid.ofRows
private theorem box12446_1_gram16_left_eq : splitChild? row12446Orientation.signs box12446_1_gram16_run0 0 0 3 10 (-82882395905780) false = box12446_1_gram16_left := by decide +kernel

private def box12446_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_1_gram16_run0 0 0 3 10 (-82882395905780) true).map Grid.toRows)
private def box12446_1_gram16_right : Option (Grid 12) := box12446_1_gram16_rightRows.map Grid.ofRows
private theorem box12446_1_gram16_right_eq : splitChild? row12446Orientation.signs box12446_1_gram16_run0 0 0 3 10 (-82882395905780) true = box12446_1_gram16_right := by decide +kernel

private def box12446_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram16_left.bind (run row12446Orientation.signs 30 0x3210219792a632a6a276964376a2927163a0a230213032a663b4b3846084a03163a032a0a230b39886b4a19460848493b9439143a03193a4a083a043))).map Grid.toRows)
private def box12446_1_gram17_run0 : Option (Grid 12) := box12446_1_gram17_run0Rows.map Grid.ofRows
private theorem box12446_1_gram17_run0_eq : (box12446_1_gram16_left.bind (run row12446Orientation.signs 30 0x3210219792a632a6a276964376a2927163a0a230213032a663b4b3846084a03163a032a0a230b39886b4a19460848493b9439143a03193a4a083a043)) = box12446_1_gram17_run0 := by decide +kernel

private theorem box12446_1_gram17_run : box12446_1_gram16_left.bind (run row12446Orientation.signs 30 0x3210219792a632a6a276964376a2927163a0a230213032a663b4b3846084a03163a032a0a230b39886b4a19460848493b9439143a03193a4a083a043) = box12446_1_gram17_run0 :=
  box12446_1_gram17_run0_eq

def box12446_1_gram17 : Tree 12 := .close 30 0x3210219792a632a6a276964376a2927163a0a230213032a663b4b3846084a03163a032a0a230b39886b4a19460848493b9439143a03193a4a083a043
private theorem box12446_1_gram17_checked : box12446_1_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box12446_1_gram17_run (by decide +kernel)

private def box12446_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram16_right.bind (run row12446Orientation.signs 9 0x32a663b4b384849332a0a23093a4a043a031))).map Grid.toRows)
private def box12446_1_gram18_run0 : Option (Grid 12) := box12446_1_gram18_run0Rows.map Grid.ofRows
private theorem box12446_1_gram18_run0_eq : (box12446_1_gram16_right.bind (run row12446Orientation.signs 9 0x32a663b4b384849332a0a23093a4a043a031)) = box12446_1_gram18_run0 := by decide +kernel

private theorem box12446_1_gram18_run : box12446_1_gram16_right.bind (run row12446Orientation.signs 9 0x32a663b4b384849332a0a23093a4a043a031) = box12446_1_gram18_run0 :=
  box12446_1_gram18_run0_eq

def box12446_1_gram18 : Tree 12 := .close 9 0x32a663b4b384849332a0a23093a4a043a031
private theorem box12446_1_gram18_checked : box12446_1_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box12446_1_gram18_run (by decide +kernel)

def box12446_1_gram16 : Tree 12 := .split 2 0x63a44031 3 10 (-82882395905780) box12446_1_gram17 box12446_1_gram18
private theorem box12446_1_gram16_checked : box12446_1_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_1_gram16_run box12446_1_gram16_left_eq box12446_1_gram16_right_eq box12446_1_gram17_checked box12446_1_gram18_checked

private def box12446_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram15_right.bind (run row12446Orientation.signs 12 0xb264b243b36263424231324021404320421063a442534031))).map Grid.toRows)
private def box12446_1_gram19_run0 : Option (Grid 12) := box12446_1_gram19_run0Rows.map Grid.ofRows
private theorem box12446_1_gram19_run0_eq : (box12446_1_gram15_right.bind (run row12446Orientation.signs 12 0xb264b243b36263424231324021404320421063a442534031)) = box12446_1_gram19_run0 := by decide +kernel

private theorem box12446_1_gram19_run : box12446_1_gram15_right.bind (run row12446Orientation.signs 12 0xb264b243b36263424231324021404320421063a442534031) = box12446_1_gram19_run0 :=
  box12446_1_gram19_run0_eq

def box12446_1_gram19 : Tree 12 := .close 12 0xb264b243b36263424231324021404320421063a442534031
private theorem box12446_1_gram19_checked : box12446_1_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_1_gram19_run (by decide +kernel)

def box12446_1_gram15 : Tree 12 := .split 1 0xa083 3 4 (36883764478447) box12446_1_gram16 box12446_1_gram19
private theorem box12446_1_gram15_checked : box12446_1_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box12446_1_gram15_run box12446_1_gram15_left_eq box12446_1_gram15_right_eq box12446_1_gram16_checked box12446_1_gram19_checked

private def box12446_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram14_right.bind (run row12446Orientation.signs 15 0x604363a260a2a3726372607232a1a231762172302130321021a370a3a031))).map Grid.toRows)
private def box12446_1_gram20_run0 : Option (Grid 12) := box12446_1_gram20_run0Rows.map Grid.ofRows
private theorem box12446_1_gram20_run0_eq : (box12446_1_gram14_right.bind (run row12446Orientation.signs 15 0x604363a260a2a3726372607232a1a231762172302130321021a370a3a031)) = box12446_1_gram20_run0 := by decide +kernel

private theorem box12446_1_gram20_run : box12446_1_gram14_right.bind (run row12446Orientation.signs 15 0x604363a260a2a3726372607232a1a231762172302130321021a370a3a031) = box12446_1_gram20_run0 :=
  box12446_1_gram20_run0_eq

def box12446_1_gram20 : Tree 12 := .close 15 0x604363a260a2a3726372607232a1a231762172302130321021a370a3a031
private theorem box12446_1_gram20_checked : box12446_1_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box12446_1_gram20_run (by decide +kernel)

def box12446_1_gram14 : Tree 12 := .split 2 0xa0414031 3 10 (-61672151111701) box12446_1_gram15 box12446_1_gram20
private theorem box12446_1_gram14_checked : box12446_1_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box12446_1_gram14_run box12446_1_gram14_left_eq box12446_1_gram14_right_eq box12446_1_gram15_checked box12446_1_gram20_checked

private def box12446_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram13_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_1_gram21_run0 : Option (Grid 12) := box12446_1_gram21_run0Rows.map Grid.ofRows
private theorem box12446_1_gram21_run0_eq : (box12446_1_gram13_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_1_gram21_run0 := by decide +kernel

private theorem box12446_1_gram21_run : box12446_1_gram13_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_1_gram21_run0 :=
  box12446_1_gram21_run0_eq

def box12446_1_gram21 : Tree 12 := .close 2 0x43204031
private theorem box12446_1_gram21_checked : box12446_1_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box12446_1_gram21_run (by decide +kernel)

def box12446_1_gram13 : Tree 12 := .split 0 0x0 3 4 (59086794727255) box12446_1_gram14 box12446_1_gram21
private theorem box12446_1_gram13_checked : box12446_1_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_1_gram13_run box12446_1_gram13_left_eq box12446_1_gram13_right_eq box12446_1_gram14_checked box12446_1_gram21_checked

def box12446_1_gram1 : Tree 12 := .split 0 0x0 3 10 (-104092640699859) box12446_1_gram2 box12446_1_gram13
private theorem box12446_1_gram1_checked : box12446_1_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_1_gram1_run box12446_1_gram1_left_eq box12446_1_gram1_right_eq box12446_1_gram2_checked box12446_1_gram13_checked

private def box12446_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_1_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_1_gram22_run0 : Option (Grid 12) := box12446_1_gram22_run0Rows.map Grid.ofRows
private theorem box12446_1_gram22_run0_eq : (box12446_1_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_1_gram22_run0 := by decide +kernel

private theorem box12446_1_gram22_run : box12446_1_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_1_gram22_run0 :=
  box12446_1_gram22_run0_eq

def box12446_1_gram22 : Tree 12 := .close 1 0x3041
private theorem box12446_1_gram22_checked : box12446_1_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_1_gram22_run (by decide +kernel)

def box12446_1_gram0 : Tree 12 := .split 8 0x6120213092a7a27663b461a4a3723270 3 4 (103492855224870) box12446_1_gram1 box12446_1_gram22
private theorem box12446_1_gram0_checked : box12446_1_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_1_start = true :=
  Tree.checkToFrom_split_eq box12446_1_gram0_run box12446_1_gram0_left_eq box12446_1_gram0_right_eq box12446_1_gram1_checked box12446_1_gram22_checked

def box12446_1 : CoherenceTree 12 := .box box12446_1_gram0

theorem box12446_1_checked : box12446_1.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12446_1_gram0)
    box12446_1_start_eq box12446_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
