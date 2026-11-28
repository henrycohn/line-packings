module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27719 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27719_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27719Pattern row27719Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27719_1_start : Option (Grid 12) := box27719_1_startRows.map Grid.ofRows
private theorem box27719_1_start_eq : (some (angleStart row27719Pattern row27719Cuts (204157319045446, 204526754952379))) = box27719_1_start := by decide +kernel

private def box27719_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_start.bind (run row27719Orientation.signs 13 0x21303210213032102130321021303210213052b663a5a953b041))).map Grid.toRows)
private def box27719_1_gram0_run0 : Option (Grid 12) := box27719_1_gram0_run0Rows.map Grid.ofRows
private theorem box27719_1_gram0_run0_eq : (box27719_1_start.bind (run row27719Orientation.signs 13 0x21303210213032102130321021303210213052b663a5a953b041)) = box27719_1_gram0_run0 := by decide +kernel

private theorem box27719_1_gram0_run : box27719_1_start.bind (run row27719Orientation.signs 13 0x21303210213032102130321021303210213052b663a5a953b041) = box27719_1_gram0_run0 :=
  box27719_1_gram0_run0_eq

private def box27719_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram0_run0 0 0 0 6 (109603744591009) false).map Grid.toRows)
private def box27719_1_gram0_left : Option (Grid 12) := box27719_1_gram0_leftRows.map Grid.ofRows
private theorem box27719_1_gram0_left_eq : splitChild? row27719Orientation.signs box27719_1_gram0_run0 0 0 0 6 (109603744591009) false = box27719_1_gram0_left := by decide +kernel

private def box27719_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram0_run0 0 0 0 6 (109603744591009) true).map Grid.toRows)
private def box27719_1_gram0_right : Option (Grid 12) := box27719_1_gram0_rightRows.map Grid.ofRows
private theorem box27719_1_gram0_right_eq : splitChild? row27719Orientation.signs box27719_1_gram0_run0 0 0 0 6 (109603744591009) true = box27719_1_gram0_right := by decide +kernel

private theorem box27719_1_gram1_run : box27719_1_gram0_left.bind (run row27719Orientation.signs 0 0x0) = box27719_1_gram0_left :=
  run_from_zero row27719Orientation.signs 0 box27719_1_gram0_left

private def box27719_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram0_left 0 0 1 6 (112005162850217) false).map Grid.toRows)
private def box27719_1_gram1_left : Option (Grid 12) := box27719_1_gram1_leftRows.map Grid.ofRows
private theorem box27719_1_gram1_left_eq : splitChild? row27719Orientation.signs box27719_1_gram0_left 0 0 1 6 (112005162850217) false = box27719_1_gram1_left := by decide +kernel

private def box27719_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram0_left 0 0 1 6 (112005162850217) true).map Grid.toRows)
private def box27719_1_gram1_right : Option (Grid 12) := box27719_1_gram1_rightRows.map Grid.ofRows
private theorem box27719_1_gram1_right_eq : splitChild? row27719Orientation.signs box27719_1_gram0_left 0 0 1 6 (112005162850217) true = box27719_1_gram1_right := by decide +kernel

private def box27719_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram1_left.bind (run row27719Orientation.signs 3 0x608380616310))).map Grid.toRows)
private def box27719_1_gram2_run0 : Option (Grid 12) := box27719_1_gram2_run0Rows.map Grid.ofRows
private theorem box27719_1_gram2_run0_eq : (box27719_1_gram1_left.bind (run row27719Orientation.signs 3 0x608380616310)) = box27719_1_gram2_run0 := by decide +kernel

private theorem box27719_1_gram2_run : box27719_1_gram1_left.bind (run row27719Orientation.signs 3 0x608380616310) = box27719_1_gram2_run0 :=
  box27719_1_gram2_run0_eq

private def box27719_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram2_run0 0 0 1 6 (65744366799136) false).map Grid.toRows)
private def box27719_1_gram2_left : Option (Grid 12) := box27719_1_gram2_leftRows.map Grid.ofRows
private theorem box27719_1_gram2_left_eq : splitChild? row27719Orientation.signs box27719_1_gram2_run0 0 0 1 6 (65744366799136) false = box27719_1_gram2_left := by decide +kernel

private def box27719_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram2_run0 0 0 1 6 (65744366799136) true).map Grid.toRows)
private def box27719_1_gram2_right : Option (Grid 12) := box27719_1_gram2_rightRows.map Grid.ofRows
private theorem box27719_1_gram2_right_eq : splitChild? row27719Orientation.signs box27719_1_gram2_run0 0 0 1 6 (65744366799136) true = box27719_1_gram2_right := by decide +kernel

private def box27719_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram2_left.bind (run row27719Orientation.signs 11 0x63b9b3a596a3a983b3a8a386a9b5ba65a653ba616310))).map Grid.toRows)
private def box27719_1_gram3_run0 : Option (Grid 12) := box27719_1_gram3_run0Rows.map Grid.ofRows
private theorem box27719_1_gram3_run0_eq : (box27719_1_gram2_left.bind (run row27719Orientation.signs 11 0x63b9b3a596a3a983b3a8a386a9b5ba65a653ba616310)) = box27719_1_gram3_run0 := by decide +kernel

private theorem box27719_1_gram3_run : box27719_1_gram2_left.bind (run row27719Orientation.signs 11 0x63b9b3a596a3a983b3a8a386a9b5ba65a653ba616310) = box27719_1_gram3_run0 :=
  box27719_1_gram3_run0_eq

def box27719_1_gram3 : Tree 12 := .close 11 0x63b9b3a596a3a983b3a8a386a9b5ba65a653ba616310
private theorem box27719_1_gram3_checked : box27719_1_gram3.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27719_1_gram3_run (by decide +kernel)

private def box27719_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram2_right.bind (run row27719Orientation.signs 16 0x106363b9b3a8b3a5ba65a653ba6196506310a386a1656083a653806150616310))).map Grid.toRows)
private def box27719_1_gram4_run0 : Option (Grid 12) := box27719_1_gram4_run0Rows.map Grid.ofRows
private theorem box27719_1_gram4_run0_eq : (box27719_1_gram2_right.bind (run row27719Orientation.signs 16 0x106363b9b3a8b3a5ba65a653ba6196506310a386a1656083a653806150616310)) = box27719_1_gram4_run0 := by decide +kernel

private theorem box27719_1_gram4_run : box27719_1_gram2_right.bind (run row27719Orientation.signs 16 0x106363b9b3a8b3a5ba65a653ba6196506310a386a1656083a653806150616310) = box27719_1_gram4_run0 :=
  box27719_1_gram4_run0_eq

def box27719_1_gram4 : Tree 12 := .close 16 0x106363b9b3a8b3a5ba65a653ba6196506310a386a1656083a653806150616310
private theorem box27719_1_gram4_checked : box27719_1_gram4.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box27719_1_gram4_run (by decide +kernel)

def box27719_1_gram2 : Tree 12 := .split 3 0x608380616310 1 6 (65744366799136) box27719_1_gram3 box27719_1_gram4
private theorem box27719_1_gram2_checked : box27719_1_gram2.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27719_1_gram2_run box27719_1_gram2_left_eq box27719_1_gram2_right_eq box27719_1_gram3_checked box27719_1_gram4_checked

private def box27719_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram1_right.bind (run row27719Orientation.signs 32 0xb241b421b490b240213042a7a486b165b083a26384b164b142b16381b2616451b321b490632061206410321084b9a386b083b321b490549021602130b2103210b165b065608363818061506160212130632061203210213032102160))).map Grid.toRows)
private def box27719_1_gram5_run0 : Option (Grid 12) := box27719_1_gram5_run0Rows.map Grid.ofRows
private theorem box27719_1_gram5_run0_eq : (box27719_1_gram1_right.bind (run row27719Orientation.signs 32 0xb241b421b490b240213042a7a486b165b083a26384b164b142b16381b2616451b321b490632061206410321084b9a386b083b321b490549021602130b2103210b165b065608363818061506160212130632061203210213032102160)) = box27719_1_gram5_run0 := by decide +kernel

private def box27719_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram5_run0.bind (run row27719Orientation.signs 14 0xb241b421b490b240213042a7a486b165b083a26384b164b142b16381))).map Grid.toRows)
private def box27719_1_gram5_run32 : Option (Grid 12) := box27719_1_gram5_run32Rows.map Grid.ofRows
private theorem box27719_1_gram5_run32_eq : (box27719_1_gram5_run0.bind (run row27719Orientation.signs 14 0xb241b421b490b240213042a7a486b165b083a26384b164b142b16381)) = box27719_1_gram5_run32 := by decide +kernel

private theorem box27719_1_gram5_run : box27719_1_gram1_right.bind (run row27719Orientation.signs 46 0xb241b421b490b240213042a7a486b165b083a26384b164b142b16381b2616451b321b490632061206410321084b9a386b083b321b490549021602130b2103210b165b065608363818061506160212130632061203210213032102160) = box27719_1_gram5_run32 :=
  run_from_eq row27719Orientation.signs 32 14 0xb241b421b490b240213042a7a486b165b083a26384b164b142b16381b2616451b321b490632061206410321084b9a386b083b321b490549021602130b2103210b165b065608363818061506160212130632061203210213032102160 box27719_1_gram5_run0_eq (box27719_1_gram5_run32_eq)

def box27719_1_gram5 : Tree 12 := .close 46 0xb241b421b490b240213042a7a486b165b083a26384b164b142b16381b2616451b321b490632061206410321084b9a386b083b321b490549021602130b2103210b165b065608363818061506160212130632061203210213032102160
private theorem box27719_1_gram5_checked : box27719_1_gram5.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27719_1_gram5_run (by decide +kernel)

def box27719_1_gram1 : Tree 12 := .split 0 0x0 1 6 (112005162850217) box27719_1_gram2 box27719_1_gram5
private theorem box27719_1_gram1_checked : box27719_1_gram1.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27719_1_gram1_run box27719_1_gram1_left_eq box27719_1_gram1_right_eq box27719_1_gram2_checked box27719_1_gram5_checked

private theorem box27719_1_gram6_run : box27719_1_gram0_right.bind (run row27719Orientation.signs 0 0x0) = box27719_1_gram0_right :=
  run_from_zero row27719Orientation.signs 0 box27719_1_gram0_right

private def box27719_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram0_right 0 0 1 6 (112005162850217) false).map Grid.toRows)
private def box27719_1_gram6_left : Option (Grid 12) := box27719_1_gram6_leftRows.map Grid.ofRows
private theorem box27719_1_gram6_left_eq : splitChild? row27719Orientation.signs box27719_1_gram0_right 0 0 1 6 (112005162850217) false = box27719_1_gram6_left := by decide +kernel

private def box27719_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram0_right 0 0 1 6 (112005162850217) true).map Grid.toRows)
private def box27719_1_gram6_right : Option (Grid 12) := box27719_1_gram6_rightRows.map Grid.ofRows
private theorem box27719_1_gram6_right_eq : splitChild? row27719Orientation.signs box27719_1_gram0_right 0 0 1 6 (112005162850217) true = box27719_1_gram6_right := by decide +kernel

private def box27719_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram6_left.bind (run row27719Orientation.signs 1 0x5061))).map Grid.toRows)
private def box27719_1_gram7_run0 : Option (Grid 12) := box27719_1_gram7_run0Rows.map Grid.ofRows
private theorem box27719_1_gram7_run0_eq : (box27719_1_gram6_left.bind (run row27719Orientation.signs 1 0x5061)) = box27719_1_gram7_run0 := by decide +kernel

private theorem box27719_1_gram7_run : box27719_1_gram6_left.bind (run row27719Orientation.signs 1 0x5061) = box27719_1_gram7_run0 :=
  box27719_1_gram7_run0_eq

private def box27719_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram7_run0 0 0 0 6 (157065249771694) false).map Grid.toRows)
private def box27719_1_gram7_left : Option (Grid 12) := box27719_1_gram7_leftRows.map Grid.ofRows
private theorem box27719_1_gram7_left_eq : splitChild? row27719Orientation.signs box27719_1_gram7_run0 0 0 0 6 (157065249771694) false = box27719_1_gram7_left := by decide +kernel

private def box27719_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram7_run0 0 0 0 6 (157065249771694) true).map Grid.toRows)
private def box27719_1_gram7_right : Option (Grid 12) := box27719_1_gram7_rightRows.map Grid.ofRows
private theorem box27719_1_gram7_right_eq : splitChild? row27719Orientation.signs box27719_1_gram7_run0 0 0 0 6 (157065249771694) true = box27719_1_gram7_right := by decide +kernel

private def box27719_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram7_left.bind (run row27719Orientation.signs 1 0xb065))).map Grid.toRows)
private def box27719_1_gram8_run0 : Option (Grid 12) := box27719_1_gram8_run0Rows.map Grid.ofRows
private theorem box27719_1_gram8_run0_eq : (box27719_1_gram7_left.bind (run row27719Orientation.signs 1 0xb065)) = box27719_1_gram8_run0 := by decide +kernel

private theorem box27719_1_gram8_run : box27719_1_gram7_left.bind (run row27719Orientation.signs 1 0xb065) = box27719_1_gram8_run0 :=
  box27719_1_gram8_run0_eq

private def box27719_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram8_run0 0 0 1 6 (65744366799136) false).map Grid.toRows)
private def box27719_1_gram8_left : Option (Grid 12) := box27719_1_gram8_leftRows.map Grid.ofRows
private theorem box27719_1_gram8_left_eq : splitChild? row27719Orientation.signs box27719_1_gram8_run0 0 0 1 6 (65744366799136) false = box27719_1_gram8_left := by decide +kernel

private def box27719_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram8_run0 0 0 1 6 (65744366799136) true).map Grid.toRows)
private def box27719_1_gram8_right : Option (Grid 12) := box27719_1_gram8_rightRows.map Grid.ofRows
private theorem box27719_1_gram8_right_eq : splitChild? row27719Orientation.signs box27719_1_gram8_run0 0 0 1 6 (65744366799136) true = box27719_1_gram8_right := by decide +kernel

private def box27719_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram8_left.bind (run row27719Orientation.signs 25 0xa983a38663b996a0a983a38663b996a0a983a0838061a051b3213210b3a8a386ba65a165a65386b1ba61b261506121606310))).map Grid.toRows)
private def box27719_1_gram9_run0 : Option (Grid 12) := box27719_1_gram9_run0Rows.map Grid.ofRows
private theorem box27719_1_gram9_run0_eq : (box27719_1_gram8_left.bind (run row27719Orientation.signs 25 0xa983a38663b996a0a983a38663b996a0a983a0838061a051b3213210b3a8a386ba65a165a65386b1ba61b261506121606310)) = box27719_1_gram9_run0 := by decide +kernel

private theorem box27719_1_gram9_run : box27719_1_gram8_left.bind (run row27719Orientation.signs 25 0xa983a38663b996a0a983a38663b996a0a983a0838061a051b3213210b3a8a386ba65a165a65386b1ba61b261506121606310) = box27719_1_gram9_run0 :=
  box27719_1_gram9_run0_eq

private def box27719_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram9_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27719_1_gram9_left : Option (Grid 12) := box27719_1_gram9_leftRows.map Grid.ofRows
private theorem box27719_1_gram9_left_eq : splitChild? row27719Orientation.signs box27719_1_gram9_run0 0 0 0 6 (133334497181351) false = box27719_1_gram9_left := by decide +kernel

private def box27719_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram9_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27719_1_gram9_right : Option (Grid 12) := box27719_1_gram9_rightRows.map Grid.ofRows
private theorem box27719_1_gram9_right_eq : splitChild? row27719Orientation.signs box27719_1_gram9_run0 0 0 0 6 (133334497181351) true = box27719_1_gram9_right := by decide +kernel

private def box27719_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram9_left.bind (run row27719Orientation.signs 8 0x613063b9b3a8b3a5ba65a65396a06310))).map Grid.toRows)
private def box27719_1_gram10_run0 : Option (Grid 12) := box27719_1_gram10_run0Rows.map Grid.ofRows
private theorem box27719_1_gram10_run0_eq : (box27719_1_gram9_left.bind (run row27719Orientation.signs 8 0x613063b9b3a8b3a5ba65a65396a06310)) = box27719_1_gram10_run0 := by decide +kernel

private theorem box27719_1_gram10_run : box27719_1_gram9_left.bind (run row27719Orientation.signs 8 0x613063b9b3a8b3a5ba65a65396a06310) = box27719_1_gram10_run0 :=
  box27719_1_gram10_run0_eq

def box27719_1_gram10 : Tree 12 := .close 8 0x613063b9b3a8b3a5ba65a65396a06310
private theorem box27719_1_gram10_checked : box27719_1_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box27719_1_gram10_run (by decide +kernel)

private def box27719_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram9_right.bind (run row27719Orientation.signs 18 0x42a7a490a2b5a953a051a9b042b0b49052b6a386ba65a653b062b261b061506121606310))).map Grid.toRows)
private def box27719_1_gram11_run0 : Option (Grid 12) := box27719_1_gram11_run0Rows.map Grid.ofRows
private theorem box27719_1_gram11_run0_eq : (box27719_1_gram9_right.bind (run row27719Orientation.signs 18 0x42a7a490a2b5a953a051a9b042b0b49052b6a386ba65a653b062b261b061506121606310)) = box27719_1_gram11_run0 := by decide +kernel

private theorem box27719_1_gram11_run : box27719_1_gram9_right.bind (run row27719Orientation.signs 18 0x42a7a490a2b5a953a051a9b042b0b49052b6a386ba65a653b062b261b061506121606310) = box27719_1_gram11_run0 :=
  box27719_1_gram11_run0_eq

def box27719_1_gram11 : Tree 12 := .close 18 0x42a7a490a2b5a953a051a9b042b0b49052b6a386ba65a653b062b261b061506121606310
private theorem box27719_1_gram11_checked : box27719_1_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box27719_1_gram11_run (by decide +kernel)

def box27719_1_gram9 : Tree 12 := .split 25 0xa983a38663b996a0a983a38663b996a0a983a0838061a051b3213210b3a8a386ba65a165a65386b1ba61b261506121606310 0 6 (133334497181351) box27719_1_gram10 box27719_1_gram11
private theorem box27719_1_gram9_checked : box27719_1_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_1_gram9_run box27719_1_gram9_left_eq box27719_1_gram9_right_eq box27719_1_gram10_checked box27719_1_gram11_checked

private def box27719_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram8_right.bind (run row27719Orientation.signs 16 0x648184b164b16481b49084b986b184b1b0616451b49054909650b165b0615061))).map Grid.toRows)
private def box27719_1_gram12_run0 : Option (Grid 12) := box27719_1_gram12_run0Rows.map Grid.ofRows
private theorem box27719_1_gram12_run0_eq : (box27719_1_gram8_right.bind (run row27719Orientation.signs 16 0x648184b164b16481b49084b986b184b1b0616451b49054909650b165b0615061)) = box27719_1_gram12_run0 := by decide +kernel

private theorem box27719_1_gram12_run : box27719_1_gram8_right.bind (run row27719Orientation.signs 16 0x648184b164b16481b49084b986b184b1b0616451b49054909650b165b0615061) = box27719_1_gram12_run0 :=
  box27719_1_gram12_run0_eq

private def box27719_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram12_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27719_1_gram12_left : Option (Grid 12) := box27719_1_gram12_leftRows.map Grid.ofRows
private theorem box27719_1_gram12_left_eq : splitChild? row27719Orientation.signs box27719_1_gram12_run0 0 0 0 6 (133334497181351) false = box27719_1_gram12_left := by decide +kernel

private def box27719_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram12_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27719_1_gram12_right : Option (Grid 12) := box27719_1_gram12_rightRows.map Grid.ofRows
private theorem box27719_1_gram12_right_eq : splitChild? row27719Orientation.signs box27719_1_gram12_run0 0 0 0 6 (133334497181351) true = box27719_1_gram12_right := by decide +kernel

private def box27719_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram12_left.bind (run row27719Orientation.signs 21 0xb653b3615361613063b9b3a8a386ba659653ba61b321325052b6a1655263a653b2615061216096406310))).map Grid.toRows)
private def box27719_1_gram13_run0 : Option (Grid 12) := box27719_1_gram13_run0Rows.map Grid.ofRows
private theorem box27719_1_gram13_run0_eq : (box27719_1_gram12_left.bind (run row27719Orientation.signs 21 0xb653b3615361613063b9b3a8a386ba659653ba61b321325052b6a1655263a653b2615061216096406310)) = box27719_1_gram13_run0 := by decide +kernel

private theorem box27719_1_gram13_run : box27719_1_gram12_left.bind (run row27719Orientation.signs 21 0xb653b3615361613063b9b3a8a386ba659653ba61b321325052b6a1655263a653b2615061216096406310) = box27719_1_gram13_run0 :=
  box27719_1_gram13_run0_eq

def box27719_1_gram13 : Tree 12 := .close 21 0xb653b3615361613063b9b3a8a386ba659653ba61b321325052b6a1655263a653b2615061216096406310
private theorem box27719_1_gram13_checked : box27719_1_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box27719_1_gram13_run (by decide +kernel)

private def box27719_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram12_right.bind (run row27719Orientation.signs 19 0x42a7a486a263321021b4648142a7a486a25384b142b1b490321052b6a386b261b06121606310))).map Grid.toRows)
private def box27719_1_gram14_run0 : Option (Grid 12) := box27719_1_gram14_run0Rows.map Grid.ofRows
private theorem box27719_1_gram14_run0_eq : (box27719_1_gram12_right.bind (run row27719Orientation.signs 19 0x42a7a486a263321021b4648142a7a486a25384b142b1b490321052b6a386b261b06121606310)) = box27719_1_gram14_run0 := by decide +kernel

private theorem box27719_1_gram14_run : box27719_1_gram12_right.bind (run row27719Orientation.signs 19 0x42a7a486a263321021b4648142a7a486a25384b142b1b490321052b6a386b261b06121606310) = box27719_1_gram14_run0 :=
  box27719_1_gram14_run0_eq

def box27719_1_gram14 : Tree 12 := .close 19 0x42a7a486a263321021b4648142a7a486a25384b142b1b490321052b6a386b261b06121606310
private theorem box27719_1_gram14_checked : box27719_1_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box27719_1_gram14_run (by decide +kernel)

def box27719_1_gram12 : Tree 12 := .split 16 0x648184b164b16481b49084b986b184b1b0616451b49054909650b165b0615061 0 6 (133334497181351) box27719_1_gram13 box27719_1_gram14
private theorem box27719_1_gram12_checked : box27719_1_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_1_gram12_run box27719_1_gram12_left_eq box27719_1_gram12_right_eq box27719_1_gram13_checked box27719_1_gram14_checked

def box27719_1_gram8 : Tree 12 := .split 1 0xb065 1 6 (65744366799136) box27719_1_gram9 box27719_1_gram12
private theorem box27719_1_gram8_checked : box27719_1_gram8.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box27719_1_gram8_run box27719_1_gram8_left_eq box27719_1_gram8_right_eq box27719_1_gram9_checked box27719_1_gram12_checked

private theorem box27719_1_gram15_run : box27719_1_gram7_right.bind (run row27719Orientation.signs 0 0x0) = box27719_1_gram7_right :=
  run_from_zero row27719Orientation.signs 0 box27719_1_gram7_right

private def box27719_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram7_right 0 0 1 6 (67294792392333) false).map Grid.toRows)
private def box27719_1_gram15_left : Option (Grid 12) := box27719_1_gram15_leftRows.map Grid.ofRows
private theorem box27719_1_gram15_left_eq : splitChild? row27719Orientation.signs box27719_1_gram7_right 0 0 1 6 (67294792392333) false = box27719_1_gram15_left := by decide +kernel

private def box27719_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram7_right 0 0 1 6 (67294792392333) true).map Grid.toRows)
private def box27719_1_gram15_right : Option (Grid 12) := box27719_1_gram15_rightRows.map Grid.ofRows
private theorem box27719_1_gram15_right_eq : splitChild? row27719Orientation.signs box27719_1_gram7_right 0 0 1 6 (67294792392333) true = box27719_1_gram15_right := by decide +kernel

private def box27719_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram15_left.bind (run row27719Orientation.signs 10 0xb261a05121b082b6a165b065b261b06150612160))).map Grid.toRows)
private def box27719_1_gram16_run0 : Option (Grid 12) := box27719_1_gram16_run0Rows.map Grid.ofRows
private theorem box27719_1_gram16_run0_eq : (box27719_1_gram15_left.bind (run row27719Orientation.signs 10 0xb261a05121b082b6a165b065b261b06150612160)) = box27719_1_gram16_run0 := by decide +kernel

private theorem box27719_1_gram16_run : box27719_1_gram15_left.bind (run row27719Orientation.signs 10 0xb261a05121b082b6a165b065b261b06150612160) = box27719_1_gram16_run0 :=
  box27719_1_gram16_run0_eq

private def box27719_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram16_run0 0 0 1 6 (44939607163391) false).map Grid.toRows)
private def box27719_1_gram16_left : Option (Grid 12) := box27719_1_gram16_leftRows.map Grid.ofRows
private theorem box27719_1_gram16_left_eq : splitChild? row27719Orientation.signs box27719_1_gram16_run0 0 0 1 6 (44939607163391) false = box27719_1_gram16_left := by decide +kernel

private def box27719_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram16_run0 0 0 1 6 (44939607163391) true).map Grid.toRows)
private def box27719_1_gram16_right : Option (Grid 12) := box27719_1_gram16_rightRows.map Grid.ofRows
private theorem box27719_1_gram16_right_eq : splitChild? row27719Orientation.signs box27719_1_gram16_run0 0 0 1 6 (44939607163391) true = box27719_1_gram16_right := by decide +kernel

private def box27719_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram16_left.bind (run row27719Orientation.signs 19 0x42a7a2b5ba65a65342b1ba61b261a4b021b0b490531052b6b065a065b26150616351602121b0))).map Grid.toRows)
private def box27719_1_gram17_run0 : Option (Grid 12) := box27719_1_gram17_run0Rows.map Grid.ofRows
private theorem box27719_1_gram17_run0_eq : (box27719_1_gram16_left.bind (run row27719Orientation.signs 19 0x42a7a2b5ba65a65342b1ba61b261a4b021b0b490531052b6b065a065b26150616351602121b0)) = box27719_1_gram17_run0 := by decide +kernel

private theorem box27719_1_gram17_run : box27719_1_gram16_left.bind (run row27719Orientation.signs 19 0x42a7a2b5ba65a65342b1ba61b261a4b021b0b490531052b6b065a065b26150616351602121b0) = box27719_1_gram17_run0 :=
  box27719_1_gram17_run0_eq

def box27719_1_gram17 : Tree 12 := .close 19 0x42a7a2b5ba65a65342b1ba61b261a4b021b0b490531052b6b065a065b26150616351602121b0
private theorem box27719_1_gram17_checked : box27719_1_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box27719_1_gram17_run (by decide +kernel)

private def box27719_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram16_right.bind (run row27719Orientation.signs 32 0xa094a953a47242b1a25121b0b49042a7a386a983a28382b1b2615261b061a451a0516321602121b063103210a386a18686b1b261b0616321602121b0549063103210b16521b0))).map Grid.toRows)
private def box27719_1_gram18_run0 : Option (Grid 12) := box27719_1_gram18_run0Rows.map Grid.ofRows
private theorem box27719_1_gram18_run0_eq : (box27719_1_gram16_right.bind (run row27719Orientation.signs 32 0xa094a953a47242b1a25121b0b49042a7a386a983a28382b1b2615261b061a451a0516321602121b063103210a386a18686b1b261b0616321602121b0549063103210b16521b0)) = box27719_1_gram18_run0 := by decide +kernel

private def box27719_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram18_run0.bind (run row27719Orientation.signs 3 0xa094a953a472))).map Grid.toRows)
private def box27719_1_gram18_run32 : Option (Grid 12) := box27719_1_gram18_run32Rows.map Grid.ofRows
private theorem box27719_1_gram18_run32_eq : (box27719_1_gram18_run0.bind (run row27719Orientation.signs 3 0xa094a953a472)) = box27719_1_gram18_run32 := by decide +kernel

private theorem box27719_1_gram18_run : box27719_1_gram16_right.bind (run row27719Orientation.signs 35 0xa094a953a47242b1a25121b0b49042a7a386a983a28382b1b2615261b061a451a0516321602121b063103210a386a18686b1b261b0616321602121b0549063103210b16521b0) = box27719_1_gram18_run32 :=
  run_from_eq row27719Orientation.signs 32 3 0xa094a953a47242b1a25121b0b49042a7a386a983a28382b1b2615261b061a451a0516321602121b063103210a386a18686b1b261b0616321602121b0549063103210b16521b0 box27719_1_gram18_run0_eq (box27719_1_gram18_run32_eq)

def box27719_1_gram18 : Tree 12 := .close 35 0xa094a953a47242b1a25121b0b49042a7a386a983a28382b1b2615261b061a451a0516321602121b063103210a386a18686b1b261b0616321602121b0549063103210b16521b0
private theorem box27719_1_gram18_checked : box27719_1_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27719_1_gram18_run (by decide +kernel)

def box27719_1_gram16 : Tree 12 := .split 10 0xb261a05121b082b6a165b065b261b06150612160 1 6 (44939607163391) box27719_1_gram17 box27719_1_gram18
private theorem box27719_1_gram16_checked : box27719_1_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box27719_1_gram16_run box27719_1_gram16_left_eq box27719_1_gram16_right_eq box27719_1_gram17_checked box27719_1_gram18_checked

private def box27719_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram15_right.bind (run row27719Orientation.signs 9 0x86b184b154b182b6b165b065b26150612160))).map Grid.toRows)
private def box27719_1_gram19_run0 : Option (Grid 12) := box27719_1_gram19_run0Rows.map Grid.ofRows
private theorem box27719_1_gram19_run0_eq : (box27719_1_gram15_right.bind (run row27719Orientation.signs 9 0x86b184b154b182b6b165b065b26150612160)) = box27719_1_gram19_run0 := by decide +kernel

private theorem box27719_1_gram19_run : box27719_1_gram15_right.bind (run row27719Orientation.signs 9 0x86b184b154b182b6b165b065b26150612160) = box27719_1_gram19_run0 :=
  box27719_1_gram19_run0_eq

private def box27719_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram19_run0 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27719_1_gram19_left : Option (Grid 12) := box27719_1_gram19_leftRows.map Grid.ofRows
private theorem box27719_1_gram19_left_eq : splitChild? row27719Orientation.signs box27719_1_gram19_run0 0 0 0 6 (180796002362036) false = box27719_1_gram19_left := by decide +kernel

private def box27719_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram19_run0 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27719_1_gram19_right : Option (Grid 12) := box27719_1_gram19_rightRows.map Grid.ofRows
private theorem box27719_1_gram19_right_eq : splitChild? row27719Orientation.signs box27719_1_gram19_run0 0 0 0 6 (180796002362036) true = box27719_1_gram19_right := by decide +kernel

private def box27719_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram19_left.bind (run row27719Orientation.signs 28 0x42a7a26342b1b261321021b442a7a48684b184b9a25364b142b164816451842142b0b4905490321052b6a38682b1b261b061506121606310))).map Grid.toRows)
private def box27719_1_gram20_run0 : Option (Grid 12) := box27719_1_gram20_run0Rows.map Grid.ofRows
private theorem box27719_1_gram20_run0_eq : (box27719_1_gram19_left.bind (run row27719Orientation.signs 28 0x42a7a26342b1b261321021b442a7a48684b184b9a25364b142b164816451842142b0b4905490321052b6a38682b1b261b061506121606310)) = box27719_1_gram20_run0 := by decide +kernel

private theorem box27719_1_gram20_run : box27719_1_gram19_left.bind (run row27719Orientation.signs 28 0x42a7a26342b1b261321021b442a7a48684b184b9a25364b142b164816451842142b0b4905490321052b6a38682b1b261b061506121606310) = box27719_1_gram20_run0 :=
  box27719_1_gram20_run0_eq

def box27719_1_gram20 : Tree 12 := .close 28 0x42a7a26342b1b261321021b442a7a48684b184b9a25364b142b164816451842142b0b4905490321052b6a38682b1b261b061506121606310
private theorem box27719_1_gram20_checked : box27719_1_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box27719_1_gram20_run (by decide +kernel)

private def box27719_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram19_right.bind (run row27719Orientation.signs 3 0x3210a3866310))).map Grid.toRows)
private def box27719_1_gram21_run0 : Option (Grid 12) := box27719_1_gram21_run0Rows.map Grid.ofRows
private theorem box27719_1_gram21_run0_eq : (box27719_1_gram19_right.bind (run row27719Orientation.signs 3 0x3210a3866310)) = box27719_1_gram21_run0 := by decide +kernel

private theorem box27719_1_gram21_run : box27719_1_gram19_right.bind (run row27719Orientation.signs 3 0x3210a3866310) = box27719_1_gram21_run0 :=
  box27719_1_gram21_run0_eq

private def box27719_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram21_run0 0 0 1 6 (89649977621275) false).map Grid.toRows)
private def box27719_1_gram21_left : Option (Grid 12) := box27719_1_gram21_leftRows.map Grid.ofRows
private theorem box27719_1_gram21_left_eq : splitChild? row27719Orientation.signs box27719_1_gram21_run0 0 0 1 6 (89649977621275) false = box27719_1_gram21_left := by decide +kernel

private def box27719_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram21_run0 0 0 1 6 (89649977621275) true).map Grid.toRows)
private def box27719_1_gram21_right : Option (Grid 12) := box27719_1_gram21_rightRows.map Grid.ofRows
private theorem box27719_1_gram21_right_eq : splitChild? row27719Orientation.signs box27719_1_gram21_run0 0 0 1 6 (89649977621275) true = box27719_1_gram21_right := by decide +kernel

private def box27719_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram21_left.bind (run row27719Orientation.signs 32 0x925454a3a493a953925354b2a47243b142b15261a251b32121b0b490a940321043b942a7a386a983a283a47286b182b142b140b1b2615261b061a451a051b32121b0b4905490321092b6a386a186b165a2638163965386b1b261b061506121606310))).map Grid.toRows)
private def box27719_1_gram22_run0 : Option (Grid 12) := box27719_1_gram22_run0Rows.map Grid.ofRows
private theorem box27719_1_gram22_run0_eq : (box27719_1_gram21_left.bind (run row27719Orientation.signs 32 0x925454a3a493a953925354b2a47243b142b15261a251b32121b0b490a940321043b942a7a386a983a283a47286b182b142b140b1b2615261b061a451a051b32121b0b4905490321092b6a386a186b165a2638163965386b1b261b061506121606310)) = box27719_1_gram22_run0 := by decide +kernel

private def box27719_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram22_run0.bind (run row27719Orientation.signs 17 0x925454a3a493a953925354b2a47243b142b15261a251b32121b0b490a940321043b9))).map Grid.toRows)
private def box27719_1_gram22_run32 : Option (Grid 12) := box27719_1_gram22_run32Rows.map Grid.ofRows
private theorem box27719_1_gram22_run32_eq : (box27719_1_gram22_run0.bind (run row27719Orientation.signs 17 0x925454a3a493a953925354b2a47243b142b15261a251b32121b0b490a940321043b9)) = box27719_1_gram22_run32 := by decide +kernel

private theorem box27719_1_gram22_run : box27719_1_gram21_left.bind (run row27719Orientation.signs 49 0x925454a3a493a953925354b2a47243b142b15261a251b32121b0b490a940321043b942a7a386a983a283a47286b182b142b140b1b2615261b061a451a051b32121b0b4905490321092b6a386a186b165a2638163965386b1b261b061506121606310) = box27719_1_gram22_run32 :=
  run_from_eq row27719Orientation.signs 32 17 0x925454a3a493a953925354b2a47243b142b15261a251b32121b0b490a940321043b942a7a386a983a283a47286b182b142b140b1b2615261b061a451a051b32121b0b4905490321092b6a386a186b165a2638163965386b1b261b061506121606310 box27719_1_gram22_run0_eq (box27719_1_gram22_run32_eq)

def box27719_1_gram22 : Tree 12 := .close 49 0x925454a3a493a953925354b2a47243b142b15261a251b32121b0b490a940321043b942a7a386a983a283a47286b182b142b140b1b2615261b061a451a051b32121b0b4905490321092b6a386a186b165a2638163965386b1b261b061506121606310
private theorem box27719_1_gram22_checked : box27719_1_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box27719_1_gram22_run (by decide +kernel)

private def box27719_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram21_right.bind (run row27719Orientation.signs 15 0x42a7a463a26364b142b1b490321043b9a386b365b165b061645121606310))).map Grid.toRows)
private def box27719_1_gram23_run0 : Option (Grid 12) := box27719_1_gram23_run0Rows.map Grid.ofRows
private theorem box27719_1_gram23_run0_eq : (box27719_1_gram21_right.bind (run row27719Orientation.signs 15 0x42a7a463a26364b142b1b490321043b9a386b365b165b061645121606310)) = box27719_1_gram23_run0 := by decide +kernel

private theorem box27719_1_gram23_run : box27719_1_gram21_right.bind (run row27719Orientation.signs 15 0x42a7a463a26364b142b1b490321043b9a386b365b165b061645121606310) = box27719_1_gram23_run0 :=
  box27719_1_gram23_run0_eq

def box27719_1_gram23 : Tree 12 := .close 15 0x42a7a463a26364b142b1b490321043b9a386b365b165b061645121606310
private theorem box27719_1_gram23_checked : box27719_1_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27719_1_gram23_run (by decide +kernel)

def box27719_1_gram21 : Tree 12 := .split 3 0x3210a3866310 1 6 (89649977621275) box27719_1_gram22 box27719_1_gram23
private theorem box27719_1_gram21_checked : box27719_1_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box27719_1_gram21_run box27719_1_gram21_left_eq box27719_1_gram21_right_eq box27719_1_gram22_checked box27719_1_gram23_checked

def box27719_1_gram19 : Tree 12 := .split 9 0x86b184b154b182b6b165b065b26150612160 0 6 (180796002362036) box27719_1_gram20 box27719_1_gram21
private theorem box27719_1_gram19_checked : box27719_1_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box27719_1_gram19_run box27719_1_gram19_left_eq box27719_1_gram19_right_eq box27719_1_gram20_checked box27719_1_gram21_checked

def box27719_1_gram15 : Tree 12 := .split 0 0x0 1 6 (67294792392333) box27719_1_gram16 box27719_1_gram19
private theorem box27719_1_gram15_checked : box27719_1_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box27719_1_gram15_run box27719_1_gram15_left_eq box27719_1_gram15_right_eq box27719_1_gram16_checked box27719_1_gram19_checked

def box27719_1_gram7 : Tree 12 := .split 1 0x5061 0 6 (157065249771694) box27719_1_gram8 box27719_1_gram15
private theorem box27719_1_gram7_checked : box27719_1_gram7.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box27719_1_gram7_run box27719_1_gram7_left_eq box27719_1_gram7_right_eq box27719_1_gram8_checked box27719_1_gram15_checked

private theorem box27719_1_gram24_run : box27719_1_gram6_right.bind (run row27719Orientation.signs 0 0x0) = box27719_1_gram6_right :=
  run_from_zero row27719Orientation.signs 0 box27719_1_gram6_right

private def box27719_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram6_right 0 0 0 6 (157065249771694) false).map Grid.toRows)
private def box27719_1_gram24_left : Option (Grid 12) := box27719_1_gram24_leftRows.map Grid.ofRows
private theorem box27719_1_gram24_left_eq : splitChild? row27719Orientation.signs box27719_1_gram6_right 0 0 0 6 (157065249771694) false = box27719_1_gram24_left := by decide +kernel

private def box27719_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram6_right 0 0 0 6 (157065249771694) true).map Grid.toRows)
private def box27719_1_gram24_right : Option (Grid 12) := box27719_1_gram24_rightRows.map Grid.ofRows
private theorem box27719_1_gram24_right_eq : splitChild? row27719Orientation.signs box27719_1_gram6_right 0 0 0 6 (157065249771694) true = box27719_1_gram24_right := by decide +kernel

private def box27719_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram24_left.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_1_gram25_run0 : Option (Grid 12) := box27719_1_gram25_run0Rows.map Grid.ofRows
private theorem box27719_1_gram25_run0_eq : (box27719_1_gram24_left.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_1_gram25_run0 := by decide +kernel

private theorem box27719_1_gram25_run : box27719_1_gram24_left.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_1_gram25_run0 :=
  box27719_1_gram25_run0_eq

private def box27719_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram25_run0 0 0 1 6 (158265958901298) false).map Grid.toRows)
private def box27719_1_gram25_left : Option (Grid 12) := box27719_1_gram25_leftRows.map Grid.ofRows
private theorem box27719_1_gram25_left_eq : splitChild? row27719Orientation.signs box27719_1_gram25_run0 0 0 1 6 (158265958901298) false = box27719_1_gram25_left := by decide +kernel

private def box27719_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram25_run0 0 0 1 6 (158265958901298) true).map Grid.toRows)
private def box27719_1_gram25_right : Option (Grid 12) := box27719_1_gram25_rightRows.map Grid.ofRows
private theorem box27719_1_gram25_right_eq : splitChild? row27719Orientation.signs box27719_1_gram25_run0 0 0 1 6 (158265958901298) true = box27719_1_gram25_right := by decide +kernel

private def box27719_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram25_left.bind (run row27719Orientation.signs 20 0xa486648184b164b1b490325084b9b083b0616451b49054905260a386b365b165b061806150616310))).map Grid.toRows)
private def box27719_1_gram26_run0 : Option (Grid 12) := box27719_1_gram26_run0Rows.map Grid.ofRows
private theorem box27719_1_gram26_run0_eq : (box27719_1_gram25_left.bind (run row27719Orientation.signs 20 0xa486648184b164b1b490325084b9b083b0616451b49054905260a386b365b165b061806150616310)) = box27719_1_gram26_run0 := by decide +kernel

private theorem box27719_1_gram26_run : box27719_1_gram25_left.bind (run row27719Orientation.signs 20 0xa486648184b164b1b490325084b9b083b0616451b49054905260a386b365b165b061806150616310) = box27719_1_gram26_run0 :=
  box27719_1_gram26_run0_eq

private def box27719_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram26_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box27719_1_gram26_left : Option (Grid 12) := box27719_1_gram26_leftRows.map Grid.ofRows
private theorem box27719_1_gram26_left_eq : splitChild? row27719Orientation.signs box27719_1_gram26_run0 0 0 0 6 (133334497181351) false = box27719_1_gram26_left := by decide +kernel

private def box27719_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram26_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box27719_1_gram26_right : Option (Grid 12) := box27719_1_gram26_rightRows.map Grid.ofRows
private theorem box27719_1_gram26_right_eq : splitChild? row27719Orientation.signs box27719_1_gram26_run0 0 0 0 6 (133334497181351) true = box27719_1_gram26_right := by decide +kernel

private def box27719_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram26_left.bind (run row27719Orientation.signs 10 0x642042a7a486a26384b1b4903210b06121606310))).map Grid.toRows)
private def box27719_1_gram27_run0 : Option (Grid 12) := box27719_1_gram27_run0Rows.map Grid.ofRows
private theorem box27719_1_gram27_run0_eq : (box27719_1_gram26_left.bind (run row27719Orientation.signs 10 0x642042a7a486a26384b1b4903210b06121606310)) = box27719_1_gram27_run0 := by decide +kernel

private theorem box27719_1_gram27_run : box27719_1_gram26_left.bind (run row27719Orientation.signs 10 0x642042a7a486a26384b1b4903210b06121606310) = box27719_1_gram27_run0 :=
  box27719_1_gram27_run0_eq

def box27719_1_gram27 : Tree 12 := .close 10 0x642042a7a486a26384b1b4903210b06121606310
private theorem box27719_1_gram27_checked : box27719_1_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box27719_1_gram27_run (by decide +kernel)

private def box27719_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram26_right.bind (run row27719Orientation.signs 10 0x642042a7a2634062325042a7a386a26352606310))).map Grid.toRows)
private def box27719_1_gram28_run0 : Option (Grid 12) := box27719_1_gram28_run0Rows.map Grid.ofRows
private theorem box27719_1_gram28_run0_eq : (box27719_1_gram26_right.bind (run row27719Orientation.signs 10 0x642042a7a2634062325042a7a386a26352606310)) = box27719_1_gram28_run0 := by decide +kernel

private theorem box27719_1_gram28_run : box27719_1_gram26_right.bind (run row27719Orientation.signs 10 0x642042a7a2634062325042a7a386a26352606310) = box27719_1_gram28_run0 :=
  box27719_1_gram28_run0_eq

def box27719_1_gram28 : Tree 12 := .close 10 0x642042a7a2634062325042a7a386a26352606310
private theorem box27719_1_gram28_checked : box27719_1_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box27719_1_gram28_run (by decide +kernel)

def box27719_1_gram26 : Tree 12 := .split 20 0xa486648184b164b1b490325084b9b083b0616451b49054905260a386b365b165b061806150616310 0 6 (133334497181351) box27719_1_gram27 box27719_1_gram28
private theorem box27719_1_gram26_checked : box27719_1_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram25_left = true :=
  Tree.checkToFrom_split_eq box27719_1_gram26_run box27719_1_gram26_left_eq box27719_1_gram26_right_eq box27719_1_gram27_checked box27719_1_gram28_checked

private def box27719_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram25_right.bind (run row27719Orientation.signs 32 0x42b1b451b2414231b4215421b240524021305420321042a743a6a486b26521b4a263526384b142513250b2402130642084b942a784a6b265a463a26352636451b4903250642042a7a463a263526384b154b16451b04154903210a386b165b065506121606310))).map Grid.toRows)
private def box27719_1_gram29_run0 : Option (Grid 12) := box27719_1_gram29_run0Rows.map Grid.ofRows
private theorem box27719_1_gram29_run0_eq : (box27719_1_gram25_right.bind (run row27719Orientation.signs 32 0x42b1b451b2414231b4215421b240524021305420321042a743a6a486b26521b4a263526384b142513250b2402130642084b942a784a6b265a463a26352636451b4903250642042a7a463a263526384b154b16451b04154903210a386b165b065506121606310)) = box27719_1_gram29_run0 := by decide +kernel

private def box27719_1_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram29_run0.bind (run row27719Orientation.signs 19 0x42b1b451b2414231b4215421b240524021305420321042a743a6a486b26521b4a263526384b1))).map Grid.toRows)
private def box27719_1_gram29_run32 : Option (Grid 12) := box27719_1_gram29_run32Rows.map Grid.ofRows
private theorem box27719_1_gram29_run32_eq : (box27719_1_gram29_run0.bind (run row27719Orientation.signs 19 0x42b1b451b2414231b4215421b240524021305420321042a743a6a486b26521b4a263526384b1)) = box27719_1_gram29_run32 := by decide +kernel

private theorem box27719_1_gram29_run : box27719_1_gram25_right.bind (run row27719Orientation.signs 51 0x42b1b451b2414231b4215421b240524021305420321042a743a6a486b26521b4a263526384b142513250b2402130642084b942a784a6b265a463a26352636451b4903250642042a7a463a263526384b154b16451b04154903210a386b165b065506121606310) = box27719_1_gram29_run32 :=
  run_from_eq row27719Orientation.signs 32 19 0x42b1b451b2414231b4215421b240524021305420321042a743a6a486b26521b4a263526384b142513250b2402130642084b942a784a6b265a463a26352636451b4903250642042a7a463a263526384b154b16451b04154903210a386b165b065506121606310 box27719_1_gram29_run0_eq (box27719_1_gram29_run32_eq)

def box27719_1_gram29 : Tree 12 := .close 51 0x42b1b451b2414231b4215421b240524021305420321042a743a6a486b26521b4a263526384b142513250b2402130642084b942a784a6b265a463a26352636451b4903250642042a7a463a263526384b154b16451b04154903210a386b165b065506121606310
private theorem box27719_1_gram29_checked : box27719_1_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box27719_1_gram29_run (by decide +kernel)

def box27719_1_gram25 : Tree 12 := .split 2 0xb0655061 1 6 (158265958901298) box27719_1_gram26 box27719_1_gram29
private theorem box27719_1_gram25_checked : box27719_1_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box27719_1_gram25_run box27719_1_gram25_left_eq box27719_1_gram25_right_eq box27719_1_gram26_checked box27719_1_gram29_checked

private theorem box27719_1_gram30_run : box27719_1_gram24_right.bind (run row27719Orientation.signs 0 0x0) = box27719_1_gram24_right :=
  run_from_zero row27719Orientation.signs 0 box27719_1_gram24_right

private def box27719_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram24_right 0 0 1 6 (158265958901298) false).map Grid.toRows)
private def box27719_1_gram30_left : Option (Grid 12) := box27719_1_gram30_leftRows.map Grid.ofRows
private theorem box27719_1_gram30_left_eq : splitChild? row27719Orientation.signs box27719_1_gram24_right 0 0 1 6 (158265958901298) false = box27719_1_gram30_left := by decide +kernel

private def box27719_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram24_right 0 0 1 6 (158265958901298) true).map Grid.toRows)
private def box27719_1_gram30_right : Option (Grid 12) := box27719_1_gram30_rightRows.map Grid.ofRows
private theorem box27719_1_gram30_right_eq : splitChild? row27719Orientation.signs box27719_1_gram24_right 0 0 1 6 (158265958901298) true = box27719_1_gram30_right := by decide +kernel

private def box27719_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram30_left.bind (run row27719Orientation.signs 4 0xb265b16552612160))).map Grid.toRows)
private def box27719_1_gram31_run0 : Option (Grid 12) := box27719_1_gram31_run0Rows.map Grid.ofRows
private theorem box27719_1_gram31_run0_eq : (box27719_1_gram30_left.bind (run row27719Orientation.signs 4 0xb265b16552612160)) = box27719_1_gram31_run0 := by decide +kernel

private theorem box27719_1_gram31_run : box27719_1_gram30_left.bind (run row27719Orientation.signs 4 0xb265b16552612160) = box27719_1_gram31_run0 :=
  box27719_1_gram31_run0_eq

private def box27719_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram31_run0 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27719_1_gram31_left : Option (Grid 12) := box27719_1_gram31_leftRows.map Grid.ofRows
private theorem box27719_1_gram31_left_eq : splitChild? row27719Orientation.signs box27719_1_gram31_run0 0 0 0 6 (180796002362036) false = box27719_1_gram31_left := by decide +kernel

private def box27719_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram31_run0 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27719_1_gram31_right : Option (Grid 12) := box27719_1_gram31_rightRows.map Grid.ofRows
private theorem box27719_1_gram31_right_eq : splitChild? row27719Orientation.signs box27719_1_gram31_run0 0 0 0 6 (180796002362036) true = box27719_1_gram31_right := by decide +kernel

private def box27719_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram31_left.bind (run row27719Orientation.signs 26 0xb461642042a7a463406264b142b1b49042a7b083a463a263b06164515490325043b9a386b365b065b26152618061506121606310))).map Grid.toRows)
private def box27719_1_gram32_run0 : Option (Grid 12) := box27719_1_gram32_run0Rows.map Grid.ofRows
private theorem box27719_1_gram32_run0_eq : (box27719_1_gram31_left.bind (run row27719Orientation.signs 26 0xb461642042a7a463406264b142b1b49042a7b083a463a263b06164515490325043b9a386b365b065b26152618061506121606310)) = box27719_1_gram32_run0 := by decide +kernel

private theorem box27719_1_gram32_run : box27719_1_gram31_left.bind (run row27719Orientation.signs 26 0xb461642042a7a463406264b142b1b49042a7b083a463a263b06164515490325043b9a386b365b065b26152618061506121606310) = box27719_1_gram32_run0 :=
  box27719_1_gram32_run0_eq

def box27719_1_gram32 : Tree 12 := .close 26 0xb461642042a7a463406264b142b1b49042a7b083a463a263b06164515490325043b9a386b365b065b26152618061506121606310
private theorem box27719_1_gram32_checked : box27719_1_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram31_left = true :=
  Tree.checkToFrom_close_eq box27719_1_gram32_run (by decide +kernel)

private def box27719_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram31_right.bind (run row27719Orientation.signs 8 0x321043b9a386b365b065506121606310))).map Grid.toRows)
private def box27719_1_gram33_run0 : Option (Grid 12) := box27719_1_gram33_run0Rows.map Grid.ofRows
private theorem box27719_1_gram33_run0_eq : (box27719_1_gram31_right.bind (run row27719Orientation.signs 8 0x321043b9a386b365b065506121606310)) = box27719_1_gram33_run0 := by decide +kernel

private theorem box27719_1_gram33_run : box27719_1_gram31_right.bind (run row27719Orientation.signs 8 0x321043b9a386b365b065506121606310) = box27719_1_gram33_run0 :=
  box27719_1_gram33_run0_eq

private def box27719_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram33_run0 0 0 1 6 (135135560875757) false).map Grid.toRows)
private def box27719_1_gram33_left : Option (Grid 12) := box27719_1_gram33_leftRows.map Grid.ofRows
private theorem box27719_1_gram33_left_eq : splitChild? row27719Orientation.signs box27719_1_gram33_run0 0 0 1 6 (135135560875757) false = box27719_1_gram33_left := by decide +kernel

private def box27719_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram33_run0 0 0 1 6 (135135560875757) true).map Grid.toRows)
private def box27719_1_gram33_right : Option (Grid 12) := box27719_1_gram33_rightRows.map Grid.ofRows
private theorem box27719_1_gram33_right_eq : splitChild? row27719Orientation.signs box27719_1_gram33_run0 0 0 1 6 (135135560875757) true = box27719_1_gram33_right := by decide +kernel

private def box27719_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram33_left.bind (run row27719Orientation.signs 26 0x32a632a5a274a463a47264b142b16451b4905490321043b942a7a386b365b165a463a26386b1b2615261b0616451643121606310))).map Grid.toRows)
private def box27719_1_gram34_run0 : Option (Grid 12) := box27719_1_gram34_run0Rows.map Grid.ofRows
private theorem box27719_1_gram34_run0_eq : (box27719_1_gram33_left.bind (run row27719Orientation.signs 26 0x32a632a5a274a463a47264b142b16451b4905490321043b942a7a386b365b165a463a26386b1b2615261b0616451643121606310)) = box27719_1_gram34_run0 := by decide +kernel

private theorem box27719_1_gram34_run : box27719_1_gram33_left.bind (run row27719Orientation.signs 26 0x32a632a5a274a463a47264b142b16451b4905490321043b942a7a386b365b165a463a26386b1b2615261b0616451643121606310) = box27719_1_gram34_run0 :=
  box27719_1_gram34_run0_eq

def box27719_1_gram34 : Tree 12 := .close 26 0x32a632a5a274a463a47264b142b16451b4905490321043b942a7a386b365b165a463a26386b1b2615261b0616451643121606310
private theorem box27719_1_gram34_checked : box27719_1_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box27719_1_gram34_run (by decide +kernel)

private def box27719_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram33_right.bind (run row27719Orientation.signs 21 0xa274a463a263a47264b142b1b2616451b4905490325042a7a386b165a463a263b0615061645164316310))).map Grid.toRows)
private def box27719_1_gram35_run0 : Option (Grid 12) := box27719_1_gram35_run0Rows.map Grid.ofRows
private theorem box27719_1_gram35_run0_eq : (box27719_1_gram33_right.bind (run row27719Orientation.signs 21 0xa274a463a263a47264b142b1b2616451b4905490325042a7a386b165a463a263b0615061645164316310)) = box27719_1_gram35_run0 := by decide +kernel

private theorem box27719_1_gram35_run : box27719_1_gram33_right.bind (run row27719Orientation.signs 21 0xa274a463a263a47264b142b1b2616451b4905490325042a7a386b165a463a263b0615061645164316310) = box27719_1_gram35_run0 :=
  box27719_1_gram35_run0_eq

def box27719_1_gram35 : Tree 12 := .close 21 0xa274a463a263a47264b142b1b2616451b4905490325042a7a386b165a463a263b0615061645164316310
private theorem box27719_1_gram35_checked : box27719_1_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box27719_1_gram35_run (by decide +kernel)

def box27719_1_gram33 : Tree 12 := .split 8 0x321043b9a386b365b065506121606310 1 6 (135135560875757) box27719_1_gram34 box27719_1_gram35
private theorem box27719_1_gram33_checked : box27719_1_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram31_right = true :=
  Tree.checkToFrom_split_eq box27719_1_gram33_run box27719_1_gram33_left_eq box27719_1_gram33_right_eq box27719_1_gram34_checked box27719_1_gram35_checked

def box27719_1_gram31 : Tree 12 := .split 4 0xb265b16552612160 0 6 (180796002362036) box27719_1_gram32 box27719_1_gram33
private theorem box27719_1_gram31_checked : box27719_1_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram30_left = true :=
  Tree.checkToFrom_split_eq box27719_1_gram31_run box27719_1_gram31_left_eq box27719_1_gram31_right_eq box27719_1_gram32_checked box27719_1_gram33_checked

private def box27719_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram30_right.bind (run row27719Orientation.signs 1 0x5061))).map Grid.toRows)
private def box27719_1_gram36_run0 : Option (Grid 12) := box27719_1_gram36_run0Rows.map Grid.ofRows
private theorem box27719_1_gram36_run0_eq : (box27719_1_gram30_right.bind (run row27719Orientation.signs 1 0x5061)) = box27719_1_gram36_run0 := by decide +kernel

private theorem box27719_1_gram36_run : box27719_1_gram30_right.bind (run row27719Orientation.signs 1 0x5061) = box27719_1_gram36_run0 :=
  box27719_1_gram36_run0_eq

private def box27719_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram36_run0 0 0 0 6 (180796002362036) false).map Grid.toRows)
private def box27719_1_gram36_left : Option (Grid 12) := box27719_1_gram36_leftRows.map Grid.ofRows
private theorem box27719_1_gram36_left_eq : splitChild? row27719Orientation.signs box27719_1_gram36_run0 0 0 0 6 (180796002362036) false = box27719_1_gram36_left := by decide +kernel

private def box27719_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram36_run0 0 0 0 6 (180796002362036) true).map Grid.toRows)
private def box27719_1_gram36_right : Option (Grid 12) := box27719_1_gram36_rightRows.map Grid.ofRows
private theorem box27719_1_gram36_right_eq : splitChild? row27719Orientation.signs box27719_1_gram36_run0 0 0 0 6 (180796002362036) true = box27719_1_gram36_right := by decide +kernel

private def box27719_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram36_left.bind (run row27719Orientation.signs 14 0x604242a7a463642042a7a463a263645154903210a386506121606310))).map Grid.toRows)
private def box27719_1_gram37_run0 : Option (Grid 12) := box27719_1_gram37_run0Rows.map Grid.ofRows
private theorem box27719_1_gram37_run0_eq : (box27719_1_gram36_left.bind (run row27719Orientation.signs 14 0x604242a7a463642042a7a463a263645154903210a386506121606310)) = box27719_1_gram37_run0 := by decide +kernel

private theorem box27719_1_gram37_run : box27719_1_gram36_left.bind (run row27719Orientation.signs 14 0x604242a7a463642042a7a463a263645154903210a386506121606310) = box27719_1_gram37_run0 :=
  box27719_1_gram37_run0_eq

def box27719_1_gram37 : Tree 12 := .close 14 0x604242a7a463642042a7a463a263645154903210a386506121606310
private theorem box27719_1_gram37_checked : box27719_1_gram37.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box27719_1_gram37_run (by decide +kernel)

private def box27719_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram36_right.bind (run row27719Orientation.signs 11 0x549032102165526350623210a3862165526321606310))).map Grid.toRows)
private def box27719_1_gram38_run0 : Option (Grid 12) := box27719_1_gram38_run0Rows.map Grid.ofRows
private theorem box27719_1_gram38_run0_eq : (box27719_1_gram36_right.bind (run row27719Orientation.signs 11 0x549032102165526350623210a3862165526321606310)) = box27719_1_gram38_run0 := by decide +kernel

private theorem box27719_1_gram38_run : box27719_1_gram36_right.bind (run row27719Orientation.signs 11 0x549032102165526350623210a3862165526321606310) = box27719_1_gram38_run0 :=
  box27719_1_gram38_run0_eq

private def box27719_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram38_run0 0 0 1 6 (181396356926838) false).map Grid.toRows)
private def box27719_1_gram38_left : Option (Grid 12) := box27719_1_gram38_leftRows.map Grid.ofRows
private theorem box27719_1_gram38_left_eq : splitChild? row27719Orientation.signs box27719_1_gram38_run0 0 0 1 6 (181396356926838) false = box27719_1_gram38_left := by decide +kernel

private def box27719_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_1_gram38_run0 0 0 1 6 (181396356926838) true).map Grid.toRows)
private def box27719_1_gram38_right : Option (Grid 12) := box27719_1_gram38_rightRows.map Grid.ofRows
private theorem box27719_1_gram38_right_eq : splitChild? row27719Orientation.signs box27719_1_gram38_run0 0 0 1 6 (181396356926838) true = box27719_1_gram38_right := by decide +kernel

private def box27719_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram38_left.bind (run row27719Orientation.signs 14 0x6042645142516420542042a7a463a263526350616451425121606310))).map Grid.toRows)
private def box27719_1_gram39_run0 : Option (Grid 12) := box27719_1_gram39_run0Rows.map Grid.ofRows
private theorem box27719_1_gram39_run0_eq : (box27719_1_gram38_left.bind (run row27719Orientation.signs 14 0x6042645142516420542042a7a463a263526350616451425121606310)) = box27719_1_gram39_run0 := by decide +kernel

private theorem box27719_1_gram39_run : box27719_1_gram38_left.bind (run row27719Orientation.signs 14 0x6042645142516420542042a7a463a263526350616451425121606310) = box27719_1_gram39_run0 :=
  box27719_1_gram39_run0_eq

def box27719_1_gram39 : Tree 12 := .close 14 0x6042645142516420542042a7a463a263526350616451425121606310
private theorem box27719_1_gram39_checked : box27719_1_gram39.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box27719_1_gram39_run (by decide +kernel)

private def box27719_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_1_gram38_right.bind (run row27719Orientation.signs 14 0x642042a7a463a2636420321042a743a62165a463a263526364516310))).map Grid.toRows)
private def box27719_1_gram40_run0 : Option (Grid 12) := box27719_1_gram40_run0Rows.map Grid.ofRows
private theorem box27719_1_gram40_run0_eq : (box27719_1_gram38_right.bind (run row27719Orientation.signs 14 0x642042a7a463a2636420321042a743a62165a463a263526364516310)) = box27719_1_gram40_run0 := by decide +kernel

private theorem box27719_1_gram40_run : box27719_1_gram38_right.bind (run row27719Orientation.signs 14 0x642042a7a463a2636420321042a743a62165a463a263526364516310) = box27719_1_gram40_run0 :=
  box27719_1_gram40_run0_eq

def box27719_1_gram40 : Tree 12 := .close 14 0x642042a7a463a2636420321042a743a62165a463a263526364516310
private theorem box27719_1_gram40_checked : box27719_1_gram40.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box27719_1_gram40_run (by decide +kernel)

def box27719_1_gram38 : Tree 12 := .split 11 0x549032102165526350623210a3862165526321606310 1 6 (181396356926838) box27719_1_gram39 box27719_1_gram40
private theorem box27719_1_gram38_checked : box27719_1_gram38.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram36_right = true :=
  Tree.checkToFrom_split_eq box27719_1_gram38_run box27719_1_gram38_left_eq box27719_1_gram38_right_eq box27719_1_gram39_checked box27719_1_gram40_checked

def box27719_1_gram36 : Tree 12 := .split 1 0x5061 0 6 (180796002362036) box27719_1_gram37 box27719_1_gram38
private theorem box27719_1_gram36_checked : box27719_1_gram36.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box27719_1_gram36_run box27719_1_gram36_left_eq box27719_1_gram36_right_eq box27719_1_gram37_checked box27719_1_gram38_checked

def box27719_1_gram30 : Tree 12 := .split 0 0x0 1 6 (158265958901298) box27719_1_gram31 box27719_1_gram36
private theorem box27719_1_gram30_checked : box27719_1_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box27719_1_gram30_run box27719_1_gram30_left_eq box27719_1_gram30_right_eq box27719_1_gram31_checked box27719_1_gram36_checked

def box27719_1_gram24 : Tree 12 := .split 0 0x0 0 6 (157065249771694) box27719_1_gram25 box27719_1_gram30
private theorem box27719_1_gram24_checked : box27719_1_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box27719_1_gram24_run box27719_1_gram24_left_eq box27719_1_gram24_right_eq box27719_1_gram25_checked box27719_1_gram30_checked

def box27719_1_gram6 : Tree 12 := .split 0 0x0 1 6 (112005162850217) box27719_1_gram7 box27719_1_gram24
private theorem box27719_1_gram6_checked : box27719_1_gram6.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27719_1_gram6_run box27719_1_gram6_left_eq box27719_1_gram6_right_eq box27719_1_gram7_checked box27719_1_gram24_checked

def box27719_1_gram0 : Tree 12 := .split 13 0x21303210213032102130321021303210213052b663a5a953b041 0 6 (109603744591009) box27719_1_gram1 box27719_1_gram6
private theorem box27719_1_gram0_checked : box27719_1_gram0.checkToFrom row27719Orientation.signs (fun _ => false) box27719_1_start = true :=
  Tree.checkToFrom_split_eq box27719_1_gram0_run box27719_1_gram0_left_eq box27719_1_gram0_right_eq box27719_1_gram1_checked box27719_1_gram6_checked

def box27719_1 : CoherenceTree 12 := .box box27719_1_gram0

theorem box27719_1_checked : box27719_1.withAngles row27719Pattern row27719Orientation.signs row27719Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27719Pattern) (s := row27719Orientation.signs) (cuts := row27719Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27719_1_gram0)
    box27719_1_start_eq box27719_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
