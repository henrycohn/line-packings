module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27719 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27719_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27719Pattern row27719Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27719_2_start : Option (Grid 12) := box27719_2_startRows.map Grid.ofRows
private theorem box27719_2_start_eq : (some (angleStart row27719Pattern row27719Cuts (204526754952379, 204896190859312))) = box27719_2_start := by decide +kernel

private def box27719_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_start.bind (run row27719Orientation.signs 7 0x21303210213052b663a5a953b041))).map Grid.toRows)
private def box27719_2_gram0_run0 : Option (Grid 12) := box27719_2_gram0_run0Rows.map Grid.ofRows
private theorem box27719_2_gram0_run0_eq : (box27719_2_start.bind (run row27719Orientation.signs 7 0x21303210213052b663a5a953b041)) = box27719_2_gram0_run0 := by decide +kernel

private theorem box27719_2_gram0_run : box27719_2_start.bind (run row27719Orientation.signs 7 0x21303210213052b663a5a953b041) = box27719_2_gram0_run0 :=
  box27719_2_gram0_run0_eq

private def box27719_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram0_run0 0 0 0 6 (110324860391599) false).map Grid.toRows)
private def box27719_2_gram0_left : Option (Grid 12) := box27719_2_gram0_leftRows.map Grid.ofRows
private theorem box27719_2_gram0_left_eq : splitChild? row27719Orientation.signs box27719_2_gram0_run0 0 0 0 6 (110324860391599) false = box27719_2_gram0_left := by decide +kernel

private def box27719_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram0_run0 0 0 0 6 (110324860391599) true).map Grid.toRows)
private def box27719_2_gram0_right : Option (Grid 12) := box27719_2_gram0_rightRows.map Grid.ofRows
private theorem box27719_2_gram0_right_eq : splitChild? row27719Orientation.signs box27719_2_gram0_run0 0 0 0 6 (110324860391599) true = box27719_2_gram0_right := by decide +kernel

private theorem box27719_2_gram1_run : box27719_2_gram0_left.bind (run row27719Orientation.signs 0 0x0) = box27719_2_gram0_left :=
  run_from_zero row27719Orientation.signs 0 box27719_2_gram0_left

private def box27719_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram0_left 0 0 1 6 (112690954108126) false).map Grid.toRows)
private def box27719_2_gram1_left : Option (Grid 12) := box27719_2_gram1_leftRows.map Grid.ofRows
private theorem box27719_2_gram1_left_eq : splitChild? row27719Orientation.signs box27719_2_gram0_left 0 0 1 6 (112690954108126) false = box27719_2_gram1_left := by decide +kernel

private def box27719_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram0_left 0 0 1 6 (112690954108126) true).map Grid.toRows)
private def box27719_2_gram1_right : Option (Grid 12) := box27719_2_gram1_rightRows.map Grid.ofRows
private theorem box27719_2_gram1_right_eq : splitChild? row27719Orientation.signs box27719_2_gram0_left 0 0 1 6 (112690954108126) true = box27719_2_gram1_right := by decide +kernel

private def box27719_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram1_left.bind (run row27719Orientation.signs 3 0x608380616310))).map Grid.toRows)
private def box27719_2_gram2_run0 : Option (Grid 12) := box27719_2_gram2_run0Rows.map Grid.ofRows
private theorem box27719_2_gram2_run0_eq : (box27719_2_gram1_left.bind (run row27719Orientation.signs 3 0x608380616310)) = box27719_2_gram2_run0 := by decide +kernel

private theorem box27719_2_gram2_run : box27719_2_gram1_left.bind (run row27719Orientation.signs 3 0x608380616310) = box27719_2_gram2_run0 :=
  box27719_2_gram2_run0_eq

private def box27719_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram2_run0 0 0 1 6 (66588335732533) false).map Grid.toRows)
private def box27719_2_gram2_left : Option (Grid 12) := box27719_2_gram2_leftRows.map Grid.ofRows
private theorem box27719_2_gram2_left_eq : splitChild? row27719Orientation.signs box27719_2_gram2_run0 0 0 1 6 (66588335732533) false = box27719_2_gram2_left := by decide +kernel

private def box27719_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram2_run0 0 0 1 6 (66588335732533) true).map Grid.toRows)
private def box27719_2_gram2_right : Option (Grid 12) := box27719_2_gram2_rightRows.map Grid.ofRows
private theorem box27719_2_gram2_right_eq : splitChild? row27719Orientation.signs box27719_2_gram2_run0 0 0 1 6 (66588335732533) true = box27719_2_gram2_right := by decide +kernel

private def box27719_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram2_left.bind (run row27719Orientation.signs 11 0x63b9b3a8b3a596a3a983a386a9b5ba65a653ba616310))).map Grid.toRows)
private def box27719_2_gram3_run0 : Option (Grid 12) := box27719_2_gram3_run0Rows.map Grid.ofRows
private theorem box27719_2_gram3_run0_eq : (box27719_2_gram2_left.bind (run row27719Orientation.signs 11 0x63b9b3a8b3a596a3a983a386a9b5ba65a653ba616310)) = box27719_2_gram3_run0 := by decide +kernel

private theorem box27719_2_gram3_run : box27719_2_gram2_left.bind (run row27719Orientation.signs 11 0x63b9b3a8b3a596a3a983a386a9b5ba65a653ba616310) = box27719_2_gram3_run0 :=
  box27719_2_gram3_run0_eq

def box27719_2_gram3 : Tree 12 := .close 11 0x63b9b3a8b3a596a3a983a386a9b5ba65a653ba616310
private theorem box27719_2_gram3_checked : box27719_2_gram3.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27719_2_gram3_run (by decide +kernel)

private def box27719_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram2_right.bind (run row27719Orientation.signs 20 0xb1868630631063b9b3a8b3a5ba65608386b1ba6196506310a386b165a1656083a653806150616310))).map Grid.toRows)
private def box27719_2_gram4_run0 : Option (Grid 12) := box27719_2_gram4_run0Rows.map Grid.ofRows
private theorem box27719_2_gram4_run0_eq : (box27719_2_gram2_right.bind (run row27719Orientation.signs 20 0xb1868630631063b9b3a8b3a5ba65608386b1ba6196506310a386b165a1656083a653806150616310)) = box27719_2_gram4_run0 := by decide +kernel

private theorem box27719_2_gram4_run : box27719_2_gram2_right.bind (run row27719Orientation.signs 20 0xb1868630631063b9b3a8b3a5ba65608386b1ba6196506310a386b165a1656083a653806150616310) = box27719_2_gram4_run0 :=
  box27719_2_gram4_run0_eq

def box27719_2_gram4 : Tree 12 := .close 20 0xb1868630631063b9b3a8b3a5ba65608386b1ba6196506310a386b165a1656083a653806150616310
private theorem box27719_2_gram4_checked : box27719_2_gram4.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box27719_2_gram4_run (by decide +kernel)

def box27719_2_gram2 : Tree 12 := .split 3 0x608380616310 1 6 (66588335732533) box27719_2_gram3 box27719_2_gram4
private theorem box27719_2_gram2_checked : box27719_2_gram2.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27719_2_gram2_run box27719_2_gram2_left_eq box27719_2_gram2_right_eq box27719_2_gram3_checked box27719_2_gram4_checked

private def box27719_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram1_right.bind (run row27719Orientation.signs 32 0x42a7a486a274a263a47264b142b1b261b49084602160b2402130642063206120321063b942a784a6a486a386b165b065b0836083a263a65384b164b1b321b490216096502130632061206410321084b9a386b165b065b083608340b16381b261806150616451b321b4905490216021306120b2103210b165b065608363818061506160212130632061203210213032102160))).map Grid.toRows)
private def box27719_2_gram5_run0 : Option (Grid 12) := box27719_2_gram5_run0Rows.map Grid.ofRows
private theorem box27719_2_gram5_run0_eq : (box27719_2_gram1_right.bind (run row27719Orientation.signs 32 0x42a7a486a274a263a47264b142b1b261b49084602160b2402130642063206120321063b942a784a6a486a386b165b065b0836083a263a65384b164b1b321b490216096502130632061206410321084b9a386b165b065b083608340b16381b261806150616451b321b4905490216021306120b2103210b165b065608363818061506160212130632061203210213032102160)) = box27719_2_gram5_run0 := by decide +kernel

private def box27719_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram5_run0.bind (run row27719Orientation.signs 32 0x42a7a486a274a263a47264b142b1b261b49084602160b2402130642063206120321063b942a784a6a486a386b165b065b0836083a263a65384b164b1b321b490216096502130632061206410321084b9a386))).map Grid.toRows)
private def box27719_2_gram5_run32 : Option (Grid 12) := box27719_2_gram5_run32Rows.map Grid.ofRows
private theorem box27719_2_gram5_run32_eq : (box27719_2_gram5_run0.bind (run row27719Orientation.signs 32 0x42a7a486a274a263a47264b142b1b261b49084602160b2402130642063206120321063b942a784a6a486a386b165b065b0836083a263a65384b164b1b321b490216096502130632061206410321084b9a386)) = box27719_2_gram5_run32 := by decide +kernel

private def box27719_2_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram5_run32.bind (run row27719Orientation.signs 9 0x42a7a486a274a263a47264b142b1b261b490))).map Grid.toRows)
private def box27719_2_gram5_run64 : Option (Grid 12) := box27719_2_gram5_run64Rows.map Grid.ofRows
private theorem box27719_2_gram5_run64_eq : (box27719_2_gram5_run32.bind (run row27719Orientation.signs 9 0x42a7a486a274a263a47264b142b1b261b490)) = box27719_2_gram5_run64 := by decide +kernel

private theorem box27719_2_gram5_run : box27719_2_gram1_right.bind (run row27719Orientation.signs 73 0x42a7a486a274a263a47264b142b1b261b49084602160b2402130642063206120321063b942a784a6a486a386b165b065b0836083a263a65384b164b1b321b490216096502130632061206410321084b9a386b165b065b083608340b16381b261806150616451b321b4905490216021306120b2103210b165b065608363818061506160212130632061203210213032102160) = box27719_2_gram5_run64 :=
  run_from_eq row27719Orientation.signs 32 41 0x42a7a486a274a263a47264b142b1b261b49084602160b2402130642063206120321063b942a784a6a486a386b165b065b0836083a263a65384b164b1b321b490216096502130632061206410321084b9a386b165b065b083608340b16381b261806150616451b321b4905490216021306120b2103210b165b065608363818061506160212130632061203210213032102160 box27719_2_gram5_run0_eq (run_from_eq row27719Orientation.signs 32 9 0x42a7a486a274a263a47264b142b1b261b49084602160b2402130642063206120321063b942a784a6a486a386b165b065b0836083a263a65384b164b1b321b490216096502130632061206410321084b9a386 box27719_2_gram5_run32_eq (box27719_2_gram5_run64_eq))

def box27719_2_gram5 : Tree 12 := .close 73 0x42a7a486a274a263a47264b142b1b261b49084602160b2402130642063206120321063b942a784a6a486a386b165b065b0836083a263a65384b164b1b321b490216096502130632061206410321084b9a386b165b065b083608340b16381b261806150616451b321b4905490216021306120b2103210b165b065608363818061506160212130632061203210213032102160
private theorem box27719_2_gram5_checked : box27719_2_gram5.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27719_2_gram5_run (by decide +kernel)

def box27719_2_gram1 : Tree 12 := .split 0 0x0 1 6 (112690954108126) box27719_2_gram2 box27719_2_gram5
private theorem box27719_2_gram1_checked : box27719_2_gram1.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27719_2_gram1_run box27719_2_gram1_left_eq box27719_2_gram1_right_eq box27719_2_gram2_checked box27719_2_gram5_checked

private theorem box27719_2_gram6_run : box27719_2_gram0_right.bind (run row27719Orientation.signs 0 0x0) = box27719_2_gram0_right :=
  run_from_zero row27719Orientation.signs 0 box27719_2_gram0_right

private def box27719_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram0_right 0 0 1 6 (112690954108126) false).map Grid.toRows)
private def box27719_2_gram6_left : Option (Grid 12) := box27719_2_gram6_leftRows.map Grid.ofRows
private theorem box27719_2_gram6_left_eq : splitChild? row27719Orientation.signs box27719_2_gram0_right 0 0 1 6 (112690954108126) false = box27719_2_gram6_left := by decide +kernel

private def box27719_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram0_right 0 0 1 6 (112690954108126) true).map Grid.toRows)
private def box27719_2_gram6_right : Option (Grid 12) := box27719_2_gram6_rightRows.map Grid.ofRows
private theorem box27719_2_gram6_right_eq : splitChild? row27719Orientation.signs box27719_2_gram0_right 0 0 1 6 (112690954108126) true = box27719_2_gram6_right := by decide +kernel

private def box27719_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram6_left.bind (run row27719Orientation.signs 1 0x5061))).map Grid.toRows)
private def box27719_2_gram7_run0 : Option (Grid 12) := box27719_2_gram7_run0Rows.map Grid.ofRows
private theorem box27719_2_gram7_run0_eq : (box27719_2_gram6_left.bind (run row27719Orientation.signs 1 0x5061)) = box27719_2_gram7_run0 := by decide +kernel

private theorem box27719_2_gram7_run : box27719_2_gram6_left.bind (run row27719Orientation.signs 1 0x5061) = box27719_2_gram7_run0 :=
  box27719_2_gram7_run0_eq

private def box27719_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram7_run0 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box27719_2_gram7_left : Option (Grid 12) := box27719_2_gram7_leftRows.map Grid.ofRows
private theorem box27719_2_gram7_left_eq : splitChild? row27719Orientation.signs box27719_2_gram7_run0 0 0 0 6 (157610525625455) false = box27719_2_gram7_left := by decide +kernel

private def box27719_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram7_run0 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box27719_2_gram7_right : Option (Grid 12) := box27719_2_gram7_rightRows.map Grid.ofRows
private theorem box27719_2_gram7_right_eq : splitChild? row27719Orientation.signs box27719_2_gram7_run0 0 0 0 6 (157610525625455) true = box27719_2_gram7_right := by decide +kernel

private def box27719_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram7_left.bind (run row27719Orientation.signs 1 0xb065))).map Grid.toRows)
private def box27719_2_gram8_run0 : Option (Grid 12) := box27719_2_gram8_run0Rows.map Grid.ofRows
private theorem box27719_2_gram8_run0_eq : (box27719_2_gram7_left.bind (run row27719Orientation.signs 1 0xb065)) = box27719_2_gram8_run0 := by decide +kernel

private theorem box27719_2_gram8_run : box27719_2_gram7_left.bind (run row27719Orientation.signs 1 0xb065) = box27719_2_gram8_run0 :=
  box27719_2_gram8_run0_eq

private def box27719_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram8_run0 0 0 1 6 (66588335732533) false).map Grid.toRows)
private def box27719_2_gram8_left : Option (Grid 12) := box27719_2_gram8_leftRows.map Grid.ofRows
private theorem box27719_2_gram8_left_eq : splitChild? row27719Orientation.signs box27719_2_gram8_run0 0 0 1 6 (66588335732533) false = box27719_2_gram8_left := by decide +kernel

private def box27719_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram8_run0 0 0 1 6 (66588335732533) true).map Grid.toRows)
private def box27719_2_gram8_right : Option (Grid 12) := box27719_2_gram8_rightRows.map Grid.ofRows
private theorem box27719_2_gram8_right_eq : splitChild? row27719Orientation.signs box27719_2_gram8_run0 0 0 1 6 (66588335732533) true = box27719_2_gram8_right := by decide +kernel

private def box27719_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram8_left.bind (run row27719Orientation.signs 9 0xa983a0838061a051a386a165ba6150616310))).map Grid.toRows)
private def box27719_2_gram9_run0 : Option (Grid 12) := box27719_2_gram9_run0Rows.map Grid.ofRows
private theorem box27719_2_gram9_run0_eq : (box27719_2_gram8_left.bind (run row27719Orientation.signs 9 0xa983a0838061a051a386a165ba6150616310)) = box27719_2_gram9_run0 := by decide +kernel

private theorem box27719_2_gram9_run : box27719_2_gram8_left.bind (run row27719Orientation.signs 9 0xa983a0838061a051a386a165ba6150616310) = box27719_2_gram9_run0 :=
  box27719_2_gram9_run0_eq

private def box27719_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram9_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27719_2_gram9_left : Option (Grid 12) := box27719_2_gram9_leftRows.map Grid.ofRows
private theorem box27719_2_gram9_left_eq : splitChild? row27719Orientation.signs box27719_2_gram9_run0 0 0 0 6 (133967693008527) false = box27719_2_gram9_left := by decide +kernel

private def box27719_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram9_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27719_2_gram9_right : Option (Grid 12) := box27719_2_gram9_rightRows.map Grid.ofRows
private theorem box27719_2_gram9_right_eq : splitChild? row27719Orientation.signs box27719_2_gram9_run0 0 0 0 6 (133967693008527) true = box27719_2_gram9_right := by decide +kernel

private def box27719_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram9_left.bind (run row27719Orientation.signs 8 0x613063b9b3a8b3a5ba65a65396a06310))).map Grid.toRows)
private def box27719_2_gram10_run0 : Option (Grid 12) := box27719_2_gram10_run0Rows.map Grid.ofRows
private theorem box27719_2_gram10_run0_eq : (box27719_2_gram9_left.bind (run row27719Orientation.signs 8 0x613063b9b3a8b3a5ba65a65396a06310)) = box27719_2_gram10_run0 := by decide +kernel

private theorem box27719_2_gram10_run : box27719_2_gram9_left.bind (run row27719Orientation.signs 8 0x613063b9b3a8b3a5ba65a65396a06310) = box27719_2_gram10_run0 :=
  box27719_2_gram10_run0_eq

def box27719_2_gram10 : Tree 12 := .close 8 0x613063b9b3a8b3a5ba65a65396a06310
private theorem box27719_2_gram10_checked : box27719_2_gram10.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box27719_2_gram10_run (by decide +kernel)

private def box27719_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram9_right.bind (run row27719Orientation.signs 22 0x42a7a490a940a953a472a9b042a7a2b5a983a4b042b0b49052b6a386ba65a653b062b2615261b06121606310))).map Grid.toRows)
private def box27719_2_gram11_run0 : Option (Grid 12) := box27719_2_gram11_run0Rows.map Grid.ofRows
private theorem box27719_2_gram11_run0_eq : (box27719_2_gram9_right.bind (run row27719Orientation.signs 22 0x42a7a490a940a953a472a9b042a7a2b5a983a4b042b0b49052b6a386ba65a653b062b2615261b06121606310)) = box27719_2_gram11_run0 := by decide +kernel

private theorem box27719_2_gram11_run : box27719_2_gram9_right.bind (run row27719Orientation.signs 22 0x42a7a490a940a953a472a9b042a7a2b5a983a4b042b0b49052b6a386ba65a653b062b2615261b06121606310) = box27719_2_gram11_run0 :=
  box27719_2_gram11_run0_eq

def box27719_2_gram11 : Tree 12 := .close 22 0x42a7a490a940a953a472a9b042a7a2b5a983a4b042b0b49052b6a386ba65a653b062b2615261b06121606310
private theorem box27719_2_gram11_checked : box27719_2_gram11.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box27719_2_gram11_run (by decide +kernel)

def box27719_2_gram9 : Tree 12 := .split 9 0xa983a0838061a051a386a165ba6150616310 0 6 (133967693008527) box27719_2_gram10 box27719_2_gram11
private theorem box27719_2_gram9_checked : box27719_2_gram9.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box27719_2_gram9_run box27719_2_gram9_left_eq box27719_2_gram9_right_eq box27719_2_gram10_checked box27719_2_gram11_checked

private def box27719_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram8_right.bind (run row27719Orientation.signs 5 0x84b96451b490b165b061))).map Grid.toRows)
private def box27719_2_gram12_run0 : Option (Grid 12) := box27719_2_gram12_run0Rows.map Grid.ofRows
private theorem box27719_2_gram12_run0_eq : (box27719_2_gram8_right.bind (run row27719Orientation.signs 5 0x84b96451b490b165b061)) = box27719_2_gram12_run0 := by decide +kernel

private theorem box27719_2_gram12_run : box27719_2_gram8_right.bind (run row27719Orientation.signs 5 0x84b96451b490b165b061) = box27719_2_gram12_run0 :=
  box27719_2_gram12_run0_eq

private def box27719_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram12_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27719_2_gram12_left : Option (Grid 12) := box27719_2_gram12_leftRows.map Grid.ofRows
private theorem box27719_2_gram12_left_eq : splitChild? row27719Orientation.signs box27719_2_gram12_run0 0 0 0 6 (133967693008527) false = box27719_2_gram12_left := by decide +kernel

private def box27719_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram12_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27719_2_gram12_right : Option (Grid 12) := box27719_2_gram12_rightRows.map Grid.ofRows
private theorem box27719_2_gram12_right_eq : splitChild? row27719Orientation.signs box27719_2_gram12_run0 0 0 0 6 (133967693008527) true = box27719_2_gram12_right := by decide +kernel

private def box27719_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram12_left.bind (run row27719Orientation.signs 20 0x61b5b163613063b9b3a8ba6596a3a983ba61b321325052b6a386a1655263a653b261506121606310))).map Grid.toRows)
private def box27719_2_gram13_run0 : Option (Grid 12) := box27719_2_gram13_run0Rows.map Grid.ofRows
private theorem box27719_2_gram13_run0_eq : (box27719_2_gram12_left.bind (run row27719Orientation.signs 20 0x61b5b163613063b9b3a8ba6596a3a983ba61b321325052b6a386a1655263a653b261506121606310)) = box27719_2_gram13_run0 := by decide +kernel

private theorem box27719_2_gram13_run : box27719_2_gram12_left.bind (run row27719Orientation.signs 20 0x61b5b163613063b9b3a8ba6596a3a983ba61b321325052b6a386a1655263a653b261506121606310) = box27719_2_gram13_run0 :=
  box27719_2_gram13_run0_eq

def box27719_2_gram13 : Tree 12 := .close 20 0x61b5b163613063b9b3a8ba6596a3a983ba61b321325052b6a386a1655263a653b261506121606310
private theorem box27719_2_gram13_checked : box27719_2_gram13.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box27719_2_gram13_run (by decide +kernel)

private def box27719_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram12_right.bind (run row27719Orientation.signs 4 0x84b1a386b0616310))).map Grid.toRows)
private def box27719_2_gram14_run0 : Option (Grid 12) := box27719_2_gram14_run0Rows.map Grid.ofRows
private theorem box27719_2_gram14_run0_eq : (box27719_2_gram12_right.bind (run row27719Orientation.signs 4 0x84b1a386b0616310)) = box27719_2_gram14_run0 := by decide +kernel

private theorem box27719_2_gram14_run : box27719_2_gram12_right.bind (run row27719Orientation.signs 4 0x84b1a386b0616310) = box27719_2_gram14_run0 :=
  box27719_2_gram14_run0_eq

private def box27719_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram14_run0 0 0 1 6 (89639644920329) false).map Grid.toRows)
private def box27719_2_gram14_left : Option (Grid 12) := box27719_2_gram14_leftRows.map Grid.ofRows
private theorem box27719_2_gram14_left_eq : splitChild? row27719Orientation.signs box27719_2_gram14_run0 0 0 1 6 (89639644920329) false = box27719_2_gram14_left := by decide +kernel

private def box27719_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram14_run0 0 0 1 6 (89639644920329) true).map Grid.toRows)
private def box27719_2_gram14_right : Option (Grid 12) := box27719_2_gram14_rightRows.map Grid.ofRows
private theorem box27719_2_gram14_right_eq : splitChild? row27719Orientation.signs box27719_2_gram14_run0 0 0 1 6 (89639644920329) true = box27719_2_gram14_right := by decide +kernel

private def box27719_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram14_left.bind (run row27719Orientation.signs 16 0x42a7a486a2b5ba65a65386b184b164b142b16481ba61b2615261b49021606310))).map Grid.toRows)
private def box27719_2_gram15_run0 : Option (Grid 12) := box27719_2_gram15_run0Rows.map Grid.ofRows
private theorem box27719_2_gram15_run0_eq : (box27719_2_gram14_left.bind (run row27719Orientation.signs 16 0x42a7a486a2b5ba65a65386b184b164b142b16481ba61b2615261b49021606310)) = box27719_2_gram15_run0 := by decide +kernel

private theorem box27719_2_gram15_run : box27719_2_gram14_left.bind (run row27719Orientation.signs 16 0x42a7a486a2b5ba65a65386b184b164b142b16481ba61b2615261b49021606310) = box27719_2_gram15_run0 :=
  box27719_2_gram15_run0_eq

def box27719_2_gram15 : Tree 12 := .close 16 0x42a7a486a2b5ba65a65386b184b164b142b16481ba61b2615261b49021606310
private theorem box27719_2_gram15_checked : box27719_2_gram15.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box27719_2_gram15_run (by decide +kernel)

private def box27719_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram14_right.bind (run row27719Orientation.signs 14 0x42a7a486a25386b184b164b142b16481b26152613261b49021606310))).map Grid.toRows)
private def box27719_2_gram16_run0 : Option (Grid 12) := box27719_2_gram16_run0Rows.map Grid.ofRows
private theorem box27719_2_gram16_run0_eq : (box27719_2_gram14_right.bind (run row27719Orientation.signs 14 0x42a7a486a25386b184b164b142b16481b26152613261b49021606310)) = box27719_2_gram16_run0 := by decide +kernel

private theorem box27719_2_gram16_run : box27719_2_gram14_right.bind (run row27719Orientation.signs 14 0x42a7a486a25386b184b164b142b16481b26152613261b49021606310) = box27719_2_gram16_run0 :=
  box27719_2_gram16_run0_eq

def box27719_2_gram16 : Tree 12 := .close 14 0x42a7a486a25386b184b164b142b16481b26152613261b49021606310
private theorem box27719_2_gram16_checked : box27719_2_gram16.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box27719_2_gram16_run (by decide +kernel)

def box27719_2_gram14 : Tree 12 := .split 4 0x84b1a386b0616310 1 6 (89639644920329) box27719_2_gram15 box27719_2_gram16
private theorem box27719_2_gram14_checked : box27719_2_gram14.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box27719_2_gram14_run box27719_2_gram14_left_eq box27719_2_gram14_right_eq box27719_2_gram15_checked box27719_2_gram16_checked

def box27719_2_gram12 : Tree 12 := .split 5 0x84b96451b490b165b061 0 6 (133967693008527) box27719_2_gram13 box27719_2_gram14
private theorem box27719_2_gram12_checked : box27719_2_gram12.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_2_gram12_run box27719_2_gram12_left_eq box27719_2_gram12_right_eq box27719_2_gram13_checked box27719_2_gram14_checked

def box27719_2_gram8 : Tree 12 := .split 1 0xb065 1 6 (66588335732533) box27719_2_gram9 box27719_2_gram12
private theorem box27719_2_gram8_checked : box27719_2_gram8.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box27719_2_gram8_run box27719_2_gram8_left_eq box27719_2_gram8_right_eq box27719_2_gram9_checked box27719_2_gram12_checked

private theorem box27719_2_gram17_run : box27719_2_gram7_right.bind (run row27719Orientation.signs 0 0x0) = box27719_2_gram7_right :=
  run_from_zero row27719Orientation.signs 0 box27719_2_gram7_right

private def box27719_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram7_right 0 0 1 6 (68054125631341) false).map Grid.toRows)
private def box27719_2_gram17_left : Option (Grid 12) := box27719_2_gram17_leftRows.map Grid.ofRows
private theorem box27719_2_gram17_left_eq : splitChild? row27719Orientation.signs box27719_2_gram7_right 0 0 1 6 (68054125631341) false = box27719_2_gram17_left := by decide +kernel

private def box27719_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram7_right 0 0 1 6 (68054125631341) true).map Grid.toRows)
private def box27719_2_gram17_right : Option (Grid 12) := box27719_2_gram17_rightRows.map Grid.ofRows
private theorem box27719_2_gram17_right_eq : splitChild? row27719Orientation.signs box27719_2_gram7_right 0 0 1 6 (68054125631341) true = box27719_2_gram17_right := by decide +kernel

private def box27719_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram17_left.bind (run row27719Orientation.signs 15 0xb065602121b0b26121b0b261a05121b082b6a165b065b261b06150612160))).map Grid.toRows)
private def box27719_2_gram18_run0 : Option (Grid 12) := box27719_2_gram18_run0Rows.map Grid.ofRows
private theorem box27719_2_gram18_run0_eq : (box27719_2_gram17_left.bind (run row27719Orientation.signs 15 0xb065602121b0b26121b0b261a05121b082b6a165b065b261b06150612160)) = box27719_2_gram18_run0 := by decide +kernel

private theorem box27719_2_gram18_run : box27719_2_gram17_left.bind (run row27719Orientation.signs 15 0xb065602121b0b26121b0b261a05121b082b6a165b065b261b06150612160) = box27719_2_gram18_run0 :=
  box27719_2_gram18_run0_eq

private def box27719_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram18_run0 0 0 1 6 (45735711392948) false).map Grid.toRows)
private def box27719_2_gram18_left : Option (Grid 12) := box27719_2_gram18_leftRows.map Grid.ofRows
private theorem box27719_2_gram18_left_eq : splitChild? row27719Orientation.signs box27719_2_gram18_run0 0 0 1 6 (45735711392948) false = box27719_2_gram18_left := by decide +kernel

private def box27719_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram18_run0 0 0 1 6 (45735711392948) true).map Grid.toRows)
private def box27719_2_gram18_right : Option (Grid 12) := box27719_2_gram18_rightRows.map Grid.ofRows
private theorem box27719_2_gram18_right_eq : splitChild? row27719Orientation.signs box27719_2_gram18_run0 0 0 1 6 (45735711392948) true = box27719_2_gram18_right := by decide +kernel

private def box27719_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram18_left.bind (run row27719Orientation.signs 21 0x42a7a2b5ba65a65342b1ba61b2615261a4b021b0b490531052b6b065a065a653b26150616351602121b0))).map Grid.toRows)
private def box27719_2_gram19_run0 : Option (Grid 12) := box27719_2_gram19_run0Rows.map Grid.ofRows
private theorem box27719_2_gram19_run0_eq : (box27719_2_gram18_left.bind (run row27719Orientation.signs 21 0x42a7a2b5ba65a65342b1ba61b2615261a4b021b0b490531052b6b065a065a653b26150616351602121b0)) = box27719_2_gram19_run0 := by decide +kernel

private theorem box27719_2_gram19_run : box27719_2_gram18_left.bind (run row27719Orientation.signs 21 0x42a7a2b5ba65a65342b1ba61b2615261a4b021b0b490531052b6b065a065a653b26150616351602121b0) = box27719_2_gram19_run0 :=
  box27719_2_gram19_run0_eq

def box27719_2_gram19 : Tree 12 := .close 21 0x42a7a2b5ba65a65342b1ba61b2615261a4b021b0b490531052b6b065a065a653b26150616351602121b0
private theorem box27719_2_gram19_checked : box27719_2_gram19.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box27719_2_gram19_run (by decide +kernel)

private def box27719_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram18_right.bind (run row27719Orientation.signs 32 0xa274a283a47282b142b1b26121b0a490a94042a7a283a953a47282b142b1b490a4903210a386b493a983a28343b13261b061a251a051b3216321602121b063103210a386a18686b182b1b261b0616321602121b063103210b165b065b2615261b0615061602121b0))).map Grid.toRows)
private def box27719_2_gram20_run0 : Option (Grid 12) := box27719_2_gram20_run0Rows.map Grid.ofRows
private theorem box27719_2_gram20_run0_eq : (box27719_2_gram18_right.bind (run row27719Orientation.signs 32 0xa274a283a47282b142b1b26121b0a490a94042a7a283a953a47282b142b1b490a4903210a386b493a983a28343b13261b061a251a051b3216321602121b063103210a386a18686b182b1b261b0616321602121b063103210b165b065b2615261b0615061602121b0)) = box27719_2_gram20_run0 := by decide +kernel

private def box27719_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram20_run0.bind (run row27719Orientation.signs 20 0xa274a283a47282b142b1b26121b0a490a94042a7a283a953a47282b142b1b490a4903210a386b493))).map Grid.toRows)
private def box27719_2_gram20_run32 : Option (Grid 12) := box27719_2_gram20_run32Rows.map Grid.ofRows
private theorem box27719_2_gram20_run32_eq : (box27719_2_gram20_run0.bind (run row27719Orientation.signs 20 0xa274a283a47282b142b1b26121b0a490a94042a7a283a953a47282b142b1b490a4903210a386b493)) = box27719_2_gram20_run32 := by decide +kernel

private theorem box27719_2_gram20_run : box27719_2_gram18_right.bind (run row27719Orientation.signs 52 0xa274a283a47282b142b1b26121b0a490a94042a7a283a953a47282b142b1b490a4903210a386b493a983a28343b13261b061a251a051b3216321602121b063103210a386a18686b182b1b261b0616321602121b063103210b165b065b2615261b0615061602121b0) = box27719_2_gram20_run32 :=
  run_from_eq row27719Orientation.signs 32 20 0xa274a283a47282b142b1b26121b0a490a94042a7a283a953a47282b142b1b490a4903210a386b493a983a28343b13261b061a251a051b3216321602121b063103210a386a18686b182b1b261b0616321602121b063103210b165b065b2615261b0615061602121b0 box27719_2_gram20_run0_eq (box27719_2_gram20_run32_eq)

def box27719_2_gram20 : Tree 12 := .close 52 0xa274a283a47282b142b1b26121b0a490a94042a7a283a953a47282b142b1b490a4903210a386b493a983a28343b13261b061a251a051b3216321602121b063103210a386a18686b182b1b261b0616321602121b063103210b165b065b2615261b0615061602121b0
private theorem box27719_2_gram20_checked : box27719_2_gram20.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box27719_2_gram20_run (by decide +kernel)

def box27719_2_gram18 : Tree 12 := .split 15 0xb065602121b0b26121b0b261a05121b082b6a165b065b261b06150612160 1 6 (45735711392948) box27719_2_gram19 box27719_2_gram20
private theorem box27719_2_gram18_checked : box27719_2_gram18.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box27719_2_gram18_run box27719_2_gram18_left_eq box27719_2_gram18_right_eq box27719_2_gram19_checked box27719_2_gram20_checked

private def box27719_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram17_right.bind (run row27719Orientation.signs 4 0x86b1b165b0655061))).map Grid.toRows)
private def box27719_2_gram21_run0 : Option (Grid 12) := box27719_2_gram21_run0Rows.map Grid.ofRows
private theorem box27719_2_gram21_run0_eq : (box27719_2_gram17_right.bind (run row27719Orientation.signs 4 0x86b1b165b0655061)) = box27719_2_gram21_run0 := by decide +kernel

private theorem box27719_2_gram21_run : box27719_2_gram17_right.bind (run row27719Orientation.signs 4 0x86b1b165b0655061) = box27719_2_gram21_run0 :=
  box27719_2_gram21_run0_eq

private def box27719_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram21_run0 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27719_2_gram21_left : Option (Grid 12) := box27719_2_gram21_leftRows.map Grid.ofRows
private theorem box27719_2_gram21_left_eq : splitChild? row27719Orientation.signs box27719_2_gram21_run0 0 0 0 6 (181253358242383) false = box27719_2_gram21_left := by decide +kernel

private def box27719_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram21_run0 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27719_2_gram21_right : Option (Grid 12) := box27719_2_gram21_rightRows.map Grid.ofRows
private theorem box27719_2_gram21_right_eq : splitChild? row27719Orientation.signs box27719_2_gram21_run0 0 0 0 6 (181253358242383) true = box27719_2_gram21_right := by decide +kernel

private def box27719_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram21_left.bind (run row27719Orientation.signs 10 0x84b184b9647242b1b4903210a386b06121606310))).map Grid.toRows)
private def box27719_2_gram22_run0 : Option (Grid 12) := box27719_2_gram22_run0Rows.map Grid.ofRows
private theorem box27719_2_gram22_run0_eq : (box27719_2_gram21_left.bind (run row27719Orientation.signs 10 0x84b184b9647242b1b4903210a386b06121606310)) = box27719_2_gram22_run0 := by decide +kernel

private theorem box27719_2_gram22_run : box27719_2_gram21_left.bind (run row27719Orientation.signs 10 0x84b184b9647242b1b4903210a386b06121606310) = box27719_2_gram22_run0 :=
  box27719_2_gram22_run0_eq

private def box27719_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram22_run0 0 0 1 6 (90372539869733) false).map Grid.toRows)
private def box27719_2_gram22_left : Option (Grid 12) := box27719_2_gram22_leftRows.map Grid.ofRows
private theorem box27719_2_gram22_left_eq : splitChild? row27719Orientation.signs box27719_2_gram22_run0 0 0 1 6 (90372539869733) false = box27719_2_gram22_left := by decide +kernel

private def box27719_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram22_run0 0 0 1 6 (90372539869733) true).map Grid.toRows)
private def box27719_2_gram22_right : Option (Grid 12) := box27719_2_gram22_rightRows.map Grid.ofRows
private theorem box27719_2_gram22_right_eq : splitChild? row27719Orientation.signs box27719_2_gram22_run0 0 0 1 6 (90372539869733) true = box27719_2_gram22_right := by decide +kernel

private def box27719_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram22_left.bind (run row27719Orientation.signs 12 0xb240b42042a7a486a25386b164b16481b2615261b0612160))).map Grid.toRows)
private def box27719_2_gram23_run0 : Option (Grid 12) := box27719_2_gram23_run0Rows.map Grid.ofRows
private theorem box27719_2_gram23_run0_eq : (box27719_2_gram22_left.bind (run row27719Orientation.signs 12 0xb240b42042a7a486a25386b164b16481b2615261b0612160)) = box27719_2_gram23_run0 := by decide +kernel

private theorem box27719_2_gram23_run : box27719_2_gram22_left.bind (run row27719Orientation.signs 12 0xb240b42042a7a486a25386b164b16481b2615261b0612160) = box27719_2_gram23_run0 :=
  box27719_2_gram23_run0_eq

def box27719_2_gram23 : Tree 12 := .close 12 0xb240b42042a7a486a25386b164b16481b2615261b0612160
private theorem box27719_2_gram23_checked : box27719_2_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box27719_2_gram23_run (by decide +kernel)

private def box27719_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram22_right.bind (run row27719Orientation.signs 8 0x42a7a486a25342b16481b26152612160))).map Grid.toRows)
private def box27719_2_gram24_run0 : Option (Grid 12) := box27719_2_gram24_run0Rows.map Grid.ofRows
private theorem box27719_2_gram24_run0_eq : (box27719_2_gram22_right.bind (run row27719Orientation.signs 8 0x42a7a486a25342b16481b26152612160)) = box27719_2_gram24_run0 := by decide +kernel

private theorem box27719_2_gram24_run : box27719_2_gram22_right.bind (run row27719Orientation.signs 8 0x42a7a486a25342b16481b26152612160) = box27719_2_gram24_run0 :=
  box27719_2_gram24_run0_eq

def box27719_2_gram24 : Tree 12 := .close 8 0x42a7a486a25342b16481b26152612160
private theorem box27719_2_gram24_checked : box27719_2_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box27719_2_gram24_run (by decide +kernel)

def box27719_2_gram22 : Tree 12 := .split 10 0x84b184b9647242b1b4903210a386b06121606310 1 6 (90372539869733) box27719_2_gram23 box27719_2_gram24
private theorem box27719_2_gram22_checked : box27719_2_gram22.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box27719_2_gram22_run box27719_2_gram22_left_eq box27719_2_gram22_right_eq box27719_2_gram23_checked box27719_2_gram24_checked

private def box27719_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram21_right.bind (run row27719Orientation.signs 1 0x6451))).map Grid.toRows)
private def box27719_2_gram25_run0 : Option (Grid 12) := box27719_2_gram25_run0Rows.map Grid.ofRows
private theorem box27719_2_gram25_run0_eq : (box27719_2_gram21_right.bind (run row27719Orientation.signs 1 0x6451)) = box27719_2_gram25_run0 := by decide +kernel

private theorem box27719_2_gram25_run : box27719_2_gram21_right.bind (run row27719Orientation.signs 1 0x6451) = box27719_2_gram25_run0 :=
  box27719_2_gram25_run0_eq

private def box27719_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram25_run0 0 0 1 6 (90372539869733) false).map Grid.toRows)
private def box27719_2_gram25_left : Option (Grid 12) := box27719_2_gram25_leftRows.map Grid.ofRows
private theorem box27719_2_gram25_left_eq : splitChild? row27719Orientation.signs box27719_2_gram25_run0 0 0 1 6 (90372539869733) false = box27719_2_gram25_left := by decide +kernel

private def box27719_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram25_run0 0 0 1 6 (90372539869733) true).map Grid.toRows)
private def box27719_2_gram25_right : Option (Grid 12) := box27719_2_gram25_rightRows.map Grid.ofRows
private theorem box27719_2_gram25_right_eq : splitChild? row27719Orientation.signs box27719_2_gram25_run0 0 0 1 6 (90372539869733) true = box27719_2_gram25_right := by decide +kernel

private def box27719_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram25_left.bind (run row27719Orientation.signs 23 0x42a7a463a26364b142b1632121b0b490321043b9a386b261b061b32121b03210b16586b1b2613261b06121606310))).map Grid.toRows)
private def box27719_2_gram26_run0 : Option (Grid 12) := box27719_2_gram26_run0Rows.map Grid.ofRows
private theorem box27719_2_gram26_run0_eq : (box27719_2_gram25_left.bind (run row27719Orientation.signs 23 0x42a7a463a26364b142b1632121b0b490321043b9a386b261b061b32121b03210b16586b1b2613261b06121606310)) = box27719_2_gram26_run0 := by decide +kernel

private theorem box27719_2_gram26_run : box27719_2_gram25_left.bind (run row27719Orientation.signs 23 0x42a7a463a26364b142b1632121b0b490321043b9a386b261b061b32121b03210b16586b1b2613261b06121606310) = box27719_2_gram26_run0 :=
  box27719_2_gram26_run0_eq

def box27719_2_gram26 : Tree 12 := .close 23 0x42a7a463a26364b142b1632121b0b490321043b9a386b261b061b32121b03210b16586b1b2613261b06121606310
private theorem box27719_2_gram26_checked : box27719_2_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box27719_2_gram26_run (by decide +kernel)

private def box27719_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram25_right.bind (run row27719Orientation.signs 19 0xb490b42042a7a463a26364b140b1b261b061b490321043b9a386b365b16586b1b06121606310))).map Grid.toRows)
private def box27719_2_gram27_run0 : Option (Grid 12) := box27719_2_gram27_run0Rows.map Grid.ofRows
private theorem box27719_2_gram27_run0_eq : (box27719_2_gram25_right.bind (run row27719Orientation.signs 19 0xb490b42042a7a463a26364b140b1b261b061b490321043b9a386b365b16586b1b06121606310)) = box27719_2_gram27_run0 := by decide +kernel

private theorem box27719_2_gram27_run : box27719_2_gram25_right.bind (run row27719Orientation.signs 19 0xb490b42042a7a463a26364b140b1b261b061b490321043b9a386b365b16586b1b06121606310) = box27719_2_gram27_run0 :=
  box27719_2_gram27_run0_eq

def box27719_2_gram27 : Tree 12 := .close 19 0xb490b42042a7a463a26364b140b1b261b061b490321043b9a386b365b16586b1b06121606310
private theorem box27719_2_gram27_checked : box27719_2_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box27719_2_gram27_run (by decide +kernel)

def box27719_2_gram25 : Tree 12 := .split 1 0x6451 1 6 (90372539869733) box27719_2_gram26 box27719_2_gram27
private theorem box27719_2_gram25_checked : box27719_2_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box27719_2_gram25_run box27719_2_gram25_left_eq box27719_2_gram25_right_eq box27719_2_gram26_checked box27719_2_gram27_checked

def box27719_2_gram21 : Tree 12 := .split 4 0x86b1b165b0655061 0 6 (181253358242383) box27719_2_gram22 box27719_2_gram25
private theorem box27719_2_gram21_checked : box27719_2_gram21.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box27719_2_gram21_run box27719_2_gram21_left_eq box27719_2_gram21_right_eq box27719_2_gram22_checked box27719_2_gram25_checked

def box27719_2_gram17 : Tree 12 := .split 0 0x0 1 6 (68054125631341) box27719_2_gram18 box27719_2_gram21
private theorem box27719_2_gram17_checked : box27719_2_gram17.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box27719_2_gram17_run box27719_2_gram17_left_eq box27719_2_gram17_right_eq box27719_2_gram18_checked box27719_2_gram21_checked

def box27719_2_gram7 : Tree 12 := .split 1 0x5061 0 6 (157610525625455) box27719_2_gram8 box27719_2_gram17
private theorem box27719_2_gram7_checked : box27719_2_gram7.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box27719_2_gram7_run box27719_2_gram7_left_eq box27719_2_gram7_right_eq box27719_2_gram8_checked box27719_2_gram17_checked

private theorem box27719_2_gram28_run : box27719_2_gram6_right.bind (run row27719Orientation.signs 0 0x0) = box27719_2_gram6_right :=
  run_from_zero row27719Orientation.signs 0 box27719_2_gram6_right

private def box27719_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram6_right 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box27719_2_gram28_left : Option (Grid 12) := box27719_2_gram28_leftRows.map Grid.ofRows
private theorem box27719_2_gram28_left_eq : splitChild? row27719Orientation.signs box27719_2_gram6_right 0 0 0 6 (157610525625455) false = box27719_2_gram28_left := by decide +kernel

private def box27719_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram6_right 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box27719_2_gram28_right : Option (Grid 12) := box27719_2_gram28_rightRows.map Grid.ofRows
private theorem box27719_2_gram28_right_eq : splitChild? row27719Orientation.signs box27719_2_gram6_right 0 0 0 6 (157610525625455) true = box27719_2_gram28_right := by decide +kernel

private def box27719_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram28_left.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_2_gram29_run0 : Option (Grid 12) := box27719_2_gram29_run0Rows.map Grid.ofRows
private theorem box27719_2_gram29_run0_eq : (box27719_2_gram28_left.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_2_gram29_run0 := by decide +kernel

private theorem box27719_2_gram29_run : box27719_2_gram28_left.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_2_gram29_run0 :=
  box27719_2_gram29_run0_eq

private def box27719_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram29_run0 0 0 1 6 (158793572483719) false).map Grid.toRows)
private def box27719_2_gram29_left : Option (Grid 12) := box27719_2_gram29_leftRows.map Grid.ofRows
private theorem box27719_2_gram29_left_eq : splitChild? row27719Orientation.signs box27719_2_gram29_run0 0 0 1 6 (158793572483719) false = box27719_2_gram29_left := by decide +kernel

private def box27719_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram29_run0 0 0 1 6 (158793572483719) true).map Grid.toRows)
private def box27719_2_gram29_right : Option (Grid 12) := box27719_2_gram29_rightRows.map Grid.ofRows
private theorem box27719_2_gram29_right_eq : splitChild? row27719Orientation.signs box27719_2_gram29_run0 0 0 1 6 (158793572483719) true = box27719_2_gram29_right := by decide +kernel

private def box27719_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram29_left.bind (run row27719Orientation.signs 17 0xa486648184b164b1b49084b9b083b0616451b4905490b365b165b061806150616310))).map Grid.toRows)
private def box27719_2_gram30_run0 : Option (Grid 12) := box27719_2_gram30_run0Rows.map Grid.ofRows
private theorem box27719_2_gram30_run0_eq : (box27719_2_gram29_left.bind (run row27719Orientation.signs 17 0xa486648184b164b1b49084b9b083b0616451b4905490b365b165b061806150616310)) = box27719_2_gram30_run0 := by decide +kernel

private theorem box27719_2_gram30_run : box27719_2_gram29_left.bind (run row27719Orientation.signs 17 0xa486648184b164b1b49084b9b083b0616451b4905490b365b165b061806150616310) = box27719_2_gram30_run0 :=
  box27719_2_gram30_run0_eq

private def box27719_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram30_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27719_2_gram30_left : Option (Grid 12) := box27719_2_gram30_leftRows.map Grid.ofRows
private theorem box27719_2_gram30_left_eq : splitChild? row27719Orientation.signs box27719_2_gram30_run0 0 0 0 6 (133967693008527) false = box27719_2_gram30_left := by decide +kernel

private def box27719_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram30_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27719_2_gram30_right : Option (Grid 12) := box27719_2_gram30_rightRows.map Grid.ofRows
private theorem box27719_2_gram30_right_eq : splitChild? row27719Orientation.signs box27719_2_gram30_run0 0 0 0 6 (133967693008527) true = box27719_2_gram30_right := by decide +kernel

private def box27719_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram30_left.bind (run row27719Orientation.signs 15 0xb461642042a7a486a26384b164b1b49064103210a38640b1b06121606310))).map Grid.toRows)
private def box27719_2_gram31_run0 : Option (Grid 12) := box27719_2_gram31_run0Rows.map Grid.ofRows
private theorem box27719_2_gram31_run0_eq : (box27719_2_gram30_left.bind (run row27719Orientation.signs 15 0xb461642042a7a486a26384b164b1b49064103210a38640b1b06121606310)) = box27719_2_gram31_run0 := by decide +kernel

private theorem box27719_2_gram31_run : box27719_2_gram30_left.bind (run row27719Orientation.signs 15 0xb461642042a7a486a26384b164b1b49064103210a38640b1b06121606310) = box27719_2_gram31_run0 :=
  box27719_2_gram31_run0_eq

def box27719_2_gram31 : Tree 12 := .close 15 0xb461642042a7a486a26384b164b1b49064103210a38640b1b06121606310
private theorem box27719_2_gram31_checked : box27719_2_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box27719_2_gram31_run (by decide +kernel)

private def box27719_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram30_right.bind (run row27719Orientation.signs 16 0x604264b1b461b490642042a7b083a26342b13250a386b365b265526021606310))).map Grid.toRows)
private def box27719_2_gram32_run0 : Option (Grid 12) := box27719_2_gram32_run0Rows.map Grid.ofRows
private theorem box27719_2_gram32_run0_eq : (box27719_2_gram30_right.bind (run row27719Orientation.signs 16 0x604264b1b461b490642042a7b083a26342b13250a386b365b265526021606310)) = box27719_2_gram32_run0 := by decide +kernel

private theorem box27719_2_gram32_run : box27719_2_gram30_right.bind (run row27719Orientation.signs 16 0x604264b1b461b490642042a7b083a26342b13250a386b365b265526021606310) = box27719_2_gram32_run0 :=
  box27719_2_gram32_run0_eq

def box27719_2_gram32 : Tree 12 := .close 16 0x604264b1b461b490642042a7b083a26342b13250a386b365b265526021606310
private theorem box27719_2_gram32_checked : box27719_2_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box27719_2_gram32_run (by decide +kernel)

def box27719_2_gram30 : Tree 12 := .split 17 0xa486648184b164b1b49084b9b083b0616451b4905490b365b165b061806150616310 0 6 (133967693008527) box27719_2_gram31 box27719_2_gram32
private theorem box27719_2_gram30_checked : box27719_2_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram29_left = true :=
  Tree.checkToFrom_split_eq box27719_2_gram30_run box27719_2_gram30_left_eq box27719_2_gram30_right_eq box27719_2_gram31_checked box27719_2_gram32_checked

private def box27719_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram29_right.bind (run row27719Orientation.signs 32 0x421042a7a486a47621b4b264a263a4724062764264514251b42154603250b2402130642042a784a6a486b265a263526384b13250642084b942a784a6a463a26352636451b4903250526384b154b1b04154903210a386b165b065506121606310))).map Grid.toRows)
private def box27719_2_gram33_run0 : Option (Grid 12) := box27719_2_gram33_run0Rows.map Grid.ofRows
private theorem box27719_2_gram33_run0_eq : (box27719_2_gram29_right.bind (run row27719Orientation.signs 32 0x421042a7a486a47621b4b264a263a4724062764264514251b42154603250b2402130642042a784a6a486b265a263526384b13250642084b942a784a6a463a26352636451b4903250526384b154b1b04154903210a386b165b065506121606310)) = box27719_2_gram33_run0 := by decide +kernel

private def box27719_2_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram33_run0.bind (run row27719Orientation.signs 16 0x421042a7a486a47621b4b264a263a4724062764264514251b42154603250b240))).map Grid.toRows)
private def box27719_2_gram33_run32 : Option (Grid 12) := box27719_2_gram33_run32Rows.map Grid.ofRows
private theorem box27719_2_gram33_run32_eq : (box27719_2_gram33_run0.bind (run row27719Orientation.signs 16 0x421042a7a486a47621b4b264a263a4724062764264514251b42154603250b240)) = box27719_2_gram33_run32 := by decide +kernel

private theorem box27719_2_gram33_run : box27719_2_gram29_right.bind (run row27719Orientation.signs 48 0x421042a7a486a47621b4b264a263a4724062764264514251b42154603250b2402130642042a784a6a486b265a263526384b13250642084b942a784a6a463a26352636451b4903250526384b154b1b04154903210a386b165b065506121606310) = box27719_2_gram33_run32 :=
  run_from_eq row27719Orientation.signs 32 16 0x421042a7a486a47621b4b264a263a4724062764264514251b42154603250b2402130642042a784a6a486b265a263526384b13250642084b942a784a6a463a26352636451b4903250526384b154b1b04154903210a386b165b065506121606310 box27719_2_gram33_run0_eq (box27719_2_gram33_run32_eq)

def box27719_2_gram33 : Tree 12 := .close 48 0x421042a7a486a47621b4b264a263a4724062764264514251b42154603250b2402130642042a784a6a486b265a263526384b13250642084b942a784a6a463a26352636451b4903250526384b154b1b04154903210a386b165b065506121606310
private theorem box27719_2_gram33_checked : box27719_2_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box27719_2_gram33_run (by decide +kernel)

def box27719_2_gram29 : Tree 12 := .split 2 0xb0655061 1 6 (158793572483719) box27719_2_gram30 box27719_2_gram33
private theorem box27719_2_gram29_checked : box27719_2_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box27719_2_gram29_run box27719_2_gram29_left_eq box27719_2_gram29_right_eq box27719_2_gram30_checked box27719_2_gram33_checked

private theorem box27719_2_gram34_run : box27719_2_gram28_right.bind (run row27719Orientation.signs 0 0x0) = box27719_2_gram28_right :=
  run_from_zero row27719Orientation.signs 0 box27719_2_gram28_right

private def box27719_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram28_right 0 0 1 6 (158793572483719) false).map Grid.toRows)
private def box27719_2_gram34_left : Option (Grid 12) := box27719_2_gram34_leftRows.map Grid.ofRows
private theorem box27719_2_gram34_left_eq : splitChild? row27719Orientation.signs box27719_2_gram28_right 0 0 1 6 (158793572483719) false = box27719_2_gram34_left := by decide +kernel

private def box27719_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram28_right 0 0 1 6 (158793572483719) true).map Grid.toRows)
private def box27719_2_gram34_right : Option (Grid 12) := box27719_2_gram34_rightRows.map Grid.ofRows
private theorem box27719_2_gram34_right_eq : splitChild? row27719Orientation.signs box27719_2_gram28_right 0 0 1 6 (158793572483719) true = box27719_2_gram34_right := by decide +kernel

private def box27719_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram34_left.bind (run row27719Orientation.signs 4 0xb265b16552612160))).map Grid.toRows)
private def box27719_2_gram35_run0 : Option (Grid 12) := box27719_2_gram35_run0Rows.map Grid.ofRows
private theorem box27719_2_gram35_run0_eq : (box27719_2_gram34_left.bind (run row27719Orientation.signs 4 0xb265b16552612160)) = box27719_2_gram35_run0 := by decide +kernel

private theorem box27719_2_gram35_run : box27719_2_gram34_left.bind (run row27719Orientation.signs 4 0xb265b16552612160) = box27719_2_gram35_run0 :=
  box27719_2_gram35_run0_eq

private def box27719_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram35_run0 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27719_2_gram35_left : Option (Grid 12) := box27719_2_gram35_leftRows.map Grid.ofRows
private theorem box27719_2_gram35_left_eq : splitChild? row27719Orientation.signs box27719_2_gram35_run0 0 0 0 6 (181253358242383) false = box27719_2_gram35_left := by decide +kernel

private def box27719_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram35_run0 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27719_2_gram35_right : Option (Grid 12) := box27719_2_gram35_rightRows.map Grid.ofRows
private theorem box27719_2_gram35_right_eq : splitChild? row27719Orientation.signs box27719_2_gram35_run0 0 0 0 6 (181253358242383) true = box27719_2_gram35_right := by decide +kernel

private def box27719_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram35_left.bind (run row27719Orientation.signs 24 0x604264b142b16481b421b24042a7a486a26384b164b184b9b490b061645154903250a386b065b2615261506121606310))).map Grid.toRows)
private def box27719_2_gram36_run0 : Option (Grid 12) := box27719_2_gram36_run0Rows.map Grid.ofRows
private theorem box27719_2_gram36_run0_eq : (box27719_2_gram35_left.bind (run row27719Orientation.signs 24 0x604264b142b16481b421b24042a7a486a26384b164b184b9b490b061645154903250a386b065b2615261506121606310)) = box27719_2_gram36_run0 := by decide +kernel

private theorem box27719_2_gram36_run : box27719_2_gram35_left.bind (run row27719Orientation.signs 24 0x604264b142b16481b421b24042a7a486a26384b164b184b9b490b061645154903250a386b065b2615261506121606310) = box27719_2_gram36_run0 :=
  box27719_2_gram36_run0_eq

def box27719_2_gram36 : Tree 12 := .close 24 0x604264b142b16481b421b24042a7a486a26384b164b184b9b490b061645154903250a386b065b2615261506121606310
private theorem box27719_2_gram36_checked : box27719_2_gram36.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box27719_2_gram36_run (by decide +kernel)

private def box27719_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram35_right.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_2_gram37_run0 : Option (Grid 12) := box27719_2_gram37_run0Rows.map Grid.ofRows
private theorem box27719_2_gram37_run0_eq : (box27719_2_gram35_right.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_2_gram37_run0 := by decide +kernel

private theorem box27719_2_gram37_run : box27719_2_gram35_right.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_2_gram37_run0 :=
  box27719_2_gram37_run0_eq

private def box27719_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram37_run0 0 0 1 6 (135742263295922) false).map Grid.toRows)
private def box27719_2_gram37_left : Option (Grid 12) := box27719_2_gram37_leftRows.map Grid.ofRows
private theorem box27719_2_gram37_left_eq : splitChild? row27719Orientation.signs box27719_2_gram37_run0 0 0 1 6 (135742263295922) false = box27719_2_gram37_left := by decide +kernel

private def box27719_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram37_run0 0 0 1 6 (135742263295922) true).map Grid.toRows)
private def box27719_2_gram37_right : Option (Grid 12) := box27719_2_gram37_rightRows.map Grid.ofRows
private theorem box27719_2_gram37_right_eq : splitChild? row27719Orientation.signs box27719_2_gram37_run0 0 0 1 6 (135742263295922) true = box27719_2_gram37_right := by decide +kernel

private def box27719_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram37_left.bind (run row27719Orientation.signs 16 0x42a7a463a26364b142b1b2616451b490321043b9a386b365b165b06121606310))).map Grid.toRows)
private def box27719_2_gram38_run0 : Option (Grid 12) := box27719_2_gram38_run0Rows.map Grid.ofRows
private theorem box27719_2_gram38_run0_eq : (box27719_2_gram37_left.bind (run row27719Orientation.signs 16 0x42a7a463a26364b142b1b2616451b490321043b9a386b365b165b06121606310)) = box27719_2_gram38_run0 := by decide +kernel

private theorem box27719_2_gram38_run : box27719_2_gram37_left.bind (run row27719Orientation.signs 16 0x42a7a463a26364b142b1b2616451b490321043b9a386b365b165b06121606310) = box27719_2_gram38_run0 :=
  box27719_2_gram38_run0_eq

def box27719_2_gram38 : Tree 12 := .close 16 0x42a7a463a26364b142b1b2616451b490321043b9a386b365b165b06121606310
private theorem box27719_2_gram38_checked : box27719_2_gram38.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram37_left = true :=
  Tree.checkToFrom_close_eq box27719_2_gram38_run (by decide +kernel)

private def box27719_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram37_right.bind (run row27719Orientation.signs 16 0x42a7a463a26342b1b2616451b4905490325043b9a386b365b061506121606310))).map Grid.toRows)
private def box27719_2_gram39_run0 : Option (Grid 12) := box27719_2_gram39_run0Rows.map Grid.ofRows
private theorem box27719_2_gram39_run0_eq : (box27719_2_gram37_right.bind (run row27719Orientation.signs 16 0x42a7a463a26342b1b2616451b4905490325043b9a386b365b061506121606310)) = box27719_2_gram39_run0 := by decide +kernel

private theorem box27719_2_gram39_run : box27719_2_gram37_right.bind (run row27719Orientation.signs 16 0x42a7a463a26342b1b2616451b4905490325043b9a386b365b061506121606310) = box27719_2_gram39_run0 :=
  box27719_2_gram39_run0_eq

def box27719_2_gram39 : Tree 12 := .close 16 0x42a7a463a26342b1b2616451b4905490325043b9a386b365b061506121606310
private theorem box27719_2_gram39_checked : box27719_2_gram39.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram37_right = true :=
  Tree.checkToFrom_close_eq box27719_2_gram39_run (by decide +kernel)

def box27719_2_gram37 : Tree 12 := .split 2 0xb0655061 1 6 (135742263295922) box27719_2_gram38 box27719_2_gram39
private theorem box27719_2_gram37_checked : box27719_2_gram37.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram35_right = true :=
  Tree.checkToFrom_split_eq box27719_2_gram37_run box27719_2_gram37_left_eq box27719_2_gram37_right_eq box27719_2_gram38_checked box27719_2_gram39_checked

def box27719_2_gram35 : Tree 12 := .split 4 0xb265b16552612160 0 6 (181253358242383) box27719_2_gram36 box27719_2_gram37
private theorem box27719_2_gram35_checked : box27719_2_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box27719_2_gram35_run box27719_2_gram35_left_eq box27719_2_gram35_right_eq box27719_2_gram36_checked box27719_2_gram37_checked

private def box27719_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram34_right.bind (run row27719Orientation.signs 1 0x5061))).map Grid.toRows)
private def box27719_2_gram40_run0 : Option (Grid 12) := box27719_2_gram40_run0Rows.map Grid.ofRows
private theorem box27719_2_gram40_run0_eq : (box27719_2_gram34_right.bind (run row27719Orientation.signs 1 0x5061)) = box27719_2_gram40_run0 := by decide +kernel

private theorem box27719_2_gram40_run : box27719_2_gram34_right.bind (run row27719Orientation.signs 1 0x5061) = box27719_2_gram40_run0 :=
  box27719_2_gram40_run0_eq

private def box27719_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram40_run0 0 0 0 6 (181253358242383) false).map Grid.toRows)
private def box27719_2_gram40_left : Option (Grid 12) := box27719_2_gram40_leftRows.map Grid.ofRows
private theorem box27719_2_gram40_left_eq : splitChild? row27719Orientation.signs box27719_2_gram40_run0 0 0 0 6 (181253358242383) false = box27719_2_gram40_left := by decide +kernel

private def box27719_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram40_run0 0 0 0 6 (181253358242383) true).map Grid.toRows)
private def box27719_2_gram40_right : Option (Grid 12) := box27719_2_gram40_rightRows.map Grid.ofRows
private theorem box27719_2_gram40_right_eq : splitChild? row27719Orientation.signs box27719_2_gram40_run0 0 0 0 6 (181253358242383) true = box27719_2_gram40_right := by decide +kernel

private def box27719_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram40_left.bind (run row27719Orientation.signs 16 0x604242a7a463642042a7a2633250a4635263645154903210a386506121606310))).map Grid.toRows)
private def box27719_2_gram41_run0 : Option (Grid 12) := box27719_2_gram41_run0Rows.map Grid.ofRows
private theorem box27719_2_gram41_run0_eq : (box27719_2_gram40_left.bind (run row27719Orientation.signs 16 0x604242a7a463642042a7a2633250a4635263645154903210a386506121606310)) = box27719_2_gram41_run0 := by decide +kernel

private theorem box27719_2_gram41_run : box27719_2_gram40_left.bind (run row27719Orientation.signs 16 0x604242a7a463642042a7a2633250a4635263645154903210a386506121606310) = box27719_2_gram41_run0 :=
  box27719_2_gram41_run0_eq

def box27719_2_gram41 : Tree 12 := .close 16 0x604242a7a463642042a7a2633250a4635263645154903210a386506121606310
private theorem box27719_2_gram41_checked : box27719_2_gram41.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box27719_2_gram41_run (by decide +kernel)

private def box27719_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram40_right.bind (run row27719Orientation.signs 15 0x549032102165526350623210216552633210216552633210a38621606310))).map Grid.toRows)
private def box27719_2_gram42_run0 : Option (Grid 12) := box27719_2_gram42_run0Rows.map Grid.ofRows
private theorem box27719_2_gram42_run0_eq : (box27719_2_gram40_right.bind (run row27719Orientation.signs 15 0x549032102165526350623210216552633210216552633210a38621606310)) = box27719_2_gram42_run0 := by decide +kernel

private theorem box27719_2_gram42_run : box27719_2_gram40_right.bind (run row27719Orientation.signs 15 0x549032102165526350623210216552633210216552633210a38621606310) = box27719_2_gram42_run0 :=
  box27719_2_gram42_run0_eq

private def box27719_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram42_run0 0 0 1 6 (181844881671515) false).map Grid.toRows)
private def box27719_2_gram42_left : Option (Grid 12) := box27719_2_gram42_leftRows.map Grid.ofRows
private theorem box27719_2_gram42_left_eq : splitChild? row27719Orientation.signs box27719_2_gram42_run0 0 0 1 6 (181844881671515) false = box27719_2_gram42_left := by decide +kernel

private def box27719_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_2_gram42_run0 0 0 1 6 (181844881671515) true).map Grid.toRows)
private def box27719_2_gram42_right : Option (Grid 12) := box27719_2_gram42_rightRows.map Grid.ofRows
private theorem box27719_2_gram42_right_eq : splitChild? row27719Orientation.signs box27719_2_gram42_run0 0 0 1 6 (181844881671515) true = box27719_2_gram42_right := by decide +kernel

private def box27719_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram42_left.bind (run row27719Orientation.signs 22 0x42a7a274a463a263a6536451425153215490325043b942a7a386b3652165a463a26352635061645121606310))).map Grid.toRows)
private def box27719_2_gram43_run0 : Option (Grid 12) := box27719_2_gram43_run0Rows.map Grid.ofRows
private theorem box27719_2_gram43_run0_eq : (box27719_2_gram42_left.bind (run row27719Orientation.signs 22 0x42a7a274a463a263a6536451425153215490325043b942a7a386b3652165a463a26352635061645121606310)) = box27719_2_gram43_run0 := by decide +kernel

private theorem box27719_2_gram43_run : box27719_2_gram42_left.bind (run row27719Orientation.signs 22 0x42a7a274a463a263a6536451425153215490325043b942a7a386b3652165a463a26352635061645121606310) = box27719_2_gram43_run0 :=
  box27719_2_gram43_run0_eq

def box27719_2_gram43 : Tree 12 := .close 22 0x42a7a274a463a263a6536451425153215490325043b942a7a386b3652165a463a26352635061645121606310
private theorem box27719_2_gram43_checked : box27719_2_gram43.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box27719_2_gram43_run (by decide +kernel)

private def box27719_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_2_gram42_right.bind (run row27719Orientation.signs 13 0x6042645142516420542042a7a463a26364515490321021655061))).map Grid.toRows)
private def box27719_2_gram44_run0 : Option (Grid 12) := box27719_2_gram44_run0Rows.map Grid.ofRows
private theorem box27719_2_gram44_run0_eq : (box27719_2_gram42_right.bind (run row27719Orientation.signs 13 0x6042645142516420542042a7a463a26364515490321021655061)) = box27719_2_gram44_run0 := by decide +kernel

private theorem box27719_2_gram44_run : box27719_2_gram42_right.bind (run row27719Orientation.signs 13 0x6042645142516420542042a7a463a26364515490321021655061) = box27719_2_gram44_run0 :=
  box27719_2_gram44_run0_eq

def box27719_2_gram44 : Tree 12 := .close 13 0x6042645142516420542042a7a463a26364515490321021655061
private theorem box27719_2_gram44_checked : box27719_2_gram44.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box27719_2_gram44_run (by decide +kernel)

def box27719_2_gram42 : Tree 12 := .split 15 0x549032102165526350623210216552633210216552633210a38621606310 1 6 (181844881671515) box27719_2_gram43 box27719_2_gram44
private theorem box27719_2_gram42_checked : box27719_2_gram42.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram40_right = true :=
  Tree.checkToFrom_split_eq box27719_2_gram42_run box27719_2_gram42_left_eq box27719_2_gram42_right_eq box27719_2_gram43_checked box27719_2_gram44_checked

def box27719_2_gram40 : Tree 12 := .split 1 0x5061 0 6 (181253358242383) box27719_2_gram41 box27719_2_gram42
private theorem box27719_2_gram40_checked : box27719_2_gram40.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram34_right = true :=
  Tree.checkToFrom_split_eq box27719_2_gram40_run box27719_2_gram40_left_eq box27719_2_gram40_right_eq box27719_2_gram41_checked box27719_2_gram42_checked

def box27719_2_gram34 : Tree 12 := .split 0 0x0 1 6 (158793572483719) box27719_2_gram35 box27719_2_gram40
private theorem box27719_2_gram34_checked : box27719_2_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box27719_2_gram34_run box27719_2_gram34_left_eq box27719_2_gram34_right_eq box27719_2_gram35_checked box27719_2_gram40_checked

def box27719_2_gram28 : Tree 12 := .split 0 0x0 0 6 (157610525625455) box27719_2_gram29 box27719_2_gram34
private theorem box27719_2_gram28_checked : box27719_2_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27719_2_gram28_run box27719_2_gram28_left_eq box27719_2_gram28_right_eq box27719_2_gram29_checked box27719_2_gram34_checked

def box27719_2_gram6 : Tree 12 := .split 0 0x0 1 6 (112690954108126) box27719_2_gram7 box27719_2_gram28
private theorem box27719_2_gram6_checked : box27719_2_gram6.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27719_2_gram6_run box27719_2_gram6_left_eq box27719_2_gram6_right_eq box27719_2_gram7_checked box27719_2_gram28_checked

def box27719_2_gram0 : Tree 12 := .split 7 0x21303210213052b663a5a953b041 0 6 (110324860391599) box27719_2_gram1 box27719_2_gram6
private theorem box27719_2_gram0_checked : box27719_2_gram0.checkToFrom row27719Orientation.signs (fun _ => false) box27719_2_start = true :=
  Tree.checkToFrom_split_eq box27719_2_gram0_run box27719_2_gram0_left_eq box27719_2_gram0_right_eq box27719_2_gram1_checked box27719_2_gram6_checked

def box27719_2 : CoherenceTree 12 := .box box27719_2_gram0

theorem box27719_2_checked : box27719_2.withAngles row27719Pattern row27719Orientation.signs row27719Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27719Pattern) (s := row27719Orientation.signs) (cuts := row27719Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27719_2_gram0)
    box27719_2_start_eq box27719_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
