module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13228 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13228_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13228Pattern row13228Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box13228_1_start : Option (Grid 12) := box13228_1_startRows.map Grid.ofRows
private theorem box13228_1_start_eq : (some (angleStart row13228Pattern row13228Cuts (204157319045446, 204526754952379))) = box13228_1_start := by decide +kernel

private def box13228_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_start.bind (run row13228Orientation.signs 8 0xb04161baa1b451b4b174b1a7a9b697b4))).map Grid.toRows)
private def box13228_1_gram0_run0 : Option (Grid 12) := box13228_1_gram0_run0Rows.map Grid.ofRows
private theorem box13228_1_gram0_run0_eq : (box13228_1_start.bind (run row13228Orientation.signs 8 0xb04161baa1b451b4b174b1a7a9b697b4)) = box13228_1_gram0_run0 := by decide +kernel

private theorem box13228_1_gram0_run : box13228_1_start.bind (run row13228Orientation.signs 8 0xb04161baa1b451b4b174b1a7a9b697b4) = box13228_1_gram0_run0 :=
  box13228_1_gram0_run0_eq

private def box13228_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram0_run0 0 0 4 8 (109603744591009) false).map Grid.toRows)
private def box13228_1_gram0_left : Option (Grid 12) := box13228_1_gram0_leftRows.map Grid.ofRows
private theorem box13228_1_gram0_left_eq : splitChild? row13228Orientation.signs box13228_1_gram0_run0 0 0 4 8 (109603744591009) false = box13228_1_gram0_left := by decide +kernel

private def box13228_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram0_run0 0 0 4 8 (109603744591009) true).map Grid.toRows)
private def box13228_1_gram0_right : Option (Grid 12) := box13228_1_gram0_rightRows.map Grid.ofRows
private theorem box13228_1_gram0_right_eq : splitChild? row13228Orientation.signs box13228_1_gram0_run0 0 0 4 8 (109603744591009) true = box13228_1_gram0_right := by decide +kernel

private theorem box13228_1_gram1_run : box13228_1_gram0_left.bind (run row13228Orientation.signs 0 0x0) = box13228_1_gram0_left :=
  run_from_zero row13228Orientation.signs 0 box13228_1_gram0_left

private def box13228_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram0_left 0 0 3 4 (97397323760834) false).map Grid.toRows)
private def box13228_1_gram1_left : Option (Grid 12) := box13228_1_gram1_leftRows.map Grid.ofRows
private theorem box13228_1_gram1_left_eq : splitChild? row13228Orientation.signs box13228_1_gram0_left 0 0 3 4 (97397323760834) false = box13228_1_gram1_left := by decide +kernel

private def box13228_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram0_left 0 0 3 4 (97397323760834) true).map Grid.toRows)
private def box13228_1_gram1_right : Option (Grid 12) := box13228_1_gram1_rightRows.map Grid.ofRows
private theorem box13228_1_gram1_right_eq : splitChild? row13228Orientation.signs box13228_1_gram0_left 0 0 3 4 (97397323760834) true = box13228_1_gram1_right := by decide +kernel

private def box13228_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_gram1_left.bind (run row13228Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13228_1_gram2_run0 : Option (Grid 12) := box13228_1_gram2_run0Rows.map Grid.ofRows
private theorem box13228_1_gram2_run0_eq : (box13228_1_gram1_left.bind (run row13228Orientation.signs 1 0x4031)) = box13228_1_gram2_run0 := by decide +kernel

private theorem box13228_1_gram2_run : box13228_1_gram1_left.bind (run row13228Orientation.signs 1 0x4031) = box13228_1_gram2_run0 :=
  box13228_1_gram2_run0_eq

private def box13228_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram2_run0 0 0 4 8 (62142239410324) false).map Grid.toRows)
private def box13228_1_gram2_left : Option (Grid 12) := box13228_1_gram2_leftRows.map Grid.ofRows
private theorem box13228_1_gram2_left_eq : splitChild? row13228Orientation.signs box13228_1_gram2_run0 0 0 4 8 (62142239410324) false = box13228_1_gram2_left := by decide +kernel

private def box13228_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram2_run0 0 0 4 8 (62142239410324) true).map Grid.toRows)
private def box13228_1_gram2_right : Option (Grid 12) := box13228_1_gram2_rightRows.map Grid.ofRows
private theorem box13228_1_gram2_right_eq : splitChild? row13228Orientation.signs box13228_1_gram2_run0 0 0 4 8 (62142239410324) true = box13228_1_gram2_right := by decide +kernel

private def box13228_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_gram2_left.bind (run row13228Orientation.signs 2 0x87407084))).map Grid.toRows)
private def box13228_1_gram3_run0 : Option (Grid 12) := box13228_1_gram3_run0Rows.map Grid.ofRows
private theorem box13228_1_gram3_run0_eq : (box13228_1_gram2_left.bind (run row13228Orientation.signs 2 0x87407084)) = box13228_1_gram3_run0 := by decide +kernel

private theorem box13228_1_gram3_run : box13228_1_gram2_left.bind (run row13228Orientation.signs 2 0x87407084) = box13228_1_gram3_run0 :=
  box13228_1_gram3_run0_eq

private def box13228_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram3_run0 0 0 3 4 (56039028995237) false).map Grid.toRows)
private def box13228_1_gram3_left : Option (Grid 12) := box13228_1_gram3_leftRows.map Grid.ofRows
private theorem box13228_1_gram3_left_eq : splitChild? row13228Orientation.signs box13228_1_gram3_run0 0 0 3 4 (56039028995237) false = box13228_1_gram3_left := by decide +kernel

private def box13228_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram3_run0 0 0 3 4 (56039028995237) true).map Grid.toRows)
private def box13228_1_gram3_right : Option (Grid 12) := box13228_1_gram3_rightRows.map Grid.ofRows
private theorem box13228_1_gram3_right_eq : splitChild? row13228Orientation.signs box13228_1_gram3_run0 0 0 3 4 (56039028995237) true = box13228_1_gram3_right := by decide +kernel

private def box13228_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_gram3_left.bind (run row13228Orientation.signs 6 0xb483b8738473b8438743b341))).map Grid.toRows)
private def box13228_1_gram4_run0 : Option (Grid 12) := box13228_1_gram4_run0Rows.map Grid.ofRows
private theorem box13228_1_gram4_run0_eq : (box13228_1_gram3_left.bind (run row13228Orientation.signs 6 0xb483b8738473b8438743b341)) = box13228_1_gram4_run0 := by decide +kernel

private theorem box13228_1_gram4_run : box13228_1_gram3_left.bind (run row13228Orientation.signs 6 0xb483b8738473b8438743b341) = box13228_1_gram4_run0 :=
  box13228_1_gram4_run0_eq

def box13228_1_gram4 : Tree 12 := .close 6 0xb483b8738473b8438743b341
private theorem box13228_1_gram4_checked : box13228_1_gram4.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box13228_1_gram4_run (by decide +kernel)

private def box13228_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_gram3_right.bind (run row13228Orientation.signs 5 0x80738743804370434031))).map Grid.toRows)
private def box13228_1_gram5_run0 : Option (Grid 12) := box13228_1_gram5_run0Rows.map Grid.ofRows
private theorem box13228_1_gram5_run0_eq : (box13228_1_gram3_right.bind (run row13228Orientation.signs 5 0x80738743804370434031)) = box13228_1_gram5_run0 := by decide +kernel

private theorem box13228_1_gram5_run : box13228_1_gram3_right.bind (run row13228Orientation.signs 5 0x80738743804370434031) = box13228_1_gram5_run0 :=
  box13228_1_gram5_run0_eq

def box13228_1_gram5 : Tree 12 := .close 5 0x80738743804370434031
private theorem box13228_1_gram5_checked : box13228_1_gram5.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box13228_1_gram5_run (by decide +kernel)

def box13228_1_gram3 : Tree 12 := .split 2 0x87407084 3 4 (56039028995237) box13228_1_gram4 box13228_1_gram5
private theorem box13228_1_gram3_checked : box13228_1_gram3.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box13228_1_gram3_run box13228_1_gram3_left_eq box13228_1_gram3_right_eq box13228_1_gram4_checked box13228_1_gram5_checked

private def box13228_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_gram2_right.bind (run row13228Orientation.signs 4 0x874181a5a8948143))).map Grid.toRows)
private def box13228_1_gram6_run0 : Option (Grid 12) := box13228_1_gram6_run0Rows.map Grid.ofRows
private theorem box13228_1_gram6_run0_eq : (box13228_1_gram2_right.bind (run row13228Orientation.signs 4 0x874181a5a8948143)) = box13228_1_gram6_run0 := by decide +kernel

private theorem box13228_1_gram6_run : box13228_1_gram2_right.bind (run row13228Orientation.signs 4 0x874181a5a8948143) = box13228_1_gram6_run0 :=
  box13228_1_gram6_run0_eq

private def box13228_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram6_run0 0 0 3 4 (56039028995237) false).map Grid.toRows)
private def box13228_1_gram6_left : Option (Grid 12) := box13228_1_gram6_leftRows.map Grid.ofRows
private theorem box13228_1_gram6_left_eq : splitChild? row13228Orientation.signs box13228_1_gram6_run0 0 0 3 4 (56039028995237) false = box13228_1_gram6_left := by decide +kernel

private def box13228_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram6_run0 0 0 3 4 (56039028995237) true).map Grid.toRows)
private def box13228_1_gram6_right : Option (Grid 12) := box13228_1_gram6_rightRows.map Grid.ofRows
private theorem box13228_1_gram6_right_eq : splitChild? row13228Orientation.signs box13228_1_gram6_run0 0 0 3 4 (56039028995237) true = box13228_1_gram6_right := by decide +kernel

private def box13228_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_gram6_left.bind (run row13228Orientation.signs 2 0x84738743))).map Grid.toRows)
private def box13228_1_gram7_run0 : Option (Grid 12) := box13228_1_gram7_run0Rows.map Grid.ofRows
private theorem box13228_1_gram7_run0_eq : (box13228_1_gram6_left.bind (run row13228Orientation.signs 2 0x84738743)) = box13228_1_gram7_run0 := by decide +kernel

private theorem box13228_1_gram7_run : box13228_1_gram6_left.bind (run row13228Orientation.signs 2 0x84738743) = box13228_1_gram7_run0 :=
  box13228_1_gram7_run0_eq

def box13228_1_gram7 : Tree 12 := .close 2 0x84738743
private theorem box13228_1_gram7_checked : box13228_1_gram7.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box13228_1_gram7_run (by decide +kernel)

private def box13228_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_gram6_right.bind (run row13228Orientation.signs 3 0x807470434031))).map Grid.toRows)
private def box13228_1_gram8_run0 : Option (Grid 12) := box13228_1_gram8_run0Rows.map Grid.ofRows
private theorem box13228_1_gram8_run0_eq : (box13228_1_gram6_right.bind (run row13228Orientation.signs 3 0x807470434031)) = box13228_1_gram8_run0 := by decide +kernel

private theorem box13228_1_gram8_run : box13228_1_gram6_right.bind (run row13228Orientation.signs 3 0x807470434031) = box13228_1_gram8_run0 :=
  box13228_1_gram8_run0_eq

def box13228_1_gram8 : Tree 12 := .close 3 0x807470434031
private theorem box13228_1_gram8_checked : box13228_1_gram8.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box13228_1_gram8_run (by decide +kernel)

def box13228_1_gram6 : Tree 12 := .split 4 0x874181a5a8948143 3 4 (56039028995237) box13228_1_gram7 box13228_1_gram8
private theorem box13228_1_gram6_checked : box13228_1_gram6.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box13228_1_gram6_run box13228_1_gram6_left_eq box13228_1_gram6_right_eq box13228_1_gram7_checked box13228_1_gram8_checked

def box13228_1_gram2 : Tree 12 := .split 1 0x4031 4 8 (62142239410324) box13228_1_gram3 box13228_1_gram6
private theorem box13228_1_gram2_checked : box13228_1_gram2.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box13228_1_gram2_run box13228_1_gram2_left_eq box13228_1_gram2_right_eq box13228_1_gram3_checked box13228_1_gram6_checked

private def box13228_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_gram1_right.bind (run row13228Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13228_1_gram9_run0 : Option (Grid 12) := box13228_1_gram9_run0Rows.map Grid.ofRows
private theorem box13228_1_gram9_run0_eq : (box13228_1_gram1_right.bind (run row13228Orientation.signs 1 0x3041)) = box13228_1_gram9_run0 := by decide +kernel

private theorem box13228_1_gram9_run : box13228_1_gram1_right.bind (run row13228Orientation.signs 1 0x3041) = box13228_1_gram9_run0 :=
  box13228_1_gram9_run0_eq

def box13228_1_gram9 : Tree 12 := .close 1 0x3041
private theorem box13228_1_gram9_checked : box13228_1_gram9.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box13228_1_gram9_run (by decide +kernel)

def box13228_1_gram1 : Tree 12 := .split 0 0x0 3 4 (97397323760834) box13228_1_gram2 box13228_1_gram9
private theorem box13228_1_gram1_checked : box13228_1_gram1.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box13228_1_gram1_run box13228_1_gram1_left_eq box13228_1_gram1_right_eq box13228_1_gram2_checked box13228_1_gram9_checked

private theorem box13228_1_gram10_run : box13228_1_gram0_right.bind (run row13228Orientation.signs 0 0x0) = box13228_1_gram0_right :=
  run_from_zero row13228Orientation.signs 0 box13228_1_gram0_right

private def box13228_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram0_right 0 0 3 4 (97397323760834) false).map Grid.toRows)
private def box13228_1_gram10_left : Option (Grid 12) := box13228_1_gram10_leftRows.map Grid.ofRows
private theorem box13228_1_gram10_left_eq : splitChild? row13228Orientation.signs box13228_1_gram0_right 0 0 3 4 (97397323760834) false = box13228_1_gram10_left := by decide +kernel

private def box13228_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram0_right 0 0 3 4 (97397323760834) true).map Grid.toRows)
private def box13228_1_gram10_right : Option (Grid 12) := box13228_1_gram10_rightRows.map Grid.ofRows
private theorem box13228_1_gram10_right_eq : splitChild? row13228Orientation.signs box13228_1_gram0_right 0 0 3 4 (97397323760834) true = box13228_1_gram10_right := by decide +kernel

private def box13228_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_gram10_left.bind (run row13228Orientation.signs 2 0xa3b7b341))).map Grid.toRows)
private def box13228_1_gram11_run0 : Option (Grid 12) := box13228_1_gram11_run0Rows.map Grid.ofRows
private theorem box13228_1_gram11_run0_eq : (box13228_1_gram10_left.bind (run row13228Orientation.signs 2 0xa3b7b341)) = box13228_1_gram11_run0 := by decide +kernel

private theorem box13228_1_gram11_run : box13228_1_gram10_left.bind (run row13228Orientation.signs 2 0xa3b7b341) = box13228_1_gram11_run0 :=
  box13228_1_gram11_run0_eq

private def box13228_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram11_run0 0 0 4 8 (157065249771694) false).map Grid.toRows)
private def box13228_1_gram11_left : Option (Grid 12) := box13228_1_gram11_leftRows.map Grid.ofRows
private theorem box13228_1_gram11_left_eq : splitChild? row13228Orientation.signs box13228_1_gram11_run0 0 0 4 8 (157065249771694) false = box13228_1_gram11_left := by decide +kernel

private def box13228_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram11_run0 0 0 4 8 (157065249771694) true).map Grid.toRows)
private def box13228_1_gram11_right : Option (Grid 12) := box13228_1_gram11_rightRows.map Grid.ofRows
private theorem box13228_1_gram11_right_eq : splitChild? row13228Orientation.signs box13228_1_gram11_run0 0 0 4 8 (157065249771694) true = box13228_1_gram11_right := by decide +kernel

private theorem box13228_1_gram12_run : box13228_1_gram11_left.bind (run row13228Orientation.signs 0 0x0) = box13228_1_gram11_left :=
  run_from_zero row13228Orientation.signs 0 box13228_1_gram11_left

private def box13228_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram11_left 0 0 3 4 (56039028995237) false).map Grid.toRows)
private def box13228_1_gram12_left : Option (Grid 12) := box13228_1_gram12_leftRows.map Grid.ofRows
private theorem box13228_1_gram12_left_eq : splitChild? row13228Orientation.signs box13228_1_gram11_left 0 0 3 4 (56039028995237) false = box13228_1_gram12_left := by decide +kernel

private def box13228_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_1_gram11_left 0 0 3 4 (56039028995237) true).map Grid.toRows)
private def box13228_1_gram12_right : Option (Grid 12) := box13228_1_gram12_rightRows.map Grid.ofRows
private theorem box13228_1_gram12_right_eq : splitChild? row13228Orientation.signs box13228_1_gram11_left 0 0 3 4 (56039028995237) true = box13228_1_gram12_right := by decide +kernel

private def box13228_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_gram12_left.bind (run row13228Orientation.signs 3 0xb3a4a374b341))).map Grid.toRows)
private def box13228_1_gram13_run0 : Option (Grid 12) := box13228_1_gram13_run0Rows.map Grid.ofRows
private theorem box13228_1_gram13_run0_eq : (box13228_1_gram12_left.bind (run row13228Orientation.signs 3 0xb3a4a374b341)) = box13228_1_gram13_run0 := by decide +kernel

private theorem box13228_1_gram13_run : box13228_1_gram12_left.bind (run row13228Orientation.signs 3 0xb3a4a374b341) = box13228_1_gram13_run0 :=
  box13228_1_gram13_run0_eq

def box13228_1_gram13 : Tree 12 := .close 3 0xb3a4a374b341
private theorem box13228_1_gram13_checked : box13228_1_gram13.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box13228_1_gram13_run (by decide +kernel)

private def box13228_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_gram12_right.bind (run row13228Orientation.signs 7 0xa37443baa3b7b3a7a3b4b374b341))).map Grid.toRows)
private def box13228_1_gram14_run0 : Option (Grid 12) := box13228_1_gram14_run0Rows.map Grid.ofRows
private theorem box13228_1_gram14_run0_eq : (box13228_1_gram12_right.bind (run row13228Orientation.signs 7 0xa37443baa3b7b3a7a3b4b374b341)) = box13228_1_gram14_run0 := by decide +kernel

private theorem box13228_1_gram14_run : box13228_1_gram12_right.bind (run row13228Orientation.signs 7 0xa37443baa3b7b3a7a3b4b374b341) = box13228_1_gram14_run0 :=
  box13228_1_gram14_run0_eq

def box13228_1_gram14 : Tree 12 := .close 7 0xa37443baa3b7b3a7a3b4b374b341
private theorem box13228_1_gram14_checked : box13228_1_gram14.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box13228_1_gram14_run (by decide +kernel)

def box13228_1_gram12 : Tree 12 := .split 0 0x0 3 4 (56039028995237) box13228_1_gram13 box13228_1_gram14
private theorem box13228_1_gram12_checked : box13228_1_gram12.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box13228_1_gram12_run box13228_1_gram12_left_eq box13228_1_gram12_right_eq box13228_1_gram13_checked box13228_1_gram14_checked

private def box13228_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_gram11_right.bind (run row13228Orientation.signs 32 0xa086a894a974a9b39743605265a1613093b863b861a851a860a8b3a781a5a894a394a0745074a854a9b3704375a14071a031a3b7548651837043b31070b965b893b860b864986398b086a0b4938453849084b0749041403186b961b954984398b89491848143))).map Grid.toRows)
private def box13228_1_gram15_run0 : Option (Grid 12) := box13228_1_gram15_run0Rows.map Grid.ofRows
private theorem box13228_1_gram15_run0_eq : (box13228_1_gram11_right.bind (run row13228Orientation.signs 32 0xa086a894a974a9b39743605265a1613093b863b861a851a860a8b3a781a5a894a394a0745074a854a9b3704375a14071a031a3b7548651837043b31070b965b893b860b864986398b086a0b4938453849084b0749041403186b961b954984398b89491848143)) = box13228_1_gram15_run0 := by decide +kernel

private def box13228_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_gram15_run0.bind (run row13228Orientation.signs 19 0xa086a894a974a9b39743605265a1613093b863b861a851a860a8b3a781a5a894a394a0745074))).map Grid.toRows)
private def box13228_1_gram15_run32 : Option (Grid 12) := box13228_1_gram15_run32Rows.map Grid.ofRows
private theorem box13228_1_gram15_run32_eq : (box13228_1_gram15_run0.bind (run row13228Orientation.signs 19 0xa086a894a974a9b39743605265a1613093b863b861a851a860a8b3a781a5a894a394a0745074)) = box13228_1_gram15_run32 := by decide +kernel

private theorem box13228_1_gram15_run : box13228_1_gram11_right.bind (run row13228Orientation.signs 51 0xa086a894a974a9b39743605265a1613093b863b861a851a860a8b3a781a5a894a394a0745074a854a9b3704375a14071a031a3b7548651837043b31070b965b893b860b864986398b086a0b4938453849084b0749041403186b961b954984398b89491848143) = box13228_1_gram15_run32 :=
  run_from_eq row13228Orientation.signs 32 19 0xa086a894a974a9b39743605265a1613093b863b861a851a860a8b3a781a5a894a394a0745074a854a9b3704375a14071a031a3b7548651837043b31070b965b893b860b864986398b086a0b4938453849084b0749041403186b961b954984398b89491848143 box13228_1_gram15_run0_eq (box13228_1_gram15_run32_eq)

def box13228_1_gram15 : Tree 12 := .close 51 0xa086a894a974a9b39743605265a1613093b863b861a851a860a8b3a781a5a894a394a0745074a854a9b3704375a14071a031a3b7548651837043b31070b965b893b860b864986398b086a0b4938453849084b0749041403186b961b954984398b89491848143
private theorem box13228_1_gram15_checked : box13228_1_gram15.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box13228_1_gram15_run (by decide +kernel)

def box13228_1_gram11 : Tree 12 := .split 2 0xa3b7b341 4 8 (157065249771694) box13228_1_gram12 box13228_1_gram15
private theorem box13228_1_gram11_checked : box13228_1_gram11.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box13228_1_gram11_run box13228_1_gram11_left_eq box13228_1_gram11_right_eq box13228_1_gram12_checked box13228_1_gram15_checked

private def box13228_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_1_gram10_right.bind (run row13228Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13228_1_gram16_run0 : Option (Grid 12) := box13228_1_gram16_run0Rows.map Grid.ofRows
private theorem box13228_1_gram16_run0_eq : (box13228_1_gram10_right.bind (run row13228Orientation.signs 1 0x3041)) = box13228_1_gram16_run0 := by decide +kernel

private theorem box13228_1_gram16_run : box13228_1_gram10_right.bind (run row13228Orientation.signs 1 0x3041) = box13228_1_gram16_run0 :=
  box13228_1_gram16_run0_eq

def box13228_1_gram16 : Tree 12 := .close 1 0x3041
private theorem box13228_1_gram16_checked : box13228_1_gram16.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box13228_1_gram16_run (by decide +kernel)

def box13228_1_gram10 : Tree 12 := .split 0 0x0 3 4 (97397323760834) box13228_1_gram11 box13228_1_gram16
private theorem box13228_1_gram10_checked : box13228_1_gram10.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box13228_1_gram10_run box13228_1_gram10_left_eq box13228_1_gram10_right_eq box13228_1_gram11_checked box13228_1_gram16_checked

def box13228_1_gram0 : Tree 12 := .split 8 0xb04161baa1b451b4b174b1a7a9b697b4 4 8 (109603744591009) box13228_1_gram1 box13228_1_gram10
private theorem box13228_1_gram0_checked : box13228_1_gram0.checkToFrom row13228Orientation.signs (fun _ => false) box13228_1_start = true :=
  Tree.checkToFrom_split_eq box13228_1_gram0_run box13228_1_gram0_left_eq box13228_1_gram0_right_eq box13228_1_gram1_checked box13228_1_gram10_checked

def box13228_1 : CoherenceTree 12 := .box box13228_1_gram0

theorem box13228_1_checked : box13228_1.withAngles row13228Pattern row13228Orientation.signs row13228Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13228Pattern) (s := row13228Orientation.signs) (cuts := row13228Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box13228_1_gram0)
    box13228_1_start_eq box13228_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
