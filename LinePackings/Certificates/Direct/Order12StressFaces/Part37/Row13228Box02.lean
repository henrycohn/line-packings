module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13228 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13228_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13228Pattern row13228Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box13228_2_start : Option (Grid 12) := box13228_2_startRows.map Grid.ofRows
private theorem box13228_2_start_eq : (some (angleStart row13228Pattern row13228Cuts (204526754952379, 204896190859312))) = box13228_2_start := by decide +kernel

private def box13228_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_2_start.bind (run row13228Orientation.signs 4 0xa1b4b174b041b1a7))).map Grid.toRows)
private def box13228_2_gram0_run0 : Option (Grid 12) := box13228_2_gram0_run0Rows.map Grid.ofRows
private theorem box13228_2_gram0_run0_eq : (box13228_2_start.bind (run row13228Orientation.signs 4 0xa1b4b174b041b1a7)) = box13228_2_gram0_run0 := by decide +kernel

private theorem box13228_2_gram0_run : box13228_2_start.bind (run row13228Orientation.signs 4 0xa1b4b174b041b1a7) = box13228_2_gram0_run0 :=
  box13228_2_gram0_run0_eq

private def box13228_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram0_run0 0 0 4 8 (110324860391599) false).map Grid.toRows)
private def box13228_2_gram0_left : Option (Grid 12) := box13228_2_gram0_leftRows.map Grid.ofRows
private theorem box13228_2_gram0_left_eq : splitChild? row13228Orientation.signs box13228_2_gram0_run0 0 0 4 8 (110324860391599) false = box13228_2_gram0_left := by decide +kernel

private def box13228_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram0_run0 0 0 4 8 (110324860391599) true).map Grid.toRows)
private def box13228_2_gram0_right : Option (Grid 12) := box13228_2_gram0_rightRows.map Grid.ofRows
private theorem box13228_2_gram0_right_eq : splitChild? row13228Orientation.signs box13228_2_gram0_run0 0 0 4 8 (110324860391599) true = box13228_2_gram0_right := by decide +kernel

private theorem box13228_2_gram1_run : box13228_2_gram0_left.bind (run row13228Orientation.signs 0 0x0) = box13228_2_gram0_left :=
  run_from_zero row13228Orientation.signs 0 box13228_2_gram0_left

private def box13228_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram0_left 0 0 3 4 (97465463783923) false).map Grid.toRows)
private def box13228_2_gram1_left : Option (Grid 12) := box13228_2_gram1_leftRows.map Grid.ofRows
private theorem box13228_2_gram1_left_eq : splitChild? row13228Orientation.signs box13228_2_gram0_left 0 0 3 4 (97465463783923) false = box13228_2_gram1_left := by decide +kernel

private def box13228_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram0_left 0 0 3 4 (97465463783923) true).map Grid.toRows)
private def box13228_2_gram1_right : Option (Grid 12) := box13228_2_gram1_rightRows.map Grid.ofRows
private theorem box13228_2_gram1_right_eq : splitChild? row13228Orientation.signs box13228_2_gram0_left 0 0 3 4 (97465463783923) true = box13228_2_gram1_right := by decide +kernel

private def box13228_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_2_gram1_left.bind (run row13228Orientation.signs 3 0xa3b7b3414031))).map Grid.toRows)
private def box13228_2_gram2_run0 : Option (Grid 12) := box13228_2_gram2_run0Rows.map Grid.ofRows
private theorem box13228_2_gram2_run0_eq : (box13228_2_gram1_left.bind (run row13228Orientation.signs 3 0xa3b7b3414031)) = box13228_2_gram2_run0 := by decide +kernel

private theorem box13228_2_gram2_run : box13228_2_gram1_left.bind (run row13228Orientation.signs 3 0xa3b7b3414031) = box13228_2_gram2_run0 :=
  box13228_2_gram2_run0_eq

private def box13228_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram2_run0 0 0 4 8 (63039195157742) false).map Grid.toRows)
private def box13228_2_gram2_left : Option (Grid 12) := box13228_2_gram2_leftRows.map Grid.ofRows
private theorem box13228_2_gram2_left_eq : splitChild? row13228Orientation.signs box13228_2_gram2_run0 0 0 4 8 (63039195157742) false = box13228_2_gram2_left := by decide +kernel

private def box13228_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram2_run0 0 0 4 8 (63039195157742) true).map Grid.toRows)
private def box13228_2_gram2_right : Option (Grid 12) := box13228_2_gram2_rightRows.map Grid.ofRows
private theorem box13228_2_gram2_right_eq : splitChild? row13228Orientation.signs box13228_2_gram2_run0 0 0 4 8 (63039195157742) true = box13228_2_gram2_right := by decide +kernel

private def box13228_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_2_gram2_left.bind (run row13228Orientation.signs 1 0x7084))).map Grid.toRows)
private def box13228_2_gram3_run0 : Option (Grid 12) := box13228_2_gram3_run0Rows.map Grid.ofRows
private theorem box13228_2_gram3_run0_eq : (box13228_2_gram2_left.bind (run row13228Orientation.signs 1 0x7084)) = box13228_2_gram3_run0 := by decide +kernel

private theorem box13228_2_gram3_run : box13228_2_gram2_left.bind (run row13228Orientation.signs 1 0x7084) = box13228_2_gram3_run0 :=
  box13228_2_gram3_run0_eq

private def box13228_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram3_run0 0 0 3 4 (56609496853904) false).map Grid.toRows)
private def box13228_2_gram3_left : Option (Grid 12) := box13228_2_gram3_leftRows.map Grid.ofRows
private theorem box13228_2_gram3_left_eq : splitChild? row13228Orientation.signs box13228_2_gram3_run0 0 0 3 4 (56609496853904) false = box13228_2_gram3_left := by decide +kernel

private def box13228_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram3_run0 0 0 3 4 (56609496853904) true).map Grid.toRows)
private def box13228_2_gram3_right : Option (Grid 12) := box13228_2_gram3_rightRows.map Grid.ofRows
private theorem box13228_2_gram3_right_eq : splitChild? row13228Orientation.signs box13228_2_gram3_run0 0 0 3 4 (56609496853904) true = box13228_2_gram3_right := by decide +kernel

private def box13228_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_2_gram3_left.bind (run row13228Orientation.signs 3 0x307440737043))).map Grid.toRows)
private def box13228_2_gram4_run0 : Option (Grid 12) := box13228_2_gram4_run0Rows.map Grid.ofRows
private theorem box13228_2_gram4_run0_eq : (box13228_2_gram3_left.bind (run row13228Orientation.signs 3 0x307440737043)) = box13228_2_gram4_run0 := by decide +kernel

private theorem box13228_2_gram4_run : box13228_2_gram3_left.bind (run row13228Orientation.signs 3 0x307440737043) = box13228_2_gram4_run0 :=
  box13228_2_gram4_run0_eq

def box13228_2_gram4 : Tree 12 := .close 3 0x307440737043
private theorem box13228_2_gram4_checked : box13228_2_gram4.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box13228_2_gram4_run (by decide +kernel)

private def box13228_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_2_gram3_right.bind (run row13228Orientation.signs 5 0x80738743804370434031))).map Grid.toRows)
private def box13228_2_gram5_run0 : Option (Grid 12) := box13228_2_gram5_run0Rows.map Grid.ofRows
private theorem box13228_2_gram5_run0_eq : (box13228_2_gram3_right.bind (run row13228Orientation.signs 5 0x80738743804370434031)) = box13228_2_gram5_run0 := by decide +kernel

private theorem box13228_2_gram5_run : box13228_2_gram3_right.bind (run row13228Orientation.signs 5 0x80738743804370434031) = box13228_2_gram5_run0 :=
  box13228_2_gram5_run0_eq

def box13228_2_gram5 : Tree 12 := .close 5 0x80738743804370434031
private theorem box13228_2_gram5_checked : box13228_2_gram5.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box13228_2_gram5_run (by decide +kernel)

def box13228_2_gram3 : Tree 12 := .split 1 0x7084 3 4 (56609496853904) box13228_2_gram4 box13228_2_gram5
private theorem box13228_2_gram3_checked : box13228_2_gram3.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box13228_2_gram3_run box13228_2_gram3_left_eq box13228_2_gram3_right_eq box13228_2_gram4_checked box13228_2_gram5_checked

private theorem box13228_2_gram6_run : box13228_2_gram2_right.bind (run row13228Orientation.signs 0 0x0) = box13228_2_gram2_right :=
  run_from_zero row13228Orientation.signs 0 box13228_2_gram2_right

private def box13228_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram2_right 0 0 3 4 (56609496853904) false).map Grid.toRows)
private def box13228_2_gram6_left : Option (Grid 12) := box13228_2_gram6_leftRows.map Grid.ofRows
private theorem box13228_2_gram6_left_eq : splitChild? row13228Orientation.signs box13228_2_gram2_right 0 0 3 4 (56609496853904) false = box13228_2_gram6_left := by decide +kernel

private def box13228_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram2_right 0 0 3 4 (56609496853904) true).map Grid.toRows)
private def box13228_2_gram6_right : Option (Grid 12) := box13228_2_gram6_rightRows.map Grid.ofRows
private theorem box13228_2_gram6_right_eq : splitChild? row13228Orientation.signs box13228_2_gram2_right 0 0 3 4 (56609496853904) true = box13228_2_gram6_right := by decide +kernel

private def box13228_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_2_gram6_left.bind (run row13228Orientation.signs 3 0xb3a4b374a374))).map Grid.toRows)
private def box13228_2_gram7_run0 : Option (Grid 12) := box13228_2_gram7_run0Rows.map Grid.ofRows
private theorem box13228_2_gram7_run0_eq : (box13228_2_gram6_left.bind (run row13228Orientation.signs 3 0xb3a4b374a374)) = box13228_2_gram7_run0 := by decide +kernel

private theorem box13228_2_gram7_run : box13228_2_gram6_left.bind (run row13228Orientation.signs 3 0xb3a4b374a374) = box13228_2_gram7_run0 :=
  box13228_2_gram7_run0_eq

def box13228_2_gram7 : Tree 12 := .close 3 0xb3a4b374a374
private theorem box13228_2_gram7_checked : box13228_2_gram7.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box13228_2_gram7_run (by decide +kernel)

private def box13228_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_2_gram6_right.bind (run row13228Orientation.signs 3 0x807470434031))).map Grid.toRows)
private def box13228_2_gram8_run0 : Option (Grid 12) := box13228_2_gram8_run0Rows.map Grid.ofRows
private theorem box13228_2_gram8_run0_eq : (box13228_2_gram6_right.bind (run row13228Orientation.signs 3 0x807470434031)) = box13228_2_gram8_run0 := by decide +kernel

private theorem box13228_2_gram8_run : box13228_2_gram6_right.bind (run row13228Orientation.signs 3 0x807470434031) = box13228_2_gram8_run0 :=
  box13228_2_gram8_run0_eq

def box13228_2_gram8 : Tree 12 := .close 3 0x807470434031
private theorem box13228_2_gram8_checked : box13228_2_gram8.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box13228_2_gram8_run (by decide +kernel)

def box13228_2_gram6 : Tree 12 := .split 0 0x0 3 4 (56609496853904) box13228_2_gram7 box13228_2_gram8
private theorem box13228_2_gram6_checked : box13228_2_gram6.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box13228_2_gram6_run box13228_2_gram6_left_eq box13228_2_gram6_right_eq box13228_2_gram7_checked box13228_2_gram8_checked

def box13228_2_gram2 : Tree 12 := .split 3 0xa3b7b3414031 4 8 (63039195157742) box13228_2_gram3 box13228_2_gram6
private theorem box13228_2_gram2_checked : box13228_2_gram2.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box13228_2_gram2_run box13228_2_gram2_left_eq box13228_2_gram2_right_eq box13228_2_gram3_checked box13228_2_gram6_checked

private def box13228_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_2_gram1_right.bind (run row13228Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13228_2_gram9_run0 : Option (Grid 12) := box13228_2_gram9_run0Rows.map Grid.ofRows
private theorem box13228_2_gram9_run0_eq : (box13228_2_gram1_right.bind (run row13228Orientation.signs 1 0x3041)) = box13228_2_gram9_run0 := by decide +kernel

private theorem box13228_2_gram9_run : box13228_2_gram1_right.bind (run row13228Orientation.signs 1 0x3041) = box13228_2_gram9_run0 :=
  box13228_2_gram9_run0_eq

def box13228_2_gram9 : Tree 12 := .close 1 0x3041
private theorem box13228_2_gram9_checked : box13228_2_gram9.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box13228_2_gram9_run (by decide +kernel)

def box13228_2_gram1 : Tree 12 := .split 0 0x0 3 4 (97465463783923) box13228_2_gram2 box13228_2_gram9
private theorem box13228_2_gram1_checked : box13228_2_gram1.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box13228_2_gram1_run box13228_2_gram1_left_eq box13228_2_gram1_right_eq box13228_2_gram2_checked box13228_2_gram9_checked

private theorem box13228_2_gram10_run : box13228_2_gram0_right.bind (run row13228Orientation.signs 0 0x0) = box13228_2_gram0_right :=
  run_from_zero row13228Orientation.signs 0 box13228_2_gram0_right

private def box13228_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram0_right 0 0 3 4 (97465463783923) false).map Grid.toRows)
private def box13228_2_gram10_left : Option (Grid 12) := box13228_2_gram10_leftRows.map Grid.ofRows
private theorem box13228_2_gram10_left_eq : splitChild? row13228Orientation.signs box13228_2_gram0_right 0 0 3 4 (97465463783923) false = box13228_2_gram10_left := by decide +kernel

private def box13228_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram0_right 0 0 3 4 (97465463783923) true).map Grid.toRows)
private def box13228_2_gram10_right : Option (Grid 12) := box13228_2_gram10_rightRows.map Grid.ofRows
private theorem box13228_2_gram10_right_eq : splitChild? row13228Orientation.signs box13228_2_gram0_right 0 0 3 4 (97465463783923) true = box13228_2_gram10_right := by decide +kernel

private def box13228_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_2_gram10_left.bind (run row13228Orientation.signs 2 0xa3b7b341))).map Grid.toRows)
private def box13228_2_gram11_run0 : Option (Grid 12) := box13228_2_gram11_run0Rows.map Grid.ofRows
private theorem box13228_2_gram11_run0_eq : (box13228_2_gram10_left.bind (run row13228Orientation.signs 2 0xa3b7b341)) = box13228_2_gram11_run0 := by decide +kernel

private theorem box13228_2_gram11_run : box13228_2_gram10_left.bind (run row13228Orientation.signs 2 0xa3b7b341) = box13228_2_gram11_run0 :=
  box13228_2_gram11_run0_eq

private def box13228_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram11_run0 0 0 4 8 (157610525625455) false).map Grid.toRows)
private def box13228_2_gram11_left : Option (Grid 12) := box13228_2_gram11_leftRows.map Grid.ofRows
private theorem box13228_2_gram11_left_eq : splitChild? row13228Orientation.signs box13228_2_gram11_run0 0 0 4 8 (157610525625455) false = box13228_2_gram11_left := by decide +kernel

private def box13228_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram11_run0 0 0 4 8 (157610525625455) true).map Grid.toRows)
private def box13228_2_gram11_right : Option (Grid 12) := box13228_2_gram11_rightRows.map Grid.ofRows
private theorem box13228_2_gram11_right_eq : splitChild? row13228Orientation.signs box13228_2_gram11_run0 0 0 4 8 (157610525625455) true = box13228_2_gram11_right := by decide +kernel

private theorem box13228_2_gram12_run : box13228_2_gram11_left.bind (run row13228Orientation.signs 0 0x0) = box13228_2_gram11_left :=
  run_from_zero row13228Orientation.signs 0 box13228_2_gram11_left

private def box13228_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram11_left 0 0 3 4 (56609496853904) false).map Grid.toRows)
private def box13228_2_gram12_left : Option (Grid 12) := box13228_2_gram12_leftRows.map Grid.ofRows
private theorem box13228_2_gram12_left_eq : splitChild? row13228Orientation.signs box13228_2_gram11_left 0 0 3 4 (56609496853904) false = box13228_2_gram12_left := by decide +kernel

private def box13228_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_2_gram11_left 0 0 3 4 (56609496853904) true).map Grid.toRows)
private def box13228_2_gram12_right : Option (Grid 12) := box13228_2_gram12_rightRows.map Grid.ofRows
private theorem box13228_2_gram12_right_eq : splitChild? row13228Orientation.signs box13228_2_gram11_left 0 0 3 4 (56609496853904) true = box13228_2_gram12_right := by decide +kernel

private def box13228_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_2_gram12_left.bind (run row13228Orientation.signs 3 0xb3a4a374b341))).map Grid.toRows)
private def box13228_2_gram13_run0 : Option (Grid 12) := box13228_2_gram13_run0Rows.map Grid.ofRows
private theorem box13228_2_gram13_run0_eq : (box13228_2_gram12_left.bind (run row13228Orientation.signs 3 0xb3a4a374b341)) = box13228_2_gram13_run0 := by decide +kernel

private theorem box13228_2_gram13_run : box13228_2_gram12_left.bind (run row13228Orientation.signs 3 0xb3a4a374b341) = box13228_2_gram13_run0 :=
  box13228_2_gram13_run0_eq

def box13228_2_gram13 : Tree 12 := .close 3 0xb3a4a374b341
private theorem box13228_2_gram13_checked : box13228_2_gram13.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box13228_2_gram13_run (by decide +kernel)

private def box13228_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_2_gram12_right.bind (run row13228Orientation.signs 22 0xa0969084a9b360a3a0738043a031403163a043ba63b9a3b7a3b463949384b374a0747043b341a04190414031))).map Grid.toRows)
private def box13228_2_gram14_run0 : Option (Grid 12) := box13228_2_gram14_run0Rows.map Grid.ofRows
private theorem box13228_2_gram14_run0_eq : (box13228_2_gram12_right.bind (run row13228Orientation.signs 22 0xa0969084a9b360a3a0738043a031403163a043ba63b9a3b7a3b463949384b374a0747043b341a04190414031)) = box13228_2_gram14_run0 := by decide +kernel

private theorem box13228_2_gram14_run : box13228_2_gram12_right.bind (run row13228Orientation.signs 22 0xa0969084a9b360a3a0738043a031403163a043ba63b9a3b7a3b463949384b374a0747043b341a04190414031) = box13228_2_gram14_run0 :=
  box13228_2_gram14_run0_eq

def box13228_2_gram14 : Tree 12 := .close 22 0xa0969084a9b360a3a0738043a031403163a043ba63b9a3b7a3b463949384b374a0747043b341a04190414031
private theorem box13228_2_gram14_checked : box13228_2_gram14.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box13228_2_gram14_run (by decide +kernel)

def box13228_2_gram12 : Tree 12 := .split 0 0x0 3 4 (56609496853904) box13228_2_gram13 box13228_2_gram14
private theorem box13228_2_gram12_checked : box13228_2_gram12.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box13228_2_gram12_run box13228_2_gram12_left_eq box13228_2_gram12_right_eq box13228_2_gram13_checked box13228_2_gram14_checked

private def box13228_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_2_gram11_right.bind (run row13228Orientation.signs 32 0x4031431043ba4098a3b7b3a790a680a6a894a394a074a9b370434071a03193b860a8a3b7b3a7a894a394a854a9b37043a03193b8a3b75486a0b470b4b31060b8b0869384b074403186b94398b894))).map Grid.toRows)
private def box13228_2_gram15_run0 : Option (Grid 12) := box13228_2_gram15_run0Rows.map Grid.ofRows
private theorem box13228_2_gram15_run0_eq : (box13228_2_gram11_right.bind (run row13228Orientation.signs 32 0x4031431043ba4098a3b7b3a790a680a6a894a394a074a9b370434071a03193b860a8a3b7b3a7a894a394a854a9b37043a03193b8a3b75486a0b470b4b31060b8b0869384b074403186b94398b894)) = box13228_2_gram15_run0 := by decide +kernel

private def box13228_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_2_gram15_run0.bind (run row13228Orientation.signs 7 0x4031431043ba4098a3b7b3a790a6))).map Grid.toRows)
private def box13228_2_gram15_run32 : Option (Grid 12) := box13228_2_gram15_run32Rows.map Grid.ofRows
private theorem box13228_2_gram15_run32_eq : (box13228_2_gram15_run0.bind (run row13228Orientation.signs 7 0x4031431043ba4098a3b7b3a790a6)) = box13228_2_gram15_run32 := by decide +kernel

private theorem box13228_2_gram15_run : box13228_2_gram11_right.bind (run row13228Orientation.signs 39 0x4031431043ba4098a3b7b3a790a680a6a894a394a074a9b370434071a03193b860a8a3b7b3a7a894a394a854a9b37043a03193b8a3b75486a0b470b4b31060b8b0869384b074403186b94398b894) = box13228_2_gram15_run32 :=
  run_from_eq row13228Orientation.signs 32 7 0x4031431043ba4098a3b7b3a790a680a6a894a394a074a9b370434071a03193b860a8a3b7b3a7a894a394a854a9b37043a03193b8a3b75486a0b470b4b31060b8b0869384b074403186b94398b894 box13228_2_gram15_run0_eq (box13228_2_gram15_run32_eq)

def box13228_2_gram15 : Tree 12 := .close 39 0x4031431043ba4098a3b7b3a790a680a6a894a394a074a9b370434071a03193b860a8a3b7b3a7a894a394a854a9b37043a03193b8a3b75486a0b470b4b31060b8b0869384b074403186b94398b894
private theorem box13228_2_gram15_checked : box13228_2_gram15.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box13228_2_gram15_run (by decide +kernel)

def box13228_2_gram11 : Tree 12 := .split 2 0xa3b7b341 4 8 (157610525625455) box13228_2_gram12 box13228_2_gram15
private theorem box13228_2_gram11_checked : box13228_2_gram11.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box13228_2_gram11_run box13228_2_gram11_left_eq box13228_2_gram11_right_eq box13228_2_gram12_checked box13228_2_gram15_checked

private def box13228_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_2_gram10_right.bind (run row13228Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13228_2_gram16_run0 : Option (Grid 12) := box13228_2_gram16_run0Rows.map Grid.ofRows
private theorem box13228_2_gram16_run0_eq : (box13228_2_gram10_right.bind (run row13228Orientation.signs 1 0x3041)) = box13228_2_gram16_run0 := by decide +kernel

private theorem box13228_2_gram16_run : box13228_2_gram10_right.bind (run row13228Orientation.signs 1 0x3041) = box13228_2_gram16_run0 :=
  box13228_2_gram16_run0_eq

def box13228_2_gram16 : Tree 12 := .close 1 0x3041
private theorem box13228_2_gram16_checked : box13228_2_gram16.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box13228_2_gram16_run (by decide +kernel)

def box13228_2_gram10 : Tree 12 := .split 0 0x0 3 4 (97465463783923) box13228_2_gram11 box13228_2_gram16
private theorem box13228_2_gram10_checked : box13228_2_gram10.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box13228_2_gram10_run box13228_2_gram10_left_eq box13228_2_gram10_right_eq box13228_2_gram11_checked box13228_2_gram16_checked

def box13228_2_gram0 : Tree 12 := .split 4 0xa1b4b174b041b1a7 4 8 (110324860391599) box13228_2_gram1 box13228_2_gram10
private theorem box13228_2_gram0_checked : box13228_2_gram0.checkToFrom row13228Orientation.signs (fun _ => false) box13228_2_start = true :=
  Tree.checkToFrom_split_eq box13228_2_gram0_run box13228_2_gram0_left_eq box13228_2_gram0_right_eq box13228_2_gram1_checked box13228_2_gram10_checked

def box13228_2 : CoherenceTree 12 := .box box13228_2_gram0

theorem box13228_2_checked : box13228_2.withAngles row13228Pattern row13228Orientation.signs row13228Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13228Pattern) (s := row13228Orientation.signs) (cuts := row13228Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box13228_2_gram0)
    box13228_2_start_eq box13228_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
