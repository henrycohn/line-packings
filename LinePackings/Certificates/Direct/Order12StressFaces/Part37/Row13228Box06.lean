module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13228 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13228_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13228Pattern row13228Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box13228_6_start : Option (Grid 12) := box13228_6_startRows.map Grid.ofRows
private theorem box13228_6_start_eq : (some (angleStart row13228Pattern row13228Cuts (206004498580110, 206373934487043))) = box13228_6_start := by decide +kernel

private def box13228_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_start.bind (run row13228Orientation.signs 4 0x61baa1b4b174b1a7))).map Grid.toRows)
private def box13228_6_gram0_run0 : Option (Grid 12) := box13228_6_gram0_run0Rows.map Grid.ofRows
private theorem box13228_6_gram0_run0_eq : (box13228_6_start.bind (run row13228Orientation.signs 4 0x61baa1b4b174b1a7)) = box13228_6_gram0_run0 := by decide +kernel

private theorem box13228_6_gram0_run : box13228_6_start.bind (run row13228Orientation.signs 4 0x61baa1b4b174b1a7) = box13228_6_gram0_run0 :=
  box13228_6_gram0_run0_eq

private def box13228_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram0_run0 0 0 4 8 (113219021286510) false).map Grid.toRows)
private def box13228_6_gram0_left : Option (Grid 12) := box13228_6_gram0_leftRows.map Grid.ofRows
private theorem box13228_6_gram0_left_eq : splitChild? row13228Orientation.signs box13228_6_gram0_run0 0 0 4 8 (113219021286510) false = box13228_6_gram0_left := by decide +kernel

private def box13228_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram0_run0 0 0 4 8 (113219021286510) true).map Grid.toRows)
private def box13228_6_gram0_right : Option (Grid 12) := box13228_6_gram0_rightRows.map Grid.ofRows
private theorem box13228_6_gram0_right_eq : splitChild? row13228Orientation.signs box13228_6_gram0_run0 0 0 4 8 (113219021286510) true = box13228_6_gram0_right := by decide +kernel

private theorem box13228_6_gram1_run : box13228_6_gram0_left.bind (run row13228Orientation.signs 0 0x0) = box13228_6_gram0_left :=
  run_from_zero row13228Orientation.signs 0 box13228_6_gram0_left

private def box13228_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram0_left 0 0 3 4 (97678721363548) false).map Grid.toRows)
private def box13228_6_gram1_left : Option (Grid 12) := box13228_6_gram1_leftRows.map Grid.ofRows
private theorem box13228_6_gram1_left_eq : splitChild? row13228Orientation.signs box13228_6_gram0_left 0 0 3 4 (97678721363548) false = box13228_6_gram1_left := by decide +kernel

private def box13228_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram0_left 0 0 3 4 (97678721363548) true).map Grid.toRows)
private def box13228_6_gram1_right : Option (Grid 12) := box13228_6_gram1_rightRows.map Grid.ofRows
private theorem box13228_6_gram1_right_eq : splitChild? row13228Orientation.signs box13228_6_gram0_left 0 0 3 4 (97678721363548) true = box13228_6_gram1_right := by decide +kernel

private def box13228_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_gram1_left.bind (run row13228Orientation.signs 2 0xa3b74031))).map Grid.toRows)
private def box13228_6_gram2_run0 : Option (Grid 12) := box13228_6_gram2_run0Rows.map Grid.ofRows
private theorem box13228_6_gram2_run0_eq : (box13228_6_gram1_left.bind (run row13228Orientation.signs 2 0xa3b74031)) = box13228_6_gram2_run0 := by decide +kernel

private theorem box13228_6_gram2_run : box13228_6_gram1_left.bind (run row13228Orientation.signs 2 0xa3b74031) = box13228_6_gram2_run0 :=
  box13228_6_gram2_run0_eq

private def box13228_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram2_run0 0 0 4 8 (66641564686244) false).map Grid.toRows)
private def box13228_6_gram2_left : Option (Grid 12) := box13228_6_gram2_leftRows.map Grid.ofRows
private theorem box13228_6_gram2_left_eq : splitChild? row13228Orientation.signs box13228_6_gram2_run0 0 0 4 8 (66641564686244) false = box13228_6_gram2_left := by decide +kernel

private def box13228_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram2_run0 0 0 4 8 (66641564686244) true).map Grid.toRows)
private def box13228_6_gram2_right : Option (Grid 12) := box13228_6_gram2_rightRows.map Grid.ofRows
private theorem box13228_6_gram2_right_eq : splitChild? row13228Orientation.signs box13228_6_gram2_run0 0 0 4 8 (66641564686244) true = box13228_6_gram2_right := by decide +kernel

private def box13228_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_gram2_left.bind (run row13228Orientation.signs 1 0x7084))).map Grid.toRows)
private def box13228_6_gram3_run0 : Option (Grid 12) := box13228_6_gram3_run0Rows.map Grid.ofRows
private theorem box13228_6_gram3_run0_eq : (box13228_6_gram2_left.bind (run row13228Orientation.signs 1 0x7084)) = box13228_6_gram3_run0 := by decide +kernel

private theorem box13228_6_gram3_run : box13228_6_gram2_left.bind (run row13228Orientation.signs 1 0x7084) = box13228_6_gram3_run0 :=
  box13228_6_gram3_run0_eq

private def box13228_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram3_run0 0 0 3 4 (58871414724763) false).map Grid.toRows)
private def box13228_6_gram3_left : Option (Grid 12) := box13228_6_gram3_leftRows.map Grid.ofRows
private theorem box13228_6_gram3_left_eq : splitChild? row13228Orientation.signs box13228_6_gram3_run0 0 0 3 4 (58871414724763) false = box13228_6_gram3_left := by decide +kernel

private def box13228_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram3_run0 0 0 3 4 (58871414724763) true).map Grid.toRows)
private def box13228_6_gram3_right : Option (Grid 12) := box13228_6_gram3_rightRows.map Grid.ofRows
private theorem box13228_6_gram3_right_eq : splitChild? row13228Orientation.signs box13228_6_gram3_run0 0 0 3 4 (58871414724763) true = box13228_6_gram3_right := by decide +kernel

private def box13228_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_gram3_left.bind (run row13228Orientation.signs 3 0x307470434031))).map Grid.toRows)
private def box13228_6_gram4_run0 : Option (Grid 12) := box13228_6_gram4_run0Rows.map Grid.ofRows
private theorem box13228_6_gram4_run0_eq : (box13228_6_gram3_left.bind (run row13228Orientation.signs 3 0x307470434031)) = box13228_6_gram4_run0 := by decide +kernel

private theorem box13228_6_gram4_run : box13228_6_gram3_left.bind (run row13228Orientation.signs 3 0x307470434031) = box13228_6_gram4_run0 :=
  box13228_6_gram4_run0_eq

def box13228_6_gram4 : Tree 12 := .close 3 0x307470434031
private theorem box13228_6_gram4_checked : box13228_6_gram4.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box13228_6_gram4_run (by decide +kernel)

private def box13228_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_gram3_right.bind (run row13228Orientation.signs 7 0x1083817380738743814370434031))).map Grid.toRows)
private def box13228_6_gram5_run0 : Option (Grid 12) := box13228_6_gram5_run0Rows.map Grid.ofRows
private theorem box13228_6_gram5_run0_eq : (box13228_6_gram3_right.bind (run row13228Orientation.signs 7 0x1083817380738743814370434031)) = box13228_6_gram5_run0 := by decide +kernel

private theorem box13228_6_gram5_run : box13228_6_gram3_right.bind (run row13228Orientation.signs 7 0x1083817380738743814370434031) = box13228_6_gram5_run0 :=
  box13228_6_gram5_run0_eq

def box13228_6_gram5 : Tree 12 := .close 7 0x1083817380738743814370434031
private theorem box13228_6_gram5_checked : box13228_6_gram5.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box13228_6_gram5_run (by decide +kernel)

def box13228_6_gram3 : Tree 12 := .split 1 0x7084 3 4 (58871414724763) box13228_6_gram4 box13228_6_gram5
private theorem box13228_6_gram3_checked : box13228_6_gram3.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box13228_6_gram3_run box13228_6_gram3_left_eq box13228_6_gram3_right_eq box13228_6_gram4_checked box13228_6_gram5_checked

private theorem box13228_6_gram6_run : box13228_6_gram2_right.bind (run row13228Orientation.signs 0 0x0) = box13228_6_gram2_right :=
  run_from_zero row13228Orientation.signs 0 box13228_6_gram2_right

private def box13228_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram2_right 0 0 3 4 (58871414724763) false).map Grid.toRows)
private def box13228_6_gram6_left : Option (Grid 12) := box13228_6_gram6_leftRows.map Grid.ofRows
private theorem box13228_6_gram6_left_eq : splitChild? row13228Orientation.signs box13228_6_gram2_right 0 0 3 4 (58871414724763) false = box13228_6_gram6_left := by decide +kernel

private def box13228_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram2_right 0 0 3 4 (58871414724763) true).map Grid.toRows)
private def box13228_6_gram6_right : Option (Grid 12) := box13228_6_gram6_rightRows.map Grid.ofRows
private theorem box13228_6_gram6_right_eq : splitChild? row13228Orientation.signs box13228_6_gram2_right 0 0 3 4 (58871414724763) true = box13228_6_gram6_right := by decide +kernel

private def box13228_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_gram6_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341))).map Grid.toRows)
private def box13228_6_gram7_run0 : Option (Grid 12) := box13228_6_gram7_run0Rows.map Grid.ofRows
private theorem box13228_6_gram7_run0_eq : (box13228_6_gram6_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341)) = box13228_6_gram7_run0 := by decide +kernel

private theorem box13228_6_gram7_run : box13228_6_gram6_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341) = box13228_6_gram7_run0 :=
  box13228_6_gram7_run0_eq

def box13228_6_gram7 : Tree 12 := .close 5 0xa3b7b3a7a3b4b374b341
private theorem box13228_6_gram7_checked : box13228_6_gram7.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box13228_6_gram7_run (by decide +kernel)

private def box13228_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_gram6_right.bind (run row13228Orientation.signs 4 0x8374874387404031))).map Grid.toRows)
private def box13228_6_gram8_run0 : Option (Grid 12) := box13228_6_gram8_run0Rows.map Grid.ofRows
private theorem box13228_6_gram8_run0_eq : (box13228_6_gram6_right.bind (run row13228Orientation.signs 4 0x8374874387404031)) = box13228_6_gram8_run0 := by decide +kernel

private theorem box13228_6_gram8_run : box13228_6_gram6_right.bind (run row13228Orientation.signs 4 0x8374874387404031) = box13228_6_gram8_run0 :=
  box13228_6_gram8_run0_eq

def box13228_6_gram8 : Tree 12 := .close 4 0x8374874387404031
private theorem box13228_6_gram8_checked : box13228_6_gram8.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box13228_6_gram8_run (by decide +kernel)

def box13228_6_gram6 : Tree 12 := .split 0 0x0 3 4 (58871414724763) box13228_6_gram7 box13228_6_gram8
private theorem box13228_6_gram6_checked : box13228_6_gram6.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box13228_6_gram6_run box13228_6_gram6_left_eq box13228_6_gram6_right_eq box13228_6_gram7_checked box13228_6_gram8_checked

def box13228_6_gram2 : Tree 12 := .split 2 0xa3b74031 4 8 (66641564686244) box13228_6_gram3 box13228_6_gram6
private theorem box13228_6_gram2_checked : box13228_6_gram2.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box13228_6_gram2_run box13228_6_gram2_left_eq box13228_6_gram2_right_eq box13228_6_gram3_checked box13228_6_gram6_checked

private def box13228_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_gram1_right.bind (run row13228Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13228_6_gram9_run0 : Option (Grid 12) := box13228_6_gram9_run0Rows.map Grid.ofRows
private theorem box13228_6_gram9_run0_eq : (box13228_6_gram1_right.bind (run row13228Orientation.signs 1 0x3041)) = box13228_6_gram9_run0 := by decide +kernel

private theorem box13228_6_gram9_run : box13228_6_gram1_right.bind (run row13228Orientation.signs 1 0x3041) = box13228_6_gram9_run0 :=
  box13228_6_gram9_run0_eq

def box13228_6_gram9 : Tree 12 := .close 1 0x3041
private theorem box13228_6_gram9_checked : box13228_6_gram9.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box13228_6_gram9_run (by decide +kernel)

def box13228_6_gram1 : Tree 12 := .split 0 0x0 3 4 (97678721363548) box13228_6_gram2 box13228_6_gram9
private theorem box13228_6_gram1_checked : box13228_6_gram1.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box13228_6_gram1_run box13228_6_gram1_left_eq box13228_6_gram1_right_eq box13228_6_gram2_checked box13228_6_gram9_checked

private theorem box13228_6_gram10_run : box13228_6_gram0_right.bind (run row13228Orientation.signs 0 0x0) = box13228_6_gram0_right :=
  run_from_zero row13228Orientation.signs 0 box13228_6_gram0_right

private def box13228_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram0_right 0 0 3 4 (97678721363548) false).map Grid.toRows)
private def box13228_6_gram10_left : Option (Grid 12) := box13228_6_gram10_leftRows.map Grid.ofRows
private theorem box13228_6_gram10_left_eq : splitChild? row13228Orientation.signs box13228_6_gram0_right 0 0 3 4 (97678721363548) false = box13228_6_gram10_left := by decide +kernel

private def box13228_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram0_right 0 0 3 4 (97678721363548) true).map Grid.toRows)
private def box13228_6_gram10_right : Option (Grid 12) := box13228_6_gram10_rightRows.map Grid.ofRows
private theorem box13228_6_gram10_right_eq : splitChild? row13228Orientation.signs box13228_6_gram0_right 0 0 3 4 (97678721363548) true = box13228_6_gram10_right := by decide +kernel

private def box13228_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_gram10_left.bind (run row13228Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box13228_6_gram11_run0 : Option (Grid 12) := box13228_6_gram11_run0Rows.map Grid.ofRows
private theorem box13228_6_gram11_run0_eq : (box13228_6_gram10_left.bind (run row13228Orientation.signs 1 0xa3b7)) = box13228_6_gram11_run0 := by decide +kernel

private theorem box13228_6_gram11_run : box13228_6_gram10_left.bind (run row13228Orientation.signs 1 0xa3b7) = box13228_6_gram11_run0 :=
  box13228_6_gram11_run0_eq

private def box13228_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram11_run0 0 0 4 8 (159796477886776) false).map Grid.toRows)
private def box13228_6_gram11_left : Option (Grid 12) := box13228_6_gram11_leftRows.map Grid.ofRows
private theorem box13228_6_gram11_left_eq : splitChild? row13228Orientation.signs box13228_6_gram11_run0 0 0 4 8 (159796477886776) false = box13228_6_gram11_left := by decide +kernel

private def box13228_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram11_run0 0 0 4 8 (159796477886776) true).map Grid.toRows)
private def box13228_6_gram11_right : Option (Grid 12) := box13228_6_gram11_rightRows.map Grid.ofRows
private theorem box13228_6_gram11_right_eq : splitChild? row13228Orientation.signs box13228_6_gram11_run0 0 0 4 8 (159796477886776) true = box13228_6_gram11_right := by decide +kernel

private theorem box13228_6_gram12_run : box13228_6_gram11_left.bind (run row13228Orientation.signs 0 0x0) = box13228_6_gram11_left :=
  run_from_zero row13228Orientation.signs 0 box13228_6_gram11_left

private def box13228_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram11_left 0 0 3 4 (58871414724763) false).map Grid.toRows)
private def box13228_6_gram12_left : Option (Grid 12) := box13228_6_gram12_leftRows.map Grid.ofRows
private theorem box13228_6_gram12_left_eq : splitChild? row13228Orientation.signs box13228_6_gram11_left 0 0 3 4 (58871414724763) false = box13228_6_gram12_left := by decide +kernel

private def box13228_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram11_left 0 0 3 4 (58871414724763) true).map Grid.toRows)
private def box13228_6_gram12_right : Option (Grid 12) := box13228_6_gram12_rightRows.map Grid.ofRows
private theorem box13228_6_gram12_right_eq : splitChild? row13228Orientation.signs box13228_6_gram11_left 0 0 3 4 (58871414724763) true = box13228_6_gram12_right := by decide +kernel

private def box13228_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_gram12_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341))).map Grid.toRows)
private def box13228_6_gram13_run0 : Option (Grid 12) := box13228_6_gram13_run0Rows.map Grid.ofRows
private theorem box13228_6_gram13_run0_eq : (box13228_6_gram12_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341)) = box13228_6_gram13_run0 := by decide +kernel

private theorem box13228_6_gram13_run : box13228_6_gram12_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341) = box13228_6_gram13_run0 :=
  box13228_6_gram13_run0_eq

def box13228_6_gram13 : Tree 12 := .close 5 0xa3b7b3a7a3b4b374b341
private theorem box13228_6_gram13_checked : box13228_6_gram13.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box13228_6_gram13_run (by decide +kernel)

private def box13228_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_gram12_right.bind (run row13228Orientation.signs 7 0xa3b7b3a7a374a3b7a3b4b374b341))).map Grid.toRows)
private def box13228_6_gram14_run0 : Option (Grid 12) := box13228_6_gram14_run0Rows.map Grid.ofRows
private theorem box13228_6_gram14_run0_eq : (box13228_6_gram12_right.bind (run row13228Orientation.signs 7 0xa3b7b3a7a374a3b7a3b4b374b341)) = box13228_6_gram14_run0 := by decide +kernel

private theorem box13228_6_gram14_run : box13228_6_gram12_right.bind (run row13228Orientation.signs 7 0xa3b7b3a7a374a3b7a3b4b374b341) = box13228_6_gram14_run0 :=
  box13228_6_gram14_run0_eq

def box13228_6_gram14 : Tree 12 := .close 7 0xa3b7b3a7a374a3b7a3b4b374b341
private theorem box13228_6_gram14_checked : box13228_6_gram14.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box13228_6_gram14_run (by decide +kernel)

def box13228_6_gram12 : Tree 12 := .split 0 0x0 3 4 (58871414724763) box13228_6_gram13 box13228_6_gram14
private theorem box13228_6_gram12_checked : box13228_6_gram12.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box13228_6_gram12_run box13228_6_gram12_left_eq box13228_6_gram12_right_eq box13228_6_gram13_checked box13228_6_gram14_checked

private def box13228_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_gram11_right.bind (run row13228Orientation.signs 10 0xa85463a1a94186b961b954984398b89491848143))).map Grid.toRows)
private def box13228_6_gram15_run0 : Option (Grid 12) := box13228_6_gram15_run0Rows.map Grid.ofRows
private theorem box13228_6_gram15_run0_eq : (box13228_6_gram11_right.bind (run row13228Orientation.signs 10 0xa85463a1a94186b961b954984398b89491848143)) = box13228_6_gram15_run0 := by decide +kernel

private theorem box13228_6_gram15_run : box13228_6_gram11_right.bind (run row13228Orientation.signs 10 0xa85463a1a94186b961b954984398b89491848143) = box13228_6_gram15_run0 :=
  box13228_6_gram15_run0_eq

private def box13228_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram15_run0 0 0 3 4 (62231603837619) false).map Grid.toRows)
private def box13228_6_gram15_left : Option (Grid 12) := box13228_6_gram15_leftRows.map Grid.ofRows
private theorem box13228_6_gram15_left_eq : splitChild? row13228Orientation.signs box13228_6_gram15_run0 0 0 3 4 (62231603837619) false = box13228_6_gram15_left := by decide +kernel

private def box13228_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_6_gram15_run0 0 0 3 4 (62231603837619) true).map Grid.toRows)
private def box13228_6_gram15_right : Option (Grid 12) := box13228_6_gram15_rightRows.map Grid.ofRows
private theorem box13228_6_gram15_right_eq : splitChild? row13228Orientation.signs box13228_6_gram15_run0 0 0 3 4 (62231603837619) true = box13228_6_gram15_right := by decide +kernel

private def box13228_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_gram15_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341))).map Grid.toRows)
private def box13228_6_gram16_run0 : Option (Grid 12) := box13228_6_gram16_run0Rows.map Grid.ofRows
private theorem box13228_6_gram16_run0_eq : (box13228_6_gram15_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341)) = box13228_6_gram16_run0 := by decide +kernel

private theorem box13228_6_gram16_run : box13228_6_gram15_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341) = box13228_6_gram16_run0 :=
  box13228_6_gram16_run0_eq

def box13228_6_gram16 : Tree 12 := .close 5 0xa3b7b3a7a3b4b374b341
private theorem box13228_6_gram16_checked : box13228_6_gram16.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box13228_6_gram16_run (by decide +kernel)

private def box13228_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_gram15_right.bind (run row13228Orientation.signs 24 0xa063605265a1a03163a0613063b993b860b861a8a3b7a3b451b4a894b374b074a074507451837043b341b041a0414031))).map Grid.toRows)
private def box13228_6_gram17_run0 : Option (Grid 12) := box13228_6_gram17_run0Rows.map Grid.ofRows
private theorem box13228_6_gram17_run0_eq : (box13228_6_gram15_right.bind (run row13228Orientation.signs 24 0xa063605265a1a03163a0613063b993b860b861a8a3b7a3b451b4a894b374b074a074507451837043b341b041a0414031)) = box13228_6_gram17_run0 := by decide +kernel

private theorem box13228_6_gram17_run : box13228_6_gram15_right.bind (run row13228Orientation.signs 24 0xa063605265a1a03163a0613063b993b860b861a8a3b7a3b451b4a894b374b074a074507451837043b341b041a0414031) = box13228_6_gram17_run0 :=
  box13228_6_gram17_run0_eq

def box13228_6_gram17 : Tree 12 := .close 24 0xa063605265a1a03163a0613063b993b860b861a8a3b7a3b451b4a894b374b074a074507451837043b341b041a0414031
private theorem box13228_6_gram17_checked : box13228_6_gram17.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box13228_6_gram17_run (by decide +kernel)

def box13228_6_gram15 : Tree 12 := .split 10 0xa85463a1a94186b961b954984398b89491848143 3 4 (62231603837619) box13228_6_gram16 box13228_6_gram17
private theorem box13228_6_gram15_checked : box13228_6_gram15.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box13228_6_gram15_run box13228_6_gram15_left_eq box13228_6_gram15_right_eq box13228_6_gram16_checked box13228_6_gram17_checked

def box13228_6_gram11 : Tree 12 := .split 1 0xa3b7 4 8 (159796477886776) box13228_6_gram12 box13228_6_gram15
private theorem box13228_6_gram11_checked : box13228_6_gram11.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box13228_6_gram11_run box13228_6_gram11_left_eq box13228_6_gram11_right_eq box13228_6_gram12_checked box13228_6_gram15_checked

private def box13228_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_6_gram10_right.bind (run row13228Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13228_6_gram18_run0 : Option (Grid 12) := box13228_6_gram18_run0Rows.map Grid.ofRows
private theorem box13228_6_gram18_run0_eq : (box13228_6_gram10_right.bind (run row13228Orientation.signs 1 0x3041)) = box13228_6_gram18_run0 := by decide +kernel

private theorem box13228_6_gram18_run : box13228_6_gram10_right.bind (run row13228Orientation.signs 1 0x3041) = box13228_6_gram18_run0 :=
  box13228_6_gram18_run0_eq

def box13228_6_gram18 : Tree 12 := .close 1 0x3041
private theorem box13228_6_gram18_checked : box13228_6_gram18.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box13228_6_gram18_run (by decide +kernel)

def box13228_6_gram10 : Tree 12 := .split 0 0x0 3 4 (97678721363548) box13228_6_gram11 box13228_6_gram18
private theorem box13228_6_gram10_checked : box13228_6_gram10.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box13228_6_gram10_run box13228_6_gram10_left_eq box13228_6_gram10_right_eq box13228_6_gram11_checked box13228_6_gram18_checked

def box13228_6_gram0 : Tree 12 := .split 4 0x61baa1b4b174b1a7 4 8 (113219021286510) box13228_6_gram1 box13228_6_gram10
private theorem box13228_6_gram0_checked : box13228_6_gram0.checkToFrom row13228Orientation.signs (fun _ => false) box13228_6_start = true :=
  Tree.checkToFrom_split_eq box13228_6_gram0_run box13228_6_gram0_left_eq box13228_6_gram0_right_eq box13228_6_gram1_checked box13228_6_gram10_checked

def box13228_6 : CoherenceTree 12 := .box box13228_6_gram0

theorem box13228_6_checked : box13228_6.withAngles row13228Pattern row13228Orientation.signs row13228Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13228Pattern) (s := row13228Orientation.signs) (cuts := row13228Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box13228_6_gram0)
    box13228_6_start_eq box13228_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
