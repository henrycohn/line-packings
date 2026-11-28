module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12132 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12132_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12132Pattern row12132Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12132_1_start : Option (Grid 12) := box12132_1_startRows.map Grid.ofRows
private theorem box12132_1_start_eq : (some (angleStart row12132Pattern row12132Cuts (204157319045446, 204526754952379))) = box12132_1_start := by decide +kernel

private def box12132_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_start.bind (run row12132Orientation.signs 10 0x21303210a1942130321091a4a194403121305120))).map Grid.toRows)
private def box12132_1_gram0_run0 : Option (Grid 12) := box12132_1_gram0_run0Rows.map Grid.ofRows
private theorem box12132_1_gram0_run0_eq : (box12132_1_start.bind (run row12132Orientation.signs 10 0x21303210a1942130321091a4a194403121305120)) = box12132_1_gram0_run0 := by decide +kernel

private theorem box12132_1_gram0_run : box12132_1_start.bind (run row12132Orientation.signs 10 0x21303210a1942130321091a4a194403121305120) = box12132_1_gram0_run0 :=
  box12132_1_gram0_run0_eq

private def box12132_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram0_run0 0 0 1 5 (13362996438462) false).map Grid.toRows)
private def box12132_1_gram0_left : Option (Grid 12) := box12132_1_gram0_leftRows.map Grid.ofRows
private theorem box12132_1_gram0_left_eq : splitChild? row12132Orientation.signs box12132_1_gram0_run0 0 0 1 5 (13362996438462) false = box12132_1_gram0_left := by decide +kernel

private def box12132_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram0_run0 0 0 1 5 (13362996438462) true).map Grid.toRows)
private def box12132_1_gram0_right : Option (Grid 12) := box12132_1_gram0_rightRows.map Grid.ofRows
private theorem box12132_1_gram0_right_eq : splitChild? row12132Orientation.signs box12132_1_gram0_run0 0 0 1 5 (13362996438462) true = box12132_1_gram0_right := by decide +kernel

private theorem box12132_1_gram1_run : box12132_1_gram0_left.bind (run row12132Orientation.signs 0 0x0) = box12132_1_gram0_left :=
  run_from_zero row12132Orientation.signs 0 box12132_1_gram0_left

private def box12132_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram0_left 0 0 1 5 (-82218882818497) false).map Grid.toRows)
private def box12132_1_gram1_left : Option (Grid 12) := box12132_1_gram1_leftRows.map Grid.ofRows
private theorem box12132_1_gram1_left_eq : splitChild? row12132Orientation.signs box12132_1_gram0_left 0 0 1 5 (-82218882818497) false = box12132_1_gram1_left := by decide +kernel

private def box12132_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram0_left 0 0 1 5 (-82218882818497) true).map Grid.toRows)
private def box12132_1_gram1_right : Option (Grid 12) := box12132_1_gram1_rightRows.map Grid.ofRows
private theorem box12132_1_gram1_right_eq : splitChild? row12132Orientation.signs box12132_1_gram0_left 0 0 1 5 (-82218882818497) true = box12132_1_gram1_right := by decide +kernel

private theorem box12132_1_gram2_run : box12132_1_gram1_left.bind (run row12132Orientation.signs 0 0x0) = box12132_1_gram1_left :=
  run_from_zero row12132Orientation.signs 0 box12132_1_gram1_left

private def box12132_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram1_left 0 0 3 10 (-109603744591010) false).map Grid.toRows)
private def box12132_1_gram2_left : Option (Grid 12) := box12132_1_gram2_leftRows.map Grid.ofRows
private theorem box12132_1_gram2_left_eq : splitChild? row12132Orientation.signs box12132_1_gram1_left 0 0 3 10 (-109603744591010) false = box12132_1_gram2_left := by decide +kernel

private def box12132_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram1_left 0 0 3 10 (-109603744591010) true).map Grid.toRows)
private def box12132_1_gram2_right : Option (Grid 12) := box12132_1_gram2_rightRows.map Grid.ofRows
private theorem box12132_1_gram2_right_eq : splitChild? row12132Orientation.signs box12132_1_gram1_left 0 0 3 10 (-109603744591010) true = box12132_1_gram2_right := by decide +kernel

private theorem box12132_1_gram3_run : box12132_1_gram2_left.bind (run row12132Orientation.signs 0 0x0) = box12132_1_gram2_left :=
  run_from_zero row12132Orientation.signs 0 box12132_1_gram2_left

private def box12132_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram2_left 0 0 1 10 (66813915462665) false).map Grid.toRows)
private def box12132_1_gram3_left : Option (Grid 12) := box12132_1_gram3_leftRows.map Grid.ofRows
private theorem box12132_1_gram3_left_eq : splitChild? row12132Orientation.signs box12132_1_gram2_left 0 0 1 10 (66813915462665) false = box12132_1_gram3_left := by decide +kernel

private def box12132_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram2_left 0 0 1 10 (66813915462665) true).map Grid.toRows)
private def box12132_1_gram3_right : Option (Grid 12) := box12132_1_gram3_rightRows.map Grid.ofRows
private theorem box12132_1_gram3_right_eq : splitChild? row12132Orientation.signs box12132_1_gram2_left 0 0 1 10 (66813915462665) true = box12132_1_gram3_right := by decide +kernel

private def box12132_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1))).map Grid.toRows)
private def box12132_1_gram4_run0 : Option (Grid 12) := box12132_1_gram4_run0Rows.map Grid.ofRows
private theorem box12132_1_gram4_run0_eq : (box12132_1_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1)) = box12132_1_gram4_run0 := by decide +kernel

private theorem box12132_1_gram4_run : box12132_1_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1) = box12132_1_gram4_run0 :=
  box12132_1_gram4_run0_eq

private def box12132_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram4_run0 0 0 1 5 (-130009822446976) false).map Grid.toRows)
private def box12132_1_gram4_left : Option (Grid 12) := box12132_1_gram4_leftRows.map Grid.ofRows
private theorem box12132_1_gram4_left_eq : splitChild? row12132Orientation.signs box12132_1_gram4_run0 0 0 1 5 (-130009822446976) false = box12132_1_gram4_left := by decide +kernel

private def box12132_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram4_run0 0 0 1 5 (-130009822446976) true).map Grid.toRows)
private def box12132_1_gram4_right : Option (Grid 12) := box12132_1_gram4_rightRows.map Grid.ofRows
private theorem box12132_1_gram4_right_eq : splitChild? row12132Orientation.signs box12132_1_gram4_run0 0 0 1 5 (-130009822446976) true = box12132_1_gram4_right := by decide +kernel

private def box12132_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram4_left.bind (run row12132Orientation.signs 6 0x71a991a79754752121505410))).map Grid.toRows)
private def box12132_1_gram5_run0 : Option (Grid 12) := box12132_1_gram5_run0Rows.map Grid.ofRows
private theorem box12132_1_gram5_run0_eq : (box12132_1_gram4_left.bind (run row12132Orientation.signs 6 0x71a991a79754752121505410)) = box12132_1_gram5_run0 := by decide +kernel

private theorem box12132_1_gram5_run : box12132_1_gram4_left.bind (run row12132Orientation.signs 6 0x71a991a79754752121505410) = box12132_1_gram5_run0 :=
  box12132_1_gram5_run0_eq

def box12132_1_gram5 : Tree 12 := .close 6 0x71a991a79754752121505410
private theorem box12132_1_gram5_checked : box12132_1_gram5.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box12132_1_gram5_run (by decide +kernel)

private def box12132_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram4_right.bind (run row12132Orientation.signs 5 0x41a991a7a19797a19751))).map Grid.toRows)
private def box12132_1_gram6_run0 : Option (Grid 12) := box12132_1_gram6_run0Rows.map Grid.ofRows
private theorem box12132_1_gram6_run0_eq : (box12132_1_gram4_right.bind (run row12132Orientation.signs 5 0x41a991a7a19797a19751)) = box12132_1_gram6_run0 := by decide +kernel

private theorem box12132_1_gram6_run : box12132_1_gram4_right.bind (run row12132Orientation.signs 5 0x41a991a7a19797a19751) = box12132_1_gram6_run0 :=
  box12132_1_gram6_run0_eq

def box12132_1_gram6 : Tree 12 := .close 5 0x41a991a7a19797a19751
private theorem box12132_1_gram6_checked : box12132_1_gram6.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box12132_1_gram6_run (by decide +kernel)

def box12132_1_gram4 : Tree 12 := .split 4 0x5041403191a443a1 1 5 (-130009822446976) box12132_1_gram5 box12132_1_gram6
private theorem box12132_1_gram4_checked : box12132_1_gram4.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box12132_1_gram4_run box12132_1_gram4_left_eq box12132_1_gram4_right_eq box12132_1_gram5_checked box12132_1_gram6_checked

private def box12132_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram3_right.bind (run row12132Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12132_1_gram7_run0 : Option (Grid 12) := box12132_1_gram7_run0Rows.map Grid.ofRows
private theorem box12132_1_gram7_run0_eq : (box12132_1_gram3_right.bind (run row12132Orientation.signs 1 0x51a4)) = box12132_1_gram7_run0 := by decide +kernel

private theorem box12132_1_gram7_run : box12132_1_gram3_right.bind (run row12132Orientation.signs 1 0x51a4) = box12132_1_gram7_run0 :=
  box12132_1_gram7_run0_eq

def box12132_1_gram7 : Tree 12 := .close 1 0x51a4
private theorem box12132_1_gram7_checked : box12132_1_gram7.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box12132_1_gram7_run (by decide +kernel)

def box12132_1_gram3 : Tree 12 := .split 0 0x0 1 10 (66813915462665) box12132_1_gram4 box12132_1_gram7
private theorem box12132_1_gram3_checked : box12132_1_gram3.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box12132_1_gram3_run box12132_1_gram3_left_eq box12132_1_gram3_right_eq box12132_1_gram4_checked box12132_1_gram7_checked

private theorem box12132_1_gram8_run : box12132_1_gram2_right.bind (run row12132Orientation.signs 0 0x0) = box12132_1_gram2_right :=
  run_from_zero row12132Orientation.signs 0 box12132_1_gram2_right

private def box12132_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram2_right 0 0 1 10 (69267113675610) false).map Grid.toRows)
private def box12132_1_gram8_left : Option (Grid 12) := box12132_1_gram8_leftRows.map Grid.ofRows
private theorem box12132_1_gram8_left_eq : splitChild? row12132Orientation.signs box12132_1_gram2_right 0 0 1 10 (69267113675610) false = box12132_1_gram8_left := by decide +kernel

private def box12132_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram2_right 0 0 1 10 (69267113675610) true).map Grid.toRows)
private def box12132_1_gram8_right : Option (Grid 12) := box12132_1_gram8_rightRows.map Grid.ofRows
private theorem box12132_1_gram8_right_eq : splitChild? row12132Orientation.signs box12132_1_gram2_right 0 0 1 10 (69267113675610) true = box12132_1_gram8_right := by decide +kernel

private def box12132_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram8_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_1_gram9_run0 : Option (Grid 12) := box12132_1_gram9_run0Rows.map Grid.ofRows
private theorem box12132_1_gram9_run0_eq : (box12132_1_gram8_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_1_gram9_run0 := by decide +kernel

private theorem box12132_1_gram9_run : box12132_1_gram8_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_1_gram9_run0 :=
  box12132_1_gram9_run0_eq

private def box12132_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram9_run0 0 0 1 5 (-130009822446976) false).map Grid.toRows)
private def box12132_1_gram9_left : Option (Grid 12) := box12132_1_gram9_leftRows.map Grid.ofRows
private theorem box12132_1_gram9_left_eq : splitChild? row12132Orientation.signs box12132_1_gram9_run0 0 0 1 5 (-130009822446976) false = box12132_1_gram9_left := by decide +kernel

private def box12132_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram9_run0 0 0 1 5 (-130009822446976) true).map Grid.toRows)
private def box12132_1_gram9_right : Option (Grid 12) := box12132_1_gram9_rightRows.map Grid.ofRows
private theorem box12132_1_gram9_right_eq : splitChild? row12132Orientation.signs box12132_1_gram9_run0 0 0 1 5 (-130009822446976) true = box12132_1_gram9_right := by decide +kernel

private def box12132_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051))).map Grid.toRows)
private def box12132_1_gram10_run0 : Option (Grid 12) := box12132_1_gram10_run0Rows.map Grid.ofRows
private theorem box12132_1_gram10_run0_eq : (box12132_1_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051)) = box12132_1_gram10_run0 := by decide +kernel

private theorem box12132_1_gram10_run : box12132_1_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051) = box12132_1_gram10_run0 :=
  box12132_1_gram10_run0_eq

def box12132_1_gram10 : Tree 12 := .close 3 0x403143104051
private theorem box12132_1_gram10_checked : box12132_1_gram10.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box12132_1_gram10_run (by decide +kernel)

private def box12132_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram9_right.bind (run row12132Orientation.signs 5 0x41a991a7a19797a19751))).map Grid.toRows)
private def box12132_1_gram11_run0 : Option (Grid 12) := box12132_1_gram11_run0Rows.map Grid.ofRows
private theorem box12132_1_gram11_run0_eq : (box12132_1_gram9_right.bind (run row12132Orientation.signs 5 0x41a991a7a19797a19751)) = box12132_1_gram11_run0 := by decide +kernel

private theorem box12132_1_gram11_run : box12132_1_gram9_right.bind (run row12132Orientation.signs 5 0x41a991a7a19797a19751) = box12132_1_gram11_run0 :=
  box12132_1_gram11_run0_eq

def box12132_1_gram11 : Tree 12 := .close 5 0x41a991a7a19797a19751
private theorem box12132_1_gram11_checked : box12132_1_gram11.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box12132_1_gram11_run (by decide +kernel)

def box12132_1_gram9 : Tree 12 := .split 1 0x91a4 1 5 (-130009822446976) box12132_1_gram10 box12132_1_gram11
private theorem box12132_1_gram9_checked : box12132_1_gram9.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box12132_1_gram9_run box12132_1_gram9_left_eq box12132_1_gram9_right_eq box12132_1_gram10_checked box12132_1_gram11_checked

private def box12132_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram8_right.bind (run row12132Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12132_1_gram12_run0 : Option (Grid 12) := box12132_1_gram12_run0Rows.map Grid.ofRows
private theorem box12132_1_gram12_run0_eq : (box12132_1_gram8_right.bind (run row12132Orientation.signs 1 0x51a4)) = box12132_1_gram12_run0 := by decide +kernel

private theorem box12132_1_gram12_run : box12132_1_gram8_right.bind (run row12132Orientation.signs 1 0x51a4) = box12132_1_gram12_run0 :=
  box12132_1_gram12_run0_eq

def box12132_1_gram12 : Tree 12 := .close 1 0x51a4
private theorem box12132_1_gram12_checked : box12132_1_gram12.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box12132_1_gram12_run (by decide +kernel)

def box12132_1_gram8 : Tree 12 := .split 0 0x0 1 10 (69267113675610) box12132_1_gram9 box12132_1_gram12
private theorem box12132_1_gram8_checked : box12132_1_gram8.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box12132_1_gram8_run box12132_1_gram8_left_eq box12132_1_gram8_right_eq box12132_1_gram9_checked box12132_1_gram12_checked

def box12132_1_gram2 : Tree 12 := .split 0 0x0 3 10 (-109603744591010) box12132_1_gram3 box12132_1_gram8
private theorem box12132_1_gram2_checked : box12132_1_gram2.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box12132_1_gram2_run box12132_1_gram2_left_eq box12132_1_gram2_right_eq box12132_1_gram3_checked box12132_1_gram8_checked

private def box12132_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram1_right.bind (run row12132Orientation.signs 2 0x54719751))).map Grid.toRows)
private def box12132_1_gram13_run0 : Option (Grid 12) := box12132_1_gram13_run0Rows.map Grid.ofRows
private theorem box12132_1_gram13_run0_eq : (box12132_1_gram1_right.bind (run row12132Orientation.signs 2 0x54719751)) = box12132_1_gram13_run0 := by decide +kernel

private theorem box12132_1_gram13_run : box12132_1_gram1_right.bind (run row12132Orientation.signs 2 0x54719751) = box12132_1_gram13_run0 :=
  box12132_1_gram13_run0_eq

private def box12132_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram13_run0 0 0 3 10 (-109603744591010) false).map Grid.toRows)
private def box12132_1_gram13_left : Option (Grid 12) := box12132_1_gram13_leftRows.map Grid.ofRows
private theorem box12132_1_gram13_left_eq : splitChild? row12132Orientation.signs box12132_1_gram13_run0 0 0 3 10 (-109603744591010) false = box12132_1_gram13_left := by decide +kernel

private def box12132_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram13_run0 0 0 3 10 (-109603744591010) true).map Grid.toRows)
private def box12132_1_gram13_right : Option (Grid 12) := box12132_1_gram13_rightRows.map Grid.ofRows
private theorem box12132_1_gram13_right_eq : splitChild? row12132Orientation.signs box12132_1_gram13_run0 0 0 3 10 (-109603744591010) true = box12132_1_gram13_right := by decide +kernel

private theorem box12132_1_gram14_run : box12132_1_gram13_left.bind (run row12132Orientation.signs 0 0x0) = box12132_1_gram13_left :=
  run_from_zero row12132Orientation.signs 0 box12132_1_gram13_left

private def box12132_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram13_left 0 0 1 10 (80531042031328) false).map Grid.toRows)
private def box12132_1_gram14_left : Option (Grid 12) := box12132_1_gram14_leftRows.map Grid.ofRows
private theorem box12132_1_gram14_left_eq : splitChild? row12132Orientation.signs box12132_1_gram13_left 0 0 1 10 (80531042031328) false = box12132_1_gram14_left := by decide +kernel

private def box12132_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram13_left 0 0 1 10 (80531042031328) true).map Grid.toRows)
private def box12132_1_gram14_right : Option (Grid 12) := box12132_1_gram14_rightRows.map Grid.ofRows
private theorem box12132_1_gram14_right_eq : splitChild? row12132Orientation.signs box12132_1_gram13_left 0 0 1 10 (80531042031328) true = box12132_1_gram14_right := by decide +kernel

private def box12132_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram14_left.bind (run row12132Orientation.signs 7 0xa197a19497a1974171a991a791a4))).map Grid.toRows)
private def box12132_1_gram15_run0 : Option (Grid 12) := box12132_1_gram15_run0Rows.map Grid.ofRows
private theorem box12132_1_gram15_run0_eq : (box12132_1_gram14_left.bind (run row12132Orientation.signs 7 0xa197a19497a1974171a991a791a4)) = box12132_1_gram15_run0 := by decide +kernel

private theorem box12132_1_gram15_run : box12132_1_gram14_left.bind (run row12132Orientation.signs 7 0xa197a19497a1974171a991a791a4) = box12132_1_gram15_run0 :=
  box12132_1_gram15_run0_eq

def box12132_1_gram15 : Tree 12 := .close 7 0xa197a19497a1974171a991a791a4
private theorem box12132_1_gram15_checked : box12132_1_gram15.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box12132_1_gram15_run (by decide +kernel)

private def box12132_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram14_right.bind (run row12132Orientation.signs 6 0x715454a17591547191a451a4))).map Grid.toRows)
private def box12132_1_gram16_run0 : Option (Grid 12) := box12132_1_gram16_run0Rows.map Grid.ofRows
private theorem box12132_1_gram16_run0_eq : (box12132_1_gram14_right.bind (run row12132Orientation.signs 6 0x715454a17591547191a451a4)) = box12132_1_gram16_run0 := by decide +kernel

private theorem box12132_1_gram16_run : box12132_1_gram14_right.bind (run row12132Orientation.signs 6 0x715454a17591547191a451a4) = box12132_1_gram16_run0 :=
  box12132_1_gram16_run0_eq

def box12132_1_gram16 : Tree 12 := .close 6 0x715454a17591547191a451a4
private theorem box12132_1_gram16_checked : box12132_1_gram16.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box12132_1_gram16_run (by decide +kernel)

def box12132_1_gram14 : Tree 12 := .split 0 0x0 1 10 (80531042031328) box12132_1_gram15 box12132_1_gram16
private theorem box12132_1_gram14_checked : box12132_1_gram14.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box12132_1_gram14_run box12132_1_gram14_left_eq box12132_1_gram14_right_eq box12132_1_gram15_checked box12132_1_gram16_checked

private theorem box12132_1_gram17_run : box12132_1_gram13_right.bind (run row12132Orientation.signs 0 0x0) = box12132_1_gram13_right :=
  run_from_zero row12132Orientation.signs 0 box12132_1_gram13_right

private def box12132_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram13_right 0 0 1 10 (80531042031328) false).map Grid.toRows)
private def box12132_1_gram17_left : Option (Grid 12) := box12132_1_gram17_leftRows.map Grid.ofRows
private theorem box12132_1_gram17_left_eq : splitChild? row12132Orientation.signs box12132_1_gram13_right 0 0 1 10 (80531042031328) false = box12132_1_gram17_left := by decide +kernel

private def box12132_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram13_right 0 0 1 10 (80531042031328) true).map Grid.toRows)
private def box12132_1_gram17_right : Option (Grid 12) := box12132_1_gram17_rightRows.map Grid.ofRows
private theorem box12132_1_gram17_right_eq : splitChild? row12132Orientation.signs box12132_1_gram13_right 0 0 1 10 (80531042031328) true = box12132_1_gram17_right := by decide +kernel

private def box12132_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram17_left.bind (run row12132Orientation.signs 7 0xa197a19497a1974171a991a791a4))).map Grid.toRows)
private def box12132_1_gram18_run0 : Option (Grid 12) := box12132_1_gram18_run0Rows.map Grid.ofRows
private theorem box12132_1_gram18_run0_eq : (box12132_1_gram17_left.bind (run row12132Orientation.signs 7 0xa197a19497a1974171a991a791a4)) = box12132_1_gram18_run0 := by decide +kernel

private theorem box12132_1_gram18_run : box12132_1_gram17_left.bind (run row12132Orientation.signs 7 0xa197a19497a1974171a991a791a4) = box12132_1_gram18_run0 :=
  box12132_1_gram18_run0_eq

def box12132_1_gram18 : Tree 12 := .close 7 0xa197a19497a1974171a991a791a4
private theorem box12132_1_gram18_checked : box12132_1_gram18.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box12132_1_gram18_run (by decide +kernel)

private def box12132_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram17_right.bind (run row12132Orientation.signs 6 0x715454a17591547191a451a4))).map Grid.toRows)
private def box12132_1_gram19_run0 : Option (Grid 12) := box12132_1_gram19_run0Rows.map Grid.ofRows
private theorem box12132_1_gram19_run0_eq : (box12132_1_gram17_right.bind (run row12132Orientation.signs 6 0x715454a17591547191a451a4)) = box12132_1_gram19_run0 := by decide +kernel

private theorem box12132_1_gram19_run : box12132_1_gram17_right.bind (run row12132Orientation.signs 6 0x715454a17591547191a451a4) = box12132_1_gram19_run0 :=
  box12132_1_gram19_run0_eq

def box12132_1_gram19 : Tree 12 := .close 6 0x715454a17591547191a451a4
private theorem box12132_1_gram19_checked : box12132_1_gram19.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box12132_1_gram19_run (by decide +kernel)

def box12132_1_gram17 : Tree 12 := .split 0 0x0 1 10 (80531042031328) box12132_1_gram18 box12132_1_gram19
private theorem box12132_1_gram17_checked : box12132_1_gram17.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box12132_1_gram17_run box12132_1_gram17_left_eq box12132_1_gram17_right_eq box12132_1_gram18_checked box12132_1_gram19_checked

def box12132_1_gram13 : Tree 12 := .split 2 0x54719751 3 10 (-109603744591010) box12132_1_gram14 box12132_1_gram17
private theorem box12132_1_gram13_checked : box12132_1_gram13.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box12132_1_gram13_run box12132_1_gram13_left_eq box12132_1_gram13_right_eq box12132_1_gram14_checked box12132_1_gram17_checked

def box12132_1_gram1 : Tree 12 := .split 0 0x0 1 5 (-82218882818497) box12132_1_gram2 box12132_1_gram13
private theorem box12132_1_gram1_checked : box12132_1_gram1.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12132_1_gram1_run box12132_1_gram1_left_eq box12132_1_gram1_right_eq box12132_1_gram2_checked box12132_1_gram13_checked

private theorem box12132_1_gram20_run : box12132_1_gram0_right.bind (run row12132Orientation.signs 0 0x0) = box12132_1_gram0_right :=
  run_from_zero row12132Orientation.signs 0 box12132_1_gram0_right

private def box12132_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram0_right 0 0 1 5 (108944875695420) false).map Grid.toRows)
private def box12132_1_gram20_left : Option (Grid 12) := box12132_1_gram20_leftRows.map Grid.ofRows
private theorem box12132_1_gram20_left_eq : splitChild? row12132Orientation.signs box12132_1_gram0_right 0 0 1 5 (108944875695420) false = box12132_1_gram20_left := by decide +kernel

private def box12132_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram0_right 0 0 1 5 (108944875695420) true).map Grid.toRows)
private def box12132_1_gram20_right : Option (Grid 12) := box12132_1_gram20_rightRows.map Grid.ofRows
private theorem box12132_1_gram20_right_eq : splitChild? row12132Orientation.signs box12132_1_gram0_right 0 0 1 5 (108944875695420) true = box12132_1_gram20_right := by decide +kernel

private theorem box12132_1_gram21_run : box12132_1_gram20_left.bind (run row12132Orientation.signs 0 0x0) = box12132_1_gram20_left :=
  run_from_zero row12132Orientation.signs 0 box12132_1_gram20_left

private def box12132_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram20_left 0 0 3 10 (-109603744591010) false).map Grid.toRows)
private def box12132_1_gram21_left : Option (Grid 12) := box12132_1_gram21_leftRows.map Grid.ofRows
private theorem box12132_1_gram21_left_eq : splitChild? row12132Orientation.signs box12132_1_gram20_left 0 0 3 10 (-109603744591010) false = box12132_1_gram21_left := by decide +kernel

private def box12132_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram20_left 0 0 3 10 (-109603744591010) true).map Grid.toRows)
private def box12132_1_gram21_right : Option (Grid 12) := box12132_1_gram21_rightRows.map Grid.ofRows
private theorem box12132_1_gram21_right_eq : splitChild? row12132Orientation.signs box12132_1_gram20_left 0 0 3 10 (-109603744591010) true = box12132_1_gram21_right := by decide +kernel

private theorem box12132_1_gram22_run : box12132_1_gram21_left.bind (run row12132Orientation.signs 0 0x0) = box12132_1_gram21_left :=
  run_from_zero row12132Orientation.signs 0 box12132_1_gram21_left

private def box12132_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram21_left 0 0 1 10 (81845624984238) false).map Grid.toRows)
private def box12132_1_gram22_left : Option (Grid 12) := box12132_1_gram22_leftRows.map Grid.ofRows
private theorem box12132_1_gram22_left_eq : splitChild? row12132Orientation.signs box12132_1_gram21_left 0 0 1 10 (81845624984238) false = box12132_1_gram22_left := by decide +kernel

private def box12132_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram21_left 0 0 1 10 (81845624984238) true).map Grid.toRows)
private def box12132_1_gram22_right : Option (Grid 12) := box12132_1_gram22_rightRows.map Grid.ofRows
private theorem box12132_1_gram22_right_eq : splitChild? row12132Orientation.signs box12132_1_gram21_left 0 0 1 10 (81845624984238) true = box12132_1_gram22_right := by decide +kernel

private def box12132_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram22_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_1_gram23_run0 : Option (Grid 12) := box12132_1_gram23_run0Rows.map Grid.ofRows
private theorem box12132_1_gram23_run0_eq : (box12132_1_gram22_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_1_gram23_run0 := by decide +kernel

private theorem box12132_1_gram23_run : box12132_1_gram22_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_1_gram23_run0 :=
  box12132_1_gram23_run0_eq

private def box12132_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram23_run0 0 0 1 5 (61153936066941) false).map Grid.toRows)
private def box12132_1_gram23_left : Option (Grid 12) := box12132_1_gram23_leftRows.map Grid.ofRows
private theorem box12132_1_gram23_left_eq : splitChild? row12132Orientation.signs box12132_1_gram23_run0 0 0 1 5 (61153936066941) false = box12132_1_gram23_left := by decide +kernel

private def box12132_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram23_run0 0 0 1 5 (61153936066941) true).map Grid.toRows)
private def box12132_1_gram23_right : Option (Grid 12) := box12132_1_gram23_rightRows.map Grid.ofRows
private theorem box12132_1_gram23_right_eq : splitChild? row12132Orientation.signs box12132_1_gram23_run0 0 0 1 5 (61153936066941) true = box12132_1_gram23_right := by decide +kernel

private def box12132_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram23_left.bind (run row12132Orientation.signs 6 0x41a9a1759175517475a17591))).map Grid.toRows)
private def box12132_1_gram24_run0 : Option (Grid 12) := box12132_1_gram24_run0Rows.map Grid.ofRows
private theorem box12132_1_gram24_run0_eq : (box12132_1_gram23_left.bind (run row12132Orientation.signs 6 0x41a9a1759175517475a17591)) = box12132_1_gram24_run0 := by decide +kernel

private theorem box12132_1_gram24_run : box12132_1_gram23_left.bind (run row12132Orientation.signs 6 0x41a9a1759175517475a17591) = box12132_1_gram24_run0 :=
  box12132_1_gram24_run0_eq

def box12132_1_gram24 : Tree 12 := .close 6 0x41a9a1759175517475a17591
private theorem box12132_1_gram24_checked : box12132_1_gram24.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box12132_1_gram24_run (by decide +kernel)

private def box12132_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram23_right.bind (run row12132Orientation.signs 14 0x705275a172a1a25175312130321053a751a771a5754151a7754154a1))).map Grid.toRows)
private def box12132_1_gram25_run0 : Option (Grid 12) := box12132_1_gram25_run0Rows.map Grid.ofRows
private theorem box12132_1_gram25_run0_eq : (box12132_1_gram23_right.bind (run row12132Orientation.signs 14 0x705275a172a1a25175312130321053a751a771a5754151a7754154a1)) = box12132_1_gram25_run0 := by decide +kernel

private theorem box12132_1_gram25_run : box12132_1_gram23_right.bind (run row12132Orientation.signs 14 0x705275a172a1a25175312130321053a751a771a5754151a7754154a1) = box12132_1_gram25_run0 :=
  box12132_1_gram25_run0_eq

def box12132_1_gram25 : Tree 12 := .close 14 0x705275a172a1a25175312130321053a751a771a5754151a7754154a1
private theorem box12132_1_gram25_checked : box12132_1_gram25.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box12132_1_gram25_run (by decide +kernel)

def box12132_1_gram23 : Tree 12 := .split 1 0x91a4 1 5 (61153936066941) box12132_1_gram24 box12132_1_gram25
private theorem box12132_1_gram23_checked : box12132_1_gram23.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box12132_1_gram23_run box12132_1_gram23_left_eq box12132_1_gram23_right_eq box12132_1_gram24_checked box12132_1_gram25_checked

private def box12132_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram22_right.bind (run row12132Orientation.signs 6 0x735275a153a7a194759191a4))).map Grid.toRows)
private def box12132_1_gram26_run0 : Option (Grid 12) := box12132_1_gram26_run0Rows.map Grid.ofRows
private theorem box12132_1_gram26_run0_eq : (box12132_1_gram22_right.bind (run row12132Orientation.signs 6 0x735275a153a7a194759191a4)) = box12132_1_gram26_run0 := by decide +kernel

private theorem box12132_1_gram26_run : box12132_1_gram22_right.bind (run row12132Orientation.signs 6 0x735275a153a7a194759191a4) = box12132_1_gram26_run0 :=
  box12132_1_gram26_run0_eq

def box12132_1_gram26 : Tree 12 := .close 6 0x735275a153a7a194759191a4
private theorem box12132_1_gram26_checked : box12132_1_gram26.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box12132_1_gram26_run (by decide +kernel)

def box12132_1_gram22 : Tree 12 := .split 0 0x0 1 10 (81845624984238) box12132_1_gram23 box12132_1_gram26
private theorem box12132_1_gram22_checked : box12132_1_gram22.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box12132_1_gram22_run box12132_1_gram22_left_eq box12132_1_gram22_right_eq box12132_1_gram23_checked box12132_1_gram26_checked

private theorem box12132_1_gram27_run : box12132_1_gram21_right.bind (run row12132Orientation.signs 0 0x0) = box12132_1_gram21_right :=
  run_from_zero row12132Orientation.signs 0 box12132_1_gram21_right

private def box12132_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram21_right 0 0 1 10 (81845624984238) false).map Grid.toRows)
private def box12132_1_gram27_left : Option (Grid 12) := box12132_1_gram27_leftRows.map Grid.ofRows
private theorem box12132_1_gram27_left_eq : splitChild? row12132Orientation.signs box12132_1_gram21_right 0 0 1 10 (81845624984238) false = box12132_1_gram27_left := by decide +kernel

private def box12132_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram21_right 0 0 1 10 (81845624984238) true).map Grid.toRows)
private def box12132_1_gram27_right : Option (Grid 12) := box12132_1_gram27_rightRows.map Grid.ofRows
private theorem box12132_1_gram27_right_eq : splitChild? row12132Orientation.signs box12132_1_gram21_right 0 0 1 10 (81845624984238) true = box12132_1_gram27_right := by decide +kernel

private def box12132_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram27_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_1_gram28_run0 : Option (Grid 12) := box12132_1_gram28_run0Rows.map Grid.ofRows
private theorem box12132_1_gram28_run0_eq : (box12132_1_gram27_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_1_gram28_run0 := by decide +kernel

private theorem box12132_1_gram28_run : box12132_1_gram27_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_1_gram28_run0 :=
  box12132_1_gram28_run0_eq

private def box12132_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram28_run0 0 0 1 5 (61153936066941) false).map Grid.toRows)
private def box12132_1_gram28_left : Option (Grid 12) := box12132_1_gram28_leftRows.map Grid.ofRows
private theorem box12132_1_gram28_left_eq : splitChild? row12132Orientation.signs box12132_1_gram28_run0 0 0 1 5 (61153936066941) false = box12132_1_gram28_left := by decide +kernel

private def box12132_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram28_run0 0 0 1 5 (61153936066941) true).map Grid.toRows)
private def box12132_1_gram28_right : Option (Grid 12) := box12132_1_gram28_rightRows.map Grid.ofRows
private theorem box12132_1_gram28_right_eq : splitChild? row12132Orientation.signs box12132_1_gram28_run0 0 0 1 5 (61153936066941) true = box12132_1_gram28_right := by decide +kernel

private def box12132_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram28_left.bind (run row12132Orientation.signs 6 0x41a9a1759175517475a17591))).map Grid.toRows)
private def box12132_1_gram29_run0 : Option (Grid 12) := box12132_1_gram29_run0Rows.map Grid.ofRows
private theorem box12132_1_gram29_run0_eq : (box12132_1_gram28_left.bind (run row12132Orientation.signs 6 0x41a9a1759175517475a17591)) = box12132_1_gram29_run0 := by decide +kernel

private theorem box12132_1_gram29_run : box12132_1_gram28_left.bind (run row12132Orientation.signs 6 0x41a9a1759175517475a17591) = box12132_1_gram29_run0 :=
  box12132_1_gram29_run0_eq

def box12132_1_gram29 : Tree 12 := .close 6 0x41a9a1759175517475a17591
private theorem box12132_1_gram29_checked : box12132_1_gram29.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box12132_1_gram29_run (by decide +kernel)

private def box12132_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram28_right.bind (run row12132Orientation.signs 13 0x705275a172a1a251754151a771a521a554a1754151a7754154a1))).map Grid.toRows)
private def box12132_1_gram30_run0 : Option (Grid 12) := box12132_1_gram30_run0Rows.map Grid.ofRows
private theorem box12132_1_gram30_run0_eq : (box12132_1_gram28_right.bind (run row12132Orientation.signs 13 0x705275a172a1a251754151a771a521a554a1754151a7754154a1)) = box12132_1_gram30_run0 := by decide +kernel

private theorem box12132_1_gram30_run : box12132_1_gram28_right.bind (run row12132Orientation.signs 13 0x705275a172a1a251754151a771a521a554a1754151a7754154a1) = box12132_1_gram30_run0 :=
  box12132_1_gram30_run0_eq

def box12132_1_gram30 : Tree 12 := .close 13 0x705275a172a1a251754151a771a521a554a1754151a7754154a1
private theorem box12132_1_gram30_checked : box12132_1_gram30.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box12132_1_gram30_run (by decide +kernel)

def box12132_1_gram28 : Tree 12 := .split 1 0x91a4 1 5 (61153936066941) box12132_1_gram29 box12132_1_gram30
private theorem box12132_1_gram28_checked : box12132_1_gram28.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box12132_1_gram28_run box12132_1_gram28_left_eq box12132_1_gram28_right_eq box12132_1_gram29_checked box12132_1_gram30_checked

private def box12132_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram27_right.bind (run row12132Orientation.signs 8 0x51a77195a19497a191a4a194759191a4))).map Grid.toRows)
private def box12132_1_gram31_run0 : Option (Grid 12) := box12132_1_gram31_run0Rows.map Grid.ofRows
private theorem box12132_1_gram31_run0_eq : (box12132_1_gram27_right.bind (run row12132Orientation.signs 8 0x51a77195a19497a191a4a194759191a4)) = box12132_1_gram31_run0 := by decide +kernel

private theorem box12132_1_gram31_run : box12132_1_gram27_right.bind (run row12132Orientation.signs 8 0x51a77195a19497a191a4a194759191a4) = box12132_1_gram31_run0 :=
  box12132_1_gram31_run0_eq

def box12132_1_gram31 : Tree 12 := .close 8 0x51a77195a19497a191a4a194759191a4
private theorem box12132_1_gram31_checked : box12132_1_gram31.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box12132_1_gram31_run (by decide +kernel)

def box12132_1_gram27 : Tree 12 := .split 0 0x0 1 10 (81845624984238) box12132_1_gram28 box12132_1_gram31
private theorem box12132_1_gram27_checked : box12132_1_gram27.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram21_right = true :=
  Tree.checkToFrom_split_eq box12132_1_gram27_run box12132_1_gram27_left_eq box12132_1_gram27_right_eq box12132_1_gram28_checked box12132_1_gram31_checked

def box12132_1_gram21 : Tree 12 := .split 0 0x0 3 10 (-109603744591010) box12132_1_gram22 box12132_1_gram27
private theorem box12132_1_gram21_checked : box12132_1_gram21.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box12132_1_gram21_run box12132_1_gram21_left_eq box12132_1_gram21_right_eq box12132_1_gram22_checked box12132_1_gram27_checked

private theorem box12132_1_gram32_run : box12132_1_gram20_right.bind (run row12132Orientation.signs 0 0x0) = box12132_1_gram20_right :=
  run_from_zero row12132Orientation.signs 0 box12132_1_gram20_right

private def box12132_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram20_right 0 0 3 10 (-109603744591010) false).map Grid.toRows)
private def box12132_1_gram32_left : Option (Grid 12) := box12132_1_gram32_leftRows.map Grid.ofRows
private theorem box12132_1_gram32_left_eq : splitChild? row12132Orientation.signs box12132_1_gram20_right 0 0 3 10 (-109603744591010) false = box12132_1_gram32_left := by decide +kernel

private def box12132_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram20_right 0 0 3 10 (-109603744591010) true).map Grid.toRows)
private def box12132_1_gram32_right : Option (Grid 12) := box12132_1_gram32_rightRows.map Grid.ofRows
private theorem box12132_1_gram32_right_eq : splitChild? row12132Orientation.signs box12132_1_gram20_right 0 0 3 10 (-109603744591010) true = box12132_1_gram32_right := by decide +kernel

private theorem box12132_1_gram33_run : box12132_1_gram32_left.bind (run row12132Orientation.signs 0 0x0) = box12132_1_gram32_left :=
  run_from_zero row12132Orientation.signs 0 box12132_1_gram32_left

private def box12132_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram32_left 0 0 1 10 (81845624984238) false).map Grid.toRows)
private def box12132_1_gram33_left : Option (Grid 12) := box12132_1_gram33_leftRows.map Grid.ofRows
private theorem box12132_1_gram33_left_eq : splitChild? row12132Orientation.signs box12132_1_gram32_left 0 0 1 10 (81845624984238) false = box12132_1_gram33_left := by decide +kernel

private def box12132_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram32_left 0 0 1 10 (81845624984238) true).map Grid.toRows)
private def box12132_1_gram33_right : Option (Grid 12) := box12132_1_gram33_rightRows.map Grid.ofRows
private theorem box12132_1_gram33_right_eq : splitChild? row12132Orientation.signs box12132_1_gram32_left 0 0 1 10 (81845624984238) true = box12132_1_gram33_right := by decide +kernel

private def box12132_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram33_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5))).map Grid.toRows)
private def box12132_1_gram34_run0 : Option (Grid 12) := box12132_1_gram34_run0Rows.map Grid.ofRows
private theorem box12132_1_gram34_run0_eq : (box12132_1_gram33_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5)) = box12132_1_gram34_run0 := by decide +kernel

private theorem box12132_1_gram34_run : box12132_1_gram33_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5) = box12132_1_gram34_run0 :=
  box12132_1_gram34_run0_eq

private def box12132_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram34_run0 0 0 1 5 (156735815323899) false).map Grid.toRows)
private def box12132_1_gram34_left : Option (Grid 12) := box12132_1_gram34_leftRows.map Grid.ofRows
private theorem box12132_1_gram34_left_eq : splitChild? row12132Orientation.signs box12132_1_gram34_run0 0 0 1 5 (156735815323899) false = box12132_1_gram34_left := by decide +kernel

private def box12132_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram34_run0 0 0 1 5 (156735815323899) true).map Grid.toRows)
private def box12132_1_gram34_right : Option (Grid 12) := box12132_1_gram34_rightRows.map Grid.ofRows
private theorem box12132_1_gram34_right_eq : splitChild? row12132Orientation.signs box12132_1_gram34_run0 0 0 1 5 (156735815323899) true = box12132_1_gram34_right := by decide +kernel

private def box12132_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram34_left.bind (run row12132Orientation.signs 13 0x4273724343a2437242a14271a251425172312130321021a5a251))).map Grid.toRows)
private def box12132_1_gram35_run0 : Option (Grid 12) := box12132_1_gram35_run0Rows.map Grid.ofRows
private theorem box12132_1_gram35_run0_eq : (box12132_1_gram34_left.bind (run row12132Orientation.signs 13 0x4273724343a2437242a14271a251425172312130321021a5a251)) = box12132_1_gram35_run0 := by decide +kernel

private theorem box12132_1_gram35_run : box12132_1_gram34_left.bind (run row12132Orientation.signs 13 0x4273724343a2437242a14271a251425172312130321021a5a251) = box12132_1_gram35_run0 :=
  box12132_1_gram35_run0_eq

def box12132_1_gram35 : Tree 12 := .close 13 0x4273724343a2437242a14271a251425172312130321021a5a251
private theorem box12132_1_gram35_checked : box12132_1_gram35.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box12132_1_gram35_run (by decide +kernel)

private def box12132_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram34_right.bind (run row12132Orientation.signs 8 0x21a5a285a85121308210321081a52153))).map Grid.toRows)
private def box12132_1_gram36_run0 : Option (Grid 12) := box12132_1_gram36_run0Rows.map Grid.ofRows
private theorem box12132_1_gram36_run0_eq : (box12132_1_gram34_right.bind (run row12132Orientation.signs 8 0x21a5a285a85121308210321081a52153)) = box12132_1_gram36_run0 := by decide +kernel

private theorem box12132_1_gram36_run : box12132_1_gram34_right.bind (run row12132Orientation.signs 8 0x21a5a285a85121308210321081a52153) = box12132_1_gram36_run0 :=
  box12132_1_gram36_run0_eq

def box12132_1_gram36 : Tree 12 := .close 8 0x21a5a285a85121308210321081a52153
private theorem box12132_1_gram36_checked : box12132_1_gram36.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box12132_1_gram36_run (by decide +kernel)

def box12132_1_gram34 : Tree 12 := .split 5 0x213032102130321021a5 1 5 (156735815323899) box12132_1_gram35 box12132_1_gram36
private theorem box12132_1_gram34_checked : box12132_1_gram34.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box12132_1_gram34_run box12132_1_gram34_left_eq box12132_1_gram34_right_eq box12132_1_gram35_checked box12132_1_gram36_checked

private def box12132_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram33_right.bind (run row12132Orientation.signs 20 0x917591a4a19475a37593513297a193a1a37153212130321053a721a591a4a194759193a791a4a371))).map Grid.toRows)
private def box12132_1_gram37_run0 : Option (Grid 12) := box12132_1_gram37_run0Rows.map Grid.ofRows
private theorem box12132_1_gram37_run0_eq : (box12132_1_gram33_right.bind (run row12132Orientation.signs 20 0x917591a4a19475a37593513297a193a1a37153212130321053a721a591a4a194759193a791a4a371)) = box12132_1_gram37_run0 := by decide +kernel

private theorem box12132_1_gram37_run : box12132_1_gram33_right.bind (run row12132Orientation.signs 20 0x917591a4a19475a37593513297a193a1a37153212130321053a721a591a4a194759193a791a4a371) = box12132_1_gram37_run0 :=
  box12132_1_gram37_run0_eq

def box12132_1_gram37 : Tree 12 := .close 20 0x917591a4a19475a37593513297a193a1a37153212130321053a721a591a4a194759193a791a4a371
private theorem box12132_1_gram37_checked : box12132_1_gram37.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box12132_1_gram37_run (by decide +kernel)

def box12132_1_gram33 : Tree 12 := .split 0 0x0 1 10 (81845624984238) box12132_1_gram34 box12132_1_gram37
private theorem box12132_1_gram33_checked : box12132_1_gram33.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box12132_1_gram33_run box12132_1_gram33_left_eq box12132_1_gram33_right_eq box12132_1_gram34_checked box12132_1_gram37_checked

private def box12132_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram32_right.bind (run row12132Orientation.signs 1 0x93a7))).map Grid.toRows)
private def box12132_1_gram38_run0 : Option (Grid 12) := box12132_1_gram38_run0Rows.map Grid.ofRows
private theorem box12132_1_gram38_run0_eq : (box12132_1_gram32_right.bind (run row12132Orientation.signs 1 0x93a7)) = box12132_1_gram38_run0 := by decide +kernel

private theorem box12132_1_gram38_run : box12132_1_gram32_right.bind (run row12132Orientation.signs 1 0x93a7) = box12132_1_gram38_run0 :=
  box12132_1_gram38_run0_eq

private def box12132_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram38_run0 0 0 1 10 (81845624984238) false).map Grid.toRows)
private def box12132_1_gram38_left : Option (Grid 12) := box12132_1_gram38_leftRows.map Grid.ofRows
private theorem box12132_1_gram38_left_eq : splitChild? row12132Orientation.signs box12132_1_gram38_run0 0 0 1 10 (81845624984238) false = box12132_1_gram38_left := by decide +kernel

private def box12132_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram38_run0 0 0 1 10 (81845624984238) true).map Grid.toRows)
private def box12132_1_gram38_right : Option (Grid 12) := box12132_1_gram38_rightRows.map Grid.ofRows
private theorem box12132_1_gram38_right_eq : splitChild? row12132Orientation.signs box12132_1_gram38_run0 0 0 1 10 (81845624984238) true = box12132_1_gram38_right := by decide +kernel

private def box12132_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram38_left.bind (run row12132Orientation.signs 3 0x2130321021a5))).map Grid.toRows)
private def box12132_1_gram39_run0 : Option (Grid 12) := box12132_1_gram39_run0Rows.map Grid.ofRows
private theorem box12132_1_gram39_run0_eq : (box12132_1_gram38_left.bind (run row12132Orientation.signs 3 0x2130321021a5)) = box12132_1_gram39_run0 := by decide +kernel

private theorem box12132_1_gram39_run : box12132_1_gram38_left.bind (run row12132Orientation.signs 3 0x2130321021a5) = box12132_1_gram39_run0 :=
  box12132_1_gram39_run0_eq

private def box12132_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram39_run0 0 0 1 5 (156735815323899) false).map Grid.toRows)
private def box12132_1_gram39_left : Option (Grid 12) := box12132_1_gram39_leftRows.map Grid.ofRows
private theorem box12132_1_gram39_left_eq : splitChild? row12132Orientation.signs box12132_1_gram39_run0 0 0 1 5 (156735815323899) false = box12132_1_gram39_left := by decide +kernel

private def box12132_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_1_gram39_run0 0 0 1 5 (156735815323899) true).map Grid.toRows)
private def box12132_1_gram39_right : Option (Grid 12) := box12132_1_gram39_rightRows.map Grid.ofRows
private theorem box12132_1_gram39_right_eq : splitChild? row12132Orientation.signs box12132_1_gram39_run0 0 0 1 5 (156735815323899) true = box12132_1_gram39_right := by decide +kernel

private def box12132_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram39_left.bind (run row12132Orientation.signs 7 0x32a1a251a2312130321021a5a251))).map Grid.toRows)
private def box12132_1_gram40_run0 : Option (Grid 12) := box12132_1_gram40_run0Rows.map Grid.ofRows
private theorem box12132_1_gram40_run0_eq : (box12132_1_gram39_left.bind (run row12132Orientation.signs 7 0x32a1a251a2312130321021a5a251)) = box12132_1_gram40_run0 := by decide +kernel

private theorem box12132_1_gram40_run : box12132_1_gram39_left.bind (run row12132Orientation.signs 7 0x32a1a251a2312130321021a5a251) = box12132_1_gram40_run0 :=
  box12132_1_gram40_run0_eq

def box12132_1_gram40 : Tree 12 := .close 7 0x32a1a251a2312130321021a5a251
private theorem box12132_1_gram40_checked : box12132_1_gram40.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram39_left = true :=
  Tree.checkToFrom_close_eq box12132_1_gram40_run (by decide +kernel)

private def box12132_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram39_right.bind (run row12132Orientation.signs 6 0x21a5a2535321213032102153))).map Grid.toRows)
private def box12132_1_gram41_run0 : Option (Grid 12) := box12132_1_gram41_run0Rows.map Grid.ofRows
private theorem box12132_1_gram41_run0_eq : (box12132_1_gram39_right.bind (run row12132Orientation.signs 6 0x21a5a2535321213032102153)) = box12132_1_gram41_run0 := by decide +kernel

private theorem box12132_1_gram41_run : box12132_1_gram39_right.bind (run row12132Orientation.signs 6 0x21a5a2535321213032102153) = box12132_1_gram41_run0 :=
  box12132_1_gram41_run0_eq

def box12132_1_gram41 : Tree 12 := .close 6 0x21a5a2535321213032102153
private theorem box12132_1_gram41_checked : box12132_1_gram41.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram39_right = true :=
  Tree.checkToFrom_close_eq box12132_1_gram41_run (by decide +kernel)

def box12132_1_gram39 : Tree 12 := .split 3 0x2130321021a5 1 5 (156735815323899) box12132_1_gram40 box12132_1_gram41
private theorem box12132_1_gram39_checked : box12132_1_gram39.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram38_left = true :=
  Tree.checkToFrom_split_eq box12132_1_gram39_run box12132_1_gram39_left_eq box12132_1_gram39_right_eq box12132_1_gram40_checked box12132_1_gram41_checked

private def box12132_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_1_gram38_right.bind (run row12132Orientation.signs 20 0x75327591539172913291923121309210321093a797a193a190312130321021a591a4a19493a191a4))).map Grid.toRows)
private def box12132_1_gram42_run0 : Option (Grid 12) := box12132_1_gram42_run0Rows.map Grid.ofRows
private theorem box12132_1_gram42_run0_eq : (box12132_1_gram38_right.bind (run row12132Orientation.signs 20 0x75327591539172913291923121309210321093a797a193a190312130321021a591a4a19493a191a4)) = box12132_1_gram42_run0 := by decide +kernel

private theorem box12132_1_gram42_run : box12132_1_gram38_right.bind (run row12132Orientation.signs 20 0x75327591539172913291923121309210321093a797a193a190312130321021a591a4a19493a191a4) = box12132_1_gram42_run0 :=
  box12132_1_gram42_run0_eq

def box12132_1_gram42 : Tree 12 := .close 20 0x75327591539172913291923121309210321093a797a193a190312130321021a591a4a19493a191a4
private theorem box12132_1_gram42_checked : box12132_1_gram42.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box12132_1_gram42_run (by decide +kernel)

def box12132_1_gram38 : Tree 12 := .split 1 0x93a7 1 10 (81845624984238) box12132_1_gram39 box12132_1_gram42
private theorem box12132_1_gram38_checked : box12132_1_gram38.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box12132_1_gram38_run box12132_1_gram38_left_eq box12132_1_gram38_right_eq box12132_1_gram39_checked box12132_1_gram42_checked

def box12132_1_gram32 : Tree 12 := .split 0 0x0 3 10 (-109603744591010) box12132_1_gram33 box12132_1_gram38
private theorem box12132_1_gram32_checked : box12132_1_gram32.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box12132_1_gram32_run box12132_1_gram32_left_eq box12132_1_gram32_right_eq box12132_1_gram33_checked box12132_1_gram38_checked

def box12132_1_gram20 : Tree 12 := .split 0 0x0 1 5 (108944875695420) box12132_1_gram21 box12132_1_gram32
private theorem box12132_1_gram20_checked : box12132_1_gram20.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12132_1_gram20_run box12132_1_gram20_left_eq box12132_1_gram20_right_eq box12132_1_gram21_checked box12132_1_gram32_checked

def box12132_1_gram0 : Tree 12 := .split 10 0x21303210a1942130321091a4a194403121305120 1 5 (13362996438462) box12132_1_gram1 box12132_1_gram20
private theorem box12132_1_gram0_checked : box12132_1_gram0.checkToFrom row12132Orientation.signs (fun _ => false) box12132_1_start = true :=
  Tree.checkToFrom_split_eq box12132_1_gram0_run box12132_1_gram0_left_eq box12132_1_gram0_right_eq box12132_1_gram1_checked box12132_1_gram20_checked

def box12132_1 : CoherenceTree 12 := .box box12132_1_gram0

theorem box12132_1_checked : box12132_1.withAngles row12132Pattern row12132Orientation.signs row12132Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12132Pattern) (s := row12132Orientation.signs) (cuts := row12132Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12132_1_gram0)
    box12132_1_start_eq box12132_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
