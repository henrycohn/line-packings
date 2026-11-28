module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12132 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12132_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12132Pattern row12132Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12132_5_start : Option (Grid 12) := box12132_5_startRows.map Grid.ofRows
private theorem box12132_5_start_eq : (some (angleStart row12132Pattern row12132Cuts (205635062673177, 206004498580110))) = box12132_5_start := by decide +kernel

private def box12132_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_start.bind (run row12132Orientation.signs 6 0x21303210a194213091a451a4))).map Grid.toRows)
private def box12132_5_gram0_run0 : Option (Grid 12) := box12132_5_gram0_run0Rows.map Grid.ofRows
private theorem box12132_5_gram0_run0_eq : (box12132_5_start.bind (run row12132Orientation.signs 6 0x21303210a194213091a451a4)) = box12132_5_gram0_run0 := by decide +kernel

private theorem box12132_5_gram0_run : box12132_5_start.bind (run row12132Orientation.signs 6 0x21303210a194213091a451a4) = box12132_5_gram0_run0 :=
  box12132_5_gram0_run0_eq

private def box12132_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram0_run0 0 0 1 5 (16393582202388) false).map Grid.toRows)
private def box12132_5_gram0_left : Option (Grid 12) := box12132_5_gram0_leftRows.map Grid.ofRows
private theorem box12132_5_gram0_left_eq : splitChild? row12132Orientation.signs box12132_5_gram0_run0 0 0 1 5 (16393582202388) false = box12132_5_gram0_left := by decide +kernel

private def box12132_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram0_run0 0 0 1 5 (16393582202388) true).map Grid.toRows)
private def box12132_5_gram0_right : Option (Grid 12) := box12132_5_gram0_rightRows.map Grid.ofRows
private theorem box12132_5_gram0_right_eq : splitChild? row12132Orientation.signs box12132_5_gram0_run0 0 0 1 5 (16393582202388) true = box12132_5_gram0_right := by decide +kernel

private theorem box12132_5_gram1_run : box12132_5_gram0_left.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram0_left :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram0_left

private def box12132_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram0_left 0 0 1 5 (-78411875986473) false).map Grid.toRows)
private def box12132_5_gram1_left : Option (Grid 12) := box12132_5_gram1_leftRows.map Grid.ofRows
private theorem box12132_5_gram1_left_eq : splitChild? row12132Orientation.signs box12132_5_gram0_left 0 0 1 5 (-78411875986473) false = box12132_5_gram1_left := by decide +kernel

private def box12132_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram0_left 0 0 1 5 (-78411875986473) true).map Grid.toRows)
private def box12132_5_gram1_right : Option (Grid 12) := box12132_5_gram1_rightRows.map Grid.ofRows
private theorem box12132_5_gram1_right_eq : splitChild? row12132Orientation.signs box12132_5_gram0_left 0 0 1 5 (-78411875986473) true = box12132_5_gram1_right := by decide +kernel

private def box12132_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram1_left.bind (run row12132Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box12132_5_gram2_run0 : Option (Grid 12) := box12132_5_gram2_run0Rows.map Grid.ofRows
private theorem box12132_5_gram2_run0_eq : (box12132_5_gram1_left.bind (run row12132Orientation.signs 1 0x75a1)) = box12132_5_gram2_run0 := by decide +kernel

private theorem box12132_5_gram2_run : box12132_5_gram1_left.bind (run row12132Orientation.signs 1 0x75a1) = box12132_5_gram2_run0 :=
  box12132_5_gram2_run0_eq

private def box12132_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram2_run0 0 0 3 10 (-112494026408898) false).map Grid.toRows)
private def box12132_5_gram2_left : Option (Grid 12) := box12132_5_gram2_leftRows.map Grid.ofRows
private theorem box12132_5_gram2_left_eq : splitChild? row12132Orientation.signs box12132_5_gram2_run0 0 0 3 10 (-112494026408898) false = box12132_5_gram2_left := by decide +kernel

private def box12132_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram2_run0 0 0 3 10 (-112494026408898) true).map Grid.toRows)
private def box12132_5_gram2_right : Option (Grid 12) := box12132_5_gram2_rightRows.map Grid.ofRows
private theorem box12132_5_gram2_right_eq : splitChild? row12132Orientation.signs box12132_5_gram2_run0 0 0 3 10 (-112494026408898) true = box12132_5_gram2_right := by decide +kernel

private theorem box12132_5_gram3_run : box12132_5_gram2_left.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram2_left :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram2_left

private def box12132_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram2_left 0 0 1 10 (69374416574323) false).map Grid.toRows)
private def box12132_5_gram3_left : Option (Grid 12) := box12132_5_gram3_leftRows.map Grid.ofRows
private theorem box12132_5_gram3_left_eq : splitChild? row12132Orientation.signs box12132_5_gram2_left 0 0 1 10 (69374416574323) false = box12132_5_gram3_left := by decide +kernel

private def box12132_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram2_left 0 0 1 10 (69374416574323) true).map Grid.toRows)
private def box12132_5_gram3_right : Option (Grid 12) := box12132_5_gram3_rightRows.map Grid.ofRows
private theorem box12132_5_gram3_right_eq : splitChild? row12132Orientation.signs box12132_5_gram2_left 0 0 1 10 (69374416574323) true = box12132_5_gram3_right := by decide +kernel

private def box12132_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1))).map Grid.toRows)
private def box12132_5_gram4_run0 : Option (Grid 12) := box12132_5_gram4_run0Rows.map Grid.ofRows
private theorem box12132_5_gram4_run0_eq : (box12132_5_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1)) = box12132_5_gram4_run0 := by decide +kernel

private theorem box12132_5_gram4_run : box12132_5_gram3_left.bind (run row12132Orientation.signs 4 0x5041403191a443a1) = box12132_5_gram4_run0 :=
  box12132_5_gram4_run0_eq

private def box12132_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram4_run0 0 0 1 5 (-125814605080903) false).map Grid.toRows)
private def box12132_5_gram4_left : Option (Grid 12) := box12132_5_gram4_leftRows.map Grid.ofRows
private theorem box12132_5_gram4_left_eq : splitChild? row12132Orientation.signs box12132_5_gram4_run0 0 0 1 5 (-125814605080903) false = box12132_5_gram4_left := by decide +kernel

private def box12132_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram4_run0 0 0 1 5 (-125814605080903) true).map Grid.toRows)
private def box12132_5_gram4_right : Option (Grid 12) := box12132_5_gram4_rightRows.map Grid.ofRows
private theorem box12132_5_gram4_right_eq : splitChild? row12132Orientation.signs box12132_5_gram4_run0 0 0 1 5 (-125814605080903) true = box12132_5_gram4_right := by decide +kernel

private def box12132_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram4_left.bind (run row12132Orientation.signs 10 0x7430431070a57054a05140515041752121505410))).map Grid.toRows)
private def box12132_5_gram5_run0 : Option (Grid 12) := box12132_5_gram5_run0Rows.map Grid.ofRows
private theorem box12132_5_gram5_run0_eq : (box12132_5_gram4_left.bind (run row12132Orientation.signs 10 0x7430431070a57054a05140515041752121505410)) = box12132_5_gram5_run0 := by decide +kernel

private theorem box12132_5_gram5_run : box12132_5_gram4_left.bind (run row12132Orientation.signs 10 0x7430431070a57054a05140515041752121505410) = box12132_5_gram5_run0 :=
  box12132_5_gram5_run0_eq

def box12132_5_gram5 : Tree 12 := .close 10 0x7430431070a57054a05140515041752121505410
private theorem box12132_5_gram5_checked : box12132_5_gram5.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box12132_5_gram5_run (by decide +kernel)

private def box12132_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram4_right.bind (run row12132Orientation.signs 5 0xa97171a991a797a19751))).map Grid.toRows)
private def box12132_5_gram6_run0 : Option (Grid 12) := box12132_5_gram6_run0Rows.map Grid.ofRows
private theorem box12132_5_gram6_run0_eq : (box12132_5_gram4_right.bind (run row12132Orientation.signs 5 0xa97171a991a797a19751)) = box12132_5_gram6_run0 := by decide +kernel

private theorem box12132_5_gram6_run : box12132_5_gram4_right.bind (run row12132Orientation.signs 5 0xa97171a991a797a19751) = box12132_5_gram6_run0 :=
  box12132_5_gram6_run0_eq

def box12132_5_gram6 : Tree 12 := .close 5 0xa97171a991a797a19751
private theorem box12132_5_gram6_checked : box12132_5_gram6.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram6_run (by decide +kernel)

def box12132_5_gram4 : Tree 12 := .split 4 0x5041403191a443a1 1 5 (-125814605080903) box12132_5_gram5 box12132_5_gram6
private theorem box12132_5_gram4_checked : box12132_5_gram4.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram4_run box12132_5_gram4_left_eq box12132_5_gram4_right_eq box12132_5_gram5_checked box12132_5_gram6_checked

private def box12132_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram3_right.bind (run row12132Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12132_5_gram7_run0 : Option (Grid 12) := box12132_5_gram7_run0Rows.map Grid.ofRows
private theorem box12132_5_gram7_run0_eq : (box12132_5_gram3_right.bind (run row12132Orientation.signs 1 0x51a4)) = box12132_5_gram7_run0 := by decide +kernel

private theorem box12132_5_gram7_run : box12132_5_gram3_right.bind (run row12132Orientation.signs 1 0x51a4) = box12132_5_gram7_run0 :=
  box12132_5_gram7_run0_eq

def box12132_5_gram7 : Tree 12 := .close 1 0x51a4
private theorem box12132_5_gram7_checked : box12132_5_gram7.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram7_run (by decide +kernel)

def box12132_5_gram3 : Tree 12 := .split 0 0x0 1 10 (69374416574323) box12132_5_gram4 box12132_5_gram7
private theorem box12132_5_gram3_checked : box12132_5_gram3.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram3_run box12132_5_gram3_left_eq box12132_5_gram3_right_eq box12132_5_gram4_checked box12132_5_gram7_checked

private theorem box12132_5_gram8_run : box12132_5_gram2_right.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram2_right :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram2_right

private def box12132_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram2_right 0 0 1 10 (70656940720677) false).map Grid.toRows)
private def box12132_5_gram8_left : Option (Grid 12) := box12132_5_gram8_leftRows.map Grid.ofRows
private theorem box12132_5_gram8_left_eq : splitChild? row12132Orientation.signs box12132_5_gram2_right 0 0 1 10 (70656940720677) false = box12132_5_gram8_left := by decide +kernel

private def box12132_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram2_right 0 0 1 10 (70656940720677) true).map Grid.toRows)
private def box12132_5_gram8_right : Option (Grid 12) := box12132_5_gram8_rightRows.map Grid.ofRows
private theorem box12132_5_gram8_right_eq : splitChild? row12132Orientation.signs box12132_5_gram2_right 0 0 1 10 (70656940720677) true = box12132_5_gram8_right := by decide +kernel

private def box12132_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram8_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_5_gram9_run0 : Option (Grid 12) := box12132_5_gram9_run0Rows.map Grid.ofRows
private theorem box12132_5_gram9_run0_eq : (box12132_5_gram8_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_5_gram9_run0 := by decide +kernel

private theorem box12132_5_gram9_run : box12132_5_gram8_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_5_gram9_run0 :=
  box12132_5_gram9_run0_eq

private def box12132_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram9_run0 0 0 1 5 (-125814605080903) false).map Grid.toRows)
private def box12132_5_gram9_left : Option (Grid 12) := box12132_5_gram9_leftRows.map Grid.ofRows
private theorem box12132_5_gram9_left_eq : splitChild? row12132Orientation.signs box12132_5_gram9_run0 0 0 1 5 (-125814605080903) false = box12132_5_gram9_left := by decide +kernel

private def box12132_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram9_run0 0 0 1 5 (-125814605080903) true).map Grid.toRows)
private def box12132_5_gram9_right : Option (Grid 12) := box12132_5_gram9_rightRows.map Grid.ofRows
private theorem box12132_5_gram9_right_eq : splitChild? row12132Orientation.signs box12132_5_gram9_run0 0 0 1 5 (-125814605080903) true = box12132_5_gram9_right := by decide +kernel

private def box12132_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051))).map Grid.toRows)
private def box12132_5_gram10_run0 : Option (Grid 12) := box12132_5_gram10_run0Rows.map Grid.ofRows
private theorem box12132_5_gram10_run0_eq : (box12132_5_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051)) = box12132_5_gram10_run0 := by decide +kernel

private theorem box12132_5_gram10_run : box12132_5_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051) = box12132_5_gram10_run0 :=
  box12132_5_gram10_run0_eq

def box12132_5_gram10 : Tree 12 := .close 3 0x403143104051
private theorem box12132_5_gram10_checked : box12132_5_gram10.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box12132_5_gram10_run (by decide +kernel)

private def box12132_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram9_right.bind (run row12132Orientation.signs 5 0xa97171a991a797a19751))).map Grid.toRows)
private def box12132_5_gram11_run0 : Option (Grid 12) := box12132_5_gram11_run0Rows.map Grid.ofRows
private theorem box12132_5_gram11_run0_eq : (box12132_5_gram9_right.bind (run row12132Orientation.signs 5 0xa97171a991a797a19751)) = box12132_5_gram11_run0 := by decide +kernel

private theorem box12132_5_gram11_run : box12132_5_gram9_right.bind (run row12132Orientation.signs 5 0xa97171a991a797a19751) = box12132_5_gram11_run0 :=
  box12132_5_gram11_run0_eq

def box12132_5_gram11 : Tree 12 := .close 5 0xa97171a991a797a19751
private theorem box12132_5_gram11_checked : box12132_5_gram11.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram11_run (by decide +kernel)

def box12132_5_gram9 : Tree 12 := .split 1 0x91a4 1 5 (-125814605080903) box12132_5_gram10 box12132_5_gram11
private theorem box12132_5_gram9_checked : box12132_5_gram9.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram9_run box12132_5_gram9_left_eq box12132_5_gram9_right_eq box12132_5_gram10_checked box12132_5_gram11_checked

private def box12132_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram8_right.bind (run row12132Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12132_5_gram12_run0 : Option (Grid 12) := box12132_5_gram12_run0Rows.map Grid.ofRows
private theorem box12132_5_gram12_run0_eq : (box12132_5_gram8_right.bind (run row12132Orientation.signs 1 0x51a4)) = box12132_5_gram12_run0 := by decide +kernel

private theorem box12132_5_gram12_run : box12132_5_gram8_right.bind (run row12132Orientation.signs 1 0x51a4) = box12132_5_gram12_run0 :=
  box12132_5_gram12_run0_eq

def box12132_5_gram12 : Tree 12 := .close 1 0x51a4
private theorem box12132_5_gram12_checked : box12132_5_gram12.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram12_run (by decide +kernel)

def box12132_5_gram8 : Tree 12 := .split 0 0x0 1 10 (70656940720677) box12132_5_gram9 box12132_5_gram12
private theorem box12132_5_gram8_checked : box12132_5_gram8.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12132_5_gram8_run box12132_5_gram8_left_eq box12132_5_gram8_right_eq box12132_5_gram9_checked box12132_5_gram12_checked

def box12132_5_gram2 : Tree 12 := .split 1 0x75a1 3 10 (-112494026408898) box12132_5_gram3 box12132_5_gram8
private theorem box12132_5_gram2_checked : box12132_5_gram2.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram2_run box12132_5_gram2_left_eq box12132_5_gram2_right_eq box12132_5_gram3_checked box12132_5_gram8_checked

private def box12132_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram1_right.bind (run row12132Orientation.signs 1 0x5471))).map Grid.toRows)
private def box12132_5_gram13_run0 : Option (Grid 12) := box12132_5_gram13_run0Rows.map Grid.ofRows
private theorem box12132_5_gram13_run0_eq : (box12132_5_gram1_right.bind (run row12132Orientation.signs 1 0x5471)) = box12132_5_gram13_run0 := by decide +kernel

private theorem box12132_5_gram13_run : box12132_5_gram1_right.bind (run row12132Orientation.signs 1 0x5471) = box12132_5_gram13_run0 :=
  box12132_5_gram13_run0_eq

private def box12132_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram13_run0 0 0 3 10 (-112494026408898) false).map Grid.toRows)
private def box12132_5_gram13_left : Option (Grid 12) := box12132_5_gram13_leftRows.map Grid.ofRows
private theorem box12132_5_gram13_left_eq : splitChild? row12132Orientation.signs box12132_5_gram13_run0 0 0 3 10 (-112494026408898) false = box12132_5_gram13_left := by decide +kernel

private def box12132_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram13_run0 0 0 3 10 (-112494026408898) true).map Grid.toRows)
private def box12132_5_gram13_right : Option (Grid 12) := box12132_5_gram13_rightRows.map Grid.ofRows
private theorem box12132_5_gram13_right_eq : splitChild? row12132Orientation.signs box12132_5_gram13_run0 0 0 3 10 (-112494026408898) true = box12132_5_gram13_right := by decide +kernel

private def box12132_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram13_left.bind (run row12132Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12132_5_gram14_run0 : Option (Grid 12) := box12132_5_gram14_run0Rows.map Grid.ofRows
private theorem box12132_5_gram14_run0_eq : (box12132_5_gram13_left.bind (run row12132Orientation.signs 1 0xa173)) = box12132_5_gram14_run0 := by decide +kernel

private theorem box12132_5_gram14_run : box12132_5_gram13_left.bind (run row12132Orientation.signs 1 0xa173) = box12132_5_gram14_run0 :=
  box12132_5_gram14_run0_eq

private def box12132_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram14_run0 0 0 1 10 (81667850810512) false).map Grid.toRows)
private def box12132_5_gram14_left : Option (Grid 12) := box12132_5_gram14_leftRows.map Grid.ofRows
private theorem box12132_5_gram14_left_eq : splitChild? row12132Orientation.signs box12132_5_gram14_run0 0 0 1 10 (81667850810512) false = box12132_5_gram14_left := by decide +kernel

private def box12132_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram14_run0 0 0 1 10 (81667850810512) true).map Grid.toRows)
private def box12132_5_gram14_right : Option (Grid 12) := box12132_5_gram14_rightRows.map Grid.ofRows
private theorem box12132_5_gram14_right_eq : splitChild? row12132Orientation.signs box12132_5_gram14_run0 0 0 1 10 (81667850810512) true = box12132_5_gram14_right := by decide +kernel

private def box12132_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram14_left.bind (run row12132Orientation.signs 7 0xa19791a4a19491a797a1975191a4))).map Grid.toRows)
private def box12132_5_gram15_run0 : Option (Grid 12) := box12132_5_gram15_run0Rows.map Grid.ofRows
private theorem box12132_5_gram15_run0_eq : (box12132_5_gram14_left.bind (run row12132Orientation.signs 7 0xa19791a4a19491a797a1975191a4)) = box12132_5_gram15_run0 := by decide +kernel

private theorem box12132_5_gram15_run : box12132_5_gram14_left.bind (run row12132Orientation.signs 7 0xa19791a4a19491a797a1975191a4) = box12132_5_gram15_run0 :=
  box12132_5_gram15_run0_eq

def box12132_5_gram15 : Tree 12 := .close 7 0xa19791a4a19491a797a1975191a4
private theorem box12132_5_gram15_checked : box12132_5_gram15.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box12132_5_gram15_run (by decide +kernel)

private def box12132_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram14_right.bind (run row12132Orientation.signs 12 0x5174715454a1759154719751a1b991a451a4b1a375a1a371))).map Grid.toRows)
private def box12132_5_gram16_run0 : Option (Grid 12) := box12132_5_gram16_run0Rows.map Grid.ofRows
private theorem box12132_5_gram16_run0_eq : (box12132_5_gram14_right.bind (run row12132Orientation.signs 12 0x5174715454a1759154719751a1b991a451a4b1a375a1a371)) = box12132_5_gram16_run0 := by decide +kernel

private theorem box12132_5_gram16_run : box12132_5_gram14_right.bind (run row12132Orientation.signs 12 0x5174715454a1759154719751a1b991a451a4b1a375a1a371) = box12132_5_gram16_run0 :=
  box12132_5_gram16_run0_eq

def box12132_5_gram16 : Tree 12 := .close 12 0x5174715454a1759154719751a1b991a451a4b1a375a1a371
private theorem box12132_5_gram16_checked : box12132_5_gram16.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram16_run (by decide +kernel)

def box12132_5_gram14 : Tree 12 := .split 1 0xa173 1 10 (81667850810512) box12132_5_gram15 box12132_5_gram16
private theorem box12132_5_gram14_checked : box12132_5_gram14.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram14_run box12132_5_gram14_left_eq box12132_5_gram14_right_eq box12132_5_gram15_checked box12132_5_gram16_checked

private theorem box12132_5_gram17_run : box12132_5_gram13_right.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram13_right :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram13_right

private def box12132_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram13_right 0 0 1 10 (84206282110919) false).map Grid.toRows)
private def box12132_5_gram17_left : Option (Grid 12) := box12132_5_gram17_leftRows.map Grid.ofRows
private theorem box12132_5_gram17_left_eq : splitChild? row12132Orientation.signs box12132_5_gram13_right 0 0 1 10 (84206282110919) false = box12132_5_gram17_left := by decide +kernel

private def box12132_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram13_right 0 0 1 10 (84206282110919) true).map Grid.toRows)
private def box12132_5_gram17_right : Option (Grid 12) := box12132_5_gram17_rightRows.map Grid.ofRows
private theorem box12132_5_gram17_right_eq : splitChild? row12132Orientation.signs box12132_5_gram13_right 0 0 1 10 (84206282110919) true = box12132_5_gram17_right := by decide +kernel

private def box12132_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram17_left.bind (run row12132Orientation.signs 6 0x91a791a4a19491a7975191a4))).map Grid.toRows)
private def box12132_5_gram18_run0 : Option (Grid 12) := box12132_5_gram18_run0Rows.map Grid.ofRows
private theorem box12132_5_gram18_run0_eq : (box12132_5_gram17_left.bind (run row12132Orientation.signs 6 0x91a791a4a19491a7975191a4)) = box12132_5_gram18_run0 := by decide +kernel

private theorem box12132_5_gram18_run : box12132_5_gram17_left.bind (run row12132Orientation.signs 6 0x91a791a4a19491a7975191a4) = box12132_5_gram18_run0 :=
  box12132_5_gram18_run0_eq

def box12132_5_gram18 : Tree 12 := .close 6 0x91a791a4a19491a7975191a4
private theorem box12132_5_gram18_checked : box12132_5_gram18.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box12132_5_gram18_run (by decide +kernel)

private def box12132_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram17_right.bind (run row12132Orientation.signs 3 0x51a4547151a4))).map Grid.toRows)
private def box12132_5_gram19_run0 : Option (Grid 12) := box12132_5_gram19_run0Rows.map Grid.ofRows
private theorem box12132_5_gram19_run0_eq : (box12132_5_gram17_right.bind (run row12132Orientation.signs 3 0x51a4547151a4)) = box12132_5_gram19_run0 := by decide +kernel

private theorem box12132_5_gram19_run : box12132_5_gram17_right.bind (run row12132Orientation.signs 3 0x51a4547151a4) = box12132_5_gram19_run0 :=
  box12132_5_gram19_run0_eq

def box12132_5_gram19 : Tree 12 := .close 3 0x51a4547151a4
private theorem box12132_5_gram19_checked : box12132_5_gram19.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram19_run (by decide +kernel)

def box12132_5_gram17 : Tree 12 := .split 0 0x0 1 10 (84206282110919) box12132_5_gram18 box12132_5_gram19
private theorem box12132_5_gram17_checked : box12132_5_gram17.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box12132_5_gram17_run box12132_5_gram17_left_eq box12132_5_gram17_right_eq box12132_5_gram18_checked box12132_5_gram19_checked

def box12132_5_gram13 : Tree 12 := .split 1 0x5471 3 10 (-112494026408898) box12132_5_gram14 box12132_5_gram17
private theorem box12132_5_gram13_checked : box12132_5_gram13.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box12132_5_gram13_run box12132_5_gram13_left_eq box12132_5_gram13_right_eq box12132_5_gram14_checked box12132_5_gram17_checked

def box12132_5_gram1 : Tree 12 := .split 0 0x0 1 5 (-78411875986473) box12132_5_gram2 box12132_5_gram13
private theorem box12132_5_gram1_checked : box12132_5_gram1.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram1_run box12132_5_gram1_left_eq box12132_5_gram1_right_eq box12132_5_gram2_checked box12132_5_gram13_checked

private theorem box12132_5_gram20_run : box12132_5_gram0_right.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram0_right :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram0_right

private def box12132_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram0_right 0 0 1 5 (111199040391249) false).map Grid.toRows)
private def box12132_5_gram20_left : Option (Grid 12) := box12132_5_gram20_leftRows.map Grid.ofRows
private theorem box12132_5_gram20_left_eq : splitChild? row12132Orientation.signs box12132_5_gram0_right 0 0 1 5 (111199040391249) false = box12132_5_gram20_left := by decide +kernel

private def box12132_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram0_right 0 0 1 5 (111199040391249) true).map Grid.toRows)
private def box12132_5_gram20_right : Option (Grid 12) := box12132_5_gram20_rightRows.map Grid.ofRows
private theorem box12132_5_gram20_right_eq : splitChild? row12132Orientation.signs box12132_5_gram0_right 0 0 1 5 (111199040391249) true = box12132_5_gram20_right := by decide +kernel

private theorem box12132_5_gram21_run : box12132_5_gram20_left.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram20_left :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram20_left

private def box12132_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram20_left 0 0 3 10 (-112494026408898) false).map Grid.toRows)
private def box12132_5_gram21_left : Option (Grid 12) := box12132_5_gram21_leftRows.map Grid.ofRows
private theorem box12132_5_gram21_left_eq : splitChild? row12132Orientation.signs box12132_5_gram20_left 0 0 3 10 (-112494026408898) false = box12132_5_gram21_left := by decide +kernel

private def box12132_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram20_left 0 0 3 10 (-112494026408898) true).map Grid.toRows)
private def box12132_5_gram21_right : Option (Grid 12) := box12132_5_gram21_rightRows.map Grid.ofRows
private theorem box12132_5_gram21_right_eq : splitChild? row12132Orientation.signs box12132_5_gram20_left 0 0 3 10 (-112494026408898) true = box12132_5_gram21_right := by decide +kernel

private def box12132_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram21_left.bind (run row12132Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12132_5_gram22_run0 : Option (Grid 12) := box12132_5_gram22_run0Rows.map Grid.ofRows
private theorem box12132_5_gram22_run0_eq : (box12132_5_gram21_left.bind (run row12132Orientation.signs 1 0xa173)) = box12132_5_gram22_run0 := by decide +kernel

private theorem box12132_5_gram22_run : box12132_5_gram21_left.bind (run row12132Orientation.signs 1 0xa173) = box12132_5_gram22_run0 :=
  box12132_5_gram22_run0_eq

private def box12132_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram22_run0 0 0 1 10 (81667850810512) false).map Grid.toRows)
private def box12132_5_gram22_left : Option (Grid 12) := box12132_5_gram22_leftRows.map Grid.ofRows
private theorem box12132_5_gram22_left_eq : splitChild? row12132Orientation.signs box12132_5_gram22_run0 0 0 1 10 (81667850810512) false = box12132_5_gram22_left := by decide +kernel

private def box12132_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram22_run0 0 0 1 10 (81667850810512) true).map Grid.toRows)
private def box12132_5_gram22_right : Option (Grid 12) := box12132_5_gram22_rightRows.map Grid.ofRows
private theorem box12132_5_gram22_right_eq : splitChild? row12132Orientation.signs box12132_5_gram22_run0 0 0 1 10 (81667850810512) true = box12132_5_gram22_right := by decide +kernel

private def box12132_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram22_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_5_gram23_run0 : Option (Grid 12) := box12132_5_gram23_run0Rows.map Grid.ofRows
private theorem box12132_5_gram23_run0_eq : (box12132_5_gram22_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_5_gram23_run0 := by decide +kernel

private theorem box12132_5_gram23_run : box12132_5_gram22_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_5_gram23_run0 :=
  box12132_5_gram23_run0_eq

private def box12132_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram23_run0 0 0 1 5 (63796311296818) false).map Grid.toRows)
private def box12132_5_gram23_left : Option (Grid 12) := box12132_5_gram23_leftRows.map Grid.ofRows
private theorem box12132_5_gram23_left_eq : splitChild? row12132Orientation.signs box12132_5_gram23_run0 0 0 1 5 (63796311296818) false = box12132_5_gram23_left := by decide +kernel

private def box12132_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram23_run0 0 0 1 5 (63796311296818) true).map Grid.toRows)
private def box12132_5_gram23_right : Option (Grid 12) := box12132_5_gram23_rightRows.map Grid.ofRows
private theorem box12132_5_gram23_right_eq : splitChild? row12132Orientation.signs box12132_5_gram23_run0 0 0 1 5 (63796311296818) true = box12132_5_gram23_right := by decide +kernel

private def box12132_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram23_left.bind (run row12132Orientation.signs 13 0x917591a4a194517475a154a175919175517475a154a175919751))).map Grid.toRows)
private def box12132_5_gram24_run0 : Option (Grid 12) := box12132_5_gram24_run0Rows.map Grid.ofRows
private theorem box12132_5_gram24_run0_eq : (box12132_5_gram23_left.bind (run row12132Orientation.signs 13 0x917591a4a194517475a154a175919175517475a154a175919751)) = box12132_5_gram24_run0 := by decide +kernel

private theorem box12132_5_gram24_run : box12132_5_gram23_left.bind (run row12132Orientation.signs 13 0x917591a4a194517475a154a175919175517475a154a175919751) = box12132_5_gram24_run0 :=
  box12132_5_gram24_run0_eq

def box12132_5_gram24 : Tree 12 := .close 13 0x917591a4a194517475a154a175919175517475a154a175919751
private theorem box12132_5_gram24_checked : box12132_5_gram24.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box12132_5_gram24_run (by decide +kernel)

private theorem box12132_5_gram25_run : box12132_5_gram23_right.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram23_right :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram23_right

private def box12132_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram23_right 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box12132_5_gram25_left : Option (Grid 12) := box12132_5_gram25_leftRows.map Grid.ofRows
private theorem box12132_5_gram25_left_eq : splitChild? row12132Orientation.signs box12132_5_gram23_right 0 0 3 10 (-159249262494504) false = box12132_5_gram25_left := by decide +kernel

private def box12132_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram23_right 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box12132_5_gram25_right : Option (Grid 12) := box12132_5_gram25_rightRows.map Grid.ofRows
private theorem box12132_5_gram25_right_eq : splitChild? row12132Orientation.signs box12132_5_gram23_right 0 0 3 10 (-159249262494504) true = box12132_5_gram25_right := by decide +kernel

private def box12132_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram25_left.bind (run row12132Orientation.signs 6 0x75a3531053a750a2a251a031))).map Grid.toRows)
private def box12132_5_gram26_run0 : Option (Grid 12) := box12132_5_gram26_run0Rows.map Grid.ofRows
private theorem box12132_5_gram26_run0_eq : (box12132_5_gram25_left.bind (run row12132Orientation.signs 6 0x75a3531053a750a2a251a031)) = box12132_5_gram26_run0 := by decide +kernel

private theorem box12132_5_gram26_run : box12132_5_gram25_left.bind (run row12132Orientation.signs 6 0x75a3531053a750a2a251a031) = box12132_5_gram26_run0 :=
  box12132_5_gram26_run0_eq

private def box12132_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram26_run0 0 0 1 10 (47262800260315) false).map Grid.toRows)
private def box12132_5_gram26_left : Option (Grid 12) := box12132_5_gram26_leftRows.map Grid.ofRows
private theorem box12132_5_gram26_left_eq : splitChild? row12132Orientation.signs box12132_5_gram26_run0 0 0 1 10 (47262800260315) false = box12132_5_gram26_left := by decide +kernel

private def box12132_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram26_run0 0 0 1 10 (47262800260315) true).map Grid.toRows)
private def box12132_5_gram26_right : Option (Grid 12) := box12132_5_gram26_rightRows.map Grid.ofRows
private theorem box12132_5_gram26_right_eq : splitChild? row12132Orientation.signs box12132_5_gram26_run0 0 0 1 10 (47262800260315) true = box12132_5_gram26_right := by decide +kernel

private def box12132_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram26_left.bind (run row12132Orientation.signs 4 0x91a797a591a475a1))).map Grid.toRows)
private def box12132_5_gram27_run0 : Option (Grid 12) := box12132_5_gram27_run0Rows.map Grid.ofRows
private theorem box12132_5_gram27_run0_eq : (box12132_5_gram26_left.bind (run row12132Orientation.signs 4 0x91a797a591a475a1)) = box12132_5_gram27_run0 := by decide +kernel

private theorem box12132_5_gram27_run : box12132_5_gram26_left.bind (run row12132Orientation.signs 4 0x91a797a591a475a1) = box12132_5_gram27_run0 :=
  box12132_5_gram27_run0_eq

def box12132_5_gram27 : Tree 12 := .close 4 0x91a797a591a475a1
private theorem box12132_5_gram27_checked : box12132_5_gram27.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box12132_5_gram27_run (by decide +kernel)

private def box12132_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram26_right.bind (run row12132Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12132_5_gram28_run0 : Option (Grid 12) := box12132_5_gram28_run0Rows.map Grid.ofRows
private theorem box12132_5_gram28_run0_eq : (box12132_5_gram26_right.bind (run row12132Orientation.signs 1 0xa031)) = box12132_5_gram28_run0 := by decide +kernel

private theorem box12132_5_gram28_run : box12132_5_gram26_right.bind (run row12132Orientation.signs 1 0xa031) = box12132_5_gram28_run0 :=
  box12132_5_gram28_run0_eq

def box12132_5_gram28 : Tree 12 := .close 1 0xa031
private theorem box12132_5_gram28_checked : box12132_5_gram28.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram28_run (by decide +kernel)

def box12132_5_gram26 : Tree 12 := .split 6 0x75a3531053a750a2a251a031 1 10 (47262800260315) box12132_5_gram27 box12132_5_gram28
private theorem box12132_5_gram26_checked : box12132_5_gram26.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram26_run box12132_5_gram26_left_eq box12132_5_gram26_right_eq box12132_5_gram27_checked box12132_5_gram28_checked

private theorem box12132_5_gram29_run : box12132_5_gram25_right.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram25_right :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram25_right

private def box12132_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram25_right 0 0 1 10 (50325702524099) false).map Grid.toRows)
private def box12132_5_gram29_left : Option (Grid 12) := box12132_5_gram29_leftRows.map Grid.ofRows
private theorem box12132_5_gram29_left_eq : splitChild? row12132Orientation.signs box12132_5_gram25_right 0 0 1 10 (50325702524099) false = box12132_5_gram29_left := by decide +kernel

private def box12132_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram25_right 0 0 1 10 (50325702524099) true).map Grid.toRows)
private def box12132_5_gram29_right : Option (Grid 12) := box12132_5_gram29_rightRows.map Grid.ofRows
private theorem box12132_5_gram29_right_eq : splitChild? row12132Orientation.signs box12132_5_gram25_right 0 0 1 10 (50325702524099) true = box12132_5_gram29_right := by decide +kernel

private def box12132_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram29_left.bind (run row12132Orientation.signs 11 0x75a1754175a3759153212130321021a591a454a1a251))).map Grid.toRows)
private def box12132_5_gram30_run0 : Option (Grid 12) := box12132_5_gram30_run0Rows.map Grid.ofRows
private theorem box12132_5_gram30_run0_eq : (box12132_5_gram29_left.bind (run row12132Orientation.signs 11 0x75a1754175a3759153212130321021a591a454a1a251)) = box12132_5_gram30_run0 := by decide +kernel

private theorem box12132_5_gram30_run : box12132_5_gram29_left.bind (run row12132Orientation.signs 11 0x75a1754175a3759153212130321021a591a454a1a251) = box12132_5_gram30_run0 :=
  box12132_5_gram30_run0_eq

def box12132_5_gram30 : Tree 12 := .close 11 0x75a1754175a3759153212130321021a591a454a1a251
private theorem box12132_5_gram30_checked : box12132_5_gram30.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box12132_5_gram30_run (by decide +kernel)

private def box12132_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram29_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_5_gram31_run0 : Option (Grid 12) := box12132_5_gram31_run0Rows.map Grid.ofRows
private theorem box12132_5_gram31_run0_eq : (box12132_5_gram29_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_5_gram31_run0 := by decide +kernel

private theorem box12132_5_gram31_run : box12132_5_gram29_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_5_gram31_run0 :=
  box12132_5_gram31_run0_eq

def box12132_5_gram31 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_5_gram31_checked : box12132_5_gram31.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram31_run (by decide +kernel)

def box12132_5_gram29 : Tree 12 := .split 0 0x0 1 10 (50325702524099) box12132_5_gram30 box12132_5_gram31
private theorem box12132_5_gram29_checked : box12132_5_gram29.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box12132_5_gram29_run box12132_5_gram29_left_eq box12132_5_gram29_right_eq box12132_5_gram30_checked box12132_5_gram31_checked

def box12132_5_gram25 : Tree 12 := .split 0 0x0 3 10 (-159249262494504) box12132_5_gram26 box12132_5_gram29
private theorem box12132_5_gram25_checked : box12132_5_gram25.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box12132_5_gram25_run box12132_5_gram25_left_eq box12132_5_gram25_right_eq box12132_5_gram26_checked box12132_5_gram29_checked

def box12132_5_gram23 : Tree 12 := .split 1 0x91a4 1 5 (63796311296818) box12132_5_gram24 box12132_5_gram25
private theorem box12132_5_gram23_checked : box12132_5_gram23.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram23_run box12132_5_gram23_left_eq box12132_5_gram23_right_eq box12132_5_gram24_checked box12132_5_gram25_checked

private def box12132_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram22_right.bind (run row12132Orientation.signs 5 0x105353a7759191a4a371))).map Grid.toRows)
private def box12132_5_gram32_run0 : Option (Grid 12) := box12132_5_gram32_run0Rows.map Grid.ofRows
private theorem box12132_5_gram32_run0_eq : (box12132_5_gram22_right.bind (run row12132Orientation.signs 5 0x105353a7759191a4a371)) = box12132_5_gram32_run0 := by decide +kernel

private theorem box12132_5_gram32_run : box12132_5_gram22_right.bind (run row12132Orientation.signs 5 0x105353a7759191a4a371) = box12132_5_gram32_run0 :=
  box12132_5_gram32_run0_eq

def box12132_5_gram32 : Tree 12 := .close 5 0x105353a7759191a4a371
private theorem box12132_5_gram32_checked : box12132_5_gram32.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram32_run (by decide +kernel)

def box12132_5_gram22 : Tree 12 := .split 1 0xa173 1 10 (81667850810512) box12132_5_gram23 box12132_5_gram32
private theorem box12132_5_gram22_checked : box12132_5_gram22.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram22_run box12132_5_gram22_left_eq box12132_5_gram22_right_eq box12132_5_gram23_checked box12132_5_gram32_checked

private theorem box12132_5_gram33_run : box12132_5_gram21_right.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram21_right :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram21_right

private def box12132_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram21_right 0 0 1 10 (85077629732278) false).map Grid.toRows)
private def box12132_5_gram33_left : Option (Grid 12) := box12132_5_gram33_leftRows.map Grid.ofRows
private theorem box12132_5_gram33_left_eq : splitChild? row12132Orientation.signs box12132_5_gram21_right 0 0 1 10 (85077629732278) false = box12132_5_gram33_left := by decide +kernel

private def box12132_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram21_right 0 0 1 10 (85077629732278) true).map Grid.toRows)
private def box12132_5_gram33_right : Option (Grid 12) := box12132_5_gram33_rightRows.map Grid.ofRows
private theorem box12132_5_gram33_right_eq : splitChild? row12132Orientation.signs box12132_5_gram21_right 0 0 1 10 (85077629732278) true = box12132_5_gram33_right := by decide +kernel

private def box12132_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram33_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_5_gram34_run0 : Option (Grid 12) := box12132_5_gram34_run0Rows.map Grid.ofRows
private theorem box12132_5_gram34_run0_eq : (box12132_5_gram33_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_5_gram34_run0 := by decide +kernel

private theorem box12132_5_gram34_run : box12132_5_gram33_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_5_gram34_run0 :=
  box12132_5_gram34_run0_eq

private def box12132_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram34_run0 0 0 1 5 (63796311296818) false).map Grid.toRows)
private def box12132_5_gram34_left : Option (Grid 12) := box12132_5_gram34_leftRows.map Grid.ofRows
private theorem box12132_5_gram34_left_eq : splitChild? row12132Orientation.signs box12132_5_gram34_run0 0 0 1 5 (63796311296818) false = box12132_5_gram34_left := by decide +kernel

private def box12132_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram34_run0 0 0 1 5 (63796311296818) true).map Grid.toRows)
private def box12132_5_gram34_right : Option (Grid 12) := box12132_5_gram34_rightRows.map Grid.ofRows
private theorem box12132_5_gram34_right_eq : splitChild? row12132Orientation.signs box12132_5_gram34_run0 0 0 1 5 (63796311296818) true = box12132_5_gram34_right := by decide +kernel

private def box12132_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram34_left.bind (run row12132Orientation.signs 1 0x7591))).map Grid.toRows)
private def box12132_5_gram35_run0 : Option (Grid 12) := box12132_5_gram35_run0Rows.map Grid.ofRows
private theorem box12132_5_gram35_run0_eq : (box12132_5_gram34_left.bind (run row12132Orientation.signs 1 0x7591)) = box12132_5_gram35_run0 := by decide +kernel

private theorem box12132_5_gram35_run : box12132_5_gram34_left.bind (run row12132Orientation.signs 1 0x7591) = box12132_5_gram35_run0 :=
  box12132_5_gram35_run0_eq

private def box12132_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram35_run0 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box12132_5_gram35_left : Option (Grid 12) := box12132_5_gram35_leftRows.map Grid.ofRows
private theorem box12132_5_gram35_left_eq : splitChild? row12132Orientation.signs box12132_5_gram35_run0 0 0 3 10 (-65738790323292) false = box12132_5_gram35_left := by decide +kernel

private def box12132_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram35_run0 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box12132_5_gram35_right : Option (Grid 12) := box12132_5_gram35_rightRows.map Grid.ofRows
private theorem box12132_5_gram35_right_eq : splitChild? row12132Orientation.signs box12132_5_gram35_run0 0 0 3 10 (-65738790323292) true = box12132_5_gram35_right := by decide +kernel

private theorem box12132_5_gram36_run : box12132_5_gram35_left.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram35_left :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram35_left

private def box12132_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram35_left 0 0 1 10 (52030591984982) false).map Grid.toRows)
private def box12132_5_gram36_left : Option (Grid 12) := box12132_5_gram36_leftRows.map Grid.ofRows
private theorem box12132_5_gram36_left_eq : splitChild? row12132Orientation.signs box12132_5_gram35_left 0 0 1 10 (52030591984982) false = box12132_5_gram36_left := by decide +kernel

private def box12132_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram35_left 0 0 1 10 (52030591984982) true).map Grid.toRows)
private def box12132_5_gram36_right : Option (Grid 12) := box12132_5_gram36_rightRows.map Grid.ofRows
private theorem box12132_5_gram36_right_eq : splitChild? row12132Orientation.signs box12132_5_gram35_left 0 0 1 10 (52030591984982) true = box12132_5_gram36_right := by decide +kernel

private def box12132_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram36_left.bind (run row12132Orientation.signs 5 0x917591a4517475a154a1))).map Grid.toRows)
private def box12132_5_gram37_run0 : Option (Grid 12) := box12132_5_gram37_run0Rows.map Grid.ofRows
private theorem box12132_5_gram37_run0_eq : (box12132_5_gram36_left.bind (run row12132Orientation.signs 5 0x917591a4517475a154a1)) = box12132_5_gram37_run0 := by decide +kernel

private theorem box12132_5_gram37_run : box12132_5_gram36_left.bind (run row12132Orientation.signs 5 0x917591a4517475a154a1) = box12132_5_gram37_run0 :=
  box12132_5_gram37_run0_eq

def box12132_5_gram37 : Tree 12 := .close 5 0x917591a4517475a154a1
private theorem box12132_5_gram37_checked : box12132_5_gram37.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box12132_5_gram37_run (by decide +kernel)

private def box12132_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram36_right.bind (run row12132Orientation.signs 3 0x517475a154a1))).map Grid.toRows)
private def box12132_5_gram38_run0 : Option (Grid 12) := box12132_5_gram38_run0Rows.map Grid.ofRows
private theorem box12132_5_gram38_run0_eq : (box12132_5_gram36_right.bind (run row12132Orientation.signs 3 0x517475a154a1)) = box12132_5_gram38_run0 := by decide +kernel

private theorem box12132_5_gram38_run : box12132_5_gram36_right.bind (run row12132Orientation.signs 3 0x517475a154a1) = box12132_5_gram38_run0 :=
  box12132_5_gram38_run0_eq

def box12132_5_gram38 : Tree 12 := .close 3 0x517475a154a1
private theorem box12132_5_gram38_checked : box12132_5_gram38.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram38_run (by decide +kernel)

def box12132_5_gram36 : Tree 12 := .split 0 0x0 1 10 (52030591984982) box12132_5_gram37 box12132_5_gram38
private theorem box12132_5_gram36_checked : box12132_5_gram36.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram36_run box12132_5_gram36_left_eq box12132_5_gram36_right_eq box12132_5_gram37_checked box12132_5_gram38_checked

private theorem box12132_5_gram39_run : box12132_5_gram35_right.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram35_right :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram35_right

private def box12132_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram35_right 0 0 1 10 (52030591984982) false).map Grid.toRows)
private def box12132_5_gram39_left : Option (Grid 12) := box12132_5_gram39_leftRows.map Grid.ofRows
private theorem box12132_5_gram39_left_eq : splitChild? row12132Orientation.signs box12132_5_gram35_right 0 0 1 10 (52030591984982) false = box12132_5_gram39_left := by decide +kernel

private def box12132_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram35_right 0 0 1 10 (52030591984982) true).map Grid.toRows)
private def box12132_5_gram39_right : Option (Grid 12) := box12132_5_gram39_rightRows.map Grid.ofRows
private theorem box12132_5_gram39_right_eq : splitChild? row12132Orientation.signs box12132_5_gram35_right 0 0 1 10 (52030591984982) true = box12132_5_gram39_right := by decide +kernel

private def box12132_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram39_left.bind (run row12132Orientation.signs 3 0xa57375a153a1))).map Grid.toRows)
private def box12132_5_gram40_run0 : Option (Grid 12) := box12132_5_gram40_run0Rows.map Grid.ofRows
private theorem box12132_5_gram40_run0_eq : (box12132_5_gram39_left.bind (run row12132Orientation.signs 3 0xa57375a153a1)) = box12132_5_gram40_run0 := by decide +kernel

private theorem box12132_5_gram40_run : box12132_5_gram39_left.bind (run row12132Orientation.signs 3 0xa57375a153a1) = box12132_5_gram40_run0 :=
  box12132_5_gram40_run0_eq

def box12132_5_gram40 : Tree 12 := .close 3 0xa57375a153a1
private theorem box12132_5_gram40_checked : box12132_5_gram40.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box12132_5_gram40_run (by decide +kernel)

private def box12132_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram39_right.bind (run row12132Orientation.signs 3 0x517475a154a1))).map Grid.toRows)
private def box12132_5_gram41_run0 : Option (Grid 12) := box12132_5_gram41_run0Rows.map Grid.ofRows
private theorem box12132_5_gram41_run0_eq : (box12132_5_gram39_right.bind (run row12132Orientation.signs 3 0x517475a154a1)) = box12132_5_gram41_run0 := by decide +kernel

private theorem box12132_5_gram41_run : box12132_5_gram39_right.bind (run row12132Orientation.signs 3 0x517475a154a1) = box12132_5_gram41_run0 :=
  box12132_5_gram41_run0_eq

def box12132_5_gram41 : Tree 12 := .close 3 0x517475a154a1
private theorem box12132_5_gram41_checked : box12132_5_gram41.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram41_run (by decide +kernel)

def box12132_5_gram39 : Tree 12 := .split 0 0x0 1 10 (52030591984982) box12132_5_gram40 box12132_5_gram41
private theorem box12132_5_gram39_checked : box12132_5_gram39.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box12132_5_gram39_run box12132_5_gram39_left_eq box12132_5_gram39_right_eq box12132_5_gram40_checked box12132_5_gram41_checked

def box12132_5_gram35 : Tree 12 := .split 1 0x7591 3 10 (-65738790323292) box12132_5_gram36 box12132_5_gram39
private theorem box12132_5_gram35_checked : box12132_5_gram35.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram35_run box12132_5_gram35_left_eq box12132_5_gram35_right_eq box12132_5_gram36_checked box12132_5_gram39_checked

private theorem box12132_5_gram42_run : box12132_5_gram34_right.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram34_right :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram34_right

private def box12132_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram34_right 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box12132_5_gram42_left : Option (Grid 12) := box12132_5_gram42_leftRows.map Grid.ofRows
private theorem box12132_5_gram42_left_eq : splitChild? row12132Orientation.signs box12132_5_gram34_right 0 0 3 10 (-65738790323292) false = box12132_5_gram42_left := by decide +kernel

private def box12132_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram34_right 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box12132_5_gram42_right : Option (Grid 12) := box12132_5_gram42_rightRows.map Grid.ofRows
private theorem box12132_5_gram42_right_eq : splitChild? row12132Orientation.signs box12132_5_gram34_right 0 0 3 10 (-65738790323292) true = box12132_5_gram42_right := by decide +kernel

private theorem box12132_5_gram43_run : box12132_5_gram42_left.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram42_left :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram42_left

private def box12132_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram42_left 0 0 1 10 (52030591984982) false).map Grid.toRows)
private def box12132_5_gram43_left : Option (Grid 12) := box12132_5_gram43_leftRows.map Grid.ofRows
private theorem box12132_5_gram43_left_eq : splitChild? row12132Orientation.signs box12132_5_gram42_left 0 0 1 10 (52030591984982) false = box12132_5_gram43_left := by decide +kernel

private def box12132_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram42_left 0 0 1 10 (52030591984982) true).map Grid.toRows)
private def box12132_5_gram43_right : Option (Grid 12) := box12132_5_gram43_rightRows.map Grid.ofRows
private theorem box12132_5_gram43_right_eq : splitChild? row12132Orientation.signs box12132_5_gram42_left 0 0 1 10 (52030591984982) true = box12132_5_gram43_right := by decide +kernel

private def box12132_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram43_left.bind (run row12132Orientation.signs 6 0xa152a2312130321021a5a251))).map Grid.toRows)
private def box12132_5_gram44_run0 : Option (Grid 12) := box12132_5_gram44_run0Rows.map Grid.ofRows
private theorem box12132_5_gram44_run0_eq : (box12132_5_gram43_left.bind (run row12132Orientation.signs 6 0xa152a2312130321021a5a251)) = box12132_5_gram44_run0 := by decide +kernel

private theorem box12132_5_gram44_run : box12132_5_gram43_left.bind (run row12132Orientation.signs 6 0xa152a2312130321021a5a251) = box12132_5_gram44_run0 :=
  box12132_5_gram44_run0_eq

def box12132_5_gram44 : Tree 12 := .close 6 0xa152a2312130321021a5a251
private theorem box12132_5_gram44_checked : box12132_5_gram44.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box12132_5_gram44_run (by decide +kernel)

private def box12132_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram43_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_5_gram45_run0 : Option (Grid 12) := box12132_5_gram45_run0Rows.map Grid.ofRows
private theorem box12132_5_gram45_run0_eq : (box12132_5_gram43_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_5_gram45_run0 := by decide +kernel

private theorem box12132_5_gram45_run : box12132_5_gram43_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_5_gram45_run0 :=
  box12132_5_gram45_run0_eq

def box12132_5_gram45 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_5_gram45_checked : box12132_5_gram45.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram45_run (by decide +kernel)

def box12132_5_gram43 : Tree 12 := .split 0 0x0 1 10 (52030591984982) box12132_5_gram44 box12132_5_gram45
private theorem box12132_5_gram43_checked : box12132_5_gram43.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram42_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram43_run box12132_5_gram43_left_eq box12132_5_gram43_right_eq box12132_5_gram44_checked box12132_5_gram45_checked

private theorem box12132_5_gram46_run : box12132_5_gram42_right.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram42_right :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram42_right

private def box12132_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram42_right 0 0 1 10 (52030591984982) false).map Grid.toRows)
private def box12132_5_gram46_left : Option (Grid 12) := box12132_5_gram46_leftRows.map Grid.ofRows
private theorem box12132_5_gram46_left_eq : splitChild? row12132Orientation.signs box12132_5_gram42_right 0 0 1 10 (52030591984982) false = box12132_5_gram46_left := by decide +kernel

private def box12132_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram42_right 0 0 1 10 (52030591984982) true).map Grid.toRows)
private def box12132_5_gram46_right : Option (Grid 12) := box12132_5_gram46_rightRows.map Grid.ofRows
private theorem box12132_5_gram46_right_eq : splitChild? row12132Orientation.signs box12132_5_gram42_right 0 0 1 10 (52030591984982) true = box12132_5_gram46_right := by decide +kernel

private def box12132_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram46_left.bind (run row12132Orientation.signs 4 0x321021a532a1a251))).map Grid.toRows)
private def box12132_5_gram47_run0 : Option (Grid 12) := box12132_5_gram47_run0Rows.map Grid.ofRows
private theorem box12132_5_gram47_run0_eq : (box12132_5_gram46_left.bind (run row12132Orientation.signs 4 0x321021a532a1a251)) = box12132_5_gram47_run0 := by decide +kernel

private theorem box12132_5_gram47_run : box12132_5_gram46_left.bind (run row12132Orientation.signs 4 0x321021a532a1a251) = box12132_5_gram47_run0 :=
  box12132_5_gram47_run0_eq

def box12132_5_gram47 : Tree 12 := .close 4 0x321021a532a1a251
private theorem box12132_5_gram47_checked : box12132_5_gram47.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box12132_5_gram47_run (by decide +kernel)

private def box12132_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram46_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_5_gram48_run0 : Option (Grid 12) := box12132_5_gram48_run0Rows.map Grid.ofRows
private theorem box12132_5_gram48_run0_eq : (box12132_5_gram46_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_5_gram48_run0 := by decide +kernel

private theorem box12132_5_gram48_run : box12132_5_gram46_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_5_gram48_run0 :=
  box12132_5_gram48_run0_eq

def box12132_5_gram48 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_5_gram48_checked : box12132_5_gram48.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram48_run (by decide +kernel)

def box12132_5_gram46 : Tree 12 := .split 0 0x0 1 10 (52030591984982) box12132_5_gram47 box12132_5_gram48
private theorem box12132_5_gram46_checked : box12132_5_gram46.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram42_right = true :=
  Tree.checkToFrom_split_eq box12132_5_gram46_run box12132_5_gram46_left_eq box12132_5_gram46_right_eq box12132_5_gram47_checked box12132_5_gram48_checked

def box12132_5_gram42 : Tree 12 := .split 0 0x0 3 10 (-65738790323292) box12132_5_gram43 box12132_5_gram46
private theorem box12132_5_gram42_checked : box12132_5_gram42.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box12132_5_gram42_run box12132_5_gram42_left_eq box12132_5_gram42_right_eq box12132_5_gram43_checked box12132_5_gram46_checked

def box12132_5_gram34 : Tree 12 := .split 1 0x91a4 1 5 (63796311296818) box12132_5_gram35 box12132_5_gram42
private theorem box12132_5_gram34_checked : box12132_5_gram34.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram34_run box12132_5_gram34_left_eq box12132_5_gram34_right_eq box12132_5_gram35_checked box12132_5_gram42_checked

private def box12132_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram33_right.bind (run row12132Orientation.signs 6 0x7052759197a191a4a19491a4))).map Grid.toRows)
private def box12132_5_gram49_run0 : Option (Grid 12) := box12132_5_gram49_run0Rows.map Grid.ofRows
private theorem box12132_5_gram49_run0_eq : (box12132_5_gram33_right.bind (run row12132Orientation.signs 6 0x7052759197a191a4a19491a4)) = box12132_5_gram49_run0 := by decide +kernel

private theorem box12132_5_gram49_run : box12132_5_gram33_right.bind (run row12132Orientation.signs 6 0x7052759197a191a4a19491a4) = box12132_5_gram49_run0 :=
  box12132_5_gram49_run0_eq

def box12132_5_gram49 : Tree 12 := .close 6 0x7052759197a191a4a19491a4
private theorem box12132_5_gram49_checked : box12132_5_gram49.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram49_run (by decide +kernel)

def box12132_5_gram33 : Tree 12 := .split 0 0x0 1 10 (85077629732278) box12132_5_gram34 box12132_5_gram49
private theorem box12132_5_gram33_checked : box12132_5_gram33.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box12132_5_gram33_run box12132_5_gram33_left_eq box12132_5_gram33_right_eq box12132_5_gram34_checked box12132_5_gram49_checked

def box12132_5_gram21 : Tree 12 := .split 0 0x0 3 10 (-112494026408898) box12132_5_gram22 box12132_5_gram33
private theorem box12132_5_gram21_checked : box12132_5_gram21.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram21_run box12132_5_gram21_left_eq box12132_5_gram21_right_eq box12132_5_gram22_checked box12132_5_gram33_checked

private theorem box12132_5_gram50_run : box12132_5_gram20_right.bind (run row12132Orientation.signs 0 0x0) = box12132_5_gram20_right :=
  run_from_zero row12132Orientation.signs 0 box12132_5_gram20_right

private def box12132_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram20_right 0 0 3 10 (-112494026408898) false).map Grid.toRows)
private def box12132_5_gram50_left : Option (Grid 12) := box12132_5_gram50_leftRows.map Grid.ofRows
private theorem box12132_5_gram50_left_eq : splitChild? row12132Orientation.signs box12132_5_gram20_right 0 0 3 10 (-112494026408898) false = box12132_5_gram50_left := by decide +kernel

private def box12132_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram20_right 0 0 3 10 (-112494026408898) true).map Grid.toRows)
private def box12132_5_gram50_right : Option (Grid 12) := box12132_5_gram50_rightRows.map Grid.ofRows
private theorem box12132_5_gram50_right_eq : splitChild? row12132Orientation.signs box12132_5_gram20_right 0 0 3 10 (-112494026408898) true = box12132_5_gram50_right := by decide +kernel

private def box12132_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram50_left.bind (run row12132Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12132_5_gram51_run0 : Option (Grid 12) := box12132_5_gram51_run0Rows.map Grid.ofRows
private theorem box12132_5_gram51_run0_eq : (box12132_5_gram50_left.bind (run row12132Orientation.signs 1 0xa173)) = box12132_5_gram51_run0 := by decide +kernel

private theorem box12132_5_gram51_run : box12132_5_gram50_left.bind (run row12132Orientation.signs 1 0xa173) = box12132_5_gram51_run0 :=
  box12132_5_gram51_run0_eq

private def box12132_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram51_run0 0 0 1 10 (81667850810512) false).map Grid.toRows)
private def box12132_5_gram51_left : Option (Grid 12) := box12132_5_gram51_leftRows.map Grid.ofRows
private theorem box12132_5_gram51_left_eq : splitChild? row12132Orientation.signs box12132_5_gram51_run0 0 0 1 10 (81667850810512) false = box12132_5_gram51_left := by decide +kernel

private def box12132_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram51_run0 0 0 1 10 (81667850810512) true).map Grid.toRows)
private def box12132_5_gram51_right : Option (Grid 12) := box12132_5_gram51_rightRows.map Grid.ofRows
private theorem box12132_5_gram51_right_eq : splitChild? row12132Orientation.signs box12132_5_gram51_run0 0 0 1 10 (81667850810512) true = box12132_5_gram51_right := by decide +kernel

private def box12132_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram51_left.bind (run row12132Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box12132_5_gram52_run0 : Option (Grid 12) := box12132_5_gram52_run0Rows.map Grid.ofRows
private theorem box12132_5_gram52_run0_eq : (box12132_5_gram51_left.bind (run row12132Orientation.signs 2 0x21303210)) = box12132_5_gram52_run0 := by decide +kernel

private theorem box12132_5_gram52_run : box12132_5_gram51_left.bind (run row12132Orientation.signs 2 0x21303210) = box12132_5_gram52_run0 :=
  box12132_5_gram52_run0_eq

private def box12132_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram52_run0 0 0 1 5 (158601769485679) false).map Grid.toRows)
private def box12132_5_gram52_left : Option (Grid 12) := box12132_5_gram52_leftRows.map Grid.ofRows
private theorem box12132_5_gram52_left_eq : splitChild? row12132Orientation.signs box12132_5_gram52_run0 0 0 1 5 (158601769485679) false = box12132_5_gram52_left := by decide +kernel

private def box12132_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram52_run0 0 0 1 5 (158601769485679) true).map Grid.toRows)
private def box12132_5_gram52_right : Option (Grid 12) := box12132_5_gram52_rightRows.map Grid.ofRows
private theorem box12132_5_gram52_right_eq : splitChild? row12132Orientation.signs box12132_5_gram52_run0 0 0 1 5 (158601769485679) true = box12132_5_gram52_right := by decide +kernel

private def box12132_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram52_left.bind (run row12132Orientation.signs 19 0x724374a243a2437272a142a14271a251425172312130321021a5a152a2512130321021a5a251))).map Grid.toRows)
private def box12132_5_gram53_run0 : Option (Grid 12) := box12132_5_gram53_run0Rows.map Grid.ofRows
private theorem box12132_5_gram53_run0_eq : (box12132_5_gram52_left.bind (run row12132Orientation.signs 19 0x724374a243a2437272a142a14271a251425172312130321021a5a152a2512130321021a5a251)) = box12132_5_gram53_run0 := by decide +kernel

private theorem box12132_5_gram53_run : box12132_5_gram52_left.bind (run row12132Orientation.signs 19 0x724374a243a2437272a142a14271a251425172312130321021a5a152a2512130321021a5a251) = box12132_5_gram53_run0 :=
  box12132_5_gram53_run0_eq

def box12132_5_gram53 : Tree 12 := .close 19 0x724374a243a2437272a142a14271a251425172312130321021a5a152a2512130321021a5a251
private theorem box12132_5_gram53_checked : box12132_5_gram53.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram52_left = true :=
  Tree.checkToFrom_close_eq box12132_5_gram53_run (by decide +kernel)

private def box12132_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram52_right.bind (run row12132Orientation.signs 6 0x53212130321053a721537531))).map Grid.toRows)
private def box12132_5_gram54_run0 : Option (Grid 12) := box12132_5_gram54_run0Rows.map Grid.ofRows
private theorem box12132_5_gram54_run0_eq : (box12132_5_gram52_right.bind (run row12132Orientation.signs 6 0x53212130321053a721537531)) = box12132_5_gram54_run0 := by decide +kernel

private theorem box12132_5_gram54_run : box12132_5_gram52_right.bind (run row12132Orientation.signs 6 0x53212130321053a721537531) = box12132_5_gram54_run0 :=
  box12132_5_gram54_run0_eq

def box12132_5_gram54 : Tree 12 := .close 6 0x53212130321053a721537531
private theorem box12132_5_gram54_checked : box12132_5_gram54.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram52_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram54_run (by decide +kernel)

def box12132_5_gram52 : Tree 12 := .split 2 0x21303210 1 5 (158601769485679) box12132_5_gram53 box12132_5_gram54
private theorem box12132_5_gram52_checked : box12132_5_gram52.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram51_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram52_run box12132_5_gram52_left_eq box12132_5_gram52_right_eq box12132_5_gram53_checked box12132_5_gram54_checked

private def box12132_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram51_right.bind (run row12132Orientation.signs 14 0x53a7759397a193a153212130321093a753a721a5a194759191a4a371))).map Grid.toRows)
private def box12132_5_gram55_run0 : Option (Grid 12) := box12132_5_gram55_run0Rows.map Grid.ofRows
private theorem box12132_5_gram55_run0_eq : (box12132_5_gram51_right.bind (run row12132Orientation.signs 14 0x53a7759397a193a153212130321093a753a721a5a194759191a4a371)) = box12132_5_gram55_run0 := by decide +kernel

private theorem box12132_5_gram55_run : box12132_5_gram51_right.bind (run row12132Orientation.signs 14 0x53a7759397a193a153212130321093a753a721a5a194759191a4a371) = box12132_5_gram55_run0 :=
  box12132_5_gram55_run0_eq

def box12132_5_gram55 : Tree 12 := .close 14 0x53a7759397a193a153212130321093a753a721a5a194759191a4a371
private theorem box12132_5_gram55_checked : box12132_5_gram55.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram55_run (by decide +kernel)

def box12132_5_gram51 : Tree 12 := .split 1 0xa173 1 10 (81667850810512) box12132_5_gram52 box12132_5_gram55
private theorem box12132_5_gram51_checked : box12132_5_gram51.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram51_run box12132_5_gram51_left_eq box12132_5_gram51_right_eq box12132_5_gram52_checked box12132_5_gram55_checked

private def box12132_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram50_right.bind (run row12132Orientation.signs 1 0x93a7))).map Grid.toRows)
private def box12132_5_gram56_run0 : Option (Grid 12) := box12132_5_gram56_run0Rows.map Grid.ofRows
private theorem box12132_5_gram56_run0_eq : (box12132_5_gram50_right.bind (run row12132Orientation.signs 1 0x93a7)) = box12132_5_gram56_run0 := by decide +kernel

private theorem box12132_5_gram56_run : box12132_5_gram50_right.bind (run row12132Orientation.signs 1 0x93a7) = box12132_5_gram56_run0 :=
  box12132_5_gram56_run0_eq

private def box12132_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram56_run0 0 0 1 10 (85077629732278) false).map Grid.toRows)
private def box12132_5_gram56_left : Option (Grid 12) := box12132_5_gram56_leftRows.map Grid.ofRows
private theorem box12132_5_gram56_left_eq : splitChild? row12132Orientation.signs box12132_5_gram56_run0 0 0 1 10 (85077629732278) false = box12132_5_gram56_left := by decide +kernel

private def box12132_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram56_run0 0 0 1 10 (85077629732278) true).map Grid.toRows)
private def box12132_5_gram56_right : Option (Grid 12) := box12132_5_gram56_rightRows.map Grid.ofRows
private theorem box12132_5_gram56_right_eq : splitChild? row12132Orientation.signs box12132_5_gram56_run0 0 0 1 10 (85077629732278) true = box12132_5_gram56_right := by decide +kernel

private def box12132_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram56_left.bind (run row12132Orientation.signs 7 0x21303210213032102130321021a5))).map Grid.toRows)
private def box12132_5_gram57_run0 : Option (Grid 12) := box12132_5_gram57_run0Rows.map Grid.ofRows
private theorem box12132_5_gram57_run0_eq : (box12132_5_gram56_left.bind (run row12132Orientation.signs 7 0x21303210213032102130321021a5)) = box12132_5_gram57_run0 := by decide +kernel

private theorem box12132_5_gram57_run : box12132_5_gram56_left.bind (run row12132Orientation.signs 7 0x21303210213032102130321021a5) = box12132_5_gram57_run0 :=
  box12132_5_gram57_run0_eq

private def box12132_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram57_run0 0 0 1 5 (158601769485679) false).map Grid.toRows)
private def box12132_5_gram57_left : Option (Grid 12) := box12132_5_gram57_leftRows.map Grid.ofRows
private theorem box12132_5_gram57_left_eq : splitChild? row12132Orientation.signs box12132_5_gram57_run0 0 0 1 5 (158601769485679) false = box12132_5_gram57_left := by decide +kernel

private def box12132_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_5_gram57_run0 0 0 1 5 (158601769485679) true).map Grid.toRows)
private def box12132_5_gram57_right : Option (Grid 12) := box12132_5_gram57_rightRows.map Grid.ofRows
private theorem box12132_5_gram57_right_eq : splitChild? row12132Orientation.signs box12132_5_gram57_run0 0 0 1 5 (158601769485679) true = box12132_5_gram57_right := by decide +kernel

private def box12132_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram57_left.bind (run row12132Orientation.signs 32 0x975475a3759397a274a254a297a154a193a192a172a142a175914271a25142517231a32153212130321093a792a521a591a4a253a132a251a32153212130321021a5a251))).map Grid.toRows)
private def box12132_5_gram58_run0 : Option (Grid 12) := box12132_5_gram58_run0Rows.map Grid.ofRows
private theorem box12132_5_gram58_run0_eq : (box12132_5_gram57_left.bind (run row12132Orientation.signs 32 0x975475a3759397a274a254a297a154a193a192a172a142a175914271a25142517231a32153212130321093a792a521a591a4a253a132a251a32153212130321021a5a251)) = box12132_5_gram58_run0 := by decide +kernel

private def box12132_5_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram58_run0.bind (run row12132Orientation.signs 2 0x975475a3))).map Grid.toRows)
private def box12132_5_gram58_run32 : Option (Grid 12) := box12132_5_gram58_run32Rows.map Grid.ofRows
private theorem box12132_5_gram58_run32_eq : (box12132_5_gram58_run0.bind (run row12132Orientation.signs 2 0x975475a3)) = box12132_5_gram58_run32 := by decide +kernel

private theorem box12132_5_gram58_run : box12132_5_gram57_left.bind (run row12132Orientation.signs 34 0x975475a3759397a274a254a297a154a193a192a172a142a175914271a25142517231a32153212130321093a792a521a591a4a253a132a251a32153212130321021a5a251) = box12132_5_gram58_run32 :=
  run_from_eq row12132Orientation.signs 32 2 0x975475a3759397a274a254a297a154a193a192a172a142a175914271a25142517231a32153212130321093a792a521a591a4a253a132a251a32153212130321021a5a251 box12132_5_gram58_run0_eq (box12132_5_gram58_run32_eq)

def box12132_5_gram58 : Tree 12 := .close 34 0x975475a3759397a274a254a297a154a193a192a172a142a175914271a25142517231a32153212130321093a792a521a591a4a253a132a251a32153212130321021a5a251
private theorem box12132_5_gram58_checked : box12132_5_gram58.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram57_left = true :=
  Tree.checkToFrom_close_eq box12132_5_gram58_run (by decide +kernel)

private def box12132_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram57_right.bind (run row12132Orientation.signs 6 0x21a5a2535321213032102153))).map Grid.toRows)
private def box12132_5_gram59_run0 : Option (Grid 12) := box12132_5_gram59_run0Rows.map Grid.ofRows
private theorem box12132_5_gram59_run0_eq : (box12132_5_gram57_right.bind (run row12132Orientation.signs 6 0x21a5a2535321213032102153)) = box12132_5_gram59_run0 := by decide +kernel

private theorem box12132_5_gram59_run : box12132_5_gram57_right.bind (run row12132Orientation.signs 6 0x21a5a2535321213032102153) = box12132_5_gram59_run0 :=
  box12132_5_gram59_run0_eq

def box12132_5_gram59 : Tree 12 := .close 6 0x21a5a2535321213032102153
private theorem box12132_5_gram59_checked : box12132_5_gram59.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram57_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram59_run (by decide +kernel)

def box12132_5_gram57 : Tree 12 := .split 7 0x21303210213032102130321021a5 1 5 (158601769485679) box12132_5_gram58 box12132_5_gram59
private theorem box12132_5_gram57_checked : box12132_5_gram57.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram56_left = true :=
  Tree.checkToFrom_split_eq box12132_5_gram57_run box12132_5_gram57_left_eq box12132_5_gram57_right_eq box12132_5_gram58_checked box12132_5_gram59_checked

private def box12132_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_5_gram56_right.bind (run row12132Orientation.signs 20 0x705275917291923121309210321093a791a4a19497a193a190312130321021a591a4a19493a191a4))).map Grid.toRows)
private def box12132_5_gram60_run0 : Option (Grid 12) := box12132_5_gram60_run0Rows.map Grid.ofRows
private theorem box12132_5_gram60_run0_eq : (box12132_5_gram56_right.bind (run row12132Orientation.signs 20 0x705275917291923121309210321093a791a4a19497a193a190312130321021a591a4a19493a191a4)) = box12132_5_gram60_run0 := by decide +kernel

private theorem box12132_5_gram60_run : box12132_5_gram56_right.bind (run row12132Orientation.signs 20 0x705275917291923121309210321093a791a4a19497a193a190312130321021a591a4a19493a191a4) = box12132_5_gram60_run0 :=
  box12132_5_gram60_run0_eq

def box12132_5_gram60 : Tree 12 := .close 20 0x705275917291923121309210321093a791a4a19497a193a190312130321021a591a4a19493a191a4
private theorem box12132_5_gram60_checked : box12132_5_gram60.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram56_right = true :=
  Tree.checkToFrom_close_eq box12132_5_gram60_run (by decide +kernel)

def box12132_5_gram56 : Tree 12 := .split 1 0x93a7 1 10 (85077629732278) box12132_5_gram57 box12132_5_gram60
private theorem box12132_5_gram56_checked : box12132_5_gram56.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box12132_5_gram56_run box12132_5_gram56_left_eq box12132_5_gram56_right_eq box12132_5_gram57_checked box12132_5_gram60_checked

def box12132_5_gram50 : Tree 12 := .split 0 0x0 3 10 (-112494026408898) box12132_5_gram51 box12132_5_gram56
private theorem box12132_5_gram50_checked : box12132_5_gram50.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box12132_5_gram50_run box12132_5_gram50_left_eq box12132_5_gram50_right_eq box12132_5_gram51_checked box12132_5_gram56_checked

def box12132_5_gram20 : Tree 12 := .split 0 0x0 1 5 (111199040391249) box12132_5_gram21 box12132_5_gram50
private theorem box12132_5_gram20_checked : box12132_5_gram20.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12132_5_gram20_run box12132_5_gram20_left_eq box12132_5_gram20_right_eq box12132_5_gram21_checked box12132_5_gram50_checked

def box12132_5_gram0 : Tree 12 := .split 6 0x21303210a194213091a451a4 1 5 (16393582202388) box12132_5_gram1 box12132_5_gram20
private theorem box12132_5_gram0_checked : box12132_5_gram0.checkToFrom row12132Orientation.signs (fun _ => false) box12132_5_start = true :=
  Tree.checkToFrom_split_eq box12132_5_gram0_run box12132_5_gram0_left_eq box12132_5_gram0_right_eq box12132_5_gram1_checked box12132_5_gram20_checked

def box12132_5 : CoherenceTree 12 := .box box12132_5_gram0

theorem box12132_5_checked : box12132_5.withAngles row12132Pattern row12132Orientation.signs row12132Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12132Pattern) (s := row12132Orientation.signs) (cuts := row12132Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12132_5_gram0)
    box12132_5_start_eq box12132_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
