module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds

/-! # Gram checks for row 27034 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram3_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_7_gram4_run0 : Option (Grid 12) := box27034_7_gram4_run0Rows.map Grid.ofRows
private theorem box27034_7_gram4_run0_eq : (box27034_7_gram3_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_7_gram4_run0 := by decide +kernel

private theorem box27034_7_gram4_run : box27034_7_gram3_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_7_gram4_run0 :=
  box27034_7_gram4_run0_eq

private def box27034_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram4_run0 0 0 0 6 (88290880972452) false).map Grid.toRows)
private def box27034_7_gram4_left : Option (Grid 12) := box27034_7_gram4_leftRows.map Grid.ofRows
private theorem box27034_7_gram4_left_eq : splitChild? row27034Orientation.signs box27034_7_gram4_run0 0 0 0 6 (88290880972452) false = box27034_7_gram4_left := by decide +kernel

private def box27034_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram4_run0 0 0 0 6 (88290880972452) true).map Grid.toRows)
private def box27034_7_gram4_right : Option (Grid 12) := box27034_7_gram4_rightRows.map Grid.ofRows
private theorem box27034_7_gram4_right_eq : splitChild? row27034Orientation.signs box27034_7_gram4_run0 0 0 0 6 (88290880972452) true = box27034_7_gram4_right := by decide +kernel

private def box27034_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram4_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_7_gram5_run0 : Option (Grid 12) := box27034_7_gram5_run0Rows.map Grid.ofRows
private theorem box27034_7_gram5_run0_eq : (box27034_7_gram4_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_7_gram5_run0 := by decide +kernel

private theorem box27034_7_gram5_run : box27034_7_gram4_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_7_gram5_run0 :=
  box27034_7_gram5_run0_eq

private def box27034_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram5_run0 0 0 0 11 (-29257607385174) false).map Grid.toRows)
private def box27034_7_gram5_left : Option (Grid 12) := box27034_7_gram5_leftRows.map Grid.ofRows
private theorem box27034_7_gram5_left_eq : splitChild? row27034Orientation.signs box27034_7_gram5_run0 0 0 0 11 (-29257607385174) false = box27034_7_gram5_left := by decide +kernel

private def box27034_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram5_run0 0 0 0 11 (-29257607385174) true).map Grid.toRows)
private def box27034_7_gram5_right : Option (Grid 12) := box27034_7_gram5_rightRows.map Grid.ofRows
private theorem box27034_7_gram5_right_eq : splitChild? row27034Orientation.signs box27034_7_gram5_run0 0 0 0 11 (-29257607385174) true = box27034_7_gram5_right := by decide +kernel

private def box27034_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram5_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410))).map Grid.toRows)
private def box27034_7_gram6_run0 : Option (Grid 12) := box27034_7_gram6_run0Rows.map Grid.ofRows
private theorem box27034_7_gram6_run0_eq : (box27034_7_gram5_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410)) = box27034_7_gram6_run0 := by decide +kernel

private theorem box27034_7_gram6_run : box27034_7_gram5_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410) = box27034_7_gram6_run0 :=
  box27034_7_gram6_run0_eq

private def box27034_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram6_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram6_left : Option (Grid 12) := box27034_7_gram6_leftRows.map Grid.ofRows
private theorem box27034_7_gram6_left_eq : splitChild? row27034Orientation.signs box27034_7_gram6_run0 0 0 4 6 (-160344178163677) false = box27034_7_gram6_left := by decide +kernel

private def box27034_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram6_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram6_right : Option (Grid 12) := box27034_7_gram6_rightRows.map Grid.ofRows
private theorem box27034_7_gram6_right_eq : splitChild? row27034Orientation.signs box27034_7_gram6_run0 0 0 4 6 (-160344178163677) true = box27034_7_gram6_right := by decide +kernel

private def box27034_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram6_left.bind (run row27034Orientation.signs 4 0x84b3b340b4966140))).map Grid.toRows)
private def box27034_7_gram7_run0 : Option (Grid 12) := box27034_7_gram7_run0Rows.map Grid.ofRows
private theorem box27034_7_gram7_run0_eq : (box27034_7_gram6_left.bind (run row27034Orientation.signs 4 0x84b3b340b4966140)) = box27034_7_gram7_run0 := by decide +kernel

private theorem box27034_7_gram7_run : box27034_7_gram6_left.bind (run row27034Orientation.signs 4 0x84b3b340b4966140) = box27034_7_gram7_run0 :=
  box27034_7_gram7_run0_eq

private def box27034_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram7_run0 0 0 0 6 (54718741222616) false).map Grid.toRows)
private def box27034_7_gram7_left : Option (Grid 12) := box27034_7_gram7_leftRows.map Grid.ofRows
private theorem box27034_7_gram7_left_eq : splitChild? row27034Orientation.signs box27034_7_gram7_run0 0 0 0 6 (54718741222616) false = box27034_7_gram7_left := by decide +kernel

private def box27034_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram7_run0 0 0 0 6 (54718741222616) true).map Grid.toRows)
private def box27034_7_gram7_right : Option (Grid 12) := box27034_7_gram7_rightRows.map Grid.ofRows
private theorem box27034_7_gram7_right_eq : splitChild? row27034Orientation.signs box27034_7_gram7_run0 0 0 0 6 (54718741222616) true = box27034_7_gram7_right := by decide +kernel

private def box27034_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram7_left.bind (run row27034Orientation.signs 9 0x843080b49043843080b49364906263406310))).map Grid.toRows)
private def box27034_7_gram8_run0 : Option (Grid 12) := box27034_7_gram8_run0Rows.map Grid.ofRows
private theorem box27034_7_gram8_run0_eq : (box27034_7_gram7_left.bind (run row27034Orientation.signs 9 0x843080b49043843080b49364906263406310)) = box27034_7_gram8_run0 := by decide +kernel

private theorem box27034_7_gram8_run : box27034_7_gram7_left.bind (run row27034Orientation.signs 9 0x843080b49043843080b49364906263406310) = box27034_7_gram8_run0 :=
  box27034_7_gram8_run0_eq

private def box27034_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram8_run0 0 0 0 11 (-52857705163089) false).map Grid.toRows)
private def box27034_7_gram8_left : Option (Grid 12) := box27034_7_gram8_leftRows.map Grid.ofRows
private theorem box27034_7_gram8_left_eq : splitChild? row27034Orientation.signs box27034_7_gram8_run0 0 0 0 11 (-52857705163089) false = box27034_7_gram8_left := by decide +kernel

private def box27034_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram8_run0 0 0 0 11 (-52857705163089) true).map Grid.toRows)
private def box27034_7_gram8_right : Option (Grid 12) := box27034_7_gram8_rightRows.map Grid.ofRows
private theorem box27034_7_gram8_right_eq : splitChild? row27034Orientation.signs box27034_7_gram8_run0 0 0 0 11 (-52857705163089) true = box27034_7_gram8_right := by decide +kernel

private def box27034_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram8_left.bind (run row27034Orientation.signs 3 0xb08484b0b410))).map Grid.toRows)
private def box27034_7_gram9_run0 : Option (Grid 12) := box27034_7_gram9_run0Rows.map Grid.ofRows
private theorem box27034_7_gram9_run0_eq : (box27034_7_gram8_left.bind (run row27034Orientation.signs 3 0xb08484b0b410)) = box27034_7_gram9_run0 := by decide +kernel

private theorem box27034_7_gram9_run : box27034_7_gram8_left.bind (run row27034Orientation.signs 3 0xb08484b0b410) = box27034_7_gram9_run0 :=
  box27034_7_gram9_run0_eq

def box27034_7_gram9 : Tree 12 := .close 3 0xb08484b0b410
private theorem box27034_7_gram9_checked : box27034_7_gram9.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram9_run (by decide +kernel)

private def box27034_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram8_right.bind (run row27034Orientation.signs 3 0xb496b940b460))).map Grid.toRows)
private def box27034_7_gram10_run0 : Option (Grid 12) := box27034_7_gram10_run0Rows.map Grid.ofRows
private theorem box27034_7_gram10_run0_eq : (box27034_7_gram8_right.bind (run row27034Orientation.signs 3 0xb496b940b460)) = box27034_7_gram10_run0 := by decide +kernel

private theorem box27034_7_gram10_run : box27034_7_gram8_right.bind (run row27034Orientation.signs 3 0xb496b940b460) = box27034_7_gram10_run0 :=
  box27034_7_gram10_run0_eq

def box27034_7_gram10 : Tree 12 := .close 3 0xb496b940b460
private theorem box27034_7_gram10_checked : box27034_7_gram10.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram10_run (by decide +kernel)

def box27034_7_gram8 : Tree 12 := .split 9 0x843080b49043843080b49364906263406310 0 11 (-52857705163089) box27034_7_gram9 box27034_7_gram10
private theorem box27034_7_gram8_checked : box27034_7_gram8.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram8_run box27034_7_gram8_left_eq box27034_7_gram8_right_eq box27034_7_gram9_checked box27034_7_gram10_checked

private def box27034_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram7_right.bind (run row27034Orientation.signs 8 0x843080b4843080b49043936463406310))).map Grid.toRows)
private def box27034_7_gram11_run0 : Option (Grid 12) := box27034_7_gram11_run0Rows.map Grid.ofRows
private theorem box27034_7_gram11_run0_eq : (box27034_7_gram7_right.bind (run row27034Orientation.signs 8 0x843080b4843080b49043936463406310)) = box27034_7_gram11_run0 := by decide +kernel

private theorem box27034_7_gram11_run : box27034_7_gram7_right.bind (run row27034Orientation.signs 8 0x843080b4843080b49043936463406310) = box27034_7_gram11_run0 :=
  box27034_7_gram11_run0_eq

private def box27034_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram11_run0 0 0 0 11 (-52857705163089) false).map Grid.toRows)
private def box27034_7_gram11_left : Option (Grid 12) := box27034_7_gram11_leftRows.map Grid.ofRows
private theorem box27034_7_gram11_left_eq : splitChild? row27034Orientation.signs box27034_7_gram11_run0 0 0 0 11 (-52857705163089) false = box27034_7_gram11_left := by decide +kernel

private def box27034_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram11_run0 0 0 0 11 (-52857705163089) true).map Grid.toRows)
private def box27034_7_gram11_right : Option (Grid 12) := box27034_7_gram11_rightRows.map Grid.ofRows
private theorem box27034_7_gram11_right_eq : splitChild? row27034Orientation.signs box27034_7_gram11_run0 0 0 0 11 (-52857705163089) true = box27034_7_gram11_right := by decide +kernel

private def box27034_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram11_left.bind (run row27034Orientation.signs 3 0xb08484b0b410))).map Grid.toRows)
private def box27034_7_gram12_run0 : Option (Grid 12) := box27034_7_gram12_run0Rows.map Grid.ofRows
private theorem box27034_7_gram12_run0_eq : (box27034_7_gram11_left.bind (run row27034Orientation.signs 3 0xb08484b0b410)) = box27034_7_gram12_run0 := by decide +kernel

private theorem box27034_7_gram12_run : box27034_7_gram11_left.bind (run row27034Orientation.signs 3 0xb08484b0b410) = box27034_7_gram12_run0 :=
  box27034_7_gram12_run0_eq

def box27034_7_gram12 : Tree 12 := .close 3 0xb08484b0b410
private theorem box27034_7_gram12_checked : box27034_7_gram12.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram12_run (by decide +kernel)

private def box27034_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram11_right.bind (run row27034Orientation.signs 2 0xb260b410))).map Grid.toRows)
private def box27034_7_gram13_run0 : Option (Grid 12) := box27034_7_gram13_run0Rows.map Grid.ofRows
private theorem box27034_7_gram13_run0_eq : (box27034_7_gram11_right.bind (run row27034Orientation.signs 2 0xb260b410)) = box27034_7_gram13_run0 := by decide +kernel

private theorem box27034_7_gram13_run : box27034_7_gram11_right.bind (run row27034Orientation.signs 2 0xb260b410) = box27034_7_gram13_run0 :=
  box27034_7_gram13_run0_eq

private def box27034_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram13_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram13_left : Option (Grid 12) := box27034_7_gram13_leftRows.map Grid.ofRows
private theorem box27034_7_gram13_left_eq : splitChild? row27034Orientation.signs box27034_7_gram13_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram13_left := by decide +kernel

private def box27034_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram13_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram13_right : Option (Grid 12) := box27034_7_gram13_rightRows.map Grid.ofRows
private theorem box27034_7_gram13_right_eq : splitChild? row27034Orientation.signs box27034_7_gram13_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram13_right := by decide +kernel

private def box27034_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram13_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460))).map Grid.toRows)
private def box27034_7_gram14_run0 : Option (Grid 12) := box27034_7_gram14_run0Rows.map Grid.ofRows
private theorem box27034_7_gram14_run0_eq : (box27034_7_gram13_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460)) = box27034_7_gram14_run0 := by decide +kernel

private theorem box27034_7_gram14_run : box27034_7_gram13_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460) = box27034_7_gram14_run0 :=
  box27034_7_gram14_run0_eq

def box27034_7_gram14 : Tree 12 := .close 5 0x906292b690b4b964b460
private theorem box27034_7_gram14_checked : box27034_7_gram14.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram14_run (by decide +kernel)

private def box27034_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram13_right.bind (run row27034Orientation.signs 4 0x906292b690b4b964))).map Grid.toRows)
private def box27034_7_gram15_run0 : Option (Grid 12) := box27034_7_gram15_run0Rows.map Grid.ofRows
private theorem box27034_7_gram15_run0_eq : (box27034_7_gram13_right.bind (run row27034Orientation.signs 4 0x906292b690b4b964)) = box27034_7_gram15_run0 := by decide +kernel

private theorem box27034_7_gram15_run : box27034_7_gram13_right.bind (run row27034Orientation.signs 4 0x906292b690b4b964) = box27034_7_gram15_run0 :=
  box27034_7_gram15_run0_eq

def box27034_7_gram15 : Tree 12 := .close 4 0x906292b690b4b964
private theorem box27034_7_gram15_checked : box27034_7_gram15.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram15_run (by decide +kernel)

def box27034_7_gram13 : Tree 12 := .split 2 0xb260b410 4 6 (-183543774278827) box27034_7_gram14 box27034_7_gram15
private theorem box27034_7_gram13_checked : box27034_7_gram13.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram13_run box27034_7_gram13_left_eq box27034_7_gram13_right_eq box27034_7_gram14_checked box27034_7_gram15_checked

def box27034_7_gram11 : Tree 12 := .split 8 0x843080b4843080b49043936463406310 0 11 (-52857705163089) box27034_7_gram12 box27034_7_gram13
private theorem box27034_7_gram11_checked : box27034_7_gram11.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram11_run box27034_7_gram11_left_eq box27034_7_gram11_right_eq box27034_7_gram12_checked box27034_7_gram13_checked

def box27034_7_gram7 : Tree 12 := .split 4 0x84b3b340b4966140 0 6 (54718741222616) box27034_7_gram8 box27034_7_gram11
private theorem box27034_7_gram7_checked : box27034_7_gram7.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram7_run box27034_7_gram7_left_eq box27034_7_gram7_right_eq box27034_7_gram8_checked box27034_7_gram11_checked

private theorem box27034_7_gram16_run : box27034_7_gram6_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram6_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram6_right

private def box27034_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram6_right 0 0 0 6 (54718741222616) false).map Grid.toRows)
private def box27034_7_gram16_left : Option (Grid 12) := box27034_7_gram16_leftRows.map Grid.ofRows
private theorem box27034_7_gram16_left_eq : splitChild? row27034Orientation.signs box27034_7_gram6_right 0 0 0 6 (54718741222616) false = box27034_7_gram16_left := by decide +kernel

private def box27034_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram6_right 0 0 0 6 (54718741222616) true).map Grid.toRows)
private def box27034_7_gram16_right : Option (Grid 12) := box27034_7_gram16_rightRows.map Grid.ofRows
private theorem box27034_7_gram16_right_eq : splitChild? row27034Orientation.signs box27034_7_gram6_right 0 0 0 6 (54718741222616) true = box27034_7_gram16_right := by decide +kernel

private def box27034_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram16_left.bind (run row27034Orientation.signs 13 0x421021303210936442312130631032108061b460426021606140))).map Grid.toRows)
private def box27034_7_gram17_run0 : Option (Grid 12) := box27034_7_gram17_run0Rows.map Grid.ofRows
private theorem box27034_7_gram17_run0_eq : (box27034_7_gram16_left.bind (run row27034Orientation.signs 13 0x421021303210936442312130631032108061b460426021606140)) = box27034_7_gram17_run0 := by decide +kernel

private theorem box27034_7_gram17_run : box27034_7_gram16_left.bind (run row27034Orientation.signs 13 0x421021303210936442312130631032108061b460426021606140) = box27034_7_gram17_run0 :=
  box27034_7_gram17_run0_eq

private def box27034_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram17_run0 0 0 0 11 (-52857705163089) false).map Grid.toRows)
private def box27034_7_gram17_left : Option (Grid 12) := box27034_7_gram17_leftRows.map Grid.ofRows
private theorem box27034_7_gram17_left_eq : splitChild? row27034Orientation.signs box27034_7_gram17_run0 0 0 0 11 (-52857705163089) false = box27034_7_gram17_left := by decide +kernel

private def box27034_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram17_run0 0 0 0 11 (-52857705163089) true).map Grid.toRows)
private def box27034_7_gram17_right : Option (Grid 12) := box27034_7_gram17_rightRows.map Grid.ofRows
private theorem box27034_7_gram17_right_eq : splitChild? row27034Orientation.signs box27034_7_gram17_run0 0 0 0 11 (-52857705163089) true = box27034_7_gram17_right := by decide +kernel

private def box27034_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram17_left.bind (run row27034Orientation.signs 5 0x40b884b3b48384b0b340))).map Grid.toRows)
private def box27034_7_gram18_run0 : Option (Grid 12) := box27034_7_gram18_run0Rows.map Grid.ofRows
private theorem box27034_7_gram18_run0_eq : (box27034_7_gram17_left.bind (run row27034Orientation.signs 5 0x40b884b3b48384b0b340)) = box27034_7_gram18_run0 := by decide +kernel

private theorem box27034_7_gram18_run : box27034_7_gram17_left.bind (run row27034Orientation.signs 5 0x40b884b3b48384b0b340) = box27034_7_gram18_run0 :=
  box27034_7_gram18_run0_eq

def box27034_7_gram18 : Tree 12 := .close 5 0x40b884b3b48384b0b340
private theorem box27034_7_gram18_checked : box27034_7_gram18.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram18_run (by decide +kernel)

private def box27034_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram17_right.bind (run row27034Orientation.signs 18 0x21404296923191849843843098b680b48640843080b49143843093b480b484b3b460b340))).map Grid.toRows)
private def box27034_7_gram19_run0 : Option (Grid 12) := box27034_7_gram19_run0Rows.map Grid.ofRows
private theorem box27034_7_gram19_run0_eq : (box27034_7_gram17_right.bind (run row27034Orientation.signs 18 0x21404296923191849843843098b680b48640843080b49143843093b480b484b3b460b340)) = box27034_7_gram19_run0 := by decide +kernel

private theorem box27034_7_gram19_run : box27034_7_gram17_right.bind (run row27034Orientation.signs 18 0x21404296923191849843843098b680b48640843080b49143843093b480b484b3b460b340) = box27034_7_gram19_run0 :=
  box27034_7_gram19_run0_eq

def box27034_7_gram19 : Tree 12 := .close 18 0x21404296923191849843843098b680b48640843080b49143843093b480b484b3b460b340
private theorem box27034_7_gram19_checked : box27034_7_gram19.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram19_run (by decide +kernel)

def box27034_7_gram17 : Tree 12 := .split 13 0x421021303210936442312130631032108061b460426021606140 0 11 (-52857705163089) box27034_7_gram18 box27034_7_gram19
private theorem box27034_7_gram17_checked : box27034_7_gram17.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram17_run box27034_7_gram17_left_eq box27034_7_gram17_right_eq box27034_7_gram18_checked box27034_7_gram19_checked

private def box27034_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram16_right.bind (run row27034Orientation.signs 4 0x9043936463406310))).map Grid.toRows)
private def box27034_7_gram20_run0 : Option (Grid 12) := box27034_7_gram20_run0Rows.map Grid.ofRows
private theorem box27034_7_gram20_run0_eq : (box27034_7_gram16_right.bind (run row27034Orientation.signs 4 0x9043936463406310)) = box27034_7_gram20_run0 := by decide +kernel

private theorem box27034_7_gram20_run : box27034_7_gram16_right.bind (run row27034Orientation.signs 4 0x9043936463406310) = box27034_7_gram20_run0 :=
  box27034_7_gram20_run0_eq

private def box27034_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram20_run0 0 0 0 11 (-52857705163089) false).map Grid.toRows)
private def box27034_7_gram20_left : Option (Grid 12) := box27034_7_gram20_leftRows.map Grid.ofRows
private theorem box27034_7_gram20_left_eq : splitChild? row27034Orientation.signs box27034_7_gram20_run0 0 0 0 11 (-52857705163089) false = box27034_7_gram20_left := by decide +kernel

private def box27034_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram20_run0 0 0 0 11 (-52857705163089) true).map Grid.toRows)
private def box27034_7_gram20_right : Option (Grid 12) := box27034_7_gram20_rightRows.map Grid.ofRows
private theorem box27034_7_gram20_right_eq : splitChild? row27034Orientation.signs box27034_7_gram20_run0 0 0 0 11 (-52857705163089) true = box27034_7_gram20_right := by decide +kernel

private def box27034_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram20_left.bind (run row27034Orientation.signs 26 0xb08484b0b4808430b49680b4b483b940b340843080b4b48380439062b34092b6b96484b3b483b340b483b340b460b260b410b310))).map Grid.toRows)
private def box27034_7_gram21_run0 : Option (Grid 12) := box27034_7_gram21_run0Rows.map Grid.ofRows
private theorem box27034_7_gram21_run0_eq : (box27034_7_gram20_left.bind (run row27034Orientation.signs 26 0xb08484b0b4808430b49680b4b483b940b340843080b4b48380439062b34092b6b96484b3b483b340b483b340b460b260b410b310)) = box27034_7_gram21_run0 := by decide +kernel

private theorem box27034_7_gram21_run : box27034_7_gram20_left.bind (run row27034Orientation.signs 26 0xb08484b0b4808430b49680b4b483b940b340843080b4b48380439062b34092b6b96484b3b483b340b483b340b460b260b410b310) = box27034_7_gram21_run0 :=
  box27034_7_gram21_run0_eq

def box27034_7_gram21 : Tree 12 := .close 26 0xb08484b0b4808430b49680b4b483b940b340843080b4b48380439062b34092b6b96484b3b483b340b483b340b460b260b410b310
private theorem box27034_7_gram21_checked : box27034_7_gram21.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram21_run (by decide +kernel)

private def box27034_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram20_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_7_gram22_run0 : Option (Grid 12) := box27034_7_gram22_run0Rows.map Grid.ofRows
private theorem box27034_7_gram22_run0_eq : (box27034_7_gram20_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_7_gram22_run0 := by decide +kernel

private theorem box27034_7_gram22_run : box27034_7_gram20_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_7_gram22_run0 :=
  box27034_7_gram22_run0_eq

private def box27034_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram22_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram22_left : Option (Grid 12) := box27034_7_gram22_leftRows.map Grid.ofRows
private theorem box27034_7_gram22_left_eq : splitChild? row27034Orientation.signs box27034_7_gram22_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram22_left := by decide +kernel

private def box27034_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram22_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram22_right : Option (Grid 12) := box27034_7_gram22_rightRows.map Grid.ofRows
private theorem box27034_7_gram22_right_eq : splitChild? row27034Orientation.signs box27034_7_gram22_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram22_right := by decide +kernel

private def box27034_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram22_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_7_gram23_run0 : Option (Grid 12) := box27034_7_gram23_run0Rows.map Grid.ofRows
private theorem box27034_7_gram23_run0_eq : (box27034_7_gram22_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_7_gram23_run0 := by decide +kernel

private theorem box27034_7_gram23_run : box27034_7_gram22_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_7_gram23_run0 :=
  box27034_7_gram23_run0_eq

def box27034_7_gram23 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_7_gram23_checked : box27034_7_gram23.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram23_run (by decide +kernel)

private def box27034_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram22_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_7_gram24_run0 : Option (Grid 12) := box27034_7_gram24_run0Rows.map Grid.ofRows
private theorem box27034_7_gram24_run0_eq : (box27034_7_gram22_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_7_gram24_run0 := by decide +kernel

private theorem box27034_7_gram24_run : box27034_7_gram22_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_7_gram24_run0 :=
  box27034_7_gram24_run0_eq

def box27034_7_gram24 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_7_gram24_checked : box27034_7_gram24.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram24_run (by decide +kernel)

def box27034_7_gram22 : Tree 12 := .split 1 0xb260 4 6 (-137144582048528) box27034_7_gram23 box27034_7_gram24
private theorem box27034_7_gram22_checked : box27034_7_gram22.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram22_run box27034_7_gram22_left_eq box27034_7_gram22_right_eq box27034_7_gram23_checked box27034_7_gram24_checked

def box27034_7_gram20 : Tree 12 := .split 4 0x9043936463406310 0 11 (-52857705163089) box27034_7_gram21 box27034_7_gram22
private theorem box27034_7_gram20_checked : box27034_7_gram20.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram20_run box27034_7_gram20_left_eq box27034_7_gram20_right_eq box27034_7_gram21_checked box27034_7_gram22_checked

def box27034_7_gram16 : Tree 12 := .split 0 0x0 0 6 (54718741222616) box27034_7_gram17 box27034_7_gram20
private theorem box27034_7_gram16_checked : box27034_7_gram16.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram16_run box27034_7_gram16_left_eq box27034_7_gram16_right_eq box27034_7_gram17_checked box27034_7_gram20_checked

def box27034_7_gram6 : Tree 12 := .split 5 0xb320321061b021b0b410 4 6 (-160344178163677) box27034_7_gram7 box27034_7_gram16
private theorem box27034_7_gram6_checked : box27034_7_gram6.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram6_run box27034_7_gram6_left_eq box27034_7_gram6_right_eq box27034_7_gram7_checked box27034_7_gram16_checked

private def box27034_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram5_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_7_gram25_run0 : Option (Grid 12) := box27034_7_gram25_run0Rows.map Grid.ofRows
private theorem box27034_7_gram25_run0_eq : (box27034_7_gram5_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_7_gram25_run0 := by decide +kernel

private theorem box27034_7_gram25_run : box27034_7_gram5_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_7_gram25_run0 :=
  box27034_7_gram25_run0_eq

private def box27034_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram25_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram25_left : Option (Grid 12) := box27034_7_gram25_leftRows.map Grid.ofRows
private theorem box27034_7_gram25_left_eq : splitChild? row27034Orientation.signs box27034_7_gram25_run0 0 0 4 6 (-160344178163677) false = box27034_7_gram25_left := by decide +kernel

private def box27034_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram25_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram25_right : Option (Grid 12) := box27034_7_gram25_rightRows.map Grid.ofRows
private theorem box27034_7_gram25_right_eq : splitChild? row27034Orientation.signs box27034_7_gram25_run0 0 0 4 6 (-160344178163677) true = box27034_7_gram25_right := by decide +kernel

private def box27034_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram25_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_7_gram26_run0 : Option (Grid 12) := box27034_7_gram26_run0Rows.map Grid.ofRows
private theorem box27034_7_gram26_run0_eq : (box27034_7_gram25_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_7_gram26_run0 := by decide +kernel

private theorem box27034_7_gram26_run : box27034_7_gram25_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_7_gram26_run0 :=
  box27034_7_gram26_run0_eq

private def box27034_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram26_run0 0 0 0 6 (54718741222616) false).map Grid.toRows)
private def box27034_7_gram26_left : Option (Grid 12) := box27034_7_gram26_leftRows.map Grid.ofRows
private theorem box27034_7_gram26_left_eq : splitChild? row27034Orientation.signs box27034_7_gram26_run0 0 0 0 6 (54718741222616) false = box27034_7_gram26_left := by decide +kernel

private def box27034_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram26_run0 0 0 0 6 (54718741222616) true).map Grid.toRows)
private def box27034_7_gram26_right : Option (Grid 12) := box27034_7_gram26_rightRows.map Grid.ofRows
private theorem box27034_7_gram26_right_eq : splitChild? row27034Orientation.signs box27034_7_gram26_run0 0 0 0 6 (54718741222616) true = box27034_7_gram26_right := by decide +kernel

private def box27034_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram26_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460))).map Grid.toRows)
private def box27034_7_gram27_run0 : Option (Grid 12) := box27034_7_gram27_run0Rows.map Grid.ofRows
private theorem box27034_7_gram27_run0_eq : (box27034_7_gram26_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460)) = box27034_7_gram27_run0 := by decide +kernel

private theorem box27034_7_gram27_run : box27034_7_gram26_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460) = box27034_7_gram27_run0 :=
  box27034_7_gram27_run0_eq

def box27034_7_gram27 : Tree 12 := .close 4 0xb496b94090b6b460
private theorem box27034_7_gram27_checked : box27034_7_gram27.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram27_run (by decide +kernel)

private def box27034_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram26_right.bind (run row27034Orientation.signs 6 0x9043936463406310614061b0))).map Grid.toRows)
private def box27034_7_gram28_run0 : Option (Grid 12) := box27034_7_gram28_run0Rows.map Grid.ofRows
private theorem box27034_7_gram28_run0_eq : (box27034_7_gram26_right.bind (run row27034Orientation.signs 6 0x9043936463406310614061b0)) = box27034_7_gram28_run0 := by decide +kernel

private theorem box27034_7_gram28_run : box27034_7_gram26_right.bind (run row27034Orientation.signs 6 0x9043936463406310614061b0) = box27034_7_gram28_run0 :=
  box27034_7_gram28_run0_eq

private def box27034_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram28_run0 0 0 0 11 (-5657509607259) false).map Grid.toRows)
private def box27034_7_gram28_left : Option (Grid 12) := box27034_7_gram28_leftRows.map Grid.ofRows
private theorem box27034_7_gram28_left_eq : splitChild? row27034Orientation.signs box27034_7_gram28_run0 0 0 0 11 (-5657509607259) false = box27034_7_gram28_left := by decide +kernel

private def box27034_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram28_run0 0 0 0 11 (-5657509607259) true).map Grid.toRows)
private def box27034_7_gram28_right : Option (Grid 12) := box27034_7_gram28_rightRows.map Grid.ofRows
private theorem box27034_7_gram28_right_eq : splitChild? row27034Orientation.signs box27034_7_gram28_run0 0 0 0 11 (-5657509607259) true = box27034_7_gram28_right := by decide +kernel

private def box27034_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram28_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_7_gram29_run0 : Option (Grid 12) := box27034_7_gram29_run0Rows.map Grid.ofRows
private theorem box27034_7_gram29_run0_eq : (box27034_7_gram28_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_7_gram29_run0 := by decide +kernel

private theorem box27034_7_gram29_run : box27034_7_gram28_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_7_gram29_run0 :=
  box27034_7_gram29_run0_eq

private def box27034_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram29_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram29_left : Option (Grid 12) := box27034_7_gram29_leftRows.map Grid.ofRows
private theorem box27034_7_gram29_left_eq : splitChild? row27034Orientation.signs box27034_7_gram29_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram29_left := by decide +kernel

private def box27034_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram29_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram29_right : Option (Grid 12) := box27034_7_gram29_rightRows.map Grid.ofRows
private theorem box27034_7_gram29_right_eq : splitChild? row27034Orientation.signs box27034_7_gram29_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram29_right := by decide +kernel

private def box27034_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram29_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_7_gram30_run0 : Option (Grid 12) := box27034_7_gram30_run0Rows.map Grid.ofRows
private theorem box27034_7_gram30_run0_eq : (box27034_7_gram29_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460)) = box27034_7_gram30_run0 := by decide +kernel

private theorem box27034_7_gram30_run : box27034_7_gram29_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460) = box27034_7_gram30_run0 :=
  box27034_7_gram30_run0_eq

def box27034_7_gram30 : Tree 12 := .close 7 0x9064906292b0b96090b4b964b460
private theorem box27034_7_gram30_checked : box27034_7_gram30.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram30_run (by decide +kernel)

private def box27034_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram29_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_7_gram31_run0 : Option (Grid 12) := box27034_7_gram31_run0Rows.map Grid.ofRows
private theorem box27034_7_gram31_run0_eq : (box27034_7_gram29_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_7_gram31_run0 := by decide +kernel

private theorem box27034_7_gram31_run : box27034_7_gram29_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_7_gram31_run0 :=
  box27034_7_gram31_run0_eq

def box27034_7_gram31 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_7_gram31_checked : box27034_7_gram31.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram31_run (by decide +kernel)

def box27034_7_gram29 : Tree 12 := .split 1 0xb260 4 6 (-183543774278827) box27034_7_gram30 box27034_7_gram31
private theorem box27034_7_gram29_checked : box27034_7_gram29.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram29_run box27034_7_gram29_left_eq box27034_7_gram29_right_eq box27034_7_gram30_checked box27034_7_gram31_checked

private def box27034_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram28_right.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_7_gram32_run0 : Option (Grid 12) := box27034_7_gram32_run0Rows.map Grid.ofRows
private theorem box27034_7_gram32_run0_eq : (box27034_7_gram28_right.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_7_gram32_run0 := by decide +kernel

private theorem box27034_7_gram32_run : box27034_7_gram28_right.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_7_gram32_run0 :=
  box27034_7_gram32_run0_eq

private def box27034_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram32_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram32_left : Option (Grid 12) := box27034_7_gram32_leftRows.map Grid.ofRows
private theorem box27034_7_gram32_left_eq : splitChild? row27034Orientation.signs box27034_7_gram32_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram32_left := by decide +kernel

private def box27034_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram32_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram32_right : Option (Grid 12) := box27034_7_gram32_rightRows.map Grid.ofRows
private theorem box27034_7_gram32_right_eq : splitChild? row27034Orientation.signs box27034_7_gram32_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram32_right := by decide +kernel

private def box27034_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram32_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964))).map Grid.toRows)
private def box27034_7_gram33_run0 : Option (Grid 12) := box27034_7_gram33_run0Rows.map Grid.ofRows
private theorem box27034_7_gram33_run0_eq : (box27034_7_gram32_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964)) = box27034_7_gram33_run0 := by decide +kernel

private theorem box27034_7_gram33_run : box27034_7_gram32_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964) = box27034_7_gram33_run0 :=
  box27034_7_gram33_run0_eq

def box27034_7_gram33 : Tree 12 := .close 6 0x9064906292b0b96090b4b964
private theorem box27034_7_gram33_checked : box27034_7_gram33.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram33_run (by decide +kernel)

private def box27034_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram32_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460))).map Grid.toRows)
private def box27034_7_gram34_run0 : Option (Grid 12) := box27034_7_gram34_run0Rows.map Grid.ofRows
private theorem box27034_7_gram34_run0_eq : (box27034_7_gram32_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460)) = box27034_7_gram34_run0 := by decide +kernel

private theorem box27034_7_gram34_run : box27034_7_gram32_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460) = box27034_7_gram34_run0 :=
  box27034_7_gram34_run0_eq

def box27034_7_gram34 : Tree 12 := .close 5 0x429692b4b96442b0b460
private theorem box27034_7_gram34_checked : box27034_7_gram34.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram34_run (by decide +kernel)

def box27034_7_gram32 : Tree 12 := .split 2 0xb460b260 4 6 (-183543774278827) box27034_7_gram33 box27034_7_gram34
private theorem box27034_7_gram32_checked : box27034_7_gram32.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram32_run box27034_7_gram32_left_eq box27034_7_gram32_right_eq box27034_7_gram33_checked box27034_7_gram34_checked

def box27034_7_gram28 : Tree 12 := .split 6 0x9043936463406310614061b0 0 11 (-5657509607259) box27034_7_gram29 box27034_7_gram32
private theorem box27034_7_gram28_checked : box27034_7_gram28.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram28_run box27034_7_gram28_left_eq box27034_7_gram28_right_eq box27034_7_gram29_checked box27034_7_gram32_checked

def box27034_7_gram26 : Tree 12 := .split 1 0xb496 0 6 (54718741222616) box27034_7_gram27 box27034_7_gram28
private theorem box27034_7_gram26_checked : box27034_7_gram26.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram26_run box27034_7_gram26_left_eq box27034_7_gram26_right_eq box27034_7_gram27_checked box27034_7_gram28_checked

private def box27034_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram25_right.bind (run row27034Orientation.signs 2 0x61b0b460))).map Grid.toRows)
private def box27034_7_gram35_run0 : Option (Grid 12) := box27034_7_gram35_run0Rows.map Grid.ofRows
private theorem box27034_7_gram35_run0_eq : (box27034_7_gram25_right.bind (run row27034Orientation.signs 2 0x61b0b460)) = box27034_7_gram35_run0 := by decide +kernel

private theorem box27034_7_gram35_run : box27034_7_gram25_right.bind (run row27034Orientation.signs 2 0x61b0b460) = box27034_7_gram35_run0 :=
  box27034_7_gram35_run0_eq

private def box27034_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram35_run0 0 0 0 6 (54718741222616) false).map Grid.toRows)
private def box27034_7_gram35_left : Option (Grid 12) := box27034_7_gram35_leftRows.map Grid.ofRows
private theorem box27034_7_gram35_left_eq : splitChild? row27034Orientation.signs box27034_7_gram35_run0 0 0 0 6 (54718741222616) false = box27034_7_gram35_left := by decide +kernel

private def box27034_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram35_run0 0 0 0 6 (54718741222616) true).map Grid.toRows)
private def box27034_7_gram35_right : Option (Grid 12) := box27034_7_gram35_rightRows.map Grid.ofRows
private theorem box27034_7_gram35_right_eq : splitChild? row27034Orientation.signs box27034_7_gram35_run0 0 0 0 6 (54718741222616) true = box27034_7_gram35_right := by decide +kernel

private def box27034_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram35_left.bind (run row27034Orientation.signs 14 0xb09690b4b9649043b94064b990b6b496b964936464b0b46063406310))).map Grid.toRows)
private def box27034_7_gram36_run0 : Option (Grid 12) := box27034_7_gram36_run0Rows.map Grid.ofRows
private theorem box27034_7_gram36_run0_eq : (box27034_7_gram35_left.bind (run row27034Orientation.signs 14 0xb09690b4b9649043b94064b990b6b496b964936464b0b46063406310)) = box27034_7_gram36_run0 := by decide +kernel

private theorem box27034_7_gram36_run : box27034_7_gram35_left.bind (run row27034Orientation.signs 14 0xb09690b4b9649043b94064b990b6b496b964936464b0b46063406310) = box27034_7_gram36_run0 :=
  box27034_7_gram36_run0_eq

def box27034_7_gram36 : Tree 12 := .close 14 0xb09690b4b9649043b94064b990b6b496b964936464b0b46063406310
private theorem box27034_7_gram36_checked : box27034_7_gram36.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram36_run (by decide +kernel)

private def box27034_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram35_right.bind (run row27034Orientation.signs 8 0x904332109364216063406140631061b0))).map Grid.toRows)
private def box27034_7_gram37_run0 : Option (Grid 12) := box27034_7_gram37_run0Rows.map Grid.ofRows
private theorem box27034_7_gram37_run0_eq : (box27034_7_gram35_right.bind (run row27034Orientation.signs 8 0x904332109364216063406140631061b0)) = box27034_7_gram37_run0 := by decide +kernel

private theorem box27034_7_gram37_run : box27034_7_gram35_right.bind (run row27034Orientation.signs 8 0x904332109364216063406140631061b0) = box27034_7_gram37_run0 :=
  box27034_7_gram37_run0_eq

private def box27034_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram37_run0 0 0 0 11 (-5657509607259) false).map Grid.toRows)
private def box27034_7_gram37_left : Option (Grid 12) := box27034_7_gram37_leftRows.map Grid.ofRows
private theorem box27034_7_gram37_left_eq : splitChild? row27034Orientation.signs box27034_7_gram37_run0 0 0 0 11 (-5657509607259) false = box27034_7_gram37_left := by decide +kernel

private def box27034_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram37_run0 0 0 0 11 (-5657509607259) true).map Grid.toRows)
private def box27034_7_gram37_right : Option (Grid 12) := box27034_7_gram37_rightRows.map Grid.ofRows
private theorem box27034_7_gram37_right_eq : splitChild? row27034Orientation.signs box27034_7_gram37_run0 0 0 0 11 (-5657509607259) true = box27034_7_gram37_right := by decide +kernel

private def box27034_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram37_left.bind (run row27034Orientation.signs 3 0x32b0b260b340))).map Grid.toRows)
private def box27034_7_gram38_run0 : Option (Grid 12) := box27034_7_gram38_run0Rows.map Grid.ofRows
private theorem box27034_7_gram38_run0_eq : (box27034_7_gram37_left.bind (run row27034Orientation.signs 3 0x32b0b260b340)) = box27034_7_gram38_run0 := by decide +kernel

private theorem box27034_7_gram38_run : box27034_7_gram37_left.bind (run row27034Orientation.signs 3 0x32b0b260b340) = box27034_7_gram38_run0 :=
  box27034_7_gram38_run0_eq

private def box27034_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram38_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram38_left : Option (Grid 12) := box27034_7_gram38_leftRows.map Grid.ofRows
private theorem box27034_7_gram38_left_eq : splitChild? row27034Orientation.signs box27034_7_gram38_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram38_left := by decide +kernel

private def box27034_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram38_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram38_right : Option (Grid 12) := box27034_7_gram38_rightRows.map Grid.ofRows
private theorem box27034_7_gram38_right_eq : splitChild? row27034Orientation.signs box27034_7_gram38_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram38_right := by decide +kernel

private def box27034_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram38_left.bind (run row27034Orientation.signs 7 0x90649043906292b6b9649364b460))).map Grid.toRows)
private def box27034_7_gram39_run0 : Option (Grid 12) := box27034_7_gram39_run0Rows.map Grid.ofRows
private theorem box27034_7_gram39_run0_eq : (box27034_7_gram38_left.bind (run row27034Orientation.signs 7 0x90649043906292b6b9649364b460)) = box27034_7_gram39_run0 := by decide +kernel

private theorem box27034_7_gram39_run : box27034_7_gram38_left.bind (run row27034Orientation.signs 7 0x90649043906292b6b9649364b460) = box27034_7_gram39_run0 :=
  box27034_7_gram39_run0_eq

def box27034_7_gram39 : Tree 12 := .close 7 0x90649043906292b6b9649364b460
private theorem box27034_7_gram39_checked : box27034_7_gram39.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram39_run (by decide +kernel)

private def box27034_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram38_right.bind (run row27034Orientation.signs 15 0xb942b93292b0b340b2403240429690b4b964936492b3b96342b0b4606340))).map Grid.toRows)
private def box27034_7_gram40_run0 : Option (Grid 12) := box27034_7_gram40_run0Rows.map Grid.ofRows
private theorem box27034_7_gram40_run0_eq : (box27034_7_gram38_right.bind (run row27034Orientation.signs 15 0xb942b93292b0b340b2403240429690b4b964936492b3b96342b0b4606340)) = box27034_7_gram40_run0 := by decide +kernel

private theorem box27034_7_gram40_run : box27034_7_gram38_right.bind (run row27034Orientation.signs 15 0xb942b93292b0b340b2403240429690b4b964936492b3b96342b0b4606340) = box27034_7_gram40_run0 :=
  box27034_7_gram40_run0_eq

def box27034_7_gram40 : Tree 12 := .close 15 0xb942b93292b0b340b2403240429690b4b964936492b3b96342b0b4606340
private theorem box27034_7_gram40_checked : box27034_7_gram40.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram40_run (by decide +kernel)

def box27034_7_gram38 : Tree 12 := .split 3 0x32b0b260b340 4 6 (-137144582048528) box27034_7_gram39 box27034_7_gram40
private theorem box27034_7_gram38_checked : box27034_7_gram38.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram38_run box27034_7_gram38_left_eq box27034_7_gram38_right_eq box27034_7_gram39_checked box27034_7_gram40_checked

private def box27034_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram37_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260))).map Grid.toRows)
private def box27034_7_gram41_run0 : Option (Grid 12) := box27034_7_gram41_run0Rows.map Grid.ofRows
private theorem box27034_7_gram41_run0_eq : (box27034_7_gram37_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260)) = box27034_7_gram41_run0 := by decide +kernel

private theorem box27034_7_gram41_run : box27034_7_gram37_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260) = box27034_7_gram41_run0 :=
  box27034_7_gram41_run0_eq

def box27034_7_gram41 : Tree 12 := .close 9 0x6420429692b3b96332b0b34042b0b460b260
private theorem box27034_7_gram41_checked : box27034_7_gram41.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram41_run (by decide +kernel)

def box27034_7_gram37 : Tree 12 := .split 8 0x904332109364216063406140631061b0 0 11 (-5657509607259) box27034_7_gram38 box27034_7_gram41
private theorem box27034_7_gram37_checked : box27034_7_gram37.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram37_run box27034_7_gram37_left_eq box27034_7_gram37_right_eq box27034_7_gram38_checked box27034_7_gram41_checked

def box27034_7_gram35 : Tree 12 := .split 2 0x61b0b460 0 6 (54718741222616) box27034_7_gram36 box27034_7_gram37
private theorem box27034_7_gram35_checked : box27034_7_gram35.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram35_run box27034_7_gram35_left_eq box27034_7_gram35_right_eq box27034_7_gram36_checked box27034_7_gram37_checked

def box27034_7_gram25 : Tree 12 := .split 1 0xb410 4 6 (-160344178163677) box27034_7_gram26 box27034_7_gram35
private theorem box27034_7_gram25_checked : box27034_7_gram25.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram25_run box27034_7_gram25_left_eq box27034_7_gram25_right_eq box27034_7_gram26_checked box27034_7_gram35_checked

def box27034_7_gram5 : Tree 12 := .split 2 0x90626140 0 11 (-29257607385174) box27034_7_gram6 box27034_7_gram25
private theorem box27034_7_gram5_checked : box27034_7_gram5.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram5_run box27034_7_gram5_left_eq box27034_7_gram5_right_eq box27034_7_gram6_checked box27034_7_gram25_checked

private theorem box27034_7_gram42_run : box27034_7_gram4_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram4_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram4_right

private def box27034_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram4_right 0 0 0 11 (-29257607385174) false).map Grid.toRows)
private def box27034_7_gram42_left : Option (Grid 12) := box27034_7_gram42_leftRows.map Grid.ofRows
private theorem box27034_7_gram42_left_eq : splitChild? row27034Orientation.signs box27034_7_gram4_right 0 0 0 11 (-29257607385174) false = box27034_7_gram42_left := by decide +kernel

private def box27034_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram4_right 0 0 0 11 (-29257607385174) true).map Grid.toRows)
private def box27034_7_gram42_right : Option (Grid 12) := box27034_7_gram42_rightRows.map Grid.ofRows
private theorem box27034_7_gram42_right_eq : splitChild? row27034Orientation.signs box27034_7_gram4_right 0 0 0 11 (-29257607385174) true = box27034_7_gram42_right := by decide +kernel

private def box27034_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram42_left.bind (run row27034Orientation.signs 9 0x631060b2b460b260614060b261b0b410b210))).map Grid.toRows)
private def box27034_7_gram43_run0 : Option (Grid 12) := box27034_7_gram43_run0Rows.map Grid.ofRows
private theorem box27034_7_gram43_run0_eq : (box27034_7_gram42_left.bind (run row27034Orientation.signs 9 0x631060b2b460b260614060b261b0b410b210)) = box27034_7_gram43_run0 := by decide +kernel

private theorem box27034_7_gram43_run : box27034_7_gram42_left.bind (run row27034Orientation.signs 9 0x631060b2b460b260614060b261b0b410b210) = box27034_7_gram43_run0 :=
  box27034_7_gram43_run0_eq

private def box27034_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram43_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram43_left : Option (Grid 12) := box27034_7_gram43_leftRows.map Grid.ofRows
private theorem box27034_7_gram43_left_eq : splitChild? row27034Orientation.signs box27034_7_gram43_run0 0 0 4 6 (-160344178163677) false = box27034_7_gram43_left := by decide +kernel

private def box27034_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram43_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram43_right : Option (Grid 12) := box27034_7_gram43_rightRows.map Grid.ofRows
private theorem box27034_7_gram43_right_eq : splitChild? row27034Orientation.signs box27034_7_gram43_run0 0 0 4 6 (-160344178163677) true = box27034_7_gram43_right := by decide +kernel

private def box27034_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram43_left.bind (run row27034Orientation.signs 17 0xb490b4606094906292b191b02160614090b460b2b2612160b140614090b6b964b460))).map Grid.toRows)
private def box27034_7_gram44_run0 : Option (Grid 12) := box27034_7_gram44_run0Rows.map Grid.ofRows
private theorem box27034_7_gram44_run0_eq : (box27034_7_gram43_left.bind (run row27034Orientation.signs 17 0xb490b4606094906292b191b02160614090b460b2b2612160b140614090b6b964b460)) = box27034_7_gram44_run0 := by decide +kernel

private theorem box27034_7_gram44_run : box27034_7_gram43_left.bind (run row27034Orientation.signs 17 0xb490b4606094906292b191b02160614090b460b2b2612160b140614090b6b964b460) = box27034_7_gram44_run0 :=
  box27034_7_gram44_run0_eq

def box27034_7_gram44 : Tree 12 := .close 17 0xb490b4606094906292b191b02160614090b460b2b2612160b140614090b6b964b460
private theorem box27034_7_gram44_checked : box27034_7_gram44.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram44_run (by decide +kernel)

private theorem box27034_7_gram45_run : box27034_7_gram43_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram43_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram43_right

private def box27034_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram43_right 0 0 0 11 (-52857705163089) false).map Grid.toRows)
private def box27034_7_gram45_left : Option (Grid 12) := box27034_7_gram45_leftRows.map Grid.ofRows
private theorem box27034_7_gram45_left_eq : splitChild? row27034Orientation.signs box27034_7_gram43_right 0 0 0 11 (-52857705163089) false = box27034_7_gram45_left := by decide +kernel

private def box27034_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram43_right 0 0 0 11 (-52857705163089) true).map Grid.toRows)
private def box27034_7_gram45_right : Option (Grid 12) := box27034_7_gram45_rightRows.map Grid.ofRows
private theorem box27034_7_gram45_right_eq : splitChild? row27034Orientation.signs box27034_7_gram43_right 0 0 0 11 (-52857705163089) true = box27034_7_gram45_right := by decide +kernel

private def box27034_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram45_left.bind (run row27034Orientation.signs 9 0xb08484b0843080b484b3b460b340b410b310))).map Grid.toRows)
private def box27034_7_gram46_run0 : Option (Grid 12) := box27034_7_gram46_run0Rows.map Grid.ofRows
private theorem box27034_7_gram46_run0_eq : (box27034_7_gram45_left.bind (run row27034Orientation.signs 9 0xb08484b0843080b484b3b460b340b410b310)) = box27034_7_gram46_run0 := by decide +kernel

private theorem box27034_7_gram46_run : box27034_7_gram45_left.bind (run row27034Orientation.signs 9 0xb08484b0843080b484b3b460b340b410b310) = box27034_7_gram46_run0 :=
  box27034_7_gram46_run0_eq

def box27034_7_gram46 : Tree 12 := .close 9 0xb08484b0843080b484b3b460b340b410b310
private theorem box27034_7_gram46_checked : box27034_7_gram46.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram46_run (by decide +kernel)

private def box27034_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram45_right.bind (run row27034Orientation.signs 14 0x904360b2b460b260936460b2b260634060b2b26060b221b0b260b410))).map Grid.toRows)
private def box27034_7_gram47_run0 : Option (Grid 12) := box27034_7_gram47_run0Rows.map Grid.ofRows
private theorem box27034_7_gram47_run0_eq : (box27034_7_gram45_right.bind (run row27034Orientation.signs 14 0x904360b2b460b260936460b2b260634060b2b26060b221b0b260b410)) = box27034_7_gram47_run0 := by decide +kernel

private theorem box27034_7_gram47_run : box27034_7_gram45_right.bind (run row27034Orientation.signs 14 0x904360b2b460b260936460b2b260634060b2b26060b221b0b260b410) = box27034_7_gram47_run0 :=
  box27034_7_gram47_run0_eq

private def box27034_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram47_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram47_left : Option (Grid 12) := box27034_7_gram47_leftRows.map Grid.ofRows
private theorem box27034_7_gram47_left_eq : splitChild? row27034Orientation.signs box27034_7_gram47_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram47_left := by decide +kernel

private def box27034_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram47_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram47_right : Option (Grid 12) := box27034_7_gram47_rightRows.map Grid.ofRows
private theorem box27034_7_gram47_right_eq : splitChild? row27034Orientation.signs box27034_7_gram47_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram47_right := by decide +kernel

private def box27034_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram47_left.bind (run row27034Orientation.signs 10 0x9062923191b0321090b4b9649364b46021606140))).map Grid.toRows)
private def box27034_7_gram48_run0 : Option (Grid 12) := box27034_7_gram48_run0Rows.map Grid.ofRows
private theorem box27034_7_gram48_run0_eq : (box27034_7_gram47_left.bind (run row27034Orientation.signs 10 0x9062923191b0321090b4b9649364b46021606140)) = box27034_7_gram48_run0 := by decide +kernel

private theorem box27034_7_gram48_run : box27034_7_gram47_left.bind (run row27034Orientation.signs 10 0x9062923191b0321090b4b9649364b46021606140) = box27034_7_gram48_run0 :=
  box27034_7_gram48_run0_eq

def box27034_7_gram48 : Tree 12 := .close 10 0x9062923191b0321090b4b9649364b46021606140
private theorem box27034_7_gram48_checked : box27034_7_gram48.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram48_run (by decide +kernel)

private def box27034_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram47_right.bind (run row27034Orientation.signs 5 0x9064906292b690b4b964))).map Grid.toRows)
private def box27034_7_gram49_run0 : Option (Grid 12) := box27034_7_gram49_run0Rows.map Grid.ofRows
private theorem box27034_7_gram49_run0_eq : (box27034_7_gram47_right.bind (run row27034Orientation.signs 5 0x9064906292b690b4b964)) = box27034_7_gram49_run0 := by decide +kernel

private theorem box27034_7_gram49_run : box27034_7_gram47_right.bind (run row27034Orientation.signs 5 0x9064906292b690b4b964) = box27034_7_gram49_run0 :=
  box27034_7_gram49_run0_eq

def box27034_7_gram49 : Tree 12 := .close 5 0x9064906292b690b4b964
private theorem box27034_7_gram49_checked : box27034_7_gram49.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram49_run (by decide +kernel)

def box27034_7_gram47 : Tree 12 := .split 14 0x904360b2b460b260936460b2b260634060b2b26060b221b0b260b410 4 6 (-137144582048528) box27034_7_gram48 box27034_7_gram49
private theorem box27034_7_gram47_checked : box27034_7_gram47.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram47_run box27034_7_gram47_left_eq box27034_7_gram47_right_eq box27034_7_gram48_checked box27034_7_gram49_checked

def box27034_7_gram45 : Tree 12 := .split 0 0x0 0 11 (-52857705163089) box27034_7_gram46 box27034_7_gram47
private theorem box27034_7_gram45_checked : box27034_7_gram45.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram45_run box27034_7_gram45_left_eq box27034_7_gram45_right_eq box27034_7_gram46_checked box27034_7_gram47_checked

def box27034_7_gram43 : Tree 12 := .split 9 0x631060b2b460b260614060b261b0b410b210 4 6 (-160344178163677) box27034_7_gram44 box27034_7_gram45
private theorem box27034_7_gram43_checked : box27034_7_gram43.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram43_run box27034_7_gram43_left_eq box27034_7_gram43_right_eq box27034_7_gram44_checked box27034_7_gram45_checked

private def box27034_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram42_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_7_gram50_run0 : Option (Grid 12) := box27034_7_gram50_run0Rows.map Grid.ofRows
private theorem box27034_7_gram50_run0_eq : (box27034_7_gram42_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_7_gram50_run0 := by decide +kernel

private theorem box27034_7_gram50_run : box27034_7_gram42_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_7_gram50_run0 :=
  box27034_7_gram50_run0_eq

private def box27034_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram50_run0 0 0 4 6 (-160344178163677) false).map Grid.toRows)
private def box27034_7_gram50_left : Option (Grid 12) := box27034_7_gram50_leftRows.map Grid.ofRows
private theorem box27034_7_gram50_left_eq : splitChild? row27034Orientation.signs box27034_7_gram50_run0 0 0 4 6 (-160344178163677) false = box27034_7_gram50_left := by decide +kernel

private def box27034_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram50_run0 0 0 4 6 (-160344178163677) true).map Grid.toRows)
private def box27034_7_gram50_right : Option (Grid 12) := box27034_7_gram50_rightRows.map Grid.ofRows
private theorem box27034_7_gram50_right_eq : splitChild? row27034Orientation.signs box27034_7_gram50_run0 0 0 4 6 (-160344178163677) true = box27034_7_gram50_right := by decide +kernel

private def box27034_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram50_left.bind (run row27034Orientation.signs 3 0x42b6b4966394))).map Grid.toRows)
private def box27034_7_gram51_run0 : Option (Grid 12) := box27034_7_gram51_run0Rows.map Grid.ofRows
private theorem box27034_7_gram51_run0_eq : (box27034_7_gram50_left.bind (run row27034Orientation.signs 3 0x42b6b4966394)) = box27034_7_gram51_run0 := by decide +kernel

private theorem box27034_7_gram51_run : box27034_7_gram50_left.bind (run row27034Orientation.signs 3 0x42b6b4966394) = box27034_7_gram51_run0 :=
  box27034_7_gram51_run0_eq

private def box27034_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram51_run0 0 0 0 6 (121209284439569) false).map Grid.toRows)
private def box27034_7_gram51_left : Option (Grid 12) := box27034_7_gram51_leftRows.map Grid.ofRows
private theorem box27034_7_gram51_left_eq : splitChild? row27034Orientation.signs box27034_7_gram51_run0 0 0 0 6 (121209284439569) false = box27034_7_gram51_left := by decide +kernel

private def box27034_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram51_run0 0 0 0 6 (121209284439569) true).map Grid.toRows)
private def box27034_7_gram51_right : Option (Grid 12) := box27034_7_gram51_rightRows.map Grid.ofRows
private theorem box27034_7_gram51_right_eq : splitChild? row27034Orientation.signs box27034_7_gram51_run0 0 0 0 6 (121209284439569) true = box27034_7_gram51_right := by decide +kernel

private def box27034_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram51_left.bind (run row27034Orientation.signs 3 0x936490626340))).map Grid.toRows)
private def box27034_7_gram52_run0 : Option (Grid 12) := box27034_7_gram52_run0Rows.map Grid.ofRows
private theorem box27034_7_gram52_run0_eq : (box27034_7_gram51_left.bind (run row27034Orientation.signs 3 0x936490626340)) = box27034_7_gram52_run0 := by decide +kernel

private theorem box27034_7_gram52_run : box27034_7_gram51_left.bind (run row27034Orientation.signs 3 0x936490626340) = box27034_7_gram52_run0 :=
  box27034_7_gram52_run0_eq

private def box27034_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram52_run0 0 0 0 11 (-5657509607259) false).map Grid.toRows)
private def box27034_7_gram52_left : Option (Grid 12) := box27034_7_gram52_leftRows.map Grid.ofRows
private theorem box27034_7_gram52_left_eq : splitChild? row27034Orientation.signs box27034_7_gram52_run0 0 0 0 11 (-5657509607259) false = box27034_7_gram52_left := by decide +kernel

private def box27034_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram52_run0 0 0 0 11 (-5657509607259) true).map Grid.toRows)
private def box27034_7_gram52_right : Option (Grid 12) := box27034_7_gram52_rightRows.map Grid.ofRows
private theorem box27034_7_gram52_right_eq : splitChild? row27034Orientation.signs box27034_7_gram52_run0 0 0 0 11 (-5657509607259) true = box27034_7_gram52_right := by decide +kernel

private def box27034_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram52_left.bind (run row27034Orientation.signs 3 0x90b6b260b410))).map Grid.toRows)
private def box27034_7_gram53_run0 : Option (Grid 12) := box27034_7_gram53_run0Rows.map Grid.ofRows
private theorem box27034_7_gram53_run0_eq : (box27034_7_gram52_left.bind (run row27034Orientation.signs 3 0x90b6b260b410)) = box27034_7_gram53_run0 := by decide +kernel

private theorem box27034_7_gram53_run : box27034_7_gram52_left.bind (run row27034Orientation.signs 3 0x90b6b260b410) = box27034_7_gram53_run0 :=
  box27034_7_gram53_run0_eq

private def box27034_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram53_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram53_left : Option (Grid 12) := box27034_7_gram53_leftRows.map Grid.ofRows
private theorem box27034_7_gram53_left_eq : splitChild? row27034Orientation.signs box27034_7_gram53_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram53_left := by decide +kernel

private def box27034_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram53_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram53_right : Option (Grid 12) := box27034_7_gram53_rightRows.map Grid.ofRows
private theorem box27034_7_gram53_right_eq : splitChild? row27034Orientation.signs box27034_7_gram53_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram53_right := by decide +kernel

private def box27034_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram53_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_7_gram54_run0 : Option (Grid 12) := box27034_7_gram54_run0Rows.map Grid.ofRows
private theorem box27034_7_gram54_run0_eq : (box27034_7_gram53_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_7_gram54_run0 := by decide +kernel

private theorem box27034_7_gram54_run : box27034_7_gram53_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_7_gram54_run0 :=
  box27034_7_gram54_run0_eq

def box27034_7_gram54 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_7_gram54_checked : box27034_7_gram54.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram54_run (by decide +kernel)

private def box27034_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram53_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_7_gram55_run0 : Option (Grid 12) := box27034_7_gram55_run0Rows.map Grid.ofRows
private theorem box27034_7_gram55_run0_eq : (box27034_7_gram53_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_7_gram55_run0 := by decide +kernel

private theorem box27034_7_gram55_run : box27034_7_gram53_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_7_gram55_run0 :=
  box27034_7_gram55_run0_eq

def box27034_7_gram55 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_7_gram55_checked : box27034_7_gram55.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram55_run (by decide +kernel)

def box27034_7_gram53 : Tree 12 := .split 3 0x90b6b260b410 4 6 (-183543774278827) box27034_7_gram54 box27034_7_gram55
private theorem box27034_7_gram53_checked : box27034_7_gram53.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram52_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram53_run box27034_7_gram53_left_eq box27034_7_gram53_right_eq box27034_7_gram54_checked box27034_7_gram55_checked

private def box27034_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram52_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_7_gram56_run0 : Option (Grid 12) := box27034_7_gram56_run0Rows.map Grid.ofRows
private theorem box27034_7_gram56_run0_eq : (box27034_7_gram52_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_7_gram56_run0 := by decide +kernel

private theorem box27034_7_gram56_run : box27034_7_gram52_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_7_gram56_run0 :=
  box27034_7_gram56_run0_eq

private def box27034_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram56_run0 0 0 4 6 (-183543774278827) false).map Grid.toRows)
private def box27034_7_gram56_left : Option (Grid 12) := box27034_7_gram56_leftRows.map Grid.ofRows
private theorem box27034_7_gram56_left_eq : splitChild? row27034Orientation.signs box27034_7_gram56_run0 0 0 4 6 (-183543774278827) false = box27034_7_gram56_left := by decide +kernel

private def box27034_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram56_run0 0 0 4 6 (-183543774278827) true).map Grid.toRows)
private def box27034_7_gram56_right : Option (Grid 12) := box27034_7_gram56_rightRows.map Grid.ofRows
private theorem box27034_7_gram56_right_eq : splitChild? row27034Orientation.signs box27034_7_gram56_run0 0 0 4 6 (-183543774278827) true = box27034_7_gram56_right := by decide +kernel

private def box27034_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram56_left.bind (run row27034Orientation.signs 7 0xb094b964906292b6b496b964b460))).map Grid.toRows)
private def box27034_7_gram57_run0 : Option (Grid 12) := box27034_7_gram57_run0Rows.map Grid.ofRows
private theorem box27034_7_gram57_run0_eq : (box27034_7_gram56_left.bind (run row27034Orientation.signs 7 0xb094b964906292b6b496b964b460)) = box27034_7_gram57_run0 := by decide +kernel

private theorem box27034_7_gram57_run : box27034_7_gram56_left.bind (run row27034Orientation.signs 7 0xb094b964906292b6b496b964b460) = box27034_7_gram57_run0 :=
  box27034_7_gram57_run0_eq

def box27034_7_gram57 : Tree 12 := .close 7 0xb094b964906292b6b496b964b460
private theorem box27034_7_gram57_checked : box27034_7_gram57.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram56_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram57_run (by decide +kernel)

private def box27034_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram56_right.bind (run row27034Orientation.signs 7 0x906292b090b4b9649063b4606340))).map Grid.toRows)
private def box27034_7_gram58_run0 : Option (Grid 12) := box27034_7_gram58_run0Rows.map Grid.ofRows
private theorem box27034_7_gram58_run0_eq : (box27034_7_gram56_right.bind (run row27034Orientation.signs 7 0x906292b090b4b9649063b4606340)) = box27034_7_gram58_run0 := by decide +kernel

private theorem box27034_7_gram58_run : box27034_7_gram56_right.bind (run row27034Orientation.signs 7 0x906292b090b4b9649063b4606340) = box27034_7_gram58_run0 :=
  box27034_7_gram58_run0_eq

def box27034_7_gram58 : Tree 12 := .close 7 0x906292b090b4b9649063b4606340
private theorem box27034_7_gram58_checked : box27034_7_gram58.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram58_run (by decide +kernel)

def box27034_7_gram56 : Tree 12 := .split 1 0xb260 4 6 (-183543774278827) box27034_7_gram57 box27034_7_gram58
private theorem box27034_7_gram56_checked : box27034_7_gram56.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram52_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram56_run box27034_7_gram56_left_eq box27034_7_gram56_right_eq box27034_7_gram57_checked box27034_7_gram58_checked

def box27034_7_gram52 : Tree 12 := .split 3 0x936490626340 0 11 (-5657509607259) box27034_7_gram53 box27034_7_gram56
private theorem box27034_7_gram52_checked : box27034_7_gram52.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram51_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram52_run box27034_7_gram52_left_eq box27034_7_gram52_right_eq box27034_7_gram53_checked box27034_7_gram56_checked

private def box27034_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram51_right.bind (run row27034Orientation.signs 6 0x9062b46090b6b96460b2b460))).map Grid.toRows)
private def box27034_7_gram59_run0 : Option (Grid 12) := box27034_7_gram59_run0Rows.map Grid.ofRows
private theorem box27034_7_gram59_run0_eq : (box27034_7_gram51_right.bind (run row27034Orientation.signs 6 0x9062b46090b6b96460b2b460)) = box27034_7_gram59_run0 := by decide +kernel

private theorem box27034_7_gram59_run : box27034_7_gram51_right.bind (run row27034Orientation.signs 6 0x9062b46090b6b96460b2b460) = box27034_7_gram59_run0 :=
  box27034_7_gram59_run0_eq

private def box27034_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram59_run0 0 0 0 11 (-5657509607259) false).map Grid.toRows)
private def box27034_7_gram59_left : Option (Grid 12) := box27034_7_gram59_leftRows.map Grid.ofRows
private theorem box27034_7_gram59_left_eq : splitChild? row27034Orientation.signs box27034_7_gram59_run0 0 0 0 11 (-5657509607259) false = box27034_7_gram59_left := by decide +kernel

private def box27034_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram59_run0 0 0 0 11 (-5657509607259) true).map Grid.toRows)
private def box27034_7_gram59_right : Option (Grid 12) := box27034_7_gram59_rightRows.map Grid.ofRows
private theorem box27034_7_gram59_right_eq : splitChild? row27034Orientation.signs box27034_7_gram59_run0 0 0 0 11 (-5657509607259) true = box27034_7_gram59_right := by decide +kernel

private def box27034_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram59_left.bind (run row27034Orientation.signs 24 0xb942b961b2614231b92192b042b091b021b0b290b960b26021609240b140614090b4b96460b242b061b0b460b260b410))).map Grid.toRows)
private def box27034_7_gram60_run0 : Option (Grid 12) := box27034_7_gram60_run0Rows.map Grid.ofRows
private theorem box27034_7_gram60_run0_eq : (box27034_7_gram59_left.bind (run row27034Orientation.signs 24 0xb942b961b2614231b92192b042b091b021b0b290b960b26021609240b140614090b4b96460b242b061b0b460b260b410)) = box27034_7_gram60_run0 := by decide +kernel

private theorem box27034_7_gram60_run : box27034_7_gram59_left.bind (run row27034Orientation.signs 24 0xb942b961b2614231b92192b042b091b021b0b290b960b26021609240b140614090b4b96460b242b061b0b460b260b410) = box27034_7_gram60_run0 :=
  box27034_7_gram60_run0_eq

def box27034_7_gram60 : Tree 12 := .close 24 0xb942b961b2614231b92192b042b091b021b0b290b960b26021609240b140614090b4b96460b242b061b0b460b260b410
private theorem box27034_7_gram60_checked : box27034_7_gram60.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram59_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram60_run (by decide +kernel)

private def box27034_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram59_right.bind (run row27034Orientation.signs 10 0xb940b42042969062924090b4b96442b0b260b410))).map Grid.toRows)
private def box27034_7_gram61_run0 : Option (Grid 12) := box27034_7_gram61_run0Rows.map Grid.ofRows
private theorem box27034_7_gram61_run0_eq : (box27034_7_gram59_right.bind (run row27034Orientation.signs 10 0xb940b42042969062924090b4b96442b0b260b410)) = box27034_7_gram61_run0 := by decide +kernel

private theorem box27034_7_gram61_run : box27034_7_gram59_right.bind (run row27034Orientation.signs 10 0xb940b42042969062924090b4b96442b0b260b410) = box27034_7_gram61_run0 :=
  box27034_7_gram61_run0_eq

def box27034_7_gram61 : Tree 12 := .close 10 0xb940b42042969062924090b4b96442b0b260b410
private theorem box27034_7_gram61_checked : box27034_7_gram61.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram59_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram61_run (by decide +kernel)

def box27034_7_gram59 : Tree 12 := .split 6 0x9062b46090b6b96460b2b460 0 11 (-5657509607259) box27034_7_gram60 box27034_7_gram61
private theorem box27034_7_gram59_checked : box27034_7_gram59.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram51_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram59_run box27034_7_gram59_left_eq box27034_7_gram59_right_eq box27034_7_gram60_checked box27034_7_gram61_checked

def box27034_7_gram51 : Tree 12 := .split 3 0x42b6b4966394 0 6 (121209284439569) box27034_7_gram52 box27034_7_gram59
private theorem box27034_7_gram51_checked : box27034_7_gram51.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram50_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram51_run box27034_7_gram51_left_eq box27034_7_gram51_right_eq box27034_7_gram52_checked box27034_7_gram59_checked

private theorem box27034_7_gram62_run : box27034_7_gram50_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram50_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram50_right

private def box27034_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram50_right 0 0 0 6 (121209284439569) false).map Grid.toRows)
private def box27034_7_gram62_left : Option (Grid 12) := box27034_7_gram62_leftRows.map Grid.ofRows
private theorem box27034_7_gram62_left_eq : splitChild? row27034Orientation.signs box27034_7_gram50_right 0 0 0 6 (121209284439569) false = box27034_7_gram62_left := by decide +kernel

private def box27034_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram50_right 0 0 0 6 (121209284439569) true).map Grid.toRows)
private def box27034_7_gram62_right : Option (Grid 12) := box27034_7_gram62_rightRows.map Grid.ofRows
private theorem box27034_7_gram62_right_eq : splitChild? row27034Orientation.signs box27034_7_gram50_right 0 0 0 6 (121209284439569) true = box27034_7_gram62_right := by decide +kernel

private def box27034_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram62_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_7_gram63_run0 : Option (Grid 12) := box27034_7_gram63_run0Rows.map Grid.ofRows
private theorem box27034_7_gram63_run0_eq : (box27034_7_gram62_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_7_gram63_run0 := by decide +kernel

private theorem box27034_7_gram63_run : box27034_7_gram62_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_7_gram63_run0 :=
  box27034_7_gram63_run0_eq

private def box27034_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram63_run0 0 0 0 11 (-5657509607259) false).map Grid.toRows)
private def box27034_7_gram63_left : Option (Grid 12) := box27034_7_gram63_leftRows.map Grid.ofRows
private theorem box27034_7_gram63_left_eq : splitChild? row27034Orientation.signs box27034_7_gram63_run0 0 0 0 11 (-5657509607259) false = box27034_7_gram63_left := by decide +kernel

private def box27034_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram63_run0 0 0 0 11 (-5657509607259) true).map Grid.toRows)
private def box27034_7_gram63_right : Option (Grid 12) := box27034_7_gram63_rightRows.map Grid.ofRows
private theorem box27034_7_gram63_right_eq : splitChild? row27034Orientation.signs box27034_7_gram63_run0 0 0 0 11 (-5657509607259) true = box27034_7_gram63_right := by decide +kernel

private def box27034_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram63_left.bind (run row27034Orientation.signs 4 0x9364631061b0b260))).map Grid.toRows)
private def box27034_7_gram64_run0 : Option (Grid 12) := box27034_7_gram64_run0Rows.map Grid.ofRows
private theorem box27034_7_gram64_run0_eq : (box27034_7_gram63_left.bind (run row27034Orientation.signs 4 0x9364631061b0b260)) = box27034_7_gram64_run0 := by decide +kernel

private theorem box27034_7_gram64_run : box27034_7_gram63_left.bind (run row27034Orientation.signs 4 0x9364631061b0b260) = box27034_7_gram64_run0 :=
  box27034_7_gram64_run0_eq

private def box27034_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram64_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram64_left : Option (Grid 12) := box27034_7_gram64_leftRows.map Grid.ofRows
private theorem box27034_7_gram64_left_eq : splitChild? row27034Orientation.signs box27034_7_gram64_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram64_left := by decide +kernel

private def box27034_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram64_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram64_right : Option (Grid 12) := box27034_7_gram64_rightRows.map Grid.ofRows
private theorem box27034_7_gram64_right_eq : splitChild? row27034Orientation.signs box27034_7_gram64_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram64_right := by decide +kernel

private def box27034_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram64_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_7_gram65_run0 : Option (Grid 12) := box27034_7_gram65_run0Rows.map Grid.ofRows
private theorem box27034_7_gram65_run0_eq : (box27034_7_gram64_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_7_gram65_run0 := by decide +kernel

private theorem box27034_7_gram65_run : box27034_7_gram64_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_7_gram65_run0 :=
  box27034_7_gram65_run0_eq

def box27034_7_gram65 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_7_gram65_checked : box27034_7_gram65.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram64_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram65_run (by decide +kernel)

private def box27034_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram64_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_7_gram66_run0 : Option (Grid 12) := box27034_7_gram66_run0Rows.map Grid.ofRows
private theorem box27034_7_gram66_run0_eq : (box27034_7_gram64_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_7_gram66_run0 := by decide +kernel

private theorem box27034_7_gram66_run : box27034_7_gram64_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_7_gram66_run0 :=
  box27034_7_gram66_run0_eq

def box27034_7_gram66 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_7_gram66_checked : box27034_7_gram66.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram66_run (by decide +kernel)

def box27034_7_gram64 : Tree 12 := .split 4 0x9364631061b0b260 4 6 (-137144582048528) box27034_7_gram65 box27034_7_gram66
private theorem box27034_7_gram64_checked : box27034_7_gram64.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram63_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram64_run box27034_7_gram64_left_eq box27034_7_gram64_right_eq box27034_7_gram65_checked box27034_7_gram66_checked

private def box27034_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram63_right.bind (run row27034Orientation.signs 15 0x429692b3b940906292b3b963936432b0b3406340631042b061b0b460b260))).map Grid.toRows)
private def box27034_7_gram67_run0 : Option (Grid 12) := box27034_7_gram67_run0Rows.map Grid.ofRows
private theorem box27034_7_gram67_run0_eq : (box27034_7_gram63_right.bind (run row27034Orientation.signs 15 0x429692b3b940906292b3b963936432b0b3406340631042b061b0b460b260)) = box27034_7_gram67_run0 := by decide +kernel

private theorem box27034_7_gram67_run : box27034_7_gram63_right.bind (run row27034Orientation.signs 15 0x429692b3b940906292b3b963936432b0b3406340631042b061b0b460b260) = box27034_7_gram67_run0 :=
  box27034_7_gram67_run0_eq

def box27034_7_gram67 : Tree 12 := .close 15 0x429692b3b940906292b3b963936432b0b3406340631042b061b0b460b260
private theorem box27034_7_gram67_checked : box27034_7_gram67.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram67_run (by decide +kernel)

def box27034_7_gram63 : Tree 12 := .split 1 0x6140 0 11 (-5657509607259) box27034_7_gram64 box27034_7_gram67
private theorem box27034_7_gram63_checked : box27034_7_gram63.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram62_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram63_run box27034_7_gram63_left_eq box27034_7_gram63_right_eq box27034_7_gram64_checked box27034_7_gram67_checked

private def box27034_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram62_right.bind (run row27034Orientation.signs 1 0x60b2))).map Grid.toRows)
private def box27034_7_gram68_run0 : Option (Grid 12) := box27034_7_gram68_run0Rows.map Grid.ofRows
private theorem box27034_7_gram68_run0_eq : (box27034_7_gram62_right.bind (run row27034Orientation.signs 1 0x60b2)) = box27034_7_gram68_run0 := by decide +kernel

private theorem box27034_7_gram68_run : box27034_7_gram62_right.bind (run row27034Orientation.signs 1 0x60b2) = box27034_7_gram68_run0 :=
  box27034_7_gram68_run0_eq

private def box27034_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram68_run0 0 0 0 11 (-5657509607259) false).map Grid.toRows)
private def box27034_7_gram68_left : Option (Grid 12) := box27034_7_gram68_leftRows.map Grid.ofRows
private theorem box27034_7_gram68_left_eq : splitChild? row27034Orientation.signs box27034_7_gram68_run0 0 0 0 11 (-5657509607259) false = box27034_7_gram68_left := by decide +kernel

private def box27034_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram68_run0 0 0 0 11 (-5657509607259) true).map Grid.toRows)
private def box27034_7_gram68_right : Option (Grid 12) := box27034_7_gram68_rightRows.map Grid.ofRows
private theorem box27034_7_gram68_right_eq : splitChild? row27034Orientation.signs box27034_7_gram68_run0 0 0 0 11 (-5657509607259) true = box27034_7_gram68_right := by decide +kernel

private def box27034_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram68_left.bind (run row27034Orientation.signs 11 0x6420429660b242b092b6b260b96460b2b460b260b410))).map Grid.toRows)
private def box27034_7_gram69_run0 : Option (Grid 12) := box27034_7_gram69_run0Rows.map Grid.ofRows
private theorem box27034_7_gram69_run0_eq : (box27034_7_gram68_left.bind (run row27034Orientation.signs 11 0x6420429660b242b092b6b260b96460b2b460b260b410)) = box27034_7_gram69_run0 := by decide +kernel

private theorem box27034_7_gram69_run : box27034_7_gram68_left.bind (run row27034Orientation.signs 11 0x6420429660b242b092b6b260b96460b2b460b260b410) = box27034_7_gram69_run0 :=
  box27034_7_gram69_run0_eq

def box27034_7_gram69 : Tree 12 := .close 11 0x6420429660b242b092b6b260b96460b2b460b260b410
private theorem box27034_7_gram69_checked : box27034_7_gram69.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram69_run (by decide +kernel)

private def box27034_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram68_right.bind (run row27034Orientation.signs 10 0x9364906263406310b260614060b261b0b260b410))).map Grid.toRows)
private def box27034_7_gram70_run0 : Option (Grid 12) := box27034_7_gram70_run0Rows.map Grid.ofRows
private theorem box27034_7_gram70_run0_eq : (box27034_7_gram68_right.bind (run row27034Orientation.signs 10 0x9364906263406310b260614060b261b0b260b410)) = box27034_7_gram70_run0 := by decide +kernel

private theorem box27034_7_gram70_run : box27034_7_gram68_right.bind (run row27034Orientation.signs 10 0x9364906263406310b260614060b261b0b260b410) = box27034_7_gram70_run0 :=
  box27034_7_gram70_run0_eq

private def box27034_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram70_run0 0 0 4 6 (-137144582048528) false).map Grid.toRows)
private def box27034_7_gram70_left : Option (Grid 12) := box27034_7_gram70_leftRows.map Grid.ofRows
private theorem box27034_7_gram70_left_eq : splitChild? row27034Orientation.signs box27034_7_gram70_run0 0 0 4 6 (-137144582048528) false = box27034_7_gram70_left := by decide +kernel

private def box27034_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram70_run0 0 0 4 6 (-137144582048528) true).map Grid.toRows)
private def box27034_7_gram70_right : Option (Grid 12) := box27034_7_gram70_rightRows.map Grid.ofRows
private theorem box27034_7_gram70_right_eq : splitChild? row27034Orientation.signs box27034_7_gram70_run0 0 0 4 6 (-137144582048528) true = box27034_7_gram70_right := by decide +kernel

private def box27034_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram70_left.bind (run row27034Orientation.signs 9 0x9064906292b092b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_7_gram71_run0 : Option (Grid 12) := box27034_7_gram71_run0Rows.map Grid.ofRows
private theorem box27034_7_gram71_run0_eq : (box27034_7_gram70_left.bind (run row27034Orientation.signs 9 0x9064906292b092b690b4b9649063b4606340)) = box27034_7_gram71_run0 := by decide +kernel

private theorem box27034_7_gram71_run : box27034_7_gram70_left.bind (run row27034Orientation.signs 9 0x9064906292b092b690b4b9649063b4606340) = box27034_7_gram71_run0 :=
  box27034_7_gram71_run0_eq

def box27034_7_gram71 : Tree 12 := .close 9 0x9064906292b092b690b4b9649063b4606340
private theorem box27034_7_gram71_checked : box27034_7_gram71.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram70_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram71_run (by decide +kernel)

private def box27034_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram70_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_7_gram72_run0 : Option (Grid 12) := box27034_7_gram72_run0Rows.map Grid.ofRows
private theorem box27034_7_gram72_run0_eq : (box27034_7_gram70_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_7_gram72_run0 := by decide +kernel

private theorem box27034_7_gram72_run : box27034_7_gram70_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_7_gram72_run0 :=
  box27034_7_gram72_run0_eq

def box27034_7_gram72 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_7_gram72_checked : box27034_7_gram72.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram70_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram72_run (by decide +kernel)

def box27034_7_gram70 : Tree 12 := .split 10 0x9364906263406310b260614060b261b0b260b410 4 6 (-137144582048528) box27034_7_gram71 box27034_7_gram72
private theorem box27034_7_gram70_checked : box27034_7_gram70.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram68_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram70_run box27034_7_gram70_left_eq box27034_7_gram70_right_eq box27034_7_gram71_checked box27034_7_gram72_checked

def box27034_7_gram68 : Tree 12 := .split 1 0x60b2 0 11 (-5657509607259) box27034_7_gram69 box27034_7_gram70
private theorem box27034_7_gram68_checked : box27034_7_gram68.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram62_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram68_run box27034_7_gram68_left_eq box27034_7_gram68_right_eq box27034_7_gram69_checked box27034_7_gram70_checked

def box27034_7_gram62 : Tree 12 := .split 0 0x0 0 6 (121209284439569) box27034_7_gram63 box27034_7_gram68
private theorem box27034_7_gram62_checked : box27034_7_gram62.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram50_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram62_run box27034_7_gram62_left_eq box27034_7_gram62_right_eq box27034_7_gram63_checked box27034_7_gram68_checked

def box27034_7_gram50 : Tree 12 := .split 1 0xb410 4 6 (-160344178163677) box27034_7_gram51 box27034_7_gram62
private theorem box27034_7_gram50_checked : box27034_7_gram50.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram42_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram50_run box27034_7_gram50_left_eq box27034_7_gram50_right_eq box27034_7_gram51_checked box27034_7_gram62_checked

def box27034_7_gram42 : Tree 12 := .split 0 0x0 0 11 (-29257607385174) box27034_7_gram43 box27034_7_gram50
private theorem box27034_7_gram42_checked : box27034_7_gram42.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram42_run box27034_7_gram42_left_eq box27034_7_gram42_right_eq box27034_7_gram43_checked box27034_7_gram50_checked

def box27034_7_gram4 : Tree 12 := .split 1 0xb496 0 6 (88290880972452) box27034_7_gram5 box27034_7_gram42
theorem box27034_7_gram4_checked : box27034_7_gram4.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram4_run box27034_7_gram4_left_eq box27034_7_gram4_right_eq box27034_7_gram5_checked box27034_7_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
