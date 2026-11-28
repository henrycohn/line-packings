module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11132_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11132_15_start : Option (Grid 12) := box11132_15_startRows.map Grid.ofRows
private theorem box11132_15_start_eq : (some (angleStart row11132Pattern row11132Cuts (209329421742506, 209698857649439))) = box11132_15_start := by decide +kernel

private def box11132_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_start.bind (run row11132Orientation.signs 2 0xb384a342))).map Grid.toRows)
private def box11132_15_gram0_run0 : Option (Grid 12) := box11132_15_gram0_run0Rows.map Grid.ofRows
private theorem box11132_15_gram0_run0_eq : (box11132_15_start.bind (run row11132Orientation.signs 2 0xb384a342)) = box11132_15_gram0_run0 := by decide +kernel

private theorem box11132_15_gram0_run : box11132_15_start.bind (run row11132Orientation.signs 2 0xb384a342) = box11132_15_gram0_run0 :=
  box11132_15_gram0_run0_eq

private def box11132_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram0_run0 0 0 4 7 (-133573651212748) false).map Grid.toRows)
private def box11132_15_gram0_left : Option (Grid 12) := box11132_15_gram0_leftRows.map Grid.ofRows
private theorem box11132_15_gram0_left_eq : splitChild? row11132Orientation.signs box11132_15_gram0_run0 0 0 4 7 (-133573651212748) false = box11132_15_gram0_left := by decide +kernel

private def box11132_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram0_run0 0 0 4 7 (-133573651212748) true).map Grid.toRows)
private def box11132_15_gram0_right : Option (Grid 12) := box11132_15_gram0_rightRows.map Grid.ofRows
private theorem box11132_15_gram0_right_eq : splitChild? row11132Orientation.signs box11132_15_gram0_run0 0 0 4 7 (-133573651212748) true = box11132_15_gram0_right := by decide +kernel

private theorem box11132_15_gram1_run : box11132_15_gram0_left.bind (run row11132Orientation.signs 0 0x0) = box11132_15_gram0_left :=
  run_from_zero row11132Orientation.signs 0 box11132_15_gram0_left

private def box11132_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram0_left 0 0 3 4 (70694844033886) false).map Grid.toRows)
private def box11132_15_gram1_left : Option (Grid 12) := box11132_15_gram1_leftRows.map Grid.ofRows
private theorem box11132_15_gram1_left_eq : splitChild? row11132Orientation.signs box11132_15_gram0_left 0 0 3 4 (70694844033886) false = box11132_15_gram1_left := by decide +kernel

private def box11132_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram0_left 0 0 3 4 (70694844033886) true).map Grid.toRows)
private def box11132_15_gram1_right : Option (Grid 12) := box11132_15_gram1_rightRows.map Grid.ofRows
private theorem box11132_15_gram1_right_eq : splitChild? row11132Orientation.signs box11132_15_gram0_left 0 0 3 4 (70694844033886) true = box11132_15_gram1_right := by decide +kernel

private theorem box11132_15_gram2_run : box11132_15_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_15_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_15_gram1_left

private def box11132_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram1_left 0 0 4 7 (-171636254431094) false).map Grid.toRows)
private def box11132_15_gram2_left : Option (Grid 12) := box11132_15_gram2_leftRows.map Grid.ofRows
private theorem box11132_15_gram2_left_eq : splitChild? row11132Orientation.signs box11132_15_gram1_left 0 0 4 7 (-171636254431094) false = box11132_15_gram2_left := by decide +kernel

private def box11132_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram1_left 0 0 4 7 (-171636254431094) true).map Grid.toRows)
private def box11132_15_gram2_right : Option (Grid 12) := box11132_15_gram2_rightRows.map Grid.ofRows
private theorem box11132_15_gram2_right_eq : splitChild? row11132Orientation.signs box11132_15_gram1_left 0 0 4 7 (-171636254431094) true = box11132_15_gram2_right := by decide +kernel

private def box11132_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram2_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_15_gram3_run0 : Option (Grid 12) := box11132_15_gram3_run0Rows.map Grid.ofRows
private theorem box11132_15_gram3_run0_eq : (box11132_15_gram2_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_15_gram3_run0 := by decide +kernel

private theorem box11132_15_gram3_run : box11132_15_gram2_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_15_gram3_run0 :=
  box11132_15_gram3_run0_eq

def box11132_15_gram3 : Tree 12 := .close 1 0x7041
private theorem box11132_15_gram3_checked : box11132_15_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box11132_15_gram3_run (by decide +kernel)

private theorem box11132_15_gram4_run : box11132_15_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_15_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_15_gram2_right

private def box11132_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram2_right 0 0 3 4 (50285607993744) false).map Grid.toRows)
private def box11132_15_gram4_left : Option (Grid 12) := box11132_15_gram4_leftRows.map Grid.ofRows
private theorem box11132_15_gram4_left_eq : splitChild? row11132Orientation.signs box11132_15_gram2_right 0 0 3 4 (50285607993744) false = box11132_15_gram4_left := by decide +kernel

private def box11132_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram2_right 0 0 3 4 (50285607993744) true).map Grid.toRows)
private def box11132_15_gram4_right : Option (Grid 12) := box11132_15_gram4_rightRows.map Grid.ofRows
private theorem box11132_15_gram4_right_eq : splitChild? row11132Orientation.signs box11132_15_gram2_right 0 0 3 4 (50285607993744) true = box11132_15_gram4_right := by decide +kernel

private theorem box11132_15_gram5_run : box11132_15_gram4_left.bind (run row11132Orientation.signs 0 0x0) = box11132_15_gram4_left :=
  run_from_zero row11132Orientation.signs 0 box11132_15_gram4_left

private def box11132_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram4_left 0 0 4 7 (-152604952821921) false).map Grid.toRows)
private def box11132_15_gram5_left : Option (Grid 12) := box11132_15_gram5_leftRows.map Grid.ofRows
private theorem box11132_15_gram5_left_eq : splitChild? row11132Orientation.signs box11132_15_gram4_left 0 0 4 7 (-152604952821921) false = box11132_15_gram5_left := by decide +kernel

private def box11132_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram4_left 0 0 4 7 (-152604952821921) true).map Grid.toRows)
private def box11132_15_gram5_right : Option (Grid 12) := box11132_15_gram5_rightRows.map Grid.ofRows
private theorem box11132_15_gram5_right_eq : splitChild? row11132Orientation.signs box11132_15_gram4_left 0 0 4 7 (-152604952821921) true = box11132_15_gram5_right := by decide +kernel

private theorem box11132_15_gram6_run : box11132_15_gram5_left.bind (run row11132Orientation.signs 0 0x0) = box11132_15_gram5_left :=
  run_from_zero row11132Orientation.signs 0 box11132_15_gram5_left

private def box11132_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram5_left 0 0 3 4 (40080989973673) false).map Grid.toRows)
private def box11132_15_gram6_left : Option (Grid 12) := box11132_15_gram6_leftRows.map Grid.ofRows
private theorem box11132_15_gram6_left_eq : splitChild? row11132Orientation.signs box11132_15_gram5_left 0 0 3 4 (40080989973673) false = box11132_15_gram6_left := by decide +kernel

private def box11132_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram5_left 0 0 3 4 (40080989973673) true).map Grid.toRows)
private def box11132_15_gram6_right : Option (Grid 12) := box11132_15_gram6_rightRows.map Grid.ofRows
private theorem box11132_15_gram6_right_eq : splitChild? row11132Orientation.signs box11132_15_gram5_left 0 0 3 4 (40080989973673) true = box11132_15_gram6_right := by decide +kernel

private def box11132_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram6_left.bind (run row11132Orientation.signs 3 0x874386436341))).map Grid.toRows)
private def box11132_15_gram7_run0 : Option (Grid 12) := box11132_15_gram7_run0Rows.map Grid.ofRows
private theorem box11132_15_gram7_run0_eq : (box11132_15_gram6_left.bind (run row11132Orientation.signs 3 0x874386436341)) = box11132_15_gram7_run0 := by decide +kernel

private theorem box11132_15_gram7_run : box11132_15_gram6_left.bind (run row11132Orientation.signs 3 0x874386436341) = box11132_15_gram7_run0 :=
  box11132_15_gram7_run0_eq

private def box11132_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram7_run0 0 0 4 7 (-162120603626508) false).map Grid.toRows)
private def box11132_15_gram7_left : Option (Grid 12) := box11132_15_gram7_leftRows.map Grid.ofRows
private theorem box11132_15_gram7_left_eq : splitChild? row11132Orientation.signs box11132_15_gram7_run0 0 0 4 7 (-162120603626508) false = box11132_15_gram7_left := by decide +kernel

private def box11132_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram7_run0 0 0 4 7 (-162120603626508) true).map Grid.toRows)
private def box11132_15_gram7_right : Option (Grid 12) := box11132_15_gram7_rightRows.map Grid.ofRows
private theorem box11132_15_gram7_right_eq : splitChild? row11132Orientation.signs box11132_15_gram7_run0 0 0 4 7 (-162120603626508) true = box11132_15_gram7_right := by decide +kernel

private def box11132_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram7_left.bind (run row11132Orientation.signs 10 0xa78484b998a787a484b998a7a964a67497648743))).map Grid.toRows)
private def box11132_15_gram8_run0 : Option (Grid 12) := box11132_15_gram8_run0Rows.map Grid.ofRows
private theorem box11132_15_gram8_run0_eq : (box11132_15_gram7_left.bind (run row11132Orientation.signs 10 0xa78484b998a787a484b998a7a964a67497648743)) = box11132_15_gram8_run0 := by decide +kernel

private theorem box11132_15_gram8_run : box11132_15_gram7_left.bind (run row11132Orientation.signs 10 0xa78484b998a787a484b998a7a964a67497648743) = box11132_15_gram8_run0 :=
  box11132_15_gram8_run0_eq

def box11132_15_gram8 : Tree 12 := .close 10 0xa78484b998a787a484b998a7a964a67497648743
private theorem box11132_15_gram8_checked : box11132_15_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box11132_15_gram8_run (by decide +kernel)

private def box11132_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram7_right.bind (run row11132Orientation.signs 11 0x84b9986484b986a4986484b998a7a96486a7a6749764))).map Grid.toRows)
private def box11132_15_gram9_run0 : Option (Grid 12) := box11132_15_gram9_run0Rows.map Grid.ofRows
private theorem box11132_15_gram9_run0_eq : (box11132_15_gram7_right.bind (run row11132Orientation.signs 11 0x84b9986484b986a4986484b998a7a96486a7a6749764)) = box11132_15_gram9_run0 := by decide +kernel

private theorem box11132_15_gram9_run : box11132_15_gram7_right.bind (run row11132Orientation.signs 11 0x84b9986484b986a4986484b998a7a96486a7a6749764) = box11132_15_gram9_run0 :=
  box11132_15_gram9_run0_eq

def box11132_15_gram9 : Tree 12 := .close 11 0x84b9986484b986a4986484b998a7a96486a7a6749764
private theorem box11132_15_gram9_checked : box11132_15_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram9_run (by decide +kernel)

def box11132_15_gram7 : Tree 12 := .split 3 0x874386436341 4 7 (-162120603626508) box11132_15_gram8 box11132_15_gram9
private theorem box11132_15_gram7_checked : box11132_15_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box11132_15_gram7_run box11132_15_gram7_left_eq box11132_15_gram7_right_eq box11132_15_gram8_checked box11132_15_gram9_checked

private def box11132_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram6_right.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_15_gram10_run0 : Option (Grid 12) := box11132_15_gram10_run0Rows.map Grid.ofRows
private theorem box11132_15_gram10_run0_eq : (box11132_15_gram6_right.bind (run row11132Orientation.signs 1 0x8743)) = box11132_15_gram10_run0 := by decide +kernel

private theorem box11132_15_gram10_run : box11132_15_gram6_right.bind (run row11132Orientation.signs 1 0x8743) = box11132_15_gram10_run0 :=
  box11132_15_gram10_run0_eq

private def box11132_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram10_run0 0 0 4 7 (-162120603626508) false).map Grid.toRows)
private def box11132_15_gram10_left : Option (Grid 12) := box11132_15_gram10_leftRows.map Grid.ofRows
private theorem box11132_15_gram10_left_eq : splitChild? row11132Orientation.signs box11132_15_gram10_run0 0 0 4 7 (-162120603626508) false = box11132_15_gram10_left := by decide +kernel

private def box11132_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram10_run0 0 0 4 7 (-162120603626508) true).map Grid.toRows)
private def box11132_15_gram10_right : Option (Grid 12) := box11132_15_gram10_rightRows.map Grid.ofRows
private theorem box11132_15_gram10_right_eq : splitChild? row11132Orientation.signs box11132_15_gram10_run0 0 0 4 7 (-162120603626508) true = box11132_15_gram10_right := by decide +kernel

private def box11132_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram10_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_15_gram11_run0 : Option (Grid 12) := box11132_15_gram11_run0Rows.map Grid.ofRows
private theorem box11132_15_gram11_run0_eq : (box11132_15_gram10_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_15_gram11_run0 := by decide +kernel

private theorem box11132_15_gram11_run : box11132_15_gram10_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_15_gram11_run0 :=
  box11132_15_gram11_run0_eq

def box11132_15_gram11 : Tree 12 := .close 1 0x7043
private theorem box11132_15_gram11_checked : box11132_15_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box11132_15_gram11_run (by decide +kernel)

private def box11132_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram10_right.bind (run row11132Orientation.signs 8 0x84b998a787a484b998a7a964a6749764))).map Grid.toRows)
private def box11132_15_gram12_run0 : Option (Grid 12) := box11132_15_gram12_run0Rows.map Grid.ofRows
private theorem box11132_15_gram12_run0_eq : (box11132_15_gram10_right.bind (run row11132Orientation.signs 8 0x84b998a787a484b998a7a964a6749764)) = box11132_15_gram12_run0 := by decide +kernel

private theorem box11132_15_gram12_run : box11132_15_gram10_right.bind (run row11132Orientation.signs 8 0x84b998a787a484b998a7a964a6749764) = box11132_15_gram12_run0 :=
  box11132_15_gram12_run0_eq

def box11132_15_gram12 : Tree 12 := .close 8 0x84b998a787a484b998a7a964a6749764
private theorem box11132_15_gram12_checked : box11132_15_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram12_run (by decide +kernel)

def box11132_15_gram10 : Tree 12 := .split 1 0x8743 4 7 (-162120603626508) box11132_15_gram11 box11132_15_gram12
private theorem box11132_15_gram10_checked : box11132_15_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box11132_15_gram10_run box11132_15_gram10_left_eq box11132_15_gram10_right_eq box11132_15_gram11_checked box11132_15_gram12_checked

def box11132_15_gram6 : Tree 12 := .split 0 0x0 3 4 (40080989973673) box11132_15_gram7 box11132_15_gram10
private theorem box11132_15_gram6_checked : box11132_15_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box11132_15_gram6_run box11132_15_gram6_left_eq box11132_15_gram6_right_eq box11132_15_gram7_checked box11132_15_gram10_checked

private def box11132_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram5_right.bind (run row11132Orientation.signs 4 0xa964a67493749764))).map Grid.toRows)
private def box11132_15_gram13_run0 : Option (Grid 12) := box11132_15_gram13_run0Rows.map Grid.ofRows
private theorem box11132_15_gram13_run0_eq : (box11132_15_gram5_right.bind (run row11132Orientation.signs 4 0xa964a67493749764)) = box11132_15_gram13_run0 := by decide +kernel

private theorem box11132_15_gram13_run : box11132_15_gram5_right.bind (run row11132Orientation.signs 4 0xa964a67493749764) = box11132_15_gram13_run0 :=
  box11132_15_gram13_run0_eq

private def box11132_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram13_run0 0 0 3 4 (40080989973673) false).map Grid.toRows)
private def box11132_15_gram13_left : Option (Grid 12) := box11132_15_gram13_leftRows.map Grid.ofRows
private theorem box11132_15_gram13_left_eq : splitChild? row11132Orientation.signs box11132_15_gram13_run0 0 0 3 4 (40080989973673) false = box11132_15_gram13_left := by decide +kernel

private def box11132_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram13_run0 0 0 3 4 (40080989973673) true).map Grid.toRows)
private def box11132_15_gram13_right : Option (Grid 12) := box11132_15_gram13_rightRows.map Grid.ofRows
private theorem box11132_15_gram13_right_eq : splitChild? row11132Orientation.signs box11132_15_gram13_run0 0 0 3 4 (40080989973673) true = box11132_15_gram13_right := by decide +kernel

private def box11132_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram13_left.bind (run row11132Orientation.signs 3 0x864393416341))).map Grid.toRows)
private def box11132_15_gram14_run0 : Option (Grid 12) := box11132_15_gram14_run0Rows.map Grid.ofRows
private theorem box11132_15_gram14_run0_eq : (box11132_15_gram13_left.bind (run row11132Orientation.signs 3 0x864393416341)) = box11132_15_gram14_run0 := by decide +kernel

private theorem box11132_15_gram14_run : box11132_15_gram13_left.bind (run row11132Orientation.signs 3 0x864393416341) = box11132_15_gram14_run0 :=
  box11132_15_gram14_run0_eq

private def box11132_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram14_run0 0 0 4 7 (-143089302017335) false).map Grid.toRows)
private def box11132_15_gram14_left : Option (Grid 12) := box11132_15_gram14_leftRows.map Grid.ofRows
private theorem box11132_15_gram14_left_eq : splitChild? row11132Orientation.signs box11132_15_gram14_run0 0 0 4 7 (-143089302017335) false = box11132_15_gram14_left := by decide +kernel

private def box11132_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram14_run0 0 0 4 7 (-143089302017335) true).map Grid.toRows)
private def box11132_15_gram14_right : Option (Grid 12) := box11132_15_gram14_rightRows.map Grid.ofRows
private theorem box11132_15_gram14_right_eq : splitChild? row11132Orientation.signs box11132_15_gram14_run0 0 0 4 7 (-143089302017335) true = box11132_15_gram14_right := by decide +kernel

private def box11132_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram14_left.bind (run row11132Orientation.signs 27 0x43b8b496b694b394b493b483b64384b993a763a7b394b384a3849864b49384b9b39893a7a384986484b998a7a96486a7a67497648743))).map Grid.toRows)
private def box11132_15_gram15_run0 : Option (Grid 12) := box11132_15_gram15_run0Rows.map Grid.ofRows
private theorem box11132_15_gram15_run0_eq : (box11132_15_gram14_left.bind (run row11132Orientation.signs 27 0x43b8b496b694b394b493b483b64384b993a763a7b394b384a3849864b49384b9b39893a7a384986484b998a7a96486a7a67497648743)) = box11132_15_gram15_run0 := by decide +kernel

private theorem box11132_15_gram15_run : box11132_15_gram14_left.bind (run row11132Orientation.signs 27 0x43b8b496b694b394b493b483b64384b993a763a7b394b384a3849864b49384b9b39893a7a384986484b998a7a96486a7a67497648743) = box11132_15_gram15_run0 :=
  box11132_15_gram15_run0_eq

def box11132_15_gram15 : Tree 12 := .close 27 0x43b8b496b694b394b493b483b64384b993a763a7b394b384a3849864b49384b9b39893a7a384986484b998a7a96486a7a67497648743
private theorem box11132_15_gram15_checked : box11132_15_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box11132_15_gram15_run (by decide +kernel)

private def box11132_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram14_right.bind (run row11132Orientation.signs 10 0x43b9b39898a793a7a387874384b998a797648743))).map Grid.toRows)
private def box11132_15_gram16_run0 : Option (Grid 12) := box11132_15_gram16_run0Rows.map Grid.ofRows
private theorem box11132_15_gram16_run0_eq : (box11132_15_gram14_right.bind (run row11132Orientation.signs 10 0x43b9b39898a793a7a387874384b998a797648743)) = box11132_15_gram16_run0 := by decide +kernel

private theorem box11132_15_gram16_run : box11132_15_gram14_right.bind (run row11132Orientation.signs 10 0x43b9b39898a793a7a387874384b998a797648743) = box11132_15_gram16_run0 :=
  box11132_15_gram16_run0_eq

def box11132_15_gram16 : Tree 12 := .close 10 0x43b9b39898a793a7a387874384b998a797648743
private theorem box11132_15_gram16_checked : box11132_15_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram16_run (by decide +kernel)

def box11132_15_gram14 : Tree 12 := .split 3 0x864393416341 4 7 (-143089302017335) box11132_15_gram15 box11132_15_gram16
private theorem box11132_15_gram14_checked : box11132_15_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box11132_15_gram14_run box11132_15_gram14_left_eq box11132_15_gram14_right_eq box11132_15_gram15_checked box11132_15_gram16_checked

private def box11132_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram13_right.bind (run row11132Orientation.signs 3 0x936432404031))).map Grid.toRows)
private def box11132_15_gram17_run0 : Option (Grid 12) := box11132_15_gram17_run0Rows.map Grid.ofRows
private theorem box11132_15_gram17_run0_eq : (box11132_15_gram13_right.bind (run row11132Orientation.signs 3 0x936432404031)) = box11132_15_gram17_run0 := by decide +kernel

private theorem box11132_15_gram17_run : box11132_15_gram13_right.bind (run row11132Orientation.signs 3 0x936432404031) = box11132_15_gram17_run0 :=
  box11132_15_gram17_run0_eq

private def box11132_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram17_run0 0 0 4 7 (-143089302017335) false).map Grid.toRows)
private def box11132_15_gram17_left : Option (Grid 12) := box11132_15_gram17_leftRows.map Grid.ofRows
private theorem box11132_15_gram17_left_eq : splitChild? row11132Orientation.signs box11132_15_gram17_run0 0 0 4 7 (-143089302017335) false = box11132_15_gram17_left := by decide +kernel

private def box11132_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram17_run0 0 0 4 7 (-143089302017335) true).map Grid.toRows)
private def box11132_15_gram17_right : Option (Grid 12) := box11132_15_gram17_rightRows.map Grid.ofRows
private theorem box11132_15_gram17_right_eq : splitChild? row11132Orientation.signs box11132_15_gram17_run0 0 0 4 7 (-143089302017335) true = box11132_15_gram17_right := by decide +kernel

private def box11132_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram17_left.bind (run row11132Orientation.signs 32 0x43b993b8b39898a4b394b482428084b9b49893a782b5a38498648643b2438243804384b985a9b498b39898a793a763a782b5a384a964a3649364b24384b985a9b498b39898a786a763a7a674a37497648743))).map Grid.toRows)
private def box11132_15_gram18_run0 : Option (Grid 12) := box11132_15_gram18_run0Rows.map Grid.ofRows
private theorem box11132_15_gram18_run0_eq : (box11132_15_gram17_left.bind (run row11132Orientation.signs 32 0x43b993b8b39898a4b394b482428084b9b49893a782b5a38498648643b2438243804384b985a9b498b39898a793a763a782b5a384a964a3649364b24384b985a9b498b39898a786a763a7a674a37497648743)) = box11132_15_gram18_run0 := by decide +kernel

private def box11132_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram18_run0.bind (run row11132Orientation.signs 9 0x43b993b8b39898a4b394b482428084b9b498))).map Grid.toRows)
private def box11132_15_gram18_run32 : Option (Grid 12) := box11132_15_gram18_run32Rows.map Grid.ofRows
private theorem box11132_15_gram18_run32_eq : (box11132_15_gram18_run0.bind (run row11132Orientation.signs 9 0x43b993b8b39898a4b394b482428084b9b498)) = box11132_15_gram18_run32 := by decide +kernel

private theorem box11132_15_gram18_run : box11132_15_gram17_left.bind (run row11132Orientation.signs 41 0x43b993b8b39898a4b394b482428084b9b49893a782b5a38498648643b2438243804384b985a9b498b39898a793a763a782b5a384a964a3649364b24384b985a9b498b39898a786a763a7a674a37497648743) = box11132_15_gram18_run32 :=
  run_from_eq row11132Orientation.signs 32 9 0x43b993b8b39898a4b394b482428084b9b49893a782b5a38498648643b2438243804384b985a9b498b39898a793a763a782b5a384a964a3649364b24384b985a9b498b39898a786a763a7a674a37497648743 box11132_15_gram18_run0_eq (box11132_15_gram18_run32_eq)

def box11132_15_gram18 : Tree 12 := .close 41 0x43b993b8b39898a4b394b482428084b9b49893a782b5a38498648643b2438243804384b985a9b498b39898a793a763a782b5a384a964a3649364b24384b985a9b498b39898a786a763a7a674a37497648743
private theorem box11132_15_gram18_checked : box11132_15_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box11132_15_gram18_run (by decide +kernel)

private def box11132_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram17_right.bind (run row11132Orientation.signs 9 0x84b998a7a964874384b998a7a67497648743))).map Grid.toRows)
private def box11132_15_gram19_run0 : Option (Grid 12) := box11132_15_gram19_run0Rows.map Grid.ofRows
private theorem box11132_15_gram19_run0_eq : (box11132_15_gram17_right.bind (run row11132Orientation.signs 9 0x84b998a7a964874384b998a7a67497648743)) = box11132_15_gram19_run0 := by decide +kernel

private theorem box11132_15_gram19_run : box11132_15_gram17_right.bind (run row11132Orientation.signs 9 0x84b998a7a964874384b998a7a67497648743) = box11132_15_gram19_run0 :=
  box11132_15_gram19_run0_eq

def box11132_15_gram19 : Tree 12 := .close 9 0x84b998a7a964874384b998a7a67497648743
private theorem box11132_15_gram19_checked : box11132_15_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram19_run (by decide +kernel)

def box11132_15_gram17 : Tree 12 := .split 3 0x936432404031 4 7 (-143089302017335) box11132_15_gram18 box11132_15_gram19
private theorem box11132_15_gram17_checked : box11132_15_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box11132_15_gram17_run box11132_15_gram17_left_eq box11132_15_gram17_right_eq box11132_15_gram18_checked box11132_15_gram19_checked

def box11132_15_gram13 : Tree 12 := .split 4 0xa964a67493749764 3 4 (40080989973673) box11132_15_gram14 box11132_15_gram17
private theorem box11132_15_gram13_checked : box11132_15_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box11132_15_gram13_run box11132_15_gram13_left_eq box11132_15_gram13_right_eq box11132_15_gram14_checked box11132_15_gram17_checked

def box11132_15_gram5 : Tree 12 := .split 0 0x0 4 7 (-152604952821921) box11132_15_gram6 box11132_15_gram13
private theorem box11132_15_gram5_checked : box11132_15_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box11132_15_gram5_run box11132_15_gram5_left_eq box11132_15_gram5_right_eq box11132_15_gram6_checked box11132_15_gram13_checked

private theorem box11132_15_gram20_run : box11132_15_gram4_right.bind (run row11132Orientation.signs 0 0x0) = box11132_15_gram4_right :=
  run_from_zero row11132Orientation.signs 0 box11132_15_gram4_right

private def box11132_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram4_right 0 0 4 7 (-152604952821921) false).map Grid.toRows)
private def box11132_15_gram20_left : Option (Grid 12) := box11132_15_gram20_leftRows.map Grid.ofRows
private theorem box11132_15_gram20_left_eq : splitChild? row11132Orientation.signs box11132_15_gram4_right 0 0 4 7 (-152604952821921) false = box11132_15_gram20_left := by decide +kernel

private def box11132_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram4_right 0 0 4 7 (-152604952821921) true).map Grid.toRows)
private def box11132_15_gram20_right : Option (Grid 12) := box11132_15_gram20_rightRows.map Grid.ofRows
private theorem box11132_15_gram20_right_eq : splitChild? row11132Orientation.signs box11132_15_gram4_right 0 0 4 7 (-152604952821921) true = box11132_15_gram20_right := by decide +kernel

private def box11132_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram20_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_15_gram21_run0 : Option (Grid 12) := box11132_15_gram21_run0Rows.map Grid.ofRows
private theorem box11132_15_gram21_run0_eq : (box11132_15_gram20_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_15_gram21_run0 := by decide +kernel

private theorem box11132_15_gram21_run : box11132_15_gram20_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_15_gram21_run0 :=
  box11132_15_gram21_run0_eq

def box11132_15_gram21 : Tree 12 := .close 1 0x7043
private theorem box11132_15_gram21_checked : box11132_15_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box11132_15_gram21_run (by decide +kernel)

private def box11132_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram20_right.bind (run row11132Orientation.signs 4 0xa964a67493749764))).map Grid.toRows)
private def box11132_15_gram22_run0 : Option (Grid 12) := box11132_15_gram22_run0Rows.map Grid.ofRows
private theorem box11132_15_gram22_run0_eq : (box11132_15_gram20_right.bind (run row11132Orientation.signs 4 0xa964a67493749764)) = box11132_15_gram22_run0 := by decide +kernel

private theorem box11132_15_gram22_run : box11132_15_gram20_right.bind (run row11132Orientation.signs 4 0xa964a67493749764) = box11132_15_gram22_run0 :=
  box11132_15_gram22_run0_eq

private def box11132_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram22_run0 0 0 3 4 (60490226013815) false).map Grid.toRows)
private def box11132_15_gram22_left : Option (Grid 12) := box11132_15_gram22_leftRows.map Grid.ofRows
private theorem box11132_15_gram22_left_eq : splitChild? row11132Orientation.signs box11132_15_gram22_run0 0 0 3 4 (60490226013815) false = box11132_15_gram22_left := by decide +kernel

private def box11132_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram22_run0 0 0 3 4 (60490226013815) true).map Grid.toRows)
private def box11132_15_gram22_right : Option (Grid 12) := box11132_15_gram22_rightRows.map Grid.ofRows
private theorem box11132_15_gram22_right_eq : splitChild? row11132Orientation.signs box11132_15_gram22_run0 0 0 3 4 (60490226013815) true = box11132_15_gram22_right := by decide +kernel

private def box11132_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram22_left.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031))).map Grid.toRows)
private def box11132_15_gram23_run0 : Option (Grid 12) := box11132_15_gram23_run0Rows.map Grid.ofRows
private theorem box11132_15_gram23_run0_eq : (box11132_15_gram22_left.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031)) = box11132_15_gram23_run0 := by decide +kernel

private theorem box11132_15_gram23_run : box11132_15_gram22_left.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031) = box11132_15_gram23_run0 :=
  box11132_15_gram23_run0_eq

private def box11132_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram23_run0 0 0 4 7 (-143089302017335) false).map Grid.toRows)
private def box11132_15_gram23_left : Option (Grid 12) := box11132_15_gram23_leftRows.map Grid.ofRows
private theorem box11132_15_gram23_left_eq : splitChild? row11132Orientation.signs box11132_15_gram23_run0 0 0 4 7 (-143089302017335) false = box11132_15_gram23_left := by decide +kernel

private def box11132_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram23_run0 0 0 4 7 (-143089302017335) true).map Grid.toRows)
private def box11132_15_gram23_right : Option (Grid 12) := box11132_15_gram23_rightRows.map Grid.ofRows
private theorem box11132_15_gram23_right_eq : splitChild? row11132Orientation.signs box11132_15_gram23_run0 0 0 4 7 (-143089302017335) true = box11132_15_gram23_right := by decide +kernel

private def box11132_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram23_left.bind (run row11132Orientation.signs 24 0xb18686a4b694b194b184b482824084b9b49882b59864b2438143804384b985a9b498b39898a786a7a674917497648743))).map Grid.toRows)
private def box11132_15_gram24_run0 : Option (Grid 12) := box11132_15_gram24_run0Rows.map Grid.ofRows
private theorem box11132_15_gram24_run0_eq : (box11132_15_gram23_left.bind (run row11132Orientation.signs 24 0xb18686a4b694b194b184b482824084b9b49882b59864b2438143804384b985a9b498b39898a786a7a674917497648743)) = box11132_15_gram24_run0 := by decide +kernel

private theorem box11132_15_gram24_run : box11132_15_gram23_left.bind (run row11132Orientation.signs 24 0xb18686a4b694b194b184b482824084b9b49882b59864b2438143804384b985a9b498b39898a786a7a674917497648743) = box11132_15_gram24_run0 :=
  box11132_15_gram24_run0_eq

def box11132_15_gram24 : Tree 12 := .close 24 0xb18686a4b694b194b184b482824084b9b49882b59864b2438143804384b985a9b498b39898a786a7a674917497648743
private theorem box11132_15_gram24_checked : box11132_15_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box11132_15_gram24_run (by decide +kernel)

private def box11132_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram23_right.bind (run row11132Orientation.signs 21 0x84b998648643b482824084b998a763a782b5a964a364b243804384b985a9b498b39898a786a7a6749764))).map Grid.toRows)
private def box11132_15_gram25_run0 : Option (Grid 12) := box11132_15_gram25_run0Rows.map Grid.ofRows
private theorem box11132_15_gram25_run0_eq : (box11132_15_gram23_right.bind (run row11132Orientation.signs 21 0x84b998648643b482824084b998a763a782b5a964a364b243804384b985a9b498b39898a786a7a6749764)) = box11132_15_gram25_run0 := by decide +kernel

private theorem box11132_15_gram25_run : box11132_15_gram23_right.bind (run row11132Orientation.signs 21 0x84b998648643b482824084b998a763a782b5a964a364b243804384b985a9b498b39898a786a7a6749764) = box11132_15_gram25_run0 :=
  box11132_15_gram25_run0_eq

def box11132_15_gram25 : Tree 12 := .close 21 0x84b998648643b482824084b998a763a782b5a964a364b243804384b985a9b498b39898a786a7a6749764
private theorem box11132_15_gram25_checked : box11132_15_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram25_run (by decide +kernel)

def box11132_15_gram23 : Tree 12 := .split 6 0x324084b998a7936487434031 4 7 (-143089302017335) box11132_15_gram24 box11132_15_gram25
private theorem box11132_15_gram23_checked : box11132_15_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box11132_15_gram23_run box11132_15_gram23_left_eq box11132_15_gram23_right_eq box11132_15_gram24_checked box11132_15_gram25_checked

private def box11132_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram22_right.bind (run row11132Orientation.signs 32 0xb186b694b194b1849184618498648143b482b681b490824084b9b09882b59864b183b243904380439062b052b342b49084b985a950a8b398b098608498645062b05284b985a950a8a097b18460849864936470838643b2438143b04390438043b0629062506284b985a9b498b39863a760849864a36493648643b24392438043324084b9b498b39898a786a763a7b384a3649364874370434031))).map Grid.toRows)
private def box11132_15_gram26_run0 : Option (Grid 12) := box11132_15_gram26_run0Rows.map Grid.ofRows
private theorem box11132_15_gram26_run0_eq : (box11132_15_gram22_right.bind (run row11132Orientation.signs 32 0xb186b694b194b1849184618498648143b482b681b490824084b9b09882b59864b183b243904380439062b052b342b49084b985a950a8b398b098608498645062b05284b985a950a8a097b18460849864936470838643b2438143b04390438043b0629062506284b985a9b498b39863a760849864a36493648643b24392438043324084b9b498b39898a786a763a7b384a3649364874370434031)) = box11132_15_gram26_run0 := by decide +kernel

private def box11132_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram26_run0.bind (run row11132Orientation.signs 32 0xb186b694b194b1849184618498648143b482b681b490824084b9b09882b59864b183b243904380439062b052b342b49084b985a950a8b398b098608498645062b05284b985a950a8a097b18460849864936470838643b2438143))).map Grid.toRows)
private def box11132_15_gram26_run32 : Option (Grid 12) := box11132_15_gram26_run32Rows.map Grid.ofRows
private theorem box11132_15_gram26_run32_eq : (box11132_15_gram26_run0.bind (run row11132Orientation.signs 32 0xb186b694b194b1849184618498648143b482b681b490824084b9b09882b59864b183b243904380439062b052b342b49084b985a950a8b398b098608498645062b05284b985a950a8a097b18460849864936470838643b2438143)) = box11132_15_gram26_run32 := by decide +kernel

private def box11132_15_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram26_run32.bind (run row11132Orientation.signs 13 0xb186b694b194b1849184618498648143b482b681b490824084b9))).map Grid.toRows)
private def box11132_15_gram26_run64 : Option (Grid 12) := box11132_15_gram26_run64Rows.map Grid.ofRows
private theorem box11132_15_gram26_run64_eq : (box11132_15_gram26_run32.bind (run row11132Orientation.signs 13 0xb186b694b194b1849184618498648143b482b681b490824084b9)) = box11132_15_gram26_run64 := by decide +kernel

private theorem box11132_15_gram26_run : box11132_15_gram22_right.bind (run row11132Orientation.signs 77 0xb186b694b194b1849184618498648143b482b681b490824084b9b09882b59864b183b243904380439062b052b342b49084b985a950a8b398b098608498645062b05284b985a950a8a097b18460849864936470838643b2438143b04390438043b0629062506284b985a9b498b39863a760849864a36493648643b24392438043324084b9b498b39898a786a763a7b384a3649364874370434031) = box11132_15_gram26_run64 :=
  run_from_eq row11132Orientation.signs 32 45 0xb186b694b194b1849184618498648143b482b681b490824084b9b09882b59864b183b243904380439062b052b342b49084b985a950a8b398b098608498645062b05284b985a950a8a097b18460849864936470838643b2438143b04390438043b0629062506284b985a9b498b39863a760849864a36493648643b24392438043324084b9b498b39898a786a763a7b384a3649364874370434031 box11132_15_gram26_run0_eq (run_from_eq row11132Orientation.signs 32 13 0xb186b694b194b1849184618498648143b482b681b490824084b9b09882b59864b183b243904380439062b052b342b49084b985a950a8b398b098608498645062b05284b985a950a8a097b18460849864936470838643b2438143 box11132_15_gram26_run32_eq (box11132_15_gram26_run64_eq))

def box11132_15_gram26 : Tree 12 := .close 77 0xb186b694b194b1849184618498648143b482b681b490824084b9b09882b59864b183b243904380439062b052b342b49084b985a950a8b398b098608498645062b05284b985a950a8a097b18460849864936470838643b2438143b04390438043b0629062506284b985a9b498b39863a760849864a36493648643b24392438043324084b9b498b39898a786a763a7b384a3649364874370434031
private theorem box11132_15_gram26_checked : box11132_15_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram26_run (by decide +kernel)

def box11132_15_gram22 : Tree 12 := .split 4 0xa964a67493749764 3 4 (60490226013815) box11132_15_gram23 box11132_15_gram26
private theorem box11132_15_gram22_checked : box11132_15_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box11132_15_gram22_run box11132_15_gram22_left_eq box11132_15_gram22_right_eq box11132_15_gram23_checked box11132_15_gram26_checked

def box11132_15_gram20 : Tree 12 := .split 0 0x0 4 7 (-152604952821921) box11132_15_gram21 box11132_15_gram22
private theorem box11132_15_gram20_checked : box11132_15_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box11132_15_gram20_run box11132_15_gram20_left_eq box11132_15_gram20_right_eq box11132_15_gram21_checked box11132_15_gram22_checked

def box11132_15_gram4 : Tree 12 := .split 0 0x0 3 4 (50285607993744) box11132_15_gram5 box11132_15_gram20
private theorem box11132_15_gram4_checked : box11132_15_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_15_gram4_run box11132_15_gram4_left_eq box11132_15_gram4_right_eq box11132_15_gram5_checked box11132_15_gram20_checked

def box11132_15_gram2 : Tree 12 := .split 0 0x0 4 7 (-171636254431094) box11132_15_gram3 box11132_15_gram4
private theorem box11132_15_gram2_checked : box11132_15_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_15_gram2_run box11132_15_gram2_left_eq box11132_15_gram2_right_eq box11132_15_gram3_checked box11132_15_gram4_checked

private def box11132_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram1_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_15_gram27_run0 : Option (Grid 12) := box11132_15_gram27_run0Rows.map Grid.ofRows
private theorem box11132_15_gram27_run0_eq : (box11132_15_gram1_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_15_gram27_run0 := by decide +kernel

private theorem box11132_15_gram27_run : box11132_15_gram1_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_15_gram27_run0 :=
  box11132_15_gram27_run0_eq

def box11132_15_gram27 : Tree 12 := .close 1 0x7043
private theorem box11132_15_gram27_checked : box11132_15_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram27_run (by decide +kernel)

def box11132_15_gram1 : Tree 12 := .split 0 0x0 3 4 (70694844033886) box11132_15_gram2 box11132_15_gram27
private theorem box11132_15_gram1_checked : box11132_15_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_15_gram1_run box11132_15_gram1_left_eq box11132_15_gram1_right_eq box11132_15_gram2_checked box11132_15_gram27_checked

private def box11132_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram0_right.bind (run row11132Orientation.signs 1 0x5476))).map Grid.toRows)
private def box11132_15_gram28_run0 : Option (Grid 12) := box11132_15_gram28_run0Rows.map Grid.ofRows
private theorem box11132_15_gram28_run0_eq : (box11132_15_gram0_right.bind (run row11132Orientation.signs 1 0x5476)) = box11132_15_gram28_run0 := by decide +kernel

private theorem box11132_15_gram28_run : box11132_15_gram0_right.bind (run row11132Orientation.signs 1 0x5476) = box11132_15_gram28_run0 :=
  box11132_15_gram28_run0_eq

private def box11132_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram28_run0 0 0 3 4 (82336895192994) false).map Grid.toRows)
private def box11132_15_gram28_left : Option (Grid 12) := box11132_15_gram28_leftRows.map Grid.ofRows
private theorem box11132_15_gram28_left_eq : splitChild? row11132Orientation.signs box11132_15_gram28_run0 0 0 3 4 (82336895192994) false = box11132_15_gram28_left := by decide +kernel

private def box11132_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram28_run0 0 0 3 4 (82336895192994) true).map Grid.toRows)
private def box11132_15_gram28_right : Option (Grid 12) := box11132_15_gram28_rightRows.map Grid.ofRows
private theorem box11132_15_gram28_right_eq : splitChild? row11132Orientation.signs box11132_15_gram28_run0 0 0 3 4 (82336895192994) true = box11132_15_gram28_right := by decide +kernel

private theorem box11132_15_gram29_run : box11132_15_gram28_left.bind (run row11132Orientation.signs 0 0x0) = box11132_15_gram28_left :=
  run_from_zero row11132Orientation.signs 0 box11132_15_gram28_left

private def box11132_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram28_left 0 0 4 7 (-95511047994403) false).map Grid.toRows)
private def box11132_15_gram29_left : Option (Grid 12) := box11132_15_gram29_leftRows.map Grid.ofRows
private theorem box11132_15_gram29_left_eq : splitChild? row11132Orientation.signs box11132_15_gram28_left 0 0 4 7 (-95511047994403) false = box11132_15_gram29_left := by decide +kernel

private def box11132_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram28_left 0 0 4 7 (-95511047994403) true).map Grid.toRows)
private def box11132_15_gram29_right : Option (Grid 12) := box11132_15_gram29_rightRows.map Grid.ofRows
private theorem box11132_15_gram29_right_eq : splitChild? row11132Orientation.signs box11132_15_gram28_left 0 0 4 7 (-95511047994403) true = box11132_15_gram29_right := by decide +kernel

private theorem box11132_15_gram30_run : box11132_15_gram29_left.bind (run row11132Orientation.signs 0 0x0) = box11132_15_gram29_left :=
  run_from_zero row11132Orientation.signs 0 box11132_15_gram29_left

private def box11132_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram29_left 0 0 3 4 (56106633573298) false).map Grid.toRows)
private def box11132_15_gram30_left : Option (Grid 12) := box11132_15_gram30_leftRows.map Grid.ofRows
private theorem box11132_15_gram30_left_eq : splitChild? row11132Orientation.signs box11132_15_gram29_left 0 0 3 4 (56106633573298) false = box11132_15_gram30_left := by decide +kernel

private def box11132_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram29_left 0 0 3 4 (56106633573298) true).map Grid.toRows)
private def box11132_15_gram30_right : Option (Grid 12) := box11132_15_gram30_rightRows.map Grid.ofRows
private theorem box11132_15_gram30_right_eq : splitChild? row11132Orientation.signs box11132_15_gram29_left 0 0 3 4 (56106633573298) true = box11132_15_gram30_right := by decide +kernel

private def box11132_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram30_left.bind (run row11132Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11132_15_gram31_run0 : Option (Grid 12) := box11132_15_gram31_run0Rows.map Grid.ofRows
private theorem box11132_15_gram31_run0_eq : (box11132_15_gram30_left.bind (run row11132Orientation.signs 1 0x4031)) = box11132_15_gram31_run0 := by decide +kernel

private theorem box11132_15_gram31_run : box11132_15_gram30_left.bind (run row11132Orientation.signs 1 0x4031) = box11132_15_gram31_run0 :=
  box11132_15_gram31_run0_eq

private def box11132_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram31_run0 0 0 4 7 (-114542349603576) false).map Grid.toRows)
private def box11132_15_gram31_left : Option (Grid 12) := box11132_15_gram31_leftRows.map Grid.ofRows
private theorem box11132_15_gram31_left_eq : splitChild? row11132Orientation.signs box11132_15_gram31_run0 0 0 4 7 (-114542349603576) false = box11132_15_gram31_left := by decide +kernel

private def box11132_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram31_run0 0 0 4 7 (-114542349603576) true).map Grid.toRows)
private def box11132_15_gram31_right : Option (Grid 12) := box11132_15_gram31_rightRows.map Grid.ofRows
private theorem box11132_15_gram31_right_eq : splitChild? row11132Orientation.signs box11132_15_gram31_run0 0 0 4 7 (-114542349603576) true = box11132_15_gram31_right := by decide +kernel

private def box11132_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram31_left.bind (run row11132Orientation.signs 5 0xa964a6749374a2749764))).map Grid.toRows)
private def box11132_15_gram32_run0 : Option (Grid 12) := box11132_15_gram32_run0Rows.map Grid.ofRows
private theorem box11132_15_gram32_run0_eq : (box11132_15_gram31_left.bind (run row11132Orientation.signs 5 0xa964a6749374a2749764)) = box11132_15_gram32_run0 := by decide +kernel

private theorem box11132_15_gram32_run : box11132_15_gram31_left.bind (run row11132Orientation.signs 5 0xa964a6749374a2749764) = box11132_15_gram32_run0 :=
  box11132_15_gram32_run0_eq

private def box11132_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram32_run0 0 0 3 4 (42991502763450) false).map Grid.toRows)
private def box11132_15_gram32_left : Option (Grid 12) := box11132_15_gram32_leftRows.map Grid.ofRows
private theorem box11132_15_gram32_left_eq : splitChild? row11132Orientation.signs box11132_15_gram32_run0 0 0 3 4 (42991502763450) false = box11132_15_gram32_left := by decide +kernel

private def box11132_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram32_run0 0 0 3 4 (42991502763450) true).map Grid.toRows)
private def box11132_15_gram32_right : Option (Grid 12) := box11132_15_gram32_rightRows.map Grid.ofRows
private theorem box11132_15_gram32_right_eq : splitChild? row11132Orientation.signs box11132_15_gram32_run0 0 0 3 4 (42991502763450) true = box11132_15_gram32_right := by decide +kernel

private def box11132_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram32_left.bind (run row11132Orientation.signs 32 0x632032a863a782b585748274a364b2545473a26342638743a342603184b953a953a832a898a793a763a7a27682b532a4619472848574a3748274a364b2548743914384b998a763a75487a38782b5857493749364b254874384b998a763a75487a38787436341))).map Grid.toRows)
private def box11132_15_gram33_run0 : Option (Grid 12) := box11132_15_gram33_run0Rows.map Grid.ofRows
private theorem box11132_15_gram33_run0_eq : (box11132_15_gram32_left.bind (run row11132Orientation.signs 32 0x632032a863a782b585748274a364b2545473a26342638743a342603184b953a953a832a898a793a763a7a27682b532a4619472848574a3748274a364b2548743914384b998a763a75487a38782b5857493749364b254874384b998a763a75487a38787436341)) = box11132_15_gram33_run0 := by decide +kernel

private def box11132_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram33_run0.bind (run row11132Orientation.signs 19 0x632032a863a782b585748274a364b2545473a26342638743a342603184b953a953a832a898a7))).map Grid.toRows)
private def box11132_15_gram33_run32 : Option (Grid 12) := box11132_15_gram33_run32Rows.map Grid.ofRows
private theorem box11132_15_gram33_run32_eq : (box11132_15_gram33_run0.bind (run row11132Orientation.signs 19 0x632032a863a782b585748274a364b2545473a26342638743a342603184b953a953a832a898a7)) = box11132_15_gram33_run32 := by decide +kernel

private theorem box11132_15_gram33_run : box11132_15_gram32_left.bind (run row11132Orientation.signs 51 0x632032a863a782b585748274a364b2545473a26342638743a342603184b953a953a832a898a793a763a7a27682b532a4619472848574a3748274a364b2548743914384b998a763a75487a38782b5857493749364b254874384b998a763a75487a38787436341) = box11132_15_gram33_run32 :=
  run_from_eq row11132Orientation.signs 32 19 0x632032a863a782b585748274a364b2545473a26342638743a342603184b953a953a832a898a793a763a7a27682b532a4619472848574a3748274a364b2548743914384b998a763a75487a38782b5857493749364b254874384b998a763a75487a38787436341 box11132_15_gram33_run0_eq (box11132_15_gram33_run32_eq)

def box11132_15_gram33 : Tree 12 := .close 51 0x632032a863a782b585748274a364b2545473a26342638743a342603184b953a953a832a898a793a763a7a27682b532a4619472848574a3748274a364b2548743914384b998a763a75487a38782b5857493749364b254874384b998a763a75487a38787436341
private theorem box11132_15_gram33_checked : box11132_15_gram33.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box11132_15_gram33_run (by decide +kernel)

private def box11132_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram32_right.bind (run row11132Orientation.signs 32 0x43b993b8b398b3949364b480b49863848043b05284b950a898a786a785748743b243804350a284b9b498b39898a793a7a097a38493648743704384b998a770848743324084b998a7b3848743a04290414031))).map Grid.toRows)
private def box11132_15_gram34_run0 : Option (Grid 12) := box11132_15_gram34_run0Rows.map Grid.ofRows
private theorem box11132_15_gram34_run0_eq : (box11132_15_gram32_right.bind (run row11132Orientation.signs 32 0x43b993b8b398b3949364b480b49863848043b05284b950a898a786a785748743b243804350a284b9b498b39898a793a7a097a38493648743704384b998a770848743324084b998a7b3848743a04290414031)) = box11132_15_gram34_run0 := by decide +kernel

private def box11132_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram34_run0.bind (run row11132Orientation.signs 9 0x43b993b8b398b3949364b480b49863848043))).map Grid.toRows)
private def box11132_15_gram34_run32 : Option (Grid 12) := box11132_15_gram34_run32Rows.map Grid.ofRows
private theorem box11132_15_gram34_run32_eq : (box11132_15_gram34_run0.bind (run row11132Orientation.signs 9 0x43b993b8b398b3949364b480b49863848043)) = box11132_15_gram34_run32 := by decide +kernel

private theorem box11132_15_gram34_run : box11132_15_gram32_right.bind (run row11132Orientation.signs 41 0x43b993b8b398b3949364b480b49863848043b05284b950a898a786a785748743b243804350a284b9b498b39898a793a7a097a38493648743704384b998a770848743324084b998a7b3848743a04290414031) = box11132_15_gram34_run32 :=
  run_from_eq row11132Orientation.signs 32 9 0x43b993b8b398b3949364b480b49863848043b05284b950a898a786a785748743b243804350a284b9b498b39898a793a7a097a38493648743704384b998a770848743324084b998a7b3848743a04290414031 box11132_15_gram34_run0_eq (box11132_15_gram34_run32_eq)

def box11132_15_gram34 : Tree 12 := .close 41 0x43b993b8b398b3949364b480b49863848043b05284b950a898a786a785748743b243804350a284b9b498b39898a793a7a097a38493648743704384b998a770848743324084b998a7b3848743a04290414031
private theorem box11132_15_gram34_checked : box11132_15_gram34.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram34_run (by decide +kernel)

def box11132_15_gram32 : Tree 12 := .split 5 0xa964a6749374a2749764 3 4 (42991502763450) box11132_15_gram33 box11132_15_gram34
private theorem box11132_15_gram32_checked : box11132_15_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box11132_15_gram32_run box11132_15_gram32_left_eq box11132_15_gram32_right_eq box11132_15_gram33_checked box11132_15_gram34_checked

private def box11132_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram31_right.bind (run row11132Orientation.signs 16 0x327432644273327072a463747264704363a7a387427672a47084a67487548743))).map Grid.toRows)
private def box11132_15_gram35_run0 : Option (Grid 12) := box11132_15_gram35_run0Rows.map Grid.ofRows
private theorem box11132_15_gram35_run0_eq : (box11132_15_gram31_right.bind (run row11132Orientation.signs 16 0x327432644273327072a463747264704363a7a387427672a47084a67487548743)) = box11132_15_gram35_run0 := by decide +kernel

private theorem box11132_15_gram35_run : box11132_15_gram31_right.bind (run row11132Orientation.signs 16 0x327432644273327072a463747264704363a7a387427672a47084a67487548743) = box11132_15_gram35_run0 :=
  box11132_15_gram35_run0_eq

def box11132_15_gram35 : Tree 12 := .close 16 0x327432644273327072a463747264704363a7a387427672a47084a67487548743
private theorem box11132_15_gram35_checked : box11132_15_gram35.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram35_run (by decide +kernel)

def box11132_15_gram31 : Tree 12 := .split 1 0x4031 4 7 (-114542349603576) box11132_15_gram32 box11132_15_gram35
private theorem box11132_15_gram31_checked : box11132_15_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box11132_15_gram31_run box11132_15_gram31_left_eq box11132_15_gram31_right_eq box11132_15_gram32_checked box11132_15_gram35_checked

private def box11132_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram30_right.bind (run row11132Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11132_15_gram36_run0 : Option (Grid 12) := box11132_15_gram36_run0Rows.map Grid.ofRows
private theorem box11132_15_gram36_run0_eq : (box11132_15_gram30_right.bind (run row11132Orientation.signs 1 0x4031)) = box11132_15_gram36_run0 := by decide +kernel

private theorem box11132_15_gram36_run : box11132_15_gram30_right.bind (run row11132Orientation.signs 1 0x4031) = box11132_15_gram36_run0 :=
  box11132_15_gram36_run0_eq

private def box11132_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram36_run0 0 0 4 7 (-114542349603576) false).map Grid.toRows)
private def box11132_15_gram36_left : Option (Grid 12) := box11132_15_gram36_leftRows.map Grid.ofRows
private theorem box11132_15_gram36_left_eq : splitChild? row11132Orientation.signs box11132_15_gram36_run0 0 0 4 7 (-114542349603576) false = box11132_15_gram36_left := by decide +kernel

private def box11132_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram36_run0 0 0 4 7 (-114542349603576) true).map Grid.toRows)
private def box11132_15_gram36_right : Option (Grid 12) := box11132_15_gram36_rightRows.map Grid.ofRows
private theorem box11132_15_gram36_right_eq : splitChild? row11132Orientation.signs box11132_15_gram36_run0 0 0 4 7 (-114542349603576) true = box11132_15_gram36_right := by decide +kernel

private def box11132_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram36_left.bind (run row11132Orientation.signs 9 0x708484b998a7a296a96454a7a67497648743))).map Grid.toRows)
private def box11132_15_gram37_run0 : Option (Grid 12) := box11132_15_gram37_run0Rows.map Grid.ofRows
private theorem box11132_15_gram37_run0_eq : (box11132_15_gram36_left.bind (run row11132Orientation.signs 9 0x708484b998a7a296a96454a7a67497648743)) = box11132_15_gram37_run0 := by decide +kernel

private theorem box11132_15_gram37_run : box11132_15_gram36_left.bind (run row11132Orientation.signs 9 0x708484b998a7a296a96454a7a67497648743) = box11132_15_gram37_run0 :=
  box11132_15_gram37_run0_eq

private def box11132_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram37_run0 0 0 3 4 (69221764383146) false).map Grid.toRows)
private def box11132_15_gram37_left : Option (Grid 12) := box11132_15_gram37_leftRows.map Grid.ofRows
private theorem box11132_15_gram37_left_eq : splitChild? row11132Orientation.signs box11132_15_gram37_run0 0 0 3 4 (69221764383146) false = box11132_15_gram37_left := by decide +kernel

private def box11132_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram37_run0 0 0 3 4 (69221764383146) true).map Grid.toRows)
private def box11132_15_gram37_right : Option (Grid 12) := box11132_15_gram37_rightRows.map Grid.ofRows
private theorem box11132_15_gram37_right_eq : splitChild? row11132Orientation.signs box11132_15_gram37_run0 0 0 3 4 (69221764383146) true = box11132_15_gram37_right := by decide +kernel

private def box11132_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram37_left.bind (run row11132Orientation.signs 3 0x936440313240))).map Grid.toRows)
private def box11132_15_gram38_run0 : Option (Grid 12) := box11132_15_gram38_run0Rows.map Grid.ofRows
private theorem box11132_15_gram38_run0_eq : (box11132_15_gram37_left.bind (run row11132Orientation.signs 3 0x936440313240)) = box11132_15_gram38_run0 := by decide +kernel

private theorem box11132_15_gram38_run : box11132_15_gram37_left.bind (run row11132Orientation.signs 3 0x936440313240) = box11132_15_gram38_run0 :=
  box11132_15_gram38_run0_eq

private def box11132_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram38_run0 0 0 4 7 (-124058000408162) false).map Grid.toRows)
private def box11132_15_gram38_left : Option (Grid 12) := box11132_15_gram38_leftRows.map Grid.ofRows
private theorem box11132_15_gram38_left_eq : splitChild? row11132Orientation.signs box11132_15_gram38_run0 0 0 4 7 (-124058000408162) false = box11132_15_gram38_left := by decide +kernel

private def box11132_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram38_run0 0 0 4 7 (-124058000408162) true).map Grid.toRows)
private def box11132_15_gram38_right : Option (Grid 12) := box11132_15_gram38_rightRows.map Grid.ofRows
private theorem box11132_15_gram38_right_eq : splitChild? row11132Orientation.signs box11132_15_gram38_run0 0 0 4 7 (-124058000408162) true = box11132_15_gram38_right := by decide +kernel

private def box11132_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram38_left.bind (run row11132Orientation.signs 32 0xb18686b585a4b694b194b1848143b48265324280824084b953a8b49882b5a38498648643b2438043536284b9b498b39898a7938463848574a96486a765a7a674917497648743))).map Grid.toRows)
private def box11132_15_gram39_run0 : Option (Grid 12) := box11132_15_gram39_run0Rows.map Grid.ofRows
private theorem box11132_15_gram39_run0_eq : (box11132_15_gram38_left.bind (run row11132Orientation.signs 32 0xb18686b585a4b694b194b1848143b48265324280824084b953a8b49882b5a38498648643b2438043536284b9b498b39898a7938463848574a96486a765a7a674917497648743)) = box11132_15_gram39_run0 := by decide +kernel

private def box11132_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram39_run0.bind (run row11132Orientation.signs 3 0xb18686b585a4))).map Grid.toRows)
private def box11132_15_gram39_run32 : Option (Grid 12) := box11132_15_gram39_run32Rows.map Grid.ofRows
private theorem box11132_15_gram39_run32_eq : (box11132_15_gram39_run0.bind (run row11132Orientation.signs 3 0xb18686b585a4)) = box11132_15_gram39_run32 := by decide +kernel

private theorem box11132_15_gram39_run : box11132_15_gram38_left.bind (run row11132Orientation.signs 35 0xb18686b585a4b694b194b1848143b48265324280824084b953a8b49882b5a38498648643b2438043536284b9b498b39898a7938463848574a96486a765a7a674917497648743) = box11132_15_gram39_run32 :=
  run_from_eq row11132Orientation.signs 32 3 0xb18686b585a4b694b194b1848143b48265324280824084b953a8b49882b5a38498648643b2438043536284b9b498b39898a7938463848574a96486a765a7a674917497648743 box11132_15_gram39_run0_eq (box11132_15_gram39_run32_eq)

def box11132_15_gram39 : Tree 12 := .close 35 0xb18686b585a4b694b194b1848143b48265324280824084b953a8b49882b5a38498648643b2438043536284b9b498b39898a7938463848574a96486a765a7a674917497648743
private theorem box11132_15_gram39_checked : box11132_15_gram39.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box11132_15_gram39_run (by decide +kernel)

private def box11132_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram38_right.bind (run row11132Orientation.signs 8 0x84b998a7a964874384b998a7a6749764))).map Grid.toRows)
private def box11132_15_gram40_run0 : Option (Grid 12) := box11132_15_gram40_run0Rows.map Grid.ofRows
private theorem box11132_15_gram40_run0_eq : (box11132_15_gram38_right.bind (run row11132Orientation.signs 8 0x84b998a7a964874384b998a7a6749764)) = box11132_15_gram40_run0 := by decide +kernel

private theorem box11132_15_gram40_run : box11132_15_gram38_right.bind (run row11132Orientation.signs 8 0x84b998a7a964874384b998a7a6749764) = box11132_15_gram40_run0 :=
  box11132_15_gram40_run0_eq

def box11132_15_gram40 : Tree 12 := .close 8 0x84b998a7a964874384b998a7a6749764
private theorem box11132_15_gram40_checked : box11132_15_gram40.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram40_run (by decide +kernel)

def box11132_15_gram38 : Tree 12 := .split 3 0x936440313240 4 7 (-124058000408162) box11132_15_gram39 box11132_15_gram40
private theorem box11132_15_gram38_checked : box11132_15_gram38.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box11132_15_gram38_run box11132_15_gram38_left_eq box11132_15_gram38_right_eq box11132_15_gram39_checked box11132_15_gram40_checked

private def box11132_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram37_right.bind (run row11132Orientation.signs 24 0xa097b24350a29062b498b398a0976084986492439043324084b998a786a7b38493849364708387438643804390414031))).map Grid.toRows)
private def box11132_15_gram41_run0 : Option (Grid 12) := box11132_15_gram41_run0Rows.map Grid.ofRows
private theorem box11132_15_gram41_run0_eq : (box11132_15_gram37_right.bind (run row11132Orientation.signs 24 0xa097b24350a29062b498b398a0976084986492439043324084b998a786a7b38493849364708387438643804390414031)) = box11132_15_gram41_run0 := by decide +kernel

private theorem box11132_15_gram41_run : box11132_15_gram37_right.bind (run row11132Orientation.signs 24 0xa097b24350a29062b498b398a0976084986492439043324084b998a786a7b38493849364708387438643804390414031) = box11132_15_gram41_run0 :=
  box11132_15_gram41_run0_eq

private def box11132_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram41_run0 0 0 4 7 (-124058000408162) false).map Grid.toRows)
private def box11132_15_gram41_left : Option (Grid 12) := box11132_15_gram41_leftRows.map Grid.ofRows
private theorem box11132_15_gram41_left_eq : splitChild? row11132Orientation.signs box11132_15_gram41_run0 0 0 4 7 (-124058000408162) false = box11132_15_gram41_left := by decide +kernel

private def box11132_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram41_run0 0 0 4 7 (-124058000408162) true).map Grid.toRows)
private def box11132_15_gram41_right : Option (Grid 12) := box11132_15_gram41_rightRows.map Grid.ofRows
private theorem box11132_15_gram41_right_eq : splitChild? row11132Orientation.signs box11132_15_gram41_run0 0 0 4 7 (-124058000408162) true = box11132_15_gram41_right := by decide +kernel

private def box11132_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram41_left.bind (run row11132Orientation.signs 8 0x84b9986484b998a786a7a67497648743))).map Grid.toRows)
private def box11132_15_gram42_run0 : Option (Grid 12) := box11132_15_gram42_run0Rows.map Grid.ofRows
private theorem box11132_15_gram42_run0_eq : (box11132_15_gram41_left.bind (run row11132Orientation.signs 8 0x84b9986484b998a786a7a67497648743)) = box11132_15_gram42_run0 := by decide +kernel

private theorem box11132_15_gram42_run : box11132_15_gram41_left.bind (run row11132Orientation.signs 8 0x84b9986484b998a786a7a67497648743) = box11132_15_gram42_run0 :=
  box11132_15_gram42_run0_eq

def box11132_15_gram42 : Tree 12 := .close 8 0x84b9986484b998a786a7a67497648743
private theorem box11132_15_gram42_checked : box11132_15_gram42.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box11132_15_gram42_run (by decide +kernel)

private def box11132_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram41_right.bind (run row11132Orientation.signs 32 0xb486b47686b4b694b784b684b482b490b240824084b9b09898a7b497427682b58574a964b783b243b0438043b0629062b05284b9b498b39898a786a754a792a672a6547660a45084a674857490749764))).map Grid.toRows)
private def box11132_15_gram43_run0 : Option (Grid 12) := box11132_15_gram43_run0Rows.map Grid.ofRows
private theorem box11132_15_gram43_run0_eq : (box11132_15_gram41_right.bind (run row11132Orientation.signs 32 0xb486b47686b4b694b784b684b482b490b240824084b9b09898a7b497427682b58574a964b783b243b0438043b0629062b05284b9b498b39898a786a754a792a672a6547660a45084a674857490749764)) = box11132_15_gram43_run0 := by decide +kernel

private def box11132_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram43_run0.bind (run row11132Orientation.signs 8 0xb486b47686b4b694b784b684b482b490))).map Grid.toRows)
private def box11132_15_gram43_run32 : Option (Grid 12) := box11132_15_gram43_run32Rows.map Grid.ofRows
private theorem box11132_15_gram43_run32_eq : (box11132_15_gram43_run0.bind (run row11132Orientation.signs 8 0xb486b47686b4b694b784b684b482b490)) = box11132_15_gram43_run32 := by decide +kernel

private theorem box11132_15_gram43_run : box11132_15_gram41_right.bind (run row11132Orientation.signs 40 0xb486b47686b4b694b784b684b482b490b240824084b9b09898a7b497427682b58574a964b783b243b0438043b0629062b05284b9b498b39898a786a754a792a672a6547660a45084a674857490749764) = box11132_15_gram43_run32 :=
  run_from_eq row11132Orientation.signs 32 8 0xb486b47686b4b694b784b684b482b490b240824084b9b09898a7b497427682b58574a964b783b243b0438043b0629062b05284b9b498b39898a786a754a792a672a6547660a45084a674857490749764 box11132_15_gram43_run0_eq (box11132_15_gram43_run32_eq)

def box11132_15_gram43 : Tree 12 := .close 40 0xb486b47686b4b694b784b684b482b490b240824084b9b09898a7b497427682b58574a964b783b243b0438043b0629062b05284b9b498b39898a786a754a792a672a6547660a45084a674857490749764
private theorem box11132_15_gram43_checked : box11132_15_gram43.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram43_run (by decide +kernel)

def box11132_15_gram41 : Tree 12 := .split 24 0xa097b24350a29062b498b398a0976084986492439043324084b998a786a7b38493849364708387438643804390414031 4 7 (-124058000408162) box11132_15_gram42 box11132_15_gram43
private theorem box11132_15_gram41_checked : box11132_15_gram41.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box11132_15_gram41_run box11132_15_gram41_left_eq box11132_15_gram41_right_eq box11132_15_gram42_checked box11132_15_gram43_checked

def box11132_15_gram37 : Tree 12 := .split 9 0x708484b998a7a296a96454a7a67497648743 3 4 (69221764383146) box11132_15_gram38 box11132_15_gram41
private theorem box11132_15_gram37_checked : box11132_15_gram37.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box11132_15_gram37_run box11132_15_gram37_left_eq box11132_15_gram37_right_eq box11132_15_gram38_checked box11132_15_gram41_checked

private def box11132_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram36_right.bind (run row11132Orientation.signs 24 0x82b572a460a48574927482738742a0423240427682b572a485747264b254427672a454a75476a276427672a4a6749764))).map Grid.toRows)
private def box11132_15_gram44_run0 : Option (Grid 12) := box11132_15_gram44_run0Rows.map Grid.ofRows
private theorem box11132_15_gram44_run0_eq : (box11132_15_gram36_right.bind (run row11132Orientation.signs 24 0x82b572a460a48574927482738742a0423240427682b572a485747264b254427672a454a75476a276427672a4a6749764)) = box11132_15_gram44_run0 := by decide +kernel

private theorem box11132_15_gram44_run : box11132_15_gram36_right.bind (run row11132Orientation.signs 24 0x82b572a460a48574927482738742a0423240427682b572a485747264b254427672a454a75476a276427672a4a6749764) = box11132_15_gram44_run0 :=
  box11132_15_gram44_run0_eq

private def box11132_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram44_run0 0 0 3 4 (69221764383146) false).map Grid.toRows)
private def box11132_15_gram44_left : Option (Grid 12) := box11132_15_gram44_leftRows.map Grid.ofRows
private theorem box11132_15_gram44_left_eq : splitChild? row11132Orientation.signs box11132_15_gram44_run0 0 0 3 4 (69221764383146) false = box11132_15_gram44_left := by decide +kernel

private def box11132_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram44_run0 0 0 3 4 (69221764383146) true).map Grid.toRows)
private def box11132_15_gram44_right : Option (Grid 12) := box11132_15_gram44_rightRows.map Grid.ofRows
private theorem box11132_15_gram44_right_eq : splitChild? row11132Orientation.signs box11132_15_gram44_run0 0 0 3 4 (69221764383146) true = box11132_15_gram44_right := by decide +kernel

private def box11132_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram44_left.bind (run row11132Orientation.signs 7 0x7143437174307130704370424031))).map Grid.toRows)
private def box11132_15_gram45_run0 : Option (Grid 12) := box11132_15_gram45_run0Rows.map Grid.ofRows
private theorem box11132_15_gram45_run0_eq : (box11132_15_gram44_left.bind (run row11132Orientation.signs 7 0x7143437174307130704370424031)) = box11132_15_gram45_run0 := by decide +kernel

private theorem box11132_15_gram45_run : box11132_15_gram44_left.bind (run row11132Orientation.signs 7 0x7143437174307130704370424031) = box11132_15_gram45_run0 :=
  box11132_15_gram45_run0_eq

def box11132_15_gram45 : Tree 12 := .close 7 0x7143437174307130704370424031
private theorem box11132_15_gram45_checked : box11132_15_gram45.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box11132_15_gram45_run (by decide +kernel)

private def box11132_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram44_right.bind (run row11132Orientation.signs 29 0x84b998a78732b4808240324082b572a4b05284a0854050a850a2a042a097a276427672a4b2547043427690747083804390627042873240313240))).map Grid.toRows)
private def box11132_15_gram46_run0 : Option (Grid 12) := box11132_15_gram46_run0Rows.map Grid.ofRows
private theorem box11132_15_gram46_run0_eq : (box11132_15_gram44_right.bind (run row11132Orientation.signs 29 0x84b998a78732b4808240324082b572a4b05284a0854050a850a2a042a097a276427672a4b2547043427690747083804390627042873240313240)) = box11132_15_gram46_run0 := by decide +kernel

private theorem box11132_15_gram46_run : box11132_15_gram44_right.bind (run row11132Orientation.signs 29 0x84b998a78732b4808240324082b572a4b05284a0854050a850a2a042a097a276427672a4b2547043427690747083804390627042873240313240) = box11132_15_gram46_run0 :=
  box11132_15_gram46_run0_eq

def box11132_15_gram46 : Tree 12 := .close 29 0x84b998a78732b4808240324082b572a4b05284a0854050a850a2a042a097a276427672a4b2547043427690747083804390627042873240313240
private theorem box11132_15_gram46_checked : box11132_15_gram46.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram46_run (by decide +kernel)

def box11132_15_gram44 : Tree 12 := .split 24 0x82b572a460a48574927482738742a0423240427682b572a485747264b254427672a454a75476a276427672a4a6749764 3 4 (69221764383146) box11132_15_gram45 box11132_15_gram46
private theorem box11132_15_gram44_checked : box11132_15_gram44.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box11132_15_gram44_run box11132_15_gram44_left_eq box11132_15_gram44_right_eq box11132_15_gram45_checked box11132_15_gram46_checked

def box11132_15_gram36 : Tree 12 := .split 1 0x4031 4 7 (-114542349603576) box11132_15_gram37 box11132_15_gram44
private theorem box11132_15_gram36_checked : box11132_15_gram36.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box11132_15_gram36_run box11132_15_gram36_left_eq box11132_15_gram36_right_eq box11132_15_gram37_checked box11132_15_gram44_checked

def box11132_15_gram30 : Tree 12 := .split 0 0x0 3 4 (56106633573298) box11132_15_gram31 box11132_15_gram36
private theorem box11132_15_gram30_checked : box11132_15_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box11132_15_gram30_run box11132_15_gram30_left_eq box11132_15_gram30_right_eq box11132_15_gram31_checked box11132_15_gram36_checked

private def box11132_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram29_right.bind (run row11132Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11132_15_gram47_run0 : Option (Grid 12) := box11132_15_gram47_run0Rows.map Grid.ofRows
private theorem box11132_15_gram47_run0_eq : (box11132_15_gram29_right.bind (run row11132Orientation.signs 2 0xa065a674)) = box11132_15_gram47_run0 := by decide +kernel

private theorem box11132_15_gram47_run : box11132_15_gram29_right.bind (run row11132Orientation.signs 2 0xa065a674) = box11132_15_gram47_run0 :=
  box11132_15_gram47_run0_eq

def box11132_15_gram47 : Tree 12 := .close 2 0xa065a674
private theorem box11132_15_gram47_checked : box11132_15_gram47.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram47_run (by decide +kernel)

def box11132_15_gram29 : Tree 12 := .split 0 0x0 4 7 (-95511047994403) box11132_15_gram30 box11132_15_gram47
private theorem box11132_15_gram29_checked : box11132_15_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box11132_15_gram29_run box11132_15_gram29_left_eq box11132_15_gram29_right_eq box11132_15_gram30_checked box11132_15_gram47_checked

private def box11132_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram28_right.bind (run row11132Orientation.signs 7 0x70844031431087a3a34284314031))).map Grid.toRows)
private def box11132_15_gram48_run0 : Option (Grid 12) := box11132_15_gram48_run0Rows.map Grid.ofRows
private theorem box11132_15_gram48_run0_eq : (box11132_15_gram28_right.bind (run row11132Orientation.signs 7 0x70844031431087a3a34284314031)) = box11132_15_gram48_run0 := by decide +kernel

private theorem box11132_15_gram48_run : box11132_15_gram28_right.bind (run row11132Orientation.signs 7 0x70844031431087a3a34284314031) = box11132_15_gram48_run0 :=
  box11132_15_gram48_run0_eq

private def box11132_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram48_run0 0 0 4 7 (-96083938024116) false).map Grid.toRows)
private def box11132_15_gram48_left : Option (Grid 12) := box11132_15_gram48_leftRows.map Grid.ofRows
private theorem box11132_15_gram48_left_eq : splitChild? row11132Orientation.signs box11132_15_gram48_run0 0 0 4 7 (-96083938024116) false = box11132_15_gram48_left := by decide +kernel

private def box11132_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram48_run0 0 0 4 7 (-96083938024116) true).map Grid.toRows)
private def box11132_15_gram48_right : Option (Grid 12) := box11132_15_gram48_rightRows.map Grid.ofRows
private theorem box11132_15_gram48_right_eq : splitChild? row11132Orientation.signs box11132_15_gram48_run0 0 0 4 7 (-96083938024116) true = box11132_15_gram48_right := by decide +kernel

private def box11132_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram48_left.bind (run row11132Orientation.signs 6 0x431040314310874340314310))).map Grid.toRows)
private def box11132_15_gram49_run0 : Option (Grid 12) := box11132_15_gram49_run0Rows.map Grid.ofRows
private theorem box11132_15_gram49_run0_eq : (box11132_15_gram48_left.bind (run row11132Orientation.signs 6 0x431040314310874340314310)) = box11132_15_gram49_run0 := by decide +kernel

private theorem box11132_15_gram49_run : box11132_15_gram48_left.bind (run row11132Orientation.signs 6 0x431040314310874340314310) = box11132_15_gram49_run0 :=
  box11132_15_gram49_run0_eq

private def box11132_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram49_run0 0 0 4 7 (-114828794618432) false).map Grid.toRows)
private def box11132_15_gram49_left : Option (Grid 12) := box11132_15_gram49_leftRows.map Grid.ofRows
private theorem box11132_15_gram49_left_eq : splitChild? row11132Orientation.signs box11132_15_gram49_run0 0 0 4 7 (-114828794618432) false = box11132_15_gram49_left := by decide +kernel

private def box11132_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram49_run0 0 0 4 7 (-114828794618432) true).map Grid.toRows)
private def box11132_15_gram49_right : Option (Grid 12) := box11132_15_gram49_rightRows.map Grid.ofRows
private theorem box11132_15_gram49_right_eq : splitChild? row11132Orientation.signs box11132_15_gram49_run0 0 0 4 7 (-114828794618432) true = box11132_15_gram49_right := by decide +kernel

private def box11132_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram49_left.bind (run row11132Orientation.signs 11 0x84b9986484b9986484b998a7a96486a7a67497648743))).map Grid.toRows)
private def box11132_15_gram50_run0 : Option (Grid 12) := box11132_15_gram50_run0Rows.map Grid.ofRows
private theorem box11132_15_gram50_run0_eq : (box11132_15_gram49_left.bind (run row11132Orientation.signs 11 0x84b9986484b9986484b998a7a96486a7a67497648743)) = box11132_15_gram50_run0 := by decide +kernel

private theorem box11132_15_gram50_run : box11132_15_gram49_left.bind (run row11132Orientation.signs 11 0x84b9986484b9986484b998a7a96486a7a67497648743) = box11132_15_gram50_run0 :=
  box11132_15_gram50_run0_eq

def box11132_15_gram50 : Tree 12 := .close 11 0x84b9986484b9986484b998a7a96486a7a67497648743
private theorem box11132_15_gram50_checked : box11132_15_gram50.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box11132_15_gram50_run (by decide +kernel)

private def box11132_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram49_right.bind (run row11132Orientation.signs 19 0x427672a4427672a49274427672a498a7427672a463846084a96486a754a7427672a4a6749764))).map Grid.toRows)
private def box11132_15_gram51_run0 : Option (Grid 12) := box11132_15_gram51_run0Rows.map Grid.ofRows
private theorem box11132_15_gram51_run0_eq : (box11132_15_gram49_right.bind (run row11132Orientation.signs 19 0x427672a4427672a49274427672a498a7427672a463846084a96486a754a7427672a4a6749764)) = box11132_15_gram51_run0 := by decide +kernel

private theorem box11132_15_gram51_run : box11132_15_gram49_right.bind (run row11132Orientation.signs 19 0x427672a4427672a49274427672a498a7427672a463846084a96486a754a7427672a4a6749764) = box11132_15_gram51_run0 :=
  box11132_15_gram51_run0_eq

private def box11132_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram51_run0 0 0 3 4 (99969047948485) false).map Grid.toRows)
private def box11132_15_gram51_left : Option (Grid 12) := box11132_15_gram51_leftRows.map Grid.ofRows
private theorem box11132_15_gram51_left_eq : splitChild? row11132Orientation.signs box11132_15_gram51_run0 0 0 3 4 (99969047948485) false = box11132_15_gram51_left := by decide +kernel

private def box11132_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_15_gram51_run0 0 0 3 4 (99969047948485) true).map Grid.toRows)
private def box11132_15_gram51_right : Option (Grid 12) := box11132_15_gram51_rightRows.map Grid.ofRows
private theorem box11132_15_gram51_right_eq : splitChild? row11132Orientation.signs box11132_15_gram51_run0 0 0 3 4 (99969047948485) true = box11132_15_gram51_right := by decide +kernel

private def box11132_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram51_left.bind (run row11132Orientation.signs 32 0x84b9b48084b9b052b480b283b052324050a882b5b384b254a042b480427672a4b052854050a8b398427672a48574b25454a250a2a04298408240a097427682b572a4857490749364a264708380439362906240313240))).map Grid.toRows)
private def box11132_15_gram52_run0 : Option (Grid 12) := box11132_15_gram52_run0Rows.map Grid.ofRows
private theorem box11132_15_gram52_run0_eq : (box11132_15_gram51_left.bind (run row11132Orientation.signs 32 0x84b9b48084b9b052b480b283b052324050a882b5b384b254a042b480427672a4b052854050a8b398427672a48574b25454a250a2a04298408240a097427682b572a4857490749364a264708380439362906240313240)) = box11132_15_gram52_run0 := by decide +kernel

private def box11132_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram52_run0.bind (run row11132Orientation.signs 11 0x84b9b48084b9b052b480b283b052324050a882b5b384))).map Grid.toRows)
private def box11132_15_gram52_run32 : Option (Grid 12) := box11132_15_gram52_run32Rows.map Grid.ofRows
private theorem box11132_15_gram52_run32_eq : (box11132_15_gram52_run0.bind (run row11132Orientation.signs 11 0x84b9b48084b9b052b480b283b052324050a882b5b384)) = box11132_15_gram52_run32 := by decide +kernel

private theorem box11132_15_gram52_run : box11132_15_gram51_left.bind (run row11132Orientation.signs 43 0x84b9b48084b9b052b480b283b052324050a882b5b384b254a042b480427672a4b052854050a8b398427672a48574b25454a250a2a04298408240a097427682b572a4857490749364a264708380439362906240313240) = box11132_15_gram52_run32 :=
  run_from_eq row11132Orientation.signs 32 11 0x84b9b48084b9b052b480b283b052324050a882b5b384b254a042b480427672a4b052854050a8b398427672a48574b25454a250a2a04298408240a097427682b572a4857490749364a264708380439362906240313240 box11132_15_gram52_run0_eq (box11132_15_gram52_run32_eq)

def box11132_15_gram52 : Tree 12 := .close 43 0x84b9b48084b9b052b480b283b052324050a882b5b384b254a042b480427672a4b052854050a8b398427672a48574b25454a250a2a04298408240a097427682b572a4857490749364a264708380439362906240313240
private theorem box11132_15_gram52_checked : box11132_15_gram52.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box11132_15_gram52_run (by decide +kernel)

private def box11132_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram51_right.bind (run row11132Orientation.signs 32 0x805454a354a250a253824031a24082403240431085b995b853a7a097a38795a685a6427682b585a465a4a67486749074986497647483708387438643824380439062a34284314031))).map Grid.toRows)
private def box11132_15_gram53_run0 : Option (Grid 12) := box11132_15_gram53_run0Rows.map Grid.ofRows
private theorem box11132_15_gram53_run0_eq : (box11132_15_gram51_right.bind (run row11132Orientation.signs 32 0x805454a354a250a253824031a24082403240431085b995b853a7a097a38795a685a6427682b585a465a4a67486749074986497647483708387438643824380439062a34284314031)) = box11132_15_gram53_run0 := by decide +kernel

private def box11132_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram53_run0.bind (run row11132Orientation.signs 4 0x805454a354a250a2))).map Grid.toRows)
private def box11132_15_gram53_run32 : Option (Grid 12) := box11132_15_gram53_run32Rows.map Grid.ofRows
private theorem box11132_15_gram53_run32_eq : (box11132_15_gram53_run0.bind (run row11132Orientation.signs 4 0x805454a354a250a2)) = box11132_15_gram53_run32 := by decide +kernel

private theorem box11132_15_gram53_run : box11132_15_gram51_right.bind (run row11132Orientation.signs 36 0x805454a354a250a253824031a24082403240431085b995b853a7a097a38795a685a6427682b585a465a4a67486749074986497647483708387438643824380439062a34284314031) = box11132_15_gram53_run32 :=
  run_from_eq row11132Orientation.signs 32 4 0x805454a354a250a253824031a24082403240431085b995b853a7a097a38795a685a6427682b585a465a4a67486749074986497647483708387438643824380439062a34284314031 box11132_15_gram53_run0_eq (box11132_15_gram53_run32_eq)

def box11132_15_gram53 : Tree 12 := .close 36 0x805454a354a250a253824031a24082403240431085b995b853a7a097a38795a685a6427682b585a465a4a67486749074986497647483708387438643824380439062a34284314031
private theorem box11132_15_gram53_checked : box11132_15_gram53.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram53_run (by decide +kernel)

def box11132_15_gram51 : Tree 12 := .split 19 0x427672a4427672a49274427672a498a7427672a463846084a96486a754a7427672a4a6749764 3 4 (99969047948485) box11132_15_gram52 box11132_15_gram53
private theorem box11132_15_gram51_checked : box11132_15_gram51.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box11132_15_gram51_run box11132_15_gram51_left_eq box11132_15_gram51_right_eq box11132_15_gram52_checked box11132_15_gram53_checked

def box11132_15_gram49 : Tree 12 := .split 6 0x431040314310874340314310 4 7 (-114828794618432) box11132_15_gram50 box11132_15_gram51
private theorem box11132_15_gram49_checked : box11132_15_gram49.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box11132_15_gram49_run box11132_15_gram49_left_eq box11132_15_gram49_right_eq box11132_15_gram50_checked box11132_15_gram51_checked

private def box11132_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_15_gram48_right.bind (run row11132Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11132_15_gram54_run0 : Option (Grid 12) := box11132_15_gram54_run0Rows.map Grid.ofRows
private theorem box11132_15_gram54_run0_eq : (box11132_15_gram48_right.bind (run row11132Orientation.signs 2 0xa065a674)) = box11132_15_gram54_run0 := by decide +kernel

private theorem box11132_15_gram54_run : box11132_15_gram48_right.bind (run row11132Orientation.signs 2 0xa065a674) = box11132_15_gram54_run0 :=
  box11132_15_gram54_run0_eq

def box11132_15_gram54 : Tree 12 := .close 2 0xa065a674
private theorem box11132_15_gram54_checked : box11132_15_gram54.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box11132_15_gram54_run (by decide +kernel)

def box11132_15_gram48 : Tree 12 := .split 7 0x70844031431087a3a34284314031 4 7 (-96083938024116) box11132_15_gram49 box11132_15_gram54
private theorem box11132_15_gram48_checked : box11132_15_gram48.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box11132_15_gram48_run box11132_15_gram48_left_eq box11132_15_gram48_right_eq box11132_15_gram49_checked box11132_15_gram54_checked

def box11132_15_gram28 : Tree 12 := .split 1 0x5476 3 4 (82336895192994) box11132_15_gram29 box11132_15_gram48
private theorem box11132_15_gram28_checked : box11132_15_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_15_gram28_run box11132_15_gram28_left_eq box11132_15_gram28_right_eq box11132_15_gram29_checked box11132_15_gram48_checked

def box11132_15_gram0 : Tree 12 := .split 2 0xb384a342 4 7 (-133573651212748) box11132_15_gram1 box11132_15_gram28
private theorem box11132_15_gram0_checked : box11132_15_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_15_start = true :=
  Tree.checkToFrom_split_eq box11132_15_gram0_run box11132_15_gram0_left_eq box11132_15_gram0_right_eq box11132_15_gram1_checked box11132_15_gram28_checked

def box11132_15 : CoherenceTree 12 := .box box11132_15_gram0

theorem box11132_15_checked : box11132_15.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11132_15_gram0)
    box11132_15_start_eq box11132_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
