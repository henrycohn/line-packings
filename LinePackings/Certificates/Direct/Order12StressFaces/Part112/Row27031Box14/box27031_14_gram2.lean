module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.Bounds

/-! # Gram checks for row 27031 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram1_left.bind (run row27031Orientation.signs 2 0x50a1a130))).map Grid.toRows)
private def box27031_14_gram2_run0 : Option (Grid 12) := box27031_14_gram2_run0Rows.map Grid.ofRows
private theorem box27031_14_gram2_run0_eq : (box27031_14_gram1_left.bind (run row27031Orientation.signs 2 0x50a1a130)) = box27031_14_gram2_run0 := by decide +kernel

private theorem box27031_14_gram2_run : box27031_14_gram1_left.bind (run row27031Orientation.signs 2 0x50a1a130) = box27031_14_gram2_run0 :=
  box27031_14_gram2_run0_eq

private def box27031_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram2_run0 0 0 0 7 (119053892000608) false).map Grid.toRows)
private def box27031_14_gram2_left : Option (Grid 12) := box27031_14_gram2_leftRows.map Grid.ofRows
private theorem box27031_14_gram2_left_eq : splitChild? row27031Orientation.signs box27031_14_gram2_run0 0 0 0 7 (119053892000608) false = box27031_14_gram2_left := by decide +kernel

private def box27031_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram2_run0 0 0 0 7 (119053892000608) true).map Grid.toRows)
private def box27031_14_gram2_right : Option (Grid 12) := box27031_14_gram2_rightRows.map Grid.ofRows
private theorem box27031_14_gram2_right_eq : splitChild? row27031Orientation.signs box27031_14_gram2_run0 0 0 0 7 (119053892000608) true = box27031_14_gram2_right := by decide +kernel

private theorem box27031_14_gram3_run : box27031_14_gram2_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram2_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram2_left

private def box27031_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram2_left 0 0 4 7 (-119053892000608) false).map Grid.toRows)
private def box27031_14_gram3_left : Option (Grid 12) := box27031_14_gram3_leftRows.map Grid.ofRows
private theorem box27031_14_gram3_left_eq : splitChild? row27031Orientation.signs box27031_14_gram2_left 0 0 4 7 (-119053892000608) false = box27031_14_gram3_left := by decide +kernel

private def box27031_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram2_left 0 0 4 7 (-119053892000608) true).map Grid.toRows)
private def box27031_14_gram3_right : Option (Grid 12) := box27031_14_gram3_rightRows.map Grid.ofRows
private theorem box27031_14_gram3_right_eq : splitChild? row27031Orientation.signs box27031_14_gram2_left 0 0 4 7 (-119053892000608) true = box27031_14_gram3_right := by decide +kernel

private def box27031_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram3_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_14_gram4_run0 : Option (Grid 12) := box27031_14_gram4_run0Rows.map Grid.ofRows
private theorem box27031_14_gram4_run0_eq : (box27031_14_gram3_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_14_gram4_run0 := by decide +kernel

private theorem box27031_14_gram4_run : box27031_14_gram3_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_14_gram4_run0 :=
  box27031_14_gram4_run0_eq

private def box27031_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram4_run0 0 0 0 10 (-162868793736397) false).map Grid.toRows)
private def box27031_14_gram4_left : Option (Grid 12) := box27031_14_gram4_leftRows.map Grid.ofRows
private theorem box27031_14_gram4_left_eq : splitChild? row27031Orientation.signs box27031_14_gram4_run0 0 0 0 10 (-162868793736397) false = box27031_14_gram4_left := by decide +kernel

private def box27031_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram4_run0 0 0 0 10 (-162868793736397) true).map Grid.toRows)
private def box27031_14_gram4_right : Option (Grid 12) := box27031_14_gram4_rightRows.map Grid.ofRows
private theorem box27031_14_gram4_right_eq : splitChild? row27031Orientation.signs box27031_14_gram4_run0 0 0 0 10 (-162868793736397) true = box27031_14_gram4_right := by decide +kernel

private def box27031_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram4_left.bind (run row27031Orientation.signs 7 0x10a5504154315320504154a0a410))).map Grid.toRows)
private def box27031_14_gram5_run0 : Option (Grid 12) := box27031_14_gram5_run0Rows.map Grid.ofRows
private theorem box27031_14_gram5_run0_eq : (box27031_14_gram4_left.bind (run row27031Orientation.signs 7 0x10a5504154315320504154a0a410)) = box27031_14_gram5_run0 := by decide +kernel

private theorem box27031_14_gram5_run : box27031_14_gram4_left.bind (run row27031Orientation.signs 7 0x10a5504154315320504154a0a410) = box27031_14_gram5_run0 :=
  box27031_14_gram5_run0_eq

def box27031_14_gram5 : Tree 12 := .close 7 0x10a5504154315320504154a0a410
private theorem box27031_14_gram5_checked : box27031_14_gram5.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram5_run (by decide +kernel)

private theorem box27031_14_gram6_run : box27031_14_gram4_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram4_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram4_right

private def box27031_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram4_right 0 0 0 7 (73916127129659) false).map Grid.toRows)
private def box27031_14_gram6_left : Option (Grid 12) := box27031_14_gram6_leftRows.map Grid.ofRows
private theorem box27031_14_gram6_left_eq : splitChild? row27031Orientation.signs box27031_14_gram4_right 0 0 0 7 (73916127129659) false = box27031_14_gram6_left := by decide +kernel

private def box27031_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram4_right 0 0 0 7 (73916127129659) true).map Grid.toRows)
private def box27031_14_gram6_right : Option (Grid 12) := box27031_14_gram6_rightRows.map Grid.ofRows
private theorem box27031_14_gram6_right_eq : splitChild? row27031Orientation.signs box27031_14_gram4_right 0 0 0 7 (73916127129659) true = box27031_14_gram6_right := by decide +kernel

private theorem box27031_14_gram7_run : box27031_14_gram6_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram6_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram6_left

private def box27031_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram6_left 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box27031_14_gram7_left : Option (Grid 12) := box27031_14_gram7_leftRows.map Grid.ofRows
private theorem box27031_14_gram7_left_eq : splitChild? row27031Orientation.signs box27031_14_gram6_left 0 0 4 7 (-164191656871557) false = box27031_14_gram7_left := by decide +kernel

private def box27031_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram6_left 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box27031_14_gram7_right : Option (Grid 12) := box27031_14_gram7_rightRows.map Grid.ofRows
private theorem box27031_14_gram7_right_eq : splitChild? row27031Orientation.signs box27031_14_gram6_left 0 0 4 7 (-164191656871557) true = box27031_14_gram7_right := by decide +kernel

private def box27031_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram7_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_14_gram8_run0 : Option (Grid 12) := box27031_14_gram8_run0Rows.map Grid.ofRows
private theorem box27031_14_gram8_run0_eq : (box27031_14_gram7_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_14_gram8_run0 := by decide +kernel

private theorem box27031_14_gram8_run : box27031_14_gram7_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_14_gram8_run0 :=
  box27031_14_gram8_run0_eq

private def box27031_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram8_run0 0 0 0 10 (-139638479733343) false).map Grid.toRows)
private def box27031_14_gram8_left : Option (Grid 12) := box27031_14_gram8_leftRows.map Grid.ofRows
private theorem box27031_14_gram8_left_eq : splitChild? row27031Orientation.signs box27031_14_gram8_run0 0 0 0 10 (-139638479733343) false = box27031_14_gram8_left := by decide +kernel

private def box27031_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram8_run0 0 0 0 10 (-139638479733343) true).map Grid.toRows)
private def box27031_14_gram8_right : Option (Grid 12) := box27031_14_gram8_rightRows.map Grid.ofRows
private theorem box27031_14_gram8_right_eq : splitChild? row27031Orientation.signs box27031_14_gram8_run0 0 0 0 10 (-139638479733343) true = box27031_14_gram8_right := by decide +kernel

private theorem box27031_14_gram9_run : box27031_14_gram8_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram8_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram8_left

private def box27031_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram8_left 0 0 0 7 (51347244694184) false).map Grid.toRows)
private def box27031_14_gram9_left : Option (Grid 12) := box27031_14_gram9_leftRows.map Grid.ofRows
private theorem box27031_14_gram9_left_eq : splitChild? row27031Orientation.signs box27031_14_gram8_left 0 0 0 7 (51347244694184) false = box27031_14_gram9_left := by decide +kernel

private def box27031_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram8_left 0 0 0 7 (51347244694184) true).map Grid.toRows)
private def box27031_14_gram9_right : Option (Grid 12) := box27031_14_gram9_rightRows.map Grid.ofRows
private theorem box27031_14_gram9_right_eq : splitChild? row27031Orientation.signs box27031_14_gram8_left 0 0 0 7 (51347244694184) true = box27031_14_gram9_right := by decide +kernel

private def box27031_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram9_left.bind (run row27031Orientation.signs 2 0xa052a270))).map Grid.toRows)
private def box27031_14_gram10_run0 : Option (Grid 12) := box27031_14_gram10_run0Rows.map Grid.ofRows
private theorem box27031_14_gram10_run0_eq : (box27031_14_gram9_left.bind (run row27031Orientation.signs 2 0xa052a270)) = box27031_14_gram10_run0 := by decide +kernel

private theorem box27031_14_gram10_run : box27031_14_gram9_left.bind (run row27031Orientation.signs 2 0xa052a270) = box27031_14_gram10_run0 :=
  box27031_14_gram10_run0_eq

def box27031_14_gram10 : Tree 12 := .close 2 0xa052a270
private theorem box27031_14_gram10_checked : box27031_14_gram10.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram10_run (by decide +kernel)

private def box27031_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram9_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_14_gram11_run0 : Option (Grid 12) := box27031_14_gram11_run0Rows.map Grid.ofRows
private theorem box27031_14_gram11_run0_eq : (box27031_14_gram9_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_14_gram11_run0 := by decide +kernel

private theorem box27031_14_gram11_run : box27031_14_gram9_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_14_gram11_run0 :=
  box27031_14_gram11_run0_eq

private def box27031_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram11_run0 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram11_left : Option (Grid 12) := box27031_14_gram11_leftRows.map Grid.ofRows
private theorem box27031_14_gram11_left_eq : splitChild? row27031Orientation.signs box27031_14_gram11_run0 0 0 4 7 (-186760539307032) false = box27031_14_gram11_left := by decide +kernel

private def box27031_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram11_run0 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram11_right : Option (Grid 12) := box27031_14_gram11_rightRows.map Grid.ofRows
private theorem box27031_14_gram11_right_eq : splitChild? row27031Orientation.signs box27031_14_gram11_run0 0 0 4 7 (-186760539307032) true = box27031_14_gram11_right := by decide +kernel

private def box27031_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram11_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194))).map Grid.toRows)
private def box27031_14_gram12_run0 : Option (Grid 12) := box27031_14_gram12_run0Rows.map Grid.ofRows
private theorem box27031_14_gram12_run0_eq : (box27031_14_gram11_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194)) = box27031_14_gram12_run0 := by decide +kernel

private theorem box27031_14_gram12_run : box27031_14_gram11_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194) = box27031_14_gram12_run0 :=
  box27031_14_gram12_run0_eq

def box27031_14_gram12 : Tree 12 := .close 7 0xa752754154a0a4707140a4977194
private theorem box27031_14_gram12_checked : box27031_14_gram12.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram12_run (by decide +kernel)

private def box27031_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram11_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_14_gram13_run0 : Option (Grid 12) := box27031_14_gram13_run0Rows.map Grid.ofRows
private theorem box27031_14_gram13_run0_eq : (box27031_14_gram11_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_14_gram13_run0 := by decide +kernel

private theorem box27031_14_gram13_run : box27031_14_gram11_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_14_gram13_run0 :=
  box27031_14_gram13_run0_eq

def box27031_14_gram13 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_14_gram13_checked : box27031_14_gram13.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram13_run (by decide +kernel)

def box27031_14_gram11 : Tree 12 := .split 1 0xa270 4 7 (-186760539307032) box27031_14_gram12 box27031_14_gram13
private theorem box27031_14_gram11_checked : box27031_14_gram11.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram11_run box27031_14_gram11_left_eq box27031_14_gram11_right_eq box27031_14_gram12_checked box27031_14_gram13_checked

def box27031_14_gram9 : Tree 12 := .split 0 0x0 0 7 (51347244694184) box27031_14_gram10 box27031_14_gram11
private theorem box27031_14_gram9_checked : box27031_14_gram9.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram9_run box27031_14_gram9_left_eq box27031_14_gram9_right_eq box27031_14_gram10_checked box27031_14_gram11_checked

private def box27031_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram8_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_14_gram14_run0 : Option (Grid 12) := box27031_14_gram14_run0Rows.map Grid.ofRows
private theorem box27031_14_gram14_run0_eq : (box27031_14_gram8_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_14_gram14_run0 := by decide +kernel

private theorem box27031_14_gram14_run : box27031_14_gram8_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_14_gram14_run0 :=
  box27031_14_gram14_run0_eq

private def box27031_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram14_run0 0 0 0 7 (51347244694184) false).map Grid.toRows)
private def box27031_14_gram14_left : Option (Grid 12) := box27031_14_gram14_leftRows.map Grid.ofRows
private theorem box27031_14_gram14_left_eq : splitChild? row27031Orientation.signs box27031_14_gram14_run0 0 0 0 7 (51347244694184) false = box27031_14_gram14_left := by decide +kernel

private def box27031_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram14_run0 0 0 0 7 (51347244694184) true).map Grid.toRows)
private def box27031_14_gram14_right : Option (Grid 12) := box27031_14_gram14_rightRows.map Grid.ofRows
private theorem box27031_14_gram14_right_eq : splitChild? row27031Orientation.signs box27031_14_gram14_run0 0 0 0 7 (51347244694184) true = box27031_14_gram14_right := by decide +kernel

private theorem box27031_14_gram15_run : box27031_14_gram14_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram14_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram14_left

private def box27031_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram14_left 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram15_left : Option (Grid 12) := box27031_14_gram15_leftRows.map Grid.ofRows
private theorem box27031_14_gram15_left_eq : splitChild? row27031Orientation.signs box27031_14_gram14_left 0 0 4 7 (-186760539307032) false = box27031_14_gram15_left := by decide +kernel

private def box27031_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram14_left 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram15_right : Option (Grid 12) := box27031_14_gram15_rightRows.map Grid.ofRows
private theorem box27031_14_gram15_right_eq : splitChild? row27031Orientation.signs box27031_14_gram14_left 0 0 4 7 (-186760539307032) true = box27031_14_gram15_right := by decide +kernel

private def box27031_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram15_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_14_gram16_run0 : Option (Grid 12) := box27031_14_gram16_run0Rows.map Grid.ofRows
private theorem box27031_14_gram16_run0_eq : (box27031_14_gram15_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_14_gram16_run0 := by decide +kernel

private theorem box27031_14_gram16_run : box27031_14_gram15_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_14_gram16_run0 :=
  box27031_14_gram16_run0_eq

def box27031_14_gram16 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_14_gram16_checked : box27031_14_gram16.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram16_run (by decide +kernel)

private def box27031_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_14_gram17_run0 : Option (Grid 12) := box27031_14_gram17_run0Rows.map Grid.ofRows
private theorem box27031_14_gram17_run0_eq : (box27031_14_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_14_gram17_run0 := by decide +kernel

private theorem box27031_14_gram17_run : box27031_14_gram15_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_14_gram17_run0 :=
  box27031_14_gram17_run0_eq

def box27031_14_gram17 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_14_gram17_checked : box27031_14_gram17.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram17_run (by decide +kernel)

def box27031_14_gram15 : Tree 12 := .split 0 0x0 4 7 (-186760539307032) box27031_14_gram16 box27031_14_gram17
private theorem box27031_14_gram15_checked : box27031_14_gram15.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram15_run box27031_14_gram15_left_eq box27031_14_gram15_right_eq box27031_14_gram16_checked box27031_14_gram17_checked

private theorem box27031_14_gram18_run : box27031_14_gram14_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram14_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram14_right

private def box27031_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram14_right 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram18_left : Option (Grid 12) := box27031_14_gram18_leftRows.map Grid.ofRows
private theorem box27031_14_gram18_left_eq : splitChild? row27031Orientation.signs box27031_14_gram14_right 0 0 4 7 (-186760539307032) false = box27031_14_gram18_left := by decide +kernel

private def box27031_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram14_right 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram18_right : Option (Grid 12) := box27031_14_gram18_rightRows.map Grid.ofRows
private theorem box27031_14_gram18_right_eq : splitChild? row27031Orientation.signs box27031_14_gram14_right 0 0 4 7 (-186760539307032) true = box27031_14_gram18_right := by decide +kernel

private def box27031_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram18_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194))).map Grid.toRows)
private def box27031_14_gram19_run0 : Option (Grid 12) := box27031_14_gram19_run0Rows.map Grid.ofRows
private theorem box27031_14_gram19_run0_eq : (box27031_14_gram18_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194)) = box27031_14_gram19_run0 := by decide +kernel

private theorem box27031_14_gram19_run : box27031_14_gram18_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194) = box27031_14_gram19_run0 :=
  box27031_14_gram19_run0_eq

def box27031_14_gram19 : Tree 12 := .close 4 0xa174a470a4977194
private theorem box27031_14_gram19_checked : box27031_14_gram19.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram19_run (by decide +kernel)

private def box27031_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram18_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_14_gram20_run0 : Option (Grid 12) := box27031_14_gram20_run0Rows.map Grid.ofRows
private theorem box27031_14_gram20_run0_eq : (box27031_14_gram18_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_14_gram20_run0 := by decide +kernel

private theorem box27031_14_gram20_run : box27031_14_gram18_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_14_gram20_run0 :=
  box27031_14_gram20_run0_eq

def box27031_14_gram20 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_14_gram20_checked : box27031_14_gram20.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram20_run (by decide +kernel)

def box27031_14_gram18 : Tree 12 := .split 0 0x0 4 7 (-186760539307032) box27031_14_gram19 box27031_14_gram20
private theorem box27031_14_gram18_checked : box27031_14_gram18.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram18_run box27031_14_gram18_left_eq box27031_14_gram18_right_eq box27031_14_gram19_checked box27031_14_gram20_checked

def box27031_14_gram14 : Tree 12 := .split 1 0xa130 0 7 (51347244694184) box27031_14_gram15 box27031_14_gram18
private theorem box27031_14_gram14_checked : box27031_14_gram14.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram14_run box27031_14_gram14_left_eq box27031_14_gram14_right_eq box27031_14_gram15_checked box27031_14_gram18_checked

def box27031_14_gram8 : Tree 12 := .split 2 0xa4977194 0 10 (-139638479733343) box27031_14_gram9 box27031_14_gram14
private theorem box27031_14_gram8_checked : box27031_14_gram8.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram8_run box27031_14_gram8_left_eq box27031_14_gram8_right_eq box27031_14_gram9_checked box27031_14_gram14_checked

private def box27031_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram7_right.bind (run row27031Orientation.signs 1 0x4270))).map Grid.toRows)
private def box27031_14_gram21_run0 : Option (Grid 12) := box27031_14_gram21_run0Rows.map Grid.ofRows
private theorem box27031_14_gram21_run0_eq : (box27031_14_gram7_right.bind (run row27031Orientation.signs 1 0x4270)) = box27031_14_gram21_run0 := by decide +kernel

private theorem box27031_14_gram21_run : box27031_14_gram7_right.bind (run row27031Orientation.signs 1 0x4270) = box27031_14_gram21_run0 :=
  box27031_14_gram21_run0_eq

private def box27031_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram21_run0 0 0 0 10 (-139638479733343) false).map Grid.toRows)
private def box27031_14_gram21_left : Option (Grid 12) := box27031_14_gram21_leftRows.map Grid.ofRows
private theorem box27031_14_gram21_left_eq : splitChild? row27031Orientation.signs box27031_14_gram21_run0 0 0 0 10 (-139638479733343) false = box27031_14_gram21_left := by decide +kernel

private def box27031_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram21_run0 0 0 0 10 (-139638479733343) true).map Grid.toRows)
private def box27031_14_gram21_right : Option (Grid 12) := box27031_14_gram21_rightRows.map Grid.ofRows
private theorem box27031_14_gram21_right_eq : splitChild? row27031Orientation.signs box27031_14_gram21_run0 0 0 0 10 (-139638479733343) true = box27031_14_gram21_right := by decide +kernel

private def box27031_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram21_left.bind (run row27031Orientation.signs 13 0x7140713073107143734173a0a34071a471a0a470a430a130a410))).map Grid.toRows)
private def box27031_14_gram22_run0 : Option (Grid 12) := box27031_14_gram22_run0Rows.map Grid.ofRows
private theorem box27031_14_gram22_run0_eq : (box27031_14_gram21_left.bind (run row27031Orientation.signs 13 0x7140713073107143734173a0a34071a471a0a470a430a130a410)) = box27031_14_gram22_run0 := by decide +kernel

private theorem box27031_14_gram22_run : box27031_14_gram21_left.bind (run row27031Orientation.signs 13 0x7140713073107143734173a0a34071a471a0a470a430a130a410) = box27031_14_gram22_run0 :=
  box27031_14_gram22_run0_eq

def box27031_14_gram22 : Tree 12 := .close 13 0x7140713073107143734173a0a34071a471a0a470a430a130a410
private theorem box27031_14_gram22_checked : box27031_14_gram22.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram22_run (by decide +kernel)

private def box27031_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram21_right.bind (run row27031Orientation.signs 15 0x7341734071407130731071a473a0a470a340a42042a7a270a430a130a410))).map Grid.toRows)
private def box27031_14_gram23_run0 : Option (Grid 12) := box27031_14_gram23_run0Rows.map Grid.ofRows
private theorem box27031_14_gram23_run0_eq : (box27031_14_gram21_right.bind (run row27031Orientation.signs 15 0x7341734071407130731071a473a0a470a340a42042a7a270a430a130a410)) = box27031_14_gram23_run0 := by decide +kernel

private theorem box27031_14_gram23_run : box27031_14_gram21_right.bind (run row27031Orientation.signs 15 0x7341734071407130731071a473a0a470a340a42042a7a270a430a130a410) = box27031_14_gram23_run0 :=
  box27031_14_gram23_run0_eq

def box27031_14_gram23 : Tree 12 := .close 15 0x7341734071407130731071a473a0a470a340a42042a7a270a430a130a410
private theorem box27031_14_gram23_checked : box27031_14_gram23.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram23_run (by decide +kernel)

def box27031_14_gram21 : Tree 12 := .split 1 0x4270 0 10 (-139638479733343) box27031_14_gram22 box27031_14_gram23
private theorem box27031_14_gram21_checked : box27031_14_gram21.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram21_run box27031_14_gram21_left_eq box27031_14_gram21_right_eq box27031_14_gram22_checked box27031_14_gram23_checked

def box27031_14_gram7 : Tree 12 := .split 0 0x0 4 7 (-164191656871557) box27031_14_gram8 box27031_14_gram21
private theorem box27031_14_gram7_checked : box27031_14_gram7.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram7_run box27031_14_gram7_left_eq box27031_14_gram7_right_eq box27031_14_gram8_checked box27031_14_gram21_checked

private theorem box27031_14_gram24_run : box27031_14_gram6_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram6_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram6_right

private def box27031_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram6_right 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box27031_14_gram24_left : Option (Grid 12) := box27031_14_gram24_leftRows.map Grid.ofRows
private theorem box27031_14_gram24_left_eq : splitChild? row27031Orientation.signs box27031_14_gram6_right 0 0 4 7 (-164191656871557) false = box27031_14_gram24_left := by decide +kernel

private def box27031_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram6_right 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box27031_14_gram24_right : Option (Grid 12) := box27031_14_gram24_rightRows.map Grid.ofRows
private theorem box27031_14_gram24_right_eq : splitChild? row27031Orientation.signs box27031_14_gram6_right 0 0 4 7 (-164191656871557) true = box27031_14_gram24_right := by decide +kernel

private def box27031_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram24_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_14_gram25_run0 : Option (Grid 12) := box27031_14_gram25_run0Rows.map Grid.ofRows
private theorem box27031_14_gram25_run0_eq : (box27031_14_gram24_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_14_gram25_run0 := by decide +kernel

private theorem box27031_14_gram25_run : box27031_14_gram24_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_14_gram25_run0 :=
  box27031_14_gram25_run0_eq

private def box27031_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram25_run0 0 0 0 10 (-139638479733343) false).map Grid.toRows)
private def box27031_14_gram25_left : Option (Grid 12) := box27031_14_gram25_leftRows.map Grid.ofRows
private theorem box27031_14_gram25_left_eq : splitChild? row27031Orientation.signs box27031_14_gram25_run0 0 0 0 10 (-139638479733343) false = box27031_14_gram25_left := by decide +kernel

private def box27031_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram25_run0 0 0 0 10 (-139638479733343) true).map Grid.toRows)
private def box27031_14_gram25_right : Option (Grid 12) := box27031_14_gram25_rightRows.map Grid.ofRows
private theorem box27031_14_gram25_right_eq : splitChild? row27031Orientation.signs box27031_14_gram25_run0 0 0 0 10 (-139638479733343) true = box27031_14_gram25_right := by decide +kernel

private def box27031_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram25_left.bind (run row27031Orientation.signs 3 0xa130a410a310))).map Grid.toRows)
private def box27031_14_gram26_run0 : Option (Grid 12) := box27031_14_gram26_run0Rows.map Grid.ofRows
private theorem box27031_14_gram26_run0_eq : (box27031_14_gram25_left.bind (run row27031Orientation.signs 3 0xa130a410a310)) = box27031_14_gram26_run0 := by decide +kernel

private theorem box27031_14_gram26_run : box27031_14_gram25_left.bind (run row27031Orientation.signs 3 0xa130a410a310) = box27031_14_gram26_run0 :=
  box27031_14_gram26_run0_eq

private def box27031_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram26_run0 0 0 0 7 (96485009565133) false).map Grid.toRows)
private def box27031_14_gram26_left : Option (Grid 12) := box27031_14_gram26_leftRows.map Grid.ofRows
private theorem box27031_14_gram26_left_eq : splitChild? row27031Orientation.signs box27031_14_gram26_run0 0 0 0 7 (96485009565133) false = box27031_14_gram26_left := by decide +kernel

private def box27031_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram26_run0 0 0 0 7 (96485009565133) true).map Grid.toRows)
private def box27031_14_gram26_right : Option (Grid 12) := box27031_14_gram26_rightRows.map Grid.ofRows
private theorem box27031_14_gram26_right_eq : splitChild? row27031Orientation.signs box27031_14_gram26_run0 0 0 0 7 (96485009565133) true = box27031_14_gram26_right := by decide +kernel

private theorem box27031_14_gram27_run : box27031_14_gram26_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram26_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram26_left

private def box27031_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram26_left 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram27_left : Option (Grid 12) := box27031_14_gram27_leftRows.map Grid.ofRows
private theorem box27031_14_gram27_left_eq : splitChild? row27031Orientation.signs box27031_14_gram26_left 0 0 4 7 (-186760539307032) false = box27031_14_gram27_left := by decide +kernel

private def box27031_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram26_left 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram27_right : Option (Grid 12) := box27031_14_gram27_rightRows.map Grid.ofRows
private theorem box27031_14_gram27_right_eq : splitChild? row27031Orientation.signs box27031_14_gram26_left 0 0 4 7 (-186760539307032) true = box27031_14_gram27_right := by decide +kernel

private def box27031_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram27_left.bind (run row27031Orientation.signs 16 0x70949074905350a1957195419341904191a790a7a9749174a4717140a4977194))).map Grid.toRows)
private def box27031_14_gram28_run0 : Option (Grid 12) := box27031_14_gram28_run0Rows.map Grid.ofRows
private theorem box27031_14_gram28_run0_eq : (box27031_14_gram27_left.bind (run row27031Orientation.signs 16 0x70949074905350a1957195419341904191a790a7a9749174a4717140a4977194)) = box27031_14_gram28_run0 := by decide +kernel

private theorem box27031_14_gram28_run : box27031_14_gram27_left.bind (run row27031Orientation.signs 16 0x70949074905350a1957195419341904191a790a7a9749174a4717140a4977194) = box27031_14_gram28_run0 :=
  box27031_14_gram28_run0_eq

def box27031_14_gram28 : Tree 12 := .close 16 0x70949074905350a1957195419341904191a790a7a9749174a4717140a4977194
private theorem box27031_14_gram28_checked : box27031_14_gram28.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram28_run (by decide +kernel)

private def box27031_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_14_gram29_run0 : Option (Grid 12) := box27031_14_gram29_run0Rows.map Grid.ofRows
private theorem box27031_14_gram29_run0_eq : (box27031_14_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_14_gram29_run0 := by decide +kernel

private theorem box27031_14_gram29_run : box27031_14_gram27_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_14_gram29_run0 :=
  box27031_14_gram29_run0_eq

def box27031_14_gram29 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_14_gram29_checked : box27031_14_gram29.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram29_run (by decide +kernel)

def box27031_14_gram27 : Tree 12 := .split 0 0x0 4 7 (-186760539307032) box27031_14_gram28 box27031_14_gram29
private theorem box27031_14_gram27_checked : box27031_14_gram27.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram27_run box27031_14_gram27_left_eq box27031_14_gram27_right_eq box27031_14_gram28_checked box27031_14_gram29_checked

private def box27031_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram26_right.bind (run row27031Orientation.signs 7 0x42314230213032a0a130a320a270))).map Grid.toRows)
private def box27031_14_gram30_run0 : Option (Grid 12) := box27031_14_gram30_run0Rows.map Grid.ofRows
private theorem box27031_14_gram30_run0_eq : (box27031_14_gram26_right.bind (run row27031Orientation.signs 7 0x42314230213032a0a130a320a270)) = box27031_14_gram30_run0 := by decide +kernel

private theorem box27031_14_gram30_run : box27031_14_gram26_right.bind (run row27031Orientation.signs 7 0x42314230213032a0a130a320a270) = box27031_14_gram30_run0 :=
  box27031_14_gram30_run0_eq

private def box27031_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram30_run0 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram30_left : Option (Grid 12) := box27031_14_gram30_leftRows.map Grid.ofRows
private theorem box27031_14_gram30_left_eq : splitChild? row27031Orientation.signs box27031_14_gram30_run0 0 0 4 7 (-186760539307032) false = box27031_14_gram30_left := by decide +kernel

private def box27031_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram30_run0 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram30_right : Option (Grid 12) := box27031_14_gram30_rightRows.map Grid.ofRows
private theorem box27031_14_gram30_right_eq : splitChild? row27031Orientation.signs box27031_14_gram30_run0 0 0 4 7 (-186760539307032) true = box27031_14_gram30_right := by decide +kernel

private def box27031_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram30_left.bind (run row27031Orientation.signs 19 0x2140213032104297924321434231324093104297907292a1a971934191749071719491747140))).map Grid.toRows)
private def box27031_14_gram31_run0 : Option (Grid 12) := box27031_14_gram31_run0Rows.map Grid.ofRows
private theorem box27031_14_gram31_run0_eq : (box27031_14_gram30_left.bind (run row27031Orientation.signs 19 0x2140213032104297924321434231324093104297907292a1a971934191749071719491747140)) = box27031_14_gram31_run0 := by decide +kernel

private theorem box27031_14_gram31_run : box27031_14_gram30_left.bind (run row27031Orientation.signs 19 0x2140213032104297924321434231324093104297907292a1a971934191749071719491747140) = box27031_14_gram31_run0 :=
  box27031_14_gram31_run0_eq

def box27031_14_gram31 : Tree 12 := .close 19 0x2140213032104297924321434231324093104297907292a1a971934191749071719491747140
private theorem box27031_14_gram31_checked : box27031_14_gram31.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram31_run (by decide +kernel)

private def box27031_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram30_right.bind (run row27031Orientation.signs 14 0x90439372907292a1a971907193417340324042a79174734142707140))).map Grid.toRows)
private def box27031_14_gram32_run0 : Option (Grid 12) := box27031_14_gram32_run0Rows.map Grid.ofRows
private theorem box27031_14_gram32_run0_eq : (box27031_14_gram30_right.bind (run row27031Orientation.signs 14 0x90439372907292a1a971907193417340324042a79174734142707140)) = box27031_14_gram32_run0 := by decide +kernel

private theorem box27031_14_gram32_run : box27031_14_gram30_right.bind (run row27031Orientation.signs 14 0x90439372907292a1a971907193417340324042a79174734142707140) = box27031_14_gram32_run0 :=
  box27031_14_gram32_run0_eq

def box27031_14_gram32 : Tree 12 := .close 14 0x90439372907292a1a971907193417340324042a79174734142707140
private theorem box27031_14_gram32_checked : box27031_14_gram32.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram32_run (by decide +kernel)

def box27031_14_gram30 : Tree 12 := .split 7 0x42314230213032a0a130a320a270 4 7 (-186760539307032) box27031_14_gram31 box27031_14_gram32
private theorem box27031_14_gram30_checked : box27031_14_gram30.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram30_run box27031_14_gram30_left_eq box27031_14_gram30_right_eq box27031_14_gram31_checked box27031_14_gram32_checked

def box27031_14_gram26 : Tree 12 := .split 3 0xa130a410a310 0 7 (96485009565133) box27031_14_gram27 box27031_14_gram30
private theorem box27031_14_gram26_checked : box27031_14_gram26.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram26_run box27031_14_gram26_left_eq box27031_14_gram26_right_eq box27031_14_gram27_checked box27031_14_gram30_checked

private def box27031_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram25_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_14_gram33_run0 : Option (Grid 12) := box27031_14_gram33_run0Rows.map Grid.ofRows
private theorem box27031_14_gram33_run0_eq : (box27031_14_gram25_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_14_gram33_run0 := by decide +kernel

private theorem box27031_14_gram33_run : box27031_14_gram25_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_14_gram33_run0 :=
  box27031_14_gram33_run0_eq

private def box27031_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram33_run0 0 0 0 7 (96485009565133) false).map Grid.toRows)
private def box27031_14_gram33_left : Option (Grid 12) := box27031_14_gram33_leftRows.map Grid.ofRows
private theorem box27031_14_gram33_left_eq : splitChild? row27031Orientation.signs box27031_14_gram33_run0 0 0 0 7 (96485009565133) false = box27031_14_gram33_left := by decide +kernel

private def box27031_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram33_run0 0 0 0 7 (96485009565133) true).map Grid.toRows)
private def box27031_14_gram33_right : Option (Grid 12) := box27031_14_gram33_rightRows.map Grid.ofRows
private theorem box27031_14_gram33_right_eq : splitChild? row27031Orientation.signs box27031_14_gram33_run0 0 0 0 7 (96485009565133) true = box27031_14_gram33_right := by decide +kernel

private theorem box27031_14_gram34_run : box27031_14_gram33_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram33_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram33_left

private def box27031_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram33_left 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram34_left : Option (Grid 12) := box27031_14_gram34_leftRows.map Grid.ofRows
private theorem box27031_14_gram34_left_eq : splitChild? row27031Orientation.signs box27031_14_gram33_left 0 0 4 7 (-186760539307032) false = box27031_14_gram34_left := by decide +kernel

private def box27031_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram33_left 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram34_right : Option (Grid 12) := box27031_14_gram34_rightRows.map Grid.ofRows
private theorem box27031_14_gram34_right_eq : splitChild? row27031Orientation.signs box27031_14_gram33_left 0 0 4 7 (-186760539307032) true = box27031_14_gram34_right := by decide +kernel

private def box27031_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram34_left.bind (run row27031Orientation.signs 9 0xa074a470a430a370734073417140a4977194))).map Grid.toRows)
private def box27031_14_gram35_run0 : Option (Grid 12) := box27031_14_gram35_run0Rows.map Grid.ofRows
private theorem box27031_14_gram35_run0_eq : (box27031_14_gram34_left.bind (run row27031Orientation.signs 9 0xa074a470a430a370734073417140a4977194)) = box27031_14_gram35_run0 := by decide +kernel

private theorem box27031_14_gram35_run : box27031_14_gram34_left.bind (run row27031Orientation.signs 9 0xa074a470a430a370734073417140a4977194) = box27031_14_gram35_run0 :=
  box27031_14_gram35_run0_eq

def box27031_14_gram35 : Tree 12 := .close 9 0xa074a470a430a370734073417140a4977194
private theorem box27031_14_gram35_checked : box27031_14_gram35.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram35_run (by decide +kernel)

private def box27031_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram34_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140))).map Grid.toRows)
private def box27031_14_gram36_run0 : Option (Grid 12) := box27031_14_gram36_run0Rows.map Grid.ofRows
private theorem box27031_14_gram36_run0_eq : (box27031_14_gram34_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140)) = box27031_14_gram36_run0 := by decide +kernel

private theorem box27031_14_gram36_run : box27031_14_gram34_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140) = box27031_14_gram36_run0 :=
  box27031_14_gram36_run0_eq

def box27031_14_gram36 : Tree 12 := .close 4 0xa470a074a4717140
private theorem box27031_14_gram36_checked : box27031_14_gram36.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram36_run (by decide +kernel)

def box27031_14_gram34 : Tree 12 := .split 0 0x0 4 7 (-186760539307032) box27031_14_gram35 box27031_14_gram36
private theorem box27031_14_gram34_checked : box27031_14_gram34.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram34_run box27031_14_gram34_left_eq box27031_14_gram34_right_eq box27031_14_gram35_checked box27031_14_gram36_checked

private def box27031_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram33_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270))).map Grid.toRows)
private def box27031_14_gram37_run0 : Option (Grid 12) := box27031_14_gram37_run0Rows.map Grid.ofRows
private theorem box27031_14_gram37_run0_eq : (box27031_14_gram33_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270)) = box27031_14_gram37_run0 := by decide +kernel

private theorem box27031_14_gram37_run : box27031_14_gram33_right.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270) = box27031_14_gram37_run0 :=
  box27031_14_gram37_run0_eq

private def box27031_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram37_run0 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram37_left : Option (Grid 12) := box27031_14_gram37_leftRows.map Grid.ofRows
private theorem box27031_14_gram37_left_eq : splitChild? row27031Orientation.signs box27031_14_gram37_run0 0 0 4 7 (-186760539307032) false = box27031_14_gram37_left := by decide +kernel

private def box27031_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram37_run0 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram37_right : Option (Grid 12) := box27031_14_gram37_rightRows.map Grid.ofRows
private theorem box27031_14_gram37_right_eq : splitChild? row27031Orientation.signs box27031_14_gram37_run0 0 0 4 7 (-186760539307032) true = box27031_14_gram37_right := by decide +kernel

private def box27031_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram37_left.bind (run row27031Orientation.signs 26 0x214021303210429792432143324093104297907292a1a9719341423190312130429791749071934132a0a340a497719491747140))).map Grid.toRows)
private def box27031_14_gram38_run0 : Option (Grid 12) := box27031_14_gram38_run0Rows.map Grid.ofRows
private theorem box27031_14_gram38_run0_eq : (box27031_14_gram37_left.bind (run row27031Orientation.signs 26 0x214021303210429792432143324093104297907292a1a9719341423190312130429791749071934132a0a340a497719491747140)) = box27031_14_gram38_run0 := by decide +kernel

private theorem box27031_14_gram38_run : box27031_14_gram37_left.bind (run row27031Orientation.signs 26 0x214021303210429792432143324093104297907292a1a9719341423190312130429791749071934132a0a340a497719491747140) = box27031_14_gram38_run0 :=
  box27031_14_gram38_run0_eq

def box27031_14_gram38 : Tree 12 := .close 26 0x214021303210429792432143324093104297907292a1a9719341423190312130429791749071934132a0a340a497719491747140
private theorem box27031_14_gram38_checked : box27031_14_gram38.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram38_run (by decide +kernel)

private def box27031_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram37_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140))).map Grid.toRows)
private def box27031_14_gram39_run0 : Option (Grid 12) := box27031_14_gram39_run0Rows.map Grid.ofRows
private theorem box27031_14_gram39_run0_eq : (box27031_14_gram37_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140)) = box27031_14_gram39_run0 := by decide +kernel

private theorem box27031_14_gram39_run : box27031_14_gram37_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140) = box27031_14_gram39_run0 :=
  box27031_14_gram39_run0_eq

def box27031_14_gram39 : Tree 12 := .close 8 0x70949074907292a1a971907191747140
private theorem box27031_14_gram39_checked : box27031_14_gram39.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram39_run (by decide +kernel)

def box27031_14_gram37 : Tree 12 := .split 5 0xa1302130a32032a0a270 4 7 (-186760539307032) box27031_14_gram38 box27031_14_gram39
private theorem box27031_14_gram37_checked : box27031_14_gram37.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram37_run box27031_14_gram37_left_eq box27031_14_gram37_right_eq box27031_14_gram38_checked box27031_14_gram39_checked

def box27031_14_gram33 : Tree 12 := .split 1 0xa130 0 7 (96485009565133) box27031_14_gram34 box27031_14_gram37
private theorem box27031_14_gram33_checked : box27031_14_gram33.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram33_run box27031_14_gram33_left_eq box27031_14_gram33_right_eq box27031_14_gram34_checked box27031_14_gram37_checked

def box27031_14_gram25 : Tree 12 := .split 2 0xa4977194 0 10 (-139638479733343) box27031_14_gram26 box27031_14_gram33
private theorem box27031_14_gram25_checked : box27031_14_gram25.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram25_run box27031_14_gram25_left_eq box27031_14_gram25_right_eq box27031_14_gram26_checked box27031_14_gram33_checked

private theorem box27031_14_gram40_run : box27031_14_gram24_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram24_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram24_right

private def box27031_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram24_right 0 0 0 10 (-139638479733343) false).map Grid.toRows)
private def box27031_14_gram40_left : Option (Grid 12) := box27031_14_gram40_leftRows.map Grid.ofRows
private theorem box27031_14_gram40_left_eq : splitChild? row27031Orientation.signs box27031_14_gram24_right 0 0 0 10 (-139638479733343) false = box27031_14_gram40_left := by decide +kernel

private def box27031_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram24_right 0 0 0 10 (-139638479733343) true).map Grid.toRows)
private def box27031_14_gram40_right : Option (Grid 12) := box27031_14_gram40_rightRows.map Grid.ofRows
private theorem box27031_14_gram40_right_eq : splitChild? row27031Orientation.signs box27031_14_gram24_right 0 0 0 10 (-139638479733343) true = box27031_14_gram40_right := by decide +kernel

private def box27031_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram40_left.bind (run row27031Orientation.signs 21 0x742042102143704242313240213042a7423132a0a23042302130a34132a0a470a270a430a130a410a310))).map Grid.toRows)
private def box27031_14_gram41_run0 : Option (Grid 12) := box27031_14_gram41_run0Rows.map Grid.ofRows
private theorem box27031_14_gram41_run0_eq : (box27031_14_gram40_left.bind (run row27031Orientation.signs 21 0x742042102143704242313240213042a7423132a0a23042302130a34132a0a470a270a430a130a410a310)) = box27031_14_gram41_run0 := by decide +kernel

private theorem box27031_14_gram41_run : box27031_14_gram40_left.bind (run row27031Orientation.signs 21 0x742042102143704242313240213042a7423132a0a23042302130a34132a0a470a270a430a130a410a310) = box27031_14_gram41_run0 :=
  box27031_14_gram41_run0_eq

def box27031_14_gram41 : Tree 12 := .close 21 0x742042102143704242313240213042a7423132a0a23042302130a34132a0a470a270a430a130a410a310
private theorem box27031_14_gram41_checked : box27031_14_gram41.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram41_run (by decide +kernel)

private def box27031_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram40_right.bind (run row27031Orientation.signs 8 0x4230213032a0a270a430a130a410a310))).map Grid.toRows)
private def box27031_14_gram42_run0 : Option (Grid 12) := box27031_14_gram42_run0Rows.map Grid.ofRows
private theorem box27031_14_gram42_run0_eq : (box27031_14_gram40_right.bind (run row27031Orientation.signs 8 0x4230213032a0a270a430a130a410a310)) = box27031_14_gram42_run0 := by decide +kernel

private theorem box27031_14_gram42_run : box27031_14_gram40_right.bind (run row27031Orientation.signs 8 0x4230213032a0a270a430a130a410a310) = box27031_14_gram42_run0 :=
  box27031_14_gram42_run0_eq

private def box27031_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram42_run0 0 0 0 7 (96485009565133) false).map Grid.toRows)
private def box27031_14_gram42_left : Option (Grid 12) := box27031_14_gram42_leftRows.map Grid.ofRows
private theorem box27031_14_gram42_left_eq : splitChild? row27031Orientation.signs box27031_14_gram42_run0 0 0 0 7 (96485009565133) false = box27031_14_gram42_left := by decide +kernel

private def box27031_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram42_run0 0 0 0 7 (96485009565133) true).map Grid.toRows)
private def box27031_14_gram42_right : Option (Grid 12) := box27031_14_gram42_rightRows.map Grid.ofRows
private theorem box27031_14_gram42_right_eq : splitChild? row27031Orientation.signs box27031_14_gram42_run0 0 0 0 7 (96485009565133) true = box27031_14_gram42_right := by decide +kernel

private def box27031_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram42_left.bind (run row27031Orientation.signs 9 0x71407420712042a721a771a44231a470a270))).map Grid.toRows)
private def box27031_14_gram43_run0 : Option (Grid 12) := box27031_14_gram43_run0Rows.map Grid.ofRows
private theorem box27031_14_gram43_run0_eq : (box27031_14_gram42_left.bind (run row27031Orientation.signs 9 0x71407420712042a721a771a44231a470a270)) = box27031_14_gram43_run0 := by decide +kernel

private theorem box27031_14_gram43_run : box27031_14_gram42_left.bind (run row27031Orientation.signs 9 0x71407420712042a721a771a44231a470a270) = box27031_14_gram43_run0 :=
  box27031_14_gram43_run0_eq

def box27031_14_gram43 : Tree 12 := .close 9 0x71407420712042a721a771a44231a470a270
private theorem box27031_14_gram43_checked : box27031_14_gram43.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram43_run (by decide +kernel)

private def box27031_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram42_right.bind (run row27031Orientation.signs 3 0x713073a07320))).map Grid.toRows)
private def box27031_14_gram44_run0 : Option (Grid 12) := box27031_14_gram44_run0Rows.map Grid.ofRows
private theorem box27031_14_gram44_run0_eq : (box27031_14_gram42_right.bind (run row27031Orientation.signs 3 0x713073a07320)) = box27031_14_gram44_run0 := by decide +kernel

private theorem box27031_14_gram44_run : box27031_14_gram42_right.bind (run row27031Orientation.signs 3 0x713073a07320) = box27031_14_gram44_run0 :=
  box27031_14_gram44_run0_eq

private def box27031_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram44_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram44_left : Option (Grid 12) := box27031_14_gram44_leftRows.map Grid.ofRows
private theorem box27031_14_gram44_left_eq : splitChild? row27031Orientation.signs box27031_14_gram44_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram44_left := by decide +kernel

private def box27031_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram44_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram44_right : Option (Grid 12) := box27031_14_gram44_rightRows.map Grid.ofRows
private theorem box27031_14_gram44_right_eq : splitChild? row27031Orientation.signs box27031_14_gram44_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram44_right := by decide +kernel

private def box27031_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram44_left.bind (run row27031Orientation.signs 4 0xa074a47171407194))).map Grid.toRows)
private def box27031_14_gram45_run0 : Option (Grid 12) := box27031_14_gram45_run0Rows.map Grid.ofRows
private theorem box27031_14_gram45_run0_eq : (box27031_14_gram44_left.bind (run row27031Orientation.signs 4 0xa074a47171407194)) = box27031_14_gram45_run0 := by decide +kernel

private theorem box27031_14_gram45_run : box27031_14_gram44_left.bind (run row27031Orientation.signs 4 0xa074a47171407194) = box27031_14_gram45_run0 :=
  box27031_14_gram45_run0_eq

def box27031_14_gram45 : Tree 12 := .close 4 0xa074a47171407194
private theorem box27031_14_gram45_checked : box27031_14_gram45.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram45_run (by decide +kernel)

private def box27031_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram44_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_14_gram46_run0 : Option (Grid 12) := box27031_14_gram46_run0Rows.map Grid.ofRows
private theorem box27031_14_gram46_run0_eq : (box27031_14_gram44_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_14_gram46_run0 := by decide +kernel

private theorem box27031_14_gram46_run : box27031_14_gram44_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_14_gram46_run0 :=
  box27031_14_gram46_run0_eq

def box27031_14_gram46 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_14_gram46_checked : box27031_14_gram46.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram46_run (by decide +kernel)

def box27031_14_gram44 : Tree 12 := .split 3 0x713073a07320 4 7 (-141622774436083) box27031_14_gram45 box27031_14_gram46
private theorem box27031_14_gram44_checked : box27031_14_gram44.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram44_run box27031_14_gram44_left_eq box27031_14_gram44_right_eq box27031_14_gram45_checked box27031_14_gram46_checked

def box27031_14_gram42 : Tree 12 := .split 8 0x4230213032a0a270a430a130a410a310 0 7 (96485009565133) box27031_14_gram43 box27031_14_gram44
private theorem box27031_14_gram42_checked : box27031_14_gram42.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram42_run box27031_14_gram42_left_eq box27031_14_gram42_right_eq box27031_14_gram43_checked box27031_14_gram44_checked

def box27031_14_gram40 : Tree 12 := .split 0 0x0 0 10 (-139638479733343) box27031_14_gram41 box27031_14_gram42
private theorem box27031_14_gram40_checked : box27031_14_gram40.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram40_run box27031_14_gram40_left_eq box27031_14_gram40_right_eq box27031_14_gram41_checked box27031_14_gram42_checked

def box27031_14_gram24 : Tree 12 := .split 0 0x0 4 7 (-164191656871557) box27031_14_gram25 box27031_14_gram40
private theorem box27031_14_gram24_checked : box27031_14_gram24.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram24_run box27031_14_gram24_left_eq box27031_14_gram24_right_eq box27031_14_gram25_checked box27031_14_gram40_checked

def box27031_14_gram6 : Tree 12 := .split 0 0x0 0 7 (73916127129659) box27031_14_gram7 box27031_14_gram24
private theorem box27031_14_gram6_checked : box27031_14_gram6.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram6_run box27031_14_gram6_left_eq box27031_14_gram6_right_eq box27031_14_gram7_checked box27031_14_gram24_checked

def box27031_14_gram4 : Tree 12 := .split 1 0x7194 0 10 (-162868793736397) box27031_14_gram5 box27031_14_gram6
private theorem box27031_14_gram4_checked : box27031_14_gram4.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram4_run box27031_14_gram4_left_eq box27031_14_gram4_right_eq box27031_14_gram5_checked box27031_14_gram6_checked

private def box27031_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram3_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_14_gram47_run0 : Option (Grid 12) := box27031_14_gram47_run0Rows.map Grid.ofRows
private theorem box27031_14_gram47_run0_eq : (box27031_14_gram3_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_14_gram47_run0 := by decide +kernel

private theorem box27031_14_gram47_run : box27031_14_gram3_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_14_gram47_run0 :=
  box27031_14_gram47_run0_eq

private def box27031_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram47_run0 0 0 0 10 (-162868793736397) false).map Grid.toRows)
private def box27031_14_gram47_left : Option (Grid 12) := box27031_14_gram47_leftRows.map Grid.ofRows
private theorem box27031_14_gram47_left_eq : splitChild? row27031Orientation.signs box27031_14_gram47_run0 0 0 0 10 (-162868793736397) false = box27031_14_gram47_left := by decide +kernel

private def box27031_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram47_run0 0 0 0 10 (-162868793736397) true).map Grid.toRows)
private def box27031_14_gram47_right : Option (Grid 12) := box27031_14_gram47_rightRows.map Grid.ofRows
private theorem box27031_14_gram47_right_eq : splitChild? row27031Orientation.signs box27031_14_gram47_run0 0 0 0 10 (-162868793736397) true = box27031_14_gram47_right := by decide +kernel

private def box27031_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram47_left.bind (run row27031Orientation.signs 13 0x21404230321042a721a771a474a1a47171a0a230a130a410a310))).map Grid.toRows)
private def box27031_14_gram48_run0 : Option (Grid 12) := box27031_14_gram48_run0Rows.map Grid.ofRows
private theorem box27031_14_gram48_run0_eq : (box27031_14_gram47_left.bind (run row27031Orientation.signs 13 0x21404230321042a721a771a474a1a47171a0a230a130a410a310)) = box27031_14_gram48_run0 := by decide +kernel

private theorem box27031_14_gram48_run : box27031_14_gram47_left.bind (run row27031Orientation.signs 13 0x21404230321042a721a771a474a1a47171a0a230a130a410a310) = box27031_14_gram48_run0 :=
  box27031_14_gram48_run0_eq

def box27031_14_gram48 : Tree 12 := .close 13 0x21404230321042a721a771a474a1a47171a0a230a130a410a310
private theorem box27031_14_gram48_checked : box27031_14_gram48.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram48_run (by decide +kernel)

private def box27031_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram47_right.bind (run row27031Orientation.signs 3 0xa130a410a310))).map Grid.toRows)
private def box27031_14_gram49_run0 : Option (Grid 12) := box27031_14_gram49_run0Rows.map Grid.ofRows
private theorem box27031_14_gram49_run0_eq : (box27031_14_gram47_right.bind (run row27031Orientation.signs 3 0xa130a410a310)) = box27031_14_gram49_run0 := by decide +kernel

private theorem box27031_14_gram49_run : box27031_14_gram47_right.bind (run row27031Orientation.signs 3 0xa130a410a310) = box27031_14_gram49_run0 :=
  box27031_14_gram49_run0_eq

private def box27031_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram49_run0 0 0 0 7 (73916127129659) false).map Grid.toRows)
private def box27031_14_gram49_left : Option (Grid 12) := box27031_14_gram49_leftRows.map Grid.ofRows
private theorem box27031_14_gram49_left_eq : splitChild? row27031Orientation.signs box27031_14_gram49_run0 0 0 0 7 (73916127129659) false = box27031_14_gram49_left := by decide +kernel

private def box27031_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram49_run0 0 0 0 7 (73916127129659) true).map Grid.toRows)
private def box27031_14_gram49_right : Option (Grid 12) := box27031_14_gram49_rightRows.map Grid.ofRows
private theorem box27031_14_gram49_right_eq : splitChild? row27031Orientation.signs box27031_14_gram49_run0 0 0 0 7 (73916127129659) true = box27031_14_gram49_right := by decide +kernel

private def box27031_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram49_left.bind (run row27031Orientation.signs 15 0xa074a073704374a1a471734173a0a34071407130734173a0a47071407120))).map Grid.toRows)
private def box27031_14_gram50_run0 : Option (Grid 12) := box27031_14_gram50_run0Rows.map Grid.ofRows
private theorem box27031_14_gram50_run0_eq : (box27031_14_gram49_left.bind (run row27031Orientation.signs 15 0xa074a073704374a1a471734173a0a34071407130734173a0a47071407120)) = box27031_14_gram50_run0 := by decide +kernel

private theorem box27031_14_gram50_run : box27031_14_gram49_left.bind (run row27031Orientation.signs 15 0xa074a073704374a1a471734173a0a34071407130734173a0a47071407120) = box27031_14_gram50_run0 :=
  box27031_14_gram50_run0_eq

def box27031_14_gram50 : Tree 12 := .close 15 0xa074a073704374a1a471734173a0a34071407130734173a0a47071407120
private theorem box27031_14_gram50_checked : box27031_14_gram50.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram50_run (by decide +kernel)

private def box27031_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram49_right.bind (run row27031Orientation.signs 9 0x71204230213073a032a0a341a470a2707320))).map Grid.toRows)
private def box27031_14_gram51_run0 : Option (Grid 12) := box27031_14_gram51_run0Rows.map Grid.ofRows
private theorem box27031_14_gram51_run0_eq : (box27031_14_gram49_right.bind (run row27031Orientation.signs 9 0x71204230213073a032a0a341a470a2707320)) = box27031_14_gram51_run0 := by decide +kernel

private theorem box27031_14_gram51_run : box27031_14_gram49_right.bind (run row27031Orientation.signs 9 0x71204230213073a032a0a341a470a2707320) = box27031_14_gram51_run0 :=
  box27031_14_gram51_run0_eq

private def box27031_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram51_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box27031_14_gram51_left : Option (Grid 12) := box27031_14_gram51_leftRows.map Grid.ofRows
private theorem box27031_14_gram51_left_eq : splitChild? row27031Orientation.signs box27031_14_gram51_run0 0 0 4 7 (-73916127129659) false = box27031_14_gram51_left := by decide +kernel

private def box27031_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram51_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box27031_14_gram51_right : Option (Grid 12) := box27031_14_gram51_rightRows.map Grid.ofRows
private theorem box27031_14_gram51_right_eq : splitChild? row27031Orientation.signs box27031_14_gram51_run0 0 0 4 7 (-73916127129659) true = box27031_14_gram51_right := by decide +kernel

private def box27031_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram51_left.bind (run row27031Orientation.signs 3 0x42a7a4707140))).map Grid.toRows)
private def box27031_14_gram52_run0 : Option (Grid 12) := box27031_14_gram52_run0Rows.map Grid.ofRows
private theorem box27031_14_gram52_run0_eq : (box27031_14_gram51_left.bind (run row27031Orientation.signs 3 0x42a7a4707140)) = box27031_14_gram52_run0 := by decide +kernel

private theorem box27031_14_gram52_run : box27031_14_gram51_left.bind (run row27031Orientation.signs 3 0x42a7a4707140) = box27031_14_gram52_run0 :=
  box27031_14_gram52_run0_eq

private def box27031_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram52_run0 0 0 0 10 (-139638479733343) false).map Grid.toRows)
private def box27031_14_gram52_left : Option (Grid 12) := box27031_14_gram52_leftRows.map Grid.ofRows
private theorem box27031_14_gram52_left_eq : splitChild? row27031Orientation.signs box27031_14_gram52_run0 0 0 0 10 (-139638479733343) false = box27031_14_gram52_left := by decide +kernel

private def box27031_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram52_run0 0 0 0 10 (-139638479733343) true).map Grid.toRows)
private def box27031_14_gram52_right : Option (Grid 12) := box27031_14_gram52_rightRows.map Grid.ofRows
private theorem box27031_14_gram52_right_eq : splitChild? row27031Orientation.signs box27031_14_gram52_run0 0 0 0 10 (-139638479733343) true = box27031_14_gram52_right := by decide +kernel

private def box27031_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram52_left.bind (run row27031Orientation.signs 12 0x7042423132a02140a2304230213042a732a0a270a340a430))).map Grid.toRows)
private def box27031_14_gram53_run0 : Option (Grid 12) := box27031_14_gram53_run0Rows.map Grid.ofRows
private theorem box27031_14_gram53_run0_eq : (box27031_14_gram52_left.bind (run row27031Orientation.signs 12 0x7042423132a02140a2304230213042a732a0a270a340a430)) = box27031_14_gram53_run0 := by decide +kernel

private theorem box27031_14_gram53_run : box27031_14_gram52_left.bind (run row27031Orientation.signs 12 0x7042423132a02140a2304230213042a732a0a270a340a430) = box27031_14_gram53_run0 :=
  box27031_14_gram53_run0_eq

def box27031_14_gram53 : Tree 12 := .close 12 0x7042423132a02140a2304230213042a732a0a270a340a430
private theorem box27031_14_gram53_checked : box27031_14_gram53.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram53_run (by decide +kernel)

private def box27031_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram52_right.bind (run row27031Orientation.signs 8 0x714071207143214373a032a0a270a340))).map Grid.toRows)
private def box27031_14_gram54_run0 : Option (Grid 12) := box27031_14_gram54_run0Rows.map Grid.ofRows
private theorem box27031_14_gram54_run0_eq : (box27031_14_gram52_right.bind (run row27031Orientation.signs 8 0x714071207143214373a032a0a270a340)) = box27031_14_gram54_run0 := by decide +kernel

private theorem box27031_14_gram54_run : box27031_14_gram52_right.bind (run row27031Orientation.signs 8 0x714071207143214373a032a0a270a340) = box27031_14_gram54_run0 :=
  box27031_14_gram54_run0_eq

def box27031_14_gram54 : Tree 12 := .close 8 0x714071207143214373a032a0a270a340
private theorem box27031_14_gram54_checked : box27031_14_gram54.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram54_run (by decide +kernel)

def box27031_14_gram52 : Tree 12 := .split 3 0x42a7a4707140 0 10 (-139638479733343) box27031_14_gram53 box27031_14_gram54
private theorem box27031_14_gram52_checked : box27031_14_gram52.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram52_run box27031_14_gram52_left_eq box27031_14_gram52_right_eq box27031_14_gram53_checked box27031_14_gram54_checked

private def box27031_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram51_right.bind (run row27031Orientation.signs 4 0x7043734173407140))).map Grid.toRows)
private def box27031_14_gram55_run0 : Option (Grid 12) := box27031_14_gram55_run0Rows.map Grid.ofRows
private theorem box27031_14_gram55_run0_eq : (box27031_14_gram51_right.bind (run row27031Orientation.signs 4 0x7043734173407140)) = box27031_14_gram55_run0 := by decide +kernel

private theorem box27031_14_gram55_run : box27031_14_gram51_right.bind (run row27031Orientation.signs 4 0x7043734173407140) = box27031_14_gram55_run0 :=
  box27031_14_gram55_run0_eq

def box27031_14_gram55 : Tree 12 := .close 4 0x7043734173407140
private theorem box27031_14_gram55_checked : box27031_14_gram55.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram55_run (by decide +kernel)

def box27031_14_gram51 : Tree 12 := .split 9 0x71204230213073a032a0a341a470a2707320 4 7 (-73916127129659) box27031_14_gram52 box27031_14_gram55
private theorem box27031_14_gram51_checked : box27031_14_gram51.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram51_run box27031_14_gram51_left_eq box27031_14_gram51_right_eq box27031_14_gram52_checked box27031_14_gram55_checked

def box27031_14_gram49 : Tree 12 := .split 3 0xa130a410a310 0 7 (73916127129659) box27031_14_gram50 box27031_14_gram51
private theorem box27031_14_gram49_checked : box27031_14_gram49.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram49_run box27031_14_gram49_left_eq box27031_14_gram49_right_eq box27031_14_gram50_checked box27031_14_gram51_checked

def box27031_14_gram47 : Tree 12 := .split 1 0x7140 0 10 (-162868793736397) box27031_14_gram48 box27031_14_gram49
private theorem box27031_14_gram47_checked : box27031_14_gram47.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram47_run box27031_14_gram47_left_eq box27031_14_gram47_right_eq box27031_14_gram48_checked box27031_14_gram49_checked

def box27031_14_gram3 : Tree 12 := .split 0 0x0 4 7 (-119053892000608) box27031_14_gram4 box27031_14_gram47
private theorem box27031_14_gram3_checked : box27031_14_gram3.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram3_run box27031_14_gram3_left_eq box27031_14_gram3_right_eq box27031_14_gram4_checked box27031_14_gram47_checked

private def box27031_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_14_gram56_run0 : Option (Grid 12) := box27031_14_gram56_run0Rows.map Grid.ofRows
private theorem box27031_14_gram56_run0_eq : (box27031_14_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_14_gram56_run0 := by decide +kernel

private theorem box27031_14_gram56_run : box27031_14_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_14_gram56_run0 :=
  box27031_14_gram56_run0_eq

private def box27031_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram56_run0 0 0 4 7 (-119053892000608) false).map Grid.toRows)
private def box27031_14_gram56_left : Option (Grid 12) := box27031_14_gram56_leftRows.map Grid.ofRows
private theorem box27031_14_gram56_left_eq : splitChild? row27031Orientation.signs box27031_14_gram56_run0 0 0 4 7 (-119053892000608) false = box27031_14_gram56_left := by decide +kernel

private def box27031_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram56_run0 0 0 4 7 (-119053892000608) true).map Grid.toRows)
private def box27031_14_gram56_right : Option (Grid 12) := box27031_14_gram56_rightRows.map Grid.ofRows
private theorem box27031_14_gram56_right_eq : splitChild? row27031Orientation.signs box27031_14_gram56_run0 0 0 4 7 (-119053892000608) true = box27031_14_gram56_right := by decide +kernel

private def box27031_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram56_left.bind (run row27031Orientation.signs 2 0x71947340))).map Grid.toRows)
private def box27031_14_gram57_run0 : Option (Grid 12) := box27031_14_gram57_run0Rows.map Grid.ofRows
private theorem box27031_14_gram57_run0_eq : (box27031_14_gram56_left.bind (run row27031Orientation.signs 2 0x71947340)) = box27031_14_gram57_run0 := by decide +kernel

private theorem box27031_14_gram57_run : box27031_14_gram56_left.bind (run row27031Orientation.signs 2 0x71947340) = box27031_14_gram57_run0 :=
  box27031_14_gram57_run0_eq

private def box27031_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram57_run0 0 0 0 10 (-162868793736397) false).map Grid.toRows)
private def box27031_14_gram57_left : Option (Grid 12) := box27031_14_gram57_leftRows.map Grid.ofRows
private theorem box27031_14_gram57_left_eq : splitChild? row27031Orientation.signs box27031_14_gram57_run0 0 0 0 10 (-162868793736397) false = box27031_14_gram57_left := by decide +kernel

private def box27031_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram57_run0 0 0 0 10 (-162868793736397) true).map Grid.toRows)
private def box27031_14_gram57_right : Option (Grid 12) := box27031_14_gram57_rightRows.map Grid.ofRows
private theorem box27031_14_gram57_right_eq : splitChild? row27031Orientation.signs box27031_14_gram57_run0 0 0 0 10 (-162868793736397) true = box27031_14_gram57_right := by decide +kernel

private def box27031_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram57_left.bind (run row27031Orientation.signs 10 0x5320521032a7a341504154a0a230a130a410a310))).map Grid.toRows)
private def box27031_14_gram58_run0 : Option (Grid 12) := box27031_14_gram58_run0Rows.map Grid.ofRows
private theorem box27031_14_gram58_run0_eq : (box27031_14_gram57_left.bind (run row27031Orientation.signs 10 0x5320521032a7a341504154a0a230a130a410a310)) = box27031_14_gram58_run0 := by decide +kernel

private theorem box27031_14_gram58_run : box27031_14_gram57_left.bind (run row27031Orientation.signs 10 0x5320521032a7a341504154a0a230a130a410a310) = box27031_14_gram58_run0 :=
  box27031_14_gram58_run0_eq

def box27031_14_gram58 : Tree 12 := .close 10 0x5320521032a7a341504154a0a230a130a410a310
private theorem box27031_14_gram58_checked : box27031_14_gram58.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram58_run (by decide +kernel)

private theorem box27031_14_gram59_run : box27031_14_gram57_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram57_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram57_right

private def box27031_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram57_right 0 0 0 7 (164191656871557) false).map Grid.toRows)
private def box27031_14_gram59_left : Option (Grid 12) := box27031_14_gram59_leftRows.map Grid.ofRows
private theorem box27031_14_gram59_left_eq : splitChild? row27031Orientation.signs box27031_14_gram57_right 0 0 0 7 (164191656871557) false = box27031_14_gram59_left := by decide +kernel

private def box27031_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram57_right 0 0 0 7 (164191656871557) true).map Grid.toRows)
private def box27031_14_gram59_right : Option (Grid 12) := box27031_14_gram59_rightRows.map Grid.ofRows
private theorem box27031_14_gram59_right_eq : splitChild? row27031Orientation.signs box27031_14_gram57_right 0 0 0 7 (164191656871557) true = box27031_14_gram59_right := by decide +kernel

private theorem box27031_14_gram60_run : box27031_14_gram59_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram59_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram59_left

private def box27031_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram59_left 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box27031_14_gram60_left : Option (Grid 12) := box27031_14_gram60_leftRows.map Grid.ofRows
private theorem box27031_14_gram60_left_eq : splitChild? row27031Orientation.signs box27031_14_gram59_left 0 0 4 7 (-164191656871557) false = box27031_14_gram60_left := by decide +kernel

private def box27031_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram59_left 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box27031_14_gram60_right : Option (Grid 12) := box27031_14_gram60_rightRows.map Grid.ofRows
private theorem box27031_14_gram60_right_eq : splitChild? row27031Orientation.signs box27031_14_gram59_left 0 0 4 7 (-164191656871557) true = box27031_14_gram60_right := by decide +kernel

private def box27031_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram60_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_14_gram61_run0 : Option (Grid 12) := box27031_14_gram61_run0Rows.map Grid.ofRows
private theorem box27031_14_gram61_run0_eq : (box27031_14_gram60_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_14_gram61_run0 := by decide +kernel

private theorem box27031_14_gram61_run : box27031_14_gram60_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_14_gram61_run0 :=
  box27031_14_gram61_run0_eq

private def box27031_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram61_run0 0 0 0 10 (-139638479733343) false).map Grid.toRows)
private def box27031_14_gram61_left : Option (Grid 12) := box27031_14_gram61_leftRows.map Grid.ofRows
private theorem box27031_14_gram61_left_eq : splitChild? row27031Orientation.signs box27031_14_gram61_run0 0 0 0 10 (-139638479733343) false = box27031_14_gram61_left := by decide +kernel

private def box27031_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram61_run0 0 0 0 10 (-139638479733343) true).map Grid.toRows)
private def box27031_14_gram61_right : Option (Grid 12) := box27031_14_gram61_rightRows.map Grid.ofRows
private theorem box27031_14_gram61_right_eq : splitChild? row27031Orientation.signs box27031_14_gram61_run0 0 0 0 10 (-139638479733343) true = box27031_14_gram61_right := by decide +kernel

private def box27031_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram61_left.bind (run row27031Orientation.signs 1 0xa310))).map Grid.toRows)
private def box27031_14_gram62_run0 : Option (Grid 12) := box27031_14_gram62_run0Rows.map Grid.ofRows
private theorem box27031_14_gram62_run0_eq : (box27031_14_gram61_left.bind (run row27031Orientation.signs 1 0xa310)) = box27031_14_gram62_run0 := by decide +kernel

private theorem box27031_14_gram62_run : box27031_14_gram61_left.bind (run row27031Orientation.signs 1 0xa310) = box27031_14_gram62_run0 :=
  box27031_14_gram62_run0_eq

private def box27031_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram62_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram62_left : Option (Grid 12) := box27031_14_gram62_leftRows.map Grid.ofRows
private theorem box27031_14_gram62_left_eq : splitChild? row27031Orientation.signs box27031_14_gram62_run0 0 0 0 7 (141622774436082) false = box27031_14_gram62_left := by decide +kernel

private def box27031_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram62_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram62_right : Option (Grid 12) := box27031_14_gram62_rightRows.map Grid.ofRows
private theorem box27031_14_gram62_right_eq : splitChild? row27031Orientation.signs box27031_14_gram62_run0 0 0 0 7 (141622774436082) true = box27031_14_gram62_right := by decide +kernel

private def box27031_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram62_left.bind (run row27031Orientation.signs 28 0x9341934091409043937290313240429791439372907292a1a9719341423173a02130429791a4a97132a021a0a430a130a3209174a2707140))).map Grid.toRows)
private def box27031_14_gram63_run0 : Option (Grid 12) := box27031_14_gram63_run0Rows.map Grid.ofRows
private theorem box27031_14_gram63_run0_eq : (box27031_14_gram62_left.bind (run row27031Orientation.signs 28 0x9341934091409043937290313240429791439372907292a1a9719341423173a02130429791a4a97132a021a0a430a130a3209174a2707140)) = box27031_14_gram63_run0 := by decide +kernel

private theorem box27031_14_gram63_run : box27031_14_gram62_left.bind (run row27031Orientation.signs 28 0x9341934091409043937290313240429791439372907292a1a9719341423173a02130429791a4a97132a021a0a430a130a3209174a2707140) = box27031_14_gram63_run0 :=
  box27031_14_gram63_run0_eq

def box27031_14_gram63 : Tree 12 := .close 28 0x9341934091409043937290313240429791439372907292a1a9719341423173a02130429791a4a97132a021a0a430a130a3209174a2707140
private theorem box27031_14_gram63_checked : box27031_14_gram63.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram62_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram63_run (by decide +kernel)

private def box27031_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram62_right.bind (run row27031Orientation.signs 18 0x312021404210429792a1a971423121a0a1302130a3204297917432a0a370a27071307320))).map Grid.toRows)
private def box27031_14_gram64_run0 : Option (Grid 12) := box27031_14_gram64_run0Rows.map Grid.ofRows
private theorem box27031_14_gram64_run0_eq : (box27031_14_gram62_right.bind (run row27031Orientation.signs 18 0x312021404210429792a1a971423121a0a1302130a3204297917432a0a370a27071307320)) = box27031_14_gram64_run0 := by decide +kernel

private theorem box27031_14_gram64_run : box27031_14_gram62_right.bind (run row27031Orientation.signs 18 0x312021404210429792a1a971423121a0a1302130a3204297917432a0a370a27071307320) = box27031_14_gram64_run0 :=
  box27031_14_gram64_run0_eq

def box27031_14_gram64 : Tree 12 := .close 18 0x312021404210429792a1a971423121a0a1302130a3204297917432a0a370a27071307320
private theorem box27031_14_gram64_checked : box27031_14_gram64.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram64_run (by decide +kernel)

def box27031_14_gram62 : Tree 12 := .split 1 0xa310 0 7 (141622774436082) box27031_14_gram63 box27031_14_gram64
private theorem box27031_14_gram62_checked : box27031_14_gram62.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram61_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram62_run box27031_14_gram62_left_eq box27031_14_gram62_right_eq box27031_14_gram63_checked box27031_14_gram64_checked

private def box27031_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram61_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_14_gram65_run0 : Option (Grid 12) := box27031_14_gram65_run0Rows.map Grid.ofRows
private theorem box27031_14_gram65_run0_eq : (box27031_14_gram61_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_14_gram65_run0 := by decide +kernel

private theorem box27031_14_gram65_run : box27031_14_gram61_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_14_gram65_run0 :=
  box27031_14_gram65_run0_eq

private def box27031_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram65_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram65_left : Option (Grid 12) := box27031_14_gram65_leftRows.map Grid.ofRows
private theorem box27031_14_gram65_left_eq : splitChild? row27031Orientation.signs box27031_14_gram65_run0 0 0 0 7 (141622774436082) false = box27031_14_gram65_left := by decide +kernel

private def box27031_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram65_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram65_right : Option (Grid 12) := box27031_14_gram65_rightRows.map Grid.ofRows
private theorem box27031_14_gram65_right_eq : splitChild? row27031Orientation.signs box27031_14_gram65_run0 0 0 0 7 (141622774436082) true = box27031_14_gram65_right := by decide +kernel

private def box27031_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram65_left.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270))).map Grid.toRows)
private def box27031_14_gram66_run0 : Option (Grid 12) := box27031_14_gram66_run0Rows.map Grid.ofRows
private theorem box27031_14_gram66_run0_eq : (box27031_14_gram65_left.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270)) = box27031_14_gram66_run0 := by decide +kernel

private theorem box27031_14_gram66_run : box27031_14_gram65_left.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270) = box27031_14_gram66_run0 :=
  box27031_14_gram66_run0_eq

private def box27031_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram66_run0 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram66_left : Option (Grid 12) := box27031_14_gram66_leftRows.map Grid.ofRows
private theorem box27031_14_gram66_left_eq : splitChild? row27031Orientation.signs box27031_14_gram66_run0 0 0 4 7 (-186760539307032) false = box27031_14_gram66_left := by decide +kernel

private def box27031_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram66_run0 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram66_right : Option (Grid 12) := box27031_14_gram66_rightRows.map Grid.ofRows
private theorem box27031_14_gram66_right_eq : splitChild? row27031Orientation.signs box27031_14_gram66_run0 0 0 4 7 (-186760539307032) true = box27031_14_gram66_right := by decide +kernel

private def box27031_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram66_left.bind (run row27031Orientation.signs 16 0x934191709340914390439372907292a1a9719071934132a07194917473407140))).map Grid.toRows)
private def box27031_14_gram67_run0 : Option (Grid 12) := box27031_14_gram67_run0Rows.map Grid.ofRows
private theorem box27031_14_gram67_run0_eq : (box27031_14_gram66_left.bind (run row27031Orientation.signs 16 0x934191709340914390439372907292a1a9719071934132a07194917473407140)) = box27031_14_gram67_run0 := by decide +kernel

private theorem box27031_14_gram67_run : box27031_14_gram66_left.bind (run row27031Orientation.signs 16 0x934191709340914390439372907292a1a9719071934132a07194917473407140) = box27031_14_gram67_run0 :=
  box27031_14_gram67_run0_eq

def box27031_14_gram67 : Tree 12 := .close 16 0x934191709340914390439372907292a1a9719071934132a07194917473407140
private theorem box27031_14_gram67_checked : box27031_14_gram67.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram67_run (by decide +kernel)

private def box27031_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram66_right.bind (run row27031Orientation.signs 9 0x913093109074907292a1a971934191747140))).map Grid.toRows)
private def box27031_14_gram68_run0 : Option (Grid 12) := box27031_14_gram68_run0Rows.map Grid.ofRows
private theorem box27031_14_gram68_run0_eq : (box27031_14_gram66_right.bind (run row27031Orientation.signs 9 0x913093109074907292a1a971934191747140)) = box27031_14_gram68_run0 := by decide +kernel

private theorem box27031_14_gram68_run : box27031_14_gram66_right.bind (run row27031Orientation.signs 9 0x913093109074907292a1a971934191747140) = box27031_14_gram68_run0 :=
  box27031_14_gram68_run0_eq

def box27031_14_gram68 : Tree 12 := .close 9 0x913093109074907292a1a971934191747140
private theorem box27031_14_gram68_checked : box27031_14_gram68.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram68_run (by decide +kernel)

def box27031_14_gram66 : Tree 12 := .split 5 0xa1302130a32032a0a270 4 7 (-186760539307032) box27031_14_gram67 box27031_14_gram68
private theorem box27031_14_gram66_checked : box27031_14_gram66.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram66_run box27031_14_gram66_left_eq box27031_14_gram66_right_eq box27031_14_gram67_checked box27031_14_gram68_checked

private def box27031_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram65_right.bind (run row27031Orientation.signs 24 0x93419340914090439372907292a1a971934191a490a4a971907132a0a430a1302130a3209174a2703270734071407320))).map Grid.toRows)
private def box27031_14_gram69_run0 : Option (Grid 12) := box27031_14_gram69_run0Rows.map Grid.ofRows
private theorem box27031_14_gram69_run0_eq : (box27031_14_gram65_right.bind (run row27031Orientation.signs 24 0x93419340914090439372907292a1a971934191a490a4a971907132a0a430a1302130a3209174a2703270734071407320)) = box27031_14_gram69_run0 := by decide +kernel

private theorem box27031_14_gram69_run : box27031_14_gram65_right.bind (run row27031Orientation.signs 24 0x93419340914090439372907292a1a971934191a490a4a971907132a0a430a1302130a3209174a2703270734071407320) = box27031_14_gram69_run0 :=
  box27031_14_gram69_run0_eq

def box27031_14_gram69 : Tree 12 := .close 24 0x93419340914090439372907292a1a971934191a490a4a971907132a0a430a1302130a3209174a2703270734071407320
private theorem box27031_14_gram69_checked : box27031_14_gram69.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram69_run (by decide +kernel)

def box27031_14_gram65 : Tree 12 := .split 1 0xa340 0 7 (141622774436082) box27031_14_gram66 box27031_14_gram69
private theorem box27031_14_gram65_checked : box27031_14_gram65.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram65_run box27031_14_gram65_left_eq box27031_14_gram65_right_eq box27031_14_gram66_checked box27031_14_gram69_checked

def box27031_14_gram61 : Tree 12 := .split 2 0xa4977194 0 10 (-139638479733343) box27031_14_gram62 box27031_14_gram65
private theorem box27031_14_gram61_checked : box27031_14_gram61.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram61_run box27031_14_gram61_left_eq box27031_14_gram61_right_eq box27031_14_gram62_checked box27031_14_gram65_checked

private def box27031_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram60_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_14_gram70_run0 : Option (Grid 12) := box27031_14_gram70_run0Rows.map Grid.ofRows
private theorem box27031_14_gram70_run0_eq : (box27031_14_gram60_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_14_gram70_run0 := by decide +kernel

private theorem box27031_14_gram70_run : box27031_14_gram60_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_14_gram70_run0 :=
  box27031_14_gram70_run0_eq

private def box27031_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram70_run0 0 0 0 10 (-139638479733343) false).map Grid.toRows)
private def box27031_14_gram70_left : Option (Grid 12) := box27031_14_gram70_leftRows.map Grid.ofRows
private theorem box27031_14_gram70_left_eq : splitChild? row27031Orientation.signs box27031_14_gram70_run0 0 0 0 10 (-139638479733343) false = box27031_14_gram70_left := by decide +kernel

private def box27031_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram70_run0 0 0 0 10 (-139638479733343) true).map Grid.toRows)
private def box27031_14_gram70_right : Option (Grid 12) := box27031_14_gram70_rightRows.map Grid.ofRows
private theorem box27031_14_gram70_right_eq : splitChild? row27031Orientation.signs box27031_14_gram70_run0 0 0 0 10 (-139638479733343) true = box27031_14_gram70_right := by decide +kernel

private def box27031_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram70_left.bind (run row27031Orientation.signs 14 0x4231213042a732a0a4304230a130a32073a032a0a270a230a410a310))).map Grid.toRows)
private def box27031_14_gram71_run0 : Option (Grid 12) := box27031_14_gram71_run0Rows.map Grid.ofRows
private theorem box27031_14_gram71_run0_eq : (box27031_14_gram70_left.bind (run row27031Orientation.signs 14 0x4231213042a732a0a4304230a130a32073a032a0a270a230a410a310)) = box27031_14_gram71_run0 := by decide +kernel

private theorem box27031_14_gram71_run : box27031_14_gram70_left.bind (run row27031Orientation.signs 14 0x4231213042a732a0a4304230a130a32073a032a0a270a230a410a310) = box27031_14_gram71_run0 :=
  box27031_14_gram71_run0_eq

private def box27031_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram71_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram71_left : Option (Grid 12) := box27031_14_gram71_leftRows.map Grid.ofRows
private theorem box27031_14_gram71_left_eq : splitChild? row27031Orientation.signs box27031_14_gram71_run0 0 0 0 7 (141622774436082) false = box27031_14_gram71_left := by decide +kernel

private def box27031_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram71_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram71_right : Option (Grid 12) := box27031_14_gram71_rightRows.map Grid.ofRows
private theorem box27031_14_gram71_right_eq : splitChild? row27031Orientation.signs box27031_14_gram71_run0 0 0 0 7 (141622774436082) true = box27031_14_gram71_right := by decide +kernel

private def box27031_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram71_left.bind (run row27031Orientation.signs 7 0x429792a4a974a274a941a4704270))).map Grid.toRows)
private def box27031_14_gram72_run0 : Option (Grid 12) := box27031_14_gram72_run0Rows.map Grid.ofRows
private theorem box27031_14_gram72_run0_eq : (box27031_14_gram71_left.bind (run row27031Orientation.signs 7 0x429792a4a974a274a941a4704270)) = box27031_14_gram72_run0 := by decide +kernel

private theorem box27031_14_gram72_run : box27031_14_gram71_left.bind (run row27031Orientation.signs 7 0x429792a4a974a274a941a4704270) = box27031_14_gram72_run0 :=
  box27031_14_gram72_run0_eq

def box27031_14_gram72 : Tree 12 := .close 7 0x429792a4a974a274a941a4704270
private theorem box27031_14_gram72_checked : box27031_14_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram72_run (by decide +kernel)

private def box27031_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram71_right.bind (run row27031Orientation.signs 18 0x214021303210429792a492a1a9714270a430a130a3209174423121a0a270714071307320))).map Grid.toRows)
private def box27031_14_gram73_run0 : Option (Grid 12) := box27031_14_gram73_run0Rows.map Grid.ofRows
private theorem box27031_14_gram73_run0_eq : (box27031_14_gram71_right.bind (run row27031Orientation.signs 18 0x214021303210429792a492a1a9714270a430a130a3209174423121a0a270714071307320)) = box27031_14_gram73_run0 := by decide +kernel

private theorem box27031_14_gram73_run : box27031_14_gram71_right.bind (run row27031Orientation.signs 18 0x214021303210429792a492a1a9714270a430a130a3209174423121a0a270714071307320) = box27031_14_gram73_run0 :=
  box27031_14_gram73_run0_eq

def box27031_14_gram73 : Tree 12 := .close 18 0x214021303210429792a492a1a9714270a430a130a3209174423121a0a270714071307320
private theorem box27031_14_gram73_checked : box27031_14_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram73_run (by decide +kernel)

def box27031_14_gram71 : Tree 12 := .split 14 0x4231213042a732a0a4304230a130a32073a032a0a270a230a410a310 0 7 (141622774436082) box27031_14_gram72 box27031_14_gram73
private theorem box27031_14_gram71_checked : box27031_14_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram71_run box27031_14_gram71_left_eq box27031_14_gram71_right_eq box27031_14_gram72_checked box27031_14_gram73_checked

private def box27031_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram70_right.bind (run row27031Orientation.signs 8 0x213032a04230a32032a0a270a410a310))).map Grid.toRows)
private def box27031_14_gram74_run0 : Option (Grid 12) := box27031_14_gram74_run0Rows.map Grid.ofRows
private theorem box27031_14_gram74_run0_eq : (box27031_14_gram70_right.bind (run row27031Orientation.signs 8 0x213032a04230a32032a0a270a410a310)) = box27031_14_gram74_run0 := by decide +kernel

private theorem box27031_14_gram74_run : box27031_14_gram70_right.bind (run row27031Orientation.signs 8 0x213032a04230a32032a0a270a410a310) = box27031_14_gram74_run0 :=
  box27031_14_gram74_run0_eq

private def box27031_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram74_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram74_left : Option (Grid 12) := box27031_14_gram74_leftRows.map Grid.ofRows
private theorem box27031_14_gram74_left_eq : splitChild? row27031Orientation.signs box27031_14_gram74_run0 0 0 0 7 (141622774436082) false = box27031_14_gram74_left := by decide +kernel

private def box27031_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram74_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram74_right : Option (Grid 12) := box27031_14_gram74_rightRows.map Grid.ofRows
private theorem box27031_14_gram74_right_eq : splitChild? row27031Orientation.signs box27031_14_gram74_run0 0 0 0 7 (141622774436082) true = box27031_14_gram74_right := by decide +kernel

private def box27031_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram74_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_14_gram75_run0 : Option (Grid 12) := box27031_14_gram75_run0Rows.map Grid.ofRows
private theorem box27031_14_gram75_run0_eq : (box27031_14_gram74_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_14_gram75_run0 := by decide +kernel

private theorem box27031_14_gram75_run : box27031_14_gram74_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_14_gram75_run0 :=
  box27031_14_gram75_run0_eq

private def box27031_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram75_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram75_left : Option (Grid 12) := box27031_14_gram75_leftRows.map Grid.ofRows
private theorem box27031_14_gram75_left_eq : splitChild? row27031Orientation.signs box27031_14_gram75_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram75_left := by decide +kernel

private def box27031_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram75_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram75_right : Option (Grid 12) := box27031_14_gram75_rightRows.map Grid.ofRows
private theorem box27031_14_gram75_right_eq : splitChild? row27031Orientation.signs box27031_14_gram75_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram75_right := by decide +kernel

private def box27031_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram75_left.bind (run row27031Orientation.signs 15 0xa094a9749074907292a1a971a4707140a430a13071309174a37073407140))).map Grid.toRows)
private def box27031_14_gram76_run0 : Option (Grid 12) := box27031_14_gram76_run0Rows.map Grid.ofRows
private theorem box27031_14_gram76_run0_eq : (box27031_14_gram75_left.bind (run row27031Orientation.signs 15 0xa094a9749074907292a1a971a4707140a430a13071309174a37073407140)) = box27031_14_gram76_run0 := by decide +kernel

private theorem box27031_14_gram76_run : box27031_14_gram75_left.bind (run row27031Orientation.signs 15 0xa094a9749074907292a1a971a4707140a430a13071309174a37073407140) = box27031_14_gram76_run0 :=
  box27031_14_gram76_run0_eq

def box27031_14_gram76 : Tree 12 := .close 15 0xa094a9749074907292a1a971a4707140a430a13071309174a37073407140
private theorem box27031_14_gram76_checked : box27031_14_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram75_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram76_run (by decide +kernel)

private def box27031_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram75_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_14_gram77_run0 : Option (Grid 12) := box27031_14_gram77_run0Rows.map Grid.ofRows
private theorem box27031_14_gram77_run0_eq : (box27031_14_gram75_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_14_gram77_run0 := by decide +kernel

private theorem box27031_14_gram77_run : box27031_14_gram75_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_14_gram77_run0 :=
  box27031_14_gram77_run0_eq

def box27031_14_gram77 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_14_gram77_checked : box27031_14_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram77_run (by decide +kernel)

def box27031_14_gram75 : Tree 12 := .split 1 0xa270 4 7 (-141622774436083) box27031_14_gram76 box27031_14_gram77
private theorem box27031_14_gram75_checked : box27031_14_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram75_run box27031_14_gram75_left_eq box27031_14_gram75_right_eq box27031_14_gram76_checked box27031_14_gram77_checked

private def box27031_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram74_right.bind (run row27031Orientation.signs 8 0xa430a320423132a021a0a370a2707320))).map Grid.toRows)
private def box27031_14_gram78_run0 : Option (Grid 12) := box27031_14_gram78_run0Rows.map Grid.ofRows
private theorem box27031_14_gram78_run0_eq : (box27031_14_gram74_right.bind (run row27031Orientation.signs 8 0xa430a320423132a021a0a370a2707320)) = box27031_14_gram78_run0 := by decide +kernel

private theorem box27031_14_gram78_run : box27031_14_gram74_right.bind (run row27031Orientation.signs 8 0xa430a320423132a021a0a370a2707320) = box27031_14_gram78_run0 :=
  box27031_14_gram78_run0_eq

private def box27031_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram78_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram78_left : Option (Grid 12) := box27031_14_gram78_leftRows.map Grid.ofRows
private theorem box27031_14_gram78_left_eq : splitChild? row27031Orientation.signs box27031_14_gram78_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram78_left := by decide +kernel

private def box27031_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram78_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram78_right : Option (Grid 12) := box27031_14_gram78_rightRows.map Grid.ofRows
private theorem box27031_14_gram78_right_eq : splitChild? row27031Orientation.signs box27031_14_gram78_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram78_right := by decide +kernel

private def box27031_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram78_left.bind (run row27031Orientation.signs 9 0x7240429792a1a971a1307194917442707140))).map Grid.toRows)
private def box27031_14_gram79_run0 : Option (Grid 12) := box27031_14_gram79_run0Rows.map Grid.ofRows
private theorem box27031_14_gram79_run0_eq : (box27031_14_gram78_left.bind (run row27031Orientation.signs 9 0x7240429792a1a971a1307194917442707140)) = box27031_14_gram79_run0 := by decide +kernel

private theorem box27031_14_gram79_run : box27031_14_gram78_left.bind (run row27031Orientation.signs 9 0x7240429792a1a971a1307194917442707140) = box27031_14_gram79_run0 :=
  box27031_14_gram79_run0_eq

def box27031_14_gram79 : Tree 12 := .close 9 0x7240429792a1a971a1307194917442707140
private theorem box27031_14_gram79_checked : box27031_14_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram78_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram79_run (by decide +kernel)

private def box27031_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram78_right.bind (run row27031Orientation.signs 7 0x209792a490a4a974907442a0a470))).map Grid.toRows)
private def box27031_14_gram80_run0 : Option (Grid 12) := box27031_14_gram80_run0Rows.map Grid.ofRows
private theorem box27031_14_gram80_run0_eq : (box27031_14_gram78_right.bind (run row27031Orientation.signs 7 0x209792a490a4a974907442a0a470)) = box27031_14_gram80_run0 := by decide +kernel

private theorem box27031_14_gram80_run : box27031_14_gram78_right.bind (run row27031Orientation.signs 7 0x209792a490a4a974907442a0a470) = box27031_14_gram80_run0 :=
  box27031_14_gram80_run0_eq

def box27031_14_gram80 : Tree 12 := .close 7 0x209792a490a4a974907442a0a470
private theorem box27031_14_gram80_checked : box27031_14_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram80_run (by decide +kernel)

def box27031_14_gram78 : Tree 12 := .split 8 0xa430a320423132a021a0a370a2707320 4 7 (-141622774436083) box27031_14_gram79 box27031_14_gram80
private theorem box27031_14_gram78_checked : box27031_14_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram78_run box27031_14_gram78_left_eq box27031_14_gram78_right_eq box27031_14_gram79_checked box27031_14_gram80_checked

def box27031_14_gram74 : Tree 12 := .split 8 0x213032a04230a32032a0a270a410a310 0 7 (141622774436082) box27031_14_gram75 box27031_14_gram78
private theorem box27031_14_gram74_checked : box27031_14_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram70_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram74_run box27031_14_gram74_left_eq box27031_14_gram74_right_eq box27031_14_gram75_checked box27031_14_gram78_checked

def box27031_14_gram70 : Tree 12 := .split 2 0x91747140 0 10 (-139638479733343) box27031_14_gram71 box27031_14_gram74
private theorem box27031_14_gram70_checked : box27031_14_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram70_run box27031_14_gram70_left_eq box27031_14_gram70_right_eq box27031_14_gram71_checked box27031_14_gram74_checked

def box27031_14_gram60 : Tree 12 := .split 0 0x0 4 7 (-164191656871557) box27031_14_gram61 box27031_14_gram70
private theorem box27031_14_gram60_checked : box27031_14_gram60.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram60_run box27031_14_gram60_left_eq box27031_14_gram60_right_eq box27031_14_gram61_checked box27031_14_gram70_checked

private def box27031_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram59_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_14_gram81_run0 : Option (Grid 12) := box27031_14_gram81_run0Rows.map Grid.ofRows
private theorem box27031_14_gram81_run0_eq : (box27031_14_gram59_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_14_gram81_run0 := by decide +kernel

private theorem box27031_14_gram81_run : box27031_14_gram59_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_14_gram81_run0 :=
  box27031_14_gram81_run0_eq

private def box27031_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram81_run0 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box27031_14_gram81_left : Option (Grid 12) := box27031_14_gram81_leftRows.map Grid.ofRows
private theorem box27031_14_gram81_left_eq : splitChild? row27031Orientation.signs box27031_14_gram81_run0 0 0 4 7 (-164191656871557) false = box27031_14_gram81_left := by decide +kernel

private def box27031_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram81_run0 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box27031_14_gram81_right : Option (Grid 12) := box27031_14_gram81_rightRows.map Grid.ofRows
private theorem box27031_14_gram81_right_eq : splitChild? row27031Orientation.signs box27031_14_gram81_run0 0 0 4 7 (-164191656871557) true = box27031_14_gram81_right := by decide +kernel

private def box27031_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram81_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_14_gram82_run0 : Option (Grid 12) := box27031_14_gram82_run0Rows.map Grid.ofRows
private theorem box27031_14_gram82_run0_eq : (box27031_14_gram81_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_14_gram82_run0 := by decide +kernel

private theorem box27031_14_gram82_run : box27031_14_gram81_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_14_gram82_run0 :=
  box27031_14_gram82_run0_eq

def box27031_14_gram82 : Tree 12 := .close 1 0x7043
private theorem box27031_14_gram82_checked : box27031_14_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram81_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram82_run (by decide +kernel)

private def box27031_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram81_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_14_gram83_run0 : Option (Grid 12) := box27031_14_gram83_run0Rows.map Grid.ofRows
private theorem box27031_14_gram83_run0_eq : (box27031_14_gram81_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_14_gram83_run0 := by decide +kernel

private theorem box27031_14_gram83_run : box27031_14_gram81_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_14_gram83_run0 :=
  box27031_14_gram83_run0_eq

private def box27031_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram83_run0 0 0 0 10 (-139638479733343) false).map Grid.toRows)
private def box27031_14_gram83_left : Option (Grid 12) := box27031_14_gram83_leftRows.map Grid.ofRows
private theorem box27031_14_gram83_left_eq : splitChild? row27031Orientation.signs box27031_14_gram83_run0 0 0 0 10 (-139638479733343) false = box27031_14_gram83_left := by decide +kernel

private def box27031_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram83_run0 0 0 0 10 (-139638479733343) true).map Grid.toRows)
private def box27031_14_gram83_right : Option (Grid 12) := box27031_14_gram83_rightRows.map Grid.ofRows
private theorem box27031_14_gram83_right_eq : splitChild? row27031Orientation.signs box27031_14_gram83_run0 0 0 0 10 (-139638479733343) true = box27031_14_gram83_right := by decide +kernel

private def box27031_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram83_left.bind (run row27031Orientation.signs 21 0x40212140429792a1a97142312130421091a4a97432a021a0a430a230a1302130a32032a0a270a410a310))).map Grid.toRows)
private def box27031_14_gram84_run0 : Option (Grid 12) := box27031_14_gram84_run0Rows.map Grid.ofRows
private theorem box27031_14_gram84_run0_eq : (box27031_14_gram83_left.bind (run row27031Orientation.signs 21 0x40212140429792a1a97142312130421091a4a97432a021a0a430a230a1302130a32032a0a270a410a310)) = box27031_14_gram84_run0 := by decide +kernel

private theorem box27031_14_gram84_run : box27031_14_gram83_left.bind (run row27031Orientation.signs 21 0x40212140429792a1a97142312130421091a4a97432a021a0a430a230a1302130a32032a0a270a410a310) = box27031_14_gram84_run0 :=
  box27031_14_gram84_run0_eq

def box27031_14_gram84 : Tree 12 := .close 21 0x40212140429792a1a97142312130421091a4a97432a021a0a430a230a1302130a32032a0a270a410a310
private theorem box27031_14_gram84_checked : box27031_14_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram83_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram84_run (by decide +kernel)

private def box27031_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram83_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310))).map Grid.toRows)
private def box27031_14_gram85_run0 : Option (Grid 12) := box27031_14_gram85_run0Rows.map Grid.ofRows
private theorem box27031_14_gram85_run0_eq : (box27031_14_gram83_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310)) = box27031_14_gram85_run0 := by decide +kernel

private theorem box27031_14_gram85_run : box27031_14_gram83_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310) = box27031_14_gram85_run0 :=
  box27031_14_gram85_run0_eq

private def box27031_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram85_run0 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box27031_14_gram85_left : Option (Grid 12) := box27031_14_gram85_leftRows.map Grid.ofRows
private theorem box27031_14_gram85_left_eq : splitChild? row27031Orientation.signs box27031_14_gram85_run0 0 0 0 7 (186760539307031) false = box27031_14_gram85_left := by decide +kernel

private def box27031_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram85_run0 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box27031_14_gram85_right : Option (Grid 12) := box27031_14_gram85_rightRows.map Grid.ofRows
private theorem box27031_14_gram85_right_eq : splitChild? row27031Orientation.signs box27031_14_gram85_run0 0 0 0 7 (186760539307031) true = box27031_14_gram85_right := by decide +kernel

private def box27031_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram85_left.bind (run row27031Orientation.signs 10 0x42312130421032a021a0a130a3209174a2707140))).map Grid.toRows)
private def box27031_14_gram86_run0 : Option (Grid 12) := box27031_14_gram86_run0Rows.map Grid.ofRows
private theorem box27031_14_gram86_run0_eq : (box27031_14_gram85_left.bind (run row27031Orientation.signs 10 0x42312130421032a021a0a130a3209174a2707140)) = box27031_14_gram86_run0 := by decide +kernel

private theorem box27031_14_gram86_run : box27031_14_gram85_left.bind (run row27031Orientation.signs 10 0x42312130421032a021a0a130a3209174a2707140) = box27031_14_gram86_run0 :=
  box27031_14_gram86_run0_eq

private def box27031_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram86_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram86_left : Option (Grid 12) := box27031_14_gram86_leftRows.map Grid.ofRows
private theorem box27031_14_gram86_left_eq : splitChild? row27031Orientation.signs box27031_14_gram86_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram86_left := by decide +kernel

private def box27031_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram86_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram86_right : Option (Grid 12) := box27031_14_gram86_rightRows.map Grid.ofRows
private theorem box27031_14_gram86_right_eq : splitChild? row27031Orientation.signs box27031_14_gram86_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram86_right := by decide +kernel

private def box27031_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram86_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140))).map Grid.toRows)
private def box27031_14_gram87_run0 : Option (Grid 12) := box27031_14_gram87_run0Rows.map Grid.ofRows
private theorem box27031_14_gram87_run0_eq : (box27031_14_gram86_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140)) = box27031_14_gram87_run0 := by decide +kernel

private theorem box27031_14_gram87_run : box27031_14_gram86_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140) = box27031_14_gram87_run0 :=
  box27031_14_gram87_run0_eq

def box27031_14_gram87 : Tree 12 := .close 9 0x421042972197917492a1a971719491747140
private theorem box27031_14_gram87_checked : box27031_14_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram86_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram87_run (by decide +kernel)

private def box27031_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram86_right.bind (run row27031Orientation.signs 12 0x42104297214392a1a97132404297917492a1a97142707140))).map Grid.toRows)
private def box27031_14_gram88_run0 : Option (Grid 12) := box27031_14_gram88_run0Rows.map Grid.ofRows
private theorem box27031_14_gram88_run0_eq : (box27031_14_gram86_right.bind (run row27031Orientation.signs 12 0x42104297214392a1a97132404297917492a1a97142707140)) = box27031_14_gram88_run0 := by decide +kernel

private theorem box27031_14_gram88_run : box27031_14_gram86_right.bind (run row27031Orientation.signs 12 0x42104297214392a1a97132404297917492a1a97142707140) = box27031_14_gram88_run0 :=
  box27031_14_gram88_run0_eq

def box27031_14_gram88 : Tree 12 := .close 12 0x42104297214392a1a97132404297917492a1a97142707140
private theorem box27031_14_gram88_checked : box27031_14_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram88_run (by decide +kernel)

def box27031_14_gram86 : Tree 12 := .split 10 0x42312130421032a021a0a130a3209174a2707140 4 7 (-141622774436083) box27031_14_gram87 box27031_14_gram88
private theorem box27031_14_gram86_checked : box27031_14_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram85_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram86_run box27031_14_gram86_left_eq box27031_14_gram86_right_eq box27031_14_gram87_checked box27031_14_gram88_checked

private def box27031_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram85_right.bind (run row27031Orientation.signs 27 0x4210429792a42143743242313240a4302130a4204210429792a1a971423132a0a1302130a3204210917432a021a0a370a27071307320))).map Grid.toRows)
private def box27031_14_gram89_run0 : Option (Grid 12) := box27031_14_gram89_run0Rows.map Grid.ofRows
private theorem box27031_14_gram89_run0_eq : (box27031_14_gram85_right.bind (run row27031Orientation.signs 27 0x4210429792a42143743242313240a4302130a4204210429792a1a971423132a0a1302130a3204210917432a021a0a370a27071307320)) = box27031_14_gram89_run0 := by decide +kernel

private theorem box27031_14_gram89_run : box27031_14_gram85_right.bind (run row27031Orientation.signs 27 0x4210429792a42143743242313240a4302130a4204210429792a1a971423132a0a1302130a3204210917432a021a0a370a27071307320) = box27031_14_gram89_run0 :=
  box27031_14_gram89_run0_eq

def box27031_14_gram89 : Tree 12 := .close 27 0x4210429792a42143743242313240a4302130a4204210429792a1a971423132a0a1302130a3204210917432a021a0a370a27071307320
private theorem box27031_14_gram89_checked : box27031_14_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram85_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram89_run (by decide +kernel)

def box27031_14_gram85 : Tree 12 := .split 4 0x213032a0a410a310 0 7 (186760539307031) box27031_14_gram86 box27031_14_gram89
private theorem box27031_14_gram85_checked : box27031_14_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram83_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram85_run box27031_14_gram85_left_eq box27031_14_gram85_right_eq box27031_14_gram86_checked box27031_14_gram89_checked

def box27031_14_gram83 : Tree 12 := .split 1 0x7140 0 10 (-139638479733343) box27031_14_gram84 box27031_14_gram85
private theorem box27031_14_gram83_checked : box27031_14_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram81_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram83_run box27031_14_gram83_left_eq box27031_14_gram83_right_eq box27031_14_gram84_checked box27031_14_gram85_checked

def box27031_14_gram81 : Tree 12 := .split 1 0x7320 4 7 (-164191656871557) box27031_14_gram82 box27031_14_gram83
private theorem box27031_14_gram81_checked : box27031_14_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram81_run box27031_14_gram81_left_eq box27031_14_gram81_right_eq box27031_14_gram82_checked box27031_14_gram83_checked

def box27031_14_gram59 : Tree 12 := .split 0 0x0 0 7 (164191656871557) box27031_14_gram60 box27031_14_gram81
private theorem box27031_14_gram59_checked : box27031_14_gram59.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram59_run box27031_14_gram59_left_eq box27031_14_gram59_right_eq box27031_14_gram60_checked box27031_14_gram81_checked

def box27031_14_gram57 : Tree 12 := .split 2 0x71947340 0 10 (-162868793736397) box27031_14_gram58 box27031_14_gram59
private theorem box27031_14_gram57_checked : box27031_14_gram57.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram57_run box27031_14_gram57_left_eq box27031_14_gram57_right_eq box27031_14_gram58_checked box27031_14_gram59_checked

private theorem box27031_14_gram90_run : box27031_14_gram56_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram56_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram56_right

private def box27031_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram56_right 0 0 0 10 (-162868793736397) false).map Grid.toRows)
private def box27031_14_gram90_left : Option (Grid 12) := box27031_14_gram90_leftRows.map Grid.ofRows
private theorem box27031_14_gram90_left_eq : splitChild? row27031Orientation.signs box27031_14_gram56_right 0 0 0 10 (-162868793736397) false = box27031_14_gram90_left := by decide +kernel

private def box27031_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram56_right 0 0 0 10 (-162868793736397) true).map Grid.toRows)
private def box27031_14_gram90_right : Option (Grid 12) := box27031_14_gram90_rightRows.map Grid.ofRows
private theorem box27031_14_gram90_right_eq : splitChild? row27031Orientation.signs box27031_14_gram56_right 0 0 0 10 (-162868793736397) true = box27031_14_gram90_right := by decide +kernel

private def box27031_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram90_left.bind (run row27031Orientation.signs 12 0x5320521032a7a341504154a073a0a230a130a320a410a310))).map Grid.toRows)
private def box27031_14_gram91_run0 : Option (Grid 12) := box27031_14_gram91_run0Rows.map Grid.ofRows
private theorem box27031_14_gram91_run0_eq : (box27031_14_gram90_left.bind (run row27031Orientation.signs 12 0x5320521032a7a341504154a073a0a230a130a320a410a310)) = box27031_14_gram91_run0 := by decide +kernel

private theorem box27031_14_gram91_run : box27031_14_gram90_left.bind (run row27031Orientation.signs 12 0x5320521032a7a341504154a073a0a230a130a320a410a310) = box27031_14_gram91_run0 :=
  box27031_14_gram91_run0_eq

def box27031_14_gram91 : Tree 12 := .close 12 0x5320521032a7a341504154a073a0a230a130a320a410a310
private theorem box27031_14_gram91_checked : box27031_14_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram91_run (by decide +kernel)

private def box27031_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram90_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_14_gram92_run0 : Option (Grid 12) := box27031_14_gram92_run0Rows.map Grid.ofRows
private theorem box27031_14_gram92_run0_eq : (box27031_14_gram90_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_14_gram92_run0 := by decide +kernel

private theorem box27031_14_gram92_run : box27031_14_gram90_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_14_gram92_run0 :=
  box27031_14_gram92_run0_eq

private def box27031_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram92_run0 0 0 0 7 (164191656871557) false).map Grid.toRows)
private def box27031_14_gram92_left : Option (Grid 12) := box27031_14_gram92_leftRows.map Grid.ofRows
private theorem box27031_14_gram92_left_eq : splitChild? row27031Orientation.signs box27031_14_gram92_run0 0 0 0 7 (164191656871557) false = box27031_14_gram92_left := by decide +kernel

private def box27031_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram92_run0 0 0 0 7 (164191656871557) true).map Grid.toRows)
private def box27031_14_gram92_right : Option (Grid 12) := box27031_14_gram92_rightRows.map Grid.ofRows
private theorem box27031_14_gram92_right_eq : splitChild? row27031Orientation.signs box27031_14_gram92_run0 0 0 0 7 (164191656871557) true = box27031_14_gram92_right := by decide +kernel

private def box27031_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram92_left.bind (run row27031Orientation.signs 2 0x7120a270))).map Grid.toRows)
private def box27031_14_gram93_run0 : Option (Grid 12) := box27031_14_gram93_run0Rows.map Grid.ofRows
private theorem box27031_14_gram93_run0_eq : (box27031_14_gram92_left.bind (run row27031Orientation.signs 2 0x7120a270)) = box27031_14_gram93_run0 := by decide +kernel

private theorem box27031_14_gram93_run : box27031_14_gram92_left.bind (run row27031Orientation.signs 2 0x7120a270) = box27031_14_gram93_run0 :=
  box27031_14_gram93_run0_eq

private def box27031_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram93_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box27031_14_gram93_left : Option (Grid 12) := box27031_14_gram93_leftRows.map Grid.ofRows
private theorem box27031_14_gram93_left_eq : splitChild? row27031Orientation.signs box27031_14_gram93_run0 0 0 4 7 (-73916127129659) false = box27031_14_gram93_left := by decide +kernel

private def box27031_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram93_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box27031_14_gram93_right : Option (Grid 12) := box27031_14_gram93_rightRows.map Grid.ofRows
private theorem box27031_14_gram93_right_eq : splitChild? row27031Orientation.signs box27031_14_gram93_run0 0 0 4 7 (-73916127129659) true = box27031_14_gram93_right := by decide +kernel

private theorem box27031_14_gram94_run : box27031_14_gram93_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram93_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram93_left

private def box27031_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram93_left 0 0 0 10 (-139638479733343) false).map Grid.toRows)
private def box27031_14_gram94_left : Option (Grid 12) := box27031_14_gram94_leftRows.map Grid.ofRows
private theorem box27031_14_gram94_left_eq : splitChild? row27031Orientation.signs box27031_14_gram93_left 0 0 0 10 (-139638479733343) false = box27031_14_gram94_left := by decide +kernel

private def box27031_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram93_left 0 0 0 10 (-139638479733343) true).map Grid.toRows)
private def box27031_14_gram94_right : Option (Grid 12) := box27031_14_gram94_rightRows.map Grid.ofRows
private theorem box27031_14_gram94_right_eq : splitChild? row27031Orientation.signs box27031_14_gram93_left 0 0 0 10 (-139638479733343) true = box27031_14_gram94_right := by decide +kernel

private def box27031_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram94_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310))).map Grid.toRows)
private def box27031_14_gram95_run0 : Option (Grid 12) := box27031_14_gram95_run0Rows.map Grid.ofRows
private theorem box27031_14_gram95_run0_eq : (box27031_14_gram94_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310)) = box27031_14_gram95_run0 := by decide +kernel

private theorem box27031_14_gram95_run : box27031_14_gram94_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310) = box27031_14_gram95_run0 :=
  box27031_14_gram95_run0_eq

def box27031_14_gram95 : Tree 12 := .close 11 0x432132a0427042302130a32042a732a0a470a230a310
private theorem box27031_14_gram95_checked : box27031_14_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram94_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram95_run (by decide +kernel)

private def box27031_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram94_right.bind (run row27031Orientation.signs 13 0x40727042423132a0a23042302130a32042a7a34132a0a470a270))).map Grid.toRows)
private def box27031_14_gram96_run0 : Option (Grid 12) := box27031_14_gram96_run0Rows.map Grid.ofRows
private theorem box27031_14_gram96_run0_eq : (box27031_14_gram94_right.bind (run row27031Orientation.signs 13 0x40727042423132a0a23042302130a32042a7a34132a0a470a270)) = box27031_14_gram96_run0 := by decide +kernel

private theorem box27031_14_gram96_run : box27031_14_gram94_right.bind (run row27031Orientation.signs 13 0x40727042423132a0a23042302130a32042a7a34132a0a470a270) = box27031_14_gram96_run0 :=
  box27031_14_gram96_run0_eq

def box27031_14_gram96 : Tree 12 := .close 13 0x40727042423132a0a23042302130a32042a7a34132a0a470a270
private theorem box27031_14_gram96_checked : box27031_14_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram94_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram96_run (by decide +kernel)

def box27031_14_gram94 : Tree 12 := .split 0 0x0 0 10 (-139638479733343) box27031_14_gram95 box27031_14_gram96
private theorem box27031_14_gram94_checked : box27031_14_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram94_run box27031_14_gram94_left_eq box27031_14_gram94_right_eq box27031_14_gram95_checked box27031_14_gram96_checked

private def box27031_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram93_right.bind (run row27031Orientation.signs 10 0x721021a7a17371437340a23073a0a340a4707140))).map Grid.toRows)
private def box27031_14_gram97_run0 : Option (Grid 12) := box27031_14_gram97_run0Rows.map Grid.ofRows
private theorem box27031_14_gram97_run0_eq : (box27031_14_gram93_right.bind (run row27031Orientation.signs 10 0x721021a7a17371437340a23073a0a340a4707140)) = box27031_14_gram97_run0 := by decide +kernel

private theorem box27031_14_gram97_run : box27031_14_gram93_right.bind (run row27031Orientation.signs 10 0x721021a7a17371437340a23073a0a340a4707140) = box27031_14_gram97_run0 :=
  box27031_14_gram97_run0_eq

def box27031_14_gram97 : Tree 12 := .close 10 0x721021a7a17371437340a23073a0a340a4707140
private theorem box27031_14_gram97_checked : box27031_14_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram97_run (by decide +kernel)

def box27031_14_gram93 : Tree 12 := .split 2 0x7120a270 4 7 (-73916127129659) box27031_14_gram94 box27031_14_gram97
private theorem box27031_14_gram93_checked : box27031_14_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram93_run box27031_14_gram93_left_eq box27031_14_gram93_right_eq box27031_14_gram94_checked box27031_14_gram97_checked

private def box27031_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram92_right.bind (run row27031Orientation.signs 8 0x4230213032a0a341a130a320a2707320))).map Grid.toRows)
private def box27031_14_gram98_run0 : Option (Grid 12) := box27031_14_gram98_run0Rows.map Grid.ofRows
private theorem box27031_14_gram98_run0_eq : (box27031_14_gram92_right.bind (run row27031Orientation.signs 8 0x4230213032a0a341a130a320a2707320)) = box27031_14_gram98_run0 := by decide +kernel

private theorem box27031_14_gram98_run : box27031_14_gram92_right.bind (run row27031Orientation.signs 8 0x4230213032a0a341a130a320a2707320) = box27031_14_gram98_run0 :=
  box27031_14_gram98_run0_eq

private def box27031_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram98_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box27031_14_gram98_left : Option (Grid 12) := box27031_14_gram98_leftRows.map Grid.ofRows
private theorem box27031_14_gram98_left_eq : splitChild? row27031Orientation.signs box27031_14_gram98_run0 0 0 4 7 (-73916127129659) false = box27031_14_gram98_left := by decide +kernel

private def box27031_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram98_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box27031_14_gram98_right : Option (Grid 12) := box27031_14_gram98_rightRows.map Grid.ofRows
private theorem box27031_14_gram98_right_eq : splitChild? row27031Orientation.signs box27031_14_gram98_run0 0 0 4 7 (-73916127129659) true = box27031_14_gram98_right := by decide +kernel

private theorem box27031_14_gram99_run : box27031_14_gram98_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram98_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram98_left

private def box27031_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram98_left 0 0 0 10 (-139638479733343) false).map Grid.toRows)
private def box27031_14_gram99_left : Option (Grid 12) := box27031_14_gram99_leftRows.map Grid.ofRows
private theorem box27031_14_gram99_left_eq : splitChild? row27031Orientation.signs box27031_14_gram98_left 0 0 0 10 (-139638479733343) false = box27031_14_gram99_left := by decide +kernel

private def box27031_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram98_left 0 0 0 10 (-139638479733343) true).map Grid.toRows)
private def box27031_14_gram99_right : Option (Grid 12) := box27031_14_gram99_rightRows.map Grid.ofRows
private theorem box27031_14_gram99_right_eq : splitChild? row27031Orientation.signs box27031_14_gram98_left 0 0 0 10 (-139638479733343) true = box27031_14_gram99_right := by decide +kernel

private def box27031_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram99_left.bind (run row27031Orientation.signs 11 0x4321214042a7423132a021a0a430a230a320a410a310))).map Grid.toRows)
private def box27031_14_gram100_run0 : Option (Grid 12) := box27031_14_gram100_run0Rows.map Grid.ofRows
private theorem box27031_14_gram100_run0_eq : (box27031_14_gram99_left.bind (run row27031Orientation.signs 11 0x4321214042a7423132a021a0a430a230a320a410a310)) = box27031_14_gram100_run0 := by decide +kernel

private theorem box27031_14_gram100_run : box27031_14_gram99_left.bind (run row27031Orientation.signs 11 0x4321214042a7423132a021a0a430a230a320a410a310) = box27031_14_gram100_run0 :=
  box27031_14_gram100_run0_eq

def box27031_14_gram100 : Tree 12 := .close 11 0x4321214042a7423132a021a0a430a230a320a410a310
private theorem box27031_14_gram100_checked : box27031_14_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram99_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram100_run (by decide +kernel)

private def box27031_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram99_right.bind (run row27031Orientation.signs 5 0xa130a320a270a410a310))).map Grid.toRows)
private def box27031_14_gram101_run0 : Option (Grid 12) := box27031_14_gram101_run0Rows.map Grid.ofRows
private theorem box27031_14_gram101_run0_eq : (box27031_14_gram99_right.bind (run row27031Orientation.signs 5 0xa130a320a270a410a310)) = box27031_14_gram101_run0 := by decide +kernel

private theorem box27031_14_gram101_run : box27031_14_gram99_right.bind (run row27031Orientation.signs 5 0xa130a320a270a410a310) = box27031_14_gram101_run0 :=
  box27031_14_gram101_run0_eq

private def box27031_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram101_run0 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box27031_14_gram101_left : Option (Grid 12) := box27031_14_gram101_leftRows.map Grid.ofRows
private theorem box27031_14_gram101_left_eq : splitChild? row27031Orientation.signs box27031_14_gram101_run0 0 0 0 7 (186760539307031) false = box27031_14_gram101_left := by decide +kernel

private def box27031_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram101_run0 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box27031_14_gram101_right : Option (Grid 12) := box27031_14_gram101_rightRows.map Grid.ofRows
private theorem box27031_14_gram101_right_eq : splitChild? row27031Orientation.signs box27031_14_gram101_run0 0 0 0 7 (186760539307031) true = box27031_14_gram101_right := by decide +kernel

private def box27031_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram101_left.bind (run row27031Orientation.signs 20 0xa974a94292a1a97174a042a0a470a270a13071302130a4109174a074a43173a032a0a37073407140))).map Grid.toRows)
private def box27031_14_gram102_run0 : Option (Grid 12) := box27031_14_gram102_run0Rows.map Grid.ofRows
private theorem box27031_14_gram102_run0_eq : (box27031_14_gram101_left.bind (run row27031Orientation.signs 20 0xa974a94292a1a97174a042a0a470a270a13071302130a4109174a074a43173a032a0a37073407140)) = box27031_14_gram102_run0 := by decide +kernel

private theorem box27031_14_gram102_run : box27031_14_gram101_left.bind (run row27031Orientation.signs 20 0xa974a94292a1a97174a042a0a470a270a13071302130a4109174a074a43173a032a0a37073407140) = box27031_14_gram102_run0 :=
  box27031_14_gram102_run0_eq

def box27031_14_gram102 : Tree 12 := .close 20 0xa974a94292a1a97174a042a0a470a270a13071302130a4109174a074a43173a032a0a37073407140
private theorem box27031_14_gram102_checked : box27031_14_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram101_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram102_run (by decide +kernel)

private def box27031_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram101_right.bind (run row27031Orientation.signs 25 0x2140213032104297214332407420429792a14210a97491744231a430a13071302130a32073a032a021a0a370a27071407320))).map Grid.toRows)
private def box27031_14_gram103_run0 : Option (Grid 12) := box27031_14_gram103_run0Rows.map Grid.ofRows
private theorem box27031_14_gram103_run0_eq : (box27031_14_gram101_right.bind (run row27031Orientation.signs 25 0x2140213032104297214332407420429792a14210a97491744231a430a13071302130a32073a032a021a0a370a27071407320)) = box27031_14_gram103_run0 := by decide +kernel

private theorem box27031_14_gram103_run : box27031_14_gram101_right.bind (run row27031Orientation.signs 25 0x2140213032104297214332407420429792a14210a97491744231a430a13071302130a32073a032a021a0a370a27071407320) = box27031_14_gram103_run0 :=
  box27031_14_gram103_run0_eq

def box27031_14_gram103 : Tree 12 := .close 25 0x2140213032104297214332407420429792a14210a97491744231a430a13071302130a32073a032a021a0a370a27071407320
private theorem box27031_14_gram103_checked : box27031_14_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram103_run (by decide +kernel)

def box27031_14_gram101 : Tree 12 := .split 5 0xa130a320a270a410a310 0 7 (186760539307031) box27031_14_gram102 box27031_14_gram103
private theorem box27031_14_gram101_checked : box27031_14_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram99_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram101_run box27031_14_gram101_left_eq box27031_14_gram101_right_eq box27031_14_gram102_checked box27031_14_gram103_checked

def box27031_14_gram99 : Tree 12 := .split 0 0x0 0 10 (-139638479733343) box27031_14_gram100 box27031_14_gram101
private theorem box27031_14_gram99_checked : box27031_14_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram98_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram99_run box27031_14_gram99_left_eq box27031_14_gram99_right_eq box27031_14_gram100_checked box27031_14_gram101_checked

private def box27031_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram98_right.bind (run row27031Orientation.signs 8 0x742042312140423042a732a0a341a470))).map Grid.toRows)
private def box27031_14_gram104_run0 : Option (Grid 12) := box27031_14_gram104_run0Rows.map Grid.ofRows
private theorem box27031_14_gram104_run0_eq : (box27031_14_gram98_right.bind (run row27031Orientation.signs 8 0x742042312140423042a732a0a341a470)) = box27031_14_gram104_run0 := by decide +kernel

private theorem box27031_14_gram104_run : box27031_14_gram98_right.bind (run row27031Orientation.signs 8 0x742042312140423042a732a0a341a470) = box27031_14_gram104_run0 :=
  box27031_14_gram104_run0_eq

def box27031_14_gram104 : Tree 12 := .close 8 0x742042312140423042a732a0a341a470
private theorem box27031_14_gram104_checked : box27031_14_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram104_run (by decide +kernel)

def box27031_14_gram98 : Tree 12 := .split 8 0x4230213032a0a341a130a320a2707320 4 7 (-73916127129659) box27031_14_gram99 box27031_14_gram104
private theorem box27031_14_gram98_checked : box27031_14_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram92_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram98_run box27031_14_gram98_left_eq box27031_14_gram98_right_eq box27031_14_gram99_checked box27031_14_gram104_checked

def box27031_14_gram92 : Tree 12 := .split 1 0xa410 0 7 (164191656871557) box27031_14_gram93 box27031_14_gram98
private theorem box27031_14_gram92_checked : box27031_14_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram90_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram92_run box27031_14_gram92_left_eq box27031_14_gram92_right_eq box27031_14_gram93_checked box27031_14_gram98_checked

def box27031_14_gram90 : Tree 12 := .split 0 0x0 0 10 (-162868793736397) box27031_14_gram91 box27031_14_gram92
private theorem box27031_14_gram90_checked : box27031_14_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram90_run box27031_14_gram90_left_eq box27031_14_gram90_right_eq box27031_14_gram91_checked box27031_14_gram92_checked

def box27031_14_gram56 : Tree 12 := .split 1 0x7320 4 7 (-119053892000608) box27031_14_gram57 box27031_14_gram90
private theorem box27031_14_gram56_checked : box27031_14_gram56.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram56_run box27031_14_gram56_left_eq box27031_14_gram56_right_eq box27031_14_gram57_checked box27031_14_gram90_checked

def box27031_14_gram2 : Tree 12 := .split 2 0x50a1a130 0 7 (119053892000608) box27031_14_gram3 box27031_14_gram56
theorem box27031_14_gram2_checked : box27031_14_gram2.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram2_run box27031_14_gram2_left_eq box27031_14_gram2_right_eq box27031_14_gram3_checked box27031_14_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
