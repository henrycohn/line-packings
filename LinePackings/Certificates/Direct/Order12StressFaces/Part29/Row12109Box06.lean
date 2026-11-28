module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12109 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12109_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12109Pattern row12109Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12109_6_start : Option (Grid 12) := box12109_6_startRows.map Grid.ofRows
private theorem box12109_6_start_eq : (some (angleStart row12109Pattern row12109Cuts (206004498580110, 206373934487043))) = box12109_6_start := by decide +kernel

private def box12109_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_start.bind (run row12109Orientation.signs 6 0x321075b8a8b5917421303210))).map Grid.toRows)
private def box12109_6_gram0_run0 : Option (Grid 12) := box12109_6_gram0_run0Rows.map Grid.ofRows
private theorem box12109_6_gram0_run0_eq : (box12109_6_start.bind (run row12109Orientation.signs 6 0x321075b8a8b5917421303210)) = box12109_6_gram0_run0 := by decide +kernel

private theorem box12109_6_gram0_run : box12109_6_start.bind (run row12109Orientation.signs 6 0x321075b8a8b5917421303210) = box12109_6_gram0_run0 :=
  box12109_6_gram0_run0_eq

private def box12109_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram0_run0 0 0 2 8 (-113219021286511) false).map Grid.toRows)
private def box12109_6_gram0_left : Option (Grid 12) := box12109_6_gram0_leftRows.map Grid.ofRows
private theorem box12109_6_gram0_left_eq : splitChild? row12109Orientation.signs box12109_6_gram0_run0 0 0 2 8 (-113219021286511) false = box12109_6_gram0_left := by decide +kernel

private def box12109_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram0_run0 0 0 2 8 (-113219021286511) true).map Grid.toRows)
private def box12109_6_gram0_right : Option (Grid 12) := box12109_6_gram0_rightRows.map Grid.ofRows
private theorem box12109_6_gram0_right_eq : splitChild? row12109Orientation.signs box12109_6_gram0_run0 0 0 2 8 (-113219021286511) true = box12109_6_gram0_right := by decide +kernel

private def box12109_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram0_left.bind (run row12109Orientation.signs 4 0x72b6b28572853280))).map Grid.toRows)
private def box12109_6_gram1_run0 : Option (Grid 12) := box12109_6_gram1_run0Rows.map Grid.ofRows
private theorem box12109_6_gram1_run0_eq : (box12109_6_gram0_left.bind (run row12109Orientation.signs 4 0x72b6b28572853280)) = box12109_6_gram1_run0 := by decide +kernel

private theorem box12109_6_gram1_run : box12109_6_gram0_left.bind (run row12109Orientation.signs 4 0x72b6b28572853280) = box12109_6_gram1_run0 :=
  box12109_6_gram1_run0_eq

private def box12109_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram1_run0 0 0 2 3 (77997531248709) false).map Grid.toRows)
private def box12109_6_gram1_left : Option (Grid 12) := box12109_6_gram1_leftRows.map Grid.ofRows
private theorem box12109_6_gram1_left_eq : splitChild? row12109Orientation.signs box12109_6_gram1_run0 0 0 2 3 (77997531248709) false = box12109_6_gram1_left := by decide +kernel

private def box12109_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram1_run0 0 0 2 3 (77997531248709) true).map Grid.toRows)
private def box12109_6_gram1_right : Option (Grid 12) := box12109_6_gram1_rightRows.map Grid.ofRows
private theorem box12109_6_gram1_right_eq : splitChild? row12109Orientation.signs box12109_6_gram1_run0 0 0 2 3 (77997531248709) true = box12109_6_gram1_right := by decide +kernel

private def box12109_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram1_left.bind (run row12109Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12109_6_gram2_run0 : Option (Grid 12) := box12109_6_gram2_run0Rows.map Grid.ofRows
private theorem box12109_6_gram2_run0_eq : (box12109_6_gram1_left.bind (run row12109Orientation.signs 1 0x7283)) = box12109_6_gram2_run0 := by decide +kernel

private theorem box12109_6_gram2_run : box12109_6_gram1_left.bind (run row12109Orientation.signs 1 0x7283) = box12109_6_gram2_run0 :=
  box12109_6_gram2_run0_eq

private def box12109_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram2_run0 0 0 2 8 (-159796477886777) false).map Grid.toRows)
private def box12109_6_gram2_left : Option (Grid 12) := box12109_6_gram2_leftRows.map Grid.ofRows
private theorem box12109_6_gram2_left_eq : splitChild? row12109Orientation.signs box12109_6_gram2_run0 0 0 2 8 (-159796477886777) false = box12109_6_gram2_left := by decide +kernel

private def box12109_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram2_run0 0 0 2 8 (-159796477886777) true).map Grid.toRows)
private def box12109_6_gram2_right : Option (Grid 12) := box12109_6_gram2_rightRows.map Grid.ofRows
private theorem box12109_6_gram2_right_eq : splitChild? row12109Orientation.signs box12109_6_gram2_run0 0 0 2 8 (-159796477886777) true = box12109_6_gram2_right := by decide +kernel

private theorem box12109_6_gram3_run : box12109_6_gram2_left.bind (run row12109Orientation.signs 0 0x0) = box12109_6_gram2_left :=
  run_from_zero row12109Orientation.signs 0 box12109_6_gram2_left

private def box12109_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram2_left 0 0 2 3 (48166566152117) false).map Grid.toRows)
private def box12109_6_gram3_left : Option (Grid 12) := box12109_6_gram3_leftRows.map Grid.ofRows
private theorem box12109_6_gram3_left_eq : splitChild? row12109Orientation.signs box12109_6_gram2_left 0 0 2 3 (48166566152117) false = box12109_6_gram3_left := by decide +kernel

private def box12109_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram2_left 0 0 2 3 (48166566152117) true).map Grid.toRows)
private def box12109_6_gram3_right : Option (Grid 12) := box12109_6_gram3_rightRows.map Grid.ofRows
private theorem box12109_6_gram3_right_eq : splitChild? row12109Orientation.signs box12109_6_gram2_left 0 0 2 3 (48166566152117) true = box12109_6_gram3_right := by decide +kernel

private def box12109_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram3_left.bind (run row12109Orientation.signs 7 0xb296b96292714210219772832130))).map Grid.toRows)
private def box12109_6_gram4_run0 : Option (Grid 12) := box12109_6_gram4_run0Rows.map Grid.ofRows
private theorem box12109_6_gram4_run0_eq : (box12109_6_gram3_left.bind (run row12109Orientation.signs 7 0xb296b96292714210219772832130)) = box12109_6_gram4_run0 := by decide +kernel

private theorem box12109_6_gram4_run : box12109_6_gram3_left.bind (run row12109Orientation.signs 7 0xb296b96292714210219772832130) = box12109_6_gram4_run0 :=
  box12109_6_gram4_run0_eq

private def box12109_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram4_run0 0 0 2 8 (-183085206186910) false).map Grid.toRows)
private def box12109_6_gram4_left : Option (Grid 12) := box12109_6_gram4_leftRows.map Grid.ofRows
private theorem box12109_6_gram4_left_eq : splitChild? row12109Orientation.signs box12109_6_gram4_run0 0 0 2 8 (-183085206186910) false = box12109_6_gram4_left := by decide +kernel

private def box12109_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram4_run0 0 0 2 8 (-183085206186910) true).map Grid.toRows)
private def box12109_6_gram4_right : Option (Grid 12) := box12109_6_gram4_rightRows.map Grid.ofRows
private theorem box12109_6_gram4_right_eq : splitChild? row12109Orientation.signs box12109_6_gram4_run0 0 0 2 8 (-183085206186910) true = box12109_6_gram4_right := by decide +kernel

private def box12109_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram4_left.bind (run row12109Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12109_6_gram5_run0 : Option (Grid 12) := box12109_6_gram5_run0Rows.map Grid.ofRows
private theorem box12109_6_gram5_run0_eq : (box12109_6_gram4_left.bind (run row12109Orientation.signs 1 0x8120)) = box12109_6_gram5_run0 := by decide +kernel

private theorem box12109_6_gram5_run : box12109_6_gram4_left.bind (run row12109Orientation.signs 1 0x8120) = box12109_6_gram5_run0 :=
  box12109_6_gram5_run0_eq

def box12109_6_gram5 : Tree 12 := .close 1 0x8120
private theorem box12109_6_gram5_checked : box12109_6_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box12109_6_gram5_run (by decide +kernel)

private def box12109_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram4_right.bind (run row12109Orientation.signs 13 0xb296b9a4b4a24231a9b74372b96292714271429792b672b6b285))).map Grid.toRows)
private def box12109_6_gram6_run0 : Option (Grid 12) := box12109_6_gram6_run0Rows.map Grid.ofRows
private theorem box12109_6_gram6_run0_eq : (box12109_6_gram4_right.bind (run row12109Orientation.signs 13 0xb296b9a4b4a24231a9b74372b96292714271429792b672b6b285)) = box12109_6_gram6_run0 := by decide +kernel

private theorem box12109_6_gram6_run : box12109_6_gram4_right.bind (run row12109Orientation.signs 13 0xb296b9a4b4a24231a9b74372b96292714271429792b672b6b285) = box12109_6_gram6_run0 :=
  box12109_6_gram6_run0_eq

def box12109_6_gram6 : Tree 12 := .close 13 0xb296b9a4b4a24231a9b74372b96292714271429792b672b6b285
private theorem box12109_6_gram6_checked : box12109_6_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box12109_6_gram6_run (by decide +kernel)

def box12109_6_gram4 : Tree 12 := .split 7 0xb296b96292714210219772832130 2 8 (-183085206186910) box12109_6_gram5 box12109_6_gram6
private theorem box12109_6_gram4_checked : box12109_6_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box12109_6_gram4_run box12109_6_gram4_left_eq box12109_6_gram4_right_eq box12109_6_gram5_checked box12109_6_gram6_checked

private def box12109_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram3_right.bind (run row12109Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12109_6_gram7_run0 : Option (Grid 12) := box12109_6_gram7_run0Rows.map Grid.ofRows
private theorem box12109_6_gram7_run0_eq : (box12109_6_gram3_right.bind (run row12109Orientation.signs 1 0x8032)) = box12109_6_gram7_run0 := by decide +kernel

private theorem box12109_6_gram7_run : box12109_6_gram3_right.bind (run row12109Orientation.signs 1 0x8032) = box12109_6_gram7_run0 :=
  box12109_6_gram7_run0_eq

def box12109_6_gram7 : Tree 12 := .close 1 0x8032
private theorem box12109_6_gram7_checked : box12109_6_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box12109_6_gram7_run (by decide +kernel)

def box12109_6_gram3 : Tree 12 := .split 0 0x0 2 3 (48166566152117) box12109_6_gram4 box12109_6_gram7
private theorem box12109_6_gram3_checked : box12109_6_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box12109_6_gram3_run box12109_6_gram3_left_eq box12109_6_gram3_right_eq box12109_6_gram4_checked box12109_6_gram7_checked

private def box12109_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram2_right.bind (run row12109Orientation.signs 2 0x92b6b285))).map Grid.toRows)
private def box12109_6_gram8_run0 : Option (Grid 12) := box12109_6_gram8_run0Rows.map Grid.ofRows
private theorem box12109_6_gram8_run0_eq : (box12109_6_gram2_right.bind (run row12109Orientation.signs 2 0x92b6b285)) = box12109_6_gram8_run0 := by decide +kernel

private theorem box12109_6_gram8_run : box12109_6_gram2_right.bind (run row12109Orientation.signs 2 0x92b6b285) = box12109_6_gram8_run0 :=
  box12109_6_gram8_run0_eq

private def box12109_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram8_run0 0 0 2 3 (49030819667343) false).map Grid.toRows)
private def box12109_6_gram8_left : Option (Grid 12) := box12109_6_gram8_leftRows.map Grid.ofRows
private theorem box12109_6_gram8_left_eq : splitChild? row12109Orientation.signs box12109_6_gram8_run0 0 0 2 3 (49030819667343) false = box12109_6_gram8_left := by decide +kernel

private def box12109_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram8_run0 0 0 2 3 (49030819667343) true).map Grid.toRows)
private def box12109_6_gram8_right : Option (Grid 12) := box12109_6_gram8_rightRows.map Grid.ofRows
private theorem box12109_6_gram8_right_eq : splitChild? row12109Orientation.signs box12109_6_gram8_run0 0 0 2 3 (49030819667343) true = box12109_6_gram8_right := by decide +kernel

private def box12109_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram8_left.bind (run row12109Orientation.signs 5 0xb29692717283a2532130))).map Grid.toRows)
private def box12109_6_gram9_run0 : Option (Grid 12) := box12109_6_gram9_run0Rows.map Grid.ofRows
private theorem box12109_6_gram9_run0_eq : (box12109_6_gram8_left.bind (run row12109Orientation.signs 5 0xb29692717283a2532130)) = box12109_6_gram9_run0 := by decide +kernel

private theorem box12109_6_gram9_run : box12109_6_gram8_left.bind (run row12109Orientation.signs 5 0xb29692717283a2532130) = box12109_6_gram9_run0 :=
  box12109_6_gram9_run0_eq

private def box12109_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram9_run0 0 0 2 8 (-136507749586644) false).map Grid.toRows)
private def box12109_6_gram9_left : Option (Grid 12) := box12109_6_gram9_leftRows.map Grid.ofRows
private theorem box12109_6_gram9_left_eq : splitChild? row12109Orientation.signs box12109_6_gram9_run0 0 0 2 8 (-136507749586644) false = box12109_6_gram9_left := by decide +kernel

private def box12109_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram9_run0 0 0 2 8 (-136507749586644) true).map Grid.toRows)
private def box12109_6_gram9_right : Option (Grid 12) := box12109_6_gram9_rightRows.map Grid.ofRows
private theorem box12109_6_gram9_right_eq : splitChild? row12109Orientation.signs box12109_6_gram9_run0 0 0 2 8 (-136507749586644) true = box12109_6_gram9_right := by decide +kernel

private def box12109_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram9_left.bind (run row12109Orientation.signs 11 0xb296b9a4b4a24271a9b7b9629271429772b6b2857283))).map Grid.toRows)
private def box12109_6_gram10_run0 : Option (Grid 12) := box12109_6_gram10_run0Rows.map Grid.ofRows
private theorem box12109_6_gram10_run0_eq : (box12109_6_gram9_left.bind (run row12109Orientation.signs 11 0xb296b9a4b4a24271a9b7b9629271429772b6b2857283)) = box12109_6_gram10_run0 := by decide +kernel

private theorem box12109_6_gram10_run : box12109_6_gram9_left.bind (run row12109Orientation.signs 11 0xb296b9a4b4a24271a9b7b9629271429772b6b2857283) = box12109_6_gram10_run0 :=
  box12109_6_gram10_run0_eq

def box12109_6_gram10 : Tree 12 := .close 11 0xb296b9a4b4a24271a9b7b9629271429772b6b2857283
private theorem box12109_6_gram10_checked : box12109_6_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box12109_6_gram10_run (by decide +kernel)

private def box12109_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram9_right.bind (run row12109Orientation.signs 5 0x658242a7429772838692))).map Grid.toRows)
private def box12109_6_gram11_run0 : Option (Grid 12) := box12109_6_gram11_run0Rows.map Grid.ofRows
private theorem box12109_6_gram11_run0_eq : (box12109_6_gram9_right.bind (run row12109Orientation.signs 5 0x658242a7429772838692)) = box12109_6_gram11_run0 := by decide +kernel

private theorem box12109_6_gram11_run : box12109_6_gram9_right.bind (run row12109Orientation.signs 5 0x658242a7429772838692) = box12109_6_gram11_run0 :=
  box12109_6_gram11_run0_eq

private def box12109_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram11_run0 0 0 2 3 (34547463876660) false).map Grid.toRows)
private def box12109_6_gram11_left : Option (Grid 12) := box12109_6_gram11_leftRows.map Grid.ofRows
private theorem box12109_6_gram11_left_eq : splitChild? row12109Orientation.signs box12109_6_gram11_run0 0 0 2 3 (34547463876660) false = box12109_6_gram11_left := by decide +kernel

private def box12109_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram11_run0 0 0 2 3 (34547463876660) true).map Grid.toRows)
private def box12109_6_gram11_right : Option (Grid 12) := box12109_6_gram11_rightRows.map Grid.ofRows
private theorem box12109_6_gram11_right_eq : splitChild? row12109Orientation.signs box12109_6_gram11_run0 0 0 2 3 (34547463876660) true = box12109_6_gram11_right := by decide +kernel

private def box12109_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram11_left.bind (run row12109Orientation.signs 27 0xb8628642843242717241432184a772b6b2964296769474a243a2869264829271427184a742a79174728374a28692a832927142712130))).map Grid.toRows)
private def box12109_6_gram12_run0 : Option (Grid 12) := box12109_6_gram12_run0Rows.map Grid.ofRows
private theorem box12109_6_gram12_run0_eq : (box12109_6_gram11_left.bind (run row12109Orientation.signs 27 0xb8628642843242717241432184a772b6b2964296769474a243a2869264829271427184a742a79174728374a28692a832927142712130)) = box12109_6_gram12_run0 := by decide +kernel

private theorem box12109_6_gram12_run : box12109_6_gram11_left.bind (run row12109Orientation.signs 27 0xb8628642843242717241432184a772b6b2964296769474a243a2869264829271427184a742a79174728374a28692a832927142712130) = box12109_6_gram12_run0 :=
  box12109_6_gram12_run0_eq

def box12109_6_gram12 : Tree 12 := .close 27 0xb8628642843242717241432184a772b6b2964296769474a243a2869264829271427184a742a79174728374a28692a832927142712130
private theorem box12109_6_gram12_checked : box12109_6_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box12109_6_gram12_run (by decide +kernel)

private def box12109_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram11_right.bind (run row12109Orientation.signs 15 0xb286b27672a4769476b274a2869264926482845264527291927142712130))).map Grid.toRows)
private def box12109_6_gram13_run0 : Option (Grid 12) := box12109_6_gram13_run0Rows.map Grid.ofRows
private theorem box12109_6_gram13_run0_eq : (box12109_6_gram11_right.bind (run row12109Orientation.signs 15 0xb286b27672a4769476b274a2869264926482845264527291927142712130)) = box12109_6_gram13_run0 := by decide +kernel

private theorem box12109_6_gram13_run : box12109_6_gram11_right.bind (run row12109Orientation.signs 15 0xb286b27672a4769476b274a2869264926482845264527291927142712130) = box12109_6_gram13_run0 :=
  box12109_6_gram13_run0_eq

def box12109_6_gram13 : Tree 12 := .close 15 0xb286b27672a4769476b274a2869264926482845264527291927142712130
private theorem box12109_6_gram13_checked : box12109_6_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box12109_6_gram13_run (by decide +kernel)

def box12109_6_gram11 : Tree 12 := .split 5 0x658242a7429772838692 2 3 (34547463876660) box12109_6_gram12 box12109_6_gram13
private theorem box12109_6_gram11_checked : box12109_6_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box12109_6_gram11_run box12109_6_gram11_left_eq box12109_6_gram11_right_eq box12109_6_gram12_checked box12109_6_gram13_checked

def box12109_6_gram9 : Tree 12 := .split 5 0xb29692717283a2532130 2 8 (-136507749586644) box12109_6_gram10 box12109_6_gram11
private theorem box12109_6_gram9_checked : box12109_6_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box12109_6_gram9_run box12109_6_gram9_left_eq box12109_6_gram9_right_eq box12109_6_gram10_checked box12109_6_gram11_checked

private def box12109_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram8_right.bind (run row12109Orientation.signs 8 0x742142a7429721977283729192712130))).map Grid.toRows)
private def box12109_6_gram14_run0 : Option (Grid 12) := box12109_6_gram14_run0Rows.map Grid.ofRows
private theorem box12109_6_gram14_run0_eq : (box12109_6_gram8_right.bind (run row12109Orientation.signs 8 0x742142a7429721977283729192712130)) = box12109_6_gram14_run0 := by decide +kernel

private theorem box12109_6_gram14_run : box12109_6_gram8_right.bind (run row12109Orientation.signs 8 0x742142a7429721977283729192712130) = box12109_6_gram14_run0 :=
  box12109_6_gram14_run0_eq

def box12109_6_gram14 : Tree 12 := .close 8 0x742142a7429721977283729192712130
private theorem box12109_6_gram14_checked : box12109_6_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box12109_6_gram14_run (by decide +kernel)

def box12109_6_gram8 : Tree 12 := .split 2 0x92b6b285 2 3 (49030819667343) box12109_6_gram9 box12109_6_gram14
private theorem box12109_6_gram8_checked : box12109_6_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_6_gram8_run box12109_6_gram8_left_eq box12109_6_gram8_right_eq box12109_6_gram9_checked box12109_6_gram14_checked

def box12109_6_gram2 : Tree 12 := .split 1 0x7283 2 8 (-159796477886777) box12109_6_gram3 box12109_6_gram8
private theorem box12109_6_gram2_checked : box12109_6_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_6_gram2_run box12109_6_gram2_left_eq box12109_6_gram2_right_eq box12109_6_gram3_checked box12109_6_gram8_checked

private def box12109_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram1_right.bind (run row12109Orientation.signs 14 0x71427291427121303210429792b672b6b28572834253927182312130))).map Grid.toRows)
private def box12109_6_gram15_run0 : Option (Grid 12) := box12109_6_gram15_run0Rows.map Grid.ofRows
private theorem box12109_6_gram15_run0_eq : (box12109_6_gram1_right.bind (run row12109Orientation.signs 14 0x71427291427121303210429792b672b6b28572834253927182312130)) = box12109_6_gram15_run0 := by decide +kernel

private theorem box12109_6_gram15_run : box12109_6_gram1_right.bind (run row12109Orientation.signs 14 0x71427291427121303210429792b672b6b28572834253927182312130) = box12109_6_gram15_run0 :=
  box12109_6_gram15_run0_eq

def box12109_6_gram15 : Tree 12 := .close 14 0x71427291427121303210429792b672b6b28572834253927182312130
private theorem box12109_6_gram15_checked : box12109_6_gram15.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_6_gram15_run (by decide +kernel)

def box12109_6_gram1 : Tree 12 := .split 4 0x72b6b28572853280 2 3 (77997531248709) box12109_6_gram2 box12109_6_gram15
private theorem box12109_6_gram1_checked : box12109_6_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_6_gram1_run box12109_6_gram1_left_eq box12109_6_gram1_right_eq box12109_6_gram2_checked box12109_6_gram15_checked

private theorem box12109_6_gram16_run : box12109_6_gram0_right.bind (run row12109Orientation.signs 0 0x0) = box12109_6_gram0_right :=
  run_from_zero row12109Orientation.signs 0 box12109_6_gram0_right

private def box12109_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram0_right 0 0 2 3 (85889271598495) false).map Grid.toRows)
private def box12109_6_gram16_left : Option (Grid 12) := box12109_6_gram16_leftRows.map Grid.ofRows
private theorem box12109_6_gram16_left_eq : splitChild? row12109Orientation.signs box12109_6_gram0_right 0 0 2 3 (85889271598495) false = box12109_6_gram16_left := by decide +kernel

private def box12109_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram0_right 0 0 2 3 (85889271598495) true).map Grid.toRows)
private def box12109_6_gram16_right : Option (Grid 12) := box12109_6_gram16_rightRows.map Grid.ofRows
private theorem box12109_6_gram16_right_eq : splitChild? row12109Orientation.signs box12109_6_gram0_right 0 0 2 3 (85889271598495) true = box12109_6_gram16_right := by decide +kernel

private def box12109_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram16_left.bind (run row12109Orientation.signs 1 0x72a3))).map Grid.toRows)
private def box12109_6_gram17_run0 : Option (Grid 12) := box12109_6_gram17_run0Rows.map Grid.ofRows
private theorem box12109_6_gram17_run0_eq : (box12109_6_gram16_left.bind (run row12109Orientation.signs 1 0x72a3)) = box12109_6_gram17_run0 := by decide +kernel

private theorem box12109_6_gram17_run : box12109_6_gram16_left.bind (run row12109Orientation.signs 1 0x72a3) = box12109_6_gram17_run0 :=
  box12109_6_gram17_run0_eq

private def box12109_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram17_run0 0 0 2 8 (-66641564686245) false).map Grid.toRows)
private def box12109_6_gram17_left : Option (Grid 12) := box12109_6_gram17_leftRows.map Grid.ofRows
private theorem box12109_6_gram17_left_eq : splitChild? row12109Orientation.signs box12109_6_gram17_run0 0 0 2 8 (-66641564686245) false = box12109_6_gram17_left := by decide +kernel

private def box12109_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram17_run0 0 0 2 8 (-66641564686245) true).map Grid.toRows)
private def box12109_6_gram17_right : Option (Grid 12) := box12109_6_gram17_rightRows.map Grid.ofRows
private theorem box12109_6_gram17_right_eq : splitChild? row12109Orientation.signs box12109_6_gram17_run0 0 0 2 8 (-66641564686245) true = box12109_6_gram17_right := by decide +kernel

private def box12109_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram17_left.bind (run row12109Orientation.signs 4 0xa253b285a2857285))).map Grid.toRows)
private def box12109_6_gram18_run0 : Option (Grid 12) := box12109_6_gram18_run0Rows.map Grid.ofRows
private theorem box12109_6_gram18_run0_eq : (box12109_6_gram17_left.bind (run row12109Orientation.signs 4 0xa253b285a2857285)) = box12109_6_gram18_run0 := by decide +kernel

private theorem box12109_6_gram18_run : box12109_6_gram17_left.bind (run row12109Orientation.signs 4 0xa253b285a2857285) = box12109_6_gram18_run0 :=
  box12109_6_gram18_run0_eq

private def box12109_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram18_run0 0 0 2 3 (52976689842236) false).map Grid.toRows)
private def box12109_6_gram18_left : Option (Grid 12) := box12109_6_gram18_leftRows.map Grid.ofRows
private theorem box12109_6_gram18_left_eq : splitChild? row12109Orientation.signs box12109_6_gram18_run0 0 0 2 3 (52976689842236) false = box12109_6_gram18_left := by decide +kernel

private def box12109_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram18_run0 0 0 2 3 (52976689842236) true).map Grid.toRows)
private def box12109_6_gram18_right : Option (Grid 12) := box12109_6_gram18_rightRows.map Grid.ofRows
private theorem box12109_6_gram18_right_eq : splitChild? row12109Orientation.signs box12109_6_gram18_run0 0 0 2 3 (52976689842236) true = box12109_6_gram18_right := by decide +kernel

private def box12109_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram18_left.bind (run row12109Orientation.signs 3 0x72a3a2532130))).map Grid.toRows)
private def box12109_6_gram19_run0 : Option (Grid 12) := box12109_6_gram19_run0Rows.map Grid.ofRows
private theorem box12109_6_gram19_run0_eq : (box12109_6_gram18_left.bind (run row12109Orientation.signs 3 0x72a3a2532130)) = box12109_6_gram19_run0 := by decide +kernel

private theorem box12109_6_gram19_run : box12109_6_gram18_left.bind (run row12109Orientation.signs 3 0x72a3a2532130) = box12109_6_gram19_run0 :=
  box12109_6_gram19_run0_eq

private def box12109_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram19_run0 0 0 2 8 (-89930292986378) false).map Grid.toRows)
private def box12109_6_gram19_left : Option (Grid 12) := box12109_6_gram19_leftRows.map Grid.ofRows
private theorem box12109_6_gram19_left_eq : splitChild? row12109Orientation.signs box12109_6_gram19_run0 0 0 2 8 (-89930292986378) false = box12109_6_gram19_left := by decide +kernel

private def box12109_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram19_run0 0 0 2 8 (-89930292986378) true).map Grid.toRows)
private def box12109_6_gram19_right : Option (Grid 12) := box12109_6_gram19_rightRows.map Grid.ofRows
private theorem box12109_6_gram19_right_eq : splitChild? row12109Orientation.signs box12109_6_gram19_run0 0 0 2 8 (-89930292986378) true = box12109_6_gram19_right := by decide +kernel

private def box12109_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram19_left.bind (run row12109Orientation.signs 32 0x32ba329892b6b296a285928393a2b982a982b37292b6b296b285b9a7b8a7a982a832a38792b6a832b9a7a98292b6b285a285b9a7b8a7a982a8329271a2857283a832))).map Grid.toRows)
private def box12109_6_gram20_run0 : Option (Grid 12) := box12109_6_gram20_run0Rows.map Grid.ofRows
private theorem box12109_6_gram20_run0_eq : (box12109_6_gram19_left.bind (run row12109Orientation.signs 32 0x32ba329892b6b296a285928393a2b982a982b37292b6b296b285b9a7b8a7a982a832a38792b6a832b9a7a98292b6b285a285b9a7b8a7a982a8329271a2857283a832)) = box12109_6_gram20_run0 := by decide +kernel

private def box12109_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram20_run0.bind (run row12109Orientation.signs 1 0x32ba))).map Grid.toRows)
private def box12109_6_gram20_run32 : Option (Grid 12) := box12109_6_gram20_run32Rows.map Grid.ofRows
private theorem box12109_6_gram20_run32_eq : (box12109_6_gram20_run0.bind (run row12109Orientation.signs 1 0x32ba)) = box12109_6_gram20_run32 := by decide +kernel

private theorem box12109_6_gram20_run : box12109_6_gram19_left.bind (run row12109Orientation.signs 33 0x32ba329892b6b296a285928393a2b982a982b37292b6b296b285b9a7b8a7a982a832a38792b6a832b9a7a98292b6b285a285b9a7b8a7a982a8329271a2857283a832) = box12109_6_gram20_run32 :=
  run_from_eq row12109Orientation.signs 32 1 0x32ba329892b6b296a285928393a2b982a982b37292b6b296b285b9a7b8a7a982a832a38792b6a832b9a7a98292b6b285a285b9a7b8a7a982a8329271a2857283a832 box12109_6_gram20_run0_eq (box12109_6_gram20_run32_eq)

def box12109_6_gram20 : Tree 12 := .close 33 0x32ba329892b6b296a285928393a2b982a982b37292b6b296b285b9a7b8a7a982a832a38792b6a832b9a7a98292b6b285a285b9a7b8a7a982a8329271a2857283a832
private theorem box12109_6_gram20_checked : box12109_6_gram20.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box12109_6_gram20_run (by decide +kernel)

private def box12109_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram19_right.bind (run row12109Orientation.signs 9 0xb296b283b3729271b9a7a987b2857283a832))).map Grid.toRows)
private def box12109_6_gram21_run0 : Option (Grid 12) := box12109_6_gram21_run0Rows.map Grid.ofRows
private theorem box12109_6_gram21_run0_eq : (box12109_6_gram19_right.bind (run row12109Orientation.signs 9 0xb296b283b3729271b9a7a987b2857283a832)) = box12109_6_gram21_run0 := by decide +kernel

private theorem box12109_6_gram21_run : box12109_6_gram19_right.bind (run row12109Orientation.signs 9 0xb296b283b3729271b9a7a987b2857283a832) = box12109_6_gram21_run0 :=
  box12109_6_gram21_run0_eq

def box12109_6_gram21 : Tree 12 := .close 9 0xb296b283b3729271b9a7a987b2857283a832
private theorem box12109_6_gram21_checked : box12109_6_gram21.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box12109_6_gram21_run (by decide +kernel)

def box12109_6_gram19 : Tree 12 := .split 3 0x72a3a2532130 2 8 (-89930292986378) box12109_6_gram20 box12109_6_gram21
private theorem box12109_6_gram19_checked : box12109_6_gram19.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box12109_6_gram19_run box12109_6_gram19_left_eq box12109_6_gram19_right_eq box12109_6_gram20_checked box12109_6_gram21_checked

private def box12109_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram18_right.bind (run row12109Orientation.signs 6 0x5132927151a47283a1322130))).map Grid.toRows)
private def box12109_6_gram22_run0 : Option (Grid 12) := box12109_6_gram22_run0Rows.map Grid.ofRows
private theorem box12109_6_gram22_run0_eq : (box12109_6_gram18_right.bind (run row12109Orientation.signs 6 0x5132927151a47283a1322130)) = box12109_6_gram22_run0 := by decide +kernel

private theorem box12109_6_gram22_run : box12109_6_gram18_right.bind (run row12109Orientation.signs 6 0x5132927151a47283a1322130) = box12109_6_gram22_run0 :=
  box12109_6_gram22_run0_eq

private def box12109_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram22_run0 0 0 2 8 (-89930292986378) false).map Grid.toRows)
private def box12109_6_gram22_left : Option (Grid 12) := box12109_6_gram22_leftRows.map Grid.ofRows
private theorem box12109_6_gram22_left_eq : splitChild? row12109Orientation.signs box12109_6_gram22_run0 0 0 2 8 (-89930292986378) false = box12109_6_gram22_left := by decide +kernel

private def box12109_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram22_run0 0 0 2 8 (-89930292986378) true).map Grid.toRows)
private def box12109_6_gram22_right : Option (Grid 12) := box12109_6_gram22_rightRows.map Grid.ofRows
private theorem box12109_6_gram22_right_eq : splitChild? row12109Orientation.signs box12109_6_gram22_run0 0 0 2 8 (-89930292986378) true = box12109_6_gram22_right := by decide +kernel

private def box12109_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram22_left.bind (run row12109Orientation.signs 10 0xa9727291a921972192b6b98595829271b2857283))).map Grid.toRows)
private def box12109_6_gram23_run0 : Option (Grid 12) := box12109_6_gram23_run0Rows.map Grid.ofRows
private theorem box12109_6_gram23_run0_eq : (box12109_6_gram22_left.bind (run row12109Orientation.signs 10 0xa9727291a921972192b6b98595829271b2857283)) = box12109_6_gram23_run0 := by decide +kernel

private theorem box12109_6_gram23_run : box12109_6_gram22_left.bind (run row12109Orientation.signs 10 0xa9727291a921972192b6b98595829271b2857283) = box12109_6_gram23_run0 :=
  box12109_6_gram23_run0_eq

def box12109_6_gram23 : Tree 12 := .close 10 0xa9727291a921972192b6b98595829271b2857283
private theorem box12109_6_gram23_checked : box12109_6_gram23.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box12109_6_gram23_run (by decide +kernel)

private def box12109_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram22_right.bind (run row12109Orientation.signs 15 0xa985a9b3a8b3b98393b2b382b372b9627291a921952192b6b296b9859582))).map Grid.toRows)
private def box12109_6_gram24_run0 : Option (Grid 12) := box12109_6_gram24_run0Rows.map Grid.ofRows
private theorem box12109_6_gram24_run0_eq : (box12109_6_gram22_right.bind (run row12109Orientation.signs 15 0xa985a9b3a8b3b98393b2b382b372b9627291a921952192b6b296b9859582)) = box12109_6_gram24_run0 := by decide +kernel

private theorem box12109_6_gram24_run : box12109_6_gram22_right.bind (run row12109Orientation.signs 15 0xa985a9b3a8b3b98393b2b382b372b9627291a921952192b6b296b9859582) = box12109_6_gram24_run0 :=
  box12109_6_gram24_run0_eq

def box12109_6_gram24 : Tree 12 := .close 15 0xa985a9b3a8b3b98393b2b382b372b9627291a921952192b6b296b9859582
private theorem box12109_6_gram24_checked : box12109_6_gram24.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box12109_6_gram24_run (by decide +kernel)

def box12109_6_gram22 : Tree 12 := .split 6 0x5132927151a47283a1322130 2 8 (-89930292986378) box12109_6_gram23 box12109_6_gram24
private theorem box12109_6_gram22_checked : box12109_6_gram22.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box12109_6_gram22_run box12109_6_gram22_left_eq box12109_6_gram22_right_eq box12109_6_gram23_checked box12109_6_gram24_checked

def box12109_6_gram18 : Tree 12 := .split 4 0xa253b285a2857285 2 3 (52976689842236) box12109_6_gram19 box12109_6_gram22
private theorem box12109_6_gram18_checked : box12109_6_gram18.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box12109_6_gram18_run box12109_6_gram18_left_eq box12109_6_gram18_right_eq box12109_6_gram19_checked box12109_6_gram22_checked

private theorem box12109_6_gram25_run : box12109_6_gram17_right.bind (run row12109Orientation.signs 0 0x0) = box12109_6_gram17_right :=
  run_from_zero row12109Orientation.signs 0 box12109_6_gram17_right

private def box12109_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram17_right 0 0 2 3 (52976689842236) false).map Grid.toRows)
private def box12109_6_gram25_left : Option (Grid 12) := box12109_6_gram25_leftRows.map Grid.ofRows
private theorem box12109_6_gram25_left_eq : splitChild? row12109Orientation.signs box12109_6_gram17_right 0 0 2 3 (52976689842236) false = box12109_6_gram25_left := by decide +kernel

private def box12109_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_6_gram17_right 0 0 2 3 (52976689842236) true).map Grid.toRows)
private def box12109_6_gram25_right : Option (Grid 12) := box12109_6_gram25_rightRows.map Grid.ofRows
private theorem box12109_6_gram25_right_eq : splitChild? row12109Orientation.signs box12109_6_gram17_right 0 0 2 3 (52976689842236) true = box12109_6_gram25_right := by decide +kernel

private def box12109_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram25_left.bind (run row12109Orientation.signs 10 0x32b7b296b98572839582927172a572a3a2532130))).map Grid.toRows)
private def box12109_6_gram26_run0 : Option (Grid 12) := box12109_6_gram26_run0Rows.map Grid.ofRows
private theorem box12109_6_gram26_run0_eq : (box12109_6_gram25_left.bind (run row12109Orientation.signs 10 0x32b7b296b98572839582927172a572a3a2532130)) = box12109_6_gram26_run0 := by decide +kernel

private theorem box12109_6_gram26_run : box12109_6_gram25_left.bind (run row12109Orientation.signs 10 0x32b7b296b98572839582927172a572a3a2532130) = box12109_6_gram26_run0 :=
  box12109_6_gram26_run0_eq

def box12109_6_gram26 : Tree 12 := .close 10 0x32b7b296b98572839582927172a572a3a2532130
private theorem box12109_6_gram26_checked : box12109_6_gram26.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box12109_6_gram26_run (by decide +kernel)

private def box12109_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram25_right.bind (run row12109Orientation.signs 11 0xb382b372b2817281b296b98595828132927172302130))).map Grid.toRows)
private def box12109_6_gram27_run0 : Option (Grid 12) := box12109_6_gram27_run0Rows.map Grid.ofRows
private theorem box12109_6_gram27_run0_eq : (box12109_6_gram25_right.bind (run row12109Orientation.signs 11 0xb382b372b2817281b296b98595828132927172302130)) = box12109_6_gram27_run0 := by decide +kernel

private theorem box12109_6_gram27_run : box12109_6_gram25_right.bind (run row12109Orientation.signs 11 0xb382b372b2817281b296b98595828132927172302130) = box12109_6_gram27_run0 :=
  box12109_6_gram27_run0_eq

def box12109_6_gram27 : Tree 12 := .close 11 0xb382b372b2817281b296b98595828132927172302130
private theorem box12109_6_gram27_checked : box12109_6_gram27.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box12109_6_gram27_run (by decide +kernel)

def box12109_6_gram25 : Tree 12 := .split 0 0x0 2 3 (52976689842236) box12109_6_gram26 box12109_6_gram27
private theorem box12109_6_gram25_checked : box12109_6_gram25.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box12109_6_gram25_run box12109_6_gram25_left_eq box12109_6_gram25_right_eq box12109_6_gram26_checked box12109_6_gram27_checked

def box12109_6_gram17 : Tree 12 := .split 1 0x72a3 2 8 (-66641564686245) box12109_6_gram18 box12109_6_gram25
private theorem box12109_6_gram17_checked : box12109_6_gram17.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box12109_6_gram17_run box12109_6_gram17_left_eq box12109_6_gram17_right_eq box12109_6_gram18_checked box12109_6_gram25_checked

private def box12109_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_6_gram16_right.bind (run row12109Orientation.signs 23 0xa142a1324271724142a7429772a3a253927172412130321042a7429772a37291927121303210a297729172302130))).map Grid.toRows)
private def box12109_6_gram28_run0 : Option (Grid 12) := box12109_6_gram28_run0Rows.map Grid.ofRows
private theorem box12109_6_gram28_run0_eq : (box12109_6_gram16_right.bind (run row12109Orientation.signs 23 0xa142a1324271724142a7429772a3a253927172412130321042a7429772a37291927121303210a297729172302130)) = box12109_6_gram28_run0 := by decide +kernel

private theorem box12109_6_gram28_run : box12109_6_gram16_right.bind (run row12109Orientation.signs 23 0xa142a1324271724142a7429772a3a253927172412130321042a7429772a37291927121303210a297729172302130) = box12109_6_gram28_run0 :=
  box12109_6_gram28_run0_eq

def box12109_6_gram28 : Tree 12 := .close 23 0xa142a1324271724142a7429772a3a253927172412130321042a7429772a37291927121303210a297729172302130
private theorem box12109_6_gram28_checked : box12109_6_gram28.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box12109_6_gram28_run (by decide +kernel)

def box12109_6_gram16 : Tree 12 := .split 0 0x0 2 3 (85889271598495) box12109_6_gram17 box12109_6_gram28
private theorem box12109_6_gram16_checked : box12109_6_gram16.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_6_gram16_run box12109_6_gram16_left_eq box12109_6_gram16_right_eq box12109_6_gram17_checked box12109_6_gram28_checked

def box12109_6_gram0 : Tree 12 := .split 6 0x321075b8a8b5917421303210 2 8 (-113219021286511) box12109_6_gram1 box12109_6_gram16
private theorem box12109_6_gram0_checked : box12109_6_gram0.checkToFrom row12109Orientation.signs (fun _ => false) box12109_6_start = true :=
  Tree.checkToFrom_split_eq box12109_6_gram0_run box12109_6_gram0_left_eq box12109_6_gram0_right_eq box12109_6_gram1_checked box12109_6_gram16_checked

def box12109_6 : CoherenceTree 12 := .box box12109_6_gram0

theorem box12109_6_checked : box12109_6.withAngles row12109Pattern row12109Orientation.signs row12109Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12109Pattern) (s := row12109Orientation.signs) (cuts := row12109Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12109_6_gram0)
    box12109_6_start_eq box12109_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
