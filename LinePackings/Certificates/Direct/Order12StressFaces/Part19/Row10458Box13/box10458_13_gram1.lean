module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.Bounds

/-! # Gram checks for row 10458 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box10458_13_gram1_run : box10458_13_gram0_left.bind (run row10458Orientation.signs 0 0x0) = box10458_13_gram0_left :=
  run_from_zero row10458Orientation.signs 0 box10458_13_gram0_left

private def box10458_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram0_left 0 0 3 9 (-166869463453664) false).map Grid.toRows)
private def box10458_13_gram1_left : Option (Grid 12) := box10458_13_gram1_leftRows.map Grid.ofRows
private theorem box10458_13_gram1_left_eq : splitChild? row10458Orientation.signs box10458_13_gram0_left 0 0 3 9 (-166869463453664) false = box10458_13_gram1_left := by decide +kernel

private def box10458_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram0_left 0 0 3 9 (-166869463453664) true).map Grid.toRows)
private def box10458_13_gram1_right : Option (Grid 12) := box10458_13_gram1_rightRows.map Grid.ofRows
private theorem box10458_13_gram1_right_eq : splitChild? row10458Orientation.signs box10458_13_gram0_left 0 0 3 9 (-166869463453664) true = box10458_13_gram1_right := by decide +kernel

private def box10458_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram1_left.bind (run row10458Orientation.signs 1 0x9031))).map Grid.toRows)
private def box10458_13_gram2_run0 : Option (Grid 12) := box10458_13_gram2_run0Rows.map Grid.ofRows
private theorem box10458_13_gram2_run0_eq : (box10458_13_gram1_left.bind (run row10458Orientation.signs 1 0x9031)) = box10458_13_gram2_run0 := by decide +kernel

private theorem box10458_13_gram2_run : box10458_13_gram1_left.bind (run row10458Orientation.signs 1 0x9031) = box10458_13_gram2_run0 :=
  box10458_13_gram2_run0_eq

def box10458_13_gram2 : Tree 12 := .close 1 0x9031
private theorem box10458_13_gram2_checked : box10458_13_gram2.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram2_run (by decide +kernel)

private theorem box10458_13_gram3_run : box10458_13_gram1_right.bind (run row10458Orientation.signs 0 0x0) = box10458_13_gram1_right :=
  run_from_zero row10458Orientation.signs 0 box10458_13_gram1_right

private def box10458_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram1_right 0 0 3 4 (85292671095125) false).map Grid.toRows)
private def box10458_13_gram3_left : Option (Grid 12) := box10458_13_gram3_leftRows.map Grid.ofRows
private theorem box10458_13_gram3_left_eq : splitChild? row10458Orientation.signs box10458_13_gram1_right 0 0 3 4 (85292671095125) false = box10458_13_gram3_left := by decide +kernel

private def box10458_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram1_right 0 0 3 4 (85292671095125) true).map Grid.toRows)
private def box10458_13_gram3_right : Option (Grid 12) := box10458_13_gram3_rightRows.map Grid.ofRows
private theorem box10458_13_gram3_right_eq : splitChild? row10458Orientation.signs box10458_13_gram1_right 0 0 3 4 (85292671095125) true = box10458_13_gram3_right := by decide +kernel

private def box10458_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram3_left.bind (run row10458Orientation.signs 2 0x43804083))).map Grid.toRows)
private def box10458_13_gram4_run0 : Option (Grid 12) := box10458_13_gram4_run0Rows.map Grid.ofRows
private theorem box10458_13_gram4_run0_eq : (box10458_13_gram3_left.bind (run row10458Orientation.signs 2 0x43804083)) = box10458_13_gram4_run0 := by decide +kernel

private theorem box10458_13_gram4_run : box10458_13_gram3_left.bind (run row10458Orientation.signs 2 0x43804083) = box10458_13_gram4_run0 :=
  box10458_13_gram4_run0_eq

private def box10458_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram4_run0 0 0 3 9 (-148204316194301) false).map Grid.toRows)
private def box10458_13_gram4_left : Option (Grid 12) := box10458_13_gram4_leftRows.map Grid.ofRows
private theorem box10458_13_gram4_left_eq : splitChild? row10458Orientation.signs box10458_13_gram4_run0 0 0 3 9 (-148204316194301) false = box10458_13_gram4_left := by decide +kernel

private def box10458_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram4_run0 0 0 3 9 (-148204316194301) true).map Grid.toRows)
private def box10458_13_gram4_right : Option (Grid 12) := box10458_13_gram4_rightRows.map Grid.ofRows
private theorem box10458_13_gram4_right_eq : splitChild? row10458Orientation.signs box10458_13_gram4_run0 0 0 3 9 (-148204316194301) true = box10458_13_gram4_right := by decide +kernel

private def box10458_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram4_left.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_13_gram5_run0 : Option (Grid 12) := box10458_13_gram5_run0Rows.map Grid.ofRows
private theorem box10458_13_gram5_run0_eq : (box10458_13_gram4_left.bind (run row10458Orientation.signs 1 0x9043)) = box10458_13_gram5_run0 := by decide +kernel

private theorem box10458_13_gram5_run : box10458_13_gram4_left.bind (run row10458Orientation.signs 1 0x9043) = box10458_13_gram5_run0 :=
  box10458_13_gram5_run0_eq

def box10458_13_gram5 : Tree 12 := .close 1 0x9043
private theorem box10458_13_gram5_checked : box10458_13_gram5.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram5_run (by decide +kernel)

private theorem box10458_13_gram6_run : box10458_13_gram4_right.bind (run row10458Orientation.signs 0 0x0) = box10458_13_gram4_right :=
  run_from_zero row10458Orientation.signs 0 box10458_13_gram4_right

private def box10458_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram4_right 0 0 3 4 (72794338036553) false).map Grid.toRows)
private def box10458_13_gram6_left : Option (Grid 12) := box10458_13_gram6_leftRows.map Grid.ofRows
private theorem box10458_13_gram6_left_eq : splitChild? row10458Orientation.signs box10458_13_gram4_right 0 0 3 4 (72794338036553) false = box10458_13_gram6_left := by decide +kernel

private def box10458_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram4_right 0 0 3 4 (72794338036553) true).map Grid.toRows)
private def box10458_13_gram6_right : Option (Grid 12) := box10458_13_gram6_rightRows.map Grid.ofRows
private theorem box10458_13_gram6_right_eq : splitChild? row10458Orientation.signs box10458_13_gram4_right 0 0 3 4 (72794338036553) true = box10458_13_gram6_right := by decide +kernel

private def box10458_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram6_left.bind (run row10458Orientation.signs 2 0x43104083))).map Grid.toRows)
private def box10458_13_gram7_run0 : Option (Grid 12) := box10458_13_gram7_run0Rows.map Grid.ofRows
private theorem box10458_13_gram7_run0_eq : (box10458_13_gram6_left.bind (run row10458Orientation.signs 2 0x43104083)) = box10458_13_gram7_run0 := by decide +kernel

private theorem box10458_13_gram7_run : box10458_13_gram6_left.bind (run row10458Orientation.signs 2 0x43104083) = box10458_13_gram7_run0 :=
  box10458_13_gram7_run0_eq

def box10458_13_gram7 : Tree 12 := .close 2 0x43104083
private theorem box10458_13_gram7_checked : box10458_13_gram7.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram7_run (by decide +kernel)

private def box10458_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram6_right.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_13_gram8_run0 : Option (Grid 12) := box10458_13_gram8_run0Rows.map Grid.ofRows
private theorem box10458_13_gram8_run0_eq : (box10458_13_gram6_right.bind (run row10458Orientation.signs 1 0x9043)) = box10458_13_gram8_run0 := by decide +kernel

private theorem box10458_13_gram8_run : box10458_13_gram6_right.bind (run row10458Orientation.signs 1 0x9043) = box10458_13_gram8_run0 :=
  box10458_13_gram8_run0_eq

def box10458_13_gram8 : Tree 12 := .close 1 0x9043
private theorem box10458_13_gram8_checked : box10458_13_gram8.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram8_run (by decide +kernel)

def box10458_13_gram6 : Tree 12 := .split 0 0x0 3 4 (72794338036553) box10458_13_gram7 box10458_13_gram8
private theorem box10458_13_gram6_checked : box10458_13_gram6.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram6_run box10458_13_gram6_left_eq box10458_13_gram6_right_eq box10458_13_gram7_checked box10458_13_gram8_checked

def box10458_13_gram4 : Tree 12 := .split 2 0x43804083 3 9 (-148204316194301) box10458_13_gram5 box10458_13_gram6
private theorem box10458_13_gram4_checked : box10458_13_gram4.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram4_run box10458_13_gram4_left_eq box10458_13_gram4_right_eq box10458_13_gram5_checked box10458_13_gram6_checked

private def box10458_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram3_right.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_13_gram9_run0 : Option (Grid 12) := box10458_13_gram9_run0Rows.map Grid.ofRows
private theorem box10458_13_gram9_run0_eq : (box10458_13_gram3_right.bind (run row10458Orientation.signs 1 0x9043)) = box10458_13_gram9_run0 := by decide +kernel

private theorem box10458_13_gram9_run : box10458_13_gram3_right.bind (run row10458Orientation.signs 1 0x9043) = box10458_13_gram9_run0 :=
  box10458_13_gram9_run0_eq

def box10458_13_gram9 : Tree 12 := .close 1 0x9043
private theorem box10458_13_gram9_checked : box10458_13_gram9.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram9_run (by decide +kernel)

def box10458_13_gram3 : Tree 12 := .split 0 0x0 3 4 (85292671095125) box10458_13_gram4 box10458_13_gram9
private theorem box10458_13_gram3_checked : box10458_13_gram3.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram3_run box10458_13_gram3_left_eq box10458_13_gram3_right_eq box10458_13_gram4_checked box10458_13_gram9_checked

def box10458_13_gram1 : Tree 12 := .split 0 0x0 3 9 (-166869463453664) box10458_13_gram2 box10458_13_gram3
theorem box10458_13_gram1_checked : box10458_13_gram1.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram1_run box10458_13_gram1_left_eq box10458_13_gram1_right_eq box10458_13_gram2_checked box10458_13_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
