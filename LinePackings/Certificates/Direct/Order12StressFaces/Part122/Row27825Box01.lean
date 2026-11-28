module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27825 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27825_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27825Pattern row27825Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27825_1_start : Option (Grid 12) := box27825_1_startRows.map Grid.ofRows
private theorem box27825_1_start_eq : (some (angleStart row27825Pattern row27825Cuts (204157319045446, 204526754952379))) = box27825_1_start := by decide +kernel

private def box27825_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_1_start.bind (run row27825Orientation.signs 6 0x3210a2812150a0415021a184))).map Grid.toRows)
private def box27825_1_gram0_run0 : Option (Grid 12) := box27825_1_gram0_run0Rows.map Grid.ofRows
private theorem box27825_1_gram0_run0_eq : (box27825_1_start.bind (run row27825Orientation.signs 6 0x3210a2812150a0415021a184)) = box27825_1_gram0_run0 := by decide +kernel

private theorem box27825_1_gram0_run : box27825_1_start.bind (run row27825Orientation.signs 6 0x3210a2812150a0415021a184) = box27825_1_gram0_run0 :=
  box27825_1_gram0_run0_eq

private def box27825_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_1_gram0_run0 0 0 0 7 (109603744591009) false).map Grid.toRows)
private def box27825_1_gram0_left : Option (Grid 12) := box27825_1_gram0_leftRows.map Grid.ofRows
private theorem box27825_1_gram0_left_eq : splitChild? row27825Orientation.signs box27825_1_gram0_run0 0 0 0 7 (109603744591009) false = box27825_1_gram0_left := by decide +kernel

private def box27825_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_1_gram0_run0 0 0 0 7 (109603744591009) true).map Grid.toRows)
private def box27825_1_gram0_right : Option (Grid 12) := box27825_1_gram0_rightRows.map Grid.ofRows
private theorem box27825_1_gram0_right_eq : splitChild? row27825Orientation.signs box27825_1_gram0_run0 0 0 0 7 (109603744591009) true = box27825_1_gram0_right := by decide +kernel

private def box27825_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_1_gram0_left.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_1_gram1_run0 : Option (Grid 12) := box27825_1_gram1_run0Rows.map Grid.ofRows
private theorem box27825_1_gram1_run0_eq : (box27825_1_gram0_left.bind (run row27825Orientation.signs 1 0xa072)) = box27825_1_gram1_run0 := by decide +kernel

private theorem box27825_1_gram1_run : box27825_1_gram0_left.bind (run row27825Orientation.signs 1 0xa072) = box27825_1_gram1_run0 :=
  box27825_1_gram1_run0_eq

private def box27825_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_1_gram1_run0 0 0 0 8 (112005162850217) false).map Grid.toRows)
private def box27825_1_gram1_left : Option (Grid 12) := box27825_1_gram1_leftRows.map Grid.ofRows
private theorem box27825_1_gram1_left_eq : splitChild? row27825Orientation.signs box27825_1_gram1_run0 0 0 0 8 (112005162850217) false = box27825_1_gram1_left := by decide +kernel

private def box27825_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_1_gram1_run0 0 0 0 8 (112005162850217) true).map Grid.toRows)
private def box27825_1_gram1_right : Option (Grid 12) := box27825_1_gram1_rightRows.map Grid.ofRows
private theorem box27825_1_gram1_right_eq : splitChild? row27825Orientation.signs box27825_1_gram1_run0 0 0 0 8 (112005162850217) true = box27825_1_gram1_right := by decide +kernel

private def box27825_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_1_gram1_left.bind (run row27825Orientation.signs 2 0x40a8a081))).map Grid.toRows)
private def box27825_1_gram2_run0 : Option (Grid 12) := box27825_1_gram2_run0Rows.map Grid.ofRows
private theorem box27825_1_gram2_run0_eq : (box27825_1_gram1_left.bind (run row27825Orientation.signs 2 0x40a8a081)) = box27825_1_gram2_run0 := by decide +kernel

private theorem box27825_1_gram2_run : box27825_1_gram1_left.bind (run row27825Orientation.signs 2 0x40a8a081) = box27825_1_gram2_run0 :=
  box27825_1_gram2_run0_eq

private def box27825_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_1_gram2_run0 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27825_1_gram2_left : Option (Grid 12) := box27825_1_gram2_leftRows.map Grid.ofRows
private theorem box27825_1_gram2_left_eq : splitChild? row27825Orientation.signs box27825_1_gram2_run0 0 0 0 7 (62142239410324) false = box27825_1_gram2_left := by decide +kernel

private def box27825_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_1_gram2_run0 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27825_1_gram2_right : Option (Grid 12) := box27825_1_gram2_rightRows.map Grid.ofRows
private theorem box27825_1_gram2_right_eq : splitChild? row27825Orientation.signs box27825_1_gram2_run0 0 0 0 7 (62142239410324) true = box27825_1_gram2_right := by decide +kernel

private def box27825_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_1_gram2_left.bind (run row27825Orientation.signs 7 0x3098908780a470a4a07274909780))).map Grid.toRows)
private def box27825_1_gram3_run0 : Option (Grid 12) := box27825_1_gram3_run0Rows.map Grid.ofRows
private theorem box27825_1_gram3_run0_eq : (box27825_1_gram2_left.bind (run row27825Orientation.signs 7 0x3098908780a470a4a07274909780)) = box27825_1_gram3_run0 := by decide +kernel

private theorem box27825_1_gram3_run : box27825_1_gram2_left.bind (run row27825Orientation.signs 7 0x3098908780a470a4a07274909780) = box27825_1_gram3_run0 :=
  box27825_1_gram3_run0_eq

def box27825_1_gram3 : Tree 12 := .close 7 0x3098908780a470a4a07274909780
private theorem box27825_1_gram3_checked : box27825_1_gram3.checkToFrom row27825Orientation.signs (fun _ => false) box27825_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27825_1_gram3_run (by decide +kernel)

private def box27825_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_1_gram2_right.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_1_gram4_run0 : Option (Grid 12) := box27825_1_gram4_run0Rows.map Grid.ofRows
private theorem box27825_1_gram4_run0_eq : (box27825_1_gram2_right.bind (run row27825Orientation.signs 1 0xa072)) = box27825_1_gram4_run0 := by decide +kernel

private theorem box27825_1_gram4_run : box27825_1_gram2_right.bind (run row27825Orientation.signs 1 0xa072) = box27825_1_gram4_run0 :=
  box27825_1_gram4_run0_eq

def box27825_1_gram4 : Tree 12 := .close 1 0xa072
private theorem box27825_1_gram4_checked : box27825_1_gram4.checkToFrom row27825Orientation.signs (fun _ => false) box27825_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box27825_1_gram4_run (by decide +kernel)

def box27825_1_gram2 : Tree 12 := .split 2 0x40a8a081 0 7 (62142239410324) box27825_1_gram3 box27825_1_gram4
private theorem box27825_1_gram2_checked : box27825_1_gram2.checkToFrom row27825Orientation.signs (fun _ => false) box27825_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27825_1_gram2_run box27825_1_gram2_left_eq box27825_1_gram2_right_eq box27825_1_gram3_checked box27825_1_gram4_checked

private def box27825_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_1_gram1_right.bind (run row27825Orientation.signs 1 0xa084))).map Grid.toRows)
private def box27825_1_gram5_run0 : Option (Grid 12) := box27825_1_gram5_run0Rows.map Grid.ofRows
private theorem box27825_1_gram5_run0_eq : (box27825_1_gram1_right.bind (run row27825Orientation.signs 1 0xa084)) = box27825_1_gram5_run0 := by decide +kernel

private theorem box27825_1_gram5_run : box27825_1_gram1_right.bind (run row27825Orientation.signs 1 0xa084) = box27825_1_gram5_run0 :=
  box27825_1_gram5_run0_eq

private def box27825_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_1_gram5_run0 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27825_1_gram5_left : Option (Grid 12) := box27825_1_gram5_leftRows.map Grid.ofRows
private theorem box27825_1_gram5_left_eq : splitChild? row27825Orientation.signs box27825_1_gram5_run0 0 0 0 7 (62142239410324) false = box27825_1_gram5_left := by decide +kernel

private def box27825_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_1_gram5_run0 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27825_1_gram5_right : Option (Grid 12) := box27825_1_gram5_rightRows.map Grid.ofRows
private theorem box27825_1_gram5_right_eq : splitChild? row27825Orientation.signs box27825_1_gram5_run0 0 0 0 7 (62142239410324) true = box27825_1_gram5_right := by decide +kernel

private def box27825_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_1_gram5_left.bind (run row27825Orientation.signs 9 0xa870a84040a880a780a4a0848073a0727320))).map Grid.toRows)
private def box27825_1_gram6_run0 : Option (Grid 12) := box27825_1_gram6_run0Rows.map Grid.ofRows
private theorem box27825_1_gram6_run0_eq : (box27825_1_gram5_left.bind (run row27825Orientation.signs 9 0xa870a84040a880a780a4a0848073a0727320)) = box27825_1_gram6_run0 := by decide +kernel

private theorem box27825_1_gram6_run : box27825_1_gram5_left.bind (run row27825Orientation.signs 9 0xa870a84040a880a780a4a0848073a0727320) = box27825_1_gram6_run0 :=
  box27825_1_gram6_run0_eq

def box27825_1_gram6 : Tree 12 := .close 9 0xa870a84040a880a780a4a0848073a0727320
private theorem box27825_1_gram6_checked : box27825_1_gram6.checkToFrom row27825Orientation.signs (fun _ => false) box27825_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box27825_1_gram6_run (by decide +kernel)

private def box27825_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_1_gram5_right.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_1_gram7_run0 : Option (Grid 12) := box27825_1_gram7_run0Rows.map Grid.ofRows
private theorem box27825_1_gram7_run0_eq : (box27825_1_gram5_right.bind (run row27825Orientation.signs 1 0xa072)) = box27825_1_gram7_run0 := by decide +kernel

private theorem box27825_1_gram7_run : box27825_1_gram5_right.bind (run row27825Orientation.signs 1 0xa072) = box27825_1_gram7_run0 :=
  box27825_1_gram7_run0_eq

def box27825_1_gram7 : Tree 12 := .close 1 0xa072
private theorem box27825_1_gram7_checked : box27825_1_gram7.checkToFrom row27825Orientation.signs (fun _ => false) box27825_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box27825_1_gram7_run (by decide +kernel)

def box27825_1_gram5 : Tree 12 := .split 1 0xa084 0 7 (62142239410324) box27825_1_gram6 box27825_1_gram7
private theorem box27825_1_gram5_checked : box27825_1_gram5.checkToFrom row27825Orientation.signs (fun _ => false) box27825_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27825_1_gram5_run box27825_1_gram5_left_eq box27825_1_gram5_right_eq box27825_1_gram6_checked box27825_1_gram7_checked

def box27825_1_gram1 : Tree 12 := .split 1 0xa072 0 8 (112005162850217) box27825_1_gram2 box27825_1_gram5
private theorem box27825_1_gram1_checked : box27825_1_gram1.checkToFrom row27825Orientation.signs (fun _ => false) box27825_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27825_1_gram1_run box27825_1_gram1_left_eq box27825_1_gram1_right_eq box27825_1_gram2_checked box27825_1_gram5_checked

private def box27825_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_1_gram0_right.bind (run row27825Orientation.signs 8 0x908484a0a84040a880a4a08480a4a072))).map Grid.toRows)
private def box27825_1_gram8_run0 : Option (Grid 12) := box27825_1_gram8_run0Rows.map Grid.ofRows
private theorem box27825_1_gram8_run0_eq : (box27825_1_gram0_right.bind (run row27825Orientation.signs 8 0x908484a0a84040a880a4a08480a4a072)) = box27825_1_gram8_run0 := by decide +kernel

private theorem box27825_1_gram8_run : box27825_1_gram0_right.bind (run row27825Orientation.signs 8 0x908484a0a84040a880a4a08480a4a072) = box27825_1_gram8_run0 :=
  box27825_1_gram8_run0_eq

def box27825_1_gram8 : Tree 12 := .close 8 0x908484a0a84040a880a4a08480a4a072
private theorem box27825_1_gram8_checked : box27825_1_gram8.checkToFrom row27825Orientation.signs (fun _ => false) box27825_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box27825_1_gram8_run (by decide +kernel)

def box27825_1_gram0 : Tree 12 := .split 6 0x3210a2812150a0415021a184 0 7 (109603744591009) box27825_1_gram1 box27825_1_gram8
private theorem box27825_1_gram0_checked : box27825_1_gram0.checkToFrom row27825Orientation.signs (fun _ => false) box27825_1_start = true :=
  Tree.checkToFrom_split_eq box27825_1_gram0_run box27825_1_gram0_left_eq box27825_1_gram0_right_eq box27825_1_gram1_checked box27825_1_gram8_checked

def box27825_1 : CoherenceTree 12 := .box box27825_1_gram0

theorem box27825_1_checked : box27825_1.withAngles row27825Pattern row27825Orientation.signs row27825Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27825Pattern) (s := row27825Orientation.signs) (cuts := row27825Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27825_1_gram0)
    box27825_1_start_eq box27825_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
