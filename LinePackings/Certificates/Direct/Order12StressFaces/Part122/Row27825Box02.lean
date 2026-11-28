module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27825 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27825_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27825Pattern row27825Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27825_2_start : Option (Grid 12) := box27825_2_startRows.map Grid.ofRows
private theorem box27825_2_start_eq : (some (angleStart row27825Pattern row27825Cuts (204526754952379, 204896190859312))) = box27825_2_start := by decide +kernel

private def box27825_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_2_start.bind (run row27825Orientation.signs 3 0xa0412150a184))).map Grid.toRows)
private def box27825_2_gram0_run0 : Option (Grid 12) := box27825_2_gram0_run0Rows.map Grid.ofRows
private theorem box27825_2_gram0_run0_eq : (box27825_2_start.bind (run row27825Orientation.signs 3 0xa0412150a184)) = box27825_2_gram0_run0 := by decide +kernel

private theorem box27825_2_gram0_run : box27825_2_start.bind (run row27825Orientation.signs 3 0xa0412150a184) = box27825_2_gram0_run0 :=
  box27825_2_gram0_run0_eq

private def box27825_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_2_gram0_run0 0 0 0 7 (110324860391599) false).map Grid.toRows)
private def box27825_2_gram0_left : Option (Grid 12) := box27825_2_gram0_leftRows.map Grid.ofRows
private theorem box27825_2_gram0_left_eq : splitChild? row27825Orientation.signs box27825_2_gram0_run0 0 0 0 7 (110324860391599) false = box27825_2_gram0_left := by decide +kernel

private def box27825_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_2_gram0_run0 0 0 0 7 (110324860391599) true).map Grid.toRows)
private def box27825_2_gram0_right : Option (Grid 12) := box27825_2_gram0_rightRows.map Grid.ofRows
private theorem box27825_2_gram0_right_eq : splitChild? row27825Orientation.signs box27825_2_gram0_run0 0 0 0 7 (110324860391599) true = box27825_2_gram0_right := by decide +kernel

private theorem box27825_2_gram1_run : box27825_2_gram0_left.bind (run row27825Orientation.signs 0 0x0) = box27825_2_gram0_left :=
  run_from_zero row27825Orientation.signs 0 box27825_2_gram0_left

private def box27825_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_2_gram0_left 0 0 0 8 (112690954108126) false).map Grid.toRows)
private def box27825_2_gram1_left : Option (Grid 12) := box27825_2_gram1_leftRows.map Grid.ofRows
private theorem box27825_2_gram1_left_eq : splitChild? row27825Orientation.signs box27825_2_gram0_left 0 0 0 8 (112690954108126) false = box27825_2_gram1_left := by decide +kernel

private def box27825_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_2_gram0_left 0 0 0 8 (112690954108126) true).map Grid.toRows)
private def box27825_2_gram1_right : Option (Grid 12) := box27825_2_gram1_rightRows.map Grid.ofRows
private theorem box27825_2_gram1_right_eq : splitChild? row27825Orientation.signs box27825_2_gram0_left 0 0 0 8 (112690954108126) true = box27825_2_gram1_right := by decide +kernel

private def box27825_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_2_gram1_left.bind (run row27825Orientation.signs 1 0xa081))).map Grid.toRows)
private def box27825_2_gram2_run0 : Option (Grid 12) := box27825_2_gram2_run0Rows.map Grid.ofRows
private theorem box27825_2_gram2_run0_eq : (box27825_2_gram1_left.bind (run row27825Orientation.signs 1 0xa081)) = box27825_2_gram2_run0 := by decide +kernel

private theorem box27825_2_gram2_run : box27825_2_gram1_left.bind (run row27825Orientation.signs 1 0xa081) = box27825_2_gram2_run0 :=
  box27825_2_gram2_run0_eq

private def box27825_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_2_gram2_run0 0 0 0 7 (63039195157742) false).map Grid.toRows)
private def box27825_2_gram2_left : Option (Grid 12) := box27825_2_gram2_leftRows.map Grid.ofRows
private theorem box27825_2_gram2_left_eq : splitChild? row27825Orientation.signs box27825_2_gram2_run0 0 0 0 7 (63039195157742) false = box27825_2_gram2_left := by decide +kernel

private def box27825_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_2_gram2_run0 0 0 0 7 (63039195157742) true).map Grid.toRows)
private def box27825_2_gram2_right : Option (Grid 12) := box27825_2_gram2_rightRows.map Grid.ofRows
private theorem box27825_2_gram2_right_eq : splitChild? row27825Orientation.signs box27825_2_gram2_run0 0 0 0 7 (63039195157742) true = box27825_2_gram2_right := by decide +kernel

private def box27825_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_2_gram2_left.bind (run row27825Orientation.signs 4 0x841040a880a4a072))).map Grid.toRows)
private def box27825_2_gram3_run0 : Option (Grid 12) := box27825_2_gram3_run0Rows.map Grid.ofRows
private theorem box27825_2_gram3_run0_eq : (box27825_2_gram2_left.bind (run row27825Orientation.signs 4 0x841040a880a4a072)) = box27825_2_gram3_run0 := by decide +kernel

private theorem box27825_2_gram3_run : box27825_2_gram2_left.bind (run row27825Orientation.signs 4 0x841040a880a4a072) = box27825_2_gram3_run0 :=
  box27825_2_gram3_run0_eq

def box27825_2_gram3 : Tree 12 := .close 4 0x841040a880a4a072
private theorem box27825_2_gram3_checked : box27825_2_gram3.checkToFrom row27825Orientation.signs (fun _ => false) box27825_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27825_2_gram3_run (by decide +kernel)

private def box27825_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_2_gram2_right.bind (run row27825Orientation.signs 2 0xa072a281))).map Grid.toRows)
private def box27825_2_gram4_run0 : Option (Grid 12) := box27825_2_gram4_run0Rows.map Grid.ofRows
private theorem box27825_2_gram4_run0_eq : (box27825_2_gram2_right.bind (run row27825Orientation.signs 2 0xa072a281)) = box27825_2_gram4_run0 := by decide +kernel

private theorem box27825_2_gram4_run : box27825_2_gram2_right.bind (run row27825Orientation.signs 2 0xa072a281) = box27825_2_gram4_run0 :=
  box27825_2_gram4_run0_eq

def box27825_2_gram4 : Tree 12 := .close 2 0xa072a281
private theorem box27825_2_gram4_checked : box27825_2_gram4.checkToFrom row27825Orientation.signs (fun _ => false) box27825_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box27825_2_gram4_run (by decide +kernel)

def box27825_2_gram2 : Tree 12 := .split 1 0xa081 0 7 (63039195157742) box27825_2_gram3 box27825_2_gram4
private theorem box27825_2_gram2_checked : box27825_2_gram2.checkToFrom row27825Orientation.signs (fun _ => false) box27825_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27825_2_gram2_run box27825_2_gram2_left_eq box27825_2_gram2_right_eq box27825_2_gram3_checked box27825_2_gram4_checked

private def box27825_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_2_gram1_right.bind (run row27825Orientation.signs 1 0xa084))).map Grid.toRows)
private def box27825_2_gram5_run0 : Option (Grid 12) := box27825_2_gram5_run0Rows.map Grid.ofRows
private theorem box27825_2_gram5_run0_eq : (box27825_2_gram1_right.bind (run row27825Orientation.signs 1 0xa084)) = box27825_2_gram5_run0 := by decide +kernel

private theorem box27825_2_gram5_run : box27825_2_gram1_right.bind (run row27825Orientation.signs 1 0xa084) = box27825_2_gram5_run0 :=
  box27825_2_gram5_run0_eq

private def box27825_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_2_gram5_run0 0 0 0 7 (63039195157742) false).map Grid.toRows)
private def box27825_2_gram5_left : Option (Grid 12) := box27825_2_gram5_leftRows.map Grid.ofRows
private theorem box27825_2_gram5_left_eq : splitChild? row27825Orientation.signs box27825_2_gram5_run0 0 0 0 7 (63039195157742) false = box27825_2_gram5_left := by decide +kernel

private def box27825_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_2_gram5_run0 0 0 0 7 (63039195157742) true).map Grid.toRows)
private def box27825_2_gram5_right : Option (Grid 12) := box27825_2_gram5_rightRows.map Grid.ofRows
private theorem box27825_2_gram5_right_eq : splitChild? row27825Orientation.signs box27825_2_gram5_run0 0 0 0 7 (63039195157742) true = box27825_2_gram5_right := by decide +kernel

private def box27825_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_2_gram5_left.bind (run row27825Orientation.signs 7 0xa84040a880a780a4a08480a7a072))).map Grid.toRows)
private def box27825_2_gram6_run0 : Option (Grid 12) := box27825_2_gram6_run0Rows.map Grid.ofRows
private theorem box27825_2_gram6_run0_eq : (box27825_2_gram5_left.bind (run row27825Orientation.signs 7 0xa84040a880a780a4a08480a7a072)) = box27825_2_gram6_run0 := by decide +kernel

private theorem box27825_2_gram6_run : box27825_2_gram5_left.bind (run row27825Orientation.signs 7 0xa84040a880a780a4a08480a7a072) = box27825_2_gram6_run0 :=
  box27825_2_gram6_run0_eq

def box27825_2_gram6 : Tree 12 := .close 7 0xa84040a880a780a4a08480a7a072
private theorem box27825_2_gram6_checked : box27825_2_gram6.checkToFrom row27825Orientation.signs (fun _ => false) box27825_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box27825_2_gram6_run (by decide +kernel)

private def box27825_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_2_gram5_right.bind (run row27825Orientation.signs 2 0xa072a281))).map Grid.toRows)
private def box27825_2_gram7_run0 : Option (Grid 12) := box27825_2_gram7_run0Rows.map Grid.ofRows
private theorem box27825_2_gram7_run0_eq : (box27825_2_gram5_right.bind (run row27825Orientation.signs 2 0xa072a281)) = box27825_2_gram7_run0 := by decide +kernel

private theorem box27825_2_gram7_run : box27825_2_gram5_right.bind (run row27825Orientation.signs 2 0xa072a281) = box27825_2_gram7_run0 :=
  box27825_2_gram7_run0_eq

def box27825_2_gram7 : Tree 12 := .close 2 0xa072a281
private theorem box27825_2_gram7_checked : box27825_2_gram7.checkToFrom row27825Orientation.signs (fun _ => false) box27825_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box27825_2_gram7_run (by decide +kernel)

def box27825_2_gram5 : Tree 12 := .split 1 0xa084 0 7 (63039195157742) box27825_2_gram6 box27825_2_gram7
private theorem box27825_2_gram5_checked : box27825_2_gram5.checkToFrom row27825Orientation.signs (fun _ => false) box27825_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27825_2_gram5_run box27825_2_gram5_left_eq box27825_2_gram5_right_eq box27825_2_gram6_checked box27825_2_gram7_checked

def box27825_2_gram1 : Tree 12 := .split 0 0x0 0 8 (112690954108126) box27825_2_gram2 box27825_2_gram5
private theorem box27825_2_gram1_checked : box27825_2_gram1.checkToFrom row27825Orientation.signs (fun _ => false) box27825_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27825_2_gram1_run box27825_2_gram1_left_eq box27825_2_gram1_right_eq box27825_2_gram2_checked box27825_2_gram5_checked

private def box27825_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_2_gram0_right.bind (run row27825Orientation.signs 8 0x80a4a072a281215050a7a084a072a281))).map Grid.toRows)
private def box27825_2_gram8_run0 : Option (Grid 12) := box27825_2_gram8_run0Rows.map Grid.ofRows
private theorem box27825_2_gram8_run0_eq : (box27825_2_gram0_right.bind (run row27825Orientation.signs 8 0x80a4a072a281215050a7a084a072a281)) = box27825_2_gram8_run0 := by decide +kernel

private theorem box27825_2_gram8_run : box27825_2_gram0_right.bind (run row27825Orientation.signs 8 0x80a4a072a281215050a7a084a072a281) = box27825_2_gram8_run0 :=
  box27825_2_gram8_run0_eq

private def box27825_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_2_gram8_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box27825_2_gram8_left : Option (Grid 12) := box27825_2_gram8_leftRows.map Grid.ofRows
private theorem box27825_2_gram8_left_eq : splitChild? row27825Orientation.signs box27825_2_gram8_run0 0 0 0 7 (157610525625455) false = box27825_2_gram8_left := by decide +kernel

private def box27825_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_2_gram8_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box27825_2_gram8_right : Option (Grid 12) := box27825_2_gram8_rightRows.map Grid.ofRows
private theorem box27825_2_gram8_right_eq : splitChild? row27825Orientation.signs box27825_2_gram8_run0 0 0 0 7 (157610525625455) true = box27825_2_gram8_right := by decide +kernel

private def box27825_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_2_gram8_left.bind (run row27825Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27825_2_gram9_run0 : Option (Grid 12) := box27825_2_gram9_run0Rows.map Grid.ofRows
private theorem box27825_2_gram9_run0_eq : (box27825_2_gram8_left.bind (run row27825Orientation.signs 1 0xa072)) = box27825_2_gram9_run0 := by decide +kernel

private theorem box27825_2_gram9_run : box27825_2_gram8_left.bind (run row27825Orientation.signs 1 0xa072) = box27825_2_gram9_run0 :=
  box27825_2_gram9_run0_eq

def box27825_2_gram9 : Tree 12 := .close 1 0xa072
private theorem box27825_2_gram9_checked : box27825_2_gram9.checkToFrom row27825Orientation.signs (fun _ => false) box27825_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27825_2_gram9_run (by decide +kernel)

private def box27825_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_2_gram8_right.bind (run row27825Orientation.signs 5 0xa84040a8a072a2818270))).map Grid.toRows)
private def box27825_2_gram10_run0 : Option (Grid 12) := box27825_2_gram10_run0Rows.map Grid.ofRows
private theorem box27825_2_gram10_run0_eq : (box27825_2_gram8_right.bind (run row27825Orientation.signs 5 0xa84040a8a072a2818270)) = box27825_2_gram10_run0 := by decide +kernel

private theorem box27825_2_gram10_run : box27825_2_gram8_right.bind (run row27825Orientation.signs 5 0xa84040a8a072a2818270) = box27825_2_gram10_run0 :=
  box27825_2_gram10_run0_eq

def box27825_2_gram10 : Tree 12 := .close 5 0xa84040a8a072a2818270
private theorem box27825_2_gram10_checked : box27825_2_gram10.checkToFrom row27825Orientation.signs (fun _ => false) box27825_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box27825_2_gram10_run (by decide +kernel)

def box27825_2_gram8 : Tree 12 := .split 8 0x80a4a072a281215050a7a084a072a281 0 7 (157610525625455) box27825_2_gram9 box27825_2_gram10
private theorem box27825_2_gram8_checked : box27825_2_gram8.checkToFrom row27825Orientation.signs (fun _ => false) box27825_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27825_2_gram8_run box27825_2_gram8_left_eq box27825_2_gram8_right_eq box27825_2_gram9_checked box27825_2_gram10_checked

def box27825_2_gram0 : Tree 12 := .split 3 0xa0412150a184 0 7 (110324860391599) box27825_2_gram1 box27825_2_gram8
private theorem box27825_2_gram0_checked : box27825_2_gram0.checkToFrom row27825Orientation.signs (fun _ => false) box27825_2_start = true :=
  Tree.checkToFrom_split_eq box27825_2_gram0_run box27825_2_gram0_left_eq box27825_2_gram0_right_eq box27825_2_gram1_checked box27825_2_gram8_checked

def box27825_2 : CoherenceTree 12 := .box box27825_2_gram0

theorem box27825_2_checked : box27825_2.withAngles row27825Pattern row27825Orientation.signs row27825Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27825Pattern) (s := row27825Orientation.signs) (cuts := row27825Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27825_2_gram0)
    box27825_2_start_eq box27825_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
