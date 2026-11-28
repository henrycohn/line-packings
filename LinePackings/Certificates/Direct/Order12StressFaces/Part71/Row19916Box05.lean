module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19916 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19916_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19916Pattern row19916Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box19916_5_start : Option (Grid 12) := box19916_5_startRows.map Grid.ofRows
private theorem box19916_5_start_eq : (some (angleStart row19916Pattern row19916Cuts (205635062673177, 206004498580110))) = box19916_5_start := by decide +kernel

private def box19916_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_5_start.bind (run row19916Orientation.signs 14 0x6152653221303210215321303210215321303210b17564a375632153))).map Grid.toRows)
private def box19916_5_gram0_run0 : Option (Grid 12) := box19916_5_gram0_run0Rows.map Grid.ofRows
private theorem box19916_5_gram0_run0_eq : (box19916_5_start.bind (run row19916Orientation.signs 14 0x6152653221303210215321303210215321303210b17564a375632153)) = box19916_5_gram0_run0 := by decide +kernel

private theorem box19916_5_gram0_run : box19916_5_start.bind (run row19916Orientation.signs 14 0x6152653221303210215321303210215321303210b17564a375632153) = box19916_5_gram0_run0 :=
  box19916_5_gram0_run0_eq

private def box19916_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_5_gram0_run0 0 0 1 9 (112494026408898) false).map Grid.toRows)
private def box19916_5_gram0_left : Option (Grid 12) := box19916_5_gram0_leftRows.map Grid.ofRows
private theorem box19916_5_gram0_left_eq : splitChild? row19916Orientation.signs box19916_5_gram0_run0 0 0 1 9 (112494026408898) false = box19916_5_gram0_left := by decide +kernel

private def box19916_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_5_gram0_run0 0 0 1 9 (112494026408898) true).map Grid.toRows)
private def box19916_5_gram0_right : Option (Grid 12) := box19916_5_gram0_rightRows.map Grid.ofRows
private theorem box19916_5_gram0_right_eq : splitChild? row19916Orientation.signs box19916_5_gram0_run0 0 0 1 9 (112494026408898) true = box19916_5_gram0_right := by decide +kernel

private def box19916_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_5_gram0_left.bind (run row19916Orientation.signs 7 0xb192913292b1b291932121303210))).map Grid.toRows)
private def box19916_5_gram1_run0 : Option (Grid 12) := box19916_5_gram1_run0Rows.map Grid.ofRows
private theorem box19916_5_gram1_run0_eq : (box19916_5_gram0_left.bind (run row19916Orientation.signs 7 0xb192913292b1b291932121303210)) = box19916_5_gram1_run0 := by decide +kernel

private theorem box19916_5_gram1_run : box19916_5_gram0_left.bind (run row19916Orientation.signs 7 0xb192913292b1b291932121303210) = box19916_5_gram1_run0 :=
  box19916_5_gram1_run0_eq

def box19916_5_gram1 : Tree 12 := .close 7 0xb192913292b1b291932121303210
private theorem box19916_5_gram1_checked : box19916_5_gram1.checkToFrom row19916Orientation.signs (fun _ => false) box19916_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box19916_5_gram1_run (by decide +kernel)

private def box19916_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_5_gram0_right.bind (run row19916Orientation.signs 17 0xb2658163653261326032502121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19916_5_gram2_run0 : Option (Grid 12) := box19916_5_gram2_run0Rows.map Grid.ofRows
private theorem box19916_5_gram2_run0_eq : (box19916_5_gram0_right.bind (run row19916Orientation.signs 17 0xb2658163653261326032502121303210215321303210215321303210215321303210)) = box19916_5_gram2_run0 := by decide +kernel

private theorem box19916_5_gram2_run : box19916_5_gram0_right.bind (run row19916Orientation.signs 17 0xb2658163653261326032502121303210215321303210215321303210215321303210) = box19916_5_gram2_run0 :=
  box19916_5_gram2_run0_eq

private def box19916_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_5_gram2_run0 0 0 1 8 (126243545722999) false).map Grid.toRows)
private def box19916_5_gram2_left : Option (Grid 12) := box19916_5_gram2_leftRows.map Grid.ofRows
private theorem box19916_5_gram2_left_eq : splitChild? row19916Orientation.signs box19916_5_gram2_run0 0 0 1 8 (126243545722999) false = box19916_5_gram2_left := by decide +kernel

private def box19916_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_5_gram2_run0 0 0 1 8 (126243545722999) true).map Grid.toRows)
private def box19916_5_gram2_right : Option (Grid 12) := box19916_5_gram2_rightRows.map Grid.ofRows
private theorem box19916_5_gram2_right_eq : splitChild? row19916Orientation.signs box19916_5_gram2_run0 0 0 1 8 (126243545722999) true = box19916_5_gram2_right := by decide +kernel

private theorem box19916_5_gram3_run : box19916_5_gram2_left.bind (run row19916Orientation.signs 0 0x0) = box19916_5_gram2_left :=
  run_from_zero row19916Orientation.signs 0 box19916_5_gram2_left

private def box19916_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_5_gram2_left 0 0 1 8 (86363069294443) false).map Grid.toRows)
private def box19916_5_gram3_left : Option (Grid 12) := box19916_5_gram3_leftRows.map Grid.ofRows
private theorem box19916_5_gram3_left_eq : splitChild? row19916Orientation.signs box19916_5_gram2_left 0 0 1 8 (86363069294443) false = box19916_5_gram3_left := by decide +kernel

private def box19916_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_5_gram2_left 0 0 1 8 (86363069294443) true).map Grid.toRows)
private def box19916_5_gram3_right : Option (Grid 12) := box19916_5_gram3_rightRows.map Grid.ofRows
private theorem box19916_5_gram3_right_eq : splitChild? row19916Orientation.signs box19916_5_gram2_left 0 0 1 8 (86363069294443) true = box19916_5_gram3_right := by decide +kernel

private def box19916_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_5_gram3_left.bind (run row19916Orientation.signs 8 0x92319321213032102163938191866183))).map Grid.toRows)
private def box19916_5_gram4_run0 : Option (Grid 12) := box19916_5_gram4_run0Rows.map Grid.ofRows
private theorem box19916_5_gram4_run0_eq : (box19916_5_gram3_left.bind (run row19916Orientation.signs 8 0x92319321213032102163938191866183)) = box19916_5_gram4_run0 := by decide +kernel

private theorem box19916_5_gram4_run : box19916_5_gram3_left.bind (run row19916Orientation.signs 8 0x92319321213032102163938191866183) = box19916_5_gram4_run0 :=
  box19916_5_gram4_run0_eq

def box19916_5_gram4 : Tree 12 := .close 8 0x92319321213032102163938191866183
private theorem box19916_5_gram4_checked : box19916_5_gram4.checkToFrom row19916Orientation.signs (fun _ => false) box19916_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box19916_5_gram4_run (by decide +kernel)

private def box19916_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_5_gram3_right.bind (run row19916Orientation.signs 7 0x6021216021303210216360316198))).map Grid.toRows)
private def box19916_5_gram5_run0 : Option (Grid 12) := box19916_5_gram5_run0Rows.map Grid.ofRows
private theorem box19916_5_gram5_run0_eq : (box19916_5_gram3_right.bind (run row19916Orientation.signs 7 0x6021216021303210216360316198)) = box19916_5_gram5_run0 := by decide +kernel

private theorem box19916_5_gram5_run : box19916_5_gram3_right.bind (run row19916Orientation.signs 7 0x6021216021303210216360316198) = box19916_5_gram5_run0 :=
  box19916_5_gram5_run0_eq

def box19916_5_gram5 : Tree 12 := .close 7 0x6021216021303210216360316198
private theorem box19916_5_gram5_checked : box19916_5_gram5.checkToFrom row19916Orientation.signs (fun _ => false) box19916_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box19916_5_gram5_run (by decide +kernel)

def box19916_5_gram3 : Tree 12 := .split 0 0x0 1 8 (86363069294443) box19916_5_gram4 box19916_5_gram5
private theorem box19916_5_gram3_checked : box19916_5_gram3.checkToFrom row19916Orientation.signs (fun _ => false) box19916_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box19916_5_gram3_run box19916_5_gram3_left_eq box19916_5_gram3_right_eq box19916_5_gram4_checked box19916_5_gram5_checked

private def box19916_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_5_gram2_right.bind (run row19916Orientation.signs 2 0x95868531))).map Grid.toRows)
private def box19916_5_gram6_run0 : Option (Grid 12) := box19916_5_gram6_run0Rows.map Grid.ofRows
private theorem box19916_5_gram6_run0_eq : (box19916_5_gram2_right.bind (run row19916Orientation.signs 2 0x95868531)) = box19916_5_gram6_run0 := by decide +kernel

private theorem box19916_5_gram6_run : box19916_5_gram2_right.bind (run row19916Orientation.signs 2 0x95868531) = box19916_5_gram6_run0 :=
  box19916_5_gram6_run0_eq

private def box19916_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_5_gram6_run0 0 0 1 9 (159249262494504) false).map Grid.toRows)
private def box19916_5_gram6_left : Option (Grid 12) := box19916_5_gram6_leftRows.map Grid.ofRows
private theorem box19916_5_gram6_left_eq : splitChild? row19916Orientation.signs box19916_5_gram6_run0 0 0 1 9 (159249262494504) false = box19916_5_gram6_left := by decide +kernel

private def box19916_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_5_gram6_run0 0 0 1 9 (159249262494504) true).map Grid.toRows)
private def box19916_5_gram6_right : Option (Grid 12) := box19916_5_gram6_rightRows.map Grid.ofRows
private theorem box19916_5_gram6_right_eq : splitChild? row19916Orientation.signs box19916_5_gram6_run0 0 0 1 9 (159249262494504) true = box19916_5_gram6_right := by decide +kernel

private def box19916_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_5_gram6_left.bind (run row19916Orientation.signs 4 0x91b881966194b192))).map Grid.toRows)
private def box19916_5_gram7_run0 : Option (Grid 12) := box19916_5_gram7_run0Rows.map Grid.ofRows
private theorem box19916_5_gram7_run0_eq : (box19916_5_gram6_left.bind (run row19916Orientation.signs 4 0x91b881966194b192)) = box19916_5_gram7_run0 := by decide +kernel

private theorem box19916_5_gram7_run : box19916_5_gram6_left.bind (run row19916Orientation.signs 4 0x91b881966194b192) = box19916_5_gram7_run0 :=
  box19916_5_gram7_run0_eq

def box19916_5_gram7 : Tree 12 := .close 4 0x91b881966194b192
private theorem box19916_5_gram7_checked : box19916_5_gram7.checkToFrom row19916Orientation.signs (fun _ => false) box19916_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box19916_5_gram7_run (by decide +kernel)

private def box19916_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_5_gram6_right.bind (run row19916Orientation.signs 32 0x983193212150931091838153509293529052954190318596918354638153935295416498859654639541849064988496546364534391903164988496936564539541543164988496645343919341))).map Grid.toRows)
private def box19916_5_gram8_run0 : Option (Grid 12) := box19916_5_gram8_run0Rows.map Grid.ofRows
private theorem box19916_5_gram8_run0_eq : (box19916_5_gram6_right.bind (run row19916Orientation.signs 32 0x983193212150931091838153509293529052954190318596918354638153935295416498859654639541849064988496546364534391903164988496936564539541543164988496645343919341)) = box19916_5_gram8_run0 := by decide +kernel

private def box19916_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_5_gram8_run0.bind (run row19916Orientation.signs 7 0x9831932121509310918381535092))).map Grid.toRows)
private def box19916_5_gram8_run32 : Option (Grid 12) := box19916_5_gram8_run32Rows.map Grid.ofRows
private theorem box19916_5_gram8_run32_eq : (box19916_5_gram8_run0.bind (run row19916Orientation.signs 7 0x9831932121509310918381535092)) = box19916_5_gram8_run32 := by decide +kernel

private theorem box19916_5_gram8_run : box19916_5_gram6_right.bind (run row19916Orientation.signs 39 0x983193212150931091838153509293529052954190318596918354638153935295416498859654639541849064988496546364534391903164988496936564539541543164988496645343919341) = box19916_5_gram8_run32 :=
  run_from_eq row19916Orientation.signs 32 7 0x983193212150931091838153509293529052954190318596918354638153935295416498859654639541849064988496546364534391903164988496936564539541543164988496645343919341 box19916_5_gram8_run0_eq (box19916_5_gram8_run32_eq)

def box19916_5_gram8 : Tree 12 := .close 39 0x983193212150931091838153509293529052954190318596918354638153935295416498859654639541849064988496546364534391903164988496936564539541543164988496645343919341
private theorem box19916_5_gram8_checked : box19916_5_gram8.checkToFrom row19916Orientation.signs (fun _ => false) box19916_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box19916_5_gram8_run (by decide +kernel)

def box19916_5_gram6 : Tree 12 := .split 2 0x95868531 1 9 (159249262494504) box19916_5_gram7 box19916_5_gram8
private theorem box19916_5_gram6_checked : box19916_5_gram6.checkToFrom row19916Orientation.signs (fun _ => false) box19916_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box19916_5_gram6_run box19916_5_gram6_left_eq box19916_5_gram6_right_eq box19916_5_gram7_checked box19916_5_gram8_checked

def box19916_5_gram2 : Tree 12 := .split 17 0xb2658163653261326032502121303210215321303210215321303210215321303210 1 8 (126243545722999) box19916_5_gram3 box19916_5_gram6
private theorem box19916_5_gram2_checked : box19916_5_gram2.checkToFrom row19916Orientation.signs (fun _ => false) box19916_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box19916_5_gram2_run box19916_5_gram2_left_eq box19916_5_gram2_right_eq box19916_5_gram3_checked box19916_5_gram6_checked

def box19916_5_gram0 : Tree 12 := .split 14 0x6152653221303210215321303210215321303210b17564a375632153 1 9 (112494026408898) box19916_5_gram1 box19916_5_gram2
private theorem box19916_5_gram0_checked : box19916_5_gram0.checkToFrom row19916Orientation.signs (fun _ => false) box19916_5_start = true :=
  Tree.checkToFrom_split_eq box19916_5_gram0_run box19916_5_gram0_left_eq box19916_5_gram0_right_eq box19916_5_gram1_checked box19916_5_gram2_checked

def box19916_5 : CoherenceTree 12 := .box box19916_5_gram0

theorem box19916_5_checked : box19916_5.withAngles row19916Pattern row19916Orientation.signs row19916Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19916Pattern) (s := row19916Orientation.signs) (cuts := row19916Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box19916_5_gram0)
    box19916_5_start_eq box19916_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
