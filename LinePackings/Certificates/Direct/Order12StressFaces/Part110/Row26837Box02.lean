module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26837 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26837_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26837Pattern row26837Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box26837_2_start : Option (Grid 12) := box26837_2_startRows.map Grid.ofRows
private theorem box26837_2_start_eq : (some (angleStart row26837Pattern row26837Cuts (204896190859312, 205265626766245))) = box26837_2_start := by decide +kernel

private def box26837_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_2_start.bind (run row26837Orientation.signs 11 0x92533210504121303210904354918041853121303210))).map Grid.toRows)
private def box26837_2_gram0_run0 : Option (Grid 12) := box26837_2_gram0_run0Rows.map Grid.ofRows
private theorem box26837_2_gram0_run0_eq : (box26837_2_start.bind (run row26837Orientation.signs 11 0x92533210504121303210904354918041853121303210)) = box26837_2_gram0_run0 := by decide +kernel

private theorem box26837_2_gram0_run : box26837_2_start.bind (run row26837Orientation.signs 11 0x92533210504121303210904354918041853121303210) = box26837_2_gram0_run0 :=
  box26837_2_gram0_run0_eq

private def box26837_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_2_gram0_run0 0 0 0 6 (111046945961443) false).map Grid.toRows)
private def box26837_2_gram0_left : Option (Grid 12) := box26837_2_gram0_leftRows.map Grid.ofRows
private theorem box26837_2_gram0_left_eq : splitChild? row26837Orientation.signs box26837_2_gram0_run0 0 0 0 6 (111046945961443) false = box26837_2_gram0_left := by decide +kernel

private def box26837_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_2_gram0_run0 0 0 0 6 (111046945961443) true).map Grid.toRows)
private def box26837_2_gram0_right : Option (Grid 12) := box26837_2_gram0_rightRows.map Grid.ofRows
private theorem box26837_2_gram0_right_eq : splitChild? row26837Orientation.signs box26837_2_gram0_run0 0 0 0 6 (111046945961443) true = box26837_2_gram0_right := by decide +kernel

private def box26837_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_2_gram0_left.bind (run row26837Orientation.signs 7 0x6094908498646480864064106180))).map Grid.toRows)
private def box26837_2_gram1_run0 : Option (Grid 12) := box26837_2_gram1_run0Rows.map Grid.ofRows
private theorem box26837_2_gram1_run0_eq : (box26837_2_gram0_left.bind (run row26837Orientation.signs 7 0x6094908498646480864064106180)) = box26837_2_gram1_run0 := by decide +kernel

private theorem box26837_2_gram1_run : box26837_2_gram0_left.bind (run row26837Orientation.signs 7 0x6094908498646480864064106180) = box26837_2_gram1_run0 :=
  box26837_2_gram1_run0_eq

def box26837_2_gram1 : Tree 12 := .close 7 0x6094908498646480864064106180
private theorem box26837_2_gram1_checked : box26837_2_gram1.checkToFrom row26837Orientation.signs (fun _ => false) box26837_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box26837_2_gram1_run (by decide +kernel)

private def box26837_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_2_gram0_right.bind (run row26837Orientation.signs 11 0x91545481851050939841903191545481851050939062))).map Grid.toRows)
private def box26837_2_gram2_run0 : Option (Grid 12) := box26837_2_gram2_run0Rows.map Grid.ofRows
private theorem box26837_2_gram2_run0_eq : (box26837_2_gram0_right.bind (run row26837Orientation.signs 11 0x91545481851050939841903191545481851050939062)) = box26837_2_gram2_run0 := by decide +kernel

private theorem box26837_2_gram2_run : box26837_2_gram0_right.bind (run row26837Orientation.signs 11 0x91545481851050939841903191545481851050939062) = box26837_2_gram2_run0 :=
  box26837_2_gram2_run0_eq

private def box26837_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_2_gram2_run0 0 0 4 6 (-111046945961444) false).map Grid.toRows)
private def box26837_2_gram2_left : Option (Grid 12) := box26837_2_gram2_leftRows.map Grid.ofRows
private theorem box26837_2_gram2_left_eq : splitChild? row26837Orientation.signs box26837_2_gram2_run0 0 0 4 6 (-111046945961444) false = box26837_2_gram2_left := by decide +kernel

private def box26837_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_2_gram2_run0 0 0 4 6 (-111046945961444) true).map Grid.toRows)
private def box26837_2_gram2_right : Option (Grid 12) := box26837_2_gram2_rightRows.map Grid.ofRows
private theorem box26837_2_gram2_right_eq : splitChild? row26837Orientation.signs box26837_2_gram2_run0 0 0 4 6 (-111046945961444) true = box26837_2_gram2_right := by decide +kernel

private theorem box26837_2_gram3_run : box26837_2_gram2_left.bind (run row26837Orientation.signs 0 0x0) = box26837_2_gram2_left :=
  run_from_zero row26837Orientation.signs 0 box26837_2_gram2_left

private def box26837_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_2_gram2_left 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box26837_2_gram3_left : Option (Grid 12) := box26837_2_gram3_leftRows.map Grid.ofRows
private theorem box26837_2_gram3_left_eq : splitChild? row26837Orientation.signs box26837_2_gram2_left 0 0 0 6 (158156286363844) false = box26837_2_gram3_left := by decide +kernel

private def box26837_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_2_gram2_left 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box26837_2_gram3_right : Option (Grid 12) := box26837_2_gram3_rightRows.map Grid.ofRows
private theorem box26837_2_gram3_right_eq : splitChild? row26837Orientation.signs box26837_2_gram2_left 0 0 0 6 (158156286363844) true = box26837_2_gram3_right := by decide +kernel

private def box26837_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_2_gram3_left.bind (run row26837Orientation.signs 4 0x9540541050939062))).map Grid.toRows)
private def box26837_2_gram4_run0 : Option (Grid 12) := box26837_2_gram4_run0Rows.map Grid.ofRows
private theorem box26837_2_gram4_run0_eq : (box26837_2_gram3_left.bind (run row26837Orientation.signs 4 0x9540541050939062)) = box26837_2_gram4_run0 := by decide +kernel

private theorem box26837_2_gram4_run : box26837_2_gram3_left.bind (run row26837Orientation.signs 4 0x9540541050939062) = box26837_2_gram4_run0 :=
  box26837_2_gram4_run0_eq

def box26837_2_gram4 : Tree 12 := .close 4 0x9540541050939062
private theorem box26837_2_gram4_checked : box26837_2_gram4.checkToFrom row26837Orientation.signs (fun _ => false) box26837_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box26837_2_gram4_run (by decide +kernel)

private def box26837_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_2_gram3_right.bind (run row26837Orientation.signs 15 0x98b6b9858594985486548593549198419541934191809840906292535260))).map Grid.toRows)
private def box26837_2_gram5_run0 : Option (Grid 12) := box26837_2_gram5_run0Rows.map Grid.ofRows
private theorem box26837_2_gram5_run0_eq : (box26837_2_gram3_right.bind (run row26837Orientation.signs 15 0x98b6b9858594985486548593549198419541934191809840906292535260)) = box26837_2_gram5_run0 := by decide +kernel

private theorem box26837_2_gram5_run : box26837_2_gram3_right.bind (run row26837Orientation.signs 15 0x98b6b9858594985486548593549198419541934191809840906292535260) = box26837_2_gram5_run0 :=
  box26837_2_gram5_run0_eq

def box26837_2_gram5 : Tree 12 := .close 15 0x98b6b9858594985486548593549198419541934191809840906292535260
private theorem box26837_2_gram5_checked : box26837_2_gram5.checkToFrom row26837Orientation.signs (fun _ => false) box26837_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box26837_2_gram5_run (by decide +kernel)

def box26837_2_gram3 : Tree 12 := .split 0 0x0 0 6 (158156286363844) box26837_2_gram4 box26837_2_gram5
private theorem box26837_2_gram3_checked : box26837_2_gram3.checkToFrom row26837Orientation.signs (fun _ => false) box26837_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box26837_2_gram3_run box26837_2_gram3_left_eq box26837_2_gram3_right_eq box26837_2_gram4_checked box26837_2_gram5_checked

private theorem box26837_2_gram6_run : box26837_2_gram2_right.bind (run row26837Orientation.signs 0 0x0) = box26837_2_gram2_right :=
  run_from_zero row26837Orientation.signs 0 box26837_2_gram2_right

private def box26837_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_2_gram2_right 0 0 0 6 (158156286363844) false).map Grid.toRows)
private def box26837_2_gram6_left : Option (Grid 12) := box26837_2_gram6_leftRows.map Grid.ofRows
private theorem box26837_2_gram6_left_eq : splitChild? row26837Orientation.signs box26837_2_gram2_right 0 0 0 6 (158156286363844) false = box26837_2_gram6_left := by decide +kernel

private def box26837_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_2_gram2_right 0 0 0 6 (158156286363844) true).map Grid.toRows)
private def box26837_2_gram6_right : Option (Grid 12) := box26837_2_gram6_rightRows.map Grid.ofRows
private theorem box26837_2_gram6_right_eq : splitChild? row26837Orientation.signs box26837_2_gram2_right 0 0 0 6 (158156286363844) true = box26837_2_gram6_right := by decide +kernel

private def box26837_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_2_gram6_left.bind (run row26837Orientation.signs 4 0x9084986490628640))).map Grid.toRows)
private def box26837_2_gram7_run0 : Option (Grid 12) := box26837_2_gram7_run0Rows.map Grid.ofRows
private theorem box26837_2_gram7_run0_eq : (box26837_2_gram6_left.bind (run row26837Orientation.signs 4 0x9084986490628640)) = box26837_2_gram7_run0 := by decide +kernel

private theorem box26837_2_gram7_run : box26837_2_gram6_left.bind (run row26837Orientation.signs 4 0x9084986490628640) = box26837_2_gram7_run0 :=
  box26837_2_gram7_run0_eq

def box26837_2_gram7 : Tree 12 := .close 4 0x9084986490628640
private theorem box26837_2_gram7_checked : box26837_2_gram7.checkToFrom row26837Orientation.signs (fun _ => false) box26837_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box26837_2_gram7_run (by decide +kernel)

private def box26837_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_2_gram6_right.bind (run row26837Orientation.signs 10 0x8120829686949253526098405093906292535260))).map Grid.toRows)
private def box26837_2_gram8_run0 : Option (Grid 12) := box26837_2_gram8_run0Rows.map Grid.ofRows
private theorem box26837_2_gram8_run0_eq : (box26837_2_gram6_right.bind (run row26837Orientation.signs 10 0x8120829686949253526098405093906292535260)) = box26837_2_gram8_run0 := by decide +kernel

private theorem box26837_2_gram8_run : box26837_2_gram6_right.bind (run row26837Orientation.signs 10 0x8120829686949253526098405093906292535260) = box26837_2_gram8_run0 :=
  box26837_2_gram8_run0_eq

def box26837_2_gram8 : Tree 12 := .close 10 0x8120829686949253526098405093906292535260
private theorem box26837_2_gram8_checked : box26837_2_gram8.checkToFrom row26837Orientation.signs (fun _ => false) box26837_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box26837_2_gram8_run (by decide +kernel)

def box26837_2_gram6 : Tree 12 := .split 0 0x0 0 6 (158156286363844) box26837_2_gram7 box26837_2_gram8
private theorem box26837_2_gram6_checked : box26837_2_gram6.checkToFrom row26837Orientation.signs (fun _ => false) box26837_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box26837_2_gram6_run box26837_2_gram6_left_eq box26837_2_gram6_right_eq box26837_2_gram7_checked box26837_2_gram8_checked

def box26837_2_gram2 : Tree 12 := .split 11 0x91545481851050939841903191545481851050939062 4 6 (-111046945961444) box26837_2_gram3 box26837_2_gram6
private theorem box26837_2_gram2_checked : box26837_2_gram2.checkToFrom row26837Orientation.signs (fun _ => false) box26837_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box26837_2_gram2_run box26837_2_gram2_left_eq box26837_2_gram2_right_eq box26837_2_gram3_checked box26837_2_gram6_checked

def box26837_2_gram0 : Tree 12 := .split 11 0x92533210504121303210904354918041853121303210 0 6 (111046945961443) box26837_2_gram1 box26837_2_gram2
private theorem box26837_2_gram0_checked : box26837_2_gram0.checkToFrom row26837Orientation.signs (fun _ => false) box26837_2_start = true :=
  Tree.checkToFrom_split_eq box26837_2_gram0_run box26837_2_gram0_left_eq box26837_2_gram0_right_eq box26837_2_gram1_checked box26837_2_gram2_checked

def box26837_2 : CoherenceTree 12 := .box box26837_2_gram0

theorem box26837_2_checked : box26837_2.withAngles row26837Pattern row26837Orientation.signs row26837Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26837Pattern) (s := row26837Orientation.signs) (cuts := row26837Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box26837_2_gram0)
    box26837_2_start_eq box26837_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
