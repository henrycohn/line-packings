module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13257 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13257_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13257Pattern row13257Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box13257_4_start : Option (Grid 12) := box13257_4_startRows.map Grid.ofRows
private theorem box13257_4_start_eq : (some (angleStart row13257Pattern row13257Cuts (205635062673177, 206004498580110))) = box13257_4_start := by decide +kernel

private def box13257_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_4_start.bind (run row13257Orientation.signs 4 0x84a986a597b461a4))).map Grid.toRows)
private def box13257_4_gram0_run0 : Option (Grid 12) := box13257_4_gram0_run0Rows.map Grid.ofRows
private theorem box13257_4_gram0_run0_eq : (box13257_4_start.bind (run row13257Orientation.signs 4 0x84a986a597b461a4)) = box13257_4_gram0_run0 := by decide +kernel

private theorem box13257_4_gram0_run : box13257_4_start.bind (run row13257Orientation.signs 4 0x84a986a597b461a4) = box13257_4_gram0_run0 :=
  box13257_4_gram0_run0_eq

private def box13257_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_4_gram0_run0 0 0 3 4 (112494026408898) false).map Grid.toRows)
private def box13257_4_gram0_left : Option (Grid 12) := box13257_4_gram0_leftRows.map Grid.ofRows
private theorem box13257_4_gram0_left_eq : splitChild? row13257Orientation.signs box13257_4_gram0_run0 0 0 3 4 (112494026408898) false = box13257_4_gram0_left := by decide +kernel

private def box13257_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_4_gram0_run0 0 0 3 4 (112494026408898) true).map Grid.toRows)
private def box13257_4_gram0_right : Option (Grid 12) := box13257_4_gram0_rightRows.map Grid.ofRows
private theorem box13257_4_gram0_right_eq : splitChild? row13257Orientation.signs box13257_4_gram0_run0 0 0 3 4 (112494026408898) true = box13257_4_gram0_right := by decide +kernel

private theorem box13257_4_gram1_run : box13257_4_gram0_left.bind (run row13257Orientation.signs 0 0x0) = box13257_4_gram0_left :=
  run_from_zero row13257Orientation.signs 0 box13257_4_gram0_left

private def box13257_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_4_gram0_left 0 0 3 9 (112494026408898) false).map Grid.toRows)
private def box13257_4_gram1_left : Option (Grid 12) := box13257_4_gram1_leftRows.map Grid.ofRows
private theorem box13257_4_gram1_left_eq : splitChild? row13257Orientation.signs box13257_4_gram0_left 0 0 3 9 (112494026408898) false = box13257_4_gram1_left := by decide +kernel

private def box13257_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_4_gram0_left 0 0 3 9 (112494026408898) true).map Grid.toRows)
private def box13257_4_gram1_right : Option (Grid 12) := box13257_4_gram1_rightRows.map Grid.ofRows
private theorem box13257_4_gram1_right_eq : splitChild? row13257Orientation.signs box13257_4_gram0_left 0 0 3 9 (112494026408898) true = box13257_4_gram1_right := by decide +kernel

private theorem box13257_4_gram2_run : box13257_4_gram1_left.bind (run row13257Orientation.signs 0 0x0) = box13257_4_gram1_left :=
  run_from_zero row13257Orientation.signs 0 box13257_4_gram1_left

private def box13257_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_4_gram1_left 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box13257_4_gram2_left : Option (Grid 12) := box13257_4_gram2_leftRows.map Grid.ofRows
private theorem box13257_4_gram2_left_eq : splitChild? row13257Orientation.signs box13257_4_gram1_left 0 0 3 4 (65738790323292) false = box13257_4_gram2_left := by decide +kernel

private def box13257_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_4_gram1_left 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box13257_4_gram2_right : Option (Grid 12) := box13257_4_gram2_rightRows.map Grid.ofRows
private theorem box13257_4_gram2_right_eq : splitChild? row13257Orientation.signs box13257_4_gram1_left 0 0 3 4 (65738790323292) true = box13257_4_gram2_right := by decide +kernel

private def box13257_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_4_gram2_left.bind (run row13257Orientation.signs 9 0x61b4b694b194917461749764617396436374))).map Grid.toRows)
private def box13257_4_gram3_run0 : Option (Grid 12) := box13257_4_gram3_run0Rows.map Grid.ofRows
private theorem box13257_4_gram3_run0_eq : (box13257_4_gram2_left.bind (run row13257Orientation.signs 9 0x61b4b694b194917461749764617396436374)) = box13257_4_gram3_run0 := by decide +kernel

private theorem box13257_4_gram3_run : box13257_4_gram2_left.bind (run row13257Orientation.signs 9 0x61b4b694b194917461749764617396436374) = box13257_4_gram3_run0 :=
  box13257_4_gram3_run0_eq

def box13257_4_gram3 : Tree 12 := .close 9 0x61b4b694b194917461749764617396436374
private theorem box13257_4_gram3_checked : box13257_4_gram3.checkToFrom row13257Orientation.signs (fun _ => false) box13257_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box13257_4_gram3_run (by decide +kernel)

private def box13257_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_4_gram2_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89470648470607470434031))).map Grid.toRows)
private def box13257_4_gram4_run0 : Option (Grid 12) := box13257_4_gram4_run0Rows.map Grid.ofRows
private theorem box13257_4_gram4_run0_eq : (box13257_4_gram2_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89470648470607470434031)) = box13257_4_gram4_run0 := by decide +kernel

private theorem box13257_4_gram4_run : box13257_4_gram2_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89470648470607470434031) = box13257_4_gram4_run0 :=
  box13257_4_gram4_run0_eq

def box13257_4_gram4 : Tree 12 := .close 10 0x87608740864084a9a89470648470607470434031
private theorem box13257_4_gram4_checked : box13257_4_gram4.checkToFrom row13257Orientation.signs (fun _ => false) box13257_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box13257_4_gram4_run (by decide +kernel)

def box13257_4_gram2 : Tree 12 := .split 0 0x0 3 4 (65738790323292) box13257_4_gram3 box13257_4_gram4
private theorem box13257_4_gram2_checked : box13257_4_gram2.checkToFrom row13257Orientation.signs (fun _ => false) box13257_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box13257_4_gram2_run box13257_4_gram2_left_eq box13257_4_gram2_right_eq box13257_4_gram3_checked box13257_4_gram4_checked

private theorem box13257_4_gram5_run : box13257_4_gram1_right.bind (run row13257Orientation.signs 0 0x0) = box13257_4_gram1_right :=
  run_from_zero row13257Orientation.signs 0 box13257_4_gram1_right

private def box13257_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_4_gram1_right 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box13257_4_gram5_left : Option (Grid 12) := box13257_4_gram5_leftRows.map Grid.ofRows
private theorem box13257_4_gram5_left_eq : splitChild? row13257Orientation.signs box13257_4_gram1_right 0 0 3 4 (65738790323292) false = box13257_4_gram5_left := by decide +kernel

private def box13257_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_4_gram1_right 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box13257_4_gram5_right : Option (Grid 12) := box13257_4_gram5_rightRows.map Grid.ofRows
private theorem box13257_4_gram5_right_eq : splitChild? row13257Orientation.signs box13257_4_gram1_right 0 0 3 4 (65738790323292) true = box13257_4_gram5_right := by decide +kernel

private def box13257_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_4_gram5_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143))).map Grid.toRows)
private def box13257_4_gram6_run0 : Option (Grid 12) := box13257_4_gram6_run0Rows.map Grid.ofRows
private theorem box13257_4_gram6_run0_eq : (box13257_4_gram5_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143)) = box13257_4_gram6_run0 := by decide +kernel

private theorem box13257_4_gram6_run : box13257_4_gram5_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143) = box13257_4_gram6_run0 :=
  box13257_4_gram6_run0_eq

def box13257_4_gram6 : Tree 12 := .close 7 0x6194967461746173974163749143
private theorem box13257_4_gram6_checked : box13257_4_gram6.checkToFrom row13257Orientation.signs (fun _ => false) box13257_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box13257_4_gram6_run (by decide +kernel)

private def box13257_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_4_gram5_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89470648470607470434031))).map Grid.toRows)
private def box13257_4_gram7_run0 : Option (Grid 12) := box13257_4_gram7_run0Rows.map Grid.ofRows
private theorem box13257_4_gram7_run0_eq : (box13257_4_gram5_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89470648470607470434031)) = box13257_4_gram7_run0 := by decide +kernel

private theorem box13257_4_gram7_run : box13257_4_gram5_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89470648470607470434031) = box13257_4_gram7_run0 :=
  box13257_4_gram7_run0_eq

def box13257_4_gram7 : Tree 12 := .close 10 0x87608740864084a9a89470648470607470434031
private theorem box13257_4_gram7_checked : box13257_4_gram7.checkToFrom row13257Orientation.signs (fun _ => false) box13257_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box13257_4_gram7_run (by decide +kernel)

def box13257_4_gram5 : Tree 12 := .split 0 0x0 3 4 (65738790323292) box13257_4_gram6 box13257_4_gram7
private theorem box13257_4_gram5_checked : box13257_4_gram5.checkToFrom row13257Orientation.signs (fun _ => false) box13257_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box13257_4_gram5_run box13257_4_gram5_left_eq box13257_4_gram5_right_eq box13257_4_gram6_checked box13257_4_gram7_checked

def box13257_4_gram1 : Tree 12 := .split 0 0x0 3 9 (112494026408898) box13257_4_gram2 box13257_4_gram5
private theorem box13257_4_gram1_checked : box13257_4_gram1.checkToFrom row13257Orientation.signs (fun _ => false) box13257_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box13257_4_gram1_run box13257_4_gram1_left_eq box13257_4_gram1_right_eq box13257_4_gram2_checked box13257_4_gram5_checked

private def box13257_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_4_gram0_right.bind (run row13257Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13257_4_gram8_run0 : Option (Grid 12) := box13257_4_gram8_run0Rows.map Grid.ofRows
private theorem box13257_4_gram8_run0_eq : (box13257_4_gram0_right.bind (run row13257Orientation.signs 1 0x3041)) = box13257_4_gram8_run0 := by decide +kernel

private theorem box13257_4_gram8_run : box13257_4_gram0_right.bind (run row13257Orientation.signs 1 0x3041) = box13257_4_gram8_run0 :=
  box13257_4_gram8_run0_eq

def box13257_4_gram8 : Tree 12 := .close 1 0x3041
private theorem box13257_4_gram8_checked : box13257_4_gram8.checkToFrom row13257Orientation.signs (fun _ => false) box13257_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box13257_4_gram8_run (by decide +kernel)

def box13257_4_gram0 : Tree 12 := .split 4 0x84a986a597b461a4 3 4 (112494026408898) box13257_4_gram1 box13257_4_gram8
private theorem box13257_4_gram0_checked : box13257_4_gram0.checkToFrom row13257Orientation.signs (fun _ => false) box13257_4_start = true :=
  Tree.checkToFrom_split_eq box13257_4_gram0_run box13257_4_gram0_left_eq box13257_4_gram0_right_eq box13257_4_gram1_checked box13257_4_gram8_checked

def box13257_4 : CoherenceTree 12 := .box box13257_4_gram0

theorem box13257_4_checked : box13257_4.withAngles row13257Pattern row13257Orientation.signs row13257Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13257Pattern) (s := row13257Orientation.signs) (cuts := row13257Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box13257_4_gram0)
    box13257_4_start_eq box13257_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
