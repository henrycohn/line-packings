module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13257 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13257_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13257Pattern row13257Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box13257_3_start : Option (Grid 12) := box13257_3_startRows.map Grid.ofRows
private theorem box13257_3_start_eq : (some (angleStart row13257Pattern row13257Cuts (205265626766245, 205635062673177))) = box13257_3_start := by decide +kernel

private def box13257_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_3_start.bind (run row13257Orientation.signs 4 0x84a986a597b461a4))).map Grid.toRows)
private def box13257_3_gram0_run0 : Option (Grid 12) := box13257_3_gram0_run0Rows.map Grid.ofRows
private theorem box13257_3_gram0_run0_eq : (box13257_3_start.bind (run row13257Orientation.signs 4 0x84a986a597b461a4)) = box13257_3_gram0_run0 := by decide +kernel

private theorem box13257_3_gram0_run : box13257_3_start.bind (run row13257Orientation.signs 4 0x84a986a597b461a4) = box13257_3_gram0_run0 :=
  box13257_3_gram0_run0_eq

private def box13257_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_3_gram0_run0 0 0 3 4 (111770001300543) false).map Grid.toRows)
private def box13257_3_gram0_left : Option (Grid 12) := box13257_3_gram0_leftRows.map Grid.ofRows
private theorem box13257_3_gram0_left_eq : splitChild? row13257Orientation.signs box13257_3_gram0_run0 0 0 3 4 (111770001300543) false = box13257_3_gram0_left := by decide +kernel

private def box13257_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_3_gram0_run0 0 0 3 4 (111770001300543) true).map Grid.toRows)
private def box13257_3_gram0_right : Option (Grid 12) := box13257_3_gram0_rightRows.map Grid.ofRows
private theorem box13257_3_gram0_right_eq : splitChild? row13257Orientation.signs box13257_3_gram0_run0 0 0 3 4 (111770001300543) true = box13257_3_gram0_right := by decide +kernel

private theorem box13257_3_gram1_run : box13257_3_gram0_left.bind (run row13257Orientation.signs 0 0x0) = box13257_3_gram0_left :=
  run_from_zero row13257Orientation.signs 0 box13257_3_gram0_left

private def box13257_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_3_gram0_left 0 0 3 9 (111770001300543) false).map Grid.toRows)
private def box13257_3_gram1_left : Option (Grid 12) := box13257_3_gram1_leftRows.map Grid.ofRows
private theorem box13257_3_gram1_left_eq : splitChild? row13257Orientation.signs box13257_3_gram0_left 0 0 3 9 (111770001300543) false = box13257_3_gram1_left := by decide +kernel

private def box13257_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_3_gram0_left 0 0 3 9 (111770001300543) true).map Grid.toRows)
private def box13257_3_gram1_right : Option (Grid 12) := box13257_3_gram1_rightRows.map Grid.ofRows
private theorem box13257_3_gram1_right_eq : splitChild? row13257Orientation.signs box13257_3_gram0_left 0 0 3 9 (111770001300543) true = box13257_3_gram1_right := by decide +kernel

private theorem box13257_3_gram2_run : box13257_3_gram1_left.bind (run row13257Orientation.signs 0 0x0) = box13257_3_gram1_left :=
  run_from_zero row13257Orientation.signs 0 box13257_3_gram1_left

private def box13257_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_3_gram1_left 0 0 3 4 (64837470614226) false).map Grid.toRows)
private def box13257_3_gram2_left : Option (Grid 12) := box13257_3_gram2_leftRows.map Grid.ofRows
private theorem box13257_3_gram2_left_eq : splitChild? row13257Orientation.signs box13257_3_gram1_left 0 0 3 4 (64837470614226) false = box13257_3_gram2_left := by decide +kernel

private def box13257_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_3_gram1_left 0 0 3 4 (64837470614226) true).map Grid.toRows)
private def box13257_3_gram2_right : Option (Grid 12) := box13257_3_gram2_rightRows.map Grid.ofRows
private theorem box13257_3_gram2_right_eq : splitChild? row13257Orientation.signs box13257_3_gram1_left 0 0 3 4 (64837470614226) true = box13257_3_gram2_right := by decide +kernel

private def box13257_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_3_gram2_left.bind (run row13257Orientation.signs 8 0x61b4b694b19491749764617396436374))).map Grid.toRows)
private def box13257_3_gram3_run0 : Option (Grid 12) := box13257_3_gram3_run0Rows.map Grid.ofRows
private theorem box13257_3_gram3_run0_eq : (box13257_3_gram2_left.bind (run row13257Orientation.signs 8 0x61b4b694b19491749764617396436374)) = box13257_3_gram3_run0 := by decide +kernel

private theorem box13257_3_gram3_run : box13257_3_gram2_left.bind (run row13257Orientation.signs 8 0x61b4b694b19491749764617396436374) = box13257_3_gram3_run0 :=
  box13257_3_gram3_run0_eq

def box13257_3_gram3 : Tree 12 := .close 8 0x61b4b694b19491749764617396436374
private theorem box13257_3_gram3_checked : box13257_3_gram3.checkToFrom row13257Orientation.signs (fun _ => false) box13257_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box13257_3_gram3_run (by decide +kernel)

private def box13257_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_3_gram2_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89470648470607470434031))).map Grid.toRows)
private def box13257_3_gram4_run0 : Option (Grid 12) := box13257_3_gram4_run0Rows.map Grid.ofRows
private theorem box13257_3_gram4_run0_eq : (box13257_3_gram2_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89470648470607470434031)) = box13257_3_gram4_run0 := by decide +kernel

private theorem box13257_3_gram4_run : box13257_3_gram2_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89470648470607470434031) = box13257_3_gram4_run0 :=
  box13257_3_gram4_run0_eq

def box13257_3_gram4 : Tree 12 := .close 10 0x87608740864084a9a89470648470607470434031
private theorem box13257_3_gram4_checked : box13257_3_gram4.checkToFrom row13257Orientation.signs (fun _ => false) box13257_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box13257_3_gram4_run (by decide +kernel)

def box13257_3_gram2 : Tree 12 := .split 0 0x0 3 4 (64837470614226) box13257_3_gram3 box13257_3_gram4
private theorem box13257_3_gram2_checked : box13257_3_gram2.checkToFrom row13257Orientation.signs (fun _ => false) box13257_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box13257_3_gram2_run box13257_3_gram2_left_eq box13257_3_gram2_right_eq box13257_3_gram3_checked box13257_3_gram4_checked

private theorem box13257_3_gram5_run : box13257_3_gram1_right.bind (run row13257Orientation.signs 0 0x0) = box13257_3_gram1_right :=
  run_from_zero row13257Orientation.signs 0 box13257_3_gram1_right

private def box13257_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_3_gram1_right 0 0 3 9 (158702531986860) false).map Grid.toRows)
private def box13257_3_gram5_left : Option (Grid 12) := box13257_3_gram5_leftRows.map Grid.ofRows
private theorem box13257_3_gram5_left_eq : splitChild? row13257Orientation.signs box13257_3_gram1_right 0 0 3 9 (158702531986860) false = box13257_3_gram5_left := by decide +kernel

private def box13257_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_3_gram1_right 0 0 3 9 (158702531986860) true).map Grid.toRows)
private def box13257_3_gram5_right : Option (Grid 12) := box13257_3_gram5_rightRows.map Grid.ofRows
private theorem box13257_3_gram5_right_eq : splitChild? row13257Orientation.signs box13257_3_gram1_right 0 0 3 9 (158702531986860) true = box13257_3_gram5_right := by decide +kernel

private theorem box13257_3_gram6_run : box13257_3_gram5_left.bind (run row13257Orientation.signs 0 0x0) = box13257_3_gram5_left :=
  run_from_zero row13257Orientation.signs 0 box13257_3_gram5_left

private def box13257_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_3_gram5_left 0 0 3 4 (64837470614226) false).map Grid.toRows)
private def box13257_3_gram6_left : Option (Grid 12) := box13257_3_gram6_leftRows.map Grid.ofRows
private theorem box13257_3_gram6_left_eq : splitChild? row13257Orientation.signs box13257_3_gram5_left 0 0 3 4 (64837470614226) false = box13257_3_gram6_left := by decide +kernel

private def box13257_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_3_gram5_left 0 0 3 4 (64837470614226) true).map Grid.toRows)
private def box13257_3_gram6_right : Option (Grid 12) := box13257_3_gram6_rightRows.map Grid.ofRows
private theorem box13257_3_gram6_right_eq : splitChild? row13257Orientation.signs box13257_3_gram5_left 0 0 3 4 (64837470614226) true = box13257_3_gram6_right := by decide +kernel

private def box13257_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_3_gram6_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143))).map Grid.toRows)
private def box13257_3_gram7_run0 : Option (Grid 12) := box13257_3_gram7_run0Rows.map Grid.ofRows
private theorem box13257_3_gram7_run0_eq : (box13257_3_gram6_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143)) = box13257_3_gram7_run0 := by decide +kernel

private theorem box13257_3_gram7_run : box13257_3_gram6_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143) = box13257_3_gram7_run0 :=
  box13257_3_gram7_run0_eq

def box13257_3_gram7 : Tree 12 := .close 7 0x6194967461746173974163749143
private theorem box13257_3_gram7_checked : box13257_3_gram7.checkToFrom row13257Orientation.signs (fun _ => false) box13257_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box13257_3_gram7_run (by decide +kernel)

private def box13257_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_3_gram6_right.bind (run row13257Orientation.signs 6 0x407670846074849370434031))).map Grid.toRows)
private def box13257_3_gram8_run0 : Option (Grid 12) := box13257_3_gram8_run0Rows.map Grid.ofRows
private theorem box13257_3_gram8_run0_eq : (box13257_3_gram6_right.bind (run row13257Orientation.signs 6 0x407670846074849370434031)) = box13257_3_gram8_run0 := by decide +kernel

private theorem box13257_3_gram8_run : box13257_3_gram6_right.bind (run row13257Orientation.signs 6 0x407670846074849370434031) = box13257_3_gram8_run0 :=
  box13257_3_gram8_run0_eq

def box13257_3_gram8 : Tree 12 := .close 6 0x407670846074849370434031
private theorem box13257_3_gram8_checked : box13257_3_gram8.checkToFrom row13257Orientation.signs (fun _ => false) box13257_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box13257_3_gram8_run (by decide +kernel)

def box13257_3_gram6 : Tree 12 := .split 0 0x0 3 4 (64837470614226) box13257_3_gram7 box13257_3_gram8
private theorem box13257_3_gram6_checked : box13257_3_gram6.checkToFrom row13257Orientation.signs (fun _ => false) box13257_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box13257_3_gram6_run box13257_3_gram6_left_eq box13257_3_gram6_right_eq box13257_3_gram7_checked box13257_3_gram8_checked

private theorem box13257_3_gram9_run : box13257_3_gram5_right.bind (run row13257Orientation.signs 0 0x0) = box13257_3_gram5_right :=
  run_from_zero row13257Orientation.signs 0 box13257_3_gram5_right

private def box13257_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_3_gram5_right 0 0 3 4 (65189489127286) false).map Grid.toRows)
private def box13257_3_gram9_left : Option (Grid 12) := box13257_3_gram9_leftRows.map Grid.ofRows
private theorem box13257_3_gram9_left_eq : splitChild? row13257Orientation.signs box13257_3_gram5_right 0 0 3 4 (65189489127286) false = box13257_3_gram9_left := by decide +kernel

private def box13257_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_3_gram5_right 0 0 3 4 (65189489127286) true).map Grid.toRows)
private def box13257_3_gram9_right : Option (Grid 12) := box13257_3_gram9_rightRows.map Grid.ofRows
private theorem box13257_3_gram9_right_eq : splitChild? row13257Orientation.signs box13257_3_gram5_right 0 0 3 4 (65189489127286) true = box13257_3_gram9_right := by decide +kernel

private def box13257_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_3_gram9_left.bind (run row13257Orientation.signs 6 0x716461a36173a3946374a341))).map Grid.toRows)
private def box13257_3_gram10_run0 : Option (Grid 12) := box13257_3_gram10_run0Rows.map Grid.ofRows
private theorem box13257_3_gram10_run0_eq : (box13257_3_gram9_left.bind (run row13257Orientation.signs 6 0x716461a36173a3946374a341)) = box13257_3_gram10_run0 := by decide +kernel

private theorem box13257_3_gram10_run : box13257_3_gram9_left.bind (run row13257Orientation.signs 6 0x716461a36173a3946374a341) = box13257_3_gram10_run0 :=
  box13257_3_gram10_run0_eq

def box13257_3_gram10 : Tree 12 := .close 6 0x716461a36173a3946374a341
private theorem box13257_3_gram10_checked : box13257_3_gram10.checkToFrom row13257Orientation.signs (fun _ => false) box13257_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box13257_3_gram10_run (by decide +kernel)

private def box13257_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_3_gram9_right.bind (run row13257Orientation.signs 6 0x407670846074849370434031))).map Grid.toRows)
private def box13257_3_gram11_run0 : Option (Grid 12) := box13257_3_gram11_run0Rows.map Grid.ofRows
private theorem box13257_3_gram11_run0_eq : (box13257_3_gram9_right.bind (run row13257Orientation.signs 6 0x407670846074849370434031)) = box13257_3_gram11_run0 := by decide +kernel

private theorem box13257_3_gram11_run : box13257_3_gram9_right.bind (run row13257Orientation.signs 6 0x407670846074849370434031) = box13257_3_gram11_run0 :=
  box13257_3_gram11_run0_eq

def box13257_3_gram11 : Tree 12 := .close 6 0x407670846074849370434031
private theorem box13257_3_gram11_checked : box13257_3_gram11.checkToFrom row13257Orientation.signs (fun _ => false) box13257_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box13257_3_gram11_run (by decide +kernel)

def box13257_3_gram9 : Tree 12 := .split 0 0x0 3 4 (65189489127286) box13257_3_gram10 box13257_3_gram11
private theorem box13257_3_gram9_checked : box13257_3_gram9.checkToFrom row13257Orientation.signs (fun _ => false) box13257_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box13257_3_gram9_run box13257_3_gram9_left_eq box13257_3_gram9_right_eq box13257_3_gram10_checked box13257_3_gram11_checked

def box13257_3_gram5 : Tree 12 := .split 0 0x0 3 9 (158702531986860) box13257_3_gram6 box13257_3_gram9
private theorem box13257_3_gram5_checked : box13257_3_gram5.checkToFrom row13257Orientation.signs (fun _ => false) box13257_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box13257_3_gram5_run box13257_3_gram5_left_eq box13257_3_gram5_right_eq box13257_3_gram6_checked box13257_3_gram9_checked

def box13257_3_gram1 : Tree 12 := .split 0 0x0 3 9 (111770001300543) box13257_3_gram2 box13257_3_gram5
private theorem box13257_3_gram1_checked : box13257_3_gram1.checkToFrom row13257Orientation.signs (fun _ => false) box13257_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box13257_3_gram1_run box13257_3_gram1_left_eq box13257_3_gram1_right_eq box13257_3_gram2_checked box13257_3_gram5_checked

private def box13257_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_3_gram0_right.bind (run row13257Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13257_3_gram12_run0 : Option (Grid 12) := box13257_3_gram12_run0Rows.map Grid.ofRows
private theorem box13257_3_gram12_run0_eq : (box13257_3_gram0_right.bind (run row13257Orientation.signs 1 0x3041)) = box13257_3_gram12_run0 := by decide +kernel

private theorem box13257_3_gram12_run : box13257_3_gram0_right.bind (run row13257Orientation.signs 1 0x3041) = box13257_3_gram12_run0 :=
  box13257_3_gram12_run0_eq

def box13257_3_gram12 : Tree 12 := .close 1 0x3041
private theorem box13257_3_gram12_checked : box13257_3_gram12.checkToFrom row13257Orientation.signs (fun _ => false) box13257_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box13257_3_gram12_run (by decide +kernel)

def box13257_3_gram0 : Tree 12 := .split 4 0x84a986a597b461a4 3 4 (111770001300543) box13257_3_gram1 box13257_3_gram12
private theorem box13257_3_gram0_checked : box13257_3_gram0.checkToFrom row13257Orientation.signs (fun _ => false) box13257_3_start = true :=
  Tree.checkToFrom_split_eq box13257_3_gram0_run box13257_3_gram0_left_eq box13257_3_gram0_right_eq box13257_3_gram1_checked box13257_3_gram12_checked

def box13257_3 : CoherenceTree 12 := .box box13257_3_gram0

theorem box13257_3_checked : box13257_3.withAngles row13257Pattern row13257Orientation.signs row13257Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13257Pattern) (s := row13257Orientation.signs) (cuts := row13257Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box13257_3_gram0)
    box13257_3_start_eq box13257_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
