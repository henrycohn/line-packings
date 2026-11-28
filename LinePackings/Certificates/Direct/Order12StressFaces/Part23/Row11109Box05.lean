module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11109 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11109_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11109Pattern row11109Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11109_5_start : Option (Grid 12) := box11109_5_startRows.map Grid.ofRows
private theorem box11109_5_start_eq : (some (angleStart row11109Pattern row11109Cuts (205635062673177, 206004498580110))) = box11109_5_start := by decide +kernel

private def box11109_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_5_start.bind (run row11109Orientation.signs 1 0xa697))).map Grid.toRows)
private def box11109_5_gram0_run0 : Option (Grid 12) := box11109_5_gram0_run0Rows.map Grid.ofRows
private theorem box11109_5_gram0_run0_eq : (box11109_5_start.bind (run row11109Orientation.signs 1 0xa697)) = box11109_5_gram0_run0 := by decide +kernel

private theorem box11109_5_gram0_run : box11109_5_start.bind (run row11109Orientation.signs 1 0xa697) = box11109_5_gram0_run0 :=
  box11109_5_gram0_run0_eq

private def box11109_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_5_gram0_run0 0 0 4 5 (112494026408898) false).map Grid.toRows)
private def box11109_5_gram0_left : Option (Grid 12) := box11109_5_gram0_leftRows.map Grid.ofRows
private theorem box11109_5_gram0_left_eq : splitChild? row11109Orientation.signs box11109_5_gram0_run0 0 0 4 5 (112494026408898) false = box11109_5_gram0_left := by decide +kernel

private def box11109_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_5_gram0_run0 0 0 4 5 (112494026408898) true).map Grid.toRows)
private def box11109_5_gram0_right : Option (Grid 12) := box11109_5_gram0_rightRows.map Grid.ofRows
private theorem box11109_5_gram0_right_eq : splitChild? row11109Orientation.signs box11109_5_gram0_run0 0 0 4 5 (112494026408898) true = box11109_5_gram0_right := by decide +kernel

private theorem box11109_5_gram1_run : box11109_5_gram0_left.bind (run row11109Orientation.signs 0 0x0) = box11109_5_gram0_left :=
  run_from_zero row11109Orientation.signs 0 box11109_5_gram0_left

private def box11109_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_5_gram0_left 0 0 5 9 (-112494026408898) false).map Grid.toRows)
private def box11109_5_gram1_left : Option (Grid 12) := box11109_5_gram1_leftRows.map Grid.ofRows
private theorem box11109_5_gram1_left_eq : splitChild? row11109Orientation.signs box11109_5_gram0_left 0 0 5 9 (-112494026408898) false = box11109_5_gram1_left := by decide +kernel

private def box11109_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_5_gram0_left 0 0 5 9 (-112494026408898) true).map Grid.toRows)
private def box11109_5_gram1_right : Option (Grid 12) := box11109_5_gram1_rightRows.map Grid.ofRows
private theorem box11109_5_gram1_right_eq : splitChild? row11109Orientation.signs box11109_5_gram0_left 0 0 5 9 (-112494026408898) true = box11109_5_gram1_right := by decide +kernel

private def box11109_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_5_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5))).map Grid.toRows)
private def box11109_5_gram2_run0 : Option (Grid 12) := box11109_5_gram2_run0Rows.map Grid.ofRows
private theorem box11109_5_gram2_run0_eq : (box11109_5_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5)) = box11109_5_gram2_run0 := by decide +kernel

private theorem box11109_5_gram2_run : box11109_5_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5) = box11109_5_gram2_run0 :=
  box11109_5_gram2_run0_eq

def box11109_5_gram2 : Tree 12 := .close 5 0x85b995b898b595b898b5
private theorem box11109_5_gram2_checked : box11109_5_gram2.checkToFrom row11109Orientation.signs (fun _ => false) box11109_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box11109_5_gram2_run (by decide +kernel)

private theorem box11109_5_gram3_run : box11109_5_gram1_right.bind (run row11109Orientation.signs 0 0x0) = box11109_5_gram1_right :=
  run_from_zero row11109Orientation.signs 0 box11109_5_gram1_right

private def box11109_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_5_gram1_right 0 0 4 5 (65738790323292) false).map Grid.toRows)
private def box11109_5_gram3_left : Option (Grid 12) := box11109_5_gram3_leftRows.map Grid.ofRows
private theorem box11109_5_gram3_left_eq : splitChild? row11109Orientation.signs box11109_5_gram1_right 0 0 4 5 (65738790323292) false = box11109_5_gram3_left := by decide +kernel

private def box11109_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_5_gram1_right 0 0 4 5 (65738790323292) true).map Grid.toRows)
private def box11109_5_gram3_right : Option (Grid 12) := box11109_5_gram3_rightRows.map Grid.ofRows
private theorem box11109_5_gram3_right_eq : splitChild? row11109Orientation.signs box11109_5_gram1_right 0 0 4 5 (65738790323292) true = box11109_5_gram3_right := by decide +kernel

private theorem box11109_5_gram4_run : box11109_5_gram3_left.bind (run row11109Orientation.signs 0 0x0) = box11109_5_gram3_left :=
  run_from_zero row11109Orientation.signs 0 box11109_5_gram3_left

private def box11109_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_5_gram3_left 0 0 5 9 (-65738790323292) false).map Grid.toRows)
private def box11109_5_gram4_left : Option (Grid 12) := box11109_5_gram4_leftRows.map Grid.ofRows
private theorem box11109_5_gram4_left_eq : splitChild? row11109Orientation.signs box11109_5_gram3_left 0 0 5 9 (-65738790323292) false = box11109_5_gram4_left := by decide +kernel

private def box11109_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_5_gram3_left 0 0 5 9 (-65738790323292) true).map Grid.toRows)
private def box11109_5_gram4_right : Option (Grid 12) := box11109_5_gram4_rightRows.map Grid.ofRows
private theorem box11109_5_gram4_right_eq : splitChild? row11109Orientation.signs box11109_5_gram3_left 0 0 5 9 (-65738790323292) true = box11109_5_gram4_right := by decide +kernel

private def box11109_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_5_gram4_left.bind (run row11109Orientation.signs 8 0x98a5a8757598879575a9759698b56594))).map Grid.toRows)
private def box11109_5_gram5_run0 : Option (Grid 12) := box11109_5_gram5_run0Rows.map Grid.ofRows
private theorem box11109_5_gram5_run0_eq : (box11109_5_gram4_left.bind (run row11109Orientation.signs 8 0x98a5a8757598879575a9759698b56594)) = box11109_5_gram5_run0 := by decide +kernel

private theorem box11109_5_gram5_run : box11109_5_gram4_left.bind (run row11109Orientation.signs 8 0x98a5a8757598879575a9759698b56594) = box11109_5_gram5_run0 :=
  box11109_5_gram5_run0_eq

def box11109_5_gram5 : Tree 12 := .close 8 0x98a5a8757598879575a9759698b56594
private theorem box11109_5_gram5_checked : box11109_5_gram5.checkToFrom row11109Orientation.signs (fun _ => false) box11109_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box11109_5_gram5_run (by decide +kernel)

private def box11109_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_5_gram4_right.bind (run row11109Orientation.signs 5 0x64b9b6a9b695a6956594))).map Grid.toRows)
private def box11109_5_gram6_run0 : Option (Grid 12) := box11109_5_gram6_run0Rows.map Grid.ofRows
private theorem box11109_5_gram6_run0_eq : (box11109_5_gram4_right.bind (run row11109Orientation.signs 5 0x64b9b6a9b695a6956594)) = box11109_5_gram6_run0 := by decide +kernel

private theorem box11109_5_gram6_run : box11109_5_gram4_right.bind (run row11109Orientation.signs 5 0x64b9b6a9b695a6956594) = box11109_5_gram6_run0 :=
  box11109_5_gram6_run0_eq

def box11109_5_gram6 : Tree 12 := .close 5 0x64b9b6a9b695a6956594
private theorem box11109_5_gram6_checked : box11109_5_gram6.checkToFrom row11109Orientation.signs (fun _ => false) box11109_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box11109_5_gram6_run (by decide +kernel)

def box11109_5_gram4 : Tree 12 := .split 0 0x0 5 9 (-65738790323292) box11109_5_gram5 box11109_5_gram6
private theorem box11109_5_gram4_checked : box11109_5_gram4.checkToFrom row11109Orientation.signs (fun _ => false) box11109_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box11109_5_gram4_run box11109_5_gram4_left_eq box11109_5_gram4_right_eq box11109_5_gram5_checked box11109_5_gram6_checked

private def box11109_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_5_gram3_right.bind (run row11109Orientation.signs 6 0x5042408284a5a852a2548452))).map Grid.toRows)
private def box11109_5_gram7_run0 : Option (Grid 12) := box11109_5_gram7_run0Rows.map Grid.ofRows
private theorem box11109_5_gram7_run0_eq : (box11109_5_gram3_right.bind (run row11109Orientation.signs 6 0x5042408284a5a852a2548452)) = box11109_5_gram7_run0 := by decide +kernel

private theorem box11109_5_gram7_run : box11109_5_gram3_right.bind (run row11109Orientation.signs 6 0x5042408284a5a852a2548452) = box11109_5_gram7_run0 :=
  box11109_5_gram7_run0_eq

private def box11109_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_5_gram7_run0 0 0 5 9 (-65738790323292) false).map Grid.toRows)
private def box11109_5_gram7_left : Option (Grid 12) := box11109_5_gram7_leftRows.map Grid.ofRows
private theorem box11109_5_gram7_left_eq : splitChild? row11109Orientation.signs box11109_5_gram7_run0 0 0 5 9 (-65738790323292) false = box11109_5_gram7_left := by decide +kernel

private def box11109_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_5_gram7_run0 0 0 5 9 (-65738790323292) true).map Grid.toRows)
private def box11109_5_gram7_right : Option (Grid 12) := box11109_5_gram7_rightRows.map Grid.ofRows
private theorem box11109_5_gram7_right_eq : splitChild? row11109Orientation.signs box11109_5_gram7_run0 0 0 5 9 (-65738790323292) true = box11109_5_gram7_right := by decide +kernel

private def box11109_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_5_gram7_left.bind (run row11109Orientation.signs 23 0x98a7a897a985a890879070a9a0987098a097908490829052a0424031431070989284905290414031431098b54031))).map Grid.toRows)
private def box11109_5_gram8_run0 : Option (Grid 12) := box11109_5_gram8_run0Rows.map Grid.ofRows
private theorem box11109_5_gram8_run0_eq : (box11109_5_gram7_left.bind (run row11109Orientation.signs 23 0x98a7a897a985a890879070a9a0987098a097908490829052a0424031431070989284905290414031431098b54031)) = box11109_5_gram8_run0 := by decide +kernel

private theorem box11109_5_gram8_run : box11109_5_gram7_left.bind (run row11109Orientation.signs 23 0x98a7a897a985a890879070a9a0987098a097908490829052a0424031431070989284905290414031431098b54031) = box11109_5_gram8_run0 :=
  box11109_5_gram8_run0_eq

def box11109_5_gram8 : Tree 12 := .close 23 0x98a7a897a985a890879070a9a0987098a097908490829052a0424031431070989284905290414031431098b54031
private theorem box11109_5_gram8_checked : box11109_5_gram8.checkToFrom row11109Orientation.signs (fun _ => false) box11109_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box11109_5_gram8_run (by decide +kernel)

private def box11109_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_5_gram7_right.bind (run row11109Orientation.signs 12 0x65a4a694659454a995b8a69798a5a985a875879575a998b5))).map Grid.toRows)
private def box11109_5_gram9_run0 : Option (Grid 12) := box11109_5_gram9_run0Rows.map Grid.ofRows
private theorem box11109_5_gram9_run0_eq : (box11109_5_gram7_right.bind (run row11109Orientation.signs 12 0x65a4a694659454a995b8a69798a5a985a875879575a998b5)) = box11109_5_gram9_run0 := by decide +kernel

private theorem box11109_5_gram9_run : box11109_5_gram7_right.bind (run row11109Orientation.signs 12 0x65a4a694659454a995b8a69798a5a985a875879575a998b5) = box11109_5_gram9_run0 :=
  box11109_5_gram9_run0_eq

def box11109_5_gram9 : Tree 12 := .close 12 0x65a4a694659454a995b8a69798a5a985a875879575a998b5
private theorem box11109_5_gram9_checked : box11109_5_gram9.checkToFrom row11109Orientation.signs (fun _ => false) box11109_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box11109_5_gram9_run (by decide +kernel)

def box11109_5_gram7 : Tree 12 := .split 6 0x5042408284a5a852a2548452 5 9 (-65738790323292) box11109_5_gram8 box11109_5_gram9
private theorem box11109_5_gram7_checked : box11109_5_gram7.checkToFrom row11109Orientation.signs (fun _ => false) box11109_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box11109_5_gram7_run box11109_5_gram7_left_eq box11109_5_gram7_right_eq box11109_5_gram8_checked box11109_5_gram9_checked

def box11109_5_gram3 : Tree 12 := .split 0 0x0 4 5 (65738790323292) box11109_5_gram4 box11109_5_gram7
private theorem box11109_5_gram3_checked : box11109_5_gram3.checkToFrom row11109Orientation.signs (fun _ => false) box11109_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11109_5_gram3_run box11109_5_gram3_left_eq box11109_5_gram3_right_eq box11109_5_gram4_checked box11109_5_gram7_checked

def box11109_5_gram1 : Tree 12 := .split 0 0x0 5 9 (-112494026408898) box11109_5_gram2 box11109_5_gram3
private theorem box11109_5_gram1_checked : box11109_5_gram1.checkToFrom row11109Orientation.signs (fun _ => false) box11109_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11109_5_gram1_run box11109_5_gram1_left_eq box11109_5_gram1_right_eq box11109_5_gram2_checked box11109_5_gram3_checked

private def box11109_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_5_gram0_right.bind (run row11109Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11109_5_gram10_run0 : Option (Grid 12) := box11109_5_gram10_run0Rows.map Grid.ofRows
private theorem box11109_5_gram10_run0_eq : (box11109_5_gram0_right.bind (run row11109Orientation.signs 1 0x42a5)) = box11109_5_gram10_run0 := by decide +kernel

private theorem box11109_5_gram10_run : box11109_5_gram0_right.bind (run row11109Orientation.signs 1 0x42a5) = box11109_5_gram10_run0 :=
  box11109_5_gram10_run0_eq

def box11109_5_gram10 : Tree 12 := .close 1 0x42a5
private theorem box11109_5_gram10_checked : box11109_5_gram10.checkToFrom row11109Orientation.signs (fun _ => false) box11109_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box11109_5_gram10_run (by decide +kernel)

def box11109_5_gram0 : Tree 12 := .split 1 0xa697 4 5 (112494026408898) box11109_5_gram1 box11109_5_gram10
private theorem box11109_5_gram0_checked : box11109_5_gram0.checkToFrom row11109Orientation.signs (fun _ => false) box11109_5_start = true :=
  Tree.checkToFrom_split_eq box11109_5_gram0_run box11109_5_gram0_left_eq box11109_5_gram0_right_eq box11109_5_gram1_checked box11109_5_gram10_checked

def box11109_5 : CoherenceTree 12 := .box box11109_5_gram0

theorem box11109_5_checked : box11109_5.withAngles row11109Pattern row11109Orientation.signs row11109Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11109Pattern) (s := row11109Orientation.signs) (cuts := row11109Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11109_5_gram0)
    box11109_5_start_eq box11109_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
