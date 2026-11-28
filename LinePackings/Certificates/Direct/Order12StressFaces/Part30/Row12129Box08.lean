module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12129 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12129_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12129Pattern row12129Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12129_8_start : Option (Grid 12) := box12129_8_startRows.map Grid.ofRows
private theorem box12129_8_start_eq : (some (angleStart row12129Pattern row12129Cuts (206743370393976, 207112806300908))) = box12129_8_start := by decide +kernel

private def box12129_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_8_start.bind (run row12129Orientation.signs 6 0xa1942130a6b7429691a4a194))).map Grid.toRows)
private def box12129_8_gram0_run0 : Option (Grid 12) := box12129_8_gram0_run0Rows.map Grid.ofRows
private theorem box12129_8_gram0_run0_eq : (box12129_8_start.bind (run row12129Orientation.signs 6 0xa1942130a6b7429691a4a194)) = box12129_8_gram0_run0 := by decide +kernel

private theorem box12129_8_gram0_run : box12129_8_start.bind (run row12129Orientation.signs 6 0xa1942130a6b7429691a4a194) = box12129_8_gram0_run0 :=
  box12129_8_gram0_run0_eq

private def box12129_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_8_gram0_run0 0 0 3 4 (114671920349500) false).map Grid.toRows)
private def box12129_8_gram0_left : Option (Grid 12) := box12129_8_gram0_leftRows.map Grid.ofRows
private theorem box12129_8_gram0_left_eq : splitChild? row12129Orientation.signs box12129_8_gram0_run0 0 0 3 4 (114671920349500) false = box12129_8_gram0_left := by decide +kernel

private def box12129_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_8_gram0_run0 0 0 3 4 (114671920349500) true).map Grid.toRows)
private def box12129_8_gram0_right : Option (Grid 12) := box12129_8_gram0_rightRows.map Grid.ofRows
private theorem box12129_8_gram0_right_eq : splitChild? row12129Orientation.signs box12129_8_gram0_run0 0 0 3 4 (114671920349500) true = box12129_8_gram0_right := by decide +kernel

private theorem box12129_8_gram1_run : box12129_8_gram0_left.bind (run row12129Orientation.signs 0 0x0) = box12129_8_gram0_left :=
  run_from_zero row12129Orientation.signs 0 box12129_8_gram0_left

private def box12129_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_8_gram0_left 0 0 3 10 (-114671920349500) false).map Grid.toRows)
private def box12129_8_gram1_left : Option (Grid 12) := box12129_8_gram1_leftRows.map Grid.ofRows
private theorem box12129_8_gram1_left_eq : splitChild? row12129Orientation.signs box12129_8_gram0_left 0 0 3 10 (-114671920349500) false = box12129_8_gram1_left := by decide +kernel

private def box12129_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_8_gram0_left 0 0 3 10 (-114671920349500) true).map Grid.toRows)
private def box12129_8_gram1_right : Option (Grid 12) := box12129_8_gram1_rightRows.map Grid.ofRows
private theorem box12129_8_gram1_right_eq : splitChild? row12129Orientation.signs box12129_8_gram0_left 0 0 3 10 (-114671920349500) true = box12129_8_gram1_right := by decide +kernel

private def box12129_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_8_gram1_left.bind (run row12129Orientation.signs 1 0x63a7))).map Grid.toRows)
private def box12129_8_gram2_run0 : Option (Grid 12) := box12129_8_gram2_run0Rows.map Grid.ofRows
private theorem box12129_8_gram2_run0_eq : (box12129_8_gram1_left.bind (run row12129Orientation.signs 1 0x63a7)) = box12129_8_gram2_run0 := by decide +kernel

private theorem box12129_8_gram2_run : box12129_8_gram1_left.bind (run row12129Orientation.signs 1 0x63a7) = box12129_8_gram2_run0 :=
  box12129_8_gram2_run0_eq

private def box12129_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_8_gram2_run0 0 0 3 4 (68451477373796) false).map Grid.toRows)
private def box12129_8_gram2_left : Option (Grid 12) := box12129_8_gram2_leftRows.map Grid.ofRows
private theorem box12129_8_gram2_left_eq : splitChild? row12129Orientation.signs box12129_8_gram2_run0 0 0 3 4 (68451477373796) false = box12129_8_gram2_left := by decide +kernel

private def box12129_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_8_gram2_run0 0 0 3 4 (68451477373796) true).map Grid.toRows)
private def box12129_8_gram2_right : Option (Grid 12) := box12129_8_gram2_rightRows.map Grid.ofRows
private theorem box12129_8_gram2_right_eq : splitChild? row12129Orientation.signs box12129_8_gram2_run0 0 0 3 4 (68451477373796) true = box12129_8_gram2_right := by decide +kernel

private def box12129_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_8_gram2_left.bind (run row12129Orientation.signs 8 0x70434031431040737063604363744031))).map Grid.toRows)
private def box12129_8_gram3_run0 : Option (Grid 12) := box12129_8_gram3_run0Rows.map Grid.ofRows
private theorem box12129_8_gram3_run0_eq : (box12129_8_gram2_left.bind (run row12129Orientation.signs 8 0x70434031431040737063604363744031)) = box12129_8_gram3_run0 := by decide +kernel

private theorem box12129_8_gram3_run : box12129_8_gram2_left.bind (run row12129Orientation.signs 8 0x70434031431040737063604363744031) = box12129_8_gram3_run0 :=
  box12129_8_gram3_run0_eq

def box12129_8_gram3 : Tree 12 := .close 8 0x70434031431040737063604363744031
private theorem box12129_8_gram3_checked : box12129_8_gram3.checkToFrom row12129Orientation.signs (fun _ => false) box12129_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box12129_8_gram3_run (by decide +kernel)

private def box12129_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_8_gram2_right.bind (run row12129Orientation.signs 5 0x60747064706360434031))).map Grid.toRows)
private def box12129_8_gram4_run0 : Option (Grid 12) := box12129_8_gram4_run0Rows.map Grid.ofRows
private theorem box12129_8_gram4_run0_eq : (box12129_8_gram2_right.bind (run row12129Orientation.signs 5 0x60747064706360434031)) = box12129_8_gram4_run0 := by decide +kernel

private theorem box12129_8_gram4_run : box12129_8_gram2_right.bind (run row12129Orientation.signs 5 0x60747064706360434031) = box12129_8_gram4_run0 :=
  box12129_8_gram4_run0_eq

def box12129_8_gram4 : Tree 12 := .close 5 0x60747064706360434031
private theorem box12129_8_gram4_checked : box12129_8_gram4.checkToFrom row12129Orientation.signs (fun _ => false) box12129_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box12129_8_gram4_run (by decide +kernel)

def box12129_8_gram2 : Tree 12 := .split 1 0x63a7 3 4 (68451477373796) box12129_8_gram3 box12129_8_gram4
private theorem box12129_8_gram2_checked : box12129_8_gram2.checkToFrom row12129Orientation.signs (fun _ => false) box12129_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12129_8_gram2_run box12129_8_gram2_left_eq box12129_8_gram2_right_eq box12129_8_gram3_checked box12129_8_gram4_checked

private theorem box12129_8_gram5_run : box12129_8_gram1_right.bind (run row12129Orientation.signs 0 0x0) = box12129_8_gram1_right :=
  run_from_zero row12129Orientation.signs 0 box12129_8_gram1_right

private def box12129_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_8_gram1_right 0 0 3 4 (68451477373796) false).map Grid.toRows)
private def box12129_8_gram5_left : Option (Grid 12) := box12129_8_gram5_leftRows.map Grid.ofRows
private theorem box12129_8_gram5_left_eq : splitChild? row12129Orientation.signs box12129_8_gram1_right 0 0 3 4 (68451477373796) false = box12129_8_gram5_left := by decide +kernel

private def box12129_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_8_gram1_right 0 0 3 4 (68451477373796) true).map Grid.toRows)
private def box12129_8_gram5_right : Option (Grid 12) := box12129_8_gram5_rightRows.map Grid.ofRows
private theorem box12129_8_gram5_right_eq : splitChild? row12129Orientation.signs box12129_8_gram1_right 0 0 3 4 (68451477373796) true = box12129_8_gram5_right := by decide +kernel

private def box12129_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_8_gram5_left.bind (run row12129Orientation.signs 8 0x70434031431040737063604363744031))).map Grid.toRows)
private def box12129_8_gram6_run0 : Option (Grid 12) := box12129_8_gram6_run0Rows.map Grid.ofRows
private theorem box12129_8_gram6_run0_eq : (box12129_8_gram5_left.bind (run row12129Orientation.signs 8 0x70434031431040737063604363744031)) = box12129_8_gram6_run0 := by decide +kernel

private theorem box12129_8_gram6_run : box12129_8_gram5_left.bind (run row12129Orientation.signs 8 0x70434031431040737063604363744031) = box12129_8_gram6_run0 :=
  box12129_8_gram6_run0_eq

def box12129_8_gram6 : Tree 12 := .close 8 0x70434031431040737063604363744031
private theorem box12129_8_gram6_checked : box12129_8_gram6.checkToFrom row12129Orientation.signs (fun _ => false) box12129_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box12129_8_gram6_run (by decide +kernel)

private def box12129_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_8_gram5_right.bind (run row12129Orientation.signs 12 0x40b7b09690a46074b073a0737043a0414031432042104031))).map Grid.toRows)
private def box12129_8_gram7_run0 : Option (Grid 12) := box12129_8_gram7_run0Rows.map Grid.ofRows
private theorem box12129_8_gram7_run0_eq : (box12129_8_gram5_right.bind (run row12129Orientation.signs 12 0x40b7b09690a46074b073a0737043a0414031432042104031)) = box12129_8_gram7_run0 := by decide +kernel

private theorem box12129_8_gram7_run : box12129_8_gram5_right.bind (run row12129Orientation.signs 12 0x40b7b09690a46074b073a0737043a0414031432042104031) = box12129_8_gram7_run0 :=
  box12129_8_gram7_run0_eq

def box12129_8_gram7 : Tree 12 := .close 12 0x40b7b09690a46074b073a0737043a0414031432042104031
private theorem box12129_8_gram7_checked : box12129_8_gram7.checkToFrom row12129Orientation.signs (fun _ => false) box12129_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box12129_8_gram7_run (by decide +kernel)

def box12129_8_gram5 : Tree 12 := .split 0 0x0 3 4 (68451477373796) box12129_8_gram6 box12129_8_gram7
private theorem box12129_8_gram5_checked : box12129_8_gram5.checkToFrom row12129Orientation.signs (fun _ => false) box12129_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box12129_8_gram5_run box12129_8_gram5_left_eq box12129_8_gram5_right_eq box12129_8_gram6_checked box12129_8_gram7_checked

def box12129_8_gram1 : Tree 12 := .split 0 0x0 3 10 (-114671920349500) box12129_8_gram2 box12129_8_gram5
private theorem box12129_8_gram1_checked : box12129_8_gram1.checkToFrom row12129Orientation.signs (fun _ => false) box12129_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12129_8_gram1_run box12129_8_gram1_left_eq box12129_8_gram1_right_eq box12129_8_gram2_checked box12129_8_gram5_checked

private def box12129_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_8_gram0_right.bind (run row12129Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12129_8_gram8_run0 : Option (Grid 12) := box12129_8_gram8_run0Rows.map Grid.ofRows
private theorem box12129_8_gram8_run0_eq : (box12129_8_gram0_right.bind (run row12129Orientation.signs 1 0x3041)) = box12129_8_gram8_run0 := by decide +kernel

private theorem box12129_8_gram8_run : box12129_8_gram0_right.bind (run row12129Orientation.signs 1 0x3041) = box12129_8_gram8_run0 :=
  box12129_8_gram8_run0_eq

def box12129_8_gram8 : Tree 12 := .close 1 0x3041
private theorem box12129_8_gram8_checked : box12129_8_gram8.checkToFrom row12129Orientation.signs (fun _ => false) box12129_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box12129_8_gram8_run (by decide +kernel)

def box12129_8_gram0 : Tree 12 := .split 6 0xa1942130a6b7429691a4a194 3 4 (114671920349500) box12129_8_gram1 box12129_8_gram8
private theorem box12129_8_gram0_checked : box12129_8_gram0.checkToFrom row12129Orientation.signs (fun _ => false) box12129_8_start = true :=
  Tree.checkToFrom_split_eq box12129_8_gram0_run box12129_8_gram0_left_eq box12129_8_gram0_right_eq box12129_8_gram1_checked box12129_8_gram8_checked

def box12129_8 : CoherenceTree 12 := .box box12129_8_gram0

theorem box12129_8_checked : box12129_8.withAngles row12129Pattern row12129Orientation.signs row12129Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12129Pattern) (s := row12129Orientation.signs) (cuts := row12129Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12129_8_gram0)
    box12129_8_start_eq box12129_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
