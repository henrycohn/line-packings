module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14942 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14942_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14942Pattern row14942Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box14942_0_start : Option (Grid 12) := box14942_0_startRows.map Grid.ofRows
private theorem box14942_0_start_eq : (some (angleStart row14942Pattern row14942Cuts (203787883138514, 204157319045446))) = box14942_0_start := by decide +kernel

private def box14942_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_0_start.bind (run row14942Orientation.signs 4 0x32102130b387b871))).map Grid.toRows)
private def box14942_0_gram0_run0 : Option (Grid 12) := box14942_0_gram0_run0Rows.map Grid.ofRows
private theorem box14942_0_gram0_run0_eq : (box14942_0_start.bind (run row14942Orientation.signs 4 0x32102130b387b871)) = box14942_0_gram0_run0 := by decide +kernel

private theorem box14942_0_gram0_run : box14942_0_start.bind (run row14942Orientation.signs 4 0x32102130b387b871) = box14942_0_gram0_run0 :=
  box14942_0_gram0_run0_eq

private def box14942_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_0_gram0_run0 0 0 3 4 (82238507036337) false).map Grid.toRows)
private def box14942_0_gram0_left : Option (Grid 12) := box14942_0_gram0_leftRows.map Grid.ofRows
private theorem box14942_0_gram0_left_eq : splitChild? row14942Orientation.signs box14942_0_gram0_run0 0 0 3 4 (82238507036337) false = box14942_0_gram0_left := by decide +kernel

private def box14942_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_0_gram0_run0 0 0 3 4 (82238507036337) true).map Grid.toRows)
private def box14942_0_gram0_right : Option (Grid 12) := box14942_0_gram0_rightRows.map Grid.ofRows
private theorem box14942_0_gram0_right_eq : splitChild? row14942Orientation.signs box14942_0_gram0_run0 0 0 3 4 (82238507036337) true = box14942_0_gram0_right := by decide +kernel

private theorem box14942_0_gram1_run : box14942_0_gram0_left.bind (run row14942Orientation.signs 0 0x0) = box14942_0_gram0_left :=
  run_from_zero row14942Orientation.signs 0 box14942_0_gram0_left

private def box14942_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_0_gram0_left 0 0 3 4 (47924192555123) false).map Grid.toRows)
private def box14942_0_gram1_left : Option (Grid 12) := box14942_0_gram1_leftRows.map Grid.ofRows
private theorem box14942_0_gram1_left_eq : splitChild? row14942Orientation.signs box14942_0_gram0_left 0 0 3 4 (47924192555123) false = box14942_0_gram1_left := by decide +kernel

private def box14942_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_0_gram0_left 0 0 3 4 (47924192555123) true).map Grid.toRows)
private def box14942_0_gram1_right : Option (Grid 12) := box14942_0_gram1_rightRows.map Grid.ofRows
private theorem box14942_0_gram1_right_eq : splitChild? row14942Orientation.signs box14942_0_gram0_left 0 0 3 4 (47924192555123) true = box14942_0_gram1_right := by decide +kernel

private theorem box14942_0_gram2_run : box14942_0_gram1_left.bind (run row14942Orientation.signs 0 0x0) = box14942_0_gram1_left :=
  run_from_zero row14942Orientation.signs 0 box14942_0_gram1_left

private def box14942_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_0_gram1_left 0 0 1 7 (40157927439102) false).map Grid.toRows)
private def box14942_0_gram2_left : Option (Grid 12) := box14942_0_gram2_leftRows.map Grid.ofRows
private theorem box14942_0_gram2_left_eq : splitChild? row14942Orientation.signs box14942_0_gram1_left 0 0 1 7 (40157927439102) false = box14942_0_gram2_left := by decide +kernel

private def box14942_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14942Orientation.signs box14942_0_gram1_left 0 0 1 7 (40157927439102) true).map Grid.toRows)
private def box14942_0_gram2_right : Option (Grid 12) := box14942_0_gram2_rightRows.map Grid.ofRows
private theorem box14942_0_gram2_right_eq : splitChild? row14942Orientation.signs box14942_0_gram1_left 0 0 1 7 (40157927439102) true = box14942_0_gram2_right := by decide +kernel

private def box14942_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_0_gram2_left.bind (run row14942Orientation.signs 11 0x83a9a8b5a3b4ba53b543a398b387a8b5b543b871b371))).map Grid.toRows)
private def box14942_0_gram3_run0 : Option (Grid 12) := box14942_0_gram3_run0Rows.map Grid.ofRows
private theorem box14942_0_gram3_run0_eq : (box14942_0_gram2_left.bind (run row14942Orientation.signs 11 0x83a9a8b5a3b4ba53b543a398b387a8b5b543b871b371)) = box14942_0_gram3_run0 := by decide +kernel

private theorem box14942_0_gram3_run : box14942_0_gram2_left.bind (run row14942Orientation.signs 11 0x83a9a8b5a3b4ba53b543a398b387a8b5b543b871b371) = box14942_0_gram3_run0 :=
  box14942_0_gram3_run0_eq

def box14942_0_gram3 : Tree 12 := .close 11 0x83a9a8b5a3b4ba53b543a398b387a8b5b543b871b371
private theorem box14942_0_gram3_checked : box14942_0_gram3.checkToFrom row14942Orientation.signs (fun _ => false) box14942_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box14942_0_gram3_run (by decide +kernel)

private def box14942_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_0_gram2_right.bind (run row14942Orientation.signs 6 0x83a9a8b5a3b4ba53b543b371))).map Grid.toRows)
private def box14942_0_gram4_run0 : Option (Grid 12) := box14942_0_gram4_run0Rows.map Grid.ofRows
private theorem box14942_0_gram4_run0_eq : (box14942_0_gram2_right.bind (run row14942Orientation.signs 6 0x83a9a8b5a3b4ba53b543b371)) = box14942_0_gram4_run0 := by decide +kernel

private theorem box14942_0_gram4_run : box14942_0_gram2_right.bind (run row14942Orientation.signs 6 0x83a9a8b5a3b4ba53b543b371) = box14942_0_gram4_run0 :=
  box14942_0_gram4_run0_eq

def box14942_0_gram4 : Tree 12 := .close 6 0x83a9a8b5a3b4ba53b543b371
private theorem box14942_0_gram4_checked : box14942_0_gram4.checkToFrom row14942Orientation.signs (fun _ => false) box14942_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box14942_0_gram4_run (by decide +kernel)

def box14942_0_gram2 : Tree 12 := .split 0 0x0 1 7 (40157927439102) box14942_0_gram3 box14942_0_gram4
private theorem box14942_0_gram2_checked : box14942_0_gram2.checkToFrom row14942Orientation.signs (fun _ => false) box14942_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box14942_0_gram2_run box14942_0_gram2_left_eq box14942_0_gram2_right_eq box14942_0_gram3_checked box14942_0_gram4_checked

private def box14942_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_0_gram1_right.bind (run row14942Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box14942_0_gram5_run0 : Option (Grid 12) := box14942_0_gram5_run0Rows.map Grid.ofRows
private theorem box14942_0_gram5_run0_eq : (box14942_0_gram1_right.bind (run row14942Orientation.signs 2 0x43204031)) = box14942_0_gram5_run0 := by decide +kernel

private theorem box14942_0_gram5_run : box14942_0_gram1_right.bind (run row14942Orientation.signs 2 0x43204031) = box14942_0_gram5_run0 :=
  box14942_0_gram5_run0_eq

def box14942_0_gram5 : Tree 12 := .close 2 0x43204031
private theorem box14942_0_gram5_checked : box14942_0_gram5.checkToFrom row14942Orientation.signs (fun _ => false) box14942_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box14942_0_gram5_run (by decide +kernel)

def box14942_0_gram1 : Tree 12 := .split 0 0x0 3 4 (47924192555123) box14942_0_gram2 box14942_0_gram5
private theorem box14942_0_gram1_checked : box14942_0_gram1.checkToFrom row14942Orientation.signs (fun _ => false) box14942_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box14942_0_gram1_run box14942_0_gram1_left_eq box14942_0_gram1_right_eq box14942_0_gram2_checked box14942_0_gram5_checked

private def box14942_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14942_0_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031))).map Grid.toRows)
private def box14942_0_gram6_run0 : Option (Grid 12) := box14942_0_gram6_run0Rows.map Grid.ofRows
private theorem box14942_0_gram6_run0_eq : (box14942_0_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031)) = box14942_0_gram6_run0 := by decide +kernel

private theorem box14942_0_gram6_run : box14942_0_gram0_right.bind (run row14942Orientation.signs 3 0x432042534031) = box14942_0_gram6_run0 :=
  box14942_0_gram6_run0_eq

def box14942_0_gram6 : Tree 12 := .close 3 0x432042534031
private theorem box14942_0_gram6_checked : box14942_0_gram6.checkToFrom row14942Orientation.signs (fun _ => false) box14942_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box14942_0_gram6_run (by decide +kernel)

def box14942_0_gram0 : Tree 12 := .split 4 0x32102130b387b871 3 4 (82238507036337) box14942_0_gram1 box14942_0_gram6
private theorem box14942_0_gram0_checked : box14942_0_gram0.checkToFrom row14942Orientation.signs (fun _ => false) box14942_0_start = true :=
  Tree.checkToFrom_split_eq box14942_0_gram0_run box14942_0_gram0_left_eq box14942_0_gram0_right_eq box14942_0_gram1_checked box14942_0_gram6_checked

def box14942_0 : CoherenceTree 12 := .box box14942_0_gram0

theorem box14942_0_checked : box14942_0.withAngles row14942Pattern row14942Orientation.signs row14942Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14942Pattern) (s := row14942Orientation.signs) (cuts := row14942Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box14942_0_gram0)
    box14942_0_start_eq box14942_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
