module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row19942Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row19942Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19942 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19942_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19942Pattern row19942Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box19942_5_start : Option (Grid 12) := box19942_5_startRows.map Grid.ofRows
private theorem box19942_5_start_eq : (some (angleStart row19942Pattern row19942Cuts (205635062673177, 206004498580110))) = box19942_5_start := by decide +kernel

private def box19942_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_5_start.bind (run row19942Orientation.signs 13 0x215321303210b265215365b221303210b3a86375215321303210))).map Grid.toRows)
private def box19942_5_gram0_run0 : Option (Grid 12) := box19942_5_gram0_run0Rows.map Grid.ofRows
private theorem box19942_5_gram0_run0_eq : (box19942_5_start.bind (run row19942Orientation.signs 13 0x215321303210b265215365b221303210b3a86375215321303210)) = box19942_5_gram0_run0 := by decide +kernel

private theorem box19942_5_gram0_run : box19942_5_start.bind (run row19942Orientation.signs 13 0x215321303210b265215365b221303210b3a86375215321303210) = box19942_5_gram0_run0 :=
  box19942_5_gram0_run0_eq

private def box19942_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_5_gram0_run0 0 0 1 11 (112494026408898) false).map Grid.toRows)
private def box19942_5_gram0_left : Option (Grid 12) := box19942_5_gram0_leftRows.map Grid.ofRows
private theorem box19942_5_gram0_left_eq : splitChild? row19942Orientation.signs box19942_5_gram0_run0 0 0 1 11 (112494026408898) false = box19942_5_gram0_left := by decide +kernel

private def box19942_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_5_gram0_run0 0 0 1 11 (112494026408898) true).map Grid.toRows)
private def box19942_5_gram0_right : Option (Grid 12) := box19942_5_gram0_rightRows.map Grid.ofRows
private theorem box19942_5_gram0_right_eq : splitChild? row19942Orientation.signs box19942_5_gram0_run0 0 0 1 11 (112494026408898) true = box19942_5_gram0_right := by decide +kernel

private def box19942_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_5_gram0_left.bind (run row19942Orientation.signs 10 0x2130321021532130321021533210215321303210))).map Grid.toRows)
private def box19942_5_gram1_run0 : Option (Grid 12) := box19942_5_gram1_run0Rows.map Grid.ofRows
private theorem box19942_5_gram1_run0_eq : (box19942_5_gram0_left.bind (run row19942Orientation.signs 10 0x2130321021532130321021533210215321303210)) = box19942_5_gram1_run0 := by decide +kernel

private theorem box19942_5_gram1_run : box19942_5_gram0_left.bind (run row19942Orientation.signs 10 0x2130321021532130321021533210215321303210) = box19942_5_gram1_run0 :=
  box19942_5_gram1_run0_eq

private def box19942_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_5_gram1_run0 0 0 3 11 (-127459561297801) false).map Grid.toRows)
private def box19942_5_gram1_left : Option (Grid 12) := box19942_5_gram1_leftRows.map Grid.ofRows
private theorem box19942_5_gram1_left_eq : splitChild? row19942Orientation.signs box19942_5_gram1_run0 0 0 3 11 (-127459561297801) false = box19942_5_gram1_left := by decide +kernel

private def box19942_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_5_gram1_run0 0 0 3 11 (-127459561297801) true).map Grid.toRows)
private def box19942_5_gram1_right : Option (Grid 12) := box19942_5_gram1_rightRows.map Grid.ofRows
private theorem box19942_5_gram1_right_eq : splitChild? row19942Orientation.signs box19942_5_gram1_run0 0 0 3 11 (-127459561297801) true = box19942_5_gram1_right := by decide +kernel

private theorem box19942_5_gram2_run : box19942_5_gram1_left.bind (run row19942Orientation.signs 0 0x0) = box19942_5_gram1_left :=
  run_from_zero row19942Orientation.signs 0 box19942_5_gram1_left

private def box19942_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_5_gram1_left 0 0 1 11 (65738790323292) false).map Grid.toRows)
private def box19942_5_gram2_left : Option (Grid 12) := box19942_5_gram2_leftRows.map Grid.ofRows
private theorem box19942_5_gram2_left_eq : splitChild? row19942Orientation.signs box19942_5_gram1_left 0 0 1 11 (65738790323292) false = box19942_5_gram2_left := by decide +kernel

private def box19942_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_5_gram1_left 0 0 1 11 (65738790323292) true).map Grid.toRows)
private def box19942_5_gram2_right : Option (Grid 12) := box19942_5_gram2_rightRows.map Grid.ofRows
private theorem box19942_5_gram2_right_eq : splitChild? row19942Orientation.signs box19942_5_gram1_left 0 0 1 11 (65738790323292) true = box19942_5_gram2_right := by decide +kernel

private def box19942_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_5_gram2_left.bind (run row19942Orientation.signs 23 0x615265326132635132512130612032102153536260526032502121303210215353622130321021b5b26565b2b251))).map Grid.toRows)
private def box19942_5_gram3_run0 : Option (Grid 12) := box19942_5_gram3_run0Rows.map Grid.ofRows
private theorem box19942_5_gram3_run0_eq : (box19942_5_gram2_left.bind (run row19942Orientation.signs 23 0x615265326132635132512130612032102153536260526032502121303210215353622130321021b5b26565b2b251)) = box19942_5_gram3_run0 := by decide +kernel

private theorem box19942_5_gram3_run : box19942_5_gram2_left.bind (run row19942Orientation.signs 23 0x615265326132635132512130612032102153536260526032502121303210215353622130321021b5b26565b2b251) = box19942_5_gram3_run0 :=
  box19942_5_gram3_run0_eq

def box19942_5_gram3 : Tree 12 := .close 23 0x615265326132635132512130612032102153536260526032502121303210215353622130321021b5b26565b2b251
private theorem box19942_5_gram3_checked : box19942_5_gram3.checkToFrom row19942Orientation.signs (fun _ => false) box19942_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box19942_5_gram3_run (by decide +kernel)

private theorem box19942_5_gram4_run : box19942_5_gram2_right.bind (run row19942Orientation.signs 0 0x0) = box19942_5_gram2_right :=
  run_from_zero row19942Orientation.signs 0 box19942_5_gram2_right

private def box19942_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_5_gram2_right 0 0 3 11 (-160122473610949) false).map Grid.toRows)
private def box19942_5_gram4_left : Option (Grid 12) := box19942_5_gram4_leftRows.map Grid.ofRows
private theorem box19942_5_gram4_left_eq : splitChild? row19942Orientation.signs box19942_5_gram2_right 0 0 3 11 (-160122473610949) false = box19942_5_gram4_left := by decide +kernel

private def box19942_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19942Orientation.signs box19942_5_gram2_right 0 0 3 11 (-160122473610949) true).map Grid.toRows)
private def box19942_5_gram4_right : Option (Grid 12) := box19942_5_gram4_rightRows.map Grid.ofRows
private theorem box19942_5_gram4_right_eq : splitChild? row19942Orientation.signs box19942_5_gram2_right 0 0 3 11 (-160122473610949) true = box19942_5_gram4_right := by decide +kernel

private def box19942_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_5_gram4_left.bind (run row19942Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19942_5_gram5_run0 : Option (Grid 12) := box19942_5_gram5_run0Rows.map Grid.ofRows
private theorem box19942_5_gram5_run0_eq : (box19942_5_gram4_left.bind (run row19942Orientation.signs 1 0xb031)) = box19942_5_gram5_run0 := by decide +kernel

private theorem box19942_5_gram5_run : box19942_5_gram4_left.bind (run row19942Orientation.signs 1 0xb031) = box19942_5_gram5_run0 :=
  box19942_5_gram5_run0_eq

def box19942_5_gram5 : Tree 12 := .close 1 0xb031
private theorem box19942_5_gram5_checked : box19942_5_gram5.checkToFrom row19942Orientation.signs (fun _ => false) box19942_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box19942_5_gram5_run (by decide +kernel)

private def box19942_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_5_gram4_right.bind (run row19942Orientation.signs 15 0x2153536265322130632032102153536260525021213032102153536263b7))).map Grid.toRows)
private def box19942_5_gram6_run0 : Option (Grid 12) := box19942_5_gram6_run0Rows.map Grid.ofRows
private theorem box19942_5_gram6_run0_eq : (box19942_5_gram4_right.bind (run row19942Orientation.signs 15 0x2153536265322130632032102153536260525021213032102153536263b7)) = box19942_5_gram6_run0 := by decide +kernel

private theorem box19942_5_gram6_run : box19942_5_gram4_right.bind (run row19942Orientation.signs 15 0x2153536265322130632032102153536260525021213032102153536263b7) = box19942_5_gram6_run0 :=
  box19942_5_gram6_run0_eq

def box19942_5_gram6 : Tree 12 := .close 15 0x2153536265322130632032102153536260525021213032102153536263b7
private theorem box19942_5_gram6_checked : box19942_5_gram6.checkToFrom row19942Orientation.signs (fun _ => false) box19942_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box19942_5_gram6_run (by decide +kernel)

def box19942_5_gram4 : Tree 12 := .split 0 0x0 3 11 (-160122473610949) box19942_5_gram5 box19942_5_gram6
private theorem box19942_5_gram4_checked : box19942_5_gram4.checkToFrom row19942Orientation.signs (fun _ => false) box19942_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box19942_5_gram4_run box19942_5_gram4_left_eq box19942_5_gram4_right_eq box19942_5_gram5_checked box19942_5_gram6_checked

def box19942_5_gram2 : Tree 12 := .split 0 0x0 1 11 (65738790323292) box19942_5_gram3 box19942_5_gram4
private theorem box19942_5_gram2_checked : box19942_5_gram2.checkToFrom row19942Orientation.signs (fun _ => false) box19942_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box19942_5_gram2_run box19942_5_gram2_left_eq box19942_5_gram2_right_eq box19942_5_gram3_checked box19942_5_gram4_checked

private def box19942_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_5_gram1_right.bind (run row19942Orientation.signs 11 0x6052603250212130321065b321535362653263b863b7))).map Grid.toRows)
private def box19942_5_gram7_run0 : Option (Grid 12) := box19942_5_gram7_run0Rows.map Grid.ofRows
private theorem box19942_5_gram7_run0_eq : (box19942_5_gram1_right.bind (run row19942Orientation.signs 11 0x6052603250212130321065b321535362653263b863b7)) = box19942_5_gram7_run0 := by decide +kernel

private theorem box19942_5_gram7_run : box19942_5_gram1_right.bind (run row19942Orientation.signs 11 0x6052603250212130321065b321535362653263b863b7) = box19942_5_gram7_run0 :=
  box19942_5_gram7_run0_eq

def box19942_5_gram7 : Tree 12 := .close 11 0x6052603250212130321065b321535362653263b863b7
private theorem box19942_5_gram7_checked : box19942_5_gram7.checkToFrom row19942Orientation.signs (fun _ => false) box19942_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box19942_5_gram7_run (by decide +kernel)

def box19942_5_gram1 : Tree 12 := .split 10 0x2130321021532130321021533210215321303210 3 11 (-127459561297801) box19942_5_gram2 box19942_5_gram7
private theorem box19942_5_gram1_checked : box19942_5_gram1.checkToFrom row19942Orientation.signs (fun _ => false) box19942_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box19942_5_gram1_run box19942_5_gram1_left_eq box19942_5_gram1_right_eq box19942_5_gram2_checked box19942_5_gram7_checked

private def box19942_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19942_5_gram0_right.bind (run row19942Orientation.signs 20 0x1053536265325021213063203210215353626052653250212130321063b863b72153b35121303210))).map Grid.toRows)
private def box19942_5_gram8_run0 : Option (Grid 12) := box19942_5_gram8_run0Rows.map Grid.ofRows
private theorem box19942_5_gram8_run0_eq : (box19942_5_gram0_right.bind (run row19942Orientation.signs 20 0x1053536265325021213063203210215353626052653250212130321063b863b72153b35121303210)) = box19942_5_gram8_run0 := by decide +kernel

private theorem box19942_5_gram8_run : box19942_5_gram0_right.bind (run row19942Orientation.signs 20 0x1053536265325021213063203210215353626052653250212130321063b863b72153b35121303210) = box19942_5_gram8_run0 :=
  box19942_5_gram8_run0_eq

def box19942_5_gram8 : Tree 12 := .close 20 0x1053536265325021213063203210215353626052653250212130321063b863b72153b35121303210
private theorem box19942_5_gram8_checked : box19942_5_gram8.checkToFrom row19942Orientation.signs (fun _ => false) box19942_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box19942_5_gram8_run (by decide +kernel)

def box19942_5_gram0 : Tree 12 := .split 13 0x215321303210b265215365b221303210b3a86375215321303210 1 11 (112494026408898) box19942_5_gram1 box19942_5_gram8
private theorem box19942_5_gram0_checked : box19942_5_gram0.checkToFrom row19942Orientation.signs (fun _ => false) box19942_5_start = true :=
  Tree.checkToFrom_split_eq box19942_5_gram0_run box19942_5_gram0_left_eq box19942_5_gram0_right_eq box19942_5_gram1_checked box19942_5_gram8_checked

def box19942_5 : CoherenceTree 12 := .box box19942_5_gram0

theorem box19942_5_checked : box19942_5.withAngles row19942Pattern row19942Orientation.signs row19942Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19942Pattern) (s := row19942Orientation.signs) (cuts := row19942Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box19942_5_gram0)
    box19942_5_start_eq box19942_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
