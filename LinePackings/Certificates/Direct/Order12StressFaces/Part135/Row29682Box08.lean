module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29682 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29682_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29682Pattern row29682Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box29682_8_start : Option (Grid 12) := box29682_8_startRows.map Grid.ofRows
private theorem box29682_8_start_eq : (some (angleStart row29682Pattern row29682Cuts (207482242207841, 207851678114774))) = box29682_8_start := by decide +kernel

private def box29682_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_8_start.bind (run row29682Orientation.signs 6 0xa59695632130b7a9329795a3))).map Grid.toRows)
private def box29682_8_gram0_run0 : Option (Grid 12) := box29682_8_gram0_run0Rows.map Grid.ofRows
private theorem box29682_8_gram0_run0_eq : (box29682_8_start.bind (run row29682Orientation.signs 6 0xa59695632130b7a9329795a3)) = box29682_8_gram0_run0 := by decide +kernel

private theorem box29682_8_gram0_run : box29682_8_start.bind (run row29682Orientation.signs 6 0xa59695632130b7a9329795a3) = box29682_8_gram0_run0 :=
  box29682_8_gram0_run0_eq

private def box29682_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_8_gram0_run0 0 0 0 6 (105524475841438) false).map Grid.toRows)
private def box29682_8_gram0_left : Option (Grid 12) := box29682_8_gram0_leftRows.map Grid.ofRows
private theorem box29682_8_gram0_left_eq : splitChild? row29682Orientation.signs box29682_8_gram0_run0 0 0 0 6 (105524475841438) false = box29682_8_gram0_left := by decide +kernel

private def box29682_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_8_gram0_run0 0 0 0 6 (105524475841438) true).map Grid.toRows)
private def box29682_8_gram0_right : Option (Grid 12) := box29682_8_gram0_rightRows.map Grid.ofRows
private theorem box29682_8_gram0_right_eq : splitChild? row29682Orientation.signs box29682_8_gram0_run0 0 0 0 6 (105524475841438) true = box29682_8_gram0_right := by decide +kernel

private theorem box29682_8_gram1_run : box29682_8_gram0_left.bind (run row29682Orientation.signs 0 0x0) = box29682_8_gram0_left :=
  run_from_zero row29682Orientation.signs 0 box29682_8_gram0_left

private def box29682_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_8_gram0_left 0 0 0 6 (67061328120890) false).map Grid.toRows)
private def box29682_8_gram1_left : Option (Grid 12) := box29682_8_gram1_leftRows.map Grid.ofRows
private theorem box29682_8_gram1_left_eq : splitChild? row29682Orientation.signs box29682_8_gram0_left 0 0 0 6 (67061328120890) false = box29682_8_gram1_left := by decide +kernel

private def box29682_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_8_gram0_left 0 0 0 6 (67061328120890) true).map Grid.toRows)
private def box29682_8_gram1_right : Option (Grid 12) := box29682_8_gram1_rightRows.map Grid.ofRows
private theorem box29682_8_gram1_right_eq : splitChild? row29682Orientation.signs box29682_8_gram0_left 0 0 0 6 (67061328120890) true = box29682_8_gram1_right := by decide +kernel

private def box29682_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_8_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130))).map Grid.toRows)
private def box29682_8_gram2_run0 : Option (Grid 12) := box29682_8_gram2_run0Rows.map Grid.ofRows
private theorem box29682_8_gram2_run0_eq : (box29682_8_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130)) = box29682_8_gram2_run0 := by decide +kernel

private theorem box29682_8_gram2_run : box29682_8_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130) = box29682_8_gram2_run0 :=
  box29682_8_gram2_run0_eq

def box29682_8_gram2 : Tree 12 := .close 8 0x1082807280627062872176a021606130
private theorem box29682_8_gram2_checked : box29682_8_gram2.checkToFrom row29682Orientation.signs (fun _ => false) box29682_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box29682_8_gram2_run (by decide +kernel)

private def box29682_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_8_gram1_right.bind (run row29682Orientation.signs 22 0x92b8b2a7b784a2639872b7a0b4a0876032603210a276b0a550a4b09376a0a4702130321090a6a06321606130))).map Grid.toRows)
private def box29682_8_gram3_run0 : Option (Grid 12) := box29682_8_gram3_run0Rows.map Grid.ofRows
private theorem box29682_8_gram3_run0_eq : (box29682_8_gram1_right.bind (run row29682Orientation.signs 22 0x92b8b2a7b784a2639872b7a0b4a0876032603210a276b0a550a4b09376a0a4702130321090a6a06321606130)) = box29682_8_gram3_run0 := by decide +kernel

private theorem box29682_8_gram3_run : box29682_8_gram1_right.bind (run row29682Orientation.signs 22 0x92b8b2a7b784a2639872b7a0b4a0876032603210a276b0a550a4b09376a0a4702130321090a6a06321606130) = box29682_8_gram3_run0 :=
  box29682_8_gram3_run0_eq

def box29682_8_gram3 : Tree 12 := .close 22 0x92b8b2a7b784a2639872b7a0b4a0876032603210a276b0a550a4b09376a0a4702130321090a6a06321606130
private theorem box29682_8_gram3_checked : box29682_8_gram3.checkToFrom row29682Orientation.signs (fun _ => false) box29682_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box29682_8_gram3_run (by decide +kernel)

def box29682_8_gram1 : Tree 12 := .split 0 0x0 0 6 (67061328120890) box29682_8_gram2 box29682_8_gram3
private theorem box29682_8_gram1_checked : box29682_8_gram1.checkToFrom row29682Orientation.signs (fun _ => false) box29682_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box29682_8_gram1_run box29682_8_gram1_left_eq box29682_8_gram1_right_eq box29682_8_gram2_checked box29682_8_gram3_checked

private def box29682_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_8_gram0_right.bind (run row29682Orientation.signs 3 0xa19090635063))).map Grid.toRows)
private def box29682_8_gram4_run0 : Option (Grid 12) := box29682_8_gram4_run0Rows.map Grid.ofRows
private theorem box29682_8_gram4_run0_eq : (box29682_8_gram0_right.bind (run row29682Orientation.signs 3 0xa19090635063)) = box29682_8_gram4_run0 := by decide +kernel

private theorem box29682_8_gram4_run : box29682_8_gram0_right.bind (run row29682Orientation.signs 3 0xa19090635063) = box29682_8_gram4_run0 :=
  box29682_8_gram4_run0_eq

private def box29682_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_8_gram4_run0 0 0 0 6 (138607441352347) false).map Grid.toRows)
private def box29682_8_gram4_left : Option (Grid 12) := box29682_8_gram4_leftRows.map Grid.ofRows
private theorem box29682_8_gram4_left_eq : splitChild? row29682Orientation.signs box29682_8_gram4_run0 0 0 0 6 (138607441352347) false = box29682_8_gram4_left := by decide +kernel

private def box29682_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_8_gram4_run0 0 0 0 6 (138607441352347) true).map Grid.toRows)
private def box29682_8_gram4_right : Option (Grid 12) := box29682_8_gram4_rightRows.map Grid.ofRows
private theorem box29682_8_gram4_right_eq : splitChild? row29682Orientation.signs box29682_8_gram4_run0 0 0 0 6 (138607441352347) true = box29682_8_gram4_right := by decide +kernel

private theorem box29682_8_gram5_run : box29682_8_gram4_left.bind (run row29682Orientation.signs 0 0x0) = box29682_8_gram4_left :=
  run_from_zero row29682Orientation.signs 0 box29682_8_gram4_left

private def box29682_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_8_gram4_left 0 0 0 6 (122065958596892) false).map Grid.toRows)
private def box29682_8_gram5_left : Option (Grid 12) := box29682_8_gram5_leftRows.map Grid.ofRows
private theorem box29682_8_gram5_left_eq : splitChild? row29682Orientation.signs box29682_8_gram4_left 0 0 0 6 (122065958596892) false = box29682_8_gram5_left := by decide +kernel

private def box29682_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_8_gram4_left 0 0 0 6 (122065958596892) true).map Grid.toRows)
private def box29682_8_gram5_right : Option (Grid 12) := box29682_8_gram5_rightRows.map Grid.ofRows
private theorem box29682_8_gram5_right_eq : splitChild? row29682Orientation.signs box29682_8_gram4_left 0 0 0 6 (122065958596892) true = box29682_8_gram5_right := by decide +kernel

private def box29682_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_8_gram5_left.bind (run row29682Orientation.signs 20 0xb0a7b0a4b7848763839273624051b7a076a0b4a054a0a470b0a5a063a031b065a163836150616130))).map Grid.toRows)
private def box29682_8_gram6_run0 : Option (Grid 12) := box29682_8_gram6_run0Rows.map Grid.ofRows
private theorem box29682_8_gram6_run0_eq : (box29682_8_gram5_left.bind (run row29682Orientation.signs 20 0xb0a7b0a4b7848763839273624051b7a076a0b4a054a0a470b0a5a063a031b065a163836150616130)) = box29682_8_gram6_run0 := by decide +kernel

private theorem box29682_8_gram6_run : box29682_8_gram5_left.bind (run row29682Orientation.signs 20 0xb0a7b0a4b7848763839273624051b7a076a0b4a054a0a470b0a5a063a031b065a163836150616130) = box29682_8_gram6_run0 :=
  box29682_8_gram6_run0_eq

def box29682_8_gram6 : Tree 12 := .close 20 0xb0a7b0a4b7848763839273624051b7a076a0b4a054a0a470b0a5a063a031b065a163836150616130
private theorem box29682_8_gram6_checked : box29682_8_gram6.checkToFrom row29682Orientation.signs (fun _ => false) box29682_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box29682_8_gram6_run (by decide +kernel)

private def box29682_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_8_gram5_right.bind (run row29682Orientation.signs 25 0x92b8b297b78498728791b4a0b0a7b78481748721b4a0b7907190a470b0a5b06591a3a163906350637062982176a021606130))).map Grid.toRows)
private def box29682_8_gram7_run0 : Option (Grid 12) := box29682_8_gram7_run0Rows.map Grid.ofRows
private theorem box29682_8_gram7_run0_eq : (box29682_8_gram5_right.bind (run row29682Orientation.signs 25 0x92b8b297b78498728791b4a0b0a7b78481748721b4a0b7907190a470b0a5b06591a3a163906350637062982176a021606130)) = box29682_8_gram7_run0 := by decide +kernel

private theorem box29682_8_gram7_run : box29682_8_gram5_right.bind (run row29682Orientation.signs 25 0x92b8b297b78498728791b4a0b0a7b78481748721b4a0b7907190a470b0a5b06591a3a163906350637062982176a021606130) = box29682_8_gram7_run0 :=
  box29682_8_gram7_run0_eq

def box29682_8_gram7 : Tree 12 := .close 25 0x92b8b297b78498728791b4a0b0a7b78481748721b4a0b7907190a470b0a5b06591a3a163906350637062982176a021606130
private theorem box29682_8_gram7_checked : box29682_8_gram7.checkToFrom row29682Orientation.signs (fun _ => false) box29682_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box29682_8_gram7_run (by decide +kernel)

def box29682_8_gram5 : Tree 12 := .split 0 0x0 0 6 (122065958596892) box29682_8_gram6 box29682_8_gram7
private theorem box29682_8_gram5_checked : box29682_8_gram5.checkToFrom row29682Orientation.signs (fun _ => false) box29682_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box29682_8_gram5_run box29682_8_gram5_left_eq box29682_8_gram5_right_eq box29682_8_gram6_checked box29682_8_gram7_checked

private def box29682_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_8_gram4_right.bind (run row29682Orientation.signs 1 0x6130))).map Grid.toRows)
private def box29682_8_gram8_run0 : Option (Grid 12) := box29682_8_gram8_run0Rows.map Grid.ofRows
private theorem box29682_8_gram8_run0_eq : (box29682_8_gram4_right.bind (run row29682Orientation.signs 1 0x6130)) = box29682_8_gram8_run0 := by decide +kernel

private theorem box29682_8_gram8_run : box29682_8_gram4_right.bind (run row29682Orientation.signs 1 0x6130) = box29682_8_gram8_run0 :=
  box29682_8_gram8_run0_eq

def box29682_8_gram8 : Tree 12 := .close 1 0x6130
private theorem box29682_8_gram8_checked : box29682_8_gram8.checkToFrom row29682Orientation.signs (fun _ => false) box29682_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box29682_8_gram8_run (by decide +kernel)

def box29682_8_gram4 : Tree 12 := .split 3 0xa19090635063 0 6 (138607441352347) box29682_8_gram5 box29682_8_gram8
private theorem box29682_8_gram4_checked : box29682_8_gram4.checkToFrom row29682Orientation.signs (fun _ => false) box29682_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box29682_8_gram4_run box29682_8_gram4_left_eq box29682_8_gram4_right_eq box29682_8_gram5_checked box29682_8_gram8_checked

def box29682_8_gram0 : Tree 12 := .split 6 0xa59695632130b7a9329795a3 0 6 (105524475841438) box29682_8_gram1 box29682_8_gram4
private theorem box29682_8_gram0_checked : box29682_8_gram0.checkToFrom row29682Orientation.signs (fun _ => false) box29682_8_start = true :=
  Tree.checkToFrom_split_eq box29682_8_gram0_run box29682_8_gram0_left_eq box29682_8_gram0_right_eq box29682_8_gram1_checked box29682_8_gram4_checked

def box29682_8 : CoherenceTree 12 := .box box29682_8_gram0

theorem box29682_8_checked : box29682_8.withAngles row29682Pattern row29682Orientation.signs row29682Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29682Pattern) (s := row29682Orientation.signs) (cuts := row29682Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box29682_8_gram0)
    box29682_8_start_eq box29682_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
