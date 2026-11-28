module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25296 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25296_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25296Pattern row25296Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box25296_14_start : Option (Grid 12) := box25296_14_startRows.map Grid.ofRows
private theorem box25296_14_start_eq : (some (angleStart row25296Pattern row25296Cuts (209329421742506, 209698857649439))) = box25296_14_start := by decide +kernel

private def box25296_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_14_start.bind (run row25296Orientation.signs 12 0xb184748381433271754182b7b27484935493904376427531))).map Grid.toRows)
private def box25296_14_gram0_run0 : Option (Grid 12) := box25296_14_gram0_run0Rows.map Grid.ofRows
private theorem box25296_14_gram0_run0_eq : (box25296_14_start.bind (run row25296Orientation.signs 12 0xb184748381433271754182b7b27484935493904376427531)) = box25296_14_gram0_run0 := by decide +kernel

private theorem box25296_14_gram0_run : box25296_14_start.bind (run row25296Orientation.signs 12 0xb184748381433271754182b7b27484935493904376427531) = box25296_14_gram0_run0 :=
  box25296_14_gram0_run0_eq

private def box25296_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_14_gram0_run0 0 0 3 11 (119787614801520) false).map Grid.toRows)
private def box25296_14_gram0_left : Option (Grid 12) := box25296_14_gram0_leftRows.map Grid.ofRows
private theorem box25296_14_gram0_left_eq : splitChild? row25296Orientation.signs box25296_14_gram0_run0 0 0 3 11 (119787614801520) false = box25296_14_gram0_left := by decide +kernel

private def box25296_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_14_gram0_run0 0 0 3 11 (119787614801520) true).map Grid.toRows)
private def box25296_14_gram0_right : Option (Grid 12) := box25296_14_gram0_rightRows.map Grid.ofRows
private theorem box25296_14_gram0_right_eq : splitChild? row25296Orientation.signs box25296_14_gram0_run0 0 0 3 11 (119787614801520) true = box25296_14_gram0_right := by decide +kernel

private def box25296_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_14_gram0_left.bind (run row25296Orientation.signs 18 0x762121303210827132712130321032712130321032712130321032712130321032712130))).map Grid.toRows)
private def box25296_14_gram1_run0 : Option (Grid 12) := box25296_14_gram1_run0Rows.map Grid.ofRows
private theorem box25296_14_gram1_run0_eq : (box25296_14_gram0_left.bind (run row25296Orientation.signs 18 0x762121303210827132712130321032712130321032712130321032712130321032712130)) = box25296_14_gram1_run0 := by decide +kernel

private theorem box25296_14_gram1_run : box25296_14_gram0_left.bind (run row25296Orientation.signs 18 0x762121303210827132712130321032712130321032712130321032712130321032712130) = box25296_14_gram1_run0 :=
  box25296_14_gram1_run0_eq

private def box25296_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_14_gram1_run0 0 0 4 11 (-76186248755477) false).map Grid.toRows)
private def box25296_14_gram1_left : Option (Grid 12) := box25296_14_gram1_leftRows.map Grid.ofRows
private theorem box25296_14_gram1_left_eq : splitChild? row25296Orientation.signs box25296_14_gram1_run0 0 0 4 11 (-76186248755477) false = box25296_14_gram1_left := by decide +kernel

private def box25296_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_14_gram1_run0 0 0 4 11 (-76186248755477) true).map Grid.toRows)
private def box25296_14_gram1_right : Option (Grid 12) := box25296_14_gram1_rightRows.map Grid.ofRows
private theorem box25296_14_gram1_right_eq : splitChild? row25296Orientation.signs box25296_14_gram1_run0 0 0 4 11 (-76186248755477) true = box25296_14_gram1_right := by decide +kernel

private def box25296_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_14_gram1_left.bind (run row25296Orientation.signs 1 0xb084))).map Grid.toRows)
private def box25296_14_gram2_run0 : Option (Grid 12) := box25296_14_gram2_run0Rows.map Grid.ofRows
private theorem box25296_14_gram2_run0_eq : (box25296_14_gram1_left.bind (run row25296Orientation.signs 1 0xb084)) = box25296_14_gram2_run0 := by decide +kernel

private theorem box25296_14_gram2_run : box25296_14_gram1_left.bind (run row25296Orientation.signs 1 0xb084) = box25296_14_gram2_run0 :=
  box25296_14_gram2_run0_eq

def box25296_14_gram2 : Tree 12 := .close 1 0xb084
private theorem box25296_14_gram2_checked : box25296_14_gram2.checkToFrom row25296Orientation.signs (fun _ => false) box25296_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box25296_14_gram2_run (by decide +kernel)

private def box25296_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_14_gram1_right.bind (run row25296Orientation.signs 6 0xb041b174b176b194b674b074))).map Grid.toRows)
private def box25296_14_gram3_run0 : Option (Grid 12) := box25296_14_gram3_run0Rows.map Grid.ofRows
private theorem box25296_14_gram3_run0_eq : (box25296_14_gram1_right.bind (run row25296Orientation.signs 6 0xb041b174b176b194b674b074)) = box25296_14_gram3_run0 := by decide +kernel

private theorem box25296_14_gram3_run : box25296_14_gram1_right.bind (run row25296Orientation.signs 6 0xb041b174b176b194b674b074) = box25296_14_gram3_run0 :=
  box25296_14_gram3_run0_eq

private def box25296_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_14_gram3_run0 0 0 3 11 (74831993377561) false).map Grid.toRows)
private def box25296_14_gram3_left : Option (Grid 12) := box25296_14_gram3_leftRows.map Grid.ofRows
private theorem box25296_14_gram3_left_eq : splitChild? row25296Orientation.signs box25296_14_gram3_run0 0 0 3 11 (74831993377561) false = box25296_14_gram3_left := by decide +kernel

private def box25296_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_14_gram3_run0 0 0 3 11 (74831993377561) true).map Grid.toRows)
private def box25296_14_gram3_right : Option (Grid 12) := box25296_14_gram3_rightRows.map Grid.ofRows
private theorem box25296_14_gram3_right_eq : splitChild? row25296Orientation.signs box25296_14_gram3_run0 0 0 3 11 (74831993377561) true = box25296_14_gram3_right := by decide +kernel

private def box25296_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_14_gram3_left.bind (run row25296Orientation.signs 12 0x95b3b593b541b540547650937621218082b787b3b083b273))).map Grid.toRows)
private def box25296_14_gram4_run0 : Option (Grid 12) := box25296_14_gram4_run0Rows.map Grid.ofRows
private theorem box25296_14_gram4_run0_eq : (box25296_14_gram3_left.bind (run row25296Orientation.signs 12 0x95b3b593b541b540547650937621218082b787b3b083b273)) = box25296_14_gram4_run0 := by decide +kernel

private theorem box25296_14_gram4_run : box25296_14_gram3_left.bind (run row25296Orientation.signs 12 0x95b3b593b541b540547650937621218082b787b3b083b273) = box25296_14_gram4_run0 :=
  box25296_14_gram4_run0_eq

def box25296_14_gram4 : Tree 12 := .close 12 0x95b3b593b541b540547650937621218082b787b3b083b273
private theorem box25296_14_gram4_checked : box25296_14_gram4.checkToFrom row25296Orientation.signs (fun _ => false) box25296_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box25296_14_gram4_run (by decide +kernel)

private def box25296_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_14_gram3_right.bind (run row25296Orientation.signs 7 0x547670437541748384b0b073b043))).map Grid.toRows)
private def box25296_14_gram5_run0 : Option (Grid 12) := box25296_14_gram5_run0Rows.map Grid.ofRows
private theorem box25296_14_gram5_run0_eq : (box25296_14_gram3_right.bind (run row25296Orientation.signs 7 0x547670437541748384b0b073b043)) = box25296_14_gram5_run0 := by decide +kernel

private theorem box25296_14_gram5_run : box25296_14_gram3_right.bind (run row25296Orientation.signs 7 0x547670437541748384b0b073b043) = box25296_14_gram5_run0 :=
  box25296_14_gram5_run0_eq

private def box25296_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_14_gram5_run0 0 0 4 11 (-53031310354540) false).map Grid.toRows)
private def box25296_14_gram5_left : Option (Grid 12) := box25296_14_gram5_leftRows.map Grid.ofRows
private theorem box25296_14_gram5_left_eq : splitChild? row25296Orientation.signs box25296_14_gram5_run0 0 0 4 11 (-53031310354540) false = box25296_14_gram5_left := by decide +kernel

private def box25296_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_14_gram5_run0 0 0 4 11 (-53031310354540) true).map Grid.toRows)
private def box25296_14_gram5_right : Option (Grid 12) := box25296_14_gram5_rightRows.map Grid.ofRows
private theorem box25296_14_gram5_right_eq : splitChild? row25296Orientation.signs box25296_14_gram5_run0 0 0 4 11 (-53031310354540) true = box25296_14_gram5_right := by decide +kernel

private def box25296_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_14_gram5_left.bind (run row25296Orientation.signs 4 0xb1949184b17484b0))).map Grid.toRows)
private def box25296_14_gram6_run0 : Option (Grid 12) := box25296_14_gram6_run0Rows.map Grid.ofRows
private theorem box25296_14_gram6_run0_eq : (box25296_14_gram5_left.bind (run row25296Orientation.signs 4 0xb1949184b17484b0)) = box25296_14_gram6_run0 := by decide +kernel

private theorem box25296_14_gram6_run : box25296_14_gram5_left.bind (run row25296Orientation.signs 4 0xb1949184b17484b0) = box25296_14_gram6_run0 :=
  box25296_14_gram6_run0_eq

def box25296_14_gram6 : Tree 12 := .close 4 0xb1949184b17484b0
private theorem box25296_14_gram6_checked : box25296_14_gram6.checkToFrom row25296Orientation.signs (fun _ => false) box25296_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box25296_14_gram6_run (by decide +kernel)

private def box25296_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_14_gram5_right.bind (run row25296Orientation.signs 24 0xb195b574b17474b154b1b47175b9b19597b49741b541b540b174b074509374835061904184b091b460b4b194b674b074))).map Grid.toRows)
private def box25296_14_gram7_run0 : Option (Grid 12) := box25296_14_gram7_run0Rows.map Grid.ofRows
private theorem box25296_14_gram7_run0_eq : (box25296_14_gram5_right.bind (run row25296Orientation.signs 24 0xb195b574b17474b154b1b47175b9b19597b49741b541b540b174b074509374835061904184b091b460b4b194b674b074)) = box25296_14_gram7_run0 := by decide +kernel

private theorem box25296_14_gram7_run : box25296_14_gram5_right.bind (run row25296Orientation.signs 24 0xb195b574b17474b154b1b47175b9b19597b49741b541b540b174b074509374835061904184b091b460b4b194b674b074) = box25296_14_gram7_run0 :=
  box25296_14_gram7_run0_eq

def box25296_14_gram7 : Tree 12 := .close 24 0xb195b574b17474b154b1b47175b9b19597b49741b541b540b174b074509374835061904184b091b460b4b194b674b074
private theorem box25296_14_gram7_checked : box25296_14_gram7.checkToFrom row25296Orientation.signs (fun _ => false) box25296_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box25296_14_gram7_run (by decide +kernel)

def box25296_14_gram5 : Tree 12 := .split 7 0x547670437541748384b0b073b043 4 11 (-53031310354540) box25296_14_gram6 box25296_14_gram7
private theorem box25296_14_gram5_checked : box25296_14_gram5.checkToFrom row25296Orientation.signs (fun _ => false) box25296_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box25296_14_gram5_run box25296_14_gram5_left_eq box25296_14_gram5_right_eq box25296_14_gram6_checked box25296_14_gram7_checked

def box25296_14_gram3 : Tree 12 := .split 6 0xb041b174b176b194b674b074 3 11 (74831993377561) box25296_14_gram4 box25296_14_gram5
private theorem box25296_14_gram3_checked : box25296_14_gram3.checkToFrom row25296Orientation.signs (fun _ => false) box25296_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box25296_14_gram3_run box25296_14_gram3_left_eq box25296_14_gram3_right_eq box25296_14_gram4_checked box25296_14_gram5_checked

def box25296_14_gram1 : Tree 12 := .split 18 0x762121303210827132712130321032712130321032712130321032712130321032712130 4 11 (-76186248755477) box25296_14_gram2 box25296_14_gram3
private theorem box25296_14_gram1_checked : box25296_14_gram1.checkToFrom row25296Orientation.signs (fun _ => false) box25296_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box25296_14_gram1_run box25296_14_gram1_left_eq box25296_14_gram1_right_eq box25296_14_gram2_checked box25296_14_gram3_checked

private def box25296_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_14_gram0_right.bind (run row25296Orientation.signs 4 0x40b7b483b073b043))).map Grid.toRows)
private def box25296_14_gram8_run0 : Option (Grid 12) := box25296_14_gram8_run0Rows.map Grid.ofRows
private theorem box25296_14_gram8_run0_eq : (box25296_14_gram0_right.bind (run row25296Orientation.signs 4 0x40b7b483b073b043)) = box25296_14_gram8_run0 := by decide +kernel

private theorem box25296_14_gram8_run : box25296_14_gram0_right.bind (run row25296Orientation.signs 4 0x40b7b483b073b043) = box25296_14_gram8_run0 :=
  box25296_14_gram8_run0_eq

def box25296_14_gram8 : Tree 12 := .close 4 0x40b7b483b073b043
private theorem box25296_14_gram8_checked : box25296_14_gram8.checkToFrom row25296Orientation.signs (fun _ => false) box25296_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box25296_14_gram8_run (by decide +kernel)

def box25296_14_gram0 : Tree 12 := .split 12 0xb184748381433271754182b7b27484935493904376427531 3 11 (119787614801520) box25296_14_gram1 box25296_14_gram8
private theorem box25296_14_gram0_checked : box25296_14_gram0.checkToFrom row25296Orientation.signs (fun _ => false) box25296_14_start = true :=
  Tree.checkToFrom_split_eq box25296_14_gram0_run box25296_14_gram0_left_eq box25296_14_gram0_right_eq box25296_14_gram1_checked box25296_14_gram8_checked

def box25296_14 : CoherenceTree 12 := .box box25296_14_gram0

theorem box25296_14_checked : box25296_14.withAngles row25296Pattern row25296Orientation.signs row25296Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25296Pattern) (s := row25296Orientation.signs) (cuts := row25296Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box25296_14_gram0)
    box25296_14_start_eq box25296_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
