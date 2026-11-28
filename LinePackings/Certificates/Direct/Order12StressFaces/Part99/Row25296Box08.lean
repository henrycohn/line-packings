module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25296 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25296_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25296Pattern row25296Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box25296_8_start : Option (Grid 12) := box25296_8_startRows.map Grid.ofRows
private theorem box25296_8_start_eq : (some (angleStart row25296Pattern row25296Cuts (207112806300908, 207482242207841))) = box25296_8_start := by decide +kernel

private def box25296_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_8_start.bind (run row25296Orientation.signs 9 0x3271b1848493549350939043637175312160))).map Grid.toRows)
private def box25296_8_gram0_run0 : Option (Grid 12) := box25296_8_gram0_run0Rows.map Grid.ofRows
private theorem box25296_8_gram0_run0_eq : (box25296_8_start.bind (run row25296Orientation.signs 9 0x3271b1848493549350939043637175312160)) = box25296_8_gram0_run0 := by decide +kernel

private theorem box25296_8_gram0_run : box25296_8_start.bind (run row25296Orientation.signs 9 0x3271b1848493549350939043637175312160) = box25296_8_gram0_run0 :=
  box25296_8_gram0_run0_eq

private def box25296_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_8_gram0_run0 0 0 3 11 (115399824534877) false).map Grid.toRows)
private def box25296_8_gram0_left : Option (Grid 12) := box25296_8_gram0_leftRows.map Grid.ofRows
private theorem box25296_8_gram0_left_eq : splitChild? row25296Orientation.signs box25296_8_gram0_run0 0 0 3 11 (115399824534877) false = box25296_8_gram0_left := by decide +kernel

private def box25296_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_8_gram0_run0 0 0 3 11 (115399824534877) true).map Grid.toRows)
private def box25296_8_gram0_right : Option (Grid 12) := box25296_8_gram0_rightRows.map Grid.ofRows
private theorem box25296_8_gram0_right_eq : splitChild? row25296Orientation.signs box25296_8_gram0_run0 0 0 3 11 (115399824534877) true = box25296_8_gram0_right := by decide +kernel

private def box25296_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_8_gram0_left.bind (run row25296Orientation.signs 15 0x762121303210327121303210327121303210327121303210327121303210))).map Grid.toRows)
private def box25296_8_gram1_run0 : Option (Grid 12) := box25296_8_gram1_run0Rows.map Grid.ofRows
private theorem box25296_8_gram1_run0_eq : (box25296_8_gram0_left.bind (run row25296Orientation.signs 15 0x762121303210327121303210327121303210327121303210327121303210)) = box25296_8_gram1_run0 := by decide +kernel

private theorem box25296_8_gram1_run : box25296_8_gram0_left.bind (run row25296Orientation.signs 15 0x762121303210327121303210327121303210327121303210327121303210) = box25296_8_gram1_run0 :=
  box25296_8_gram1_run0_eq

private def box25296_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_8_gram1_run0 0 0 4 11 (-75097498547077) false).map Grid.toRows)
private def box25296_8_gram1_left : Option (Grid 12) := box25296_8_gram1_leftRows.map Grid.ofRows
private theorem box25296_8_gram1_left_eq : splitChild? row25296Orientation.signs box25296_8_gram1_run0 0 0 4 11 (-75097498547077) false = box25296_8_gram1_left := by decide +kernel

private def box25296_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_8_gram1_run0 0 0 4 11 (-75097498547077) true).map Grid.toRows)
private def box25296_8_gram1_right : Option (Grid 12) := box25296_8_gram1_rightRows.map Grid.ofRows
private theorem box25296_8_gram1_right_eq : splitChild? row25296Orientation.signs box25296_8_gram1_run0 0 0 4 11 (-75097498547077) true = box25296_8_gram1_right := by decide +kernel

private def box25296_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_8_gram1_left.bind (run row25296Orientation.signs 1 0xb084))).map Grid.toRows)
private def box25296_8_gram2_run0 : Option (Grid 12) := box25296_8_gram2_run0Rows.map Grid.ofRows
private theorem box25296_8_gram2_run0_eq : (box25296_8_gram1_left.bind (run row25296Orientation.signs 1 0xb084)) = box25296_8_gram2_run0 := by decide +kernel

private theorem box25296_8_gram2_run : box25296_8_gram1_left.bind (run row25296Orientation.signs 1 0xb084) = box25296_8_gram2_run0 :=
  box25296_8_gram2_run0_eq

def box25296_8_gram2 : Tree 12 := .close 1 0xb084
private theorem box25296_8_gram2_checked : box25296_8_gram2.checkToFrom row25296Orientation.signs (fun _ => false) box25296_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box25296_8_gram2_run (by decide +kernel)

private def box25296_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_8_gram1_right.bind (run row25296Orientation.signs 1 0xb674))).map Grid.toRows)
private def box25296_8_gram3_run0 : Option (Grid 12) := box25296_8_gram3_run0Rows.map Grid.ofRows
private theorem box25296_8_gram3_run0_eq : (box25296_8_gram1_right.bind (run row25296Orientation.signs 1 0xb674)) = box25296_8_gram3_run0 := by decide +kernel

private theorem box25296_8_gram3_run : box25296_8_gram1_right.bind (run row25296Orientation.signs 1 0xb674) = box25296_8_gram3_run0 :=
  box25296_8_gram3_run0_eq

private def box25296_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_8_gram3_run0 0 0 3 11 (69358615698395) false).map Grid.toRows)
private def box25296_8_gram3_left : Option (Grid 12) := box25296_8_gram3_leftRows.map Grid.ofRows
private theorem box25296_8_gram3_left_eq : splitChild? row25296Orientation.signs box25296_8_gram3_run0 0 0 3 11 (69358615698395) false = box25296_8_gram3_left := by decide +kernel

private def box25296_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_8_gram3_run0 0 0 3 11 (69358615698395) true).map Grid.toRows)
private def box25296_8_gram3_right : Option (Grid 12) := box25296_8_gram3_rightRows.map Grid.ofRows
private theorem box25296_8_gram3_right_eq : splitChild? row25296Orientation.signs box25296_8_gram3_run0 0 0 3 11 (69358615698395) true = box25296_8_gram3_right := by decide +kernel

private def box25296_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_8_gram3_left.bind (run row25296Orientation.signs 4 0x605465b354b3b593))).map Grid.toRows)
private def box25296_8_gram4_run0 : Option (Grid 12) := box25296_8_gram4_run0Rows.map Grid.ofRows
private theorem box25296_8_gram4_run0_eq : (box25296_8_gram3_left.bind (run row25296Orientation.signs 4 0x605465b354b3b593)) = box25296_8_gram4_run0 := by decide +kernel

private theorem box25296_8_gram4_run : box25296_8_gram3_left.bind (run row25296Orientation.signs 4 0x605465b354b3b593) = box25296_8_gram4_run0 :=
  box25296_8_gram4_run0_eq

def box25296_8_gram4 : Tree 12 := .close 4 0x605465b354b3b593
private theorem box25296_8_gram4_checked : box25296_8_gram4.checkToFrom row25296Orientation.signs (fun _ => false) box25296_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box25296_8_gram4_run (by decide +kernel)

private def box25296_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_8_gram3_right.bind (run row25296Orientation.signs 7 0x5476754191b4b140b130b073b043))).map Grid.toRows)
private def box25296_8_gram5_run0 : Option (Grid 12) := box25296_8_gram5_run0Rows.map Grid.ofRows
private theorem box25296_8_gram5_run0_eq : (box25296_8_gram3_right.bind (run row25296Orientation.signs 7 0x5476754191b4b140b130b073b043)) = box25296_8_gram5_run0 := by decide +kernel

private theorem box25296_8_gram5_run : box25296_8_gram3_right.bind (run row25296Orientation.signs 7 0x5476754191b4b140b130b073b043) = box25296_8_gram5_run0 :=
  box25296_8_gram5_run0_eq

private def box25296_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_8_gram5_run0 0 0 4 11 (-49207452704496) false).map Grid.toRows)
private def box25296_8_gram5_left : Option (Grid 12) := box25296_8_gram5_leftRows.map Grid.ofRows
private theorem box25296_8_gram5_left_eq : splitChild? row25296Orientation.signs box25296_8_gram5_run0 0 0 4 11 (-49207452704496) false = box25296_8_gram5_left := by decide +kernel

private def box25296_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_8_gram5_run0 0 0 4 11 (-49207452704496) true).map Grid.toRows)
private def box25296_8_gram5_right : Option (Grid 12) := box25296_8_gram5_rightRows.map Grid.ofRows
private theorem box25296_8_gram5_right_eq : splitChild? row25296Orientation.signs box25296_8_gram5_run0 0 0 4 11 (-49207452704496) true = box25296_8_gram5_right := by decide +kernel

private def box25296_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_8_gram5_left.bind (run row25296Orientation.signs 2 0xb194b174))).map Grid.toRows)
private def box25296_8_gram6_run0 : Option (Grid 12) := box25296_8_gram6_run0Rows.map Grid.ofRows
private theorem box25296_8_gram6_run0_eq : (box25296_8_gram5_left.bind (run row25296Orientation.signs 2 0xb194b174)) = box25296_8_gram6_run0 := by decide +kernel

private theorem box25296_8_gram6_run : box25296_8_gram5_left.bind (run row25296Orientation.signs 2 0xb194b174) = box25296_8_gram6_run0 :=
  box25296_8_gram6_run0_eq

def box25296_8_gram6 : Tree 12 := .close 2 0xb194b174
private theorem box25296_8_gram6_checked : box25296_8_gram6.checkToFrom row25296Orientation.signs (fun _ => false) box25296_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box25296_8_gram6_run (by decide +kernel)

private def box25296_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_8_gram5_right.bind (run row25296Orientation.signs 9 0xb741b19591b4b593b541b540b194b174b074))).map Grid.toRows)
private def box25296_8_gram7_run0 : Option (Grid 12) := box25296_8_gram7_run0Rows.map Grid.ofRows
private theorem box25296_8_gram7_run0_eq : (box25296_8_gram5_right.bind (run row25296Orientation.signs 9 0xb741b19591b4b593b541b540b194b174b074)) = box25296_8_gram7_run0 := by decide +kernel

private theorem box25296_8_gram7_run : box25296_8_gram5_right.bind (run row25296Orientation.signs 9 0xb741b19591b4b593b541b540b194b174b074) = box25296_8_gram7_run0 :=
  box25296_8_gram7_run0_eq

def box25296_8_gram7 : Tree 12 := .close 9 0xb741b19591b4b593b541b540b194b174b074
private theorem box25296_8_gram7_checked : box25296_8_gram7.checkToFrom row25296Orientation.signs (fun _ => false) box25296_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box25296_8_gram7_run (by decide +kernel)

def box25296_8_gram5 : Tree 12 := .split 7 0x5476754191b4b140b130b073b043 4 11 (-49207452704496) box25296_8_gram6 box25296_8_gram7
private theorem box25296_8_gram5_checked : box25296_8_gram5.checkToFrom row25296Orientation.signs (fun _ => false) box25296_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box25296_8_gram5_run box25296_8_gram5_left_eq box25296_8_gram5_right_eq box25296_8_gram6_checked box25296_8_gram7_checked

def box25296_8_gram3 : Tree 12 := .split 1 0xb674 3 11 (69358615698395) box25296_8_gram4 box25296_8_gram5
private theorem box25296_8_gram3_checked : box25296_8_gram3.checkToFrom row25296Orientation.signs (fun _ => false) box25296_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box25296_8_gram3_run box25296_8_gram3_left_eq box25296_8_gram3_right_eq box25296_8_gram4_checked box25296_8_gram5_checked

def box25296_8_gram1 : Tree 12 := .split 15 0x762121303210327121303210327121303210327121303210327121303210 4 11 (-75097498547077) box25296_8_gram2 box25296_8_gram3
private theorem box25296_8_gram1_checked : box25296_8_gram1.checkToFrom row25296Orientation.signs (fun _ => false) box25296_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box25296_8_gram1_run box25296_8_gram1_left_eq box25296_8_gram1_right_eq box25296_8_gram2_checked box25296_8_gram3_checked

private def box25296_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_8_gram0_right.bind (run row25296Orientation.signs 4 0x40b7b483b073b043))).map Grid.toRows)
private def box25296_8_gram8_run0 : Option (Grid 12) := box25296_8_gram8_run0Rows.map Grid.ofRows
private theorem box25296_8_gram8_run0_eq : (box25296_8_gram0_right.bind (run row25296Orientation.signs 4 0x40b7b483b073b043)) = box25296_8_gram8_run0 := by decide +kernel

private theorem box25296_8_gram8_run : box25296_8_gram0_right.bind (run row25296Orientation.signs 4 0x40b7b483b073b043) = box25296_8_gram8_run0 :=
  box25296_8_gram8_run0_eq

def box25296_8_gram8 : Tree 12 := .close 4 0x40b7b483b073b043
private theorem box25296_8_gram8_checked : box25296_8_gram8.checkToFrom row25296Orientation.signs (fun _ => false) box25296_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box25296_8_gram8_run (by decide +kernel)

def box25296_8_gram0 : Tree 12 := .split 9 0x3271b1848493549350939043637175312160 3 11 (115399824534877) box25296_8_gram1 box25296_8_gram8
private theorem box25296_8_gram0_checked : box25296_8_gram0.checkToFrom row25296Orientation.signs (fun _ => false) box25296_8_start = true :=
  Tree.checkToFrom_split_eq box25296_8_gram0_run box25296_8_gram0_left_eq box25296_8_gram0_right_eq box25296_8_gram1_checked box25296_8_gram8_checked

def box25296_8 : CoherenceTree 12 := .box box25296_8_gram0

theorem box25296_8_checked : box25296_8.withAngles row25296Pattern row25296Orientation.signs row25296Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25296Pattern) (s := row25296Orientation.signs) (cuts := row25296Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box25296_8_gram0)
    box25296_8_start_eq box25296_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
