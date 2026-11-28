module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25296 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25296_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25296Pattern row25296Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box25296_13_start : Option (Grid 12) := box25296_13_startRows.map Grid.ofRows
private theorem box25296_13_start_eq : (some (angleStart row25296Pattern row25296Cuts (208959985835573, 209329421742506))) = box25296_13_start := by decide +kernel

private def box25296_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_13_start.bind (run row25296Orientation.signs 14 0x3271754121303210b184849354935093904376423271546175312160))).map Grid.toRows)
private def box25296_13_gram0_run0 : Option (Grid 12) := box25296_13_gram0_run0Rows.map Grid.ofRows
private theorem box25296_13_gram0_run0_eq : (box25296_13_start.bind (run row25296Orientation.signs 14 0x3271754121303210b184849354935093904376423271546175312160)) = box25296_13_gram0_run0 := by decide +kernel

private theorem box25296_13_gram0_run : box25296_13_start.bind (run row25296Orientation.signs 14 0x3271754121303210b184849354935093904376423271546175312160) = box25296_13_gram0_run0 :=
  box25296_13_gram0_run0_eq

private def box25296_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_13_gram0_run0 0 0 3 11 (119053892000608) false).map Grid.toRows)
private def box25296_13_gram0_left : Option (Grid 12) := box25296_13_gram0_leftRows.map Grid.ofRows
private theorem box25296_13_gram0_left_eq : splitChild? row25296Orientation.signs box25296_13_gram0_run0 0 0 3 11 (119053892000608) false = box25296_13_gram0_left := by decide +kernel

private def box25296_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_13_gram0_run0 0 0 3 11 (119053892000608) true).map Grid.toRows)
private def box25296_13_gram0_right : Option (Grid 12) := box25296_13_gram0_rightRows.map Grid.ofRows
private theorem box25296_13_gram0_right_eq : splitChild? row25296Orientation.signs box25296_13_gram0_run0 0 0 3 11 (119053892000608) true = box25296_13_gram0_right := by decide +kernel

private def box25296_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_13_gram0_left.bind (run row25296Orientation.signs 21 0x504176212130321054763271213032103271762121303210327121303210327121303210327121303210))).map Grid.toRows)
private def box25296_13_gram1_run0 : Option (Grid 12) := box25296_13_gram1_run0Rows.map Grid.ofRows
private theorem box25296_13_gram1_run0_eq : (box25296_13_gram0_left.bind (run row25296Orientation.signs 21 0x504176212130321054763271213032103271762121303210327121303210327121303210327121303210)) = box25296_13_gram1_run0 := by decide +kernel

private theorem box25296_13_gram1_run : box25296_13_gram0_left.bind (run row25296Orientation.signs 21 0x504176212130321054763271213032103271762121303210327121303210327121303210327121303210) = box25296_13_gram1_run0 :=
  box25296_13_gram1_run0_eq

private def box25296_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_13_gram1_run0 0 0 4 11 (-76037576450798) false).map Grid.toRows)
private def box25296_13_gram1_left : Option (Grid 12) := box25296_13_gram1_leftRows.map Grid.ofRows
private theorem box25296_13_gram1_left_eq : splitChild? row25296Orientation.signs box25296_13_gram1_run0 0 0 4 11 (-76037576450798) false = box25296_13_gram1_left := by decide +kernel

private def box25296_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_13_gram1_run0 0 0 4 11 (-76037576450798) true).map Grid.toRows)
private def box25296_13_gram1_right : Option (Grid 12) := box25296_13_gram1_rightRows.map Grid.ofRows
private theorem box25296_13_gram1_right_eq : splitChild? row25296Orientation.signs box25296_13_gram1_run0 0 0 4 11 (-76037576450798) true = box25296_13_gram1_right := by decide +kernel

private def box25296_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_13_gram1_left.bind (run row25296Orientation.signs 1 0xb084))).map Grid.toRows)
private def box25296_13_gram2_run0 : Option (Grid 12) := box25296_13_gram2_run0Rows.map Grid.ofRows
private theorem box25296_13_gram2_run0_eq : (box25296_13_gram1_left.bind (run row25296Orientation.signs 1 0xb084)) = box25296_13_gram2_run0 := by decide +kernel

private theorem box25296_13_gram2_run : box25296_13_gram1_left.bind (run row25296Orientation.signs 1 0xb084) = box25296_13_gram2_run0 :=
  box25296_13_gram2_run0_eq

def box25296_13_gram2 : Tree 12 := .close 1 0xb084
private theorem box25296_13_gram2_checked : box25296_13_gram2.checkToFrom row25296Orientation.signs (fun _ => false) box25296_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box25296_13_gram2_run (by decide +kernel)

private def box25296_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_13_gram1_right.bind (run row25296Orientation.signs 2 0xb176b674))).map Grid.toRows)
private def box25296_13_gram3_run0 : Option (Grid 12) := box25296_13_gram3_run0Rows.map Grid.ofRows
private theorem box25296_13_gram3_run0_eq : (box25296_13_gram1_right.bind (run row25296Orientation.signs 2 0xb176b674)) = box25296_13_gram3_run0 := by decide +kernel

private theorem box25296_13_gram3_run : box25296_13_gram1_right.bind (run row25296Orientation.signs 2 0xb176b674) = box25296_13_gram3_run0 :=
  box25296_13_gram3_run0_eq

private def box25296_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_13_gram3_run0 0 0 3 11 (73916127129659) false).map Grid.toRows)
private def box25296_13_gram3_left : Option (Grid 12) := box25296_13_gram3_leftRows.map Grid.ofRows
private theorem box25296_13_gram3_left_eq : splitChild? row25296Orientation.signs box25296_13_gram3_run0 0 0 3 11 (73916127129659) false = box25296_13_gram3_left := by decide +kernel

private def box25296_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_13_gram3_run0 0 0 3 11 (73916127129659) true).map Grid.toRows)
private def box25296_13_gram3_right : Option (Grid 12) := box25296_13_gram3_rightRows.map Grid.ofRows
private theorem box25296_13_gram3_right_eq : splitChild? row25296Orientation.signs box25296_13_gram3_run0 0 0 3 11 (73916127129659) true = box25296_13_gram3_right := by decide +kernel

private def box25296_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_13_gram3_left.bind (run row25296Orientation.signs 10 0x95b3b593b541b195b543b54091b4b083b143b043))).map Grid.toRows)
private def box25296_13_gram4_run0 : Option (Grid 12) := box25296_13_gram4_run0Rows.map Grid.ofRows
private theorem box25296_13_gram4_run0_eq : (box25296_13_gram3_left.bind (run row25296Orientation.signs 10 0x95b3b593b541b195b543b54091b4b083b143b043)) = box25296_13_gram4_run0 := by decide +kernel

private theorem box25296_13_gram4_run : box25296_13_gram3_left.bind (run row25296Orientation.signs 10 0x95b3b593b541b195b543b54091b4b083b143b043) = box25296_13_gram4_run0 :=
  box25296_13_gram4_run0_eq

def box25296_13_gram4 : Tree 12 := .close 10 0x95b3b593b541b195b543b54091b4b083b143b043
private theorem box25296_13_gram4_checked : box25296_13_gram4.checkToFrom row25296Orientation.signs (fun _ => false) box25296_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box25296_13_gram4_run (by decide +kernel)

private def box25296_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_13_gram3_right.bind (run row25296Orientation.signs 4 0x748384b0b073b043))).map Grid.toRows)
private def box25296_13_gram5_run0 : Option (Grid 12) := box25296_13_gram5_run0Rows.map Grid.ofRows
private theorem box25296_13_gram5_run0_eq : (box25296_13_gram3_right.bind (run row25296Orientation.signs 4 0x748384b0b073b043)) = box25296_13_gram5_run0 := by decide +kernel

private theorem box25296_13_gram5_run : box25296_13_gram3_right.bind (run row25296Orientation.signs 4 0x748384b0b073b043) = box25296_13_gram5_run0 :=
  box25296_13_gram5_run0_eq

private def box25296_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_13_gram5_run0 0 0 4 11 (-52407969354754) false).map Grid.toRows)
private def box25296_13_gram5_left : Option (Grid 12) := box25296_13_gram5_leftRows.map Grid.ofRows
private theorem box25296_13_gram5_left_eq : splitChild? row25296Orientation.signs box25296_13_gram5_run0 0 0 4 11 (-52407969354754) false = box25296_13_gram5_left := by decide +kernel

private def box25296_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_13_gram5_run0 0 0 4 11 (-52407969354754) true).map Grid.toRows)
private def box25296_13_gram5_right : Option (Grid 12) := box25296_13_gram5_rightRows.map Grid.ofRows
private theorem box25296_13_gram5_right_eq : splitChild? row25296Orientation.signs box25296_13_gram5_run0 0 0 4 11 (-52407969354754) true = box25296_13_gram5_right := by decide +kernel

private def box25296_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_13_gram5_left.bind (run row25296Orientation.signs 4 0xb1949184b17484b0))).map Grid.toRows)
private def box25296_13_gram6_run0 : Option (Grid 12) := box25296_13_gram6_run0Rows.map Grid.ofRows
private theorem box25296_13_gram6_run0_eq : (box25296_13_gram5_left.bind (run row25296Orientation.signs 4 0xb1949184b17484b0)) = box25296_13_gram6_run0 := by decide +kernel

private theorem box25296_13_gram6_run : box25296_13_gram5_left.bind (run row25296Orientation.signs 4 0xb1949184b17484b0) = box25296_13_gram6_run0 :=
  box25296_13_gram6_run0_eq

def box25296_13_gram6 : Tree 12 := .close 4 0xb1949184b17484b0
private theorem box25296_13_gram6_checked : box25296_13_gram6.checkToFrom row25296Orientation.signs (fun _ => false) box25296_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box25296_13_gram6_run (by decide +kernel)

private def box25296_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_13_gram5_right.bind (run row25296Orientation.signs 23 0xb195b574b17474b154b1b47175b9b195b541b540b0745093748350619741904184b091b460b4b194b674b174b074))).map Grid.toRows)
private def box25296_13_gram7_run0 : Option (Grid 12) := box25296_13_gram7_run0Rows.map Grid.ofRows
private theorem box25296_13_gram7_run0_eq : (box25296_13_gram5_right.bind (run row25296Orientation.signs 23 0xb195b574b17474b154b1b47175b9b195b541b540b0745093748350619741904184b091b460b4b194b674b174b074)) = box25296_13_gram7_run0 := by decide +kernel

private theorem box25296_13_gram7_run : box25296_13_gram5_right.bind (run row25296Orientation.signs 23 0xb195b574b17474b154b1b47175b9b195b541b540b0745093748350619741904184b091b460b4b194b674b174b074) = box25296_13_gram7_run0 :=
  box25296_13_gram7_run0_eq

def box25296_13_gram7 : Tree 12 := .close 23 0xb195b574b17474b154b1b47175b9b195b541b540b0745093748350619741904184b091b460b4b194b674b174b074
private theorem box25296_13_gram7_checked : box25296_13_gram7.checkToFrom row25296Orientation.signs (fun _ => false) box25296_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box25296_13_gram7_run (by decide +kernel)

def box25296_13_gram5 : Tree 12 := .split 4 0x748384b0b073b043 4 11 (-52407969354754) box25296_13_gram6 box25296_13_gram7
private theorem box25296_13_gram5_checked : box25296_13_gram5.checkToFrom row25296Orientation.signs (fun _ => false) box25296_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box25296_13_gram5_run box25296_13_gram5_left_eq box25296_13_gram5_right_eq box25296_13_gram6_checked box25296_13_gram7_checked

def box25296_13_gram3 : Tree 12 := .split 2 0xb176b674 3 11 (73916127129659) box25296_13_gram4 box25296_13_gram5
private theorem box25296_13_gram3_checked : box25296_13_gram3.checkToFrom row25296Orientation.signs (fun _ => false) box25296_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box25296_13_gram3_run box25296_13_gram3_left_eq box25296_13_gram3_right_eq box25296_13_gram4_checked box25296_13_gram5_checked

def box25296_13_gram1 : Tree 12 := .split 21 0x504176212130321054763271213032103271762121303210327121303210327121303210327121303210 4 11 (-76037576450798) box25296_13_gram2 box25296_13_gram3
private theorem box25296_13_gram1_checked : box25296_13_gram1.checkToFrom row25296Orientation.signs (fun _ => false) box25296_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box25296_13_gram1_run box25296_13_gram1_left_eq box25296_13_gram1_right_eq box25296_13_gram2_checked box25296_13_gram3_checked

private def box25296_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_13_gram0_right.bind (run row25296Orientation.signs 4 0x40b7b483b073b043))).map Grid.toRows)
private def box25296_13_gram8_run0 : Option (Grid 12) := box25296_13_gram8_run0Rows.map Grid.ofRows
private theorem box25296_13_gram8_run0_eq : (box25296_13_gram0_right.bind (run row25296Orientation.signs 4 0x40b7b483b073b043)) = box25296_13_gram8_run0 := by decide +kernel

private theorem box25296_13_gram8_run : box25296_13_gram0_right.bind (run row25296Orientation.signs 4 0x40b7b483b073b043) = box25296_13_gram8_run0 :=
  box25296_13_gram8_run0_eq

def box25296_13_gram8 : Tree 12 := .close 4 0x40b7b483b073b043
private theorem box25296_13_gram8_checked : box25296_13_gram8.checkToFrom row25296Orientation.signs (fun _ => false) box25296_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box25296_13_gram8_run (by decide +kernel)

def box25296_13_gram0 : Tree 12 := .split 14 0x3271754121303210b184849354935093904376423271546175312160 3 11 (119053892000608) box25296_13_gram1 box25296_13_gram8
private theorem box25296_13_gram0_checked : box25296_13_gram0.checkToFrom row25296Orientation.signs (fun _ => false) box25296_13_start = true :=
  Tree.checkToFrom_split_eq box25296_13_gram0_run box25296_13_gram0_left_eq box25296_13_gram0_right_eq box25296_13_gram1_checked box25296_13_gram8_checked

def box25296_13 : CoherenceTree 12 := .box box25296_13_gram0

theorem box25296_13_checked : box25296_13.withAngles row25296Pattern row25296Orientation.signs row25296Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25296Pattern) (s := row25296Orientation.signs) (cuts := row25296Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box25296_13_gram0)
    box25296_13_start_eq box25296_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
