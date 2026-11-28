module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25296 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25296_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25296Pattern row25296Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box25296_5_start : Option (Grid 12) := box25296_5_startRows.map Grid.ofRows
private theorem box25296_5_start_eq : (some (angleStart row25296Pattern row25296Cuts (206004498580110, 206373934487043))) = box25296_5_start := by decide +kernel

private def box25296_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_5_start.bind (run row25296Orientation.signs 8 0xb184549350939153b043904363717531))).map Grid.toRows)
private def box25296_5_gram0_run0 : Option (Grid 12) := box25296_5_gram0_run0Rows.map Grid.ofRows
private theorem box25296_5_gram0_run0_eq : (box25296_5_start.bind (run row25296Orientation.signs 8 0xb184549350939153b043904363717531)) = box25296_5_gram0_run0 := by decide +kernel

private theorem box25296_5_gram0_run : box25296_5_start.bind (run row25296Orientation.signs 8 0xb184549350939153b043904363717531) = box25296_5_gram0_run0 :=
  box25296_5_gram0_run0_eq

private def box25296_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_5_gram0_run0 0 0 3 11 (113219021286510) false).map Grid.toRows)
private def box25296_5_gram0_left : Option (Grid 12) := box25296_5_gram0_leftRows.map Grid.ofRows
private theorem box25296_5_gram0_left_eq : splitChild? row25296Orientation.signs box25296_5_gram0_run0 0 0 3 11 (113219021286510) false = box25296_5_gram0_left := by decide +kernel

private def box25296_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_5_gram0_run0 0 0 3 11 (113219021286510) true).map Grid.toRows)
private def box25296_5_gram0_right : Option (Grid 12) := box25296_5_gram0_rightRows.map Grid.ofRows
private theorem box25296_5_gram0_right_eq : splitChild? row25296Orientation.signs box25296_5_gram0_run0 0 0 3 11 (113219021286510) true = box25296_5_gram0_right := by decide +kernel

private def box25296_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_5_gram0_left.bind (run row25296Orientation.signs 14 0x7621213032103271213032103271b48021303210b083327121303210))).map Grid.toRows)
private def box25296_5_gram1_run0 : Option (Grid 12) := box25296_5_gram1_run0Rows.map Grid.ofRows
private theorem box25296_5_gram1_run0_eq : (box25296_5_gram0_left.bind (run row25296Orientation.signs 14 0x7621213032103271213032103271b48021303210b083327121303210)) = box25296_5_gram1_run0 := by decide +kernel

private theorem box25296_5_gram1_run : box25296_5_gram0_left.bind (run row25296Orientation.signs 14 0x7621213032103271213032103271b48021303210b083327121303210) = box25296_5_gram1_run0 :=
  box25296_5_gram1_run0_eq

private def box25296_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_5_gram1_run0 0 0 4 11 (-74384827475690) false).map Grid.toRows)
private def box25296_5_gram1_left : Option (Grid 12) := box25296_5_gram1_leftRows.map Grid.ofRows
private theorem box25296_5_gram1_left_eq : splitChild? row25296Orientation.signs box25296_5_gram1_run0 0 0 4 11 (-74384827475690) false = box25296_5_gram1_left := by decide +kernel

private def box25296_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_5_gram1_run0 0 0 4 11 (-74384827475690) true).map Grid.toRows)
private def box25296_5_gram1_right : Option (Grid 12) := box25296_5_gram1_rightRows.map Grid.ofRows
private theorem box25296_5_gram1_right_eq : splitChild? row25296Orientation.signs box25296_5_gram1_run0 0 0 4 11 (-74384827475690) true = box25296_5_gram1_right := by decide +kernel

private def box25296_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_5_gram1_left.bind (run row25296Orientation.signs 13 0x9741743171b881b7917697b487b496b4b194b6747483814384b0))).map Grid.toRows)
private def box25296_5_gram2_run0 : Option (Grid 12) := box25296_5_gram2_run0Rows.map Grid.ofRows
private theorem box25296_5_gram2_run0_eq : (box25296_5_gram1_left.bind (run row25296Orientation.signs 13 0x9741743171b881b7917697b487b496b4b194b6747483814384b0)) = box25296_5_gram2_run0 := by decide +kernel

private theorem box25296_5_gram2_run : box25296_5_gram1_left.bind (run row25296Orientation.signs 13 0x9741743171b881b7917697b487b496b4b194b6747483814384b0) = box25296_5_gram2_run0 :=
  box25296_5_gram2_run0_eq

def box25296_5_gram2 : Tree 12 := .close 13 0x9741743171b881b7917697b487b496b4b194b6747483814384b0
private theorem box25296_5_gram2_checked : box25296_5_gram2.checkToFrom row25296Orientation.signs (fun _ => false) box25296_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box25296_5_gram2_run (by decide +kernel)

private def box25296_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_5_gram1_right.bind (run row25296Orientation.signs 1 0xb674))).map Grid.toRows)
private def box25296_5_gram3_run0 : Option (Grid 12) := box25296_5_gram3_run0Rows.map Grid.ofRows
private theorem box25296_5_gram3_run0_eq : (box25296_5_gram1_right.bind (run row25296Orientation.signs 1 0xb674)) = box25296_5_gram3_run0 := by decide +kernel

private theorem box25296_5_gram3_run : box25296_5_gram1_right.bind (run row25296Orientation.signs 1 0xb674) = box25296_5_gram3_run0 :=
  box25296_5_gram3_run0_eq

private def box25296_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_5_gram3_run0 0 0 3 11 (66641564686244) false).map Grid.toRows)
private def box25296_5_gram3_left : Option (Grid 12) := box25296_5_gram3_leftRows.map Grid.ofRows
private theorem box25296_5_gram3_left_eq : splitChild? row25296Orientation.signs box25296_5_gram3_run0 0 0 3 11 (66641564686244) false = box25296_5_gram3_left := by decide +kernel

private def box25296_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_5_gram3_run0 0 0 3 11 (66641564686244) true).map Grid.toRows)
private def box25296_5_gram3_right : Option (Grid 12) := box25296_5_gram3_rightRows.map Grid.ofRows
private theorem box25296_5_gram3_right_eq : splitChild? row25296Orientation.signs box25296_5_gram3_run0 0 0 3 11 (66641564686244) true = box25296_5_gram3_right := by decide +kernel

private def box25296_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_5_gram3_left.bind (run row25296Orientation.signs 4 0x605465b354b3b593))).map Grid.toRows)
private def box25296_5_gram4_run0 : Option (Grid 12) := box25296_5_gram4_run0Rows.map Grid.ofRows
private theorem box25296_5_gram4_run0_eq : (box25296_5_gram3_left.bind (run row25296Orientation.signs 4 0x605465b354b3b593)) = box25296_5_gram4_run0 := by decide +kernel

private theorem box25296_5_gram4_run : box25296_5_gram3_left.bind (run row25296Orientation.signs 4 0x605465b354b3b593) = box25296_5_gram4_run0 :=
  box25296_5_gram4_run0_eq

def box25296_5_gram4 : Tree 12 := .close 4 0x605465b354b3b593
private theorem box25296_5_gram4_checked : box25296_5_gram4.checkToFrom row25296Orientation.signs (fun _ => false) box25296_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box25296_5_gram4_run (by decide +kernel)

private def box25296_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_5_gram3_right.bind (run row25296Orientation.signs 5 0x54767541b183b073b043))).map Grid.toRows)
private def box25296_5_gram5_run0 : Option (Grid 12) := box25296_5_gram5_run0Rows.map Grid.ofRows
private theorem box25296_5_gram5_run0_eq : (box25296_5_gram3_right.bind (run row25296Orientation.signs 5 0x54767541b183b073b043)) = box25296_5_gram5_run0 := by decide +kernel

private theorem box25296_5_gram5_run : box25296_5_gram3_right.bind (run row25296Orientation.signs 5 0x54767541b183b073b043) = box25296_5_gram5_run0 :=
  box25296_5_gram5_run0_eq

private def box25296_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_5_gram5_run0 0 0 4 11 (-47224467780834) false).map Grid.toRows)
private def box25296_5_gram5_left : Option (Grid 12) := box25296_5_gram5_leftRows.map Grid.ofRows
private theorem box25296_5_gram5_left_eq : splitChild? row25296Orientation.signs box25296_5_gram5_run0 0 0 4 11 (-47224467780834) false = box25296_5_gram5_left := by decide +kernel

private def box25296_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_5_gram5_run0 0 0 4 11 (-47224467780834) true).map Grid.toRows)
private def box25296_5_gram5_right : Option (Grid 12) := box25296_5_gram5_rightRows.map Grid.ofRows
private theorem box25296_5_gram5_right_eq : splitChild? row25296Orientation.signs box25296_5_gram5_run0 0 0 4 11 (-47224467780834) true = box25296_5_gram5_right := by decide +kernel

private def box25296_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_5_gram5_left.bind (run row25296Orientation.signs 5 0x71b4b194b184748384b0))).map Grid.toRows)
private def box25296_5_gram6_run0 : Option (Grid 12) := box25296_5_gram6_run0Rows.map Grid.ofRows
private theorem box25296_5_gram6_run0_eq : (box25296_5_gram5_left.bind (run row25296Orientation.signs 5 0x71b4b194b184748384b0)) = box25296_5_gram6_run0 := by decide +kernel

private theorem box25296_5_gram6_run : box25296_5_gram5_left.bind (run row25296Orientation.signs 5 0x71b4b194b184748384b0) = box25296_5_gram6_run0 :=
  box25296_5_gram6_run0_eq

def box25296_5_gram6 : Tree 12 := .close 5 0x71b4b194b184748384b0
private theorem box25296_5_gram6_checked : box25296_5_gram6.checkToFrom row25296Orientation.signs (fun _ => false) box25296_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box25296_5_gram6_run (by decide +kernel)

private def box25296_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_5_gram5_right.bind (run row25296Orientation.signs 13 0xb031b395b19591b4b174b074b593b541b540b140b176b194b674))).map Grid.toRows)
private def box25296_5_gram7_run0 : Option (Grid 12) := box25296_5_gram7_run0Rows.map Grid.ofRows
private theorem box25296_5_gram7_run0_eq : (box25296_5_gram5_right.bind (run row25296Orientation.signs 13 0xb031b395b19591b4b174b074b593b541b540b140b176b194b674)) = box25296_5_gram7_run0 := by decide +kernel

private theorem box25296_5_gram7_run : box25296_5_gram5_right.bind (run row25296Orientation.signs 13 0xb031b395b19591b4b174b074b593b541b540b140b176b194b674) = box25296_5_gram7_run0 :=
  box25296_5_gram7_run0_eq

def box25296_5_gram7 : Tree 12 := .close 13 0xb031b395b19591b4b174b074b593b541b540b140b176b194b674
private theorem box25296_5_gram7_checked : box25296_5_gram7.checkToFrom row25296Orientation.signs (fun _ => false) box25296_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box25296_5_gram7_run (by decide +kernel)

def box25296_5_gram5 : Tree 12 := .split 5 0x54767541b183b073b043 4 11 (-47224467780834) box25296_5_gram6 box25296_5_gram7
private theorem box25296_5_gram5_checked : box25296_5_gram5.checkToFrom row25296Orientation.signs (fun _ => false) box25296_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box25296_5_gram5_run box25296_5_gram5_left_eq box25296_5_gram5_right_eq box25296_5_gram6_checked box25296_5_gram7_checked

def box25296_5_gram3 : Tree 12 := .split 1 0xb674 3 11 (66641564686244) box25296_5_gram4 box25296_5_gram5
private theorem box25296_5_gram3_checked : box25296_5_gram3.checkToFrom row25296Orientation.signs (fun _ => false) box25296_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box25296_5_gram3_run box25296_5_gram3_left_eq box25296_5_gram3_right_eq box25296_5_gram4_checked box25296_5_gram5_checked

def box25296_5_gram1 : Tree 12 := .split 14 0x7621213032103271213032103271b48021303210b083327121303210 4 11 (-74384827475690) box25296_5_gram2 box25296_5_gram3
private theorem box25296_5_gram1_checked : box25296_5_gram1.checkToFrom row25296Orientation.signs (fun _ => false) box25296_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box25296_5_gram1_run box25296_5_gram1_left_eq box25296_5_gram1_right_eq box25296_5_gram2_checked box25296_5_gram3_checked

private def box25296_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_5_gram0_right.bind (run row25296Orientation.signs 10 0xb47174b0b140b430b13070b8b074b483b073b043))).map Grid.toRows)
private def box25296_5_gram8_run0 : Option (Grid 12) := box25296_5_gram8_run0Rows.map Grid.ofRows
private theorem box25296_5_gram8_run0_eq : (box25296_5_gram0_right.bind (run row25296Orientation.signs 10 0xb47174b0b140b430b13070b8b074b483b073b043)) = box25296_5_gram8_run0 := by decide +kernel

private theorem box25296_5_gram8_run : box25296_5_gram0_right.bind (run row25296Orientation.signs 10 0xb47174b0b140b430b13070b8b074b483b073b043) = box25296_5_gram8_run0 :=
  box25296_5_gram8_run0_eq

def box25296_5_gram8 : Tree 12 := .close 10 0xb47174b0b140b430b13070b8b074b483b073b043
private theorem box25296_5_gram8_checked : box25296_5_gram8.checkToFrom row25296Orientation.signs (fun _ => false) box25296_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box25296_5_gram8_run (by decide +kernel)

def box25296_5_gram0 : Tree 12 := .split 8 0xb184549350939153b043904363717531 3 11 (113219021286510) box25296_5_gram1 box25296_5_gram8
private theorem box25296_5_gram0_checked : box25296_5_gram0.checkToFrom row25296Orientation.signs (fun _ => false) box25296_5_start = true :=
  Tree.checkToFrom_split_eq box25296_5_gram0_run box25296_5_gram0_left_eq box25296_5_gram0_right_eq box25296_5_gram1_checked box25296_5_gram8_checked

def box25296_5 : CoherenceTree 12 := .box box25296_5_gram0

theorem box25296_5_checked : box25296_5.withAngles row25296Pattern row25296Orientation.signs row25296Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25296Pattern) (s := row25296Orientation.signs) (cuts := row25296Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box25296_5_gram0)
    box25296_5_start_eq box25296_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
