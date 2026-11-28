module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25296 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25296_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25296Pattern row25296Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box25296_3_start : Option (Grid 12) := box25296_3_startRows.map Grid.ofRows
private theorem box25296_3_start_eq : (some (angleStart row25296Pattern row25296Cuts (205265626766245, 205635062673177))) = box25296_3_start := by decide +kernel

private def box25296_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_3_start.bind (run row25296Orientation.signs 8 0x7541549350939153b043904363717531))).map Grid.toRows)
private def box25296_3_gram0_run0 : Option (Grid 12) := box25296_3_gram0_run0Rows.map Grid.ofRows
private theorem box25296_3_gram0_run0_eq : (box25296_3_start.bind (run row25296Orientation.signs 8 0x7541549350939153b043904363717531)) = box25296_3_gram0_run0 := by decide +kernel

private theorem box25296_3_gram0_run : box25296_3_start.bind (run row25296Orientation.signs 8 0x7541549350939153b043904363717531) = box25296_3_gram0_run0 :=
  box25296_3_gram0_run0_eq

private def box25296_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_3_gram0_run0 0 0 3 11 (111770001300543) false).map Grid.toRows)
private def box25296_3_gram0_left : Option (Grid 12) := box25296_3_gram0_leftRows.map Grid.ofRows
private theorem box25296_3_gram0_left_eq : splitChild? row25296Orientation.signs box25296_3_gram0_run0 0 0 3 11 (111770001300543) false = box25296_3_gram0_left := by decide +kernel

private def box25296_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_3_gram0_run0 0 0 3 11 (111770001300543) true).map Grid.toRows)
private def box25296_3_gram0_right : Option (Grid 12) := box25296_3_gram0_rightRows.map Grid.ofRows
private theorem box25296_3_gram0_right_eq : splitChild? row25296Orientation.signs box25296_3_gram0_run0 0 0 3 11 (111770001300543) true = box25296_3_gram0_right := by decide +kernel

private def box25296_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_3_gram0_left.bind (run row25296Orientation.signs 19 0x762121303271213032105476762121303210327121303210b4802130b083b173327121303210))).map Grid.toRows)
private def box25296_3_gram1_run0 : Option (Grid 12) := box25296_3_gram1_run0Rows.map Grid.ofRows
private theorem box25296_3_gram1_run0_eq : (box25296_3_gram0_left.bind (run row25296Orientation.signs 19 0x762121303271213032105476762121303210327121303210b4802130b083b173327121303210)) = box25296_3_gram1_run0 := by decide +kernel

private theorem box25296_3_gram1_run : box25296_3_gram0_left.bind (run row25296Orientation.signs 19 0x762121303271213032105476762121303210327121303210b4802130b083b173327121303210) = box25296_3_gram1_run0 :=
  box25296_3_gram1_run0_eq

private def box25296_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_3_gram1_run0 0 0 4 11 (-73851536890799) false).map Grid.toRows)
private def box25296_3_gram1_left : Option (Grid 12) := box25296_3_gram1_leftRows.map Grid.ofRows
private theorem box25296_3_gram1_left_eq : splitChild? row25296Orientation.signs box25296_3_gram1_run0 0 0 4 11 (-73851536890799) false = box25296_3_gram1_left := by decide +kernel

private def box25296_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_3_gram1_run0 0 0 4 11 (-73851536890799) true).map Grid.toRows)
private def box25296_3_gram1_right : Option (Grid 12) := box25296_3_gram1_rightRows.map Grid.ofRows
private theorem box25296_3_gram1_right_eq : splitChild? row25296Orientation.signs box25296_3_gram1_run0 0 0 4 11 (-73851536890799) true = box25296_3_gram1_right := by decide +kernel

private def box25296_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_3_gram1_left.bind (run row25296Orientation.signs 11 0xb7417431b48071b881b787b4b194b1848143b04384b0))).map Grid.toRows)
private def box25296_3_gram2_run0 : Option (Grid 12) := box25296_3_gram2_run0Rows.map Grid.ofRows
private theorem box25296_3_gram2_run0_eq : (box25296_3_gram1_left.bind (run row25296Orientation.signs 11 0xb7417431b48071b881b787b4b194b1848143b04384b0)) = box25296_3_gram2_run0 := by decide +kernel

private theorem box25296_3_gram2_run : box25296_3_gram1_left.bind (run row25296Orientation.signs 11 0xb7417431b48071b881b787b4b194b1848143b04384b0) = box25296_3_gram2_run0 :=
  box25296_3_gram2_run0_eq

def box25296_3_gram2 : Tree 12 := .close 11 0xb7417431b48071b881b787b4b194b1848143b04384b0
private theorem box25296_3_gram2_checked : box25296_3_gram2.checkToFrom row25296Orientation.signs (fun _ => false) box25296_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box25296_3_gram2_run (by decide +kernel)

private def box25296_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_3_gram1_right.bind (run row25296Orientation.signs 5 0xb041b174b176b194b674))).map Grid.toRows)
private def box25296_3_gram3_run0 : Option (Grid 12) := box25296_3_gram3_run0Rows.map Grid.ofRows
private theorem box25296_3_gram3_run0_eq : (box25296_3_gram1_right.bind (run row25296Orientation.signs 5 0xb041b174b176b194b674)) = box25296_3_gram3_run0 := by decide +kernel

private theorem box25296_3_gram3_run : box25296_3_gram1_right.bind (run row25296Orientation.signs 5 0xb041b174b176b194b674) = box25296_3_gram3_run0 :=
  box25296_3_gram3_run0_eq

private def box25296_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_3_gram3_run0 0 0 3 11 (66894968107548) false).map Grid.toRows)
private def box25296_3_gram3_left : Option (Grid 12) := box25296_3_gram3_leftRows.map Grid.ofRows
private theorem box25296_3_gram3_left_eq : splitChild? row25296Orientation.signs box25296_3_gram3_run0 0 0 3 11 (66894968107548) false = box25296_3_gram3_left := by decide +kernel

private def box25296_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_3_gram3_run0 0 0 3 11 (66894968107548) true).map Grid.toRows)
private def box25296_3_gram3_right : Option (Grid 12) := box25296_3_gram3_rightRows.map Grid.ofRows
private theorem box25296_3_gram3_right_eq : splitChild? row25296Orientation.signs box25296_3_gram3_run0 0 0 3 11 (66894968107548) true = box25296_3_gram3_right := by decide +kernel

private def box25296_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_3_gram3_left.bind (run row25296Orientation.signs 4 0x605465b354b3b593))).map Grid.toRows)
private def box25296_3_gram4_run0 : Option (Grid 12) := box25296_3_gram4_run0Rows.map Grid.ofRows
private theorem box25296_3_gram4_run0_eq : (box25296_3_gram3_left.bind (run row25296Orientation.signs 4 0x605465b354b3b593)) = box25296_3_gram4_run0 := by decide +kernel

private theorem box25296_3_gram4_run : box25296_3_gram3_left.bind (run row25296Orientation.signs 4 0x605465b354b3b593) = box25296_3_gram4_run0 :=
  box25296_3_gram4_run0_eq

def box25296_3_gram4 : Tree 12 := .close 4 0x605465b354b3b593
private theorem box25296_3_gram4_checked : box25296_3_gram4.checkToFrom row25296Orientation.signs (fun _ => false) box25296_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box25296_3_gram4_run (by decide +kernel)

private theorem box25296_3_gram5_run : box25296_3_gram3_right.bind (run row25296Orientation.signs 0 0x0) = box25296_3_gram3_right :=
  run_from_zero row25296Orientation.signs 0 box25296_3_gram3_right

private def box25296_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_3_gram3_right 0 0 4 11 (-45878238409355) false).map Grid.toRows)
private def box25296_3_gram5_left : Option (Grid 12) := box25296_3_gram5_leftRows.map Grid.ofRows
private theorem box25296_3_gram5_left_eq : splitChild? row25296Orientation.signs box25296_3_gram3_right 0 0 4 11 (-45878238409355) false = box25296_3_gram5_left := by decide +kernel

private def box25296_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_3_gram3_right 0 0 4 11 (-45878238409355) true).map Grid.toRows)
private def box25296_3_gram5_right : Option (Grid 12) := box25296_3_gram5_rightRows.map Grid.ofRows
private theorem box25296_3_gram5_right_eq : splitChild? row25296Orientation.signs box25296_3_gram3_right 0 0 4 11 (-45878238409355) true = box25296_3_gram5_right := by decide +kernel

private def box25296_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_3_gram5_left.bind (run row25296Orientation.signs 2 0xb194b174))).map Grid.toRows)
private def box25296_3_gram6_run0 : Option (Grid 12) := box25296_3_gram6_run0Rows.map Grid.ofRows
private theorem box25296_3_gram6_run0_eq : (box25296_3_gram5_left.bind (run row25296Orientation.signs 2 0xb194b174)) = box25296_3_gram6_run0 := by decide +kernel

private theorem box25296_3_gram6_run : box25296_3_gram5_left.bind (run row25296Orientation.signs 2 0xb194b174) = box25296_3_gram6_run0 :=
  box25296_3_gram6_run0_eq

def box25296_3_gram6 : Tree 12 := .close 2 0xb194b174
private theorem box25296_3_gram6_checked : box25296_3_gram6.checkToFrom row25296Orientation.signs (fun _ => false) box25296_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box25296_3_gram6_run (by decide +kernel)

private def box25296_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_3_gram5_right.bind (run row25296Orientation.signs 10 0xb195b593b541b540917697b496b4b194b174b074))).map Grid.toRows)
private def box25296_3_gram7_run0 : Option (Grid 12) := box25296_3_gram7_run0Rows.map Grid.ofRows
private theorem box25296_3_gram7_run0_eq : (box25296_3_gram5_right.bind (run row25296Orientation.signs 10 0xb195b593b541b540917697b496b4b194b174b074)) = box25296_3_gram7_run0 := by decide +kernel

private theorem box25296_3_gram7_run : box25296_3_gram5_right.bind (run row25296Orientation.signs 10 0xb195b593b541b540917697b496b4b194b174b074) = box25296_3_gram7_run0 :=
  box25296_3_gram7_run0_eq

def box25296_3_gram7 : Tree 12 := .close 10 0xb195b593b541b540917697b496b4b194b174b074
private theorem box25296_3_gram7_checked : box25296_3_gram7.checkToFrom row25296Orientation.signs (fun _ => false) box25296_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box25296_3_gram7_run (by decide +kernel)

def box25296_3_gram5 : Tree 12 := .split 0 0x0 4 11 (-45878238409355) box25296_3_gram6 box25296_3_gram7
private theorem box25296_3_gram5_checked : box25296_3_gram5.checkToFrom row25296Orientation.signs (fun _ => false) box25296_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box25296_3_gram5_run box25296_3_gram5_left_eq box25296_3_gram5_right_eq box25296_3_gram6_checked box25296_3_gram7_checked

def box25296_3_gram3 : Tree 12 := .split 5 0xb041b174b176b194b674 3 11 (66894968107548) box25296_3_gram4 box25296_3_gram5
private theorem box25296_3_gram3_checked : box25296_3_gram3.checkToFrom row25296Orientation.signs (fun _ => false) box25296_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box25296_3_gram3_run box25296_3_gram3_left_eq box25296_3_gram3_right_eq box25296_3_gram4_checked box25296_3_gram5_checked

def box25296_3_gram1 : Tree 12 := .split 19 0x762121303271213032105476762121303210327121303210b4802130b083b173327121303210 4 11 (-73851536890799) box25296_3_gram2 box25296_3_gram3
private theorem box25296_3_gram1_checked : box25296_3_gram1.checkToFrom row25296Orientation.signs (fun _ => false) box25296_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box25296_3_gram1_run box25296_3_gram1_left_eq box25296_3_gram1_right_eq box25296_3_gram2_checked box25296_3_gram3_checked

private def box25296_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_3_gram0_right.bind (run row25296Orientation.signs 11 0x30b770b3704374b0b340b43070b8b074b483b073b043))).map Grid.toRows)
private def box25296_3_gram8_run0 : Option (Grid 12) := box25296_3_gram8_run0Rows.map Grid.ofRows
private theorem box25296_3_gram8_run0_eq : (box25296_3_gram0_right.bind (run row25296Orientation.signs 11 0x30b770b3704374b0b340b43070b8b074b483b073b043)) = box25296_3_gram8_run0 := by decide +kernel

private theorem box25296_3_gram8_run : box25296_3_gram0_right.bind (run row25296Orientation.signs 11 0x30b770b3704374b0b340b43070b8b074b483b073b043) = box25296_3_gram8_run0 :=
  box25296_3_gram8_run0_eq

def box25296_3_gram8 : Tree 12 := .close 11 0x30b770b3704374b0b340b43070b8b074b483b073b043
private theorem box25296_3_gram8_checked : box25296_3_gram8.checkToFrom row25296Orientation.signs (fun _ => false) box25296_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box25296_3_gram8_run (by decide +kernel)

def box25296_3_gram0 : Tree 12 := .split 8 0x7541549350939153b043904363717531 3 11 (111770001300543) box25296_3_gram1 box25296_3_gram8
private theorem box25296_3_gram0_checked : box25296_3_gram0.checkToFrom row25296Orientation.signs (fun _ => false) box25296_3_start = true :=
  Tree.checkToFrom_split_eq box25296_3_gram0_run box25296_3_gram0_left_eq box25296_3_gram0_right_eq box25296_3_gram1_checked box25296_3_gram8_checked

def box25296_3 : CoherenceTree 12 := .box box25296_3_gram0

theorem box25296_3_checked : box25296_3.withAngles row25296Pattern row25296Orientation.signs row25296Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25296Pattern) (s := row25296Orientation.signs) (cuts := row25296Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box25296_3_gram0)
    box25296_3_start_eq box25296_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
