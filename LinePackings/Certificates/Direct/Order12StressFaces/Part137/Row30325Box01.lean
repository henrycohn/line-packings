module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30325 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30325_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30325Pattern row30325Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30325_1_start : Option (Grid 12) := box30325_1_startRows.map Grid.ofRows
private theorem box30325_1_start_eq : (some (angleStart row30325Pattern row30325Cuts (204157319045446, 204526754952379))) = box30325_1_start := by decide +kernel

private def box30325_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_1_start.bind (run row30325Orientation.signs 7 0x60323260a19595b1b37691b46582))).map Grid.toRows)
private def box30325_1_gram0_run0 : Option (Grid 12) := box30325_1_gram0_run0Rows.map Grid.ofRows
private theorem box30325_1_gram0_run0_eq : (box30325_1_start.bind (run row30325Orientation.signs 7 0x60323260a19595b1b37691b46582)) = box30325_1_gram0_run0 := by decide +kernel

private theorem box30325_1_gram0_run : box30325_1_start.bind (run row30325Orientation.signs 7 0x60323260a19595b1b37691b46582) = box30325_1_gram0_run0 :=
  box30325_1_gram0_run0_eq

private def box30325_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_1_gram0_run0 0 0 6 10 (-109603744591010) false).map Grid.toRows)
private def box30325_1_gram0_left : Option (Grid 12) := box30325_1_gram0_leftRows.map Grid.ofRows
private theorem box30325_1_gram0_left_eq : splitChild? row30325Orientation.signs box30325_1_gram0_run0 0 0 6 10 (-109603744591010) false = box30325_1_gram0_left := by decide +kernel

private def box30325_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_1_gram0_run0 0 0 6 10 (-109603744591010) true).map Grid.toRows)
private def box30325_1_gram0_right : Option (Grid 12) := box30325_1_gram0_rightRows.map Grid.ofRows
private theorem box30325_1_gram0_right_eq : splitChild? row30325Orientation.signs box30325_1_gram0_run0 0 0 6 10 (-109603744591010) true = box30325_1_gram0_right := by decide +kernel

private def box30325_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_1_gram0_left.bind (run row30325Orientation.signs 1 0xa296))).map Grid.toRows)
private def box30325_1_gram1_run0 : Option (Grid 12) := box30325_1_gram1_run0Rows.map Grid.ofRows
private theorem box30325_1_gram1_run0_eq : (box30325_1_gram0_left.bind (run row30325Orientation.signs 1 0xa296)) = box30325_1_gram1_run0 := by decide +kernel

private theorem box30325_1_gram1_run : box30325_1_gram0_left.bind (run row30325Orientation.signs 1 0xa296) = box30325_1_gram1_run0 :=
  box30325_1_gram1_run0_eq

def box30325_1_gram1 : Tree 12 := .close 1 0xa296
private theorem box30325_1_gram1_checked : box30325_1_gram1.checkToFrom row30325Orientation.signs (fun _ => false) box30325_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box30325_1_gram1_run (by decide +kernel)

private def box30325_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_1_gram0_right.bind (run row30325Orientation.signs 4 0x615221b9b29692a6))).map Grid.toRows)
private def box30325_1_gram2_run0 : Option (Grid 12) := box30325_1_gram2_run0Rows.map Grid.ofRows
private theorem box30325_1_gram2_run0_eq : (box30325_1_gram0_right.bind (run row30325Orientation.signs 4 0x615221b9b29692a6)) = box30325_1_gram2_run0 := by decide +kernel

private theorem box30325_1_gram2_run : box30325_1_gram0_right.bind (run row30325Orientation.signs 4 0x615221b9b29692a6) = box30325_1_gram2_run0 :=
  box30325_1_gram2_run0_eq

private def box30325_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_1_gram2_run0 0 0 10 11 (112005162850217) false).map Grid.toRows)
private def box30325_1_gram2_left : Option (Grid 12) := box30325_1_gram2_leftRows.map Grid.ofRows
private theorem box30325_1_gram2_left_eq : splitChild? row30325Orientation.signs box30325_1_gram2_run0 0 0 10 11 (112005162850217) false = box30325_1_gram2_left := by decide +kernel

private def box30325_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_1_gram2_run0 0 0 10 11 (112005162850217) true).map Grid.toRows)
private def box30325_1_gram2_right : Option (Grid 12) := box30325_1_gram2_rightRows.map Grid.ofRows
private theorem box30325_1_gram2_right_eq : splitChild? row30325Orientation.signs box30325_1_gram2_run0 0 0 10 11 (112005162850217) true = box30325_1_gram2_right := by decide +kernel

private def box30325_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_1_gram2_left.bind (run row30325Orientation.signs 10 0x64b8649898b698b4b9a4a4b964b9b4a9a491a1b9))).map Grid.toRows)
private def box30325_1_gram3_run0 : Option (Grid 12) := box30325_1_gram3_run0Rows.map Grid.ofRows
private theorem box30325_1_gram3_run0_eq : (box30325_1_gram2_left.bind (run row30325Orientation.signs 10 0x64b8649898b698b4b9a4a4b964b9b4a9a491a1b9)) = box30325_1_gram3_run0 := by decide +kernel

private theorem box30325_1_gram3_run : box30325_1_gram2_left.bind (run row30325Orientation.signs 10 0x64b8649898b698b4b9a4a4b964b9b4a9a491a1b9) = box30325_1_gram3_run0 :=
  box30325_1_gram3_run0_eq

def box30325_1_gram3 : Tree 12 := .close 10 0x64b8649898b698b4b9a4a4b964b9b4a9a491a1b9
private theorem box30325_1_gram3_checked : box30325_1_gram3.checkToFrom row30325Orientation.signs (fun _ => false) box30325_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box30325_1_gram3_run (by decide +kernel)

private def box30325_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_1_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box30325_1_gram4_run0 : Option (Grid 12) := box30325_1_gram4_run0Rows.map Grid.ofRows
private theorem box30325_1_gram4_run0_eq : (box30325_1_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7)) = box30325_1_gram4_run0 := by decide +kernel

private theorem box30325_1_gram4_run : box30325_1_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7) = box30325_1_gram4_run0 :=
  box30325_1_gram4_run0_eq

private def box30325_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_1_gram4_run0 0 0 6 10 (-62142239410325) false).map Grid.toRows)
private def box30325_1_gram4_left : Option (Grid 12) := box30325_1_gram4_leftRows.map Grid.ofRows
private theorem box30325_1_gram4_left_eq : splitChild? row30325Orientation.signs box30325_1_gram4_run0 0 0 6 10 (-62142239410325) false = box30325_1_gram4_left := by decide +kernel

private def box30325_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_1_gram4_run0 0 0 6 10 (-62142239410325) true).map Grid.toRows)
private def box30325_1_gram4_right : Option (Grid 12) := box30325_1_gram4_rightRows.map Grid.ofRows
private theorem box30325_1_gram4_right_eq : splitChild? row30325Orientation.signs box30325_1_gram4_run0 0 0 6 10 (-62142239410325) true = box30325_1_gram4_right := by decide +kernel

private def box30325_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_1_gram4_left.bind (run row30325Orientation.signs 26 0x9321213093203120321031b921b932a8a3b792a6a8969376a2b598629062b36190515021312021b961a997a6b2a692a6ba62a862))).map Grid.toRows)
private def box30325_1_gram5_run0 : Option (Grid 12) := box30325_1_gram5_run0Rows.map Grid.ofRows
private theorem box30325_1_gram5_run0_eq : (box30325_1_gram4_left.bind (run row30325Orientation.signs 26 0x9321213093203120321031b921b932a8a3b792a6a8969376a2b598629062b36190515021312021b961a997a6b2a692a6ba62a862)) = box30325_1_gram5_run0 := by decide +kernel

private theorem box30325_1_gram5_run : box30325_1_gram4_left.bind (run row30325Orientation.signs 26 0x9321213093203120321031b921b932a8a3b792a6a8969376a2b598629062b36190515021312021b961a997a6b2a692a6ba62a862) = box30325_1_gram5_run0 :=
  box30325_1_gram5_run0_eq

def box30325_1_gram5 : Tree 12 := .close 26 0x9321213093203120321031b921b932a8a3b792a6a8969376a2b598629062b36190515021312021b961a997a6b2a692a6ba62a862
private theorem box30325_1_gram5_checked : box30325_1_gram5.checkToFrom row30325Orientation.signs (fun _ => false) box30325_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box30325_1_gram5_run (by decide +kernel)

private def box30325_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_1_gram4_right.bind (run row30325Orientation.signs 7 0xa39693b1b391312093a632a6a376))).map Grid.toRows)
private def box30325_1_gram6_run0 : Option (Grid 12) := box30325_1_gram6_run0Rows.map Grid.ofRows
private theorem box30325_1_gram6_run0_eq : (box30325_1_gram4_right.bind (run row30325Orientation.signs 7 0xa39693b1b391312093a632a6a376)) = box30325_1_gram6_run0 := by decide +kernel

private theorem box30325_1_gram6_run : box30325_1_gram4_right.bind (run row30325Orientation.signs 7 0xa39693b1b391312093a632a6a376) = box30325_1_gram6_run0 :=
  box30325_1_gram6_run0_eq

def box30325_1_gram6 : Tree 12 := .close 7 0xa39693b1b391312093a632a6a376
private theorem box30325_1_gram6_checked : box30325_1_gram6.checkToFrom row30325Orientation.signs (fun _ => false) box30325_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box30325_1_gram6_run (by decide +kernel)

def box30325_1_gram4 : Tree 12 := .split 1 0xb3a7 6 10 (-62142239410325) box30325_1_gram5 box30325_1_gram6
private theorem box30325_1_gram4_checked : box30325_1_gram4.checkToFrom row30325Orientation.signs (fun _ => false) box30325_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box30325_1_gram4_run box30325_1_gram4_left_eq box30325_1_gram4_right_eq box30325_1_gram5_checked box30325_1_gram6_checked

def box30325_1_gram2 : Tree 12 := .split 4 0x615221b9b29692a6 10 11 (112005162850217) box30325_1_gram3 box30325_1_gram4
private theorem box30325_1_gram2_checked : box30325_1_gram2.checkToFrom row30325Orientation.signs (fun _ => false) box30325_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30325_1_gram2_run box30325_1_gram2_left_eq box30325_1_gram2_right_eq box30325_1_gram3_checked box30325_1_gram4_checked

def box30325_1_gram0 : Tree 12 := .split 7 0x60323260a19595b1b37691b46582 6 10 (-109603744591010) box30325_1_gram1 box30325_1_gram2
private theorem box30325_1_gram0_checked : box30325_1_gram0.checkToFrom row30325Orientation.signs (fun _ => false) box30325_1_start = true :=
  Tree.checkToFrom_split_eq box30325_1_gram0_run box30325_1_gram0_left_eq box30325_1_gram0_right_eq box30325_1_gram1_checked box30325_1_gram2_checked

def box30325_1 : CoherenceTree 12 := .box box30325_1_gram0

theorem box30325_1_checked : box30325_1.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30325Pattern) (s := row30325Orientation.signs) (cuts := row30325Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30325_1_gram0)
    box30325_1_start_eq box30325_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
