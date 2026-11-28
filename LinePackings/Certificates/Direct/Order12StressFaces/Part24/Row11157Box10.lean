module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11157 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11157_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11157Pattern row11157Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11157_10_start : Option (Grid 12) := box11157_10_startRows.map Grid.ofRows
private theorem box11157_10_start_eq : (some (angleStart row11157Pattern row11157Cuts (208221114021707, 208590549928640))) = box11157_10_start := by decide +kernel

private def box11157_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_10_start.bind (run row11157Orientation.signs 4 0x95a895ba84a96397))).map Grid.toRows)
private def box11157_10_gram0_run0 : Option (Grid 12) := box11157_10_gram0_run0Rows.map Grid.ofRows
private theorem box11157_10_gram0_run0_eq : (box11157_10_start.bind (run row11157Orientation.signs 4 0x95a895ba84a96397)) = box11157_10_gram0_run0 := by decide +kernel

private theorem box11157_10_gram0_run : box11157_10_start.bind (run row11157Orientation.signs 4 0x95a895ba84a96397) = box11157_10_gram0_run0 :=
  box11157_10_gram0_run0_eq

private def box11157_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_10_gram0_run0 0 0 4 8 (97798336369402) false).map Grid.toRows)
private def box11157_10_gram0_left : Option (Grid 12) := box11157_10_gram0_leftRows.map Grid.ofRows
private theorem box11157_10_gram0_left_eq : splitChild? row11157Orientation.signs box11157_10_gram0_run0 0 0 4 8 (97798336369402) false = box11157_10_gram0_left := by decide +kernel

private def box11157_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_10_gram0_run0 0 0 4 8 (97798336369402) true).map Grid.toRows)
private def box11157_10_gram0_right : Option (Grid 12) := box11157_10_gram0_rightRows.map Grid.ofRows
private theorem box11157_10_gram0_right_eq : splitChild? row11157Orientation.signs box11157_10_gram0_run0 0 0 4 8 (97798336369402) true = box11157_10_gram0_right := by decide +kernel

private theorem box11157_10_gram1_run : box11157_10_gram0_left.bind (run row11157Orientation.signs 0 0x0) = box11157_10_gram0_left :=
  run_from_zero row11157Orientation.signs 0 box11157_10_gram0_left

private def box11157_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_10_gram0_left 0 0 4 8 (62193248926930) false).map Grid.toRows)
private def box11157_10_gram1_left : Option (Grid 12) := box11157_10_gram1_leftRows.map Grid.ofRows
private theorem box11157_10_gram1_left_eq : splitChild? row11157Orientation.signs box11157_10_gram0_left 0 0 4 8 (62193248926930) false = box11157_10_gram1_left := by decide +kernel

private def box11157_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_10_gram0_left 0 0 4 8 (62193248926930) true).map Grid.toRows)
private def box11157_10_gram1_right : Option (Grid 12) := box11157_10_gram1_rightRows.map Grid.ofRows
private theorem box11157_10_gram1_right_eq : splitChild? row11157Orientation.signs box11157_10_gram0_left 0 0 4 8 (62193248926930) true = box11157_10_gram1_right := by decide +kernel

private def box11157_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_10_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498))).map Grid.toRows)
private def box11157_10_gram2_run0 : Option (Grid 12) := box11157_10_gram2_run0Rows.map Grid.ofRows
private theorem box11157_10_gram2_run0_eq : (box11157_10_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498)) = box11157_10_gram2_run0 := by decide +kernel

private theorem box11157_10_gram2_run : box11157_10_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498) = box11157_10_gram2_run0 :=
  box11157_10_gram2_run0_eq

def box11157_10_gram2 : Tree 12 := .close 5 0xb4a8b4a5b48554a85498
private theorem box11157_10_gram2_checked : box11157_10_gram2.checkToFrom row11157Orientation.signs (fun _ => false) box11157_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box11157_10_gram2_run (by decide +kernel)

private def box11157_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_10_gram1_right.bind (run row11157Orientation.signs 4 0xb6a8a684a6858694))).map Grid.toRows)
private def box11157_10_gram3_run0 : Option (Grid 12) := box11157_10_gram3_run0Rows.map Grid.ofRows
private theorem box11157_10_gram3_run0_eq : (box11157_10_gram1_right.bind (run row11157Orientation.signs 4 0xb6a8a684a6858694)) = box11157_10_gram3_run0 := by decide +kernel

private theorem box11157_10_gram3_run : box11157_10_gram1_right.bind (run row11157Orientation.signs 4 0xb6a8a684a6858694) = box11157_10_gram3_run0 :=
  box11157_10_gram3_run0_eq

private def box11157_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_10_gram3_run0 0 0 4 8 (79995792648166) false).map Grid.toRows)
private def box11157_10_gram3_left : Option (Grid 12) := box11157_10_gram3_leftRows.map Grid.ofRows
private theorem box11157_10_gram3_left_eq : splitChild? row11157Orientation.signs box11157_10_gram3_run0 0 0 4 8 (79995792648166) false = box11157_10_gram3_left := by decide +kernel

private def box11157_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_10_gram3_run0 0 0 4 8 (79995792648166) true).map Grid.toRows)
private def box11157_10_gram3_right : Option (Grid 12) := box11157_10_gram3_rightRows.map Grid.ofRows
private theorem box11157_10_gram3_right_eq : splitChild? row11157Orientation.signs box11157_10_gram3_run0 0 0 4 8 (79995792648166) true = box11157_10_gram3_right := by decide +kernel

private def box11157_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_10_gram3_left.bind (run row11157Orientation.signs 5 0xb5a454bab4a8b4a6a684))).map Grid.toRows)
private def box11157_10_gram4_run0 : Option (Grid 12) := box11157_10_gram4_run0Rows.map Grid.ofRows
private theorem box11157_10_gram4_run0_eq : (box11157_10_gram3_left.bind (run row11157Orientation.signs 5 0xb5a454bab4a8b4a6a684)) = box11157_10_gram4_run0 := by decide +kernel

private theorem box11157_10_gram4_run : box11157_10_gram3_left.bind (run row11157Orientation.signs 5 0xb5a454bab4a8b4a6a684) = box11157_10_gram4_run0 :=
  box11157_10_gram4_run0_eq

def box11157_10_gram4 : Tree 12 := .close 5 0xb5a454bab4a8b4a6a684
private theorem box11157_10_gram4_checked : box11157_10_gram4.checkToFrom row11157Orientation.signs (fun _ => false) box11157_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box11157_10_gram4_run (by decide +kernel)

private def box11157_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_10_gram3_right.bind (run row11157Orientation.signs 26 0x654154ba61b751a751b4b1a4b6945174a7b974b9b4a897a674a6a1765176b4a5b485a68465845142a7b9b9a854a854868694a984))).map Grid.toRows)
private def box11157_10_gram5_run0 : Option (Grid 12) := box11157_10_gram5_run0Rows.map Grid.ofRows
private theorem box11157_10_gram5_run0_eq : (box11157_10_gram3_right.bind (run row11157Orientation.signs 26 0x654154ba61b751a751b4b1a4b6945174a7b974b9b4a897a674a6a1765176b4a5b485a68465845142a7b9b9a854a854868694a984)) = box11157_10_gram5_run0 := by decide +kernel

private theorem box11157_10_gram5_run : box11157_10_gram3_right.bind (run row11157Orientation.signs 26 0x654154ba61b751a751b4b1a4b6945174a7b974b9b4a897a674a6a1765176b4a5b485a68465845142a7b9b9a854a854868694a984) = box11157_10_gram5_run0 :=
  box11157_10_gram5_run0_eq

def box11157_10_gram5 : Tree 12 := .close 26 0x654154ba61b751a751b4b1a4b6945174a7b974b9b4a897a674a6a1765176b4a5b485a68465845142a7b9b9a854a854868694a984
private theorem box11157_10_gram5_checked : box11157_10_gram5.checkToFrom row11157Orientation.signs (fun _ => false) box11157_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box11157_10_gram5_run (by decide +kernel)

def box11157_10_gram3 : Tree 12 := .split 4 0xb6a8a684a6858694 4 8 (79995792648166) box11157_10_gram4 box11157_10_gram5
private theorem box11157_10_gram3_checked : box11157_10_gram3.checkToFrom row11157Orientation.signs (fun _ => false) box11157_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box11157_10_gram3_run box11157_10_gram3_left_eq box11157_10_gram3_right_eq box11157_10_gram4_checked box11157_10_gram5_checked

def box11157_10_gram1 : Tree 12 := .split 0 0x0 4 8 (62193248926930) box11157_10_gram2 box11157_10_gram3
private theorem box11157_10_gram1_checked : box11157_10_gram1.checkToFrom row11157Orientation.signs (fun _ => false) box11157_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11157_10_gram1_run box11157_10_gram1_left_eq box11157_10_gram1_right_eq box11157_10_gram2_checked box11157_10_gram3_checked

private def box11157_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_10_gram0_right.bind (run row11157Orientation.signs 32 0xb671b641b4a861b78496b176b685b1a48694a194658491846184a9648163b142b4a881a68496a685b48563758694a684658454a88496548686948496869484968694))).map Grid.toRows)
private def box11157_10_gram6_run0 : Option (Grid 12) := box11157_10_gram6_run0Rows.map Grid.ofRows
private theorem box11157_10_gram6_run0_eq : (box11157_10_gram0_right.bind (run row11157Orientation.signs 32 0xb671b641b4a861b78496b176b685b1a48694a194658491846184a9648163b142b4a881a68496a685b48563758694a684658454a88496548686948496869484968694)) = box11157_10_gram6_run0 := by decide +kernel

private def box11157_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_10_gram6_run0.bind (run row11157Orientation.signs 1 0xb671))).map Grid.toRows)
private def box11157_10_gram6_run32 : Option (Grid 12) := box11157_10_gram6_run32Rows.map Grid.ofRows
private theorem box11157_10_gram6_run32_eq : (box11157_10_gram6_run0.bind (run row11157Orientation.signs 1 0xb671)) = box11157_10_gram6_run32 := by decide +kernel

private theorem box11157_10_gram6_run : box11157_10_gram0_right.bind (run row11157Orientation.signs 33 0xb671b641b4a861b78496b176b685b1a48694a194658491846184a9648163b142b4a881a68496a685b48563758694a684658454a88496548686948496869484968694) = box11157_10_gram6_run32 :=
  run_from_eq row11157Orientation.signs 32 1 0xb671b641b4a861b78496b176b685b1a48694a194658491846184a9648163b142b4a881a68496a685b48563758694a684658454a88496548686948496869484968694 box11157_10_gram6_run0_eq (box11157_10_gram6_run32_eq)

def box11157_10_gram6 : Tree 12 := .close 33 0xb671b641b4a861b78496b176b685b1a48694a194658491846184a9648163b142b4a881a68496a685b48563758694a684658454a88496548686948496869484968694
private theorem box11157_10_gram6_checked : box11157_10_gram6.checkToFrom row11157Orientation.signs (fun _ => false) box11157_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box11157_10_gram6_run (by decide +kernel)

def box11157_10_gram0 : Tree 12 := .split 4 0x95a895ba84a96397 4 8 (97798336369402) box11157_10_gram1 box11157_10_gram6
private theorem box11157_10_gram0_checked : box11157_10_gram0.checkToFrom row11157Orientation.signs (fun _ => false) box11157_10_start = true :=
  Tree.checkToFrom_split_eq box11157_10_gram0_run box11157_10_gram0_left_eq box11157_10_gram0_right_eq box11157_10_gram1_checked box11157_10_gram6_checked

def box11157_10 : CoherenceTree 12 := .box box11157_10_gram0

theorem box11157_10_checked : box11157_10.withAngles row11157Pattern row11157Orientation.signs row11157Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11157Pattern) (s := row11157Orientation.signs) (cuts := row11157Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11157_10_gram0)
    box11157_10_start_eq box11157_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
