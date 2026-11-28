module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box07.Bounds

/-! # Gram checks for row 26277 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26277_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram0_left.bind (run row26277Orientation.signs 8 0xb273b073b375b175b540b340b0737140))).map Grid.toRows)
private def box26277_7_gram1_run0 : Option (Grid 12) := box26277_7_gram1_run0Rows.map Grid.ofRows
private theorem box26277_7_gram1_run0_eq : (box26277_7_gram0_left.bind (run row26277Orientation.signs 8 0xb273b073b375b175b540b340b0737140)) = box26277_7_gram1_run0 := by decide +kernel

private theorem box26277_7_gram1_run : box26277_7_gram0_left.bind (run row26277Orientation.signs 8 0xb273b073b375b175b540b340b0737140) = box26277_7_gram1_run0 :=
  box26277_7_gram1_run0_eq

private def box26277_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram1_run0 0 0 0 11 (5216199474980) false).map Grid.toRows)
private def box26277_7_gram1_left : Option (Grid 12) := box26277_7_gram1_leftRows.map Grid.ofRows
private theorem box26277_7_gram1_left_eq : splitChild? row26277Orientation.signs box26277_7_gram1_run0 0 0 0 11 (5216199474980) false = box26277_7_gram1_left := by decide +kernel

private def box26277_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram1_run0 0 0 0 11 (5216199474980) true).map Grid.toRows)
private def box26277_7_gram1_right : Option (Grid 12) := box26277_7_gram1_rightRows.map Grid.ofRows
private theorem box26277_7_gram1_right_eq : splitChild? row26277Orientation.signs box26277_7_gram1_run0 0 0 0 11 (5216199474980) true = box26277_7_gram1_right := by decide +kernel

private def box26277_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram1_left.bind (run row26277Orientation.signs 9 0xb054504354b1b451b04154b0b470b140b120))).map Grid.toRows)
private def box26277_7_gram2_run0 : Option (Grid 12) := box26277_7_gram2_run0Rows.map Grid.ofRows
private theorem box26277_7_gram2_run0_eq : (box26277_7_gram1_left.bind (run row26277Orientation.signs 9 0xb054504354b1b451b04154b0b470b140b120)) = box26277_7_gram2_run0 := by decide +kernel

private theorem box26277_7_gram2_run : box26277_7_gram1_left.bind (run row26277Orientation.signs 9 0xb054504354b1b451b04154b0b470b140b120) = box26277_7_gram2_run0 :=
  box26277_7_gram2_run0_eq

def box26277_7_gram2 : Tree 12 := .close 9 0xb054504354b1b451b04154b0b470b140b120
private theorem box26277_7_gram2_checked : box26277_7_gram2.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box26277_7_gram2_run (by decide +kernel)

private def box26277_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram1_right.bind (run row26277Orientation.signs 10 0xb041b175b54154707140b17571b470b4b140b130))).map Grid.toRows)
private def box26277_7_gram3_run0 : Option (Grid 12) := box26277_7_gram3_run0Rows.map Grid.ofRows
private theorem box26277_7_gram3_run0_eq : (box26277_7_gram1_right.bind (run row26277Orientation.signs 10 0xb041b175b54154707140b17571b470b4b140b130)) = box26277_7_gram3_run0 := by decide +kernel

private theorem box26277_7_gram3_run : box26277_7_gram1_right.bind (run row26277Orientation.signs 10 0xb041b175b54154707140b17571b470b4b140b130) = box26277_7_gram3_run0 :=
  box26277_7_gram3_run0_eq

private def box26277_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram3_run0 0 0 0 7 (73414356876640) false).map Grid.toRows)
private def box26277_7_gram3_left : Option (Grid 12) := box26277_7_gram3_leftRows.map Grid.ofRows
private theorem box26277_7_gram3_left_eq : splitChild? row26277Orientation.signs box26277_7_gram3_run0 0 0 0 7 (73414356876640) false = box26277_7_gram3_left := by decide +kernel

private def box26277_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram3_run0 0 0 0 7 (73414356876640) true).map Grid.toRows)
private def box26277_7_gram3_right : Option (Grid 12) := box26277_7_gram3_rightRows.map Grid.ofRows
private theorem box26277_7_gram3_right_eq : splitChild? row26277Orientation.signs box26277_7_gram3_run0 0 0 0 7 (73414356876640) true = box26277_7_gram3_right := by decide +kernel

private def box26277_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram3_left.bind (run row26277Orientation.signs 5 0xb041b175b541b1407140))).map Grid.toRows)
private def box26277_7_gram4_run0 : Option (Grid 12) := box26277_7_gram4_run0Rows.map Grid.ofRows
private theorem box26277_7_gram4_run0_eq : (box26277_7_gram3_left.bind (run row26277Orientation.signs 5 0xb041b175b541b1407140)) = box26277_7_gram4_run0 := by decide +kernel

private theorem box26277_7_gram4_run : box26277_7_gram3_left.bind (run row26277Orientation.signs 5 0xb041b175b541b1407140) = box26277_7_gram4_run0 :=
  box26277_7_gram4_run0_eq

def box26277_7_gram4 : Tree 12 := .close 5 0xb041b175b541b1407140
private theorem box26277_7_gram4_checked : box26277_7_gram4.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box26277_7_gram4_run (by decide +kernel)

private def box26277_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram3_right.bind (run row26277Orientation.signs 3 0xb175b1407140))).map Grid.toRows)
private def box26277_7_gram5_run0 : Option (Grid 12) := box26277_7_gram5_run0Rows.map Grid.ofRows
private theorem box26277_7_gram5_run0_eq : (box26277_7_gram3_right.bind (run row26277Orientation.signs 3 0xb175b1407140)) = box26277_7_gram5_run0 := by decide +kernel

private theorem box26277_7_gram5_run : box26277_7_gram3_right.bind (run row26277Orientation.signs 3 0xb175b1407140) = box26277_7_gram5_run0 :=
  box26277_7_gram5_run0_eq

def box26277_7_gram5 : Tree 12 := .close 3 0xb175b1407140
private theorem box26277_7_gram5_checked : box26277_7_gram5.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box26277_7_gram5_run (by decide +kernel)

def box26277_7_gram3 : Tree 12 := .split 10 0xb041b175b54154707140b17571b470b4b140b130 0 7 (73414356876640) box26277_7_gram4 box26277_7_gram5
private theorem box26277_7_gram3_checked : box26277_7_gram3.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box26277_7_gram3_run box26277_7_gram3_left_eq box26277_7_gram3_right_eq box26277_7_gram4_checked box26277_7_gram5_checked

def box26277_7_gram1 : Tree 12 := .split 8 0xb273b073b375b175b540b340b0737140 0 11 (5216199474980) box26277_7_gram2 box26277_7_gram3
theorem box26277_7_gram1_checked : box26277_7_gram1.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box26277_7_gram1_run box26277_7_gram1_left_eq box26277_7_gram1_right_eq box26277_7_gram2_checked box26277_7_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
