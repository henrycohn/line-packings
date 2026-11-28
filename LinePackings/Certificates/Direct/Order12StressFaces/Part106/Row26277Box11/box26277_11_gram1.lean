module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box11.Bounds

/-! # Gram checks for row 26277 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26277_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram0_left.bind (run row26277Orientation.signs 5 0xb175714070b4b540b340))).map Grid.toRows)
private def box26277_11_gram1_run0 : Option (Grid 12) := box26277_11_gram1_run0Rows.map Grid.ofRows
private theorem box26277_11_gram1_run0_eq : (box26277_11_gram0_left.bind (run row26277Orientation.signs 5 0xb175714070b4b540b340)) = box26277_11_gram1_run0 := by decide +kernel

private theorem box26277_11_gram1_run : box26277_11_gram0_left.bind (run row26277Orientation.signs 5 0xb175714070b4b540b340) = box26277_11_gram1_run0 :=
  box26277_11_gram1_run0_eq

private def box26277_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram1_run0 0 0 0 11 (12179461131458) false).map Grid.toRows)
private def box26277_11_gram1_left : Option (Grid 12) := box26277_11_gram1_leftRows.map Grid.ofRows
private theorem box26277_11_gram1_left_eq : splitChild? row26277Orientation.signs box26277_11_gram1_run0 0 0 0 11 (12179461131458) false = box26277_11_gram1_left := by decide +kernel

private def box26277_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram1_run0 0 0 0 11 (12179461131458) true).map Grid.toRows)
private def box26277_11_gram1_right : Option (Grid 12) := box26277_11_gram1_rightRows.map Grid.ofRows
private theorem box26277_11_gram1_right_eq : splitChild? row26277Orientation.signs box26277_11_gram1_run0 0 0 0 11 (12179461131458) true = box26277_11_gram1_right := by decide +kernel

private def box26277_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram1_left.bind (run row26277Orientation.signs 9 0xb054504354b1b451b04154b0b470b140b120))).map Grid.toRows)
private def box26277_11_gram2_run0 : Option (Grid 12) := box26277_11_gram2_run0Rows.map Grid.ofRows
private theorem box26277_11_gram2_run0_eq : (box26277_11_gram1_left.bind (run row26277Orientation.signs 9 0xb054504354b1b451b04154b0b470b140b120)) = box26277_11_gram2_run0 := by decide +kernel

private theorem box26277_11_gram2_run : box26277_11_gram1_left.bind (run row26277Orientation.signs 9 0xb054504354b1b451b04154b0b470b140b120) = box26277_11_gram2_run0 :=
  box26277_11_gram2_run0_eq

def box26277_11_gram2 : Tree 12 := .close 9 0xb054504354b1b451b04154b0b470b140b120
private theorem box26277_11_gram2_checked : box26277_11_gram2.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box26277_11_gram2_run (by decide +kernel)

private def box26277_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram1_right.bind (run row26277Orientation.signs 11 0xb041b17571b4b541b140b041b17571b4b541b140b130))).map Grid.toRows)
private def box26277_11_gram3_run0 : Option (Grid 12) := box26277_11_gram3_run0Rows.map Grid.ofRows
private theorem box26277_11_gram3_run0_eq : (box26277_11_gram1_right.bind (run row26277Orientation.signs 11 0xb041b17571b4b541b140b041b17571b4b541b140b130)) = box26277_11_gram3_run0 := by decide +kernel

private theorem box26277_11_gram3_run : box26277_11_gram1_right.bind (run row26277Orientation.signs 11 0xb041b17571b4b541b140b041b17571b4b541b140b130) = box26277_11_gram3_run0 :=
  box26277_11_gram3_run0_eq

private def box26277_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram3_run0 0 0 0 7 (76851542423860) false).map Grid.toRows)
private def box26277_11_gram3_left : Option (Grid 12) := box26277_11_gram3_leftRows.map Grid.ofRows
private theorem box26277_11_gram3_left_eq : splitChild? row26277Orientation.signs box26277_11_gram3_run0 0 0 0 7 (76851542423860) false = box26277_11_gram3_left := by decide +kernel

private def box26277_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram3_run0 0 0 0 7 (76851542423860) true).map Grid.toRows)
private def box26277_11_gram3_right : Option (Grid 12) := box26277_11_gram3_rightRows.map Grid.ofRows
private theorem box26277_11_gram3_right_eq : splitChild? row26277Orientation.signs box26277_11_gram3_run0 0 0 0 7 (76851542423860) true = box26277_11_gram3_right := by decide +kernel

private def box26277_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram3_left.bind (run row26277Orientation.signs 14 0x705454b150b1b541b0415470b140b410541050b7b175b541b1407140))).map Grid.toRows)
private def box26277_11_gram4_run0 : Option (Grid 12) := box26277_11_gram4_run0Rows.map Grid.ofRows
private theorem box26277_11_gram4_run0_eq : (box26277_11_gram3_left.bind (run row26277Orientation.signs 14 0x705454b150b1b541b0415470b140b410541050b7b175b541b1407140)) = box26277_11_gram4_run0 := by decide +kernel

private theorem box26277_11_gram4_run : box26277_11_gram3_left.bind (run row26277Orientation.signs 14 0x705454b150b1b541b0415470b140b410541050b7b175b541b1407140) = box26277_11_gram4_run0 :=
  box26277_11_gram4_run0_eq

def box26277_11_gram4 : Tree 12 := .close 14 0x705454b150b1b541b0415470b140b410541050b7b175b541b1407140
private theorem box26277_11_gram4_checked : box26277_11_gram4.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box26277_11_gram4_run (by decide +kernel)

private def box26277_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram3_right.bind (run row26277Orientation.signs 9 0x41b771b5b17571b4b541b4705470b1407140))).map Grid.toRows)
private def box26277_11_gram5_run0 : Option (Grid 12) := box26277_11_gram5_run0Rows.map Grid.ofRows
private theorem box26277_11_gram5_run0_eq : (box26277_11_gram3_right.bind (run row26277Orientation.signs 9 0x41b771b5b17571b4b541b4705470b1407140)) = box26277_11_gram5_run0 := by decide +kernel

private theorem box26277_11_gram5_run : box26277_11_gram3_right.bind (run row26277Orientation.signs 9 0x41b771b5b17571b4b541b4705470b1407140) = box26277_11_gram5_run0 :=
  box26277_11_gram5_run0_eq

def box26277_11_gram5 : Tree 12 := .close 9 0x41b771b5b17571b4b541b4705470b1407140
private theorem box26277_11_gram5_checked : box26277_11_gram5.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box26277_11_gram5_run (by decide +kernel)

def box26277_11_gram3 : Tree 12 := .split 11 0xb041b17571b4b541b140b041b17571b4b541b140b130 0 7 (76851542423860) box26277_11_gram4 box26277_11_gram5
private theorem box26277_11_gram3_checked : box26277_11_gram3.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box26277_11_gram3_run box26277_11_gram3_left_eq box26277_11_gram3_right_eq box26277_11_gram4_checked box26277_11_gram5_checked

def box26277_11_gram1 : Tree 12 := .split 5 0xb175714070b4b540b340 0 11 (12179461131458) box26277_11_gram2 box26277_11_gram3
theorem box26277_11_gram1_checked : box26277_11_gram1.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box26277_11_gram1_run box26277_11_gram1_left_eq box26277_11_gram1_right_eq box26277_11_gram2_checked box26277_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
