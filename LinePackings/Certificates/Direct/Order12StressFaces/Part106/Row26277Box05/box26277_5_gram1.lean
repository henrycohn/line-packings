module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box05.Bounds

/-! # Gram checks for row 26277 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26277_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram0_left.bind (run row26277Orientation.signs 11 0xb043b375b175b540b043b375b540b340b043714070b4))).map Grid.toRows)
private def box26277_5_gram1_run0 : Option (Grid 12) := box26277_5_gram1_run0Rows.map Grid.ofRows
private theorem box26277_5_gram1_run0_eq : (box26277_5_gram0_left.bind (run row26277Orientation.signs 11 0xb043b375b175b540b043b375b540b340b043714070b4)) = box26277_5_gram1_run0 := by decide +kernel

private theorem box26277_5_gram1_run : box26277_5_gram0_left.bind (run row26277Orientation.signs 11 0xb043b375b175b540b043b375b540b340b043714070b4) = box26277_5_gram1_run0 :=
  box26277_5_gram1_run0_eq

private def box26277_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram1_run0 0 0 0 11 (5079186074644) false).map Grid.toRows)
private def box26277_5_gram1_left : Option (Grid 12) := box26277_5_gram1_leftRows.map Grid.ofRows
private theorem box26277_5_gram1_left_eq : splitChild? row26277Orientation.signs box26277_5_gram1_run0 0 0 0 11 (5079186074644) false = box26277_5_gram1_left := by decide +kernel

private def box26277_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_5_gram1_run0 0 0 0 11 (5079186074644) true).map Grid.toRows)
private def box26277_5_gram1_right : Option (Grid 12) := box26277_5_gram1_rightRows.map Grid.ofRows
private theorem box26277_5_gram1_right_eq : splitChild? row26277Orientation.signs box26277_5_gram1_run0 0 0 0 11 (5079186074644) true = box26277_5_gram1_right := by decide +kernel

private def box26277_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120))).map Grid.toRows)
private def box26277_5_gram2_run0 : Option (Grid 12) := box26277_5_gram2_run0Rows.map Grid.ofRows
private theorem box26277_5_gram2_run0_eq : (box26277_5_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120)) = box26277_5_gram2_run0 := by decide +kernel

private theorem box26277_5_gram2_run : box26277_5_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120) = box26277_5_gram2_run0 :=
  box26277_5_gram2_run0_eq

def box26277_5_gram2 : Tree 12 := .close 8 0xb054504354b1b04154b0b470b140b120
private theorem box26277_5_gram2_checked : box26277_5_gram2.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box26277_5_gram2_run (by decide +kernel)

private def box26277_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram1_right.bind (run row26277Orientation.signs 32 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b5415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b140714050b7b17571b470b4b541b0415470b14050b7b17571b470b4b541b0415470b140714050b7b17570b4b541b041b17571b4b541b140b130))).map Grid.toRows)
private def box26277_5_gram3_run0 : Option (Grid 12) := box26277_5_gram3_run0Rows.map Grid.ofRows
private theorem box26277_5_gram3_run0_eq : (box26277_5_gram1_right.bind (run row26277Orientation.signs 32 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b5415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b140714050b7b17571b470b4b541b0415470b14050b7b17571b470b4b541b0415470b140714050b7b17570b4b541b041b17571b4b541b140b130)) = box26277_5_gram3_run0 := by decide +kernel

private def box26277_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram3_run0.bind (run row26277Orientation.signs 32 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b5415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4))).map Grid.toRows)
private def box26277_5_gram3_run32 : Option (Grid 12) := box26277_5_gram3_run32Rows.map Grid.ofRows
private theorem box26277_5_gram3_run32_eq : (box26277_5_gram3_run0.bind (run row26277Orientation.signs 32 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b5415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4)) = box26277_5_gram3_run32 := by decide +kernel

private def box26277_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_5_gram3_run32.bind (run row26277Orientation.signs 10 0xb410b17571b4b541b0415470b1407140b41050b7))).map Grid.toRows)
private def box26277_5_gram3_run64 : Option (Grid 12) := box26277_5_gram3_run64Rows.map Grid.ofRows
private theorem box26277_5_gram3_run64_eq : (box26277_5_gram3_run32.bind (run row26277Orientation.signs 10 0xb410b17571b4b541b0415470b1407140b41050b7)) = box26277_5_gram3_run64 := by decide +kernel

private theorem box26277_5_gram3_run : box26277_5_gram1_right.bind (run row26277Orientation.signs 74 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b5415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b140714050b7b17571b470b4b541b0415470b14050b7b17571b470b4b541b0415470b140714050b7b17570b4b541b041b17571b4b541b140b130) = box26277_5_gram3_run64 :=
  run_from_eq row26277Orientation.signs 32 42 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b5415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b140714050b7b17571b470b4b541b0415470b14050b7b17571b470b4b541b0415470b140714050b7b17570b4b541b041b17571b4b541b140b130 box26277_5_gram3_run0_eq (run_from_eq row26277Orientation.signs 32 10 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b5415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4 box26277_5_gram3_run32_eq (box26277_5_gram3_run64_eq))

def box26277_5_gram3 : Tree 12 := .close 74 0xb410b17571b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b5415470b1407140b41050b7b17571b470b4b541b0415470b1407140b41050b7b17571b470b4b541b0415470b140714050b7b17571b470b4b541b0415470b14050b7b17571b470b4b541b0415470b140714050b7b17570b4b541b041b17571b4b541b140b130
private theorem box26277_5_gram3_checked : box26277_5_gram3.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box26277_5_gram3_run (by decide +kernel)

def box26277_5_gram1 : Tree 12 := .split 11 0xb043b375b175b540b043b375b540b340b043714070b4 0 11 (5079186074644) box26277_5_gram2 box26277_5_gram3
theorem box26277_5_gram1_checked : box26277_5_gram1.checkToFrom row26277Orientation.signs (fun _ => false) box26277_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box26277_5_gram1_run box26277_5_gram1_left_eq box26277_5_gram1_right_eq box26277_5_gram2_checked box26277_5_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
