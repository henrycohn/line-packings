module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box11.Bounds

/-! # Gram checks for row 21109 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram0_left.bind (run row21109Orientation.signs 16 0x213032102153213032102153904191302130321090b7b087908770542153b072))).map Grid.toRows)
private def box21109_11_gram1_run0 : Option (Grid 12) := box21109_11_gram1_run0Rows.map Grid.ofRows
private theorem box21109_11_gram1_run0_eq : (box21109_11_gram0_left.bind (run row21109Orientation.signs 16 0x213032102153213032102153904191302130321090b7b087908770542153b072)) = box21109_11_gram1_run0 := by decide +kernel

private theorem box21109_11_gram1_run : box21109_11_gram0_left.bind (run row21109Orientation.signs 16 0x213032102153213032102153904191302130321090b7b087908770542153b072) = box21109_11_gram1_run0 :=
  box21109_11_gram1_run0_eq

private def box21109_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram1_run0 0 0 1 2 (87413832808190) false).map Grid.toRows)
private def box21109_11_gram1_left : Option (Grid 12) := box21109_11_gram1_leftRows.map Grid.ofRows
private theorem box21109_11_gram1_left_eq : splitChild? row21109Orientation.signs box21109_11_gram1_run0 0 0 1 2 (87413832808190) false = box21109_11_gram1_left := by decide +kernel

private def box21109_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram1_run0 0 0 1 2 (87413832808190) true).map Grid.toRows)
private def box21109_11_gram1_right : Option (Grid 12) := box21109_11_gram1_rightRows.map Grid.ofRows
private theorem box21109_11_gram1_right_eq : splitChild? row21109Orientation.signs box21109_11_gram1_run0 0 0 1 2 (87413832808190) true = box21109_11_gram1_right := by decide +kernel

private def box21109_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram1_left.bind (run row21109Orientation.signs 22 0x4372423174907390934032102175709490747054745342537152532174507540738521533251543153215021))).map Grid.toRows)
private def box21109_11_gram2_run0 : Option (Grid 12) := box21109_11_gram2_run0Rows.map Grid.ofRows
private theorem box21109_11_gram2_run0_eq : (box21109_11_gram1_left.bind (run row21109Orientation.signs 22 0x4372423174907390934032102175709490747054745342537152532174507540738521533251543153215021)) = box21109_11_gram2_run0 := by decide +kernel

private theorem box21109_11_gram2_run : box21109_11_gram1_left.bind (run row21109Orientation.signs 22 0x4372423174907390934032102175709490747054745342537152532174507540738521533251543153215021) = box21109_11_gram2_run0 :=
  box21109_11_gram2_run0_eq

def box21109_11_gram2 : Tree 12 := .close 22 0x4372423174907390934032102175709490747054745342537152532174507540738521533251543153215021
private theorem box21109_11_gram2_checked : box21109_11_gram2.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box21109_11_gram2_run (by decide +kernel)

private def box21109_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram1_right.bind (run row21109Orientation.signs 15 0x732173909370713021307320731032109073713270327130213073203210))).map Grid.toRows)
private def box21109_11_gram3_run0 : Option (Grid 12) := box21109_11_gram3_run0Rows.map Grid.ofRows
private theorem box21109_11_gram3_run0_eq : (box21109_11_gram1_right.bind (run row21109Orientation.signs 15 0x732173909370713021307320731032109073713270327130213073203210)) = box21109_11_gram3_run0 := by decide +kernel

private theorem box21109_11_gram3_run : box21109_11_gram1_right.bind (run row21109Orientation.signs 15 0x732173909370713021307320731032109073713270327130213073203210) = box21109_11_gram3_run0 :=
  box21109_11_gram3_run0_eq

def box21109_11_gram3 : Tree 12 := .close 15 0x732173909370713021307320731032109073713270327130213073203210
private theorem box21109_11_gram3_checked : box21109_11_gram3.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box21109_11_gram3_run (by decide +kernel)

def box21109_11_gram1 : Tree 12 := .split 16 0x213032102153213032102153904191302130321090b7b087908770542153b072 1 2 (87413832808190) box21109_11_gram2 box21109_11_gram3
theorem box21109_11_gram1_checked : box21109_11_gram1.checkToFrom row21109Orientation.signs (fun _ => false) box21109_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box21109_11_gram1_run box21109_11_gram1_left_eq box21109_11_gram1_right_eq box21109_11_gram2_checked box21109_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
