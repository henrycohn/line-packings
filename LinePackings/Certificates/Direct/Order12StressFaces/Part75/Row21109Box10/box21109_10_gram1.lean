module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box10.Bounds

/-! # Gram checks for row 21109 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram0_left.bind (run row21109Orientation.signs 19 0x21303210215321303210213032102153904191302130321090b7b087908770542153b0723210))).map Grid.toRows)
private def box21109_10_gram1_run0 : Option (Grid 12) := box21109_10_gram1_run0Rows.map Grid.ofRows
private theorem box21109_10_gram1_run0_eq : (box21109_10_gram0_left.bind (run row21109Orientation.signs 19 0x21303210215321303210213032102153904191302130321090b7b087908770542153b0723210)) = box21109_10_gram1_run0 := by decide +kernel

private theorem box21109_10_gram1_run : box21109_10_gram0_left.bind (run row21109Orientation.signs 19 0x21303210215321303210213032102153904191302130321090b7b087908770542153b0723210) = box21109_10_gram1_run0 :=
  box21109_10_gram1_run0_eq

private def box21109_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram1_run0 0 0 1 2 (86627610970558) false).map Grid.toRows)
private def box21109_10_gram1_left : Option (Grid 12) := box21109_10_gram1_leftRows.map Grid.ofRows
private theorem box21109_10_gram1_left_eq : splitChild? row21109Orientation.signs box21109_10_gram1_run0 0 0 1 2 (86627610970558) false = box21109_10_gram1_left := by decide +kernel

private def box21109_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_10_gram1_run0 0 0 1 2 (86627610970558) true).map Grid.toRows)
private def box21109_10_gram1_right : Option (Grid 12) := box21109_10_gram1_rightRows.map Grid.ofRows
private theorem box21109_10_gram1_right_eq : splitChild? row21109Orientation.signs box21109_10_gram1_run0 0 0 1 2 (86627610970558) true = box21109_10_gram1_right := by decide +kernel

private def box21109_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram1_left.bind (run row21109Orientation.signs 8 0x70949074749074507054543153215021))).map Grid.toRows)
private def box21109_10_gram2_run0 : Option (Grid 12) := box21109_10_gram2_run0Rows.map Grid.ofRows
private theorem box21109_10_gram2_run0_eq : (box21109_10_gram1_left.bind (run row21109Orientation.signs 8 0x70949074749074507054543153215021)) = box21109_10_gram2_run0 := by decide +kernel

private theorem box21109_10_gram2_run : box21109_10_gram1_left.bind (run row21109Orientation.signs 8 0x70949074749074507054543153215021) = box21109_10_gram2_run0 :=
  box21109_10_gram2_run0_eq

def box21109_10_gram2 : Tree 12 := .close 8 0x70949074749074507054543153215021
private theorem box21109_10_gram2_checked : box21109_10_gram2.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box21109_10_gram2_run (by decide +kernel)

private def box21109_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_10_gram1_right.bind (run row21109Orientation.signs 12 0x723173909370934071307320321090737032213073203210))).map Grid.toRows)
private def box21109_10_gram3_run0 : Option (Grid 12) := box21109_10_gram3_run0Rows.map Grid.ofRows
private theorem box21109_10_gram3_run0_eq : (box21109_10_gram1_right.bind (run row21109Orientation.signs 12 0x723173909370934071307320321090737032213073203210)) = box21109_10_gram3_run0 := by decide +kernel

private theorem box21109_10_gram3_run : box21109_10_gram1_right.bind (run row21109Orientation.signs 12 0x723173909370934071307320321090737032213073203210) = box21109_10_gram3_run0 :=
  box21109_10_gram3_run0_eq

def box21109_10_gram3 : Tree 12 := .close 12 0x723173909370934071307320321090737032213073203210
private theorem box21109_10_gram3_checked : box21109_10_gram3.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box21109_10_gram3_run (by decide +kernel)

def box21109_10_gram1 : Tree 12 := .split 19 0x21303210215321303210213032102153904191302130321090b7b087908770542153b0723210 1 2 (86627610970558) box21109_10_gram2 box21109_10_gram3
theorem box21109_10_gram1_checked : box21109_10_gram1.checkToFrom row21109Orientation.signs (fun _ => false) box21109_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box21109_10_gram1_run box21109_10_gram1_left_eq box21109_10_gram1_right_eq box21109_10_gram2_checked box21109_10_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
