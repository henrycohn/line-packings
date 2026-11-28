module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box02.Bounds

/-! # Gram checks for row 27923 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram0_left.bind (run row27923Orientation.signs 2 0x71307041))).map Grid.toRows)
private def box27923_2_gram1_run0 : Option (Grid 12) := box27923_2_gram1_run0Rows.map Grid.ofRows
private theorem box27923_2_gram1_run0_eq : (box27923_2_gram0_left.bind (run row27923Orientation.signs 2 0x71307041)) = box27923_2_gram1_run0 := by decide +kernel

private theorem box27923_2_gram1_run : box27923_2_gram0_left.bind (run row27923Orientation.signs 2 0x71307041) = box27923_2_gram1_run0 :=
  box27923_2_gram1_run0_eq

private def box27923_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram1_run0 0 0 3 7 (84372071608004) false).map Grid.toRows)
private def box27923_2_gram1_left : Option (Grid 12) := box27923_2_gram1_leftRows.map Grid.ofRows
private theorem box27923_2_gram1_left_eq : splitChild? row27923Orientation.signs box27923_2_gram1_run0 0 0 3 7 (84372071608004) false = box27923_2_gram1_left := by decide +kernel

private def box27923_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram1_run0 0 0 3 7 (84372071608004) true).map Grid.toRows)
private def box27923_2_gram1_right : Option (Grid 12) := box27923_2_gram1_rightRows.map Grid.ofRows
private theorem box27923_2_gram1_right_eq : splitChild? row27923Orientation.signs box27923_2_gram1_run0 0 0 3 7 (84372071608004) true = box27923_2_gram1_right := by decide +kernel

private def box27923_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram1_left.bind (run row27923Orientation.signs 19 0xb051b0315021b1302130b310b1757193b783b1523271b051b031502173b821b5b175b783b753))).map Grid.toRows)
private def box27923_2_gram2_run0 : Option (Grid 12) := box27923_2_gram2_run0Rows.map Grid.ofRows
private theorem box27923_2_gram2_run0_eq : (box27923_2_gram1_left.bind (run row27923Orientation.signs 19 0xb051b0315021b1302130b310b1757193b783b1523271b051b031502173b821b5b175b783b753)) = box27923_2_gram2_run0 := by decide +kernel

private theorem box27923_2_gram2_run : box27923_2_gram1_left.bind (run row27923Orientation.signs 19 0xb051b0315021b1302130b310b1757193b783b1523271b051b031502173b821b5b175b783b753) = box27923_2_gram2_run0 :=
  box27923_2_gram2_run0_eq

def box27923_2_gram2 : Tree 12 := .close 19 0xb051b0315021b1302130b310b1757193b783b1523271b051b031502173b821b5b175b783b753
private theorem box27923_2_gram2_checked : box27923_2_gram2.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27923_2_gram2_run (by decide +kernel)

private def box27923_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram1_right.bind (run row27923Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27923_2_gram3_run0 : Option (Grid 12) := box27923_2_gram3_run0Rows.map Grid.ofRows
private theorem box27923_2_gram3_run0_eq : (box27923_2_gram1_right.bind (run row27923Orientation.signs 2 0x31203271)) = box27923_2_gram3_run0 := by decide +kernel

private theorem box27923_2_gram3_run : box27923_2_gram1_right.bind (run row27923Orientation.signs 2 0x31203271) = box27923_2_gram3_run0 :=
  box27923_2_gram3_run0_eq

def box27923_2_gram3 : Tree 12 := .close 2 0x31203271
private theorem box27923_2_gram3_checked : box27923_2_gram3.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27923_2_gram3_run (by decide +kernel)

def box27923_2_gram1 : Tree 12 := .split 2 0x71307041 3 7 (84372071608004) box27923_2_gram2 box27923_2_gram3
theorem box27923_2_gram1_checked : box27923_2_gram1.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27923_2_gram1_run box27923_2_gram1_left_eq box27923_2_gram1_right_eq box27923_2_gram2_checked box27923_2_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
