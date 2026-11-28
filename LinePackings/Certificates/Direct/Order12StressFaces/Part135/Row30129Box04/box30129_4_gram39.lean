module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.Bounds

/-! # Gram checks for row 30129 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram3_right.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_4_gram39_run0 : Option (Grid 12) := box30129_4_gram39_run0Rows.map Grid.ofRows
private theorem box30129_4_gram39_run0_eq : (box30129_4_gram3_right.bind (run row30129Orientation.signs 1 0x8652)) = box30129_4_gram39_run0 := by decide +kernel

private theorem box30129_4_gram39_run : box30129_4_gram3_right.bind (run row30129Orientation.signs 1 0x8652) = box30129_4_gram39_run0 :=
  box30129_4_gram39_run0_eq

private def box30129_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram39_run0 0 0 4 5 (68282247473649) false).map Grid.toRows)
private def box30129_4_gram39_left : Option (Grid 12) := box30129_4_gram39_leftRows.map Grid.ofRows
private theorem box30129_4_gram39_left_eq : splitChild? row30129Orientation.signs box30129_4_gram39_run0 0 0 4 5 (68282247473649) false = box30129_4_gram39_left := by decide +kernel

private def box30129_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram39_run0 0 0 4 5 (68282247473649) true).map Grid.toRows)
private def box30129_4_gram39_right : Option (Grid 12) := box30129_4_gram39_rightRows.map Grid.ofRows
private theorem box30129_4_gram39_right_eq : splitChild? row30129Orientation.signs box30129_4_gram39_run0 0 0 4 5 (68282247473649) true = box30129_4_gram39_right := by decide +kernel

private def box30129_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram39_left.bind (run row30129Orientation.signs 9 0xb784b754875474b954b9b495b4857594b754))).map Grid.toRows)
private def box30129_4_gram40_run0 : Option (Grid 12) := box30129_4_gram40_run0Rows.map Grid.ofRows
private theorem box30129_4_gram40_run0_eq : (box30129_4_gram39_left.bind (run row30129Orientation.signs 9 0xb784b754875474b954b9b495b4857594b754)) = box30129_4_gram40_run0 := by decide +kernel

private theorem box30129_4_gram40_run : box30129_4_gram39_left.bind (run row30129Orientation.signs 9 0xb784b754875474b954b9b495b4857594b754) = box30129_4_gram40_run0 :=
  box30129_4_gram40_run0_eq

def box30129_4_gram40 : Tree 12 := .close 9 0xb784b754875474b954b9b495b4857594b754
private theorem box30129_4_gram40_checked : box30129_4_gram40.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram40_run (by decide +kernel)

private theorem box30129_4_gram41_run : box30129_4_gram39_right.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram39_right :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram39_right

private def box30129_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram39_right 0 0 2 8 (-167661301163099) false).map Grid.toRows)
private def box30129_4_gram41_left : Option (Grid 12) := box30129_4_gram41_leftRows.map Grid.ofRows
private theorem box30129_4_gram41_left_eq : splitChild? row30129Orientation.signs box30129_4_gram39_right 0 0 2 8 (-167661301163099) false = box30129_4_gram41_left := by decide +kernel

private def box30129_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram39_right 0 0 2 8 (-167661301163099) true).map Grid.toRows)
private def box30129_4_gram41_right : Option (Grid 12) := box30129_4_gram41_rightRows.map Grid.ofRows
private theorem box30129_4_gram41_right_eq : splitChild? row30129Orientation.signs box30129_4_gram39_right 0 0 2 8 (-167661301163099) true = box30129_4_gram41_right := by decide +kernel

private def box30129_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram41_left.bind (run row30129Orientation.signs 4 0x856265b885628652))).map Grid.toRows)
private def box30129_4_gram42_run0 : Option (Grid 12) := box30129_4_gram42_run0Rows.map Grid.ofRows
private theorem box30129_4_gram42_run0_eq : (box30129_4_gram41_left.bind (run row30129Orientation.signs 4 0x856265b885628652)) = box30129_4_gram42_run0 := by decide +kernel

private theorem box30129_4_gram42_run : box30129_4_gram41_left.bind (run row30129Orientation.signs 4 0x856265b885628652) = box30129_4_gram42_run0 :=
  box30129_4_gram42_run0_eq

def box30129_4_gram42 : Tree 12 := .close 4 0x856265b885628652
private theorem box30129_4_gram42_checked : box30129_4_gram42.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram41_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram42_run (by decide +kernel)

private def box30129_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram41_right.bind (run row30129Orientation.signs 17 0x865265b88562865286b565828562865286b565828562865286b56582865286b56582))).map Grid.toRows)
private def box30129_4_gram43_run0 : Option (Grid 12) := box30129_4_gram43_run0Rows.map Grid.ofRows
private theorem box30129_4_gram43_run0_eq : (box30129_4_gram41_right.bind (run row30129Orientation.signs 17 0x865265b88562865286b565828562865286b565828562865286b56582865286b56582)) = box30129_4_gram43_run0 := by decide +kernel

private theorem box30129_4_gram43_run : box30129_4_gram41_right.bind (run row30129Orientation.signs 17 0x865265b88562865286b565828562865286b565828562865286b56582865286b56582) = box30129_4_gram43_run0 :=
  box30129_4_gram43_run0_eq

def box30129_4_gram43 : Tree 12 := .close 17 0x865265b88562865286b565828562865286b565828562865286b56582865286b56582
private theorem box30129_4_gram43_checked : box30129_4_gram43.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram43_run (by decide +kernel)

def box30129_4_gram41 : Tree 12 := .split 0 0x0 2 8 (-167661301163099) box30129_4_gram42 box30129_4_gram43
private theorem box30129_4_gram41_checked : box30129_4_gram41.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram41_run box30129_4_gram41_left_eq box30129_4_gram41_right_eq box30129_4_gram42_checked box30129_4_gram43_checked

def box30129_4_gram39 : Tree 12 := .split 1 0x8652 4 5 (68282247473649) box30129_4_gram40 box30129_4_gram41
theorem box30129_4_gram39_checked : box30129_4_gram39.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram39_run box30129_4_gram39_left_eq box30129_4_gram39_right_eq box30129_4_gram40_checked box30129_4_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
