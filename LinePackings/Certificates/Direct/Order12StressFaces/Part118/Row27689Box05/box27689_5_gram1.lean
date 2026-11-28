module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box05.Bounds

/-! # Gram checks for row 27689 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram0_left.bind (run row27689Orientation.signs 4 0x75a885a752a37531))).map Grid.toRows)
private def box27689_5_gram1_run0 : Option (Grid 12) := box27689_5_gram1_run0Rows.map Grid.ofRows
private theorem box27689_5_gram1_run0_eq : (box27689_5_gram0_left.bind (run row27689Orientation.signs 4 0x75a885a752a37531)) = box27689_5_gram1_run0 := by decide +kernel

private theorem box27689_5_gram1_run : box27689_5_gram0_left.bind (run row27689Orientation.signs 4 0x75a885a752a37531) = box27689_5_gram1_run0 :=
  box27689_5_gram1_run0_eq

private def box27689_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram1_run0 0 0 3 7 (86891009455343) false).map Grid.toRows)
private def box27689_5_gram1_left : Option (Grid 12) := box27689_5_gram1_leftRows.map Grid.ofRows
private theorem box27689_5_gram1_left_eq : splitChild? row27689Orientation.signs box27689_5_gram1_run0 0 0 3 7 (86891009455343) false = box27689_5_gram1_left := by decide +kernel

private def box27689_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_5_gram1_run0 0 0 3 7 (86891009455343) true).map Grid.toRows)
private def box27689_5_gram1_right : Option (Grid 12) := box27689_5_gram1_rightRows.map Grid.ofRows
private theorem box27689_5_gram1_right_eq : splitChild? row27689Orientation.signs box27689_5_gram1_run0 0 0 3 7 (86891009455343) true = box27689_5_gram1_right := by decide +kernel

private def box27689_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram1_left.bind (run row27689Orientation.signs 22 0xb18771b4b174b490b07373517031403143b9b387b187b485437575a3b083b57371535481735185a7b37575a3))).map Grid.toRows)
private def box27689_5_gram2_run0 : Option (Grid 12) := box27689_5_gram2_run0Rows.map Grid.ofRows
private theorem box27689_5_gram2_run0_eq : (box27689_5_gram1_left.bind (run row27689Orientation.signs 22 0xb18771b4b174b490b07373517031403143b9b387b187b485437575a3b083b57371535481735185a7b37575a3)) = box27689_5_gram2_run0 := by decide +kernel

private theorem box27689_5_gram2_run : box27689_5_gram1_left.bind (run row27689Orientation.signs 22 0xb18771b4b174b490b07373517031403143b9b387b187b485437575a3b083b57371535481735185a7b37575a3) = box27689_5_gram2_run0 :=
  box27689_5_gram2_run0_eq

def box27689_5_gram2 : Tree 12 := .close 22 0xb18771b4b174b490b07373517031403143b9b387b187b485437575a3b083b57371535481735185a7b37575a3
private theorem box27689_5_gram2_checked : box27689_5_gram2.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27689_5_gram2_run (by decide +kernel)

private def box27689_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_5_gram1_right.bind (run row27689Orientation.signs 2 0x70527531))).map Grid.toRows)
private def box27689_5_gram3_run0 : Option (Grid 12) := box27689_5_gram3_run0Rows.map Grid.ofRows
private theorem box27689_5_gram3_run0_eq : (box27689_5_gram1_right.bind (run row27689Orientation.signs 2 0x70527531)) = box27689_5_gram3_run0 := by decide +kernel

private theorem box27689_5_gram3_run : box27689_5_gram1_right.bind (run row27689Orientation.signs 2 0x70527531) = box27689_5_gram3_run0 :=
  box27689_5_gram3_run0_eq

def box27689_5_gram3 : Tree 12 := .close 2 0x70527531
private theorem box27689_5_gram3_checked : box27689_5_gram3.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box27689_5_gram3_run (by decide +kernel)

def box27689_5_gram1 : Tree 12 := .split 4 0x75a885a752a37531 3 7 (86891009455343) box27689_5_gram2 box27689_5_gram3
theorem box27689_5_gram1_checked : box27689_5_gram1.checkToFrom row27689Orientation.signs (fun _ => false) box27689_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27689_5_gram1_run box27689_5_gram1_left_eq box27689_5_gram1_right_eq box27689_5_gram2_checked box27689_5_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
