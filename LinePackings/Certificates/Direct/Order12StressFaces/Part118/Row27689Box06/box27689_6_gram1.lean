module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box06.Bounds

/-! # Gram checks for row 27689 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram0_left.bind (run row27689Orientation.signs 7 0x321075a821b785a7b18770417531))).map Grid.toRows)
private def box27689_6_gram1_run0 : Option (Grid 12) := box27689_6_gram1_run0Rows.map Grid.ofRows
private theorem box27689_6_gram1_run0_eq : (box27689_6_gram0_left.bind (run row27689Orientation.signs 7 0x321075a821b785a7b18770417531)) = box27689_6_gram1_run0 := by decide +kernel

private theorem box27689_6_gram1_run : box27689_6_gram0_left.bind (run row27689Orientation.signs 7 0x321075a821b785a7b18770417531) = box27689_6_gram1_run0 :=
  box27689_6_gram1_run0_eq

private def box27689_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram1_run0 0 0 3 7 (86770456846576) false).map Grid.toRows)
private def box27689_6_gram1_left : Option (Grid 12) := box27689_6_gram1_leftRows.map Grid.ofRows
private theorem box27689_6_gram1_left_eq : splitChild? row27689Orientation.signs box27689_6_gram1_run0 0 0 3 7 (86770456846576) false = box27689_6_gram1_left := by decide +kernel

private def box27689_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_6_gram1_run0 0 0 3 7 (86770456846576) true).map Grid.toRows)
private def box27689_6_gram1_right : Option (Grid 12) := box27689_6_gram1_rightRows.map Grid.ofRows
private theorem box27689_6_gram1_right_eq : splitChild? row27689Orientation.signs box27689_6_gram1_run0 0 0 3 7 (86770456846576) true = box27689_6_gram1_right := by decide +kernel

private def box27689_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram1_left.bind (run row27689Orientation.signs 27 0xb174b490b187b083b07371535371735180517031403143b985a7b387b485437575a3b57350737153b07254717351713085a7b37575a3))).map Grid.toRows)
private def box27689_6_gram2_run0 : Option (Grid 12) := box27689_6_gram2_run0Rows.map Grid.ofRows
private theorem box27689_6_gram2_run0_eq : (box27689_6_gram1_left.bind (run row27689Orientation.signs 27 0xb174b490b187b083b07371535371735180517031403143b985a7b387b485437575a3b57350737153b07254717351713085a7b37575a3)) = box27689_6_gram2_run0 := by decide +kernel

private theorem box27689_6_gram2_run : box27689_6_gram1_left.bind (run row27689Orientation.signs 27 0xb174b490b187b083b07371535371735180517031403143b985a7b387b485437575a3b57350737153b07254717351713085a7b37575a3) = box27689_6_gram2_run0 :=
  box27689_6_gram2_run0_eq

def box27689_6_gram2 : Tree 12 := .close 27 0xb174b490b187b083b07371535371735180517031403143b985a7b387b485437575a3b57350737153b07254717351713085a7b37575a3
private theorem box27689_6_gram2_checked : box27689_6_gram2.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27689_6_gram2_run (by decide +kernel)

private def box27689_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_6_gram1_right.bind (run row27689Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27689_6_gram3_run0 : Option (Grid 12) := box27689_6_gram3_run0Rows.map Grid.ofRows
private theorem box27689_6_gram3_run0_eq : (box27689_6_gram1_right.bind (run row27689Orientation.signs 1 0x3271)) = box27689_6_gram3_run0 := by decide +kernel

private theorem box27689_6_gram3_run : box27689_6_gram1_right.bind (run row27689Orientation.signs 1 0x3271) = box27689_6_gram3_run0 :=
  box27689_6_gram3_run0_eq

def box27689_6_gram3 : Tree 12 := .close 1 0x3271
private theorem box27689_6_gram3_checked : box27689_6_gram3.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27689_6_gram3_run (by decide +kernel)

def box27689_6_gram1 : Tree 12 := .split 7 0x321075a821b785a7b18770417531 3 7 (86770456846576) box27689_6_gram2 box27689_6_gram3
theorem box27689_6_gram1_checked : box27689_6_gram1.checkToFrom row27689Orientation.signs (fun _ => false) box27689_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27689_6_gram1_run box27689_6_gram1_left_eq box27689_6_gram1_right_eq box27689_6_gram2_checked box27689_6_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
