module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box14.Bounds

/-! # Gram checks for row 27641 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram0_left.bind (run row27641Orientation.signs 5 0xb8a9a84175a9a9b5a195))).map Grid.toRows)
private def box27641_14_gram1_run0 : Option (Grid 12) := box27641_14_gram1_run0Rows.map Grid.ofRows
private theorem box27641_14_gram1_run0_eq : (box27641_14_gram0_left.bind (run row27641Orientation.signs 5 0xb8a9a84175a9a9b5a195)) = box27641_14_gram1_run0 := by decide +kernel

private theorem box27641_14_gram1_run : box27641_14_gram0_left.bind (run row27641Orientation.signs 5 0xb8a9a84175a9a9b5a195) = box27641_14_gram1_run0 :=
  box27641_14_gram1_run0_eq

private def box27641_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram1_run0 0 0 1 9 (95443784134918) false).map Grid.toRows)
private def box27641_14_gram1_left : Option (Grid 12) := box27641_14_gram1_leftRows.map Grid.ofRows
private theorem box27641_14_gram1_left_eq : splitChild? row27641Orientation.signs box27641_14_gram1_run0 0 0 1 9 (95443784134918) false = box27641_14_gram1_left := by decide +kernel

private def box27641_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram1_run0 0 0 1 9 (95443784134918) true).map Grid.toRows)
private def box27641_14_gram1_right : Option (Grid 12) := box27641_14_gram1_rightRows.map Grid.ofRows
private theorem box27641_14_gram1_right_eq : splitChild? row27641Orientation.signs box27641_14_gram1_run0 0 0 1 9 (95443784134918) true = box27641_14_gram1_right := by decide +kernel

private def box27641_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram1_left.bind (run row27641Orientation.signs 6 0x819386b99184849343919641))).map Grid.toRows)
private def box27641_14_gram2_run0 : Option (Grid 12) := box27641_14_gram2_run0Rows.map Grid.ofRows
private theorem box27641_14_gram2_run0_eq : (box27641_14_gram1_left.bind (run row27641Orientation.signs 6 0x819386b99184849343919641)) = box27641_14_gram2_run0 := by decide +kernel

private theorem box27641_14_gram2_run : box27641_14_gram1_left.bind (run row27641Orientation.signs 6 0x819386b99184849343919641) = box27641_14_gram2_run0 :=
  box27641_14_gram2_run0_eq

private def box27641_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram2_run0 0 0 5 9 (-128504424647038) false).map Grid.toRows)
private def box27641_14_gram2_left : Option (Grid 12) := box27641_14_gram2_leftRows.map Grid.ofRows
private theorem box27641_14_gram2_left_eq : splitChild? row27641Orientation.signs box27641_14_gram2_run0 0 0 5 9 (-128504424647038) false = box27641_14_gram2_left := by decide +kernel

private def box27641_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram2_run0 0 0 5 9 (-128504424647038) true).map Grid.toRows)
private def box27641_14_gram2_right : Option (Grid 12) := box27641_14_gram2_rightRows.map Grid.ofRows
private theorem box27641_14_gram2_right_eq : splitChild? row27641Orientation.signs box27641_14_gram2_run0 0 0 5 9 (-128504424647038) true = box27641_14_gram2_right := by decide +kernel

private def box27641_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5))).map Grid.toRows)
private def box27641_14_gram3_run0 : Option (Grid 12) := box27641_14_gram3_run0Rows.map Grid.ofRows
private theorem box27641_14_gram3_run0_eq : (box27641_14_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5)) = box27641_14_gram3_run0 := by decide +kernel

private theorem box27641_14_gram3_run : box27641_14_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5) = box27641_14_gram3_run0 :=
  box27641_14_gram3_run0_eq

def box27641_14_gram3 : Tree 12 := .close 1 0xa9b5
private theorem box27641_14_gram3_checked : box27641_14_gram3.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27641_14_gram3_run (by decide +kernel)

private def box27641_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram2_right.bind (run row27641Orientation.signs 11 0x739897a8a89797a8a89797a8a89797a8a84171a5a195))).map Grid.toRows)
private def box27641_14_gram4_run0 : Option (Grid 12) := box27641_14_gram4_run0Rows.map Grid.ofRows
private theorem box27641_14_gram4_run0_eq : (box27641_14_gram2_right.bind (run row27641Orientation.signs 11 0x739897a8a89797a8a89797a8a89797a8a84171a5a195)) = box27641_14_gram4_run0 := by decide +kernel

private theorem box27641_14_gram4_run : box27641_14_gram2_right.bind (run row27641Orientation.signs 11 0x739897a8a89797a8a89797a8a89797a8a84171a5a195) = box27641_14_gram4_run0 :=
  box27641_14_gram4_run0_eq

private def box27641_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram4_run0 0 0 1 9 (76845838258139) false).map Grid.toRows)
private def box27641_14_gram4_left : Option (Grid 12) := box27641_14_gram4_leftRows.map Grid.ofRows
private theorem box27641_14_gram4_left_eq : splitChild? row27641Orientation.signs box27641_14_gram4_run0 0 0 1 9 (76845838258139) false = box27641_14_gram4_left := by decide +kernel

private def box27641_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_14_gram4_run0 0 0 1 9 (76845838258139) true).map Grid.toRows)
private def box27641_14_gram4_right : Option (Grid 12) := box27641_14_gram4_rightRows.map Grid.ofRows
private theorem box27641_14_gram4_right_eq : splitChild? row27641Orientation.signs box27641_14_gram4_run0 0 0 1 9 (76845838258139) true = box27641_14_gram4_right := by decide +kernel

private def box27641_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram4_left.bind (run row27641Orientation.signs 19 0xa0877062a09180917681a841864171a971a5a195869481946094918484938691439196419041))).map Grid.toRows)
private def box27641_14_gram5_run0 : Option (Grid 12) := box27641_14_gram5_run0Rows.map Grid.ofRows
private theorem box27641_14_gram5_run0_eq : (box27641_14_gram4_left.bind (run row27641Orientation.signs 19 0xa0877062a09180917681a841864171a971a5a195869481946094918484938691439196419041)) = box27641_14_gram5_run0 := by decide +kernel

private theorem box27641_14_gram5_run : box27641_14_gram4_left.bind (run row27641Orientation.signs 19 0xa0877062a09180917681a841864171a971a5a195869481946094918484938691439196419041) = box27641_14_gram5_run0 :=
  box27641_14_gram5_run0_eq

def box27641_14_gram5 : Tree 12 := .close 19 0xa0877062a09180917681a841864171a971a5a195869481946094918484938691439196419041
private theorem box27641_14_gram5_checked : box27641_14_gram5.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27641_14_gram5_run (by decide +kernel)

private def box27641_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram4_right.bind (run row27641Orientation.signs 32 0x906460727691978196717190762071a970a997a8a8976072706297817681a051a8418641403171a970a9a195a09560948193719386918491a091509196419031))).map Grid.toRows)
private def box27641_14_gram6_run0 : Option (Grid 12) := box27641_14_gram6_run0Rows.map Grid.ofRows
private theorem box27641_14_gram6_run0_eq : (box27641_14_gram4_right.bind (run row27641Orientation.signs 32 0x906460727691978196717190762071a970a997a8a8976072706297817681a051a8418641403171a970a9a195a09560948193719386918491a091509196419031)) = box27641_14_gram6_run0 := by decide +kernel

private theorem box27641_14_gram6_run : box27641_14_gram4_right.bind (run row27641Orientation.signs 32 0x906460727691978196717190762071a970a997a8a8976072706297817681a051a8418641403171a970a9a195a09560948193719386918491a091509196419031) = box27641_14_gram6_run0 :=
  box27641_14_gram6_run0_eq

def box27641_14_gram6 : Tree 12 := .close 32 0x906460727691978196717190762071a970a997a8a8976072706297817681a051a8418641403171a970a9a195a09560948193719386918491a091509196419031
private theorem box27641_14_gram6_checked : box27641_14_gram6.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram6_run (by decide +kernel)

def box27641_14_gram4 : Tree 12 := .split 11 0x739897a8a89797a8a89797a8a89797a8a84171a5a195 1 9 (76845838258139) box27641_14_gram5 box27641_14_gram6
private theorem box27641_14_gram4_checked : box27641_14_gram4.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27641_14_gram4_run box27641_14_gram4_left_eq box27641_14_gram4_right_eq box27641_14_gram5_checked box27641_14_gram6_checked

def box27641_14_gram2 : Tree 12 := .split 6 0x819386b99184849343919641 5 9 (-128504424647038) box27641_14_gram3 box27641_14_gram4
private theorem box27641_14_gram2_checked : box27641_14_gram2.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram2_run box27641_14_gram2_left_eq box27641_14_gram2_right_eq box27641_14_gram3_checked box27641_14_gram4_checked

private def box27641_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_14_gram1_right.bind (run row27641Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27641_14_gram7_run0 : Option (Grid 12) := box27641_14_gram7_run0Rows.map Grid.ofRows
private theorem box27641_14_gram7_run0_eq : (box27641_14_gram1_right.bind (run row27641Orientation.signs 1 0xa195)) = box27641_14_gram7_run0 := by decide +kernel

private theorem box27641_14_gram7_run : box27641_14_gram1_right.bind (run row27641Orientation.signs 1 0xa195) = box27641_14_gram7_run0 :=
  box27641_14_gram7_run0_eq

def box27641_14_gram7 : Tree 12 := .close 1 0xa195
private theorem box27641_14_gram7_checked : box27641_14_gram7.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box27641_14_gram7_run (by decide +kernel)

def box27641_14_gram1 : Tree 12 := .split 5 0xb8a9a84175a9a9b5a195 1 9 (95443784134918) box27641_14_gram2 box27641_14_gram7
theorem box27641_14_gram1_checked : box27641_14_gram1.checkToFrom row27641Orientation.signs (fun _ => false) box27641_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27641_14_gram1_run box27641_14_gram1_left_eq box27641_14_gram1_right_eq box27641_14_gram2_checked box27641_14_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
