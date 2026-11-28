module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

/-! # Gram checks for row 19941 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram4_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_15_gram5_run0 : Option (Grid 12) := box19941_15_gram5_run0Rows.map Grid.ofRows
private theorem box19941_15_gram5_run0_eq : (box19941_15_gram4_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_15_gram5_run0 := by decide +kernel

private theorem box19941_15_gram5_run : box19941_15_gram4_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_15_gram5_run0 :=
  box19941_15_gram5_run0_eq

private def box19941_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram5_run0 0 0 4 11 (67952274218334) false).map Grid.toRows)
private def box19941_15_gram5_left : Option (Grid 12) := box19941_15_gram5_leftRows.map Grid.ofRows
private theorem box19941_15_gram5_left_eq : splitChild? row19941Orientation.signs box19941_15_gram5_run0 0 0 4 11 (67952274218334) false = box19941_15_gram5_left := by decide +kernel

private def box19941_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram5_run0 0 0 4 11 (67952274218334) true).map Grid.toRows)
private def box19941_15_gram5_right : Option (Grid 12) := box19941_15_gram5_rightRows.map Grid.ofRows
private theorem box19941_15_gram5_right_eq : splitChild? row19941Orientation.signs box19941_15_gram5_run0 0 0 4 11 (67952274218334) true = box19941_15_gram5_right := by decide +kernel

private theorem box19941_15_gram6_run : box19941_15_gram5_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram5_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram5_left

private def box19941_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram5_left 0 0 1 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram6_left : Option (Grid 12) := box19941_15_gram6_leftRows.map Grid.ofRows
private theorem box19941_15_gram6_left_eq : splitChild? row19941Orientation.signs box19941_15_gram5_left 0 0 1 11 (44820424855727) false = box19941_15_gram6_left := by decide +kernel

private def box19941_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram5_left 0 0 1 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram6_right : Option (Grid 12) := box19941_15_gram6_rightRows.map Grid.ofRows
private theorem box19941_15_gram6_right_eq : splitChild? row19941Orientation.signs box19941_15_gram5_left 0 0 1 11 (44820424855727) true = box19941_15_gram6_right := by decide +kernel

private def box19941_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram6_left.bind (run row19941Orientation.signs 24 0x5362532121303210215353622130321021535362653221303210215353623210215321303210215365b253b1b671b251))).map Grid.toRows)
private def box19941_15_gram7_run0 : Option (Grid 12) := box19941_15_gram7_run0Rows.map Grid.ofRows
private theorem box19941_15_gram7_run0_eq : (box19941_15_gram6_left.bind (run row19941Orientation.signs 24 0x5362532121303210215353622130321021535362653221303210215353623210215321303210215365b253b1b671b251)) = box19941_15_gram7_run0 := by decide +kernel

private theorem box19941_15_gram7_run : box19941_15_gram6_left.bind (run row19941Orientation.signs 24 0x5362532121303210215353622130321021535362653221303210215353623210215321303210215365b253b1b671b251) = box19941_15_gram7_run0 :=
  box19941_15_gram7_run0_eq

def box19941_15_gram7 : Tree 12 := .close 24 0x5362532121303210215353622130321021535362653221303210215353623210215321303210215365b253b1b671b251
private theorem box19941_15_gram7_checked : box19941_15_gram7.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram7_run (by decide +kernel)

private def box19941_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram6_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram8_run0 : Option (Grid 12) := box19941_15_gram8_run0Rows.map Grid.ofRows
private theorem box19941_15_gram8_run0_eq : (box19941_15_gram6_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram8_run0 := by decide +kernel

private theorem box19941_15_gram8_run : box19941_15_gram6_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram8_run0 :=
  box19941_15_gram8_run0_eq

def box19941_15_gram8 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram8_checked : box19941_15_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram8_run (by decide +kernel)

def box19941_15_gram6 : Tree 12 := .split 0 0x0 1 11 (44820424855727) box19941_15_gram7 box19941_15_gram8
private theorem box19941_15_gram6_checked : box19941_15_gram6.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram6_run box19941_15_gram6_left_eq box19941_15_gram6_right_eq box19941_15_gram7_checked box19941_15_gram8_checked

private def box19941_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram5_right.bind (run row19941Orientation.signs 7 0xb7a474b1b471b74174ba71baa1b4))).map Grid.toRows)
private def box19941_15_gram9_run0 : Option (Grid 12) := box19941_15_gram9_run0Rows.map Grid.ofRows
private theorem box19941_15_gram9_run0_eq : (box19941_15_gram5_right.bind (run row19941Orientation.signs 7 0xb7a474b1b471b74174ba71baa1b4)) = box19941_15_gram9_run0 := by decide +kernel

private theorem box19941_15_gram9_run : box19941_15_gram5_right.bind (run row19941Orientation.signs 7 0xb7a474b1b471b74174ba71baa1b4) = box19941_15_gram9_run0 :=
  box19941_15_gram9_run0_eq

def box19941_15_gram9 : Tree 12 := .close 7 0xb7a474b1b471b74174ba71baa1b4
private theorem box19941_15_gram9_checked : box19941_15_gram9.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram9_run (by decide +kernel)

def box19941_15_gram5 : Tree 12 := .split 1 0xb731 4 11 (67952274218334) box19941_15_gram6 box19941_15_gram9
theorem box19941_15_gram5_checked : box19941_15_gram5.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram5_run box19941_15_gram5_left_eq box19941_15_gram5_right_eq box19941_15_gram6_checked box19941_15_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
