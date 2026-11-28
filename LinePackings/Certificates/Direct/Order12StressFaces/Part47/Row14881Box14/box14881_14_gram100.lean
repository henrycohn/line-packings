module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

/-! # Gram checks for row 14881 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_14_gram100_run : box14881_14_gram32_right.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram32_right :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram32_right

private def box14881_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram32_right 0 0 3 11 (-79064084478404) false).map Grid.toRows)
private def box14881_14_gram100_left : Option (Grid 12) := box14881_14_gram100_leftRows.map Grid.ofRows
private theorem box14881_14_gram100_left_eq : splitChild? row14881Orientation.signs box14881_14_gram32_right 0 0 3 11 (-79064084478404) false = box14881_14_gram100_left := by decide +kernel

private def box14881_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram32_right 0 0 3 11 (-79064084478404) true).map Grid.toRows)
private def box14881_14_gram100_right : Option (Grid 12) := box14881_14_gram100_rightRows.map Grid.ofRows
private theorem box14881_14_gram100_right_eq : splitChild? row14881Orientation.signs box14881_14_gram32_right 0 0 3 11 (-79064084478404) true = box14881_14_gram100_right := by decide +kernel

private def box14881_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram100_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_14_gram101_run0 : Option (Grid 12) := box14881_14_gram101_run0Rows.map Grid.ofRows
private theorem box14881_14_gram101_run0_eq : (box14881_14_gram100_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_14_gram101_run0 := by decide +kernel

private theorem box14881_14_gram101_run : box14881_14_gram100_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_14_gram101_run0 :=
  box14881_14_gram101_run0_eq

def box14881_14_gram101 : Tree 12 := .close 1 0xb031
private theorem box14881_14_gram101_checked : box14881_14_gram101.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram100_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram101_run (by decide +kernel)

private def box14881_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram100_right.bind (run row14881Orientation.signs 4 0xb397978387b3b397))).map Grid.toRows)
private def box14881_14_gram102_run0 : Option (Grid 12) := box14881_14_gram102_run0Rows.map Grid.ofRows
private theorem box14881_14_gram102_run0_eq : (box14881_14_gram100_right.bind (run row14881Orientation.signs 4 0xb397978387b3b397)) = box14881_14_gram102_run0 := by decide +kernel

private theorem box14881_14_gram102_run : box14881_14_gram100_right.bind (run row14881Orientation.signs 4 0xb397978387b3b397) = box14881_14_gram102_run0 :=
  box14881_14_gram102_run0_eq

private def box14881_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram102_run0 0 0 1 11 (137747959175647) false).map Grid.toRows)
private def box14881_14_gram102_left : Option (Grid 12) := box14881_14_gram102_leftRows.map Grid.ofRows
private theorem box14881_14_gram102_left_eq : splitChild? row14881Orientation.signs box14881_14_gram102_run0 0 0 1 11 (137747959175647) false = box14881_14_gram102_left := by decide +kernel

private def box14881_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram102_run0 0 0 1 11 (137747959175647) true).map Grid.toRows)
private def box14881_14_gram102_right : Option (Grid 12) := box14881_14_gram102_rightRows.map Grid.ofRows
private theorem box14881_14_gram102_right_eq : splitChild? row14881Orientation.signs box14881_14_gram102_run0 0 0 1 11 (137747959175647) true = box14881_14_gram102_right := by decide +kernel

private theorem box14881_14_gram103_run : box14881_14_gram102_left.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram102_left :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram102_left

private def box14881_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram102_left 0 0 3 11 (-72907400281905) false).map Grid.toRows)
private def box14881_14_gram103_left : Option (Grid 12) := box14881_14_gram103_leftRows.map Grid.ofRows
private theorem box14881_14_gram103_left_eq : splitChild? row14881Orientation.signs box14881_14_gram102_left 0 0 3 11 (-72907400281905) false = box14881_14_gram103_left := by decide +kernel

private def box14881_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram102_left 0 0 3 11 (-72907400281905) true).map Grid.toRows)
private def box14881_14_gram103_right : Option (Grid 12) := box14881_14_gram103_rightRows.map Grid.ofRows
private theorem box14881_14_gram103_right_eq : splitChild? row14881Orientation.signs box14881_14_gram102_left 0 0 3 11 (-72907400281905) true = box14881_14_gram103_right := by decide +kernel

private def box14881_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram103_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_14_gram104_run0 : Option (Grid 12) := box14881_14_gram104_run0Rows.map Grid.ofRows
private theorem box14881_14_gram104_run0_eq : (box14881_14_gram103_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_14_gram104_run0 := by decide +kernel

private theorem box14881_14_gram104_run : box14881_14_gram103_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_14_gram104_run0 :=
  box14881_14_gram104_run0_eq

def box14881_14_gram104 : Tree 12 := .close 1 0xb031
private theorem box14881_14_gram104_checked : box14881_14_gram104.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram103_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram104_run (by decide +kernel)

private def box14881_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram103_right.bind (run row14881Orientation.signs 2 0xb38787b3))).map Grid.toRows)
private def box14881_14_gram105_run0 : Option (Grid 12) := box14881_14_gram105_run0Rows.map Grid.ofRows
private theorem box14881_14_gram105_run0_eq : (box14881_14_gram103_right.bind (run row14881Orientation.signs 2 0xb38787b3)) = box14881_14_gram105_run0 := by decide +kernel

private theorem box14881_14_gram105_run : box14881_14_gram103_right.bind (run row14881Orientation.signs 2 0xb38787b3) = box14881_14_gram105_run0 :=
  box14881_14_gram105_run0_eq

def box14881_14_gram105 : Tree 12 := .close 2 0xb38787b3
private theorem box14881_14_gram105_checked : box14881_14_gram105.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram103_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram105_run (by decide +kernel)

def box14881_14_gram103 : Tree 12 := .split 0 0x0 3 11 (-72907400281905) box14881_14_gram104 box14881_14_gram105
private theorem box14881_14_gram103_checked : box14881_14_gram103.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram102_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram103_run box14881_14_gram103_left_eq box14881_14_gram103_right_eq box14881_14_gram104_checked box14881_14_gram105_checked

private def box14881_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram102_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_14_gram106_run0 : Option (Grid 12) := box14881_14_gram106_run0Rows.map Grid.ofRows
private theorem box14881_14_gram106_run0_eq : (box14881_14_gram102_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_14_gram106_run0 := by decide +kernel

private theorem box14881_14_gram106_run : box14881_14_gram102_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_14_gram106_run0 :=
  box14881_14_gram106_run0_eq

def box14881_14_gram106 : Tree 12 := .close 1 0xb031
private theorem box14881_14_gram106_checked : box14881_14_gram106.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram106_run (by decide +kernel)

def box14881_14_gram102 : Tree 12 := .split 4 0xb397978387b3b397 1 11 (137747959175647) box14881_14_gram103 box14881_14_gram106
private theorem box14881_14_gram102_checked : box14881_14_gram102.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram100_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram102_run box14881_14_gram102_left_eq box14881_14_gram102_right_eq box14881_14_gram103_checked box14881_14_gram106_checked

def box14881_14_gram100 : Tree 12 := .split 0 0x0 3 11 (-79064084478404) box14881_14_gram101 box14881_14_gram102
theorem box14881_14_gram100_checked : box14881_14_gram100.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram100_run box14881_14_gram100_left_eq box14881_14_gram100_right_eq box14881_14_gram101_checked box14881_14_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
