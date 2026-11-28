module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds

/-! # Gram checks for row 14881 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_15_gram112_run : box14881_15_gram32_right.bind (run row14881Orientation.signs 0 0x0) = box14881_15_gram32_right :=
  run_from_zero row14881Orientation.signs 0 box14881_15_gram32_right

private def box14881_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram32_right 0 0 3 11 (-80066534481113) false).map Grid.toRows)
private def box14881_15_gram112_left : Option (Grid 12) := box14881_15_gram112_leftRows.map Grid.ofRows
private theorem box14881_15_gram112_left_eq : splitChild? row14881Orientation.signs box14881_15_gram32_right 0 0 3 11 (-80066534481113) false = box14881_15_gram112_left := by decide +kernel

private def box14881_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram32_right 0 0 3 11 (-80066534481113) true).map Grid.toRows)
private def box14881_15_gram112_right : Option (Grid 12) := box14881_15_gram112_rightRows.map Grid.ofRows
private theorem box14881_15_gram112_right_eq : splitChild? row14881Orientation.signs box14881_15_gram32_right 0 0 3 11 (-80066534481113) true = box14881_15_gram112_right := by decide +kernel

private def box14881_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram112_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_15_gram113_run0 : Option (Grid 12) := box14881_15_gram113_run0Rows.map Grid.ofRows
private theorem box14881_15_gram113_run0_eq : (box14881_15_gram112_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_15_gram113_run0 := by decide +kernel

private theorem box14881_15_gram113_run : box14881_15_gram112_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_15_gram113_run0 :=
  box14881_15_gram113_run0_eq

def box14881_15_gram113 : Tree 12 := .close 1 0xb031
private theorem box14881_15_gram113_checked : box14881_15_gram113.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram112_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram113_run (by decide +kernel)

private def box14881_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram112_right.bind (run row14881Orientation.signs 4 0xb397978387b3b397))).map Grid.toRows)
private def box14881_15_gram114_run0 : Option (Grid 12) := box14881_15_gram114_run0Rows.map Grid.ofRows
private theorem box14881_15_gram114_run0_eq : (box14881_15_gram112_right.bind (run row14881Orientation.signs 4 0xb397978387b3b397)) = box14881_15_gram114_run0 := by decide +kernel

private theorem box14881_15_gram114_run : box14881_15_gram112_right.bind (run row14881Orientation.signs 4 0xb397978387b3b397) = box14881_15_gram114_run0 :=
  box14881_15_gram114_run0_eq

private def box14881_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram114_run0 0 0 1 11 (136405404475571) false).map Grid.toRows)
private def box14881_15_gram114_left : Option (Grid 12) := box14881_15_gram114_leftRows.map Grid.ofRows
private theorem box14881_15_gram114_left_eq : splitChild? row14881Orientation.signs box14881_15_gram114_run0 0 0 1 11 (136405404475571) false = box14881_15_gram114_left := by decide +kernel

private def box14881_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram114_run0 0 0 1 11 (136405404475571) true).map Grid.toRows)
private def box14881_15_gram114_right : Option (Grid 12) := box14881_15_gram114_rightRows.map Grid.ofRows
private theorem box14881_15_gram114_right_eq : splitChild? row14881Orientation.signs box14881_15_gram114_run0 0 0 1 11 (136405404475571) true = box14881_15_gram114_right := by decide +kernel

private theorem box14881_15_gram115_run : box14881_15_gram114_left.bind (run row14881Orientation.signs 0 0x0) = box14881_15_gram114_left :=
  run_from_zero row14881Orientation.signs 0 box14881_15_gram114_left

private def box14881_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram114_left 0 0 3 11 (-73900014990476) false).map Grid.toRows)
private def box14881_15_gram115_left : Option (Grid 12) := box14881_15_gram115_leftRows.map Grid.ofRows
private theorem box14881_15_gram115_left_eq : splitChild? row14881Orientation.signs box14881_15_gram114_left 0 0 3 11 (-73900014990476) false = box14881_15_gram115_left := by decide +kernel

private def box14881_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_15_gram114_left 0 0 3 11 (-73900014990476) true).map Grid.toRows)
private def box14881_15_gram115_right : Option (Grid 12) := box14881_15_gram115_rightRows.map Grid.ofRows
private theorem box14881_15_gram115_right_eq : splitChild? row14881Orientation.signs box14881_15_gram114_left 0 0 3 11 (-73900014990476) true = box14881_15_gram115_right := by decide +kernel

private def box14881_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram115_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_15_gram116_run0 : Option (Grid 12) := box14881_15_gram116_run0Rows.map Grid.ofRows
private theorem box14881_15_gram116_run0_eq : (box14881_15_gram115_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_15_gram116_run0 := by decide +kernel

private theorem box14881_15_gram116_run : box14881_15_gram115_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_15_gram116_run0 :=
  box14881_15_gram116_run0_eq

def box14881_15_gram116 : Tree 12 := .close 1 0xb031
private theorem box14881_15_gram116_checked : box14881_15_gram116.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram115_left = true :=
  Tree.checkToFrom_close_eq box14881_15_gram116_run (by decide +kernel)

private def box14881_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram115_right.bind (run row14881Orientation.signs 2 0xb38787b3))).map Grid.toRows)
private def box14881_15_gram117_run0 : Option (Grid 12) := box14881_15_gram117_run0Rows.map Grid.ofRows
private theorem box14881_15_gram117_run0_eq : (box14881_15_gram115_right.bind (run row14881Orientation.signs 2 0xb38787b3)) = box14881_15_gram117_run0 := by decide +kernel

private theorem box14881_15_gram117_run : box14881_15_gram115_right.bind (run row14881Orientation.signs 2 0xb38787b3) = box14881_15_gram117_run0 :=
  box14881_15_gram117_run0_eq

def box14881_15_gram117 : Tree 12 := .close 2 0xb38787b3
private theorem box14881_15_gram117_checked : box14881_15_gram117.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram115_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram117_run (by decide +kernel)

def box14881_15_gram115 : Tree 12 := .split 0 0x0 3 11 (-73900014990476) box14881_15_gram116 box14881_15_gram117
private theorem box14881_15_gram115_checked : box14881_15_gram115.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram114_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram115_run box14881_15_gram115_left_eq box14881_15_gram115_right_eq box14881_15_gram116_checked box14881_15_gram117_checked

private def box14881_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_15_gram114_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_15_gram118_run0 : Option (Grid 12) := box14881_15_gram118_run0Rows.map Grid.ofRows
private theorem box14881_15_gram118_run0_eq : (box14881_15_gram114_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_15_gram118_run0 := by decide +kernel

private theorem box14881_15_gram118_run : box14881_15_gram114_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_15_gram118_run0 :=
  box14881_15_gram118_run0_eq

def box14881_15_gram118 : Tree 12 := .close 1 0xb031
private theorem box14881_15_gram118_checked : box14881_15_gram118.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram114_right = true :=
  Tree.checkToFrom_close_eq box14881_15_gram118_run (by decide +kernel)

def box14881_15_gram114 : Tree 12 := .split 4 0xb397978387b3b397 1 11 (136405404475571) box14881_15_gram115 box14881_15_gram118
private theorem box14881_15_gram114_checked : box14881_15_gram114.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram114_run box14881_15_gram114_left_eq box14881_15_gram114_right_eq box14881_15_gram115_checked box14881_15_gram118_checked

def box14881_15_gram112 : Tree 12 := .split 0 0x0 3 11 (-80066534481113) box14881_15_gram113 box14881_15_gram114
theorem box14881_15_gram112_checked : box14881_15_gram112.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram112_run box14881_15_gram112_left_eq box14881_15_gram112_right_eq box14881_15_gram113_checked box14881_15_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
