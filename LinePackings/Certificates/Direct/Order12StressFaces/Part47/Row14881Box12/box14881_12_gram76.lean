module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.Bounds

/-! # Gram checks for row 14881 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_12_gram76_run : box14881_12_gram28_right.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram28_right :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram28_right

private def box14881_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram28_right 0 0 3 11 (-77080806894641) false).map Grid.toRows)
private def box14881_12_gram76_left : Option (Grid 12) := box14881_12_gram76_leftRows.map Grid.ofRows
private theorem box14881_12_gram76_left_eq : splitChild? row14881Orientation.signs box14881_12_gram28_right 0 0 3 11 (-77080806894641) false = box14881_12_gram76_left := by decide +kernel

private def box14881_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram28_right 0 0 3 11 (-77080806894641) true).map Grid.toRows)
private def box14881_12_gram76_right : Option (Grid 12) := box14881_12_gram76_rightRows.map Grid.ofRows
private theorem box14881_12_gram76_right_eq : splitChild? row14881Orientation.signs box14881_12_gram28_right 0 0 3 11 (-77080806894641) true = box14881_12_gram76_right := by decide +kernel

private def box14881_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram76_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_12_gram77_run0 : Option (Grid 12) := box14881_12_gram77_run0Rows.map Grid.ofRows
private theorem box14881_12_gram77_run0_eq : (box14881_12_gram76_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_12_gram77_run0 := by decide +kernel

private theorem box14881_12_gram77_run : box14881_12_gram76_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_12_gram77_run0 :=
  box14881_12_gram77_run0_eq

def box14881_12_gram77 : Tree 12 := .close 1 0xb031
private theorem box14881_12_gram77_checked : box14881_12_gram77.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram76_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram77_run (by decide +kernel)

private def box14881_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram76_right.bind (run row14881Orientation.signs 4 0xb397978387b3b397))).map Grid.toRows)
private def box14881_12_gram78_run0 : Option (Grid 12) := box14881_12_gram78_run0Rows.map Grid.ofRows
private theorem box14881_12_gram78_run0_eq : (box14881_12_gram76_right.bind (run row14881Orientation.signs 4 0xb397978387b3b397)) = box14881_12_gram78_run0 := by decide +kernel

private theorem box14881_12_gram78_run : box14881_12_gram76_right.bind (run row14881Orientation.signs 4 0xb397978387b3b397) = box14881_12_gram78_run0 :=
  box14881_12_gram78_run0_eq

private def box14881_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram78_run0 0 0 1 11 (140401630912316) false).map Grid.toRows)
private def box14881_12_gram78_left : Option (Grid 12) := box14881_12_gram78_leftRows.map Grid.ofRows
private theorem box14881_12_gram78_left_eq : splitChild? row14881Orientation.signs box14881_12_gram78_run0 0 0 1 11 (140401630912316) false = box14881_12_gram78_left := by decide +kernel

private def box14881_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram78_run0 0 0 1 11 (140401630912316) true).map Grid.toRows)
private def box14881_12_gram78_right : Option (Grid 12) := box14881_12_gram78_rightRows.map Grid.ofRows
private theorem box14881_12_gram78_right_eq : splitChild? row14881Orientation.signs box14881_12_gram78_run0 0 0 1 11 (140401630912316) true = box14881_12_gram78_right := by decide +kernel

private theorem box14881_12_gram79_run : box14881_12_gram78_left.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram78_left :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram78_left

private def box14881_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram78_left 0 0 3 11 (-70928307978296) false).map Grid.toRows)
private def box14881_12_gram79_left : Option (Grid 12) := box14881_12_gram79_leftRows.map Grid.ofRows
private theorem box14881_12_gram79_left_eq : splitChild? row14881Orientation.signs box14881_12_gram78_left 0 0 3 11 (-70928307978296) false = box14881_12_gram79_left := by decide +kernel

private def box14881_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram78_left 0 0 3 11 (-70928307978296) true).map Grid.toRows)
private def box14881_12_gram79_right : Option (Grid 12) := box14881_12_gram79_rightRows.map Grid.ofRows
private theorem box14881_12_gram79_right_eq : splitChild? row14881Orientation.signs box14881_12_gram78_left 0 0 3 11 (-70928307978296) true = box14881_12_gram79_right := by decide +kernel

private def box14881_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram79_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_12_gram80_run0 : Option (Grid 12) := box14881_12_gram80_run0Rows.map Grid.ofRows
private theorem box14881_12_gram80_run0_eq : (box14881_12_gram79_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_12_gram80_run0 := by decide +kernel

private theorem box14881_12_gram80_run : box14881_12_gram79_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_12_gram80_run0 :=
  box14881_12_gram80_run0_eq

def box14881_12_gram80 : Tree 12 := .close 1 0xb031
private theorem box14881_12_gram80_checked : box14881_12_gram80.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram79_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram80_run (by decide +kernel)

private def box14881_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram79_right.bind (run row14881Orientation.signs 2 0xb38787b3))).map Grid.toRows)
private def box14881_12_gram81_run0 : Option (Grid 12) := box14881_12_gram81_run0Rows.map Grid.ofRows
private theorem box14881_12_gram81_run0_eq : (box14881_12_gram79_right.bind (run row14881Orientation.signs 2 0xb38787b3)) = box14881_12_gram81_run0 := by decide +kernel

private theorem box14881_12_gram81_run : box14881_12_gram79_right.bind (run row14881Orientation.signs 2 0xb38787b3) = box14881_12_gram81_run0 :=
  box14881_12_gram81_run0_eq

def box14881_12_gram81 : Tree 12 := .close 2 0xb38787b3
private theorem box14881_12_gram81_checked : box14881_12_gram81.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram79_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram81_run (by decide +kernel)

def box14881_12_gram79 : Tree 12 := .split 0 0x0 3 11 (-70928307978296) box14881_12_gram80 box14881_12_gram81
private theorem box14881_12_gram79_checked : box14881_12_gram79.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram78_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram79_run box14881_12_gram79_left_eq box14881_12_gram79_right_eq box14881_12_gram80_checked box14881_12_gram81_checked

private def box14881_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram78_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_12_gram82_run0 : Option (Grid 12) := box14881_12_gram82_run0Rows.map Grid.ofRows
private theorem box14881_12_gram82_run0_eq : (box14881_12_gram78_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_12_gram82_run0 := by decide +kernel

private theorem box14881_12_gram82_run : box14881_12_gram78_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_12_gram82_run0 :=
  box14881_12_gram82_run0_eq

def box14881_12_gram82 : Tree 12 := .close 1 0xb031
private theorem box14881_12_gram82_checked : box14881_12_gram82.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram82_run (by decide +kernel)

def box14881_12_gram78 : Tree 12 := .split 4 0xb397978387b3b397 1 11 (140401630912316) box14881_12_gram79 box14881_12_gram82
private theorem box14881_12_gram78_checked : box14881_12_gram78.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram76_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram78_run box14881_12_gram78_left_eq box14881_12_gram78_right_eq box14881_12_gram79_checked box14881_12_gram82_checked

def box14881_12_gram76 : Tree 12 := .split 0 0x0 3 11 (-77080806894641) box14881_12_gram77 box14881_12_gram78
theorem box14881_12_gram76_checked : box14881_12_gram76.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram76_run box14881_12_gram76_left_eq box14881_12_gram76_right_eq box14881_12_gram77_checked box14881_12_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
