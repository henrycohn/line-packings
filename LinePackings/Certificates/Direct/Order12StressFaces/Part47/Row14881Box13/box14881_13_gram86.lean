module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.Bounds

/-! # Gram checks for row 14881 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_13_gram86_run : box14881_13_gram30_right.bind (run row14881Orientation.signs 0 0x0) = box14881_13_gram30_right :=
  run_from_zero row14881Orientation.signs 0 box14881_13_gram30_right

private def box14881_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram30_right 0 0 3 11 (-78068890123287) false).map Grid.toRows)
private def box14881_13_gram86_left : Option (Grid 12) := box14881_13_gram86_leftRows.map Grid.ofRows
private theorem box14881_13_gram86_left_eq : splitChild? row14881Orientation.signs box14881_13_gram30_right 0 0 3 11 (-78068890123287) false = box14881_13_gram86_left := by decide +kernel

private def box14881_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram30_right 0 0 3 11 (-78068890123287) true).map Grid.toRows)
private def box14881_13_gram86_right : Option (Grid 12) := box14881_13_gram86_rightRows.map Grid.ofRows
private theorem box14881_13_gram86_right_eq : splitChild? row14881Orientation.signs box14881_13_gram30_right 0 0 3 11 (-78068890123287) true = box14881_13_gram86_right := by decide +kernel

private def box14881_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram86_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_13_gram87_run0 : Option (Grid 12) := box14881_13_gram87_run0Rows.map Grid.ofRows
private theorem box14881_13_gram87_run0_eq : (box14881_13_gram86_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_13_gram87_run0 := by decide +kernel

private theorem box14881_13_gram87_run : box14881_13_gram86_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_13_gram87_run0 :=
  box14881_13_gram87_run0_eq

def box14881_13_gram87 : Tree 12 := .close 1 0xb031
private theorem box14881_13_gram87_checked : box14881_13_gram87.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram87_run (by decide +kernel)

private def box14881_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram86_right.bind (run row14881Orientation.signs 4 0xb397978387b3b397))).map Grid.toRows)
private def box14881_13_gram88_run0 : Option (Grid 12) := box14881_13_gram88_run0Rows.map Grid.ofRows
private theorem box14881_13_gram88_run0_eq : (box14881_13_gram86_right.bind (run row14881Orientation.signs 4 0xb397978387b3b397)) = box14881_13_gram88_run0 := by decide +kernel

private theorem box14881_13_gram88_run : box14881_13_gram86_right.bind (run row14881Orientation.signs 4 0xb397978387b3b397) = box14881_13_gram88_run0 :=
  box14881_13_gram88_run0_eq

private def box14881_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram88_run0 0 0 1 11 (139079517335917) false).map Grid.toRows)
private def box14881_13_gram88_left : Option (Grid 12) := box14881_13_gram88_leftRows.map Grid.ofRows
private theorem box14881_13_gram88_left_eq : splitChild? row14881Orientation.signs box14881_13_gram88_run0 0 0 1 11 (139079517335917) false = box14881_13_gram88_left := by decide +kernel

private def box14881_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram88_run0 0 0 1 11 (139079517335917) true).map Grid.toRows)
private def box14881_13_gram88_right : Option (Grid 12) := box14881_13_gram88_rightRows.map Grid.ofRows
private theorem box14881_13_gram88_right_eq : splitChild? row14881Orientation.signs box14881_13_gram88_run0 0 0 1 11 (139079517335917) true = box14881_13_gram88_right := by decide +kernel

private theorem box14881_13_gram89_run : box14881_13_gram88_left.bind (run row14881Orientation.signs 0 0x0) = box14881_13_gram88_left :=
  run_from_zero row14881Orientation.signs 0 box14881_13_gram88_left

private def box14881_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram88_left 0 0 3 11 (-71916833068047) false).map Grid.toRows)
private def box14881_13_gram89_left : Option (Grid 12) := box14881_13_gram89_leftRows.map Grid.ofRows
private theorem box14881_13_gram89_left_eq : splitChild? row14881Orientation.signs box14881_13_gram88_left 0 0 3 11 (-71916833068047) false = box14881_13_gram89_left := by decide +kernel

private def box14881_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram88_left 0 0 3 11 (-71916833068047) true).map Grid.toRows)
private def box14881_13_gram89_right : Option (Grid 12) := box14881_13_gram89_rightRows.map Grid.ofRows
private theorem box14881_13_gram89_right_eq : splitChild? row14881Orientation.signs box14881_13_gram88_left 0 0 3 11 (-71916833068047) true = box14881_13_gram89_right := by decide +kernel

private def box14881_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram89_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_13_gram90_run0 : Option (Grid 12) := box14881_13_gram90_run0Rows.map Grid.ofRows
private theorem box14881_13_gram90_run0_eq : (box14881_13_gram89_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_13_gram90_run0 := by decide +kernel

private theorem box14881_13_gram90_run : box14881_13_gram89_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_13_gram90_run0 :=
  box14881_13_gram90_run0_eq

def box14881_13_gram90 : Tree 12 := .close 1 0xb031
private theorem box14881_13_gram90_checked : box14881_13_gram90.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram90_run (by decide +kernel)

private def box14881_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram89_right.bind (run row14881Orientation.signs 2 0xb38787b3))).map Grid.toRows)
private def box14881_13_gram91_run0 : Option (Grid 12) := box14881_13_gram91_run0Rows.map Grid.ofRows
private theorem box14881_13_gram91_run0_eq : (box14881_13_gram89_right.bind (run row14881Orientation.signs 2 0xb38787b3)) = box14881_13_gram91_run0 := by decide +kernel

private theorem box14881_13_gram91_run : box14881_13_gram89_right.bind (run row14881Orientation.signs 2 0xb38787b3) = box14881_13_gram91_run0 :=
  box14881_13_gram91_run0_eq

def box14881_13_gram91 : Tree 12 := .close 2 0xb38787b3
private theorem box14881_13_gram91_checked : box14881_13_gram91.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram91_run (by decide +kernel)

def box14881_13_gram89 : Tree 12 := .split 0 0x0 3 11 (-71916833068047) box14881_13_gram90 box14881_13_gram91
private theorem box14881_13_gram89_checked : box14881_13_gram89.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram89_run box14881_13_gram89_left_eq box14881_13_gram89_right_eq box14881_13_gram90_checked box14881_13_gram91_checked

private def box14881_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram88_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_13_gram92_run0 : Option (Grid 12) := box14881_13_gram92_run0Rows.map Grid.ofRows
private theorem box14881_13_gram92_run0_eq : (box14881_13_gram88_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_13_gram92_run0 := by decide +kernel

private theorem box14881_13_gram92_run : box14881_13_gram88_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_13_gram92_run0 :=
  box14881_13_gram92_run0_eq

def box14881_13_gram92 : Tree 12 := .close 1 0xb031
private theorem box14881_13_gram92_checked : box14881_13_gram92.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram88_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram92_run (by decide +kernel)

def box14881_13_gram88 : Tree 12 := .split 4 0xb397978387b3b397 1 11 (139079517335917) box14881_13_gram89 box14881_13_gram92
private theorem box14881_13_gram88_checked : box14881_13_gram88.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram86_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram88_run box14881_13_gram88_left_eq box14881_13_gram88_right_eq box14881_13_gram89_checked box14881_13_gram92_checked

def box14881_13_gram86 : Tree 12 := .split 0 0x0 3 11 (-78068890123287) box14881_13_gram87 box14881_13_gram88
theorem box14881_13_gram86_checked : box14881_13_gram86.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram86_run box14881_13_gram86_left_eq box14881_13_gram86_right_eq box14881_13_gram87_checked box14881_13_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
