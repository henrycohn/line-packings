module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram519_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_14_gram520_run0 : Option (Grid 11) := box17503_14_gram520_run0Rows.map Grid.ofRows
private theorem box17503_14_gram520_run0_eq : (box17503_14_gram519_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_14_gram520_run0 := by decide +kernel

private theorem box17503_14_gram520_run : box17503_14_gram519_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_14_gram520_run0 :=
  box17503_14_gram520_run0_eq

private def box17503_14_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram520_run0 0 0 1 10 (52726045636846) false).map Grid.toRows)
private def box17503_14_gram520_left : Option (Grid 11) := box17503_14_gram520_leftRows.map Grid.ofRows
private theorem box17503_14_gram520_left_eq : splitChild? row17503Orientation.signs box17503_14_gram520_run0 0 0 1 10 (52726045636846) false = box17503_14_gram520_left := by decide +kernel

private def box17503_14_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram520_run0 0 0 1 10 (52726045636846) true).map Grid.toRows)
private def box17503_14_gram520_right : Option (Grid 11) := box17503_14_gram520_rightRows.map Grid.ofRows
private theorem box17503_14_gram520_right_eq : splitChild? row17503Orientation.signs box17503_14_gram520_run0 0 0 1 10 (52726045636846) true = box17503_14_gram520_right := by decide +kernel

private def box17503_14_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram520_left.bind (run row17503Orientation.signs 7 0x81a787a3a873a387a87387a1a871))).map Grid.toRows)
private def box17503_14_gram521_run0 : Option (Grid 11) := box17503_14_gram521_run0Rows.map Grid.ofRows
private theorem box17503_14_gram521_run0_eq : (box17503_14_gram520_left.bind (run row17503Orientation.signs 7 0x81a787a3a873a387a87387a1a871)) = box17503_14_gram521_run0 := by decide +kernel

private theorem box17503_14_gram521_run : box17503_14_gram520_left.bind (run row17503Orientation.signs 7 0x81a787a3a873a387a87387a1a871) = box17503_14_gram521_run0 :=
  box17503_14_gram521_run0_eq

def box17503_14_gram521 : Tree 11 := .close 7 0x81a787a3a873a387a87387a1a871
private theorem box17503_14_gram521_checked : box17503_14_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram520_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram521_run (by decide +kernel)

private theorem box17503_14_gram522_run : box17503_14_gram520_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram520_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram520_right

private def box17503_14_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram520_right 0 0 8 10 (-52726045636846) false).map Grid.toRows)
private def box17503_14_gram522_left : Option (Grid 11) := box17503_14_gram522_leftRows.map Grid.ofRows
private theorem box17503_14_gram522_left_eq : splitChild? row17503Orientation.signs box17503_14_gram520_right 0 0 8 10 (-52726045636846) false = box17503_14_gram522_left := by decide +kernel

private def box17503_14_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram520_right 0 0 8 10 (-52726045636846) true).map Grid.toRows)
private def box17503_14_gram522_right : Option (Grid 11) := box17503_14_gram522_rightRows.map Grid.ofRows
private theorem box17503_14_gram522_right_eq : splitChild? row17503Orientation.signs box17503_14_gram520_right 0 0 8 10 (-52726045636846) true = box17503_14_gram522_right := by decide +kernel

private def box17503_14_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram522_left.bind (run row17503Orientation.signs 7 0x81a787a3a87181a7a387a87187a1))).map Grid.toRows)
private def box17503_14_gram523_run0 : Option (Grid 11) := box17503_14_gram523_run0Rows.map Grid.ofRows
private theorem box17503_14_gram523_run0_eq : (box17503_14_gram522_left.bind (run row17503Orientation.signs 7 0x81a787a3a87181a7a387a87187a1)) = box17503_14_gram523_run0 := by decide +kernel

private theorem box17503_14_gram523_run : box17503_14_gram522_left.bind (run row17503Orientation.signs 7 0x81a787a3a87181a7a387a87187a1) = box17503_14_gram523_run0 :=
  box17503_14_gram523_run0_eq

def box17503_14_gram523 : Tree 11 := .close 7 0x81a787a3a87181a7a387a87187a1
private theorem box17503_14_gram523_checked : box17503_14_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram522_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram523_run (by decide +kernel)

private def box17503_14_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram522_right.bind (run row17503Orientation.signs 7 0xa07187a37081a38787a3a38787a1))).map Grid.toRows)
private def box17503_14_gram524_run0 : Option (Grid 11) := box17503_14_gram524_run0Rows.map Grid.ofRows
private theorem box17503_14_gram524_run0_eq : (box17503_14_gram522_right.bind (run row17503Orientation.signs 7 0xa07187a37081a38787a3a38787a1)) = box17503_14_gram524_run0 := by decide +kernel

private theorem box17503_14_gram524_run : box17503_14_gram522_right.bind (run row17503Orientation.signs 7 0xa07187a37081a38787a3a38787a1) = box17503_14_gram524_run0 :=
  box17503_14_gram524_run0_eq

private def box17503_14_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram524_run0 0 0 1 8 (56924552795319) false).map Grid.toRows)
private def box17503_14_gram524_left : Option (Grid 11) := box17503_14_gram524_leftRows.map Grid.ofRows
private theorem box17503_14_gram524_left_eq : splitChild? row17503Orientation.signs box17503_14_gram524_run0 0 0 1 8 (56924552795319) false = box17503_14_gram524_left := by decide +kernel

private def box17503_14_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram524_run0 0 0 1 8 (56924552795319) true).map Grid.toRows)
private def box17503_14_gram524_right : Option (Grid 11) := box17503_14_gram524_rightRows.map Grid.ofRows
private theorem box17503_14_gram524_right_eq : splitChild? row17503Orientation.signs box17503_14_gram524_run0 0 0 1 8 (56924552795319) true = box17503_14_gram524_right := by decide +kernel

private def box17503_14_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram524_left.bind (run row17503Orientation.signs 4 0xa073a320a081a871))).map Grid.toRows)
private def box17503_14_gram525_run0 : Option (Grid 11) := box17503_14_gram525_run0Rows.map Grid.ofRows
private theorem box17503_14_gram525_run0_eq : (box17503_14_gram524_left.bind (run row17503Orientation.signs 4 0xa073a320a081a871)) = box17503_14_gram525_run0 := by decide +kernel

private theorem box17503_14_gram525_run : box17503_14_gram524_left.bind (run row17503Orientation.signs 4 0xa073a320a081a871) = box17503_14_gram525_run0 :=
  box17503_14_gram525_run0_eq

def box17503_14_gram525 : Tree 11 := .close 4 0xa073a320a081a871
private theorem box17503_14_gram525_checked : box17503_14_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram524_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram525_run (by decide +kernel)

private def box17503_14_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram524_right.bind (run row17503Orientation.signs 6 0x81a787a3a87387a1a381a871))).map Grid.toRows)
private def box17503_14_gram526_run0 : Option (Grid 11) := box17503_14_gram526_run0Rows.map Grid.ofRows
private theorem box17503_14_gram526_run0_eq : (box17503_14_gram524_right.bind (run row17503Orientation.signs 6 0x81a787a3a87387a1a381a871)) = box17503_14_gram526_run0 := by decide +kernel

private theorem box17503_14_gram526_run : box17503_14_gram524_right.bind (run row17503Orientation.signs 6 0x81a787a3a87387a1a381a871) = box17503_14_gram526_run0 :=
  box17503_14_gram526_run0_eq

def box17503_14_gram526 : Tree 11 := .close 6 0x81a787a3a87387a1a381a871
private theorem box17503_14_gram526_checked : box17503_14_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram524_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram526_run (by decide +kernel)

def box17503_14_gram524 : Tree 11 := .split 7 0xa07187a37081a38787a3a38787a1 1 8 (56924552795319) box17503_14_gram525 box17503_14_gram526
private theorem box17503_14_gram524_checked : box17503_14_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram522_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram524_run box17503_14_gram524_left_eq box17503_14_gram524_right_eq box17503_14_gram525_checked box17503_14_gram526_checked

def box17503_14_gram522 : Tree 11 := .split 0 0x0 8 10 (-52726045636846) box17503_14_gram523 box17503_14_gram524
private theorem box17503_14_gram522_checked : box17503_14_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram520_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram522_run box17503_14_gram522_left_eq box17503_14_gram522_right_eq box17503_14_gram523_checked box17503_14_gram524_checked

def box17503_14_gram520 : Tree 11 := .split 2 0x87a18731 1 10 (52726045636846) box17503_14_gram521 box17503_14_gram522
theorem box17503_14_gram520_checked : box17503_14_gram520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram519_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram520_run box17503_14_gram520_left_eq box17503_14_gram520_right_eq box17503_14_gram521_checked box17503_14_gram522_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
