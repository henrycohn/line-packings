module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_8_gram517_run : box36647_8_gram453_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram453_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram453_right

private def box36647_8_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram453_right 0 0 5 6 (46612339976207) false).map Grid.toRows)
private def box36647_8_gram517_left : Option (Grid 11) := box36647_8_gram517_leftRows.map Grid.ofRows
private theorem box36647_8_gram517_left_eq : splitChild? row36647Orientation.signs box36647_8_gram453_right 0 0 5 6 (46612339976207) false = box36647_8_gram517_left := by decide +kernel

private def box36647_8_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram453_right 0 0 5 6 (46612339976207) true).map Grid.toRows)
private def box36647_8_gram517_right : Option (Grid 11) := box36647_8_gram517_rightRows.map Grid.ofRows
private theorem box36647_8_gram517_right_eq : splitChild? row36647Orientation.signs box36647_8_gram453_right 0 0 5 6 (46612339976207) true = box36647_8_gram517_right := by decide +kernel

private def box36647_8_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram517_left.bind (run row36647Orientation.signs 3 0xa265619461a5))).map Grid.toRows)
private def box36647_8_gram518_run0 : Option (Grid 11) := box36647_8_gram518_run0Rows.map Grid.ofRows
private theorem box36647_8_gram518_run0_eq : (box36647_8_gram517_left.bind (run row36647Orientation.signs 3 0xa265619461a5)) = box36647_8_gram518_run0 := by decide +kernel

private theorem box36647_8_gram518_run : box36647_8_gram517_left.bind (run row36647Orientation.signs 3 0xa265619461a5) = box36647_8_gram518_run0 :=
  box36647_8_gram518_run0_eq

private def box36647_8_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram518_run0 0 0 4 5 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram518_left : Option (Grid 11) := box36647_8_gram518_leftRows.map Grid.ofRows
private theorem box36647_8_gram518_left_eq : splitChild? row36647Orientation.signs box36647_8_gram518_run0 0 0 4 5 (122349429750258) false = box36647_8_gram518_left := by decide +kernel

private def box36647_8_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram518_run0 0 0 4 5 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram518_right : Option (Grid 11) := box36647_8_gram518_rightRows.map Grid.ofRows
private theorem box36647_8_gram518_right_eq : splitChild? row36647Orientation.signs box36647_8_gram518_run0 0 0 4 5 (122349429750258) true = box36647_8_gram518_right := by decide +kernel

private def box36647_8_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram518_left.bind (run row36647Orientation.signs 4 0x61949164615465a2))).map Grid.toRows)
private def box36647_8_gram519_run0 : Option (Grid 11) := box36647_8_gram519_run0Rows.map Grid.ofRows
private theorem box36647_8_gram519_run0_eq : (box36647_8_gram518_left.bind (run row36647Orientation.signs 4 0x61949164615465a2)) = box36647_8_gram519_run0 := by decide +kernel

private theorem box36647_8_gram519_run : box36647_8_gram518_left.bind (run row36647Orientation.signs 4 0x61949164615465a2) = box36647_8_gram519_run0 :=
  box36647_8_gram519_run0_eq

def box36647_8_gram519 : Tree 11 := .close 4 0x61949164615465a2
private theorem box36647_8_gram519_checked : box36647_8_gram519.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram518_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram519_run (by decide +kernel)

private def box36647_8_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram518_right.bind (run row36647Orientation.signs 4 0x61949164615465a2))).map Grid.toRows)
private def box36647_8_gram520_run0 : Option (Grid 11) := box36647_8_gram520_run0Rows.map Grid.ofRows
private theorem box36647_8_gram520_run0_eq : (box36647_8_gram518_right.bind (run row36647Orientation.signs 4 0x61949164615465a2)) = box36647_8_gram520_run0 := by decide +kernel

private theorem box36647_8_gram520_run : box36647_8_gram518_right.bind (run row36647Orientation.signs 4 0x61949164615465a2) = box36647_8_gram520_run0 :=
  box36647_8_gram520_run0_eq

def box36647_8_gram520 : Tree 11 := .close 4 0x61949164615465a2
private theorem box36647_8_gram520_checked : box36647_8_gram520.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram518_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram520_run (by decide +kernel)

def box36647_8_gram518 : Tree 11 := .split 3 0xa265619461a5 4 5 (122349429750258) box36647_8_gram519 box36647_8_gram520
private theorem box36647_8_gram518_checked : box36647_8_gram518.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram517_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram518_run box36647_8_gram518_left_eq box36647_8_gram518_right_eq box36647_8_gram519_checked box36647_8_gram520_checked

private def box36647_8_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram517_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_8_gram521_run0 : Option (Grid 11) := box36647_8_gram521_run0Rows.map Grid.ofRows
private theorem box36647_8_gram521_run0_eq : (box36647_8_gram517_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_8_gram521_run0 := by decide +kernel

private theorem box36647_8_gram521_run : box36647_8_gram517_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_8_gram521_run0 :=
  box36647_8_gram521_run0_eq

private def box36647_8_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram521_run0 0 0 4 5 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram521_left : Option (Grid 11) := box36647_8_gram521_leftRows.map Grid.ofRows
private theorem box36647_8_gram521_left_eq : splitChild? row36647Orientation.signs box36647_8_gram521_run0 0 0 4 5 (122349429750258) false = box36647_8_gram521_left := by decide +kernel

private def box36647_8_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram521_run0 0 0 4 5 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram521_right : Option (Grid 11) := box36647_8_gram521_rightRows.map Grid.ofRows
private theorem box36647_8_gram521_right_eq : splitChild? row36647Orientation.signs box36647_8_gram521_run0 0 0 4 5 (122349429750258) true = box36647_8_gram521_right := by decide +kernel

private def box36647_8_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram521_left.bind (run row36647Orientation.signs 7 0x425121a6615242a621a661949154))).map Grid.toRows)
private def box36647_8_gram522_run0 : Option (Grid 11) := box36647_8_gram522_run0Rows.map Grid.ofRows
private theorem box36647_8_gram522_run0_eq : (box36647_8_gram521_left.bind (run row36647Orientation.signs 7 0x425121a6615242a621a661949154)) = box36647_8_gram522_run0 := by decide +kernel

private theorem box36647_8_gram522_run : box36647_8_gram521_left.bind (run row36647Orientation.signs 7 0x425121a6615242a621a661949154) = box36647_8_gram522_run0 :=
  box36647_8_gram522_run0_eq

private def box36647_8_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram522_run0 0 0 4 6 (-122349429750259) false).map Grid.toRows)
private def box36647_8_gram522_left : Option (Grid 11) := box36647_8_gram522_leftRows.map Grid.ofRows
private theorem box36647_8_gram522_left_eq : splitChild? row36647Orientation.signs box36647_8_gram522_run0 0 0 4 6 (-122349429750259) false = box36647_8_gram522_left := by decide +kernel

private def box36647_8_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram522_run0 0 0 4 6 (-122349429750259) true).map Grid.toRows)
private def box36647_8_gram522_right : Option (Grid 11) := box36647_8_gram522_rightRows.map Grid.ofRows
private theorem box36647_8_gram522_right_eq : splitChild? row36647Orientation.signs box36647_8_gram522_run0 0 0 4 6 (-122349429750259) true = box36647_8_gram522_right := by decide +kernel

private def box36647_8_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram522_left.bind (run row36647Orientation.signs 6 0x6542425121a6619491549564))).map Grid.toRows)
private def box36647_8_gram523_run0 : Option (Grid 11) := box36647_8_gram523_run0Rows.map Grid.ofRows
private theorem box36647_8_gram523_run0_eq : (box36647_8_gram522_left.bind (run row36647Orientation.signs 6 0x6542425121a6619491549564)) = box36647_8_gram523_run0 := by decide +kernel

private theorem box36647_8_gram523_run : box36647_8_gram522_left.bind (run row36647Orientation.signs 6 0x6542425121a6619491549564) = box36647_8_gram523_run0 :=
  box36647_8_gram523_run0_eq

def box36647_8_gram523 : Tree 11 := .close 6 0x6542425121a6619491549564
private theorem box36647_8_gram523_checked : box36647_8_gram523.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram522_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram523_run (by decide +kernel)

private def box36647_8_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram522_right.bind (run row36647Orientation.signs 4 0x6154546261526542))).map Grid.toRows)
private def box36647_8_gram524_run0 : Option (Grid 11) := box36647_8_gram524_run0Rows.map Grid.ofRows
private theorem box36647_8_gram524_run0_eq : (box36647_8_gram522_right.bind (run row36647Orientation.signs 4 0x6154546261526542)) = box36647_8_gram524_run0 := by decide +kernel

private theorem box36647_8_gram524_run : box36647_8_gram522_right.bind (run row36647Orientation.signs 4 0x6154546261526542) = box36647_8_gram524_run0 :=
  box36647_8_gram524_run0_eq

def box36647_8_gram524 : Tree 11 := .close 4 0x6154546261526542
private theorem box36647_8_gram524_checked : box36647_8_gram524.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram522_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram524_run (by decide +kernel)

def box36647_8_gram522 : Tree 11 := .split 7 0x425121a6615242a621a661949154 4 6 (-122349429750259) box36647_8_gram523 box36647_8_gram524
private theorem box36647_8_gram522_checked : box36647_8_gram522.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram521_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram522_run box36647_8_gram522_left_eq box36647_8_gram522_right_eq box36647_8_gram523_checked box36647_8_gram524_checked

private def box36647_8_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram521_right.bind (run row36647Orientation.signs 8 0x6152425121a6615242a621a661949154a451))).map Grid.toRows)
private def box36647_8_gram525_run0 : Option (Grid 11) := box36647_8_gram525_run0Rows.map Grid.ofRows
private theorem box36647_8_gram525_run0_eq : (box36647_8_gram521_right.bind (run row36647Orientation.signs 8 0x6152425121a6615242a621a661949154a451)) = box36647_8_gram525_run0 := by decide +kernel

private def box36647_8_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram525_run0.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_8_gram525_run8 : Option (Grid 11) := box36647_8_gram525_run8Rows.map Grid.ofRows
private theorem box36647_8_gram525_run8_eq : (box36647_8_gram525_run0.bind (run row36647Orientation.signs 1 0x6152)) = box36647_8_gram525_run8 := by decide +kernel

private theorem box36647_8_gram525_run : box36647_8_gram521_right.bind (run row36647Orientation.signs 9 0x6152425121a6615242a621a661949154a451) = box36647_8_gram525_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6152425121a6615242a621a661949154a451 box36647_8_gram525_run0_eq (box36647_8_gram525_run8_eq)

private def box36647_8_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram525_run8 0 0 4 6 (-122349429750259) false).map Grid.toRows)
private def box36647_8_gram525_left : Option (Grid 11) := box36647_8_gram525_leftRows.map Grid.ofRows
private theorem box36647_8_gram525_left_eq : splitChild? row36647Orientation.signs box36647_8_gram525_run8 0 0 4 6 (-122349429750259) false = box36647_8_gram525_left := by decide +kernel

private def box36647_8_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram525_run8 0 0 4 6 (-122349429750259) true).map Grid.toRows)
private def box36647_8_gram525_right : Option (Grid 11) := box36647_8_gram525_rightRows.map Grid.ofRows
private theorem box36647_8_gram525_right_eq : splitChild? row36647Orientation.signs box36647_8_gram525_run8 0 0 4 6 (-122349429750259) true = box36647_8_gram525_right := by decide +kernel

private theorem box36647_8_gram526_run : box36647_8_gram525_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram525_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram525_left

private def box36647_8_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram525_left 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram526_left : Option (Grid 11) := box36647_8_gram526_leftRows.map Grid.ofRows
private theorem box36647_8_gram526_left_eq : splitChild? row36647Orientation.signs box36647_8_gram525_left 0 0 5 6 (71858036567557) false = box36647_8_gram526_left := by decide +kernel

private def box36647_8_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram525_left 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram526_right : Option (Grid 11) := box36647_8_gram526_rightRows.map Grid.ofRows
private theorem box36647_8_gram526_right_eq : splitChild? row36647Orientation.signs box36647_8_gram525_left 0 0 5 6 (71858036567557) true = box36647_8_gram526_right := by decide +kernel

private def box36647_8_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram526_left.bind (run row36647Orientation.signs 3 0x615461526542))).map Grid.toRows)
private def box36647_8_gram527_run0 : Option (Grid 11) := box36647_8_gram527_run0Rows.map Grid.ofRows
private theorem box36647_8_gram527_run0_eq : (box36647_8_gram526_left.bind (run row36647Orientation.signs 3 0x615461526542)) = box36647_8_gram527_run0 := by decide +kernel

private theorem box36647_8_gram527_run : box36647_8_gram526_left.bind (run row36647Orientation.signs 3 0x615461526542) = box36647_8_gram527_run0 :=
  box36647_8_gram527_run0_eq

def box36647_8_gram527 : Tree 11 := .close 3 0x615461526542
private theorem box36647_8_gram527_checked : box36647_8_gram527.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram526_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram527_run (by decide +kernel)

private def box36647_8_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram526_right.bind (run row36647Orientation.signs 4 0x42a6a465a2656542))).map Grid.toRows)
private def box36647_8_gram528_run0 : Option (Grid 11) := box36647_8_gram528_run0Rows.map Grid.ofRows
private theorem box36647_8_gram528_run0_eq : (box36647_8_gram526_right.bind (run row36647Orientation.signs 4 0x42a6a465a2656542)) = box36647_8_gram528_run0 := by decide +kernel

private theorem box36647_8_gram528_run : box36647_8_gram526_right.bind (run row36647Orientation.signs 4 0x42a6a465a2656542) = box36647_8_gram528_run0 :=
  box36647_8_gram528_run0_eq

def box36647_8_gram528 : Tree 11 := .close 4 0x42a6a465a2656542
private theorem box36647_8_gram528_checked : box36647_8_gram528.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram526_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram528_run (by decide +kernel)

def box36647_8_gram526 : Tree 11 := .split 0 0x0 5 6 (71858036567557) box36647_8_gram527 box36647_8_gram528
private theorem box36647_8_gram526_checked : box36647_8_gram526.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram525_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram526_run box36647_8_gram526_left_eq box36647_8_gram526_right_eq box36647_8_gram527_checked box36647_8_gram528_checked

private def box36647_8_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram525_right.bind (run row36647Orientation.signs 2 0x65426541))).map Grid.toRows)
private def box36647_8_gram529_run0 : Option (Grid 11) := box36647_8_gram529_run0Rows.map Grid.ofRows
private theorem box36647_8_gram529_run0_eq : (box36647_8_gram525_right.bind (run row36647Orientation.signs 2 0x65426541)) = box36647_8_gram529_run0 := by decide +kernel

private theorem box36647_8_gram529_run : box36647_8_gram525_right.bind (run row36647Orientation.signs 2 0x65426541) = box36647_8_gram529_run0 :=
  box36647_8_gram529_run0_eq

def box36647_8_gram529 : Tree 11 := .close 2 0x65426541
private theorem box36647_8_gram529_checked : box36647_8_gram529.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram525_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram529_run (by decide +kernel)

def box36647_8_gram525 : Tree 11 := .split 9 0x6152425121a6615242a621a661949154a451 4 6 (-122349429750259) box36647_8_gram526 box36647_8_gram529
private theorem box36647_8_gram525_checked : box36647_8_gram525.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram521_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram525_run box36647_8_gram525_left_eq box36647_8_gram525_right_eq box36647_8_gram526_checked box36647_8_gram529_checked

def box36647_8_gram521 : Tree 11 := .split 1 0xa265 4 5 (122349429750258) box36647_8_gram522 box36647_8_gram525
private theorem box36647_8_gram521_checked : box36647_8_gram521.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram517_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram521_run box36647_8_gram521_left_eq box36647_8_gram521_right_eq box36647_8_gram522_checked box36647_8_gram525_checked

def box36647_8_gram517 : Tree 11 := .split 0 0x0 5 6 (46612339976207) box36647_8_gram518 box36647_8_gram521
theorem box36647_8_gram517_checked : box36647_8_gram517.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram453_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram517_run box36647_8_gram517_left_eq box36647_8_gram517_right_eq box36647_8_gram518_checked box36647_8_gram521_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
