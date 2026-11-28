module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram47_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_5_gram87_run0 : Option (Grid 11) := box36647_5_gram87_run0Rows.map Grid.ofRows
private theorem box36647_5_gram87_run0_eq : (box36647_5_gram47_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_5_gram87_run0 := by decide +kernel

private theorem box36647_5_gram87_run : box36647_5_gram47_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_5_gram87_run0 :=
  box36647_5_gram87_run0_eq

private def box36647_5_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram87_run0 0 0 5 6 (43582074770383) false).map Grid.toRows)
private def box36647_5_gram87_left : Option (Grid 11) := box36647_5_gram87_leftRows.map Grid.ofRows
private theorem box36647_5_gram87_left_eq : splitChild? row36647Orientation.signs box36647_5_gram87_run0 0 0 5 6 (43582074770383) false = box36647_5_gram87_left := by decide +kernel

private def box36647_5_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram87_run0 0 0 5 6 (43582074770383) true).map Grid.toRows)
private def box36647_5_gram87_right : Option (Grid 11) := box36647_5_gram87_rightRows.map Grid.ofRows
private theorem box36647_5_gram87_right_eq : splitChild? row36647Orientation.signs box36647_5_gram87_run0 0 0 5 6 (43582074770383) true = box36647_5_gram87_right := by decide +kernel

private def box36647_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram87_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564))).map Grid.toRows)
private def box36647_5_gram88_run0 : Option (Grid 11) := box36647_5_gram88_run0Rows.map Grid.ofRows
private theorem box36647_5_gram88_run0_eq : (box36647_5_gram87_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564)) = box36647_5_gram88_run0 := by decide +kernel

private theorem box36647_5_gram88_run : box36647_5_gram87_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564) = box36647_5_gram88_run0 :=
  box36647_5_gram88_run0_eq

def box36647_5_gram88 : Tree 11 := .close 7 0x65416194915465a261a5a2659564
private theorem box36647_5_gram88_checked : box36647_5_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram87_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram88_run (by decide +kernel)

private theorem box36647_5_gram89_run : box36647_5_gram87_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram87_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram87_right

private def box36647_5_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram87_right 0 0 4 5 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram89_left : Option (Grid 11) := box36647_5_gram89_leftRows.map Grid.ofRows
private theorem box36647_5_gram89_left_eq : splitChild? row36647Orientation.signs box36647_5_gram87_right 0 0 4 5 (69117883029706) false = box36647_5_gram89_left := by decide +kernel

private def box36647_5_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram87_right 0 0 4 5 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram89_right : Option (Grid 11) := box36647_5_gram89_rightRows.map Grid.ofRows
private theorem box36647_5_gram89_right_eq : splitChild? row36647Orientation.signs box36647_5_gram87_right 0 0 4 5 (69117883029706) true = box36647_5_gram89_right := by decide +kernel

private def box36647_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram89_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154))).map Grid.toRows)
private def box36647_5_gram90_run0 : Option (Grid 11) := box36647_5_gram90_run0Rows.map Grid.ofRows
private theorem box36647_5_gram90_run0_eq : (box36647_5_gram89_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154)) = box36647_5_gram90_run0 := by decide +kernel

private theorem box36647_5_gram90_run : box36647_5_gram89_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154) = box36647_5_gram90_run0 :=
  box36647_5_gram90_run0_eq

def box36647_5_gram90 : Tree 11 := .close 6 0x6542425121a6426561949154
private theorem box36647_5_gram90_checked : box36647_5_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram89_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram90_run (by decide +kernel)

private def box36647_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram89_right.bind (run row36647Orientation.signs 7 0x546264526542425121a661949154))).map Grid.toRows)
private def box36647_5_gram91_run0 : Option (Grid 11) := box36647_5_gram91_run0Rows.map Grid.ofRows
private theorem box36647_5_gram91_run0_eq : (box36647_5_gram89_right.bind (run row36647Orientation.signs 7 0x546264526542425121a661949154)) = box36647_5_gram91_run0 := by decide +kernel

private theorem box36647_5_gram91_run : box36647_5_gram89_right.bind (run row36647Orientation.signs 7 0x546264526542425121a661949154) = box36647_5_gram91_run0 :=
  box36647_5_gram91_run0_eq

def box36647_5_gram91 : Tree 11 := .close 7 0x546264526542425121a661949154
private theorem box36647_5_gram91_checked : box36647_5_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram89_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram91_run (by decide +kernel)

def box36647_5_gram89 : Tree 11 := .split 0 0x0 4 5 (69117883029706) box36647_5_gram90 box36647_5_gram91
private theorem box36647_5_gram89_checked : box36647_5_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram87_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram89_run box36647_5_gram89_left_eq box36647_5_gram89_right_eq box36647_5_gram90_checked box36647_5_gram91_checked

def box36647_5_gram87 : Tree 11 := .split 2 0x42a69564 5 6 (43582074770383) box36647_5_gram88 box36647_5_gram89
theorem box36647_5_gram87_checked : box36647_5_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram47_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram87_run box36647_5_gram87_left_eq box36647_5_gram87_right_eq box36647_5_gram88_checked box36647_5_gram89_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
