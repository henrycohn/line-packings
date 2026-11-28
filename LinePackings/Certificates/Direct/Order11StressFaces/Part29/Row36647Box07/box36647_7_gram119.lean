module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram67_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_7_gram119_run0 : Option (Grid 11) := box36647_7_gram119_run0Rows.map Grid.ofRows
private theorem box36647_7_gram119_run0_eq : (box36647_7_gram67_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_7_gram119_run0 := by decide +kernel

private theorem box36647_7_gram119_run : box36647_7_gram67_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_7_gram119_run0 :=
  box36647_7_gram119_run0_eq

private def box36647_7_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram119_run0 0 0 5 6 (45600282120599) false).map Grid.toRows)
private def box36647_7_gram119_left : Option (Grid 11) := box36647_7_gram119_leftRows.map Grid.ofRows
private theorem box36647_7_gram119_left_eq : splitChild? row36647Orientation.signs box36647_7_gram119_run0 0 0 5 6 (45600282120599) false = box36647_7_gram119_left := by decide +kernel

private def box36647_7_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram119_run0 0 0 5 6 (45600282120599) true).map Grid.toRows)
private def box36647_7_gram119_right : Option (Grid 11) := box36647_7_gram119_rightRows.map Grid.ofRows
private theorem box36647_7_gram119_right_eq : splitChild? row36647Orientation.signs box36647_7_gram119_run0 0 0 5 6 (45600282120599) true = box36647_7_gram119_right := by decide +kernel

private def box36647_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram119_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564))).map Grid.toRows)
private def box36647_7_gram120_run0 : Option (Grid 11) := box36647_7_gram120_run0Rows.map Grid.ofRows
private theorem box36647_7_gram120_run0_eq : (box36647_7_gram119_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564)) = box36647_7_gram120_run0 := by decide +kernel

private theorem box36647_7_gram120_run : box36647_7_gram119_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564) = box36647_7_gram120_run0 :=
  box36647_7_gram120_run0_eq

def box36647_7_gram120 : Tree 11 := .close 7 0x65416194915465a261a5a2659564
private theorem box36647_7_gram120_checked : box36647_7_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram119_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram120_run (by decide +kernel)

private theorem box36647_7_gram121_run : box36647_7_gram119_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram119_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram119_right

private def box36647_7_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram119_right 0 0 4 5 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram121_left : Option (Grid 11) := box36647_7_gram121_leftRows.map Grid.ofRows
private theorem box36647_7_gram121_left_eq : splitChild? row36647Orientation.signs box36647_7_gram119_right 0 0 4 5 (70943010843551) false = box36647_7_gram121_left := by decide +kernel

private def box36647_7_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram119_right 0 0 4 5 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram121_right : Option (Grid 11) := box36647_7_gram121_rightRows.map Grid.ofRows
private theorem box36647_7_gram121_right_eq : splitChild? row36647Orientation.signs box36647_7_gram119_right 0 0 4 5 (70943010843551) true = box36647_7_gram121_right := by decide +kernel

private def box36647_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram121_left.bind (run row36647Orientation.signs 7 0x64526542425121a6426561949154))).map Grid.toRows)
private def box36647_7_gram122_run0 : Option (Grid 11) := box36647_7_gram122_run0Rows.map Grid.ofRows
private theorem box36647_7_gram122_run0_eq : (box36647_7_gram121_left.bind (run row36647Orientation.signs 7 0x64526542425121a6426561949154)) = box36647_7_gram122_run0 := by decide +kernel

private theorem box36647_7_gram122_run : box36647_7_gram121_left.bind (run row36647Orientation.signs 7 0x64526542425121a6426561949154) = box36647_7_gram122_run0 :=
  box36647_7_gram122_run0_eq

def box36647_7_gram122 : Tree 11 := .close 7 0x64526542425121a6426561949154
private theorem box36647_7_gram122_checked : box36647_7_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram121_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram122_run (by decide +kernel)

private def box36647_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram121_right.bind (run row36647Orientation.signs 8 0x542121a642656154546264526542425121a661949154))).map Grid.toRows)
private def box36647_7_gram123_run0 : Option (Grid 11) := box36647_7_gram123_run0Rows.map Grid.ofRows
private theorem box36647_7_gram123_run0_eq : (box36647_7_gram121_right.bind (run row36647Orientation.signs 8 0x542121a642656154546264526542425121a661949154)) = box36647_7_gram123_run0 := by decide +kernel

private def box36647_7_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram123_run0.bind (run row36647Orientation.signs 3 0x542121a64265))).map Grid.toRows)
private def box36647_7_gram123_run8 : Option (Grid 11) := box36647_7_gram123_run8Rows.map Grid.ofRows
private theorem box36647_7_gram123_run8_eq : (box36647_7_gram123_run0.bind (run row36647Orientation.signs 3 0x542121a64265)) = box36647_7_gram123_run8 := by decide +kernel

private theorem box36647_7_gram123_run : box36647_7_gram121_right.bind (run row36647Orientation.signs 11 0x542121a642656154546264526542425121a661949154) = box36647_7_gram123_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x542121a642656154546264526542425121a661949154 box36647_7_gram123_run0_eq (box36647_7_gram123_run8_eq)

def box36647_7_gram123 : Tree 11 := .close 11 0x542121a642656154546264526542425121a661949154
private theorem box36647_7_gram123_checked : box36647_7_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram121_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram123_run (by decide +kernel)

def box36647_7_gram121 : Tree 11 := .split 0 0x0 4 5 (70943010843551) box36647_7_gram122 box36647_7_gram123
private theorem box36647_7_gram121_checked : box36647_7_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram119_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram121_run box36647_7_gram121_left_eq box36647_7_gram121_right_eq box36647_7_gram122_checked box36647_7_gram123_checked

def box36647_7_gram119 : Tree 11 := .split 2 0x42a69564 5 6 (45600282120599) box36647_7_gram120 box36647_7_gram121
theorem box36647_7_gram119_checked : box36647_7_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram67_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram119_run box36647_7_gram119_left_eq box36647_7_gram119_right_eq box36647_7_gram120_checked box36647_7_gram121_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
