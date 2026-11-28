module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram59_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_6_gram109_run0 : Option (Grid 11) := box36647_6_gram109_run0Rows.map Grid.ofRows
private theorem box36647_6_gram109_run0_eq : (box36647_6_gram59_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_6_gram109_run0 := by decide +kernel

private theorem box36647_6_gram109_run : box36647_6_gram59_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_6_gram109_run0 :=
  box36647_6_gram109_run0_eq

private def box36647_6_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram109_run0 0 0 5 6 (44590193718657) false).map Grid.toRows)
private def box36647_6_gram109_left : Option (Grid 11) := box36647_6_gram109_leftRows.map Grid.ofRows
private theorem box36647_6_gram109_left_eq : splitChild? row36647Orientation.signs box36647_6_gram109_run0 0 0 5 6 (44590193718657) false = box36647_6_gram109_left := by decide +kernel

private def box36647_6_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram109_run0 0 0 5 6 (44590193718657) true).map Grid.toRows)
private def box36647_6_gram109_right : Option (Grid 11) := box36647_6_gram109_rightRows.map Grid.ofRows
private theorem box36647_6_gram109_right_eq : splitChild? row36647Orientation.signs box36647_6_gram109_run0 0 0 5 6 (44590193718657) true = box36647_6_gram109_right := by decide +kernel

private def box36647_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram109_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564))).map Grid.toRows)
private def box36647_6_gram110_run0 : Option (Grid 11) := box36647_6_gram110_run0Rows.map Grid.ofRows
private theorem box36647_6_gram110_run0_eq : (box36647_6_gram109_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564)) = box36647_6_gram110_run0 := by decide +kernel

private theorem box36647_6_gram110_run : box36647_6_gram109_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564) = box36647_6_gram110_run0 :=
  box36647_6_gram110_run0_eq

def box36647_6_gram110 : Tree 11 := .close 7 0x65416194915465a261a5a2659564
private theorem box36647_6_gram110_checked : box36647_6_gram110.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram109_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram110_run (by decide +kernel)

private theorem box36647_6_gram111_run : box36647_6_gram109_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram109_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram109_right

private def box36647_6_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram109_right 0 0 4 5 (70029626330934) false).map Grid.toRows)
private def box36647_6_gram111_left : Option (Grid 11) := box36647_6_gram111_leftRows.map Grid.ofRows
private theorem box36647_6_gram111_left_eq : splitChild? row36647Orientation.signs box36647_6_gram109_right 0 0 4 5 (70029626330934) false = box36647_6_gram111_left := by decide +kernel

private def box36647_6_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram109_right 0 0 4 5 (70029626330934) true).map Grid.toRows)
private def box36647_6_gram111_right : Option (Grid 11) := box36647_6_gram111_rightRows.map Grid.ofRows
private theorem box36647_6_gram111_right_eq : splitChild? row36647Orientation.signs box36647_6_gram109_right 0 0 4 5 (70029626330934) true = box36647_6_gram111_right := by decide +kernel

private def box36647_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram111_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154))).map Grid.toRows)
private def box36647_6_gram112_run0 : Option (Grid 11) := box36647_6_gram112_run0Rows.map Grid.ofRows
private theorem box36647_6_gram112_run0_eq : (box36647_6_gram111_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154)) = box36647_6_gram112_run0 := by decide +kernel

private theorem box36647_6_gram112_run : box36647_6_gram111_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154) = box36647_6_gram112_run0 :=
  box36647_6_gram112_run0_eq

def box36647_6_gram112 : Tree 11 := .close 6 0x6542425121a6426561949154
private theorem box36647_6_gram112_checked : box36647_6_gram112.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram111_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram112_run (by decide +kernel)

private def box36647_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram111_right.bind (run row36647Orientation.signs 8 0x6154546261526542425121a661949154))).map Grid.toRows)
private def box36647_6_gram113_run0 : Option (Grid 11) := box36647_6_gram113_run0Rows.map Grid.ofRows
private theorem box36647_6_gram113_run0_eq : (box36647_6_gram111_right.bind (run row36647Orientation.signs 8 0x6154546261526542425121a661949154)) = box36647_6_gram113_run0 := by decide +kernel

private theorem box36647_6_gram113_run : box36647_6_gram111_right.bind (run row36647Orientation.signs 8 0x6154546261526542425121a661949154) = box36647_6_gram113_run0 :=
  box36647_6_gram113_run0_eq

def box36647_6_gram113 : Tree 11 := .close 8 0x6154546261526542425121a661949154
private theorem box36647_6_gram113_checked : box36647_6_gram113.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram111_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram113_run (by decide +kernel)

def box36647_6_gram111 : Tree 11 := .split 0 0x0 4 5 (70029626330934) box36647_6_gram112 box36647_6_gram113
private theorem box36647_6_gram111_checked : box36647_6_gram111.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram109_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram111_run box36647_6_gram111_left_eq box36647_6_gram111_right_eq box36647_6_gram112_checked box36647_6_gram113_checked

def box36647_6_gram109 : Tree 11 := .split 2 0x42a69564 5 6 (44590193718657) box36647_6_gram110 box36647_6_gram111
theorem box36647_6_gram109_checked : box36647_6_gram109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram59_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram109_run box36647_6_gram109_left_eq box36647_6_gram109_right_eq box36647_6_gram110_checked box36647_6_gram111_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
