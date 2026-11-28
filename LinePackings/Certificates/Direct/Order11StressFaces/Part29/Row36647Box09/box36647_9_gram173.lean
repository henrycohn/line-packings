module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram91_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_9_gram173_run0 : Option (Grid 11) := box36647_9_gram173_run0Rows.map Grid.ofRows
private theorem box36647_9_gram173_run0_eq : (box36647_9_gram91_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_9_gram173_run0 := by decide +kernel

private theorem box36647_9_gram173_run : box36647_9_gram91_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_9_gram173_run0 :=
  box36647_9_gram173_run0_eq

private def box36647_9_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram173_run0 0 0 5 6 (47626367285479) false).map Grid.toRows)
private def box36647_9_gram173_left : Option (Grid 11) := box36647_9_gram173_leftRows.map Grid.ofRows
private theorem box36647_9_gram173_left_eq : splitChild? row36647Orientation.signs box36647_9_gram173_run0 0 0 5 6 (47626367285479) false = box36647_9_gram173_left := by decide +kernel

private def box36647_9_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram173_run0 0 0 5 6 (47626367285479) true).map Grid.toRows)
private def box36647_9_gram173_right : Option (Grid 11) := box36647_9_gram173_rightRows.map Grid.ofRows
private theorem box36647_9_gram173_right_eq : splitChild? row36647Orientation.signs box36647_9_gram173_run0 0 0 5 6 (47626367285479) true = box36647_9_gram173_right := by decide +kernel

private def box36647_9_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram173_left.bind (run row36647Orientation.signs 8 0x615461525461654121a66194915465a261a5a2659564))).map Grid.toRows)
private def box36647_9_gram174_run0 : Option (Grid 11) := box36647_9_gram174_run0Rows.map Grid.ofRows
private theorem box36647_9_gram174_run0_eq : (box36647_9_gram173_left.bind (run row36647Orientation.signs 8 0x615461525461654121a66194915465a261a5a2659564)) = box36647_9_gram174_run0 := by decide +kernel

private def box36647_9_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram174_run0.bind (run row36647Orientation.signs 3 0x615461525461))).map Grid.toRows)
private def box36647_9_gram174_run8 : Option (Grid 11) := box36647_9_gram174_run8Rows.map Grid.ofRows
private theorem box36647_9_gram174_run8_eq : (box36647_9_gram174_run0.bind (run row36647Orientation.signs 3 0x615461525461)) = box36647_9_gram174_run8 := by decide +kernel

private theorem box36647_9_gram174_run : box36647_9_gram173_left.bind (run row36647Orientation.signs 11 0x615461525461654121a66194915465a261a5a2659564) = box36647_9_gram174_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x615461525461654121a66194915465a261a5a2659564 box36647_9_gram174_run0_eq (box36647_9_gram174_run8_eq)

def box36647_9_gram174 : Tree 11 := .close 11 0x615461525461654121a66194915465a261a5a2659564
private theorem box36647_9_gram174_checked : box36647_9_gram174.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram173_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram174_run (by decide +kernel)

private theorem box36647_9_gram175_run : box36647_9_gram173_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram173_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram173_right

private def box36647_9_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram173_right 0 0 4 5 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram175_left : Option (Grid 11) := box36647_9_gram175_leftRows.map Grid.ofRows
private theorem box36647_9_gram175_left_eq : splitChild? row36647Orientation.signs box36647_9_gram173_right 0 0 4 5 (72774703502950) false = box36647_9_gram175_left := by decide +kernel

private def box36647_9_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram173_right 0 0 4 5 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram175_right : Option (Grid 11) := box36647_9_gram175_rightRows.map Grid.ofRows
private theorem box36647_9_gram175_right_eq : splitChild? row36647Orientation.signs box36647_9_gram173_right 0 0 4 5 (72774703502950) true = box36647_9_gram175_right := by decide +kernel

private def box36647_9_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram175_left.bind (run row36647Orientation.signs 7 0x546264526542425121a661949154))).map Grid.toRows)
private def box36647_9_gram176_run0 : Option (Grid 11) := box36647_9_gram176_run0Rows.map Grid.ofRows
private theorem box36647_9_gram176_run0_eq : (box36647_9_gram175_left.bind (run row36647Orientation.signs 7 0x546264526542425121a661949154)) = box36647_9_gram176_run0 := by decide +kernel

private theorem box36647_9_gram176_run : box36647_9_gram175_left.bind (run row36647Orientation.signs 7 0x546264526542425121a661949154) = box36647_9_gram176_run0 :=
  box36647_9_gram176_run0_eq

def box36647_9_gram176 : Tree 11 := .close 7 0x546264526542425121a661949154
private theorem box36647_9_gram176_checked : box36647_9_gram176.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram175_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram176_run (by decide +kernel)

private def box36647_9_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram175_right.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a6619491549564))).map Grid.toRows)
private def box36647_9_gram177_run0 : Option (Grid 11) := box36647_9_gram177_run0Rows.map Grid.ofRows
private theorem box36647_9_gram177_run0_eq : (box36647_9_gram175_right.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a6619491549564)) = box36647_9_gram177_run0 := by decide +kernel

private def box36647_9_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram177_run0.bind (run row36647Orientation.signs 2 0x61545462))).map Grid.toRows)
private def box36647_9_gram177_run8 : Option (Grid 11) := box36647_9_gram177_run8Rows.map Grid.ofRows
private theorem box36647_9_gram177_run8_eq : (box36647_9_gram177_run0.bind (run row36647Orientation.signs 2 0x61545462)) = box36647_9_gram177_run8 := by decide +kernel

private theorem box36647_9_gram177_run : box36647_9_gram175_right.bind (run row36647Orientation.signs 10 0x61545462645261526542425121a6619491549564) = box36647_9_gram177_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x61545462645261526542425121a6619491549564 box36647_9_gram177_run0_eq (box36647_9_gram177_run8_eq)

def box36647_9_gram177 : Tree 11 := .close 10 0x61545462645261526542425121a6619491549564
private theorem box36647_9_gram177_checked : box36647_9_gram177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram175_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram177_run (by decide +kernel)

def box36647_9_gram175 : Tree 11 := .split 0 0x0 4 5 (72774703502950) box36647_9_gram176 box36647_9_gram177
private theorem box36647_9_gram175_checked : box36647_9_gram175.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram173_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram175_run box36647_9_gram175_left_eq box36647_9_gram175_right_eq box36647_9_gram176_checked box36647_9_gram177_checked

def box36647_9_gram173 : Tree 11 := .split 2 0x42a69564 5 6 (47626367285479) box36647_9_gram174 box36647_9_gram175
theorem box36647_9_gram173_checked : box36647_9_gram173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram91_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram173_run box36647_9_gram173_left_eq box36647_9_gram173_right_eq box36647_9_gram174_checked box36647_9_gram175_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
