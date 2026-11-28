module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_10_gram645_run : box36647_10_gram573_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram573_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram573_right

private def box36647_10_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram573_right 0 0 5 6 (48642364048420) false).map Grid.toRows)
private def box36647_10_gram645_left : Option (Grid 11) := box36647_10_gram645_leftRows.map Grid.ofRows
private theorem box36647_10_gram645_left_eq : splitChild? row36647Orientation.signs box36647_10_gram573_right 0 0 5 6 (48642364048420) false = box36647_10_gram645_left := by decide +kernel

private def box36647_10_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram573_right 0 0 5 6 (48642364048420) true).map Grid.toRows)
private def box36647_10_gram645_right : Option (Grid 11) := box36647_10_gram645_rightRows.map Grid.ofRows
private theorem box36647_10_gram645_right_eq : splitChild? row36647Orientation.signs box36647_10_gram573_right 0 0 5 6 (48642364048420) true = box36647_10_gram645_right := by decide +kernel

private def box36647_10_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram645_left.bind (run row36647Orientation.signs 3 0x65a261a5a265))).map Grid.toRows)
private def box36647_10_gram646_run0 : Option (Grid 11) := box36647_10_gram646_run0Rows.map Grid.ofRows
private theorem box36647_10_gram646_run0_eq : (box36647_10_gram645_left.bind (run row36647Orientation.signs 3 0x65a261a5a265)) = box36647_10_gram646_run0 := by decide +kernel

private theorem box36647_10_gram646_run : box36647_10_gram645_left.bind (run row36647Orientation.signs 3 0x65a261a5a265) = box36647_10_gram646_run0 :=
  box36647_10_gram646_run0_eq

private def box36647_10_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram646_run0 0 0 4 6 (-123794306852361) false).map Grid.toRows)
private def box36647_10_gram646_left : Option (Grid 11) := box36647_10_gram646_leftRows.map Grid.ofRows
private theorem box36647_10_gram646_left_eq : splitChild? row36647Orientation.signs box36647_10_gram646_run0 0 0 4 6 (-123794306852361) false = box36647_10_gram646_left := by decide +kernel

private def box36647_10_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram646_run0 0 0 4 6 (-123794306852361) true).map Grid.toRows)
private def box36647_10_gram646_right : Option (Grid 11) := box36647_10_gram646_rightRows.map Grid.ofRows
private theorem box36647_10_gram646_right_eq : splitChild? row36647Orientation.signs box36647_10_gram646_run0 0 0 4 6 (-123794306852361) true = box36647_10_gram646_right := by decide +kernel

private theorem box36647_10_gram647_run : box36647_10_gram646_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram646_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram646_left

private def box36647_10_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram646_left 0 0 4 5 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram647_left : Option (Grid 11) := box36647_10_gram647_leftRows.map Grid.ofRows
private theorem box36647_10_gram647_left_eq : splitChild? row36647Orientation.signs box36647_10_gram646_left 0 0 4 5 (123794306852360) false = box36647_10_gram647_left := by decide +kernel

private def box36647_10_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram646_left 0 0 4 5 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram647_right : Option (Grid 11) := box36647_10_gram647_rightRows.map Grid.ofRows
private theorem box36647_10_gram647_right_eq : splitChild? row36647Orientation.signs box36647_10_gram646_left 0 0 4 5 (123794306852360) true = box36647_10_gram647_right := by decide +kernel

private def box36647_10_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram647_left.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_10_gram648_run0 : Option (Grid 11) := box36647_10_gram648_run0Rows.map Grid.ofRows
private theorem box36647_10_gram648_run0_eq : (box36647_10_gram647_left.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_10_gram648_run0 := by decide +kernel

private theorem box36647_10_gram648_run : box36647_10_gram647_left.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_10_gram648_run0 :=
  box36647_10_gram648_run0_eq

def box36647_10_gram648 : Tree 11 := .close 3 0x619491646154
private theorem box36647_10_gram648_checked : box36647_10_gram648.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram647_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram648_run (by decide +kernel)

private def box36647_10_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram647_right.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_10_gram649_run0 : Option (Grid 11) := box36647_10_gram649_run0Rows.map Grid.ofRows
private theorem box36647_10_gram649_run0_eq : (box36647_10_gram647_right.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_10_gram649_run0 := by decide +kernel

private theorem box36647_10_gram649_run : box36647_10_gram647_right.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_10_gram649_run0 :=
  box36647_10_gram649_run0_eq

def box36647_10_gram649 : Tree 11 := .close 3 0x619491646154
private theorem box36647_10_gram649_checked : box36647_10_gram649.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram647_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram649_run (by decide +kernel)

def box36647_10_gram647 : Tree 11 := .split 0 0x0 4 5 (123794306852360) box36647_10_gram648 box36647_10_gram649
private theorem box36647_10_gram647_checked : box36647_10_gram647.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram646_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram647_run box36647_10_gram647_left_eq box36647_10_gram647_right_eq box36647_10_gram648_checked box36647_10_gram649_checked

private def box36647_10_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram646_right.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_10_gram650_run0 : Option (Grid 11) := box36647_10_gram650_run0Rows.map Grid.ofRows
private theorem box36647_10_gram650_run0_eq : (box36647_10_gram646_right.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_10_gram650_run0 := by decide +kernel

private theorem box36647_10_gram650_run : box36647_10_gram646_right.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_10_gram650_run0 :=
  box36647_10_gram650_run0_eq

def box36647_10_gram650 : Tree 11 := .close 3 0x619491646154
private theorem box36647_10_gram650_checked : box36647_10_gram650.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram646_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram650_run (by decide +kernel)

def box36647_10_gram646 : Tree 11 := .split 3 0x65a261a5a265 4 6 (-123794306852361) box36647_10_gram647 box36647_10_gram650
private theorem box36647_10_gram646_checked : box36647_10_gram646.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram645_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram646_run box36647_10_gram646_left_eq box36647_10_gram646_right_eq box36647_10_gram647_checked box36647_10_gram650_checked

private def box36647_10_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram645_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_10_gram651_run0 : Option (Grid 11) := box36647_10_gram651_run0Rows.map Grid.ofRows
private theorem box36647_10_gram651_run0_eq : (box36647_10_gram645_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_10_gram651_run0 := by decide +kernel

private theorem box36647_10_gram651_run : box36647_10_gram645_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_10_gram651_run0 :=
  box36647_10_gram651_run0_eq

private def box36647_10_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram651_run0 0 0 4 6 (-123794306852361) false).map Grid.toRows)
private def box36647_10_gram651_left : Option (Grid 11) := box36647_10_gram651_leftRows.map Grid.ofRows
private theorem box36647_10_gram651_left_eq : splitChild? row36647Orientation.signs box36647_10_gram651_run0 0 0 4 6 (-123794306852361) false = box36647_10_gram651_left := by decide +kernel

private def box36647_10_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram651_run0 0 0 4 6 (-123794306852361) true).map Grid.toRows)
private def box36647_10_gram651_right : Option (Grid 11) := box36647_10_gram651_rightRows.map Grid.ofRows
private theorem box36647_10_gram651_right_eq : splitChild? row36647Orientation.signs box36647_10_gram651_run0 0 0 4 6 (-123794306852361) true = box36647_10_gram651_right := by decide +kernel

private theorem box36647_10_gram652_run : box36647_10_gram651_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram651_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram651_left

private def box36647_10_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram651_left 0 0 5 6 (73693011649733) false).map Grid.toRows)
private def box36647_10_gram652_left : Option (Grid 11) := box36647_10_gram652_leftRows.map Grid.ofRows
private theorem box36647_10_gram652_left_eq : splitChild? row36647Orientation.signs box36647_10_gram651_left 0 0 5 6 (73693011649733) false = box36647_10_gram652_left := by decide +kernel

private def box36647_10_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram651_left 0 0 5 6 (73693011649733) true).map Grid.toRows)
private def box36647_10_gram652_right : Option (Grid 11) := box36647_10_gram652_rightRows.map Grid.ofRows
private theorem box36647_10_gram652_right_eq : splitChild? row36647Orientation.signs box36647_10_gram651_left 0 0 5 6 (73693011649733) true = box36647_10_gram652_right := by decide +kernel

private def box36647_10_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram652_left.bind (run row36647Orientation.signs 3 0x42a661a59564))).map Grid.toRows)
private def box36647_10_gram653_run0 : Option (Grid 11) := box36647_10_gram653_run0Rows.map Grid.ofRows
private theorem box36647_10_gram653_run0_eq : (box36647_10_gram652_left.bind (run row36647Orientation.signs 3 0x42a661a59564)) = box36647_10_gram653_run0 := by decide +kernel

private theorem box36647_10_gram653_run : box36647_10_gram652_left.bind (run row36647Orientation.signs 3 0x42a661a59564) = box36647_10_gram653_run0 :=
  box36647_10_gram653_run0_eq

private def box36647_10_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram653_run0 0 0 4 5 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram653_left : Option (Grid 11) := box36647_10_gram653_leftRows.map Grid.ofRows
private theorem box36647_10_gram653_left_eq : splitChild? row36647Orientation.signs box36647_10_gram653_run0 0 0 4 5 (123794306852360) false = box36647_10_gram653_left := by decide +kernel

private def box36647_10_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram653_run0 0 0 4 5 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram653_right : Option (Grid 11) := box36647_10_gram653_rightRows.map Grid.ofRows
private theorem box36647_10_gram653_right_eq : splitChild? row36647Orientation.signs box36647_10_gram653_run0 0 0 4 5 (123794306852360) true = box36647_10_gram653_right := by decide +kernel

private def box36647_10_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram653_left.bind (run row36647Orientation.signs 5 0x425121a6426561949154))).map Grid.toRows)
private def box36647_10_gram654_run0 : Option (Grid 11) := box36647_10_gram654_run0Rows.map Grid.ofRows
private theorem box36647_10_gram654_run0_eq : (box36647_10_gram653_left.bind (run row36647Orientation.signs 5 0x425121a6426561949154)) = box36647_10_gram654_run0 := by decide +kernel

private theorem box36647_10_gram654_run : box36647_10_gram653_left.bind (run row36647Orientation.signs 5 0x425121a6426561949154) = box36647_10_gram654_run0 :=
  box36647_10_gram654_run0_eq

def box36647_10_gram654 : Tree 11 := .close 5 0x425121a6426561949154
private theorem box36647_10_gram654_checked : box36647_10_gram654.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram653_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram654_run (by decide +kernel)

private def box36647_10_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram653_right.bind (run row36647Orientation.signs 7 0x54626542425121a6426561949154))).map Grid.toRows)
private def box36647_10_gram655_run0 : Option (Grid 11) := box36647_10_gram655_run0Rows.map Grid.ofRows
private theorem box36647_10_gram655_run0_eq : (box36647_10_gram653_right.bind (run row36647Orientation.signs 7 0x54626542425121a6426561949154)) = box36647_10_gram655_run0 := by decide +kernel

private theorem box36647_10_gram655_run : box36647_10_gram653_right.bind (run row36647Orientation.signs 7 0x54626542425121a6426561949154) = box36647_10_gram655_run0 :=
  box36647_10_gram655_run0_eq

def box36647_10_gram655 : Tree 11 := .close 7 0x54626542425121a6426561949154
private theorem box36647_10_gram655_checked : box36647_10_gram655.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram653_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram655_run (by decide +kernel)

def box36647_10_gram653 : Tree 11 := .split 3 0x42a661a59564 4 5 (123794306852360) box36647_10_gram654 box36647_10_gram655
private theorem box36647_10_gram653_checked : box36647_10_gram653.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram652_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram653_run box36647_10_gram653_left_eq box36647_10_gram653_right_eq box36647_10_gram654_checked box36647_10_gram655_checked

private def box36647_10_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram652_right.bind (run row36647Orientation.signs 2 0x6152a265))).map Grid.toRows)
private def box36647_10_gram656_run0 : Option (Grid 11) := box36647_10_gram656_run0Rows.map Grid.ofRows
private theorem box36647_10_gram656_run0_eq : (box36647_10_gram652_right.bind (run row36647Orientation.signs 2 0x6152a265)) = box36647_10_gram656_run0 := by decide +kernel

private theorem box36647_10_gram656_run : box36647_10_gram652_right.bind (run row36647Orientation.signs 2 0x6152a265) = box36647_10_gram656_run0 :=
  box36647_10_gram656_run0_eq

private def box36647_10_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram656_run0 0 0 4 5 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram656_left : Option (Grid 11) := box36647_10_gram656_leftRows.map Grid.ofRows
private theorem box36647_10_gram656_left_eq : splitChild? row36647Orientation.signs box36647_10_gram656_run0 0 0 4 5 (123794306852360) false = box36647_10_gram656_left := by decide +kernel

private def box36647_10_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram656_run0 0 0 4 5 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram656_right : Option (Grid 11) := box36647_10_gram656_rightRows.map Grid.ofRows
private theorem box36647_10_gram656_right_eq : splitChild? row36647Orientation.signs box36647_10_gram656_run0 0 0 4 5 (123794306852360) true = box36647_10_gram656_right := by decide +kernel

private def box36647_10_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram656_left.bind (run row36647Orientation.signs 6 0x6542425142a621a661949154))).map Grid.toRows)
private def box36647_10_gram657_run0 : Option (Grid 11) := box36647_10_gram657_run0Rows.map Grid.ofRows
private theorem box36647_10_gram657_run0_eq : (box36647_10_gram656_left.bind (run row36647Orientation.signs 6 0x6542425142a621a661949154)) = box36647_10_gram657_run0 := by decide +kernel

private theorem box36647_10_gram657_run : box36647_10_gram656_left.bind (run row36647Orientation.signs 6 0x6542425142a621a661949154) = box36647_10_gram657_run0 :=
  box36647_10_gram657_run0_eq

def box36647_10_gram657 : Tree 11 := .close 6 0x6542425142a621a661949154
private theorem box36647_10_gram657_checked : box36647_10_gram657.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram656_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram657_run (by decide +kernel)

private def box36647_10_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram656_right.bind (run row36647Orientation.signs 7 0x6542425142a621a6a46561949154))).map Grid.toRows)
private def box36647_10_gram658_run0 : Option (Grid 11) := box36647_10_gram658_run0Rows.map Grid.ofRows
private theorem box36647_10_gram658_run0_eq : (box36647_10_gram656_right.bind (run row36647Orientation.signs 7 0x6542425142a621a6a46561949154)) = box36647_10_gram658_run0 := by decide +kernel

private theorem box36647_10_gram658_run : box36647_10_gram656_right.bind (run row36647Orientation.signs 7 0x6542425142a621a6a46561949154) = box36647_10_gram658_run0 :=
  box36647_10_gram658_run0_eq

def box36647_10_gram658 : Tree 11 := .close 7 0x6542425142a621a6a46561949154
private theorem box36647_10_gram658_checked : box36647_10_gram658.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram656_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram658_run (by decide +kernel)

def box36647_10_gram656 : Tree 11 := .split 2 0x6152a265 4 5 (123794306852360) box36647_10_gram657 box36647_10_gram658
private theorem box36647_10_gram656_checked : box36647_10_gram656.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram652_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram656_run box36647_10_gram656_left_eq box36647_10_gram656_right_eq box36647_10_gram657_checked box36647_10_gram658_checked

def box36647_10_gram652 : Tree 11 := .split 0 0x0 5 6 (73693011649733) box36647_10_gram653 box36647_10_gram656
private theorem box36647_10_gram652_checked : box36647_10_gram652.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram651_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram652_run box36647_10_gram652_left_eq box36647_10_gram652_right_eq box36647_10_gram653_checked box36647_10_gram656_checked

private def box36647_10_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram651_right.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_10_gram659_run0 : Option (Grid 11) := box36647_10_gram659_run0Rows.map Grid.ofRows
private theorem box36647_10_gram659_run0_eq : (box36647_10_gram651_right.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_10_gram659_run0 := by decide +kernel

private theorem box36647_10_gram659_run : box36647_10_gram651_right.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_10_gram659_run0 :=
  box36647_10_gram659_run0_eq

private def box36647_10_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram659_run0 0 0 5 6 (73693011649733) false).map Grid.toRows)
private def box36647_10_gram659_left : Option (Grid 11) := box36647_10_gram659_leftRows.map Grid.ofRows
private theorem box36647_10_gram659_left_eq : splitChild? row36647Orientation.signs box36647_10_gram659_run0 0 0 5 6 (73693011649733) false = box36647_10_gram659_left := by decide +kernel

private def box36647_10_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram659_run0 0 0 5 6 (73693011649733) true).map Grid.toRows)
private def box36647_10_gram659_right : Option (Grid 11) := box36647_10_gram659_rightRows.map Grid.ofRows
private theorem box36647_10_gram659_right_eq : splitChild? row36647Orientation.signs box36647_10_gram659_run0 0 0 5 6 (73693011649733) true = box36647_10_gram659_right := by decide +kernel

private def box36647_10_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram659_left.bind (run row36647Orientation.signs 4 0x21a661a5a2654265))).map Grid.toRows)
private def box36647_10_gram660_run0 : Option (Grid 11) := box36647_10_gram660_run0Rows.map Grid.ofRows
private theorem box36647_10_gram660_run0_eq : (box36647_10_gram659_left.bind (run row36647Orientation.signs 4 0x21a661a5a2654265)) = box36647_10_gram660_run0 := by decide +kernel

private theorem box36647_10_gram660_run : box36647_10_gram659_left.bind (run row36647Orientation.signs 4 0x21a661a5a2654265) = box36647_10_gram660_run0 :=
  box36647_10_gram660_run0_eq

private def box36647_10_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram660_run0 0 0 4 5 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram660_left : Option (Grid 11) := box36647_10_gram660_leftRows.map Grid.ofRows
private theorem box36647_10_gram660_left_eq : splitChild? row36647Orientation.signs box36647_10_gram660_run0 0 0 4 5 (123794306852360) false = box36647_10_gram660_left := by decide +kernel

private def box36647_10_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram660_run0 0 0 4 5 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram660_right : Option (Grid 11) := box36647_10_gram660_rightRows.map Grid.ofRows
private theorem box36647_10_gram660_right_eq : splitChild? row36647Orientation.signs box36647_10_gram660_run0 0 0 4 5 (123794306852360) true = box36647_10_gram660_right := by decide +kernel

private def box36647_10_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram660_left.bind (run row36647Orientation.signs 3 0x645265424251))).map Grid.toRows)
private def box36647_10_gram661_run0 : Option (Grid 11) := box36647_10_gram661_run0Rows.map Grid.ofRows
private theorem box36647_10_gram661_run0_eq : (box36647_10_gram660_left.bind (run row36647Orientation.signs 3 0x645265424251)) = box36647_10_gram661_run0 := by decide +kernel

private theorem box36647_10_gram661_run : box36647_10_gram660_left.bind (run row36647Orientation.signs 3 0x645265424251) = box36647_10_gram661_run0 :=
  box36647_10_gram661_run0_eq

def box36647_10_gram661 : Tree 11 := .close 3 0x645265424251
private theorem box36647_10_gram661_checked : box36647_10_gram661.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram660_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram661_run (by decide +kernel)

private def box36647_10_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram660_right.bind (run row36647Orientation.signs 4 0x5462645265424251))).map Grid.toRows)
private def box36647_10_gram662_run0 : Option (Grid 11) := box36647_10_gram662_run0Rows.map Grid.ofRows
private theorem box36647_10_gram662_run0_eq : (box36647_10_gram660_right.bind (run row36647Orientation.signs 4 0x5462645265424251)) = box36647_10_gram662_run0 := by decide +kernel

private theorem box36647_10_gram662_run : box36647_10_gram660_right.bind (run row36647Orientation.signs 4 0x5462645265424251) = box36647_10_gram662_run0 :=
  box36647_10_gram662_run0_eq

def box36647_10_gram662 : Tree 11 := .close 4 0x5462645265424251
private theorem box36647_10_gram662_checked : box36647_10_gram662.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram660_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram662_run (by decide +kernel)

def box36647_10_gram660 : Tree 11 := .split 4 0x21a661a5a2654265 4 5 (123794306852360) box36647_10_gram661 box36647_10_gram662
private theorem box36647_10_gram660_checked : box36647_10_gram660.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram659_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram660_run box36647_10_gram660_left_eq box36647_10_gram660_right_eq box36647_10_gram661_checked box36647_10_gram662_checked

private def box36647_10_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram659_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a2656152))).map Grid.toRows)
private def box36647_10_gram663_run0 : Option (Grid 11) := box36647_10_gram663_run0Rows.map Grid.ofRows
private theorem box36647_10_gram663_run0_eq : (box36647_10_gram659_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a2656152)) = box36647_10_gram663_run0 := by decide +kernel

private theorem box36647_10_gram663_run : box36647_10_gram659_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a2656152) = box36647_10_gram663_run0 :=
  box36647_10_gram663_run0_eq

def box36647_10_gram663 : Tree 11 := .close 6 0x6542425142a621a6a2656152
private theorem box36647_10_gram663_checked : box36647_10_gram663.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram659_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram663_run (by decide +kernel)

def box36647_10_gram659 : Tree 11 := .split 2 0x42a66194 5 6 (73693011649733) box36647_10_gram660 box36647_10_gram663
private theorem box36647_10_gram659_checked : box36647_10_gram659.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram651_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram659_run box36647_10_gram659_left_eq box36647_10_gram659_right_eq box36647_10_gram660_checked box36647_10_gram663_checked

def box36647_10_gram651 : Tree 11 := .split 1 0xa265 4 6 (-123794306852361) box36647_10_gram652 box36647_10_gram659
private theorem box36647_10_gram651_checked : box36647_10_gram651.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram645_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram651_run box36647_10_gram651_left_eq box36647_10_gram651_right_eq box36647_10_gram652_checked box36647_10_gram659_checked

def box36647_10_gram645 : Tree 11 := .split 0 0x0 5 6 (48642364048420) box36647_10_gram646 box36647_10_gram651
theorem box36647_10_gram645_checked : box36647_10_gram645.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram573_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram645_run box36647_10_gram645_left_eq box36647_10_gram645_right_eq box36647_10_gram646_checked box36647_10_gram651_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
