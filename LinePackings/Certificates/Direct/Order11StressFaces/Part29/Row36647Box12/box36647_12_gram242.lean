module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram204_right.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_12_gram242_run0 : Option (Grid 11) := box36647_12_gram242_run0Rows.map Grid.ofRows
private theorem box36647_12_gram242_run0_eq : (box36647_12_gram204_right.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_12_gram242_run0 := by decide +kernel

private theorem box36647_12_gram242_run : box36647_12_gram204_right.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_12_gram242_run0 :=
  box36647_12_gram242_run0_eq

private def box36647_12_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram242_run0 0 0 5 6 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram242_left : Option (Grid 11) := box36647_12_gram242_leftRows.map Grid.ofRows
private theorem box36647_12_gram242_left_eq : splitChild? row36647Orientation.signs box36647_12_gram242_run0 0 0 5 6 (75534551577465) false = box36647_12_gram242_left := by decide +kernel

private def box36647_12_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram242_run0 0 0 5 6 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram242_right : Option (Grid 11) := box36647_12_gram242_rightRows.map Grid.ofRows
private theorem box36647_12_gram242_right_eq : splitChild? row36647Orientation.signs box36647_12_gram242_run0 0 0 5 6 (75534551577465) true = box36647_12_gram242_right := by decide +kernel

private def box36647_12_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram242_left.bind (run row36647Orientation.signs 7 0x654161526542425121a642656154))).map Grid.toRows)
private def box36647_12_gram243_run0 : Option (Grid 11) := box36647_12_gram243_run0Rows.map Grid.ofRows
private theorem box36647_12_gram243_run0_eq : (box36647_12_gram242_left.bind (run row36647Orientation.signs 7 0x654161526542425121a642656154)) = box36647_12_gram243_run0 := by decide +kernel

private theorem box36647_12_gram243_run : box36647_12_gram242_left.bind (run row36647Orientation.signs 7 0x654161526542425121a642656154) = box36647_12_gram243_run0 :=
  box36647_12_gram243_run0_eq

def box36647_12_gram243 : Tree 11 := .close 7 0x654161526542425121a642656154
private theorem box36647_12_gram243_checked : box36647_12_gram243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram242_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram243_run (by decide +kernel)

private def box36647_12_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram242_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265))).map Grid.toRows)
private def box36647_12_gram244_run0 : Option (Grid 11) := box36647_12_gram244_run0Rows.map Grid.ofRows
private theorem box36647_12_gram244_run0_eq : (box36647_12_gram242_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265)) = box36647_12_gram244_run0 := by decide +kernel

private theorem box36647_12_gram244_run : box36647_12_gram242_right.bind (run row36647Orientation.signs 5 0x6542425121a6a2654265) = box36647_12_gram244_run0 :=
  box36647_12_gram244_run0_eq

def box36647_12_gram244 : Tree 11 := .close 5 0x6542425121a6a2654265
private theorem box36647_12_gram244_checked : box36647_12_gram244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram242_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram244_run (by decide +kernel)

def box36647_12_gram242 : Tree 11 := .split 4 0x6194915442a69564 5 6 (75534551577465) box36647_12_gram243 box36647_12_gram244
theorem box36647_12_gram242_checked : box36647_12_gram242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram204_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram242_run box36647_12_gram242_left_eq box36647_12_gram242_right_eq box36647_12_gram243_checked box36647_12_gram244_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
