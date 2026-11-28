module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram230_right.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_13_gram278_run0 : Option (Grid 11) := box36647_13_gram278_run0Rows.map Grid.ofRows
private theorem box36647_13_gram278_run0_eq : (box36647_13_gram230_right.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_13_gram278_run0 := by decide +kernel

private theorem box36647_13_gram278_run : box36647_13_gram230_right.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_13_gram278_run0 :=
  box36647_13_gram278_run0_eq

private def box36647_13_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram278_run0 0 0 5 6 (76457783358413) false).map Grid.toRows)
private def box36647_13_gram278_left : Option (Grid 11) := box36647_13_gram278_leftRows.map Grid.ofRows
private theorem box36647_13_gram278_left_eq : splitChild? row36647Orientation.signs box36647_13_gram278_run0 0 0 5 6 (76457783358413) false = box36647_13_gram278_left := by decide +kernel

private def box36647_13_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram278_run0 0 0 5 6 (76457783358413) true).map Grid.toRows)
private def box36647_13_gram278_right : Option (Grid 11) := box36647_13_gram278_rightRows.map Grid.ofRows
private theorem box36647_13_gram278_right_eq : splitChild? row36647Orientation.signs box36647_13_gram278_run0 0 0 5 6 (76457783358413) true = box36647_13_gram278_right := by decide +kernel

private def box36647_13_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram278_left.bind (run row36647Orientation.signs 8 0x65426451425165414265546261526542425121a642656154))).map Grid.toRows)
private def box36647_13_gram279_run0 : Option (Grid 11) := box36647_13_gram279_run0Rows.map Grid.ofRows
private theorem box36647_13_gram279_run0_eq : (box36647_13_gram278_left.bind (run row36647Orientation.signs 8 0x65426451425165414265546261526542425121a642656154)) = box36647_13_gram279_run0 := by decide +kernel

private def box36647_13_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram279_run0.bind (run row36647Orientation.signs 4 0x6542645142516541))).map Grid.toRows)
private def box36647_13_gram279_run8 : Option (Grid 11) := box36647_13_gram279_run8Rows.map Grid.ofRows
private theorem box36647_13_gram279_run8_eq : (box36647_13_gram279_run0.bind (run row36647Orientation.signs 4 0x6542645142516541)) = box36647_13_gram279_run8 := by decide +kernel

private theorem box36647_13_gram279_run : box36647_13_gram278_left.bind (run row36647Orientation.signs 12 0x65426451425165414265546261526542425121a642656154) = box36647_13_gram279_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x65426451425165414265546261526542425121a642656154 box36647_13_gram279_run0_eq (box36647_13_gram279_run8_eq)

def box36647_13_gram279 : Tree 11 := .close 12 0x65426451425165414265546261526542425121a642656154
private theorem box36647_13_gram279_checked : box36647_13_gram279.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram278_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram279_run (by decide +kernel)

private def box36647_13_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram278_right.bind (run row36647Orientation.signs 7 0x654242512154425121a6a2654265))).map Grid.toRows)
private def box36647_13_gram280_run0 : Option (Grid 11) := box36647_13_gram280_run0Rows.map Grid.ofRows
private theorem box36647_13_gram280_run0_eq : (box36647_13_gram278_right.bind (run row36647Orientation.signs 7 0x654242512154425121a6a2654265)) = box36647_13_gram280_run0 := by decide +kernel

private theorem box36647_13_gram280_run : box36647_13_gram278_right.bind (run row36647Orientation.signs 7 0x654242512154425121a6a2654265) = box36647_13_gram280_run0 :=
  box36647_13_gram280_run0_eq

def box36647_13_gram280 : Tree 11 := .close 7 0x654242512154425121a6a2654265
private theorem box36647_13_gram280_checked : box36647_13_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram278_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram280_run (by decide +kernel)

def box36647_13_gram278 : Tree 11 := .split 4 0x6194915442a69564 5 6 (76457783358413) box36647_13_gram279 box36647_13_gram280
theorem box36647_13_gram278_checked : box36647_13_gram278.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram230_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram278_run box36647_13_gram278_left_eq box36647_13_gram278_right_eq box36647_13_gram279_checked box36647_13_gram280_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
