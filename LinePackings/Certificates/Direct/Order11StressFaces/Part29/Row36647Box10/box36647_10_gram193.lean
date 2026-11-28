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
private def box36647_10_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram107_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_10_gram193_run0 : Option (Grid 11) := box36647_10_gram193_run0Rows.map Grid.ofRows
private theorem box36647_10_gram193_run0_eq : (box36647_10_gram107_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_10_gram193_run0 := by decide +kernel

private theorem box36647_10_gram193_run : box36647_10_gram107_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_10_gram193_run0 :=
  box36647_10_gram193_run0_eq

private def box36647_10_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram193_run0 0 0 5 6 (48642364048420) false).map Grid.toRows)
private def box36647_10_gram193_left : Option (Grid 11) := box36647_10_gram193_leftRows.map Grid.ofRows
private theorem box36647_10_gram193_left_eq : splitChild? row36647Orientation.signs box36647_10_gram193_run0 0 0 5 6 (48642364048420) false = box36647_10_gram193_left := by decide +kernel

private def box36647_10_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram193_run0 0 0 5 6 (48642364048420) true).map Grid.toRows)
private def box36647_10_gram193_right : Option (Grid 11) := box36647_10_gram193_rightRows.map Grid.ofRows
private theorem box36647_10_gram193_right_eq : splitChild? row36647Orientation.signs box36647_10_gram193_run0 0 0 5 6 (48642364048420) true = box36647_10_gram193_right := by decide +kernel

private def box36647_10_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram193_left.bind (run row36647Orientation.signs 8 0x61545462645254614251654121a642656194915465a242a661a5a465a2659564))).map Grid.toRows)
private def box36647_10_gram194_run0 : Option (Grid 11) := box36647_10_gram194_run0Rows.map Grid.ofRows
private theorem box36647_10_gram194_run0_eq : (box36647_10_gram193_left.bind (run row36647Orientation.signs 8 0x61545462645254614251654121a642656194915465a242a661a5a465a2659564)) = box36647_10_gram194_run0 := by decide +kernel

private def box36647_10_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram194_run0.bind (run row36647Orientation.signs 8 0x61545462645254614251654121a64265))).map Grid.toRows)
private def box36647_10_gram194_run8 : Option (Grid 11) := box36647_10_gram194_run8Rows.map Grid.ofRows
private theorem box36647_10_gram194_run8_eq : (box36647_10_gram194_run0.bind (run row36647Orientation.signs 8 0x61545462645254614251654121a64265)) = box36647_10_gram194_run8 := by decide +kernel

private theorem box36647_10_gram194_run : box36647_10_gram193_left.bind (run row36647Orientation.signs 16 0x61545462645254614251654121a642656194915465a242a661a5a465a2659564) = box36647_10_gram194_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x61545462645254614251654121a642656194915465a242a661a5a465a2659564 box36647_10_gram194_run0_eq (box36647_10_gram194_run8_eq)

def box36647_10_gram194 : Tree 11 := .close 16 0x61545462645254614251654121a642656194915465a242a661a5a465a2659564
private theorem box36647_10_gram194_checked : box36647_10_gram194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram193_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram194_run (by decide +kernel)

private theorem box36647_10_gram195_run : box36647_10_gram193_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram193_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram193_right

private def box36647_10_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram193_right 0 0 4 5 (73693011649733) false).map Grid.toRows)
private def box36647_10_gram195_left : Option (Grid 11) := box36647_10_gram195_leftRows.map Grid.ofRows
private theorem box36647_10_gram195_left_eq : splitChild? row36647Orientation.signs box36647_10_gram193_right 0 0 4 5 (73693011649733) false = box36647_10_gram195_left := by decide +kernel

private def box36647_10_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram193_right 0 0 4 5 (73693011649733) true).map Grid.toRows)
private def box36647_10_gram195_right : Option (Grid 11) := box36647_10_gram195_rightRows.map Grid.ofRows
private theorem box36647_10_gram195_right_eq : splitChild? row36647Orientation.signs box36647_10_gram193_right 0 0 4 5 (73693011649733) true = box36647_10_gram195_right := by decide +kernel

private def box36647_10_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram195_left.bind (run row36647Orientation.signs 8 0x64526542425121a6a26542656194645261526542425121a661949154))).map Grid.toRows)
private def box36647_10_gram196_run0 : Option (Grid 11) := box36647_10_gram196_run0Rows.map Grid.ofRows
private theorem box36647_10_gram196_run0_eq : (box36647_10_gram195_left.bind (run row36647Orientation.signs 8 0x64526542425121a6a26542656194645261526542425121a661949154)) = box36647_10_gram196_run0 := by decide +kernel

private def box36647_10_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram196_run0.bind (run row36647Orientation.signs 6 0x64526542425121a6a2654265))).map Grid.toRows)
private def box36647_10_gram196_run8 : Option (Grid 11) := box36647_10_gram196_run8Rows.map Grid.ofRows
private theorem box36647_10_gram196_run8_eq : (box36647_10_gram196_run0.bind (run row36647Orientation.signs 6 0x64526542425121a6a2654265)) = box36647_10_gram196_run8 := by decide +kernel

private theorem box36647_10_gram196_run : box36647_10_gram195_left.bind (run row36647Orientation.signs 14 0x64526542425121a6a26542656194645261526542425121a661949154) = box36647_10_gram196_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x64526542425121a6a26542656194645261526542425121a661949154 box36647_10_gram196_run0_eq (box36647_10_gram196_run8_eq)

def box36647_10_gram196 : Tree 11 := .close 14 0x64526542425121a6a26542656194645261526542425121a661949154
private theorem box36647_10_gram196_checked : box36647_10_gram196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram195_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram196_run (by decide +kernel)

private def box36647_10_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram195_right.bind (run row36647Orientation.signs 8 0x65416154645261526542425121a6619491549564))).map Grid.toRows)
private def box36647_10_gram197_run0 : Option (Grid 11) := box36647_10_gram197_run0Rows.map Grid.ofRows
private theorem box36647_10_gram197_run0_eq : (box36647_10_gram195_right.bind (run row36647Orientation.signs 8 0x65416154645261526542425121a6619491549564)) = box36647_10_gram197_run0 := by decide +kernel

private def box36647_10_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram197_run0.bind (run row36647Orientation.signs 2 0x65416154))).map Grid.toRows)
private def box36647_10_gram197_run8 : Option (Grid 11) := box36647_10_gram197_run8Rows.map Grid.ofRows
private theorem box36647_10_gram197_run8_eq : (box36647_10_gram197_run0.bind (run row36647Orientation.signs 2 0x65416154)) = box36647_10_gram197_run8 := by decide +kernel

private theorem box36647_10_gram197_run : box36647_10_gram195_right.bind (run row36647Orientation.signs 10 0x65416154645261526542425121a6619491549564) = box36647_10_gram197_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x65416154645261526542425121a6619491549564 box36647_10_gram197_run0_eq (box36647_10_gram197_run8_eq)

def box36647_10_gram197 : Tree 11 := .close 10 0x65416154645261526542425121a6619491549564
private theorem box36647_10_gram197_checked : box36647_10_gram197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram195_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram197_run (by decide +kernel)

def box36647_10_gram195 : Tree 11 := .split 0 0x0 4 5 (73693011649733) box36647_10_gram196 box36647_10_gram197
private theorem box36647_10_gram195_checked : box36647_10_gram195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram193_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram195_run box36647_10_gram195_left_eq box36647_10_gram195_right_eq box36647_10_gram196_checked box36647_10_gram197_checked

def box36647_10_gram193 : Tree 11 := .split 2 0x42a69564 5 6 (48642364048420) box36647_10_gram194 box36647_10_gram195
theorem box36647_10_gram193_checked : box36647_10_gram193.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram107_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram193_run box36647_10_gram193_left_eq box36647_10_gram193_right_eq box36647_10_gram194_checked box36647_10_gram195_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
