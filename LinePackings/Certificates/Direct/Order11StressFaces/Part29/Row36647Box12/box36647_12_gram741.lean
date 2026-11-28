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
private theorem box36647_12_gram741_run : box36647_12_gram701_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram701_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram701_right

private def box36647_12_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram701_right 0 0 5 6 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram741_left : Option (Grid 11) := box36647_12_gram741_leftRows.map Grid.ofRows
private theorem box36647_12_gram741_left_eq : splitChild? row36647Orientation.signs box36647_12_gram701_right 0 0 5 6 (75534551577465) false = box36647_12_gram741_left := by decide +kernel

private def box36647_12_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram701_right 0 0 5 6 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram741_right : Option (Grid 11) := box36647_12_gram741_rightRows.map Grid.ofRows
private theorem box36647_12_gram741_right_eq : splitChild? row36647Orientation.signs box36647_12_gram701_right 0 0 5 6 (75534551577465) true = box36647_12_gram741_right := by decide +kernel

private def box36647_12_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram741_left.bind (run row36647Orientation.signs 8 0x5461615461525461645121a66154615221a66194915461a5a2659564))).map Grid.toRows)
private def box36647_12_gram742_run0 : Option (Grid 11) := box36647_12_gram742_run0Rows.map Grid.ofRows
private theorem box36647_12_gram742_run0_eq : (box36647_12_gram741_left.bind (run row36647Orientation.signs 8 0x5461615461525461645121a66154615221a66194915461a5a2659564)) = box36647_12_gram742_run0 := by decide +kernel

private def box36647_12_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram742_run0.bind (run row36647Orientation.signs 6 0x5461615461525461645121a6))).map Grid.toRows)
private def box36647_12_gram742_run8 : Option (Grid 11) := box36647_12_gram742_run8Rows.map Grid.ofRows
private theorem box36647_12_gram742_run8_eq : (box36647_12_gram742_run0.bind (run row36647Orientation.signs 6 0x5461615461525461645121a6)) = box36647_12_gram742_run8 := by decide +kernel

private theorem box36647_12_gram742_run : box36647_12_gram741_left.bind (run row36647Orientation.signs 14 0x5461615461525461645121a66154615221a66194915461a5a2659564) = box36647_12_gram742_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x5461615461525461645121a66154615221a66194915461a5a2659564 box36647_12_gram742_run0_eq (box36647_12_gram742_run8_eq)

def box36647_12_gram742 : Tree 11 := .close 14 0x5461615461525461645121a66154615221a66194915461a5a2659564
private theorem box36647_12_gram742_checked : box36647_12_gram742.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram741_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram742_run (by decide +kernel)

private def box36647_12_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram741_right.bind (run row36647Orientation.signs 2 0xa2659564))).map Grid.toRows)
private def box36647_12_gram743_run0 : Option (Grid 11) := box36647_12_gram743_run0Rows.map Grid.ofRows
private theorem box36647_12_gram743_run0_eq : (box36647_12_gram741_right.bind (run row36647Orientation.signs 2 0xa2659564)) = box36647_12_gram743_run0 := by decide +kernel

private theorem box36647_12_gram743_run : box36647_12_gram741_right.bind (run row36647Orientation.signs 2 0xa2659564) = box36647_12_gram743_run0 :=
  box36647_12_gram743_run0_eq

private def box36647_12_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram743_run0 0 0 4 5 (112815980040712) false).map Grid.toRows)
private def box36647_12_gram743_left : Option (Grid 11) := box36647_12_gram743_leftRows.map Grid.ofRows
private theorem box36647_12_gram743_left_eq : splitChild? row36647Orientation.signs box36647_12_gram743_run0 0 0 4 5 (112815980040712) false = box36647_12_gram743_left := by decide +kernel

private def box36647_12_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram743_run0 0 0 4 5 (112815980040712) true).map Grid.toRows)
private def box36647_12_gram743_right : Option (Grid 11) := box36647_12_gram743_rightRows.map Grid.ofRows
private theorem box36647_12_gram743_right_eq : splitChild? row36647Orientation.signs box36647_12_gram743_run0 0 0 4 5 (112815980040712) true = box36647_12_gram743_right := by decide +kernel

private def box36647_12_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram743_left.bind (run row36647Orientation.signs 8 0x542142a6a465a26521546542425142a621a6a46561949154))).map Grid.toRows)
private def box36647_12_gram744_run0 : Option (Grid 11) := box36647_12_gram744_run0Rows.map Grid.ofRows
private theorem box36647_12_gram744_run0_eq : (box36647_12_gram743_left.bind (run row36647Orientation.signs 8 0x542142a6a465a26521546542425142a621a6a46561949154)) = box36647_12_gram744_run0 := by decide +kernel

private def box36647_12_gram744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram744_run0.bind (run row36647Orientation.signs 4 0x542142a6a465a265))).map Grid.toRows)
private def box36647_12_gram744_run8 : Option (Grid 11) := box36647_12_gram744_run8Rows.map Grid.ofRows
private theorem box36647_12_gram744_run8_eq : (box36647_12_gram744_run0.bind (run row36647Orientation.signs 4 0x542142a6a465a265)) = box36647_12_gram744_run8 := by decide +kernel

private theorem box36647_12_gram744_run : box36647_12_gram743_left.bind (run row36647Orientation.signs 12 0x542142a6a465a26521546542425142a621a6a46561949154) = box36647_12_gram744_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x542142a6a465a26521546542425142a621a6a46561949154 box36647_12_gram744_run0_eq (box36647_12_gram744_run8_eq)

def box36647_12_gram744 : Tree 11 := .close 12 0x542142a6a465a26521546542425142a621a6a46561949154
private theorem box36647_12_gram744_checked : box36647_12_gram744.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram743_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram744_run (by decide +kernel)

private def box36647_12_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram743_right.bind (run row36647Orientation.signs 8 0x5164615464526152654242512154425121a942a6a96491549276a4659564))).map Grid.toRows)
private def box36647_12_gram745_run0 : Option (Grid 11) := box36647_12_gram745_run0Rows.map Grid.ofRows
private theorem box36647_12_gram745_run0_eq : (box36647_12_gram743_right.bind (run row36647Orientation.signs 8 0x5164615464526152654242512154425121a942a6a96491549276a4659564)) = box36647_12_gram745_run0 := by decide +kernel

private def box36647_12_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram745_run0.bind (run row36647Orientation.signs 7 0x5164615464526152654242512154))).map Grid.toRows)
private def box36647_12_gram745_run8 : Option (Grid 11) := box36647_12_gram745_run8Rows.map Grid.ofRows
private theorem box36647_12_gram745_run8_eq : (box36647_12_gram745_run0.bind (run row36647Orientation.signs 7 0x5164615464526152654242512154)) = box36647_12_gram745_run8 := by decide +kernel

private theorem box36647_12_gram745_run : box36647_12_gram743_right.bind (run row36647Orientation.signs 15 0x5164615464526152654242512154425121a942a6a96491549276a4659564) = box36647_12_gram745_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x5164615464526152654242512154425121a942a6a96491549276a4659564 box36647_12_gram745_run0_eq (box36647_12_gram745_run8_eq)

def box36647_12_gram745 : Tree 11 := .close 15 0x5164615464526152654242512154425121a942a6a96491549276a4659564
private theorem box36647_12_gram745_checked : box36647_12_gram745.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram743_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram745_run (by decide +kernel)

def box36647_12_gram743 : Tree 11 := .split 2 0xa2659564 4 5 (112815980040712) box36647_12_gram744 box36647_12_gram745
private theorem box36647_12_gram743_checked : box36647_12_gram743.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram741_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram743_run box36647_12_gram743_left_eq box36647_12_gram743_right_eq box36647_12_gram744_checked box36647_12_gram745_checked

def box36647_12_gram741 : Tree 11 := .split 0 0x0 5 6 (75534551577465) box36647_12_gram742 box36647_12_gram743
theorem box36647_12_gram741_checked : box36647_12_gram741.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram701_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram741_run box36647_12_gram741_left_eq box36647_12_gram741_right_eq box36647_12_gram742_checked box36647_12_gram743_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
