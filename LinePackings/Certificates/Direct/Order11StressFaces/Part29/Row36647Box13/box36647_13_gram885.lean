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
private def box36647_13_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram785_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_13_gram885_run0 : Option (Grid 11) := box36647_13_gram885_run0Rows.map Grid.ofRows
private theorem box36647_13_gram885_run0_eq : (box36647_13_gram785_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_13_gram885_run0 := by decide +kernel

private theorem box36647_13_gram885_run : box36647_13_gram785_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_13_gram885_run0 :=
  box36647_13_gram885_run0_eq

private def box36647_13_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram885_run0 0 0 5 6 (51702171059239) false).map Grid.toRows)
private def box36647_13_gram885_left : Option (Grid 11) := box36647_13_gram885_leftRows.map Grid.ofRows
private theorem box36647_13_gram885_left_eq : splitChild? row36647Orientation.signs box36647_13_gram885_run0 0 0 5 6 (51702171059239) false = box36647_13_gram885_left := by decide +kernel

private def box36647_13_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram885_run0 0 0 5 6 (51702171059239) true).map Grid.toRows)
private def box36647_13_gram885_right : Option (Grid 11) := box36647_13_gram885_rightRows.map Grid.ofRows
private theorem box36647_13_gram885_right_eq : splitChild? row36647Orientation.signs box36647_13_gram885_run0 0 0 5 6 (51702171059239) true = box36647_13_gram885_right := by decide +kernel

private def box36647_13_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram885_left.bind (run row36647Orientation.signs 6 0xa26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_13_gram886_run0 : Option (Grid 11) := box36647_13_gram886_run0Rows.map Grid.ofRows
private theorem box36647_13_gram886_run0_eq : (box36647_13_gram885_left.bind (run row36647Orientation.signs 6 0xa26565a2a26565a261a5a265)) = box36647_13_gram886_run0 := by decide +kernel

private theorem box36647_13_gram886_run : box36647_13_gram885_left.bind (run row36647Orientation.signs 6 0xa26565a2a26565a261a5a265) = box36647_13_gram886_run0 :=
  box36647_13_gram886_run0_eq

private def box36647_13_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram886_run0 0 0 4 5 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram886_left : Option (Grid 11) := box36647_13_gram886_leftRows.map Grid.ofRows
private theorem box36647_13_gram886_left_eq : splitChild? row36647Orientation.signs box36647_13_gram886_run0 0 0 4 5 (125969007956762) false = box36647_13_gram886_left := by decide +kernel

private def box36647_13_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram886_run0 0 0 4 5 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram886_right : Option (Grid 11) := box36647_13_gram886_rightRows.map Grid.ofRows
private theorem box36647_13_gram886_right_eq : splitChild? row36647Orientation.signs box36647_13_gram886_run0 0 0 4 5 (125969007956762) true = box36647_13_gram886_right := by decide +kernel

private def box36647_13_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram886_left.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_13_gram887_run0 : Option (Grid 11) := box36647_13_gram887_run0Rows.map Grid.ofRows
private theorem box36647_13_gram887_run0_eq : (box36647_13_gram886_left.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_13_gram887_run0 := by decide +kernel

private theorem box36647_13_gram887_run : box36647_13_gram886_left.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_13_gram887_run0 :=
  box36647_13_gram887_run0_eq

def box36647_13_gram887 : Tree 11 := .close 3 0x619491646154
private theorem box36647_13_gram887_checked : box36647_13_gram887.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram886_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram887_run (by decide +kernel)

private def box36647_13_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram886_right.bind (run row36647Orientation.signs 4 0x61949164615465a2))).map Grid.toRows)
private def box36647_13_gram888_run0 : Option (Grid 11) := box36647_13_gram888_run0Rows.map Grid.ofRows
private theorem box36647_13_gram888_run0_eq : (box36647_13_gram886_right.bind (run row36647Orientation.signs 4 0x61949164615465a2)) = box36647_13_gram888_run0 := by decide +kernel

private theorem box36647_13_gram888_run : box36647_13_gram886_right.bind (run row36647Orientation.signs 4 0x61949164615465a2) = box36647_13_gram888_run0 :=
  box36647_13_gram888_run0_eq

def box36647_13_gram888 : Tree 11 := .close 4 0x61949164615465a2
private theorem box36647_13_gram888_checked : box36647_13_gram888.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram886_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram888_run (by decide +kernel)

def box36647_13_gram886 : Tree 11 := .split 6 0xa26565a2a26565a261a5a265 4 5 (125969007956762) box36647_13_gram887 box36647_13_gram888
private theorem box36647_13_gram886_checked : box36647_13_gram886.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram885_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram886_run box36647_13_gram886_left_eq box36647_13_gram886_right_eq box36647_13_gram887_checked box36647_13_gram888_checked

private def box36647_13_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram885_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_13_gram889_run0 : Option (Grid 11) := box36647_13_gram889_run0Rows.map Grid.ofRows
private theorem box36647_13_gram889_run0_eq : (box36647_13_gram885_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_13_gram889_run0 := by decide +kernel

private theorem box36647_13_gram889_run : box36647_13_gram885_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_13_gram889_run0 :=
  box36647_13_gram889_run0_eq

private def box36647_13_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram889_run0 0 0 4 5 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram889_left : Option (Grid 11) := box36647_13_gram889_leftRows.map Grid.ofRows
private theorem box36647_13_gram889_left_eq : splitChild? row36647Orientation.signs box36647_13_gram889_run0 0 0 4 5 (125969007956762) false = box36647_13_gram889_left := by decide +kernel

private def box36647_13_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram889_run0 0 0 4 5 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram889_right : Option (Grid 11) := box36647_13_gram889_rightRows.map Grid.ofRows
private theorem box36647_13_gram889_right_eq : splitChild? row36647Orientation.signs box36647_13_gram889_run0 0 0 4 5 (125969007956762) true = box36647_13_gram889_right := by decide +kernel

private def box36647_13_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram889_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_13_gram890_run0 : Option (Grid 11) := box36647_13_gram890_run0Rows.map Grid.ofRows
private theorem box36647_13_gram890_run0_eq : (box36647_13_gram889_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_13_gram890_run0 := by decide +kernel

private theorem box36647_13_gram890_run : box36647_13_gram889_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_13_gram890_run0 :=
  box36647_13_gram890_run0_eq

private def box36647_13_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram890_run0 0 0 4 6 (-125969007956764) false).map Grid.toRows)
private def box36647_13_gram890_left : Option (Grid 11) := box36647_13_gram890_leftRows.map Grid.ofRows
private theorem box36647_13_gram890_left_eq : splitChild? row36647Orientation.signs box36647_13_gram890_run0 0 0 4 6 (-125969007956764) false = box36647_13_gram890_left := by decide +kernel

private def box36647_13_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram890_run0 0 0 4 6 (-125969007956764) true).map Grid.toRows)
private def box36647_13_gram890_right : Option (Grid 11) := box36647_13_gram890_rightRows.map Grid.ofRows
private theorem box36647_13_gram890_right_eq : splitChild? row36647Orientation.signs box36647_13_gram890_run0 0 0 4 6 (-125969007956764) true = box36647_13_gram890_right := by decide +kernel

private def box36647_13_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram890_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_13_gram891_run0 : Option (Grid 11) := box36647_13_gram891_run0Rows.map Grid.ofRows
private theorem box36647_13_gram891_run0_eq : (box36647_13_gram890_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_13_gram891_run0 := by decide +kernel

private theorem box36647_13_gram891_run : box36647_13_gram890_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_13_gram891_run0 :=
  box36647_13_gram891_run0_eq

private def box36647_13_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram891_run0 0 0 5 6 (76457783358413) false).map Grid.toRows)
private def box36647_13_gram891_left : Option (Grid 11) := box36647_13_gram891_leftRows.map Grid.ofRows
private theorem box36647_13_gram891_left_eq : splitChild? row36647Orientation.signs box36647_13_gram891_run0 0 0 5 6 (76457783358413) false = box36647_13_gram891_left := by decide +kernel

private def box36647_13_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram891_run0 0 0 5 6 (76457783358413) true).map Grid.toRows)
private def box36647_13_gram891_right : Option (Grid 11) := box36647_13_gram891_rightRows.map Grid.ofRows
private theorem box36647_13_gram891_right_eq : splitChild? row36647Orientation.signs box36647_13_gram891_run0 0 0 5 6 (76457783358413) true = box36647_13_gram891_right := by decide +kernel

private def box36647_13_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram891_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564))).map Grid.toRows)
private def box36647_13_gram892_run0 : Option (Grid 11) := box36647_13_gram892_run0Rows.map Grid.ofRows
private theorem box36647_13_gram892_run0_eq : (box36647_13_gram891_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564)) = box36647_13_gram892_run0 := by decide +kernel

private theorem box36647_13_gram892_run : box36647_13_gram891_left.bind (run row36647Orientation.signs 7 0x6542425121a66194915442659564) = box36647_13_gram892_run0 :=
  box36647_13_gram892_run0_eq

def box36647_13_gram892 : Tree 11 := .close 7 0x6542425121a66194915442659564
private theorem box36647_13_gram892_checked : box36647_13_gram892.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram891_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram892_run (by decide +kernel)

private def box36647_13_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram891_right.bind (run row36647Orientation.signs 8 0x6542425121a661949154a26542659564))).map Grid.toRows)
private def box36647_13_gram893_run0 : Option (Grid 11) := box36647_13_gram893_run0Rows.map Grid.ofRows
private theorem box36647_13_gram893_run0_eq : (box36647_13_gram891_right.bind (run row36647Orientation.signs 8 0x6542425121a661949154a26542659564)) = box36647_13_gram893_run0 := by decide +kernel

private theorem box36647_13_gram893_run : box36647_13_gram891_right.bind (run row36647Orientation.signs 8 0x6542425121a661949154a26542659564) = box36647_13_gram893_run0 :=
  box36647_13_gram893_run0_eq

def box36647_13_gram893 : Tree 11 := .close 8 0x6542425121a661949154a26542659564
private theorem box36647_13_gram893_checked : box36647_13_gram893.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram891_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram893_run (by decide +kernel)

def box36647_13_gram891 : Tree 11 := .split 1 0x42a6 5 6 (76457783358413) box36647_13_gram892 box36647_13_gram893
private theorem box36647_13_gram891_checked : box36647_13_gram891.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram890_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram891_run box36647_13_gram891_left_eq box36647_13_gram891_right_eq box36647_13_gram892_checked box36647_13_gram893_checked

private def box36647_13_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram890_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194))).map Grid.toRows)
private def box36647_13_gram894_run0 : Option (Grid 11) := box36647_13_gram894_run0Rows.map Grid.ofRows
private theorem box36647_13_gram894_run0_eq : (box36647_13_gram890_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194)) = box36647_13_gram894_run0 := by decide +kernel

private theorem box36647_13_gram894_run : box36647_13_gram890_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194) = box36647_13_gram894_run0 :=
  box36647_13_gram894_run0_eq

def box36647_13_gram894 : Tree 11 := .close 6 0x54626542425142a621a66194
private theorem box36647_13_gram894_checked : box36647_13_gram894.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram890_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram894_run (by decide +kernel)

def box36647_13_gram890 : Tree 11 := .split 1 0x9154 4 6 (-125969007956764) box36647_13_gram891 box36647_13_gram894
private theorem box36647_13_gram890_checked : box36647_13_gram890.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram889_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram890_run box36647_13_gram890_left_eq box36647_13_gram890_right_eq box36647_13_gram891_checked box36647_13_gram894_checked

private def box36647_13_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram889_right.bind (run row36647Orientation.signs 3 0x61949154a451))).map Grid.toRows)
private def box36647_13_gram895_run0 : Option (Grid 11) := box36647_13_gram895_run0Rows.map Grid.ofRows
private theorem box36647_13_gram895_run0_eq : (box36647_13_gram889_right.bind (run row36647Orientation.signs 3 0x61949154a451)) = box36647_13_gram895_run0 := by decide +kernel

private theorem box36647_13_gram895_run : box36647_13_gram889_right.bind (run row36647Orientation.signs 3 0x61949154a451) = box36647_13_gram895_run0 :=
  box36647_13_gram895_run0_eq

private def box36647_13_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram895_run0 0 0 4 6 (-125969007956764) false).map Grid.toRows)
private def box36647_13_gram895_left : Option (Grid 11) := box36647_13_gram895_leftRows.map Grid.ofRows
private theorem box36647_13_gram895_left_eq : splitChild? row36647Orientation.signs box36647_13_gram895_run0 0 0 4 6 (-125969007956764) false = box36647_13_gram895_left := by decide +kernel

private def box36647_13_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram895_run0 0 0 4 6 (-125969007956764) true).map Grid.toRows)
private def box36647_13_gram895_right : Option (Grid 11) := box36647_13_gram895_rightRows.map Grid.ofRows
private theorem box36647_13_gram895_right_eq : splitChild? row36647Orientation.signs box36647_13_gram895_run0 0 0 4 6 (-125969007956764) true = box36647_13_gram895_right := by decide +kernel

private def box36647_13_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram895_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_13_gram896_run0 : Option (Grid 11) := box36647_13_gram896_run0Rows.map Grid.ofRows
private theorem box36647_13_gram896_run0_eq : (box36647_13_gram895_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_13_gram896_run0 := by decide +kernel

private theorem box36647_13_gram896_run : box36647_13_gram895_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_13_gram896_run0 :=
  box36647_13_gram896_run0_eq

private def box36647_13_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram896_run0 0 0 5 6 (76457783358413) false).map Grid.toRows)
private def box36647_13_gram896_left : Option (Grid 11) := box36647_13_gram896_leftRows.map Grid.ofRows
private theorem box36647_13_gram896_left_eq : splitChild? row36647Orientation.signs box36647_13_gram896_run0 0 0 5 6 (76457783358413) false = box36647_13_gram896_left := by decide +kernel

private def box36647_13_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram896_run0 0 0 5 6 (76457783358413) true).map Grid.toRows)
private def box36647_13_gram896_right : Option (Grid 11) := box36647_13_gram896_rightRows.map Grid.ofRows
private theorem box36647_13_gram896_right_eq : splitChild? row36647Orientation.signs box36647_13_gram896_run0 0 0 5 6 (76457783358413) true = box36647_13_gram896_right := by decide +kernel

private def box36647_13_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram896_left.bind (run row36647Orientation.signs 7 0x21a6615221a6615221a6a2654265))).map Grid.toRows)
private def box36647_13_gram897_run0 : Option (Grid 11) := box36647_13_gram897_run0Rows.map Grid.ofRows
private theorem box36647_13_gram897_run0_eq : (box36647_13_gram896_left.bind (run row36647Orientation.signs 7 0x21a6615221a6615221a6a2654265)) = box36647_13_gram897_run0 := by decide +kernel

private theorem box36647_13_gram897_run : box36647_13_gram896_left.bind (run row36647Orientation.signs 7 0x21a6615221a6615221a6a2654265) = box36647_13_gram897_run0 :=
  box36647_13_gram897_run0_eq

private def box36647_13_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram897_run0 0 0 4 5 (138346814106349) false).map Grid.toRows)
private def box36647_13_gram897_left : Option (Grid 11) := box36647_13_gram897_leftRows.map Grid.ofRows
private theorem box36647_13_gram897_left_eq : splitChild? row36647Orientation.signs box36647_13_gram897_run0 0 0 4 5 (138346814106349) false = box36647_13_gram897_left := by decide +kernel

private def box36647_13_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram897_run0 0 0 4 5 (138346814106349) true).map Grid.toRows)
private def box36647_13_gram897_right : Option (Grid 11) := box36647_13_gram897_rightRows.map Grid.ofRows
private theorem box36647_13_gram897_right_eq : splitChild? row36647Orientation.signs box36647_13_gram897_run0 0 0 4 5 (138346814106349) true = box36647_13_gram897_right := by decide +kernel

private def box36647_13_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram897_left.bind (run row36647Orientation.signs 3 0x546265424251))).map Grid.toRows)
private def box36647_13_gram898_run0 : Option (Grid 11) := box36647_13_gram898_run0Rows.map Grid.ofRows
private theorem box36647_13_gram898_run0_eq : (box36647_13_gram897_left.bind (run row36647Orientation.signs 3 0x546265424251)) = box36647_13_gram898_run0 := by decide +kernel

private theorem box36647_13_gram898_run : box36647_13_gram897_left.bind (run row36647Orientation.signs 3 0x546265424251) = box36647_13_gram898_run0 :=
  box36647_13_gram898_run0_eq

def box36647_13_gram898 : Tree 11 := .close 3 0x546265424251
private theorem box36647_13_gram898_checked : box36647_13_gram898.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram897_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram898_run (by decide +kernel)

private def box36647_13_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram897_right.bind (run row36647Orientation.signs 4 0x4251426521544251))).map Grid.toRows)
private def box36647_13_gram899_run0 : Option (Grid 11) := box36647_13_gram899_run0Rows.map Grid.ofRows
private theorem box36647_13_gram899_run0_eq : (box36647_13_gram897_right.bind (run row36647Orientation.signs 4 0x4251426521544251)) = box36647_13_gram899_run0 := by decide +kernel

private theorem box36647_13_gram899_run : box36647_13_gram897_right.bind (run row36647Orientation.signs 4 0x4251426521544251) = box36647_13_gram899_run0 :=
  box36647_13_gram899_run0_eq

def box36647_13_gram899 : Tree 11 := .close 4 0x4251426521544251
private theorem box36647_13_gram899_checked : box36647_13_gram899.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram897_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram899_run (by decide +kernel)

def box36647_13_gram897 : Tree 11 := .split 7 0x21a6615221a6615221a6a2654265 4 5 (138346814106349) box36647_13_gram898 box36647_13_gram899
private theorem box36647_13_gram897_checked : box36647_13_gram897.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram896_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram897_run box36647_13_gram897_left_eq box36647_13_gram897_right_eq box36647_13_gram898_checked box36647_13_gram899_checked

private def box36647_13_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram896_right.bind (run row36647Orientation.signs 8 0x6542425121a6619491649154615242a621a6a465a2659564))).map Grid.toRows)
private def box36647_13_gram900_run0 : Option (Grid 11) := box36647_13_gram900_run0Rows.map Grid.ofRows
private theorem box36647_13_gram900_run0_eq : (box36647_13_gram896_right.bind (run row36647Orientation.signs 8 0x6542425121a6619491649154615242a621a6a465a2659564)) = box36647_13_gram900_run0 := by decide +kernel

private def box36647_13_gram900_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram900_run0.bind (run row36647Orientation.signs 4 0x6542425121a66194))).map Grid.toRows)
private def box36647_13_gram900_run8 : Option (Grid 11) := box36647_13_gram900_run8Rows.map Grid.ofRows
private theorem box36647_13_gram900_run8_eq : (box36647_13_gram900_run0.bind (run row36647Orientation.signs 4 0x6542425121a66194)) = box36647_13_gram900_run8 := by decide +kernel

private theorem box36647_13_gram900_run : box36647_13_gram896_right.bind (run row36647Orientation.signs 12 0x6542425121a6619491649154615242a621a6a465a2659564) = box36647_13_gram900_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x6542425121a6619491649154615242a621a6a465a2659564 box36647_13_gram900_run0_eq (box36647_13_gram900_run8_eq)

def box36647_13_gram900 : Tree 11 := .close 12 0x6542425121a6619491649154615242a621a6a465a2659564
private theorem box36647_13_gram900_checked : box36647_13_gram900.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram896_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram900_run (by decide +kernel)

def box36647_13_gram896 : Tree 11 := .split 1 0x42a6 5 6 (76457783358413) box36647_13_gram897 box36647_13_gram900
private theorem box36647_13_gram896_checked : box36647_13_gram896.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram895_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram896_run box36647_13_gram896_left_eq box36647_13_gram896_right_eq box36647_13_gram897_checked box36647_13_gram900_checked

private def box36647_13_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram895_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194))).map Grid.toRows)
private def box36647_13_gram901_run0 : Option (Grid 11) := box36647_13_gram901_run0Rows.map Grid.ofRows
private theorem box36647_13_gram901_run0_eq : (box36647_13_gram895_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194)) = box36647_13_gram901_run0 := by decide +kernel

private theorem box36647_13_gram901_run : box36647_13_gram895_right.bind (run row36647Orientation.signs 5 0x6542425142a621a66194) = box36647_13_gram901_run0 :=
  box36647_13_gram901_run0_eq

def box36647_13_gram901 : Tree 11 := .close 5 0x6542425142a621a66194
private theorem box36647_13_gram901_checked : box36647_13_gram901.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram895_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram901_run (by decide +kernel)

def box36647_13_gram895 : Tree 11 := .split 3 0x61949154a451 4 6 (-125969007956764) box36647_13_gram896 box36647_13_gram901
private theorem box36647_13_gram895_checked : box36647_13_gram895.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram889_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram895_run box36647_13_gram895_left_eq box36647_13_gram895_right_eq box36647_13_gram896_checked box36647_13_gram901_checked

def box36647_13_gram889 : Tree 11 := .split 1 0xa265 4 5 (125969007956762) box36647_13_gram890 box36647_13_gram895
private theorem box36647_13_gram889_checked : box36647_13_gram889.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram885_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram889_run box36647_13_gram889_left_eq box36647_13_gram889_right_eq box36647_13_gram890_checked box36647_13_gram895_checked

def box36647_13_gram885 : Tree 11 := .split 1 0x6194 5 6 (51702171059239) box36647_13_gram886 box36647_13_gram889
theorem box36647_13_gram885_checked : box36647_13_gram885.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram785_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram885_run box36647_13_gram885_left_eq box36647_13_gram885_right_eq box36647_13_gram886_checked box36647_13_gram889_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
