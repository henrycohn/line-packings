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
private theorem box36647_12_gram890_run : box36647_12_gram684_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram684_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram684_right

private def box36647_12_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram684_right 0 0 5 6 (100388837219630) false).map Grid.toRows)
private def box36647_12_gram890_left : Option (Grid 11) := box36647_12_gram890_leftRows.map Grid.ofRows
private theorem box36647_12_gram890_left_eq : splitChild? row36647Orientation.signs box36647_12_gram684_right 0 0 5 6 (100388837219630) false = box36647_12_gram890_left := by decide +kernel

private def box36647_12_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram684_right 0 0 5 6 (100388837219630) true).map Grid.toRows)
private def box36647_12_gram890_right : Option (Grid 11) := box36647_12_gram890_rightRows.map Grid.ofRows
private theorem box36647_12_gram890_right_eq : splitChild? row36647Orientation.signs box36647_12_gram684_right 0 0 5 6 (100388837219630) true = box36647_12_gram890_right := by decide +kernel

private def box36647_12_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram890_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_12_gram891_run0 : Option (Grid 11) := box36647_12_gram891_run0Rows.map Grid.ofRows
private theorem box36647_12_gram891_run0_eq : (box36647_12_gram890_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_12_gram891_run0 := by decide +kernel

private theorem box36647_12_gram891_run : box36647_12_gram890_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_12_gram891_run0 :=
  box36647_12_gram891_run0_eq

private def box36647_12_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram891_run0 0 0 4 5 (150097408503960) false).map Grid.toRows)
private def box36647_12_gram891_left : Option (Grid 11) := box36647_12_gram891_leftRows.map Grid.ofRows
private theorem box36647_12_gram891_left_eq : splitChild? row36647Orientation.signs box36647_12_gram891_run0 0 0 4 5 (150097408503960) false = box36647_12_gram891_left := by decide +kernel

private def box36647_12_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram891_run0 0 0 4 5 (150097408503960) true).map Grid.toRows)
private def box36647_12_gram891_right : Option (Grid 11) := box36647_12_gram891_rightRows.map Grid.ofRows
private theorem box36647_12_gram891_right_eq : splitChild? row36647Orientation.signs box36647_12_gram891_run0 0 0 4 5 (150097408503960) true = box36647_12_gram891_right := by decide +kernel

private def box36647_12_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram891_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_12_gram892_run0 : Option (Grid 11) := box36647_12_gram892_run0Rows.map Grid.ofRows
private theorem box36647_12_gram892_run0_eq : (box36647_12_gram891_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_12_gram892_run0 := by decide +kernel

private theorem box36647_12_gram892_run : box36647_12_gram891_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_12_gram892_run0 :=
  box36647_12_gram892_run0_eq

private def box36647_12_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram892_run0 0 0 4 6 (-50680265935301) false).map Grid.toRows)
private def box36647_12_gram892_left : Option (Grid 11) := box36647_12_gram892_leftRows.map Grid.ofRows
private theorem box36647_12_gram892_left_eq : splitChild? row36647Orientation.signs box36647_12_gram892_run0 0 0 4 6 (-50680265935301) false = box36647_12_gram892_left := by decide +kernel

private def box36647_12_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram892_run0 0 0 4 6 (-50680265935301) true).map Grid.toRows)
private def box36647_12_gram892_right : Option (Grid 11) := box36647_12_gram892_rightRows.map Grid.ofRows
private theorem box36647_12_gram892_right_eq : splitChild? row36647Orientation.signs box36647_12_gram892_run0 0 0 4 6 (-50680265935301) true = box36647_12_gram892_right := by decide +kernel

private def box36647_12_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram892_left.bind (run row36647Orientation.signs 4 0x425142a621a66194))).map Grid.toRows)
private def box36647_12_gram893_run0 : Option (Grid 11) := box36647_12_gram893_run0Rows.map Grid.ofRows
private theorem box36647_12_gram893_run0_eq : (box36647_12_gram892_left.bind (run row36647Orientation.signs 4 0x425142a621a66194)) = box36647_12_gram893_run0 := by decide +kernel

private theorem box36647_12_gram893_run : box36647_12_gram892_left.bind (run row36647Orientation.signs 4 0x425142a621a66194) = box36647_12_gram893_run0 :=
  box36647_12_gram893_run0_eq

private def box36647_12_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram893_run0 0 0 5 6 (50680265935300) false).map Grid.toRows)
private def box36647_12_gram893_left : Option (Grid 11) := box36647_12_gram893_leftRows.map Grid.ofRows
private theorem box36647_12_gram893_left_eq : splitChild? row36647Orientation.signs box36647_12_gram893_run0 0 0 5 6 (50680265935300) false = box36647_12_gram893_left := by decide +kernel

private def box36647_12_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram893_run0 0 0 5 6 (50680265935300) true).map Grid.toRows)
private def box36647_12_gram893_right : Option (Grid 11) := box36647_12_gram893_rightRows.map Grid.ofRows
private theorem box36647_12_gram893_right_eq : splitChild? row36647Orientation.signs box36647_12_gram893_run0 0 0 5 6 (50680265935300) true = box36647_12_gram893_right := by decide +kernel

private def box36647_12_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram893_left.bind (run row36647Orientation.signs 2 0x654161a5))).map Grid.toRows)
private def box36647_12_gram894_run0 : Option (Grid 11) := box36647_12_gram894_run0Rows.map Grid.ofRows
private theorem box36647_12_gram894_run0_eq : (box36647_12_gram893_left.bind (run row36647Orientation.signs 2 0x654161a5)) = box36647_12_gram894_run0 := by decide +kernel

private theorem box36647_12_gram894_run : box36647_12_gram893_left.bind (run row36647Orientation.signs 2 0x654161a5) = box36647_12_gram894_run0 :=
  box36647_12_gram894_run0_eq

def box36647_12_gram894 : Tree 11 := .close 2 0x654161a5
private theorem box36647_12_gram894_checked : box36647_12_gram894.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram893_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram894_run (by decide +kernel)

private def box36647_12_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram893_right.bind (run row36647Orientation.signs 8 0x6194916461545462645261526542425142a621a6a265619464526152))).map Grid.toRows)
private def box36647_12_gram895_run0 : Option (Grid 11) := box36647_12_gram895_run0Rows.map Grid.ofRows
private theorem box36647_12_gram895_run0_eq : (box36647_12_gram893_right.bind (run row36647Orientation.signs 8 0x6194916461545462645261526542425142a621a6a265619464526152)) = box36647_12_gram895_run0 := by decide +kernel

private def box36647_12_gram895_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram895_run0.bind (run row36647Orientation.signs 6 0x619491646154546264526152))).map Grid.toRows)
private def box36647_12_gram895_run8 : Option (Grid 11) := box36647_12_gram895_run8Rows.map Grid.ofRows
private theorem box36647_12_gram895_run8_eq : (box36647_12_gram895_run0.bind (run row36647Orientation.signs 6 0x619491646154546264526152)) = box36647_12_gram895_run8 := by decide +kernel

private theorem box36647_12_gram895_run : box36647_12_gram893_right.bind (run row36647Orientation.signs 14 0x6194916461545462645261526542425142a621a6a265619464526152) = box36647_12_gram895_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x6194916461545462645261526542425142a621a6a265619464526152 box36647_12_gram895_run0_eq (box36647_12_gram895_run8_eq)

def box36647_12_gram895 : Tree 11 := .close 14 0x6194916461545462645261526542425142a621a6a265619464526152
private theorem box36647_12_gram895_checked : box36647_12_gram895.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram893_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram895_run (by decide +kernel)

def box36647_12_gram893 : Tree 11 := .split 4 0x425142a621a66194 5 6 (50680265935300) box36647_12_gram894 box36647_12_gram895
private theorem box36647_12_gram893_checked : box36647_12_gram893.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram892_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram893_run box36647_12_gram893_left_eq box36647_12_gram893_right_eq box36647_12_gram894_checked box36647_12_gram895_checked

private def box36647_12_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram892_right.bind (run row36647Orientation.signs 6 0x65424251654142a621a66194))).map Grid.toRows)
private def box36647_12_gram896_run0 : Option (Grid 11) := box36647_12_gram896_run0Rows.map Grid.ofRows
private theorem box36647_12_gram896_run0_eq : (box36647_12_gram892_right.bind (run row36647Orientation.signs 6 0x65424251654142a621a66194)) = box36647_12_gram896_run0 := by decide +kernel

private theorem box36647_12_gram896_run : box36647_12_gram892_right.bind (run row36647Orientation.signs 6 0x65424251654142a621a66194) = box36647_12_gram896_run0 :=
  box36647_12_gram896_run0_eq

def box36647_12_gram896 : Tree 11 := .close 6 0x65424251654142a621a66194
private theorem box36647_12_gram896_checked : box36647_12_gram896.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram892_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram896_run (by decide +kernel)

def box36647_12_gram892 : Tree 11 := .split 1 0x9154 4 6 (-50680265935301) box36647_12_gram893 box36647_12_gram896
private theorem box36647_12_gram892_checked : box36647_12_gram892.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram891_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram892_run box36647_12_gram892_left_eq box36647_12_gram892_right_eq box36647_12_gram893_checked box36647_12_gram896_checked

private def box36647_12_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram891_right.bind (run row36647Orientation.signs 8 0x425121505041405150414051504142a69154a451405195415041))).map Grid.toRows)
private def box36647_12_gram897_run0 : Option (Grid 11) := box36647_12_gram897_run0Rows.map Grid.ofRows
private theorem box36647_12_gram897_run0_eq : (box36647_12_gram891_right.bind (run row36647Orientation.signs 8 0x425121505041405150414051504142a69154a451405195415041)) = box36647_12_gram897_run0 := by decide +kernel

private def box36647_12_gram897_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram897_run0.bind (run row36647Orientation.signs 5 0x42512150504140515041))).map Grid.toRows)
private def box36647_12_gram897_run8 : Option (Grid 11) := box36647_12_gram897_run8Rows.map Grid.ofRows
private theorem box36647_12_gram897_run8_eq : (box36647_12_gram897_run0.bind (run row36647Orientation.signs 5 0x42512150504140515041)) = box36647_12_gram897_run8 := by decide +kernel

private theorem box36647_12_gram897_run : box36647_12_gram891_right.bind (run row36647Orientation.signs 13 0x425121505041405150414051504142a69154a451405195415041) = box36647_12_gram897_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x425121505041405150414051504142a69154a451405195415041 box36647_12_gram897_run0_eq (box36647_12_gram897_run8_eq)

private def box36647_12_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram897_run8 0 0 4 6 (-50680265935301) false).map Grid.toRows)
private def box36647_12_gram897_left : Option (Grid 11) := box36647_12_gram897_leftRows.map Grid.ofRows
private theorem box36647_12_gram897_left_eq : splitChild? row36647Orientation.signs box36647_12_gram897_run8 0 0 4 6 (-50680265935301) false = box36647_12_gram897_left := by decide +kernel

private def box36647_12_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram897_run8 0 0 4 6 (-50680265935301) true).map Grid.toRows)
private def box36647_12_gram897_right : Option (Grid 11) := box36647_12_gram897_rightRows.map Grid.ofRows
private theorem box36647_12_gram897_right_eq : splitChild? row36647Orientation.signs box36647_12_gram897_run8 0 0 4 6 (-50680265935301) true = box36647_12_gram897_right := by decide +kernel

private def box36647_12_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram897_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_12_gram898_run0 : Option (Grid 11) := box36647_12_gram898_run0Rows.map Grid.ofRows
private theorem box36647_12_gram898_run0_eq : (box36647_12_gram897_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_12_gram898_run0 := by decide +kernel

private theorem box36647_12_gram898_run : box36647_12_gram897_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_12_gram898_run0 :=
  box36647_12_gram898_run0_eq

private def box36647_12_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram898_run0 0 0 5 6 (50680265935300) false).map Grid.toRows)
private def box36647_12_gram898_left : Option (Grid 11) := box36647_12_gram898_leftRows.map Grid.ofRows
private theorem box36647_12_gram898_left_eq : splitChild? row36647Orientation.signs box36647_12_gram898_run0 0 0 5 6 (50680265935300) false = box36647_12_gram898_left := by decide +kernel

private def box36647_12_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram898_run0 0 0 5 6 (50680265935300) true).map Grid.toRows)
private def box36647_12_gram898_right : Option (Grid 11) := box36647_12_gram898_rightRows.map Grid.ofRows
private theorem box36647_12_gram898_right_eq : splitChild? row36647Orientation.signs box36647_12_gram898_run0 0 0 5 6 (50680265935300) true = box36647_12_gram898_right := by decide +kernel

private def box36647_12_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram898_left.bind (run row36647Orientation.signs 7 0x416561949164615465a261a5a265))).map Grid.toRows)
private def box36647_12_gram899_run0 : Option (Grid 11) := box36647_12_gram899_run0Rows.map Grid.ofRows
private theorem box36647_12_gram899_run0_eq : (box36647_12_gram898_left.bind (run row36647Orientation.signs 7 0x416561949164615465a261a5a265)) = box36647_12_gram899_run0 := by decide +kernel

private theorem box36647_12_gram899_run : box36647_12_gram898_left.bind (run row36647Orientation.signs 7 0x416561949164615465a261a5a265) = box36647_12_gram899_run0 :=
  box36647_12_gram899_run0_eq

def box36647_12_gram899 : Tree 11 := .close 7 0x416561949164615465a261a5a265
private theorem box36647_12_gram899_checked : box36647_12_gram899.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram898_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram899_run (by decide +kernel)

private def box36647_12_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram898_right.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_12_gram900_run0 : Option (Grid 11) := box36647_12_gram900_run0Rows.map Grid.ofRows
private theorem box36647_12_gram900_run0_eq : (box36647_12_gram898_right.bind (run row36647Orientation.signs 1 0x6152)) = box36647_12_gram900_run0 := by decide +kernel

private theorem box36647_12_gram900_run : box36647_12_gram898_right.bind (run row36647Orientation.signs 1 0x6152) = box36647_12_gram900_run0 :=
  box36647_12_gram900_run0_eq

private def box36647_12_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram900_run0 0 0 4 5 (174951694146125) false).map Grid.toRows)
private def box36647_12_gram900_left : Option (Grid 11) := box36647_12_gram900_leftRows.map Grid.ofRows
private theorem box36647_12_gram900_left_eq : splitChild? row36647Orientation.signs box36647_12_gram900_run0 0 0 4 5 (174951694146125) false = box36647_12_gram900_left := by decide +kernel

private def box36647_12_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram900_run0 0 0 4 5 (174951694146125) true).map Grid.toRows)
private def box36647_12_gram900_right : Option (Grid 11) := box36647_12_gram900_rightRows.map Grid.ofRows
private theorem box36647_12_gram900_right_eq : splitChild? row36647Orientation.signs box36647_12_gram900_run0 0 0 4 5 (174951694146125) true = box36647_12_gram900_right := by decide +kernel

private def box36647_12_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram900_left.bind (run row36647Orientation.signs 4 0x5462645265424251))).map Grid.toRows)
private def box36647_12_gram901_run0 : Option (Grid 11) := box36647_12_gram901_run0Rows.map Grid.ofRows
private theorem box36647_12_gram901_run0_eq : (box36647_12_gram900_left.bind (run row36647Orientation.signs 4 0x5462645265424251)) = box36647_12_gram901_run0 := by decide +kernel

private theorem box36647_12_gram901_run : box36647_12_gram900_left.bind (run row36647Orientation.signs 4 0x5462645265424251) = box36647_12_gram901_run0 :=
  box36647_12_gram901_run0_eq

def box36647_12_gram901 : Tree 11 := .close 4 0x5462645265424251
private theorem box36647_12_gram901_checked : box36647_12_gram901.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram900_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram901_run (by decide +kernel)

private def box36647_12_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram900_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541))).map Grid.toRows)
private def box36647_12_gram902_run0 : Option (Grid 11) := box36647_12_gram902_run0Rows.map Grid.ofRows
private theorem box36647_12_gram902_run0_eq : (box36647_12_gram900_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541)) = box36647_12_gram902_run0 := by decide +kernel

private theorem box36647_12_gram902_run : box36647_12_gram900_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541) = box36647_12_gram902_run0 :=
  box36647_12_gram902_run0_eq

def box36647_12_gram902 : Tree 11 := .close 6 0x41a661a461949154a4519541
private theorem box36647_12_gram902_checked : box36647_12_gram902.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram900_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram902_run (by decide +kernel)

def box36647_12_gram900 : Tree 11 := .split 1 0x6152 4 5 (174951694146125) box36647_12_gram901 box36647_12_gram902
private theorem box36647_12_gram900_checked : box36647_12_gram900.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram898_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram900_run box36647_12_gram900_left_eq box36647_12_gram900_right_eq box36647_12_gram901_checked box36647_12_gram902_checked

def box36647_12_gram898 : Tree 11 := .split 1 0x42a6 5 6 (50680265935300) box36647_12_gram899 box36647_12_gram900
private theorem box36647_12_gram898_checked : box36647_12_gram898.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram897_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram898_run box36647_12_gram898_left_eq box36647_12_gram898_right_eq box36647_12_gram899_checked box36647_12_gram900_checked

private def box36647_12_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram897_right.bind (run row36647Orientation.signs 8 0xa054a46254626452654242a665a4a462))).map Grid.toRows)
private def box36647_12_gram903_run0 : Option (Grid 11) := box36647_12_gram903_run0Rows.map Grid.ofRows
private theorem box36647_12_gram903_run0_eq : (box36647_12_gram897_right.bind (run row36647Orientation.signs 8 0xa054a46254626452654242a665a4a462)) = box36647_12_gram903_run0 := by decide +kernel

private theorem box36647_12_gram903_run : box36647_12_gram897_right.bind (run row36647Orientation.signs 8 0xa054a46254626452654242a665a4a462) = box36647_12_gram903_run0 :=
  box36647_12_gram903_run0_eq

def box36647_12_gram903 : Tree 11 := .close 8 0xa054a46254626452654242a665a4a462
private theorem box36647_12_gram903_checked : box36647_12_gram903.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram897_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram903_run (by decide +kernel)

def box36647_12_gram897 : Tree 11 := .split 13 0x425121505041405150414051504142a69154a451405195415041 4 6 (-50680265935301) box36647_12_gram898 box36647_12_gram903
private theorem box36647_12_gram897_checked : box36647_12_gram897.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram891_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram897_run box36647_12_gram897_left_eq box36647_12_gram897_right_eq box36647_12_gram898_checked box36647_12_gram903_checked

def box36647_12_gram891 : Tree 11 := .split 2 0x61a5a265 4 5 (150097408503960) box36647_12_gram892 box36647_12_gram897
private theorem box36647_12_gram891_checked : box36647_12_gram891.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram890_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram891_run box36647_12_gram891_left_eq box36647_12_gram891_right_eq box36647_12_gram892_checked box36647_12_gram897_checked

private def box36647_12_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram890_right.bind (run row36647Orientation.signs 1 0x9276))).map Grid.toRows)
private def box36647_12_gram904_run0 : Option (Grid 11) := box36647_12_gram904_run0Rows.map Grid.ofRows
private theorem box36647_12_gram904_run0_eq : (box36647_12_gram890_right.bind (run row36647Orientation.signs 1 0x9276)) = box36647_12_gram904_run0 := by decide +kernel

private theorem box36647_12_gram904_run : box36647_12_gram890_right.bind (run row36647Orientation.signs 1 0x9276) = box36647_12_gram904_run0 :=
  box36647_12_gram904_run0_eq

private def box36647_12_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram904_run0 0 0 4 5 (150097408503960) false).map Grid.toRows)
private def box36647_12_gram904_left : Option (Grid 11) := box36647_12_gram904_leftRows.map Grid.ofRows
private theorem box36647_12_gram904_left_eq : splitChild? row36647Orientation.signs box36647_12_gram904_run0 0 0 4 5 (150097408503960) false = box36647_12_gram904_left := by decide +kernel

private def box36647_12_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram904_run0 0 0 4 5 (150097408503960) true).map Grid.toRows)
private def box36647_12_gram904_right : Option (Grid 11) := box36647_12_gram904_rightRows.map Grid.ofRows
private theorem box36647_12_gram904_right_eq : splitChild? row36647Orientation.signs box36647_12_gram904_run0 0 0 4 5 (150097408503960) true = box36647_12_gram904_right := by decide +kernel

private theorem box36647_12_gram905_run : box36647_12_gram904_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram904_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram904_left

private def box36647_12_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram904_left 0 0 4 6 (-50680265935301) false).map Grid.toRows)
private def box36647_12_gram905_left : Option (Grid 11) := box36647_12_gram905_leftRows.map Grid.ofRows
private theorem box36647_12_gram905_left_eq : splitChild? row36647Orientation.signs box36647_12_gram904_left 0 0 4 6 (-50680265935301) false = box36647_12_gram905_left := by decide +kernel

private def box36647_12_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram904_left 0 0 4 6 (-50680265935301) true).map Grid.toRows)
private def box36647_12_gram905_right : Option (Grid 11) := box36647_12_gram905_rightRows.map Grid.ofRows
private theorem box36647_12_gram905_right_eq : splitChild? row36647Orientation.signs box36647_12_gram904_left 0 0 4 6 (-50680265935301) true = box36647_12_gram905_right := by decide +kernel

private def box36647_12_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram905_left.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_12_gram906_run0 : Option (Grid 11) := box36647_12_gram906_run0Rows.map Grid.ofRows
private theorem box36647_12_gram906_run0_eq : (box36647_12_gram905_left.bind (run row36647Orientation.signs 1 0x9564)) = box36647_12_gram906_run0 := by decide +kernel

private theorem box36647_12_gram906_run : box36647_12_gram905_left.bind (run row36647Orientation.signs 1 0x9564) = box36647_12_gram906_run0 :=
  box36647_12_gram906_run0_eq

private def box36647_12_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram906_run0 0 0 5 6 (150097408503960) false).map Grid.toRows)
private def box36647_12_gram906_left : Option (Grid 11) := box36647_12_gram906_leftRows.map Grid.ofRows
private theorem box36647_12_gram906_left_eq : splitChild? row36647Orientation.signs box36647_12_gram906_run0 0 0 5 6 (150097408503960) false = box36647_12_gram906_left := by decide +kernel

private def box36647_12_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram906_run0 0 0 5 6 (150097408503960) true).map Grid.toRows)
private def box36647_12_gram906_right : Option (Grid 11) := box36647_12_gram906_rightRows.map Grid.ofRows
private theorem box36647_12_gram906_right_eq : splitChild? row36647Orientation.signs box36647_12_gram906_run0 0 0 5 6 (150097408503960) true = box36647_12_gram906_right := by decide +kernel

private def box36647_12_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram906_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265))).map Grid.toRows)
private def box36647_12_gram907_run0 : Option (Grid 11) := box36647_12_gram907_run0Rows.map Grid.ofRows
private theorem box36647_12_gram907_run0_eq : (box36647_12_gram906_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265)) = box36647_12_gram907_run0 := by decide +kernel

private theorem box36647_12_gram907_run : box36647_12_gram906_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265) = box36647_12_gram907_run0 :=
  box36647_12_gram907_run0_eq

private def box36647_12_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram907_run0 0 0 4 5 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram907_left : Option (Grid 11) := box36647_12_gram907_leftRows.map Grid.ofRows
private theorem box36647_12_gram907_left_eq : splitChild? row36647Orientation.signs box36647_12_gram907_run0 0 0 4 5 (125243122861795) false = box36647_12_gram907_left := by decide +kernel

private def box36647_12_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram907_run0 0 0 4 5 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram907_right : Option (Grid 11) := box36647_12_gram907_rightRows.map Grid.ofRows
private theorem box36647_12_gram907_right_eq : splitChild? row36647Orientation.signs box36647_12_gram907_run0 0 0 4 5 (125243122861795) true = box36647_12_gram907_right := by decide +kernel

private def box36647_12_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram907_left.bind (run row36647Orientation.signs 8 0x526464526542425142a621a6a4656194915464524251))).map Grid.toRows)
private def box36647_12_gram908_run0 : Option (Grid 11) := box36647_12_gram908_run0Rows.map Grid.ofRows
private theorem box36647_12_gram908_run0_eq : (box36647_12_gram907_left.bind (run row36647Orientation.signs 8 0x526464526542425142a621a6a4656194915464524251)) = box36647_12_gram908_run0 := by decide +kernel

private def box36647_12_gram908_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram908_run0.bind (run row36647Orientation.signs 3 0x526464526542))).map Grid.toRows)
private def box36647_12_gram908_run8 : Option (Grid 11) := box36647_12_gram908_run8Rows.map Grid.ofRows
private theorem box36647_12_gram908_run8_eq : (box36647_12_gram908_run0.bind (run row36647Orientation.signs 3 0x526464526542)) = box36647_12_gram908_run8 := by decide +kernel

private theorem box36647_12_gram908_run : box36647_12_gram907_left.bind (run row36647Orientation.signs 11 0x526464526542425142a621a6a4656194915464524251) = box36647_12_gram908_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x526464526542425142a621a6a4656194915464524251 box36647_12_gram908_run0_eq (box36647_12_gram908_run8_eq)

def box36647_12_gram908 : Tree 11 := .close 11 0x526464526542425142a621a6a4656194915464524251
private theorem box36647_12_gram908_checked : box36647_12_gram908.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram907_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram908_run (by decide +kernel)

private def box36647_12_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram907_right.bind (run row36647Orientation.signs 8 0x54214265216521a46194a2649164645261526542425142a621a661949154a451))).map Grid.toRows)
private def box36647_12_gram909_run0 : Option (Grid 11) := box36647_12_gram909_run0Rows.map Grid.ofRows
private theorem box36647_12_gram909_run0_eq : (box36647_12_gram907_right.bind (run row36647Orientation.signs 8 0x54214265216521a46194a2649164645261526542425142a621a661949154a451)) = box36647_12_gram909_run0 := by decide +kernel

private def box36647_12_gram909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram909_run0.bind (run row36647Orientation.signs 8 0x54214265216521a46194a26491646452))).map Grid.toRows)
private def box36647_12_gram909_run8 : Option (Grid 11) := box36647_12_gram909_run8Rows.map Grid.ofRows
private theorem box36647_12_gram909_run8_eq : (box36647_12_gram909_run0.bind (run row36647Orientation.signs 8 0x54214265216521a46194a26491646452)) = box36647_12_gram909_run8 := by decide +kernel

private theorem box36647_12_gram909_run : box36647_12_gram907_right.bind (run row36647Orientation.signs 16 0x54214265216521a46194a2649164645261526542425142a621a661949154a451) = box36647_12_gram909_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x54214265216521a46194a2649164645261526542425142a621a661949154a451 box36647_12_gram909_run0_eq (box36647_12_gram909_run8_eq)

def box36647_12_gram909 : Tree 11 := .close 16 0x54214265216521a46194a2649164645261526542425142a621a661949154a451
private theorem box36647_12_gram909_checked : box36647_12_gram909.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram907_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram909_run (by decide +kernel)

def box36647_12_gram907 : Tree 11 := .split 4 0x615242a621a5a265 4 5 (125243122861795) box36647_12_gram908 box36647_12_gram909
private theorem box36647_12_gram907_checked : box36647_12_gram907.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram906_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram907_run box36647_12_gram907_left_eq box36647_12_gram907_right_eq box36647_12_gram908_checked box36647_12_gram909_checked

private def box36647_12_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram906_right.bind (run row36647Orientation.signs 5 0x4251429621a5a2657652))).map Grid.toRows)
private def box36647_12_gram910_run0 : Option (Grid 11) := box36647_12_gram910_run0Rows.map Grid.ofRows
private theorem box36647_12_gram910_run0_eq : (box36647_12_gram906_right.bind (run row36647Orientation.signs 5 0x4251429621a5a2657652)) = box36647_12_gram910_run0 := by decide +kernel

private theorem box36647_12_gram910_run : box36647_12_gram906_right.bind (run row36647Orientation.signs 5 0x4251429621a5a2657652) = box36647_12_gram910_run0 :=
  box36647_12_gram910_run0_eq

private def box36647_12_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram910_run0 0 0 5 6 (174951694146125) false).map Grid.toRows)
private def box36647_12_gram910_left : Option (Grid 11) := box36647_12_gram910_leftRows.map Grid.ofRows
private theorem box36647_12_gram910_left_eq : splitChild? row36647Orientation.signs box36647_12_gram910_run0 0 0 5 6 (174951694146125) false = box36647_12_gram910_left := by decide +kernel

private def box36647_12_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram910_run0 0 0 5 6 (174951694146125) true).map Grid.toRows)
private def box36647_12_gram910_right : Option (Grid 11) := box36647_12_gram910_rightRows.map Grid.ofRows
private theorem box36647_12_gram910_right_eq : splitChild? row36647Orientation.signs box36647_12_gram910_run0 0 0 5 6 (174951694146125) true = box36647_12_gram910_right := by decide +kernel

private def box36647_12_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram910_left.bind (run row36647Orientation.signs 8 0x76424276769464727462425142a621a5a265))).map Grid.toRows)
private def box36647_12_gram911_run0 : Option (Grid 11) := box36647_12_gram911_run0Rows.map Grid.ofRows
private theorem box36647_12_gram911_run0_eq : (box36647_12_gram910_left.bind (run row36647Orientation.signs 8 0x76424276769464727462425142a621a5a265)) = box36647_12_gram911_run0 := by decide +kernel

private def box36647_12_gram911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram911_run0.bind (run row36647Orientation.signs 1 0x7642))).map Grid.toRows)
private def box36647_12_gram911_run8 : Option (Grid 11) := box36647_12_gram911_run8Rows.map Grid.ofRows
private theorem box36647_12_gram911_run8_eq : (box36647_12_gram911_run0.bind (run row36647Orientation.signs 1 0x7642)) = box36647_12_gram911_run8 := by decide +kernel

private theorem box36647_12_gram911_run : box36647_12_gram910_left.bind (run row36647Orientation.signs 9 0x76424276769464727462425142a621a5a265) = box36647_12_gram911_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x76424276769464727462425142a621a5a265 box36647_12_gram911_run0_eq (box36647_12_gram911_run8_eq)

def box36647_12_gram911 : Tree 11 := .close 9 0x76424276769464727462425142a621a5a265
private theorem box36647_12_gram911_checked : box36647_12_gram911.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram910_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram911_run (by decide +kernel)

private def box36647_12_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram910_right.bind (run row36647Orientation.signs 8 0x76424251427642a521a5a265647274627652))).map Grid.toRows)
private def box36647_12_gram912_run0 : Option (Grid 11) := box36647_12_gram912_run0Rows.map Grid.ofRows
private theorem box36647_12_gram912_run0_eq : (box36647_12_gram910_right.bind (run row36647Orientation.signs 8 0x76424251427642a521a5a265647274627652)) = box36647_12_gram912_run0 := by decide +kernel

private def box36647_12_gram912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram912_run0.bind (run row36647Orientation.signs 1 0x7642))).map Grid.toRows)
private def box36647_12_gram912_run8 : Option (Grid 11) := box36647_12_gram912_run8Rows.map Grid.ofRows
private theorem box36647_12_gram912_run8_eq : (box36647_12_gram912_run0.bind (run row36647Orientation.signs 1 0x7642)) = box36647_12_gram912_run8 := by decide +kernel

private theorem box36647_12_gram912_run : box36647_12_gram910_right.bind (run row36647Orientation.signs 9 0x76424251427642a521a5a265647274627652) = box36647_12_gram912_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x76424251427642a521a5a265647274627652 box36647_12_gram912_run0_eq (box36647_12_gram912_run8_eq)

def box36647_12_gram912 : Tree 11 := .close 9 0x76424251427642a521a5a265647274627652
private theorem box36647_12_gram912_checked : box36647_12_gram912.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram910_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram912_run (by decide +kernel)

def box36647_12_gram910 : Tree 11 := .split 5 0x4251429621a5a2657652 5 6 (174951694146125) box36647_12_gram911 box36647_12_gram912
private theorem box36647_12_gram910_checked : box36647_12_gram910.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram906_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram910_run box36647_12_gram910_left_eq box36647_12_gram910_right_eq box36647_12_gram911_checked box36647_12_gram912_checked

def box36647_12_gram906 : Tree 11 := .split 1 0x9564 5 6 (150097408503960) box36647_12_gram907 box36647_12_gram910
private theorem box36647_12_gram906_checked : box36647_12_gram906.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram905_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram906_run box36647_12_gram906_left_eq box36647_12_gram906_right_eq box36647_12_gram907_checked box36647_12_gram910_checked

private theorem box36647_12_gram913_run : box36647_12_gram905_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram905_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram905_right

private def box36647_12_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram905_right 0 0 5 6 (150097408503960) false).map Grid.toRows)
private def box36647_12_gram913_left : Option (Grid 11) := box36647_12_gram913_leftRows.map Grid.ofRows
private theorem box36647_12_gram913_left_eq : splitChild? row36647Orientation.signs box36647_12_gram905_right 0 0 5 6 (150097408503960) false = box36647_12_gram913_left := by decide +kernel

private def box36647_12_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram905_right 0 0 5 6 (150097408503960) true).map Grid.toRows)
private def box36647_12_gram913_right : Option (Grid 11) := box36647_12_gram913_rightRows.map Grid.ofRows
private theorem box36647_12_gram913_right_eq : splitChild? row36647Orientation.signs box36647_12_gram905_right 0 0 5 6 (150097408503960) true = box36647_12_gram913_right := by decide +kernel

private def box36647_12_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram913_left.bind (run row36647Orientation.signs 6 0x64526542425142a621a5a265))).map Grid.toRows)
private def box36647_12_gram914_run0 : Option (Grid 11) := box36647_12_gram914_run0Rows.map Grid.ofRows
private theorem box36647_12_gram914_run0_eq : (box36647_12_gram913_left.bind (run row36647Orientation.signs 6 0x64526542425142a621a5a265)) = box36647_12_gram914_run0 := by decide +kernel

private theorem box36647_12_gram914_run : box36647_12_gram913_left.bind (run row36647Orientation.signs 6 0x64526542425142a621a5a265) = box36647_12_gram914_run0 :=
  box36647_12_gram914_run0_eq

def box36647_12_gram914 : Tree 11 := .close 6 0x64526542425142a621a5a265
private theorem box36647_12_gram914_checked : box36647_12_gram914.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram913_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram914_run (by decide +kernel)

private def box36647_12_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram913_right.bind (run row36647Orientation.signs 8 0x429692764276746276424251429621a5a2657652))).map Grid.toRows)
private def box36647_12_gram915_run0 : Option (Grid 11) := box36647_12_gram915_run0Rows.map Grid.ofRows
private theorem box36647_12_gram915_run0_eq : (box36647_12_gram913_right.bind (run row36647Orientation.signs 8 0x429692764276746276424251429621a5a2657652)) = box36647_12_gram915_run0 := by decide +kernel

private def box36647_12_gram915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram915_run0.bind (run row36647Orientation.signs 2 0x42969276))).map Grid.toRows)
private def box36647_12_gram915_run8 : Option (Grid 11) := box36647_12_gram915_run8Rows.map Grid.ofRows
private theorem box36647_12_gram915_run8_eq : (box36647_12_gram915_run0.bind (run row36647Orientation.signs 2 0x42969276)) = box36647_12_gram915_run8 := by decide +kernel

private theorem box36647_12_gram915_run : box36647_12_gram913_right.bind (run row36647Orientation.signs 10 0x429692764276746276424251429621a5a2657652) = box36647_12_gram915_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x429692764276746276424251429621a5a2657652 box36647_12_gram915_run0_eq (box36647_12_gram915_run8_eq)

def box36647_12_gram915 : Tree 11 := .close 10 0x429692764276746276424251429621a5a2657652
private theorem box36647_12_gram915_checked : box36647_12_gram915.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram913_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram915_run (by decide +kernel)

def box36647_12_gram913 : Tree 11 := .split 0 0x0 5 6 (150097408503960) box36647_12_gram914 box36647_12_gram915
private theorem box36647_12_gram913_checked : box36647_12_gram913.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram905_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram913_run box36647_12_gram913_left_eq box36647_12_gram913_right_eq box36647_12_gram914_checked box36647_12_gram915_checked

def box36647_12_gram905 : Tree 11 := .split 0 0x0 4 6 (-50680265935301) box36647_12_gram906 box36647_12_gram913
private theorem box36647_12_gram905_checked : box36647_12_gram905.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram904_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram905_run box36647_12_gram905_left_eq box36647_12_gram905_right_eq box36647_12_gram906_checked box36647_12_gram913_checked

private def box36647_12_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram904_right.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041a45140515041))).map Grid.toRows)
private def box36647_12_gram916_run0 : Option (Grid 11) := box36647_12_gram916_run0Rows.map Grid.ofRows
private theorem box36647_12_gram916_run0_eq : (box36647_12_gram904_right.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041a45140515041)) = box36647_12_gram916_run0 := by decide +kernel

private def box36647_12_gram916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram916_run0.bind (run row36647Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36647_12_gram916_run8 : Option (Grid 11) := box36647_12_gram916_run8Rows.map Grid.ofRows
private theorem box36647_12_gram916_run8_eq : (box36647_12_gram916_run0.bind (run row36647Orientation.signs 2 0x42512150)) = box36647_12_gram916_run8 := by decide +kernel

private theorem box36647_12_gram916_run : box36647_12_gram904_right.bind (run row36647Orientation.signs 10 0x4251215050414051504140515041a45140515041) = box36647_12_gram916_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x4251215050414051504140515041a45140515041 box36647_12_gram916_run0_eq (box36647_12_gram916_run8_eq)

private def box36647_12_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram916_run8 0 0 4 6 (-50680265935301) false).map Grid.toRows)
private def box36647_12_gram916_left : Option (Grid 11) := box36647_12_gram916_leftRows.map Grid.ofRows
private theorem box36647_12_gram916_left_eq : splitChild? row36647Orientation.signs box36647_12_gram916_run8 0 0 4 6 (-50680265935301) false = box36647_12_gram916_left := by decide +kernel

private def box36647_12_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram916_run8 0 0 4 6 (-50680265935301) true).map Grid.toRows)
private def box36647_12_gram916_right : Option (Grid 11) := box36647_12_gram916_rightRows.map Grid.ofRows
private theorem box36647_12_gram916_right_eq : splitChild? row36647Orientation.signs box36647_12_gram916_run8 0 0 4 6 (-50680265935301) true = box36647_12_gram916_right := by decide +kernel

private def box36647_12_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram916_left.bind (run row36647Orientation.signs 2 0xa9649564))).map Grid.toRows)
private def box36647_12_gram917_run0 : Option (Grid 11) := box36647_12_gram917_run0Rows.map Grid.ofRows
private theorem box36647_12_gram917_run0_eq : (box36647_12_gram916_left.bind (run row36647Orientation.signs 2 0xa9649564)) = box36647_12_gram917_run0 := by decide +kernel

private theorem box36647_12_gram917_run : box36647_12_gram916_left.bind (run row36647Orientation.signs 2 0xa9649564) = box36647_12_gram917_run0 :=
  box36647_12_gram917_run0_eq

private def box36647_12_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram917_run0 0 0 5 6 (150097408503960) false).map Grid.toRows)
private def box36647_12_gram917_left : Option (Grid 11) := box36647_12_gram917_leftRows.map Grid.ofRows
private theorem box36647_12_gram917_left_eq : splitChild? row36647Orientation.signs box36647_12_gram917_run0 0 0 5 6 (150097408503960) false = box36647_12_gram917_left := by decide +kernel

private def box36647_12_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram917_run0 0 0 5 6 (150097408503960) true).map Grid.toRows)
private def box36647_12_gram917_right : Option (Grid 11) := box36647_12_gram917_rightRows.map Grid.ofRows
private theorem box36647_12_gram917_right_eq : splitChild? row36647Orientation.signs box36647_12_gram917_run0 0 0 5 6 (150097408503960) true = box36647_12_gram917_right := by decide +kernel

private def box36647_12_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram917_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_12_gram918_run0 : Option (Grid 11) := box36647_12_gram918_run0Rows.map Grid.ofRows
private theorem box36647_12_gram918_run0_eq : (box36647_12_gram917_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_12_gram918_run0 := by decide +kernel

private theorem box36647_12_gram918_run : box36647_12_gram917_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_12_gram918_run0 :=
  box36647_12_gram918_run0_eq

private def box36647_12_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram918_run0 0 0 4 5 (174951694146125) false).map Grid.toRows)
private def box36647_12_gram918_left : Option (Grid 11) := box36647_12_gram918_leftRows.map Grid.ofRows
private theorem box36647_12_gram918_left_eq : splitChild? row36647Orientation.signs box36647_12_gram918_run0 0 0 4 5 (174951694146125) false = box36647_12_gram918_left := by decide +kernel

private def box36647_12_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram918_run0 0 0 4 5 (174951694146125) true).map Grid.toRows)
private def box36647_12_gram918_right : Option (Grid 11) := box36647_12_gram918_rightRows.map Grid.ofRows
private theorem box36647_12_gram918_right_eq : splitChild? row36647Orientation.signs box36647_12_gram918_run0 0 0 4 5 (174951694146125) true = box36647_12_gram918_right := by decide +kernel

private def box36647_12_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram918_left.bind (run row36647Orientation.signs 8 0xa164a46264526152425121a991a4a96161949154))).map Grid.toRows)
private def box36647_12_gram919_run0 : Option (Grid 11) := box36647_12_gram919_run0Rows.map Grid.ofRows
private theorem box36647_12_gram919_run0_eq : (box36647_12_gram918_left.bind (run row36647Orientation.signs 8 0xa164a46264526152425121a991a4a96161949154)) = box36647_12_gram919_run0 := by decide +kernel

private def box36647_12_gram919_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram919_run0.bind (run row36647Orientation.signs 2 0xa164a462))).map Grid.toRows)
private def box36647_12_gram919_run8 : Option (Grid 11) := box36647_12_gram919_run8Rows.map Grid.ofRows
private theorem box36647_12_gram919_run8_eq : (box36647_12_gram919_run0.bind (run row36647Orientation.signs 2 0xa164a462)) = box36647_12_gram919_run8 := by decide +kernel

private theorem box36647_12_gram919_run : box36647_12_gram918_left.bind (run row36647Orientation.signs 10 0xa164a46264526152425121a991a4a96161949154) = box36647_12_gram919_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa164a46264526152425121a991a4a96161949154 box36647_12_gram919_run0_eq (box36647_12_gram919_run8_eq)

def box36647_12_gram919 : Tree 11 := .close 10 0xa164a46264526152425121a991a4a96161949154
private theorem box36647_12_gram919_checked : box36647_12_gram919.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram918_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram919_run (by decide +kernel)

private def box36647_12_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram918_right.bind (run row36647Orientation.signs 7 0x615221a661a461949154a4519541))).map Grid.toRows)
private def box36647_12_gram920_run0 : Option (Grid 11) := box36647_12_gram920_run0Rows.map Grid.ofRows
private theorem box36647_12_gram920_run0_eq : (box36647_12_gram918_right.bind (run row36647Orientation.signs 7 0x615221a661a461949154a4519541)) = box36647_12_gram920_run0 := by decide +kernel

private theorem box36647_12_gram920_run : box36647_12_gram918_right.bind (run row36647Orientation.signs 7 0x615221a661a461949154a4519541) = box36647_12_gram920_run0 :=
  box36647_12_gram920_run0_eq

def box36647_12_gram920 : Tree 11 := .close 7 0x615221a661a461949154a4519541
private theorem box36647_12_gram920_checked : box36647_12_gram920.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram918_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram920_run (by decide +kernel)

def box36647_12_gram918 : Tree 11 := .split 3 0x42a6a2656152 4 5 (174951694146125) box36647_12_gram919 box36647_12_gram920
private theorem box36647_12_gram918_checked : box36647_12_gram918.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram917_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram918_run box36647_12_gram918_left_eq box36647_12_gram918_right_eq box36647_12_gram919_checked box36647_12_gram920_checked

private def box36647_12_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram917_right.bind (run row36647Orientation.signs 5 0x427642a57465a2657652))).map Grid.toRows)
private def box36647_12_gram921_run0 : Option (Grid 11) := box36647_12_gram921_run0Rows.map Grid.ofRows
private theorem box36647_12_gram921_run0_eq : (box36647_12_gram917_right.bind (run row36647Orientation.signs 5 0x427642a57465a2657652)) = box36647_12_gram921_run0 := by decide +kernel

private theorem box36647_12_gram921_run : box36647_12_gram917_right.bind (run row36647Orientation.signs 5 0x427642a57465a2657652) = box36647_12_gram921_run0 :=
  box36647_12_gram921_run0_eq

private def box36647_12_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram921_run0 0 0 4 5 (174951694146125) false).map Grid.toRows)
private def box36647_12_gram921_left : Option (Grid 11) := box36647_12_gram921_leftRows.map Grid.ofRows
private theorem box36647_12_gram921_left_eq : splitChild? row36647Orientation.signs box36647_12_gram921_run0 0 0 4 5 (174951694146125) false = box36647_12_gram921_left := by decide +kernel

private def box36647_12_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram921_run0 0 0 4 5 (174951694146125) true).map Grid.toRows)
private def box36647_12_gram921_right : Option (Grid 11) := box36647_12_gram921_rightRows.map Grid.ofRows
private theorem box36647_12_gram921_right_eq : splitChild? row36647Orientation.signs box36647_12_gram921_run0 0 0 4 5 (174951694146125) true = box36647_12_gram921_right := by decide +kernel

private def box36647_12_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram921_left.bind (run row36647Orientation.signs 7 0x647274627642425121a4a2644251))).map Grid.toRows)
private def box36647_12_gram922_run0 : Option (Grid 11) := box36647_12_gram922_run0Rows.map Grid.ofRows
private theorem box36647_12_gram922_run0_eq : (box36647_12_gram921_left.bind (run row36647Orientation.signs 7 0x647274627642425121a4a2644251)) = box36647_12_gram922_run0 := by decide +kernel

private theorem box36647_12_gram922_run : box36647_12_gram921_left.bind (run row36647Orientation.signs 7 0x647274627642425121a4a2644251) = box36647_12_gram922_run0 :=
  box36647_12_gram922_run0_eq

def box36647_12_gram922 : Tree 11 := .close 7 0x647274627642425121a4a2644251
private theorem box36647_12_gram922_checked : box36647_12_gram922.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram921_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram922_run (by decide +kernel)

private def box36647_12_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram921_right.bind (run row36647Orientation.signs 7 0xa46242a1a241a42142a521a4a451))).map Grid.toRows)
private def box36647_12_gram923_run0 : Option (Grid 11) := box36647_12_gram923_run0Rows.map Grid.ofRows
private theorem box36647_12_gram923_run0_eq : (box36647_12_gram921_right.bind (run row36647Orientation.signs 7 0xa46242a1a241a42142a521a4a451)) = box36647_12_gram923_run0 := by decide +kernel

private theorem box36647_12_gram923_run : box36647_12_gram921_right.bind (run row36647Orientation.signs 7 0xa46242a1a241a42142a521a4a451) = box36647_12_gram923_run0 :=
  box36647_12_gram923_run0_eq

def box36647_12_gram923 : Tree 11 := .close 7 0xa46242a1a241a42142a521a4a451
private theorem box36647_12_gram923_checked : box36647_12_gram923.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram921_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram923_run (by decide +kernel)

def box36647_12_gram921 : Tree 11 := .split 5 0x427642a57465a2657652 4 5 (174951694146125) box36647_12_gram922 box36647_12_gram923
private theorem box36647_12_gram921_checked : box36647_12_gram921.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram917_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram921_run box36647_12_gram921_left_eq box36647_12_gram921_right_eq box36647_12_gram922_checked box36647_12_gram923_checked

def box36647_12_gram917 : Tree 11 := .split 2 0xa9649564 5 6 (150097408503960) box36647_12_gram918 box36647_12_gram921
private theorem box36647_12_gram917_checked : box36647_12_gram917.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram916_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram917_run box36647_12_gram917_left_eq box36647_12_gram917_right_eq box36647_12_gram918_checked box36647_12_gram921_checked

private def box36647_12_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram916_right.bind (run row36647Orientation.signs 4 0x6194915495419564))).map Grid.toRows)
private def box36647_12_gram924_run0 : Option (Grid 11) := box36647_12_gram924_run0Rows.map Grid.ofRows
private theorem box36647_12_gram924_run0_eq : (box36647_12_gram916_right.bind (run row36647Orientation.signs 4 0x6194915495419564)) = box36647_12_gram924_run0 := by decide +kernel

private theorem box36647_12_gram924_run : box36647_12_gram916_right.bind (run row36647Orientation.signs 4 0x6194915495419564) = box36647_12_gram924_run0 :=
  box36647_12_gram924_run0_eq

private def box36647_12_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram924_run0 0 0 5 6 (150097408503960) false).map Grid.toRows)
private def box36647_12_gram924_left : Option (Grid 11) := box36647_12_gram924_leftRows.map Grid.ofRows
private theorem box36647_12_gram924_left_eq : splitChild? row36647Orientation.signs box36647_12_gram924_run0 0 0 5 6 (150097408503960) false = box36647_12_gram924_left := by decide +kernel

private def box36647_12_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram924_run0 0 0 5 6 (150097408503960) true).map Grid.toRows)
private def box36647_12_gram924_right : Option (Grid 11) := box36647_12_gram924_rightRows.map Grid.ofRows
private theorem box36647_12_gram924_right_eq : splitChild? row36647Orientation.signs box36647_12_gram924_run0 0 0 5 6 (150097408503960) true = box36647_12_gram924_right := by decide +kernel

private def box36647_12_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram924_left.bind (run row36647Orientation.signs 8 0x62a5a26464526542a46142a6a2656152))).map Grid.toRows)
private def box36647_12_gram925_run0 : Option (Grid 11) := box36647_12_gram925_run0Rows.map Grid.ofRows
private theorem box36647_12_gram925_run0_eq : (box36647_12_gram924_left.bind (run row36647Orientation.signs 8 0x62a5a26464526542a46142a6a2656152)) = box36647_12_gram925_run0 := by decide +kernel

private theorem box36647_12_gram925_run : box36647_12_gram924_left.bind (run row36647Orientation.signs 8 0x62a5a26464526542a46142a6a2656152) = box36647_12_gram925_run0 :=
  box36647_12_gram925_run0_eq

def box36647_12_gram925 : Tree 11 := .close 8 0x62a5a26464526542a46142a6a2656152
private theorem box36647_12_gram925_checked : box36647_12_gram925.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram924_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram925_run (by decide +kernel)

private def box36647_12_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram924_right.bind (run row36647Orientation.signs 8 0x647274627642425142a521a4a26442a5a2657652))).map Grid.toRows)
private def box36647_12_gram926_run0 : Option (Grid 11) := box36647_12_gram926_run0Rows.map Grid.ofRows
private theorem box36647_12_gram926_run0_eq : (box36647_12_gram924_right.bind (run row36647Orientation.signs 8 0x647274627642425142a521a4a26442a5a2657652)) = box36647_12_gram926_run0 := by decide +kernel

private def box36647_12_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram926_run0.bind (run row36647Orientation.signs 2 0x64727462))).map Grid.toRows)
private def box36647_12_gram926_run8 : Option (Grid 11) := box36647_12_gram926_run8Rows.map Grid.ofRows
private theorem box36647_12_gram926_run8_eq : (box36647_12_gram926_run0.bind (run row36647Orientation.signs 2 0x64727462)) = box36647_12_gram926_run8 := by decide +kernel

private theorem box36647_12_gram926_run : box36647_12_gram924_right.bind (run row36647Orientation.signs 10 0x647274627642425142a521a4a26442a5a2657652) = box36647_12_gram926_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x647274627642425142a521a4a26442a5a2657652 box36647_12_gram926_run0_eq (box36647_12_gram926_run8_eq)

def box36647_12_gram926 : Tree 11 := .close 10 0x647274627642425142a521a4a26442a5a2657652
private theorem box36647_12_gram926_checked : box36647_12_gram926.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram924_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram926_run (by decide +kernel)

def box36647_12_gram924 : Tree 11 := .split 4 0x6194915495419564 5 6 (150097408503960) box36647_12_gram925 box36647_12_gram926
private theorem box36647_12_gram924_checked : box36647_12_gram924.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram916_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram924_run box36647_12_gram924_left_eq box36647_12_gram924_right_eq box36647_12_gram925_checked box36647_12_gram926_checked

def box36647_12_gram916 : Tree 11 := .split 10 0x4251215050414051504140515041a45140515041 4 6 (-50680265935301) box36647_12_gram917 box36647_12_gram924
private theorem box36647_12_gram916_checked : box36647_12_gram916.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram904_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram916_run box36647_12_gram916_left_eq box36647_12_gram916_right_eq box36647_12_gram917_checked box36647_12_gram924_checked

def box36647_12_gram904 : Tree 11 := .split 1 0x9276 4 5 (150097408503960) box36647_12_gram905 box36647_12_gram916
private theorem box36647_12_gram904_checked : box36647_12_gram904.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram890_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram904_run box36647_12_gram904_left_eq box36647_12_gram904_right_eq box36647_12_gram905_checked box36647_12_gram916_checked

def box36647_12_gram890 : Tree 11 := .split 0 0x0 5 6 (100388837219630) box36647_12_gram891 box36647_12_gram904
theorem box36647_12_gram890_checked : box36647_12_gram890.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram684_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram890_run box36647_12_gram890_left_eq box36647_12_gram890_right_eq box36647_12_gram891_checked box36647_12_gram904_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
