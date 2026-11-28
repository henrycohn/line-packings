module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11134 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11134_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11134Pattern row11134Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11134_14_start : Option (Grid 12) := box11134_14_startRows.map Grid.ofRows
private theorem box11134_14_start_eq : (some (angleStart row11134Pattern row11134Cuts (208959985835573, 209329421742506))) = box11134_14_start := by decide +kernel

private def box11134_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_start.bind (run row11134Orientation.signs 2 0xb2547261))).map Grid.toRows)
private def box11134_14_gram0_run0 : Option (Grid 12) := box11134_14_gram0_run0Rows.map Grid.ofRows
private theorem box11134_14_gram0_run0_eq : (box11134_14_start.bind (run row11134Orientation.signs 2 0xb2547261)) = box11134_14_gram0_run0 := by decide +kernel

private theorem box11134_14_gram0_run : box11134_14_start.bind (run row11134Orientation.signs 2 0xb2547261) = box11134_14_gram0_run0 :=
  box11134_14_gram0_run0_eq

private def box11134_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram0_run0 0 0 3 6 (111029297708715) false).map Grid.toRows)
private def box11134_14_gram0_left : Option (Grid 12) := box11134_14_gram0_leftRows.map Grid.ofRows
private theorem box11134_14_gram0_left_eq : splitChild? row11134Orientation.signs box11134_14_gram0_run0 0 0 3 6 (111029297708715) false = box11134_14_gram0_left := by decide +kernel

private def box11134_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram0_run0 0 0 3 6 (111029297708715) true).map Grid.toRows)
private def box11134_14_gram0_right : Option (Grid 12) := box11134_14_gram0_rightRows.map Grid.ofRows
private theorem box11134_14_gram0_right_eq : splitChild? row11134Orientation.signs box11134_14_gram0_run0 0 0 3 6 (111029297708715) true = box11134_14_gram0_right := by decide +kernel

private theorem box11134_14_gram1_run : box11134_14_gram0_left.bind (run row11134Orientation.signs 0 0x0) = box11134_14_gram0_left :=
  run_from_zero row11134Orientation.signs 0 box11134_14_gram0_left

private def box11134_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram0_left 0 0 3 4 (105567968823889) false).map Grid.toRows)
private def box11134_14_gram1_left : Option (Grid 12) := box11134_14_gram1_leftRows.map Grid.ofRows
private theorem box11134_14_gram1_left_eq : splitChild? row11134Orientation.signs box11134_14_gram0_left 0 0 3 4 (105567968823889) false = box11134_14_gram1_left := by decide +kernel

private def box11134_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram0_left 0 0 3 4 (105567968823889) true).map Grid.toRows)
private def box11134_14_gram1_right : Option (Grid 12) := box11134_14_gram1_rightRows.map Grid.ofRows
private theorem box11134_14_gram1_right_eq : splitChild? row11134Orientation.signs box11134_14_gram0_left 0 0 3 4 (105567968823889) true = box11134_14_gram1_right := by decide +kernel

private def box11134_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram1_left.bind (run row11134Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11134_14_gram2_run0 : Option (Grid 12) := box11134_14_gram2_run0Rows.map Grid.ofRows
private theorem box11134_14_gram2_run0_eq : (box11134_14_gram1_left.bind (run row11134Orientation.signs 1 0x3210)) = box11134_14_gram2_run0 := by decide +kernel

private theorem box11134_14_gram2_run : box11134_14_gram1_left.bind (run row11134Orientation.signs 1 0x3210) = box11134_14_gram2_run0 :=
  box11134_14_gram2_run0_eq

private def box11134_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram2_run0 0 0 3 6 (69903829983712) false).map Grid.toRows)
private def box11134_14_gram2_left : Option (Grid 12) := box11134_14_gram2_leftRows.map Grid.ofRows
private theorem box11134_14_gram2_left_eq : splitChild? row11134Orientation.signs box11134_14_gram2_run0 0 0 3 6 (69903829983712) false = box11134_14_gram2_left := by decide +kernel

private def box11134_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram2_run0 0 0 3 6 (69903829983712) true).map Grid.toRows)
private def box11134_14_gram2_right : Option (Grid 12) := box11134_14_gram2_rightRows.map Grid.ofRows
private theorem box11134_14_gram2_right_eq : splitChild? row11134Orientation.signs box11134_14_gram2_run0 0 0 3 6 (69903829983712) true = box11134_14_gram2_right := by decide +kernel

private def box11134_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram2_left.bind (run row11134Orientation.signs 2 0x93b8b398))).map Grid.toRows)
private def box11134_14_gram3_run0 : Option (Grid 12) := box11134_14_gram3_run0Rows.map Grid.ofRows
private theorem box11134_14_gram3_run0_eq : (box11134_14_gram2_left.bind (run row11134Orientation.signs 2 0x93b8b398)) = box11134_14_gram3_run0 := by decide +kernel

private theorem box11134_14_gram3_run : box11134_14_gram2_left.bind (run row11134Orientation.signs 2 0x93b8b398) = box11134_14_gram3_run0 :=
  box11134_14_gram3_run0_eq

private def box11134_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram3_run0 0 0 3 4 (67173165541299) false).map Grid.toRows)
private def box11134_14_gram3_left : Option (Grid 12) := box11134_14_gram3_leftRows.map Grid.ofRows
private theorem box11134_14_gram3_left_eq : splitChild? row11134Orientation.signs box11134_14_gram3_run0 0 0 3 4 (67173165541299) false = box11134_14_gram3_left := by decide +kernel

private def box11134_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram3_run0 0 0 3 4 (67173165541299) true).map Grid.toRows)
private def box11134_14_gram3_right : Option (Grid 12) := box11134_14_gram3_rightRows.map Grid.ofRows
private theorem box11134_14_gram3_right_eq : splitChild? row11134Orientation.signs box11134_14_gram3_run0 0 0 3 4 (67173165541299) true = box11134_14_gram3_right := by decide +kernel

private def box11134_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram3_left.bind (run row11134Orientation.signs 4 0x946393b8b3989364))).map Grid.toRows)
private def box11134_14_gram4_run0 : Option (Grid 12) := box11134_14_gram4_run0Rows.map Grid.ofRows
private theorem box11134_14_gram4_run0_eq : (box11134_14_gram3_left.bind (run row11134Orientation.signs 4 0x946393b8b3989364)) = box11134_14_gram4_run0 := by decide +kernel

private theorem box11134_14_gram4_run : box11134_14_gram3_left.bind (run row11134Orientation.signs 4 0x946393b8b3989364) = box11134_14_gram4_run0 :=
  box11134_14_gram4_run0_eq

def box11134_14_gram4 : Tree 12 := .close 4 0x946393b8b3989364
private theorem box11134_14_gram4_checked : box11134_14_gram4.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box11134_14_gram4_run (by decide +kernel)

private def box11134_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram3_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031))).map Grid.toRows)
private def box11134_14_gram5_run0 : Option (Grid 12) := box11134_14_gram5_run0Rows.map Grid.ofRows
private theorem box11134_14_gram5_run0_eq : (box11134_14_gram3_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031)) = box11134_14_gram5_run0 := by decide +kernel

private theorem box11134_14_gram5_run : box11134_14_gram3_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031) = box11134_14_gram5_run0 :=
  box11134_14_gram5_run0_eq

def box11134_14_gram5 : Tree 12 := .close 5 0xb4323240b39893644031
private theorem box11134_14_gram5_checked : box11134_14_gram5.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box11134_14_gram5_run (by decide +kernel)

def box11134_14_gram3 : Tree 12 := .split 2 0x93b8b398 3 4 (67173165541299) box11134_14_gram4 box11134_14_gram5
private theorem box11134_14_gram3_checked : box11134_14_gram3.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box11134_14_gram3_run box11134_14_gram3_left_eq box11134_14_gram3_right_eq box11134_14_gram4_checked box11134_14_gram5_checked

private theorem box11134_14_gram6_run : box11134_14_gram2_right.bind (run row11134Orientation.signs 0 0x0) = box11134_14_gram2_right :=
  run_from_zero row11134Orientation.signs 0 box11134_14_gram2_right

private def box11134_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram2_right 0 0 3 4 (67173165541299) false).map Grid.toRows)
private def box11134_14_gram6_left : Option (Grid 12) := box11134_14_gram6_leftRows.map Grid.ofRows
private theorem box11134_14_gram6_left_eq : splitChild? row11134Orientation.signs box11134_14_gram2_right 0 0 3 4 (67173165541299) false = box11134_14_gram6_left := by decide +kernel

private def box11134_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram2_right 0 0 3 4 (67173165541299) true).map Grid.toRows)
private def box11134_14_gram6_right : Option (Grid 12) := box11134_14_gram6_rightRows.map Grid.ofRows
private theorem box11134_14_gram6_right_eq : splitChild? row11134Orientation.signs box11134_14_gram2_right 0 0 3 4 (67173165541299) true = box11134_14_gram6_right := by decide +kernel

private def box11134_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram6_left.bind (run row11134Orientation.signs 9 0x93b8b39893b8b39893b8b39893b8b39893b8))).map Grid.toRows)
private def box11134_14_gram7_run0 : Option (Grid 12) := box11134_14_gram7_run0Rows.map Grid.ofRows
private theorem box11134_14_gram7_run0_eq : (box11134_14_gram6_left.bind (run row11134Orientation.signs 9 0x93b8b39893b8b39893b8b39893b8b39893b8)) = box11134_14_gram7_run0 := by decide +kernel

private theorem box11134_14_gram7_run : box11134_14_gram6_left.bind (run row11134Orientation.signs 9 0x93b8b39893b8b39893b8b39893b8b39893b8) = box11134_14_gram7_run0 :=
  box11134_14_gram7_run0_eq

private def box11134_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram7_run0 0 0 3 6 (90466563846213) false).map Grid.toRows)
private def box11134_14_gram7_left : Option (Grid 12) := box11134_14_gram7_leftRows.map Grid.ofRows
private theorem box11134_14_gram7_left_eq : splitChild? row11134Orientation.signs box11134_14_gram7_run0 0 0 3 6 (90466563846213) false = box11134_14_gram7_left := by decide +kernel

private def box11134_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram7_run0 0 0 3 6 (90466563846213) true).map Grid.toRows)
private def box11134_14_gram7_right : Option (Grid 12) := box11134_14_gram7_rightRows.map Grid.ofRows
private theorem box11134_14_gram7_right_eq : splitChild? row11134Orientation.signs box11134_14_gram7_run0 0 0 3 6 (90466563846213) true = box11134_14_gram7_right := by decide +kernel

private def box11134_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram7_left.bind (run row11134Orientation.signs 12 0x32612130321032b4b2432130b39832b4b24393b8b3989364))).map Grid.toRows)
private def box11134_14_gram8_run0 : Option (Grid 12) := box11134_14_gram8_run0Rows.map Grid.ofRows
private theorem box11134_14_gram8_run0_eq : (box11134_14_gram7_left.bind (run row11134Orientation.signs 12 0x32612130321032b4b2432130b39832b4b24393b8b3989364)) = box11134_14_gram8_run0 := by decide +kernel

private theorem box11134_14_gram8_run : box11134_14_gram7_left.bind (run row11134Orientation.signs 12 0x32612130321032b4b2432130b39832b4b24393b8b3989364) = box11134_14_gram8_run0 :=
  box11134_14_gram8_run0_eq

def box11134_14_gram8 : Tree 12 := .close 12 0x32612130321032b4b2432130b39832b4b24393b8b3989364
private theorem box11134_14_gram8_checked : box11134_14_gram8.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box11134_14_gram8_run (by decide +kernel)

private theorem box11134_14_gram9_run : box11134_14_gram7_right.bind (run row11134Orientation.signs 0 0x0) = box11134_14_gram7_right :=
  run_from_zero row11134Orientation.signs 0 box11134_14_gram7_right

private def box11134_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram7_right 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11134_14_gram9_left : Option (Grid 12) := box11134_14_gram9_leftRows.map Grid.ofRows
private theorem box11134_14_gram9_left_eq : splitChild? row11134Orientation.signs box11134_14_gram7_right 0 0 3 4 (47975763900004) false = box11134_14_gram9_left := by decide +kernel

private def box11134_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram7_right 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11134_14_gram9_right : Option (Grid 12) := box11134_14_gram9_rightRows.map Grid.ofRows
private theorem box11134_14_gram9_right_eq : splitChild? row11134Orientation.signs box11134_14_gram7_right 0 0 3 4 (47975763900004) true = box11134_14_gram9_right := by decide +kernel

private def box11134_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram9_left.bind (run row11134Orientation.signs 10 0xb4323210b398213093b832b43240b39893644031))).map Grid.toRows)
private def box11134_14_gram10_run0 : Option (Grid 12) := box11134_14_gram10_run0Rows.map Grid.ofRows
private theorem box11134_14_gram10_run0_eq : (box11134_14_gram9_left.bind (run row11134Orientation.signs 10 0xb4323210b398213093b832b43240b39893644031)) = box11134_14_gram10_run0 := by decide +kernel

private theorem box11134_14_gram10_run : box11134_14_gram9_left.bind (run row11134Orientation.signs 10 0xb4323210b398213093b832b43240b39893644031) = box11134_14_gram10_run0 :=
  box11134_14_gram10_run0_eq

def box11134_14_gram10 : Tree 12 := .close 10 0xb4323210b398213093b832b43240b39893644031
private theorem box11134_14_gram10_checked : box11134_14_gram10.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box11134_14_gram10_run (by decide +kernel)

private def box11134_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram9_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031))).map Grid.toRows)
private def box11134_14_gram11_run0 : Option (Grid 12) := box11134_14_gram11_run0Rows.map Grid.ofRows
private theorem box11134_14_gram11_run0_eq : (box11134_14_gram9_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031)) = box11134_14_gram11_run0 := by decide +kernel

private theorem box11134_14_gram11_run : box11134_14_gram9_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031) = box11134_14_gram11_run0 :=
  box11134_14_gram11_run0_eq

def box11134_14_gram11 : Tree 12 := .close 5 0xb4323240b39893644031
private theorem box11134_14_gram11_checked : box11134_14_gram11.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box11134_14_gram11_run (by decide +kernel)

def box11134_14_gram9 : Tree 12 := .split 0 0x0 3 4 (47975763900004) box11134_14_gram10 box11134_14_gram11
private theorem box11134_14_gram9_checked : box11134_14_gram9.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box11134_14_gram9_run box11134_14_gram9_left_eq box11134_14_gram9_right_eq box11134_14_gram10_checked box11134_14_gram11_checked

def box11134_14_gram7 : Tree 12 := .split 9 0x93b8b39893b8b39893b8b39893b8b39893b8 3 6 (90466563846213) box11134_14_gram8 box11134_14_gram9
private theorem box11134_14_gram7_checked : box11134_14_gram7.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box11134_14_gram7_run box11134_14_gram7_left_eq box11134_14_gram7_right_eq box11134_14_gram8_checked box11134_14_gram9_checked

private def box11134_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram6_right.bind (run row11134Orientation.signs 10 0x32969243324093b84263b3423240b39893644031))).map Grid.toRows)
private def box11134_14_gram12_run0 : Option (Grid 12) := box11134_14_gram12_run0Rows.map Grid.ofRows
private theorem box11134_14_gram12_run0_eq : (box11134_14_gram6_right.bind (run row11134Orientation.signs 10 0x32969243324093b84263b3423240b39893644031)) = box11134_14_gram12_run0 := by decide +kernel

private theorem box11134_14_gram12_run : box11134_14_gram6_right.bind (run row11134Orientation.signs 10 0x32969243324093b84263b3423240b39893644031) = box11134_14_gram12_run0 :=
  box11134_14_gram12_run0_eq

def box11134_14_gram12 : Tree 12 := .close 10 0x32969243324093b84263b3423240b39893644031
private theorem box11134_14_gram12_checked : box11134_14_gram12.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box11134_14_gram12_run (by decide +kernel)

def box11134_14_gram6 : Tree 12 := .split 0 0x0 3 4 (67173165541299) box11134_14_gram7 box11134_14_gram12
private theorem box11134_14_gram6_checked : box11134_14_gram6.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11134_14_gram6_run box11134_14_gram6_left_eq box11134_14_gram6_right_eq box11134_14_gram7_checked box11134_14_gram12_checked

def box11134_14_gram2 : Tree 12 := .split 1 0x3210 3 6 (69903829983712) box11134_14_gram3 box11134_14_gram6
private theorem box11134_14_gram2_checked : box11134_14_gram2.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11134_14_gram2_run box11134_14_gram2_left_eq box11134_14_gram2_right_eq box11134_14_gram3_checked box11134_14_gram6_checked

private def box11134_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram1_right.bind (run row11134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11134_14_gram13_run0 : Option (Grid 12) := box11134_14_gram13_run0Rows.map Grid.ofRows
private theorem box11134_14_gram13_run0_eq : (box11134_14_gram1_right.bind (run row11134Orientation.signs 1 0x3041)) = box11134_14_gram13_run0 := by decide +kernel

private theorem box11134_14_gram13_run : box11134_14_gram1_right.bind (run row11134Orientation.signs 1 0x3041) = box11134_14_gram13_run0 :=
  box11134_14_gram13_run0_eq

def box11134_14_gram13 : Tree 12 := .close 1 0x3041
private theorem box11134_14_gram13_checked : box11134_14_gram13.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box11134_14_gram13_run (by decide +kernel)

def box11134_14_gram1 : Tree 12 := .split 0 0x0 3 4 (105567968823889) box11134_14_gram2 box11134_14_gram13
private theorem box11134_14_gram1_checked : box11134_14_gram1.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11134_14_gram1_run box11134_14_gram1_left_eq box11134_14_gram1_right_eq box11134_14_gram2_checked box11134_14_gram13_checked

private def box11134_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram0_right.bind (run row11134Orientation.signs 2 0x60834361))).map Grid.toRows)
private def box11134_14_gram14_run0 : Option (Grid 12) := box11134_14_gram14_run0Rows.map Grid.ofRows
private theorem box11134_14_gram14_run0_eq : (box11134_14_gram0_right.bind (run row11134Orientation.signs 2 0x60834361)) = box11134_14_gram14_run0 := by decide +kernel

private theorem box11134_14_gram14_run : box11134_14_gram0_right.bind (run row11134Orientation.signs 2 0x60834361) = box11134_14_gram14_run0 :=
  box11134_14_gram14_run0_eq

private def box11134_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram14_run0 0 0 3 4 (75310177635841) false).map Grid.toRows)
private def box11134_14_gram14_left : Option (Grid 12) := box11134_14_gram14_leftRows.map Grid.ofRows
private theorem box11134_14_gram14_left_eq : splitChild? row11134Orientation.signs box11134_14_gram14_run0 0 0 3 4 (75310177635841) false = box11134_14_gram14_left := by decide +kernel

private def box11134_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram14_run0 0 0 3 4 (75310177635841) true).map Grid.toRows)
private def box11134_14_gram14_right : Option (Grid 12) := box11134_14_gram14_rightRows.map Grid.ofRows
private theorem box11134_14_gram14_right_eq : splitChild? row11134Orientation.signs box11134_14_gram14_run0 0 0 3 4 (75310177635841) true = box11134_14_gram14_right := by decide +kernel

private def box11134_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram14_left.bind (run row11134Orientation.signs 6 0x321021303210213063943264))).map Grid.toRows)
private def box11134_14_gram15_run0 : Option (Grid 12) := box11134_14_gram15_run0Rows.map Grid.ofRows
private theorem box11134_14_gram15_run0_eq : (box11134_14_gram14_left.bind (run row11134Orientation.signs 6 0x321021303210213063943264)) = box11134_14_gram15_run0 := by decide +kernel

private theorem box11134_14_gram15_run : box11134_14_gram14_left.bind (run row11134Orientation.signs 6 0x321021303210213063943264) = box11134_14_gram15_run0 :=
  box11134_14_gram15_run0_eq

private def box11134_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram15_run0 0 0 3 6 (136118348434278) false).map Grid.toRows)
private def box11134_14_gram15_left : Option (Grid 12) := box11134_14_gram15_leftRows.map Grid.ofRows
private theorem box11134_14_gram15_left_eq : splitChild? row11134Orientation.signs box11134_14_gram15_run0 0 0 3 6 (136118348434278) false = box11134_14_gram15_left := by decide +kernel

private def box11134_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram15_run0 0 0 3 6 (136118348434278) true).map Grid.toRows)
private def box11134_14_gram15_right : Option (Grid 12) := box11134_14_gram15_rightRows.map Grid.ofRows
private theorem box11134_14_gram15_right_eq : splitChild? row11134Orientation.signs box11134_14_gram15_run0 0 0 3 6 (136118348434278) true = box11134_14_gram15_right := by decide +kernel

private theorem box11134_14_gram16_run : box11134_14_gram15_left.bind (run row11134Orientation.signs 0 0x0) = box11134_14_gram15_left :=
  run_from_zero row11134Orientation.signs 0 box11134_14_gram15_left

private def box11134_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram15_left 0 0 3 4 (52044269947275) false).map Grid.toRows)
private def box11134_14_gram16_left : Option (Grid 12) := box11134_14_gram16_leftRows.map Grid.ofRows
private theorem box11134_14_gram16_left_eq : splitChild? row11134Orientation.signs box11134_14_gram15_left 0 0 3 4 (52044269947275) false = box11134_14_gram16_left := by decide +kernel

private def box11134_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram15_left 0 0 3 4 (52044269947275) true).map Grid.toRows)
private def box11134_14_gram16_right : Option (Grid 12) := box11134_14_gram16_rightRows.map Grid.ofRows
private theorem box11134_14_gram16_right_eq : splitChild? row11134Orientation.signs box11134_14_gram15_left 0 0 3 4 (52044269947275) true = box11134_14_gram16_right := by decide +kernel

private theorem box11134_14_gram17_run : box11134_14_gram16_left.bind (run row11134Orientation.signs 0 0x0) = box11134_14_gram16_left :=
  run_from_zero row11134Orientation.signs 0 box11134_14_gram16_left

private def box11134_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram16_left 0 0 3 6 (123573823071496) false).map Grid.toRows)
private def box11134_14_gram17_left : Option (Grid 12) := box11134_14_gram17_leftRows.map Grid.ofRows
private theorem box11134_14_gram17_left_eq : splitChild? row11134Orientation.signs box11134_14_gram16_left 0 0 3 6 (123573823071496) false = box11134_14_gram17_left := by decide +kernel

private def box11134_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram16_left 0 0 3 6 (123573823071496) true).map Grid.toRows)
private def box11134_14_gram17_right : Option (Grid 12) := box11134_14_gram17_rightRows.map Grid.ofRows
private theorem box11134_14_gram17_right_eq : splitChild? row11134Orientation.signs box11134_14_gram16_left 0 0 3 6 (123573823071496) true = box11134_14_gram17_right := by decide +kernel

private def box11134_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram17_left.bind (run row11134Orientation.signs 32 0x93b8b39832b47263b2439243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b3422130321093b8b39832b4b243b3422130321093b8b34274322130321032b47263b243b34221303210213032b4b243b39893647063))).map Grid.toRows)
private def box11134_14_gram18_run0 : Option (Grid 12) := box11134_14_gram18_run0Rows.map Grid.ofRows
private theorem box11134_14_gram18_run0_eq : (box11134_14_gram17_left.bind (run row11134Orientation.signs 32 0x93b8b39832b47263b2439243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b3422130321093b8b39832b4b243b3422130321093b8b34274322130321032b47263b243b34221303210213032b4b243b39893647063)) = box11134_14_gram18_run0 := by decide +kernel

private def box11134_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram18_run0.bind (run row11134Orientation.signs 29 0x93b8b39832b47263b2439243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342))).map Grid.toRows)
private def box11134_14_gram18_run32 : Option (Grid 12) := box11134_14_gram18_run32Rows.map Grid.ofRows
private theorem box11134_14_gram18_run32_eq : (box11134_14_gram18_run0.bind (run row11134Orientation.signs 29 0x93b8b39832b47263b2439243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342)) = box11134_14_gram18_run32 := by decide +kernel

private theorem box11134_14_gram18_run : box11134_14_gram17_left.bind (run row11134Orientation.signs 61 0x93b8b39832b47263b2439243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b3422130321093b8b39832b4b243b3422130321093b8b34274322130321032b47263b243b34221303210213032b4b243b39893647063) = box11134_14_gram18_run32 :=
  run_from_eq row11134Orientation.signs 32 29 0x93b8b39832b47263b2439243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b3422130321093b8b39832b4b243b3422130321093b8b34274322130321032b47263b243b34221303210213032b4b243b39893647063 box11134_14_gram18_run0_eq (box11134_14_gram18_run32_eq)

private def box11134_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram18_run32 0 0 3 4 (40411316102992) false).map Grid.toRows)
private def box11134_14_gram18_left : Option (Grid 12) := box11134_14_gram18_leftRows.map Grid.ofRows
private theorem box11134_14_gram18_left_eq : splitChild? row11134Orientation.signs box11134_14_gram18_run32 0 0 3 4 (40411316102992) false = box11134_14_gram18_left := by decide +kernel

private def box11134_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram18_run32 0 0 3 4 (40411316102992) true).map Grid.toRows)
private def box11134_14_gram18_right : Option (Grid 12) := box11134_14_gram18_rightRows.map Grid.ofRows
private theorem box11134_14_gram18_right_eq : splitChild? row11134Orientation.signs box11134_14_gram18_run32 0 0 3 4 (40411316102992) true = box11134_14_gram18_right := by decide +kernel

private def box11134_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram18_left.bind (run row11134Orientation.signs 11 0xb983b342b432321093b8b39893644263b34221303210))).map Grid.toRows)
private def box11134_14_gram19_run0 : Option (Grid 12) := box11134_14_gram19_run0Rows.map Grid.ofRows
private theorem box11134_14_gram19_run0_eq : (box11134_14_gram18_left.bind (run row11134Orientation.signs 11 0xb983b342b432321093b8b39893644263b34221303210)) = box11134_14_gram19_run0 := by decide +kernel

private theorem box11134_14_gram19_run : box11134_14_gram18_left.bind (run row11134Orientation.signs 11 0xb983b342b432321093b8b39893644263b34221303210) = box11134_14_gram19_run0 :=
  box11134_14_gram19_run0_eq

def box11134_14_gram19 : Tree 12 := .close 11 0xb983b342b432321093b8b39893644263b34221303210
private theorem box11134_14_gram19_checked : box11134_14_gram19.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box11134_14_gram19_run (by decide +kernel)

private def box11134_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram18_right.bind (run row11134Orientation.signs 11 0x972090b8976474637063b043904360439072b0424031))).map Grid.toRows)
private def box11134_14_gram20_run0 : Option (Grid 12) := box11134_14_gram20_run0Rows.map Grid.ofRows
private theorem box11134_14_gram20_run0_eq : (box11134_14_gram18_right.bind (run row11134Orientation.signs 11 0x972090b8976474637063b043904360439072b0424031)) = box11134_14_gram20_run0 := by decide +kernel

private theorem box11134_14_gram20_run : box11134_14_gram18_right.bind (run row11134Orientation.signs 11 0x972090b8976474637063b043904360439072b0424031) = box11134_14_gram20_run0 :=
  box11134_14_gram20_run0_eq

def box11134_14_gram20 : Tree 12 := .close 11 0x972090b8976474637063b043904360439072b0424031
private theorem box11134_14_gram20_checked : box11134_14_gram20.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box11134_14_gram20_run (by decide +kernel)

def box11134_14_gram18 : Tree 12 := .split 61 0x93b8b39832b47263b2439243b043b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b3422130321093b8b39832b4b243b3422130321093b8b34274322130321032b47263b243b34221303210213032b4b243b39893647063 3 4 (40411316102992) box11134_14_gram19 box11134_14_gram20
private theorem box11134_14_gram18_checked : box11134_14_gram18.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box11134_14_gram18_run box11134_14_gram18_left_eq box11134_14_gram18_right_eq box11134_14_gram19_checked box11134_14_gram20_checked

private def box11134_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram17_right.bind (run row11134Orientation.signs 32 0x2130321093b86194b1836543914353629162b052b342b1422130321093b84263b6436543b2435362b3425142504221303210213032106543b2439243b14353622130b398936432648163))).map Grid.toRows)
private def box11134_14_gram21_run0 : Option (Grid 12) := box11134_14_gram21_run0Rows.map Grid.ofRows
private theorem box11134_14_gram21_run0_eq : (box11134_14_gram17_right.bind (run row11134Orientation.signs 32 0x2130321093b86194b1836543914353629162b052b342b1422130321093b84263b6436543b2435362b3425142504221303210213032106543b2439243b14353622130b398936432648163)) = box11134_14_gram21_run0 := by decide +kernel

private def box11134_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram21_run0.bind (run row11134Orientation.signs 5 0x2130321093b86194b183))).map Grid.toRows)
private def box11134_14_gram21_run32 : Option (Grid 12) := box11134_14_gram21_run32Rows.map Grid.ofRows
private theorem box11134_14_gram21_run32_eq : (box11134_14_gram21_run0.bind (run row11134Orientation.signs 5 0x2130321093b86194b183)) = box11134_14_gram21_run32 := by decide +kernel

private theorem box11134_14_gram21_run : box11134_14_gram17_right.bind (run row11134Orientation.signs 37 0x2130321093b86194b1836543914353629162b052b342b1422130321093b84263b6436543b2435362b3425142504221303210213032106543b2439243b14353622130b398936432648163) = box11134_14_gram21_run32 :=
  run_from_eq row11134Orientation.signs 32 5 0x2130321093b86194b1836543914353629162b052b342b1422130321093b84263b6436543b2435362b3425142504221303210213032106543b2439243b14353622130b398936432648163 box11134_14_gram21_run0_eq (box11134_14_gram21_run32_eq)

private def box11134_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram21_run32 0 0 3 4 (40411316102992) false).map Grid.toRows)
private def box11134_14_gram21_left : Option (Grid 12) := box11134_14_gram21_leftRows.map Grid.ofRows
private theorem box11134_14_gram21_left_eq : splitChild? row11134Orientation.signs box11134_14_gram21_run32 0 0 3 4 (40411316102992) false = box11134_14_gram21_left := by decide +kernel

private def box11134_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_14_gram21_run32 0 0 3 4 (40411316102992) true).map Grid.toRows)
private def box11134_14_gram21_right : Option (Grid 12) := box11134_14_gram21_rightRows.map Grid.ofRows
private theorem box11134_14_gram21_right_eq : splitChild? row11134Orientation.signs box11134_14_gram21_run32 0 0 3 4 (40411316102992) true = box11134_14_gram21_right := by decide +kernel

private def box11134_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram21_left.bind (run row11134Orientation.signs 32 0xb98080b990b8b0989043b052502121305120321093b8b398b24351b29072b342b1422130321093b8b398b493b183726342637063b243b34260322130321093b8b398b493b2439243b342213093b8b39851b661943264b18342636543b243914390435362b342b1424031b621))).map Grid.toRows)
private def box11134_14_gram22_run0 : Option (Grid 12) := box11134_14_gram22_run0Rows.map Grid.ofRows
private theorem box11134_14_gram22_run0_eq : (box11134_14_gram21_left.bind (run row11134Orientation.signs 32 0xb98080b990b8b0989043b052502121305120321093b8b398b24351b29072b342b1422130321093b8b398b493b183726342637063b243b34260322130321093b8b398b493b2439243b342213093b8b39851b661943264b18342636543b243914390435362b342b1424031b621)) = box11134_14_gram22_run0 := by decide +kernel

private def box11134_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram22_run0.bind (run row11134Orientation.signs 22 0xb98080b990b8b0989043b052502121305120321093b8b398b24351b29072b342b1422130321093b8b398b493))).map Grid.toRows)
private def box11134_14_gram22_run32 : Option (Grid 12) := box11134_14_gram22_run32Rows.map Grid.ofRows
private theorem box11134_14_gram22_run32_eq : (box11134_14_gram22_run0.bind (run row11134Orientation.signs 22 0xb98080b990b8b0989043b052502121305120321093b8b398b24351b29072b342b1422130321093b8b398b493)) = box11134_14_gram22_run32 := by decide +kernel

private theorem box11134_14_gram22_run : box11134_14_gram21_left.bind (run row11134Orientation.signs 54 0xb98080b990b8b0989043b052502121305120321093b8b398b24351b29072b342b1422130321093b8b398b493b183726342637063b243b34260322130321093b8b398b493b2439243b342213093b8b39851b661943264b18342636543b243914390435362b342b1424031b621) = box11134_14_gram22_run32 :=
  run_from_eq row11134Orientation.signs 32 22 0xb98080b990b8b0989043b052502121305120321093b8b398b24351b29072b342b1422130321093b8b398b493b183726342637063b243b34260322130321093b8b398b493b2439243b342213093b8b39851b661943264b18342636543b243914390435362b342b1424031b621 box11134_14_gram22_run0_eq (box11134_14_gram22_run32_eq)

def box11134_14_gram22 : Tree 12 := .close 54 0xb98080b990b8b0989043b052502121305120321093b8b398b24351b29072b342b1422130321093b8b398b493b183726342637063b243b34260322130321093b8b398b493b2439243b342213093b8b39851b661943264b18342636543b243914390435362b342b1424031b621
private theorem box11134_14_gram22_checked : box11134_14_gram22.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box11134_14_gram22_run (by decide +kernel)

private def box11134_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram21_right.bind (run row11134Orientation.signs 7 0xb09890439062b042603232414031))).map Grid.toRows)
private def box11134_14_gram23_run0 : Option (Grid 12) := box11134_14_gram23_run0Rows.map Grid.ofRows
private theorem box11134_14_gram23_run0_eq : (box11134_14_gram21_right.bind (run row11134Orientation.signs 7 0xb09890439062b042603232414031)) = box11134_14_gram23_run0 := by decide +kernel

private theorem box11134_14_gram23_run : box11134_14_gram21_right.bind (run row11134Orientation.signs 7 0xb09890439062b042603232414031) = box11134_14_gram23_run0 :=
  box11134_14_gram23_run0_eq

def box11134_14_gram23 : Tree 12 := .close 7 0xb09890439062b042603232414031
private theorem box11134_14_gram23_checked : box11134_14_gram23.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box11134_14_gram23_run (by decide +kernel)

def box11134_14_gram21 : Tree 12 := .split 37 0x2130321093b86194b1836543914353629162b052b342b1422130321093b84263b6436543b2435362b3425142504221303210213032106543b2439243b14353622130b398936432648163 3 4 (40411316102992) box11134_14_gram22 box11134_14_gram23
private theorem box11134_14_gram21_checked : box11134_14_gram21.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box11134_14_gram21_run box11134_14_gram21_left_eq box11134_14_gram21_right_eq box11134_14_gram22_checked box11134_14_gram23_checked

def box11134_14_gram17 : Tree 12 := .split 0 0x0 3 6 (123573823071496) box11134_14_gram18 box11134_14_gram21
private theorem box11134_14_gram17_checked : box11134_14_gram17.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box11134_14_gram17_run box11134_14_gram17_left_eq box11134_14_gram17_right_eq box11134_14_gram18_checked box11134_14_gram21_checked

private def box11134_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram16_right.bind (run row11134Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11134_14_gram24_run0 : Option (Grid 12) := box11134_14_gram24_run0Rows.map Grid.ofRows
private theorem box11134_14_gram24_run0_eq : (box11134_14_gram16_right.bind (run row11134Orientation.signs 3 0x432032644031)) = box11134_14_gram24_run0 := by decide +kernel

private theorem box11134_14_gram24_run : box11134_14_gram16_right.bind (run row11134Orientation.signs 3 0x432032644031) = box11134_14_gram24_run0 :=
  box11134_14_gram24_run0_eq

def box11134_14_gram24 : Tree 12 := .close 3 0x432032644031
private theorem box11134_14_gram24_checked : box11134_14_gram24.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box11134_14_gram24_run (by decide +kernel)

def box11134_14_gram16 : Tree 12 := .split 0 0x0 3 4 (52044269947275) box11134_14_gram17 box11134_14_gram24
private theorem box11134_14_gram16_checked : box11134_14_gram16.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box11134_14_gram16_run box11134_14_gram16_left_eq box11134_14_gram16_right_eq box11134_14_gram17_checked box11134_14_gram24_checked

private def box11134_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram15_right.bind (run row11134Orientation.signs 32 0xb05454b354a3b48350b24362b3424032b381b241b421842153214321402121305320321082b992b8b398b198b098a39751b650b682b49364326491644263904365b243629062b652b052b1425142504261326032403242b1b24182414031b621b421842143218230613021303210b198b098326491648493b04390625062b052b142b2419241823180316031403143218230613021303210b398b1989364326460838463916381632163b6436031))).map Grid.toRows)
private def box11134_14_gram25_run0 : Option (Grid 12) := box11134_14_gram25_run0Rows.map Grid.ofRows
private theorem box11134_14_gram25_run0_eq : (box11134_14_gram15_right.bind (run row11134Orientation.signs 32 0xb05454b354a3b48350b24362b3424032b381b241b421842153214321402121305320321082b992b8b398b198b098a39751b650b682b49364326491644263904365b243629062b652b052b1425142504261326032403242b1b24182414031b621b421842143218230613021303210b198b098326491648493b04390625062b052b142b2419241823180316031403143218230613021303210b398b1989364326460838463916381632163b6436031)) = box11134_14_gram25_run0 := by decide +kernel

private def box11134_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram25_run0.bind (run row11134Orientation.signs 32 0xb05454b354a3b48350b24362b3424032b381b241b421842153214321402121305320321082b992b8b398b198b098a39751b650b682b49364326491644263904365b243629062b652b052b1425142504261326032403242b1b24182414031b621b421842143218230613021303210))).map Grid.toRows)
private def box11134_14_gram25_run32 : Option (Grid 12) := box11134_14_gram25_run32Rows.map Grid.ofRows
private theorem box11134_14_gram25_run32_eq : (box11134_14_gram25_run0.bind (run row11134Orientation.signs 32 0xb05454b354a3b48350b24362b3424032b381b241b421842153214321402121305320321082b992b8b398b198b098a39751b650b682b49364326491644263904365b243629062b652b052b1425142504261326032403242b1b24182414031b621b421842143218230613021303210)) = box11134_14_gram25_run32 := by decide +kernel

private def box11134_14_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram25_run32.bind (run row11134Orientation.signs 23 0xb05454b354a3b48350b24362b3424032b381b241b421842153214321402121305320321082b992b8b398b198b098))).map Grid.toRows)
private def box11134_14_gram25_run64 : Option (Grid 12) := box11134_14_gram25_run64Rows.map Grid.ofRows
private theorem box11134_14_gram25_run64_eq : (box11134_14_gram25_run32.bind (run row11134Orientation.signs 23 0xb05454b354a3b48350b24362b3424032b381b241b421842153214321402121305320321082b992b8b398b198b098)) = box11134_14_gram25_run64 := by decide +kernel

private theorem box11134_14_gram25_run : box11134_14_gram15_right.bind (run row11134Orientation.signs 87 0xb05454b354a3b48350b24362b3424032b381b241b421842153214321402121305320321082b992b8b398b198b098a39751b650b682b49364326491644263904365b243629062b652b052b1425142504261326032403242b1b24182414031b621b421842143218230613021303210b198b098326491648493b04390625062b052b142b2419241823180316031403143218230613021303210b398b1989364326460838463916381632163b6436031) = box11134_14_gram25_run64 :=
  run_from_eq row11134Orientation.signs 32 55 0xb05454b354a3b48350b24362b3424032b381b241b421842153214321402121305320321082b992b8b398b198b098a39751b650b682b49364326491644263904365b243629062b652b052b1425142504261326032403242b1b24182414031b621b421842143218230613021303210b198b098326491648493b04390625062b052b142b2419241823180316031403143218230613021303210b398b1989364326460838463916381632163b6436031 box11134_14_gram25_run0_eq (run_from_eq row11134Orientation.signs 32 23 0xb05454b354a3b48350b24362b3424032b381b241b421842153214321402121305320321082b992b8b398b198b098a39751b650b682b49364326491644263904365b243629062b652b052b1425142504261326032403242b1b24182414031b621b421842143218230613021303210 box11134_14_gram25_run32_eq (box11134_14_gram25_run64_eq))

def box11134_14_gram25 : Tree 12 := .close 87 0xb05454b354a3b48350b24362b3424032b381b241b421842153214321402121305320321082b992b8b398b198b098a39751b650b682b49364326491644263904365b243629062b652b052b1425142504261326032403242b1b24182414031b621b421842143218230613021303210b198b098326491648493b04390625062b052b142b2419241823180316031403143218230613021303210b398b1989364326460838463916381632163b6436031
private theorem box11134_14_gram25_checked : box11134_14_gram25.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box11134_14_gram25_run (by decide +kernel)

def box11134_14_gram15 : Tree 12 := .split 6 0x321021303210213063943264 3 6 (136118348434278) box11134_14_gram16 box11134_14_gram25
private theorem box11134_14_gram15_checked : box11134_14_gram15.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box11134_14_gram15_run box11134_14_gram15_left_eq box11134_14_gram15_right_eq box11134_14_gram16_checked box11134_14_gram25_checked

private def box11134_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_14_gram14_right.bind (run row11134Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11134_14_gram26_run0 : Option (Grid 12) := box11134_14_gram26_run0Rows.map Grid.ofRows
private theorem box11134_14_gram26_run0_eq : (box11134_14_gram14_right.bind (run row11134Orientation.signs 2 0x31203264)) = box11134_14_gram26_run0 := by decide +kernel

private theorem box11134_14_gram26_run : box11134_14_gram14_right.bind (run row11134Orientation.signs 2 0x31203264) = box11134_14_gram26_run0 :=
  box11134_14_gram26_run0_eq

def box11134_14_gram26 : Tree 12 := .close 2 0x31203264
private theorem box11134_14_gram26_checked : box11134_14_gram26.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box11134_14_gram26_run (by decide +kernel)

def box11134_14_gram14 : Tree 12 := .split 2 0x60834361 3 4 (75310177635841) box11134_14_gram15 box11134_14_gram26
private theorem box11134_14_gram14_checked : box11134_14_gram14.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11134_14_gram14_run box11134_14_gram14_left_eq box11134_14_gram14_right_eq box11134_14_gram15_checked box11134_14_gram26_checked

def box11134_14_gram0 : Tree 12 := .split 2 0xb2547261 3 6 (111029297708715) box11134_14_gram1 box11134_14_gram14
private theorem box11134_14_gram0_checked : box11134_14_gram0.checkToFrom row11134Orientation.signs (fun _ => false) box11134_14_start = true :=
  Tree.checkToFrom_split_eq box11134_14_gram0_run box11134_14_gram0_left_eq box11134_14_gram0_right_eq box11134_14_gram1_checked box11134_14_gram14_checked

def box11134_14 : CoherenceTree 12 := .box box11134_14_gram0

theorem box11134_14_checked : box11134_14.withAngles row11134Pattern row11134Orientation.signs row11134Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11134Pattern) (s := row11134Orientation.signs) (cuts := row11134Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11134_14_gram0)
    box11134_14_start_eq box11134_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
