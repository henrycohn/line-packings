module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11134 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11134_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11134Pattern row11134Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11134_15_start : Option (Grid 12) := box11134_15_startRows.map Grid.ofRows
private theorem box11134_15_start_eq : (some (angleStart row11134Pattern row11134Cuts (209329421742506, 209698857649439))) = box11134_15_start := by decide +kernel

private theorem box11134_15_gram0_run : box11134_15_start.bind (run row11134Orientation.signs 0 0x0) = box11134_15_start :=
  run_from_zero row11134Orientation.signs 0 box11134_15_start

private def box11134_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_start 0 0 3 6 (110652728431429) false).map Grid.toRows)
private def box11134_15_gram0_left : Option (Grid 12) := box11134_15_gram0_leftRows.map Grid.ofRows
private theorem box11134_15_gram0_left_eq : splitChild? row11134Orientation.signs box11134_15_start 0 0 3 6 (110652728431429) false = box11134_15_gram0_left := by decide +kernel

private def box11134_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_start 0 0 3 6 (110652728431429) true).map Grid.toRows)
private def box11134_15_gram0_right : Option (Grid 12) := box11134_15_gram0_rightRows.map Grid.ofRows
private theorem box11134_15_gram0_right_eq : splitChild? row11134Orientation.signs box11134_15_start 0 0 3 6 (110652728431429) true = box11134_15_gram0_right := by decide +kernel

private theorem box11134_15_gram1_run : box11134_15_gram0_left.bind (run row11134Orientation.signs 0 0x0) = box11134_15_gram0_left :=
  run_from_zero row11134Orientation.signs 0 box11134_15_gram0_left

private def box11134_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram0_left 0 0 3 4 (105118430348348) false).map Grid.toRows)
private def box11134_15_gram1_left : Option (Grid 12) := box11134_15_gram1_leftRows.map Grid.ofRows
private theorem box11134_15_gram1_left_eq : splitChild? row11134Orientation.signs box11134_15_gram0_left 0 0 3 4 (105118430348348) false = box11134_15_gram1_left := by decide +kernel

private def box11134_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram0_left 0 0 3 4 (105118430348348) true).map Grid.toRows)
private def box11134_15_gram1_right : Option (Grid 12) := box11134_15_gram1_rightRows.map Grid.ofRows
private theorem box11134_15_gram1_right_eq : splitChild? row11134Orientation.signs box11134_15_gram0_left 0 0 3 4 (105118430348348) true = box11134_15_gram1_right := by decide +kernel

private def box11134_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram1_left.bind (run row11134Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11134_15_gram2_run0 : Option (Grid 12) := box11134_15_gram2_run0Rows.map Grid.ofRows
private theorem box11134_15_gram2_run0_eq : (box11134_15_gram1_left.bind (run row11134Orientation.signs 1 0x3210)) = box11134_15_gram2_run0 := by decide +kernel

private theorem box11134_15_gram2_run : box11134_15_gram1_left.bind (run row11134Orientation.signs 1 0x3210) = box11134_15_gram2_run0 :=
  box11134_15_gram2_run0_eq

private def box11134_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram2_run0 0 0 3 6 (70264550192515) false).map Grid.toRows)
private def box11134_15_gram2_left : Option (Grid 12) := box11134_15_gram2_leftRows.map Grid.ofRows
private theorem box11134_15_gram2_left_eq : splitChild? row11134Orientation.signs box11134_15_gram2_run0 0 0 3 6 (70264550192515) false = box11134_15_gram2_left := by decide +kernel

private def box11134_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram2_run0 0 0 3 6 (70264550192515) true).map Grid.toRows)
private def box11134_15_gram2_right : Option (Grid 12) := box11134_15_gram2_rightRows.map Grid.ofRows
private theorem box11134_15_gram2_right_eq : splitChild? row11134Orientation.signs box11134_15_gram2_run0 0 0 3 6 (70264550192515) true = box11134_15_gram2_right := by decide +kernel

private def box11134_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram2_left.bind (run row11134Orientation.signs 3 0x93b8b39893b8))).map Grid.toRows)
private def box11134_15_gram3_run0 : Option (Grid 12) := box11134_15_gram3_run0Rows.map Grid.ofRows
private theorem box11134_15_gram3_run0_eq : (box11134_15_gram2_left.bind (run row11134Orientation.signs 3 0x93b8b39893b8)) = box11134_15_gram3_run0 := by decide +kernel

private theorem box11134_15_gram3_run : box11134_15_gram2_left.bind (run row11134Orientation.signs 3 0x93b8b39893b8) = box11134_15_gram3_run0 :=
  box11134_15_gram3_run0_eq

private def box11134_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram3_run0 0 0 3 4 (67497401150975) false).map Grid.toRows)
private def box11134_15_gram3_left : Option (Grid 12) := box11134_15_gram3_leftRows.map Grid.ofRows
private theorem box11134_15_gram3_left_eq : splitChild? row11134Orientation.signs box11134_15_gram3_run0 0 0 3 4 (67497401150975) false = box11134_15_gram3_left := by decide +kernel

private def box11134_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram3_run0 0 0 3 4 (67497401150975) true).map Grid.toRows)
private def box11134_15_gram3_right : Option (Grid 12) := box11134_15_gram3_rightRows.map Grid.ofRows
private theorem box11134_15_gram3_right_eq : splitChild? row11134Orientation.signs box11134_15_gram3_run0 0 0 3 4 (67497401150975) true = box11134_15_gram3_right := by decide +kernel

private def box11134_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram3_left.bind (run row11134Orientation.signs 4 0x946393b8b3989364))).map Grid.toRows)
private def box11134_15_gram4_run0 : Option (Grid 12) := box11134_15_gram4_run0Rows.map Grid.ofRows
private theorem box11134_15_gram4_run0_eq : (box11134_15_gram3_left.bind (run row11134Orientation.signs 4 0x946393b8b3989364)) = box11134_15_gram4_run0 := by decide +kernel

private theorem box11134_15_gram4_run : box11134_15_gram3_left.bind (run row11134Orientation.signs 4 0x946393b8b3989364) = box11134_15_gram4_run0 :=
  box11134_15_gram4_run0_eq

def box11134_15_gram4 : Tree 12 := .close 4 0x946393b8b3989364
private theorem box11134_15_gram4_checked : box11134_15_gram4.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box11134_15_gram4_run (by decide +kernel)

private def box11134_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram3_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031))).map Grid.toRows)
private def box11134_15_gram5_run0 : Option (Grid 12) := box11134_15_gram5_run0Rows.map Grid.ofRows
private theorem box11134_15_gram5_run0_eq : (box11134_15_gram3_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031)) = box11134_15_gram5_run0 := by decide +kernel

private theorem box11134_15_gram5_run : box11134_15_gram3_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031) = box11134_15_gram5_run0 :=
  box11134_15_gram5_run0_eq

def box11134_15_gram5 : Tree 12 := .close 5 0xb4323240b39893644031
private theorem box11134_15_gram5_checked : box11134_15_gram5.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box11134_15_gram5_run (by decide +kernel)

def box11134_15_gram3 : Tree 12 := .split 3 0x93b8b39893b8 3 4 (67497401150975) box11134_15_gram4 box11134_15_gram5
private theorem box11134_15_gram3_checked : box11134_15_gram3.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box11134_15_gram3_run box11134_15_gram3_left_eq box11134_15_gram3_right_eq box11134_15_gram4_checked box11134_15_gram5_checked

private theorem box11134_15_gram6_run : box11134_15_gram2_right.bind (run row11134Orientation.signs 0 0x0) = box11134_15_gram2_right :=
  run_from_zero row11134Orientation.signs 0 box11134_15_gram2_right

private def box11134_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram2_right 0 0 3 4 (67497401150975) false).map Grid.toRows)
private def box11134_15_gram6_left : Option (Grid 12) := box11134_15_gram6_leftRows.map Grid.ofRows
private theorem box11134_15_gram6_left_eq : splitChild? row11134Orientation.signs box11134_15_gram2_right 0 0 3 4 (67497401150975) false = box11134_15_gram6_left := by decide +kernel

private def box11134_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram2_right 0 0 3 4 (67497401150975) true).map Grid.toRows)
private def box11134_15_gram6_right : Option (Grid 12) := box11134_15_gram6_rightRows.map Grid.ofRows
private theorem box11134_15_gram6_right_eq : splitChild? row11134Orientation.signs box11134_15_gram2_right 0 0 3 4 (67497401150975) true = box11134_15_gram6_right := by decide +kernel

private theorem box11134_15_gram7_run : box11134_15_gram6_left.bind (run row11134Orientation.signs 0 0x0) = box11134_15_gram6_left :=
  run_from_zero row11134Orientation.signs 0 box11134_15_gram6_left

private def box11134_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram6_left 0 0 3 6 (90458639311972) false).map Grid.toRows)
private def box11134_15_gram7_left : Option (Grid 12) := box11134_15_gram7_leftRows.map Grid.ofRows
private theorem box11134_15_gram7_left_eq : splitChild? row11134Orientation.signs box11134_15_gram6_left 0 0 3 6 (90458639311972) false = box11134_15_gram7_left := by decide +kernel

private def box11134_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram6_left 0 0 3 6 (90458639311972) true).map Grid.toRows)
private def box11134_15_gram7_right : Option (Grid 12) := box11134_15_gram7_rightRows.map Grid.ofRows
private theorem box11134_15_gram7_right_eq : splitChild? row11134Orientation.signs box11134_15_gram6_left 0 0 3 6 (90458639311972) true = box11134_15_gram7_right := by decide +kernel

private def box11134_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram7_left.bind (run row11134Orientation.signs 11 0xb43232612130321032b42130b39832b493b8b3989364))).map Grid.toRows)
private def box11134_15_gram8_run0 : Option (Grid 12) := box11134_15_gram8_run0Rows.map Grid.ofRows
private theorem box11134_15_gram8_run0_eq : (box11134_15_gram7_left.bind (run row11134Orientation.signs 11 0xb43232612130321032b42130b39832b493b8b3989364)) = box11134_15_gram8_run0 := by decide +kernel

private theorem box11134_15_gram8_run : box11134_15_gram7_left.bind (run row11134Orientation.signs 11 0xb43232612130321032b42130b39832b493b8b3989364) = box11134_15_gram8_run0 :=
  box11134_15_gram8_run0_eq

def box11134_15_gram8 : Tree 12 := .close 11 0xb43232612130321032b42130b39832b493b8b3989364
private theorem box11134_15_gram8_checked : box11134_15_gram8.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box11134_15_gram8_run (by decide +kernel)

private theorem box11134_15_gram9_run : box11134_15_gram7_right.bind (run row11134Orientation.signs 0 0x0) = box11134_15_gram7_right :=
  run_from_zero row11134Orientation.signs 0 box11134_15_gram7_right

private def box11134_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram7_right 0 0 3 4 (48686886552288) false).map Grid.toRows)
private def box11134_15_gram9_left : Option (Grid 12) := box11134_15_gram9_leftRows.map Grid.ofRows
private theorem box11134_15_gram9_left_eq : splitChild? row11134Orientation.signs box11134_15_gram7_right 0 0 3 4 (48686886552288) false = box11134_15_gram9_left := by decide +kernel

private def box11134_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram7_right 0 0 3 4 (48686886552288) true).map Grid.toRows)
private def box11134_15_gram9_right : Option (Grid 12) := box11134_15_gram9_rightRows.map Grid.ofRows
private theorem box11134_15_gram9_right_eq : splitChild? row11134Orientation.signs box11134_15_gram7_right 0 0 3 4 (48686886552288) true = box11134_15_gram9_right := by decide +kernel

private def box11134_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram9_left.bind (run row11134Orientation.signs 11 0xb983b342b43232102130321032b4b2432140b3989364))).map Grid.toRows)
private def box11134_15_gram10_run0 : Option (Grid 12) := box11134_15_gram10_run0Rows.map Grid.ofRows
private theorem box11134_15_gram10_run0_eq : (box11134_15_gram9_left.bind (run row11134Orientation.signs 11 0xb983b342b43232102130321032b4b2432140b3989364)) = box11134_15_gram10_run0 := by decide +kernel

private theorem box11134_15_gram10_run : box11134_15_gram9_left.bind (run row11134Orientation.signs 11 0xb983b342b43232102130321032b4b2432140b3989364) = box11134_15_gram10_run0 :=
  box11134_15_gram10_run0_eq

def box11134_15_gram10 : Tree 12 := .close 11 0xb983b342b43232102130321032b4b2432140b3989364
private theorem box11134_15_gram10_checked : box11134_15_gram10.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box11134_15_gram10_run (by decide +kernel)

private def box11134_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram9_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031))).map Grid.toRows)
private def box11134_15_gram11_run0 : Option (Grid 12) := box11134_15_gram11_run0Rows.map Grid.ofRows
private theorem box11134_15_gram11_run0_eq : (box11134_15_gram9_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031)) = box11134_15_gram11_run0 := by decide +kernel

private theorem box11134_15_gram11_run : box11134_15_gram9_right.bind (run row11134Orientation.signs 5 0xb4323240b39893644031) = box11134_15_gram11_run0 :=
  box11134_15_gram11_run0_eq

def box11134_15_gram11 : Tree 12 := .close 5 0xb4323240b39893644031
private theorem box11134_15_gram11_checked : box11134_15_gram11.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box11134_15_gram11_run (by decide +kernel)

def box11134_15_gram9 : Tree 12 := .split 0 0x0 3 4 (48686886552288) box11134_15_gram10 box11134_15_gram11
private theorem box11134_15_gram9_checked : box11134_15_gram9.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box11134_15_gram9_run box11134_15_gram9_left_eq box11134_15_gram9_right_eq box11134_15_gram10_checked box11134_15_gram11_checked

def box11134_15_gram7 : Tree 12 := .split 0 0x0 3 6 (90458639311972) box11134_15_gram8 box11134_15_gram9
private theorem box11134_15_gram7_checked : box11134_15_gram7.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box11134_15_gram7_run box11134_15_gram7_left_eq box11134_15_gram7_right_eq box11134_15_gram8_checked box11134_15_gram9_checked

private def box11134_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram6_right.bind (run row11134Orientation.signs 20 0x80b990b8b098b04390439062b042604293b892644263b2439243b043b34260323240b39893644031))).map Grid.toRows)
private def box11134_15_gram12_run0 : Option (Grid 12) := box11134_15_gram12_run0Rows.map Grid.ofRows
private theorem box11134_15_gram12_run0_eq : (box11134_15_gram6_right.bind (run row11134Orientation.signs 20 0x80b990b8b098b04390439062b042604293b892644263b2439243b043b34260323240b39893644031)) = box11134_15_gram12_run0 := by decide +kernel

private theorem box11134_15_gram12_run : box11134_15_gram6_right.bind (run row11134Orientation.signs 20 0x80b990b8b098b04390439062b042604293b892644263b2439243b043b34260323240b39893644031) = box11134_15_gram12_run0 :=
  box11134_15_gram12_run0_eq

def box11134_15_gram12 : Tree 12 := .close 20 0x80b990b8b098b04390439062b042604293b892644263b2439243b043b34260323240b39893644031
private theorem box11134_15_gram12_checked : box11134_15_gram12.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box11134_15_gram12_run (by decide +kernel)

def box11134_15_gram6 : Tree 12 := .split 0 0x0 3 4 (67497401150975) box11134_15_gram7 box11134_15_gram12
private theorem box11134_15_gram6_checked : box11134_15_gram6.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11134_15_gram6_run box11134_15_gram6_left_eq box11134_15_gram6_right_eq box11134_15_gram7_checked box11134_15_gram12_checked

def box11134_15_gram2 : Tree 12 := .split 1 0x3210 3 6 (70264550192515) box11134_15_gram3 box11134_15_gram6
private theorem box11134_15_gram2_checked : box11134_15_gram2.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11134_15_gram2_run box11134_15_gram2_left_eq box11134_15_gram2_right_eq box11134_15_gram3_checked box11134_15_gram6_checked

private def box11134_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram1_right.bind (run row11134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11134_15_gram13_run0 : Option (Grid 12) := box11134_15_gram13_run0Rows.map Grid.ofRows
private theorem box11134_15_gram13_run0_eq : (box11134_15_gram1_right.bind (run row11134Orientation.signs 1 0x3041)) = box11134_15_gram13_run0 := by decide +kernel

private theorem box11134_15_gram13_run : box11134_15_gram1_right.bind (run row11134Orientation.signs 1 0x3041) = box11134_15_gram13_run0 :=
  box11134_15_gram13_run0_eq

def box11134_15_gram13 : Tree 12 := .close 1 0x3041
private theorem box11134_15_gram13_checked : box11134_15_gram13.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box11134_15_gram13_run (by decide +kernel)

def box11134_15_gram1 : Tree 12 := .split 0 0x0 3 4 (105118430348348) box11134_15_gram2 box11134_15_gram13
private theorem box11134_15_gram1_checked : box11134_15_gram1.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11134_15_gram1_run box11134_15_gram1_left_eq box11134_15_gram1_right_eq box11134_15_gram2_checked box11134_15_gram13_checked

private def box11134_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram0_right.bind (run row11134Orientation.signs 5 0x32102130321021303261))).map Grid.toRows)
private def box11134_15_gram14_run0 : Option (Grid 12) := box11134_15_gram14_run0Rows.map Grid.ofRows
private theorem box11134_15_gram14_run0_eq : (box11134_15_gram0_right.bind (run row11134Orientation.signs 5 0x32102130321021303261)) = box11134_15_gram14_run0 := by decide +kernel

private theorem box11134_15_gram14_run : box11134_15_gram0_right.bind (run row11134Orientation.signs 5 0x32102130321021303261) = box11134_15_gram14_run0 :=
  box11134_15_gram14_run0_eq

private def box11134_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram14_run0 0 0 3 4 (75164972825643) false).map Grid.toRows)
private def box11134_15_gram14_left : Option (Grid 12) := box11134_15_gram14_leftRows.map Grid.ofRows
private theorem box11134_15_gram14_left_eq : splitChild? row11134Orientation.signs box11134_15_gram14_run0 0 0 3 4 (75164972825643) false = box11134_15_gram14_left := by decide +kernel

private def box11134_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram14_run0 0 0 3 4 (75164972825643) true).map Grid.toRows)
private def box11134_15_gram14_right : Option (Grid 12) := box11134_15_gram14_rightRows.map Grid.ofRows
private theorem box11134_15_gram14_right_eq : splitChild? row11134Orientation.signs box11134_15_gram14_run0 0 0 3 4 (75164972825643) true = box11134_15_gram14_right := by decide +kernel

private def box11134_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram14_left.bind (run row11134Orientation.signs 1 0x6394))).map Grid.toRows)
private def box11134_15_gram15_run0 : Option (Grid 12) := box11134_15_gram15_run0Rows.map Grid.ofRows
private theorem box11134_15_gram15_run0_eq : (box11134_15_gram14_left.bind (run row11134Orientation.signs 1 0x6394)) = box11134_15_gram15_run0 := by decide +kernel

private theorem box11134_15_gram15_run : box11134_15_gram14_left.bind (run row11134Orientation.signs 1 0x6394) = box11134_15_gram15_run0 :=
  box11134_15_gram15_run0_eq

private def box11134_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram15_run0 0 0 3 6 (135034073800798) false).map Grid.toRows)
private def box11134_15_gram15_left : Option (Grid 12) := box11134_15_gram15_leftRows.map Grid.ofRows
private theorem box11134_15_gram15_left_eq : splitChild? row11134Orientation.signs box11134_15_gram15_run0 0 0 3 6 (135034073800798) false = box11134_15_gram15_left := by decide +kernel

private def box11134_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram15_run0 0 0 3 6 (135034073800798) true).map Grid.toRows)
private def box11134_15_gram15_right : Option (Grid 12) := box11134_15_gram15_rightRows.map Grid.ofRows
private theorem box11134_15_gram15_right_eq : splitChild? row11134Orientation.signs box11134_15_gram15_run0 0 0 3 6 (135034073800798) true = box11134_15_gram15_right := by decide +kernel

private theorem box11134_15_gram16_run : box11134_15_gram15_left.bind (run row11134Orientation.signs 0 0x0) = box11134_15_gram15_left :=
  run_from_zero row11134Orientation.signs 0 box11134_15_gram15_left

private def box11134_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram15_left 0 0 3 4 (52520672389622) false).map Grid.toRows)
private def box11134_15_gram16_left : Option (Grid 12) := box11134_15_gram16_leftRows.map Grid.ofRows
private theorem box11134_15_gram16_left_eq : splitChild? row11134Orientation.signs box11134_15_gram15_left 0 0 3 4 (52520672389622) false = box11134_15_gram16_left := by decide +kernel

private def box11134_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram15_left 0 0 3 4 (52520672389622) true).map Grid.toRows)
private def box11134_15_gram16_right : Option (Grid 12) := box11134_15_gram16_rightRows.map Grid.ofRows
private theorem box11134_15_gram16_right_eq : splitChild? row11134Orientation.signs box11134_15_gram15_left 0 0 3 4 (52520672389622) true = box11134_15_gram16_right := by decide +kernel

private def box11134_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram16_left.bind (run row11134Orientation.signs 2 0x50424031))).map Grid.toRows)
private def box11134_15_gram17_run0 : Option (Grid 12) := box11134_15_gram17_run0Rows.map Grid.ofRows
private theorem box11134_15_gram17_run0_eq : (box11134_15_gram16_left.bind (run row11134Orientation.signs 2 0x50424031)) = box11134_15_gram17_run0 := by decide +kernel

private theorem box11134_15_gram17_run : box11134_15_gram16_left.bind (run row11134Orientation.signs 2 0x50424031) = box11134_15_gram17_run0 :=
  box11134_15_gram17_run0_eq

private def box11134_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram17_run0 0 0 3 6 (122843401116113) false).map Grid.toRows)
private def box11134_15_gram17_left : Option (Grid 12) := box11134_15_gram17_leftRows.map Grid.ofRows
private theorem box11134_15_gram17_left_eq : splitChild? row11134Orientation.signs box11134_15_gram17_run0 0 0 3 6 (122843401116113) false = box11134_15_gram17_left := by decide +kernel

private def box11134_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram17_run0 0 0 3 6 (122843401116113) true).map Grid.toRows)
private def box11134_15_gram17_right : Option (Grid 12) := box11134_15_gram17_rightRows.map Grid.ofRows
private theorem box11134_15_gram17_right_eq : splitChild? row11134Orientation.signs box11134_15_gram17_run0 0 0 3 6 (122843401116113) true = box11134_15_gram17_right := by decide +kernel

private def box11134_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram17_left.bind (run row11134Orientation.signs 8 0xb052b2433210213032b4b243b3989364))).map Grid.toRows)
private def box11134_15_gram18_run0 : Option (Grid 12) := box11134_15_gram18_run0Rows.map Grid.ofRows
private theorem box11134_15_gram18_run0_eq : (box11134_15_gram17_left.bind (run row11134Orientation.signs 8 0xb052b2433210213032b4b243b3989364)) = box11134_15_gram18_run0 := by decide +kernel

private theorem box11134_15_gram18_run : box11134_15_gram17_left.bind (run row11134Orientation.signs 8 0xb052b2433210213032b4b243b3989364) = box11134_15_gram18_run0 :=
  box11134_15_gram18_run0_eq

private def box11134_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram18_run0 0 0 3 4 (41198522171612) false).map Grid.toRows)
private def box11134_15_gram18_left : Option (Grid 12) := box11134_15_gram18_leftRows.map Grid.ofRows
private theorem box11134_15_gram18_left_eq : splitChild? row11134Orientation.signs box11134_15_gram18_run0 0 0 3 4 (41198522171612) false = box11134_15_gram18_left := by decide +kernel

private def box11134_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram18_run0 0 0 3 4 (41198522171612) true).map Grid.toRows)
private def box11134_15_gram18_right : Option (Grid 12) := box11134_15_gram18_rightRows.map Grid.ofRows
private theorem box11134_15_gram18_right_eq : splitChild? row11134Orientation.signs box11134_15_gram18_run0 0 0 3 4 (41198522171612) true = box11134_15_gram18_right := by decide +kernel

private def box11134_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram18_left.bind (run row11134Orientation.signs 6 0x312032b4b493b243b3989364))).map Grid.toRows)
private def box11134_15_gram19_run0 : Option (Grid 12) := box11134_15_gram19_run0Rows.map Grid.ofRows
private theorem box11134_15_gram19_run0_eq : (box11134_15_gram18_left.bind (run row11134Orientation.signs 6 0x312032b4b493b243b3989364)) = box11134_15_gram19_run0 := by decide +kernel

private theorem box11134_15_gram19_run : box11134_15_gram18_left.bind (run row11134Orientation.signs 6 0x312032b4b493b243b3989364) = box11134_15_gram19_run0 :=
  box11134_15_gram19_run0_eq

def box11134_15_gram19 : Tree 12 := .close 6 0x312032b4b493b243b3989364
private theorem box11134_15_gram19_checked : box11134_15_gram19.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box11134_15_gram19_run (by decide +kernel)

private def box11134_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram18_right.bind (run row11134Orientation.signs 5 0xb430b3989364b0424031))).map Grid.toRows)
private def box11134_15_gram20_run0 : Option (Grid 12) := box11134_15_gram20_run0Rows.map Grid.ofRows
private theorem box11134_15_gram20_run0_eq : (box11134_15_gram18_right.bind (run row11134Orientation.signs 5 0xb430b3989364b0424031)) = box11134_15_gram20_run0 := by decide +kernel

private theorem box11134_15_gram20_run : box11134_15_gram18_right.bind (run row11134Orientation.signs 5 0xb430b3989364b0424031) = box11134_15_gram20_run0 :=
  box11134_15_gram20_run0_eq

def box11134_15_gram20 : Tree 12 := .close 5 0xb430b3989364b0424031
private theorem box11134_15_gram20_checked : box11134_15_gram20.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box11134_15_gram20_run (by decide +kernel)

def box11134_15_gram18 : Tree 12 := .split 8 0xb052b2433210213032b4b243b3989364 3 4 (41198522171612) box11134_15_gram19 box11134_15_gram20
private theorem box11134_15_gram18_checked : box11134_15_gram18.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box11134_15_gram18_run box11134_15_gram18_left_eq box11134_15_gram18_right_eq box11134_15_gram19_checked box11134_15_gram20_checked

private def box11134_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram17_right.bind (run row11134Orientation.signs 12 0x2130b2439243b0523210b2432130b3989364326472638163))).map Grid.toRows)
private def box11134_15_gram21_run0 : Option (Grid 12) := box11134_15_gram21_run0Rows.map Grid.ofRows
private theorem box11134_15_gram21_run0_eq : (box11134_15_gram17_right.bind (run row11134Orientation.signs 12 0x2130b2439243b0523210b2432130b3989364326472638163)) = box11134_15_gram21_run0 := by decide +kernel

private theorem box11134_15_gram21_run : box11134_15_gram17_right.bind (run row11134Orientation.signs 12 0x2130b2439243b0523210b2432130b3989364326472638163) = box11134_15_gram21_run0 :=
  box11134_15_gram21_run0_eq

private def box11134_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram21_run0 0 0 3 4 (41198522171612) false).map Grid.toRows)
private def box11134_15_gram21_left : Option (Grid 12) := box11134_15_gram21_leftRows.map Grid.ofRows
private theorem box11134_15_gram21_left_eq : splitChild? row11134Orientation.signs box11134_15_gram21_run0 0 0 3 4 (41198522171612) false = box11134_15_gram21_left := by decide +kernel

private def box11134_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram21_run0 0 0 3 4 (41198522171612) true).map Grid.toRows)
private def box11134_15_gram21_right : Option (Grid 12) := box11134_15_gram21_rightRows.map Grid.ofRows
private theorem box11134_15_gram21_right_eq : splitChild? row11134Orientation.signs box11134_15_gram21_run0 0 0 3 4 (41198522171612) true = box11134_15_gram21_right := by decide +kernel

private def box11134_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram21_left.bind (run row11134Orientation.signs 32 0xb398b09861949062b052904360829162532082b9b493b183b24392439143321093b8b3989072b3425042603282312130321082b993b8b398b4937263b243b342213093b8b3986194b4934263b2439143b342321093b8b398b493b243b3422130321093b8b398b4934263b3422130321093b84263b243b342213032102130b398936432644263b643b2436043b34274324031))).map Grid.toRows)
private def box11134_15_gram22_run0 : Option (Grid 12) := box11134_15_gram22_run0Rows.map Grid.ofRows
private theorem box11134_15_gram22_run0_eq : (box11134_15_gram21_left.bind (run row11134Orientation.signs 32 0xb398b09861949062b052904360829162532082b9b493b183b24392439143321093b8b3989072b3425042603282312130321082b993b8b398b4937263b243b342213093b8b3986194b4934263b2439143b342321093b8b398b493b243b3422130321093b8b398b4934263b3422130321093b84263b243b342213032102130b398936432644263b643b2436043b34274324031)) = box11134_15_gram22_run0 := by decide +kernel

private def box11134_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram22_run0.bind (run row11134Orientation.signs 32 0xb398b09861949062b052904360829162532082b9b493b183b24392439143321093b8b3989072b3425042603282312130321082b993b8b398b4937263b243b342213093b8b3986194b4934263b2439143b342))).map Grid.toRows)
private def box11134_15_gram22_run32 : Option (Grid 12) := box11134_15_gram22_run32Rows.map Grid.ofRows
private theorem box11134_15_gram22_run32_eq : (box11134_15_gram22_run0.bind (run row11134Orientation.signs 32 0xb398b09861949062b052904360829162532082b9b493b183b24392439143321093b8b3989072b3425042603282312130321082b993b8b398b4937263b243b342213093b8b3986194b4934263b2439143b342)) = box11134_15_gram22_run32 := by decide +kernel

private def box11134_15_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram22_run32.bind (run row11134Orientation.signs 9 0xb398b09861949062b0529043608291625320))).map Grid.toRows)
private def box11134_15_gram22_run64 : Option (Grid 12) := box11134_15_gram22_run64Rows.map Grid.ofRows
private theorem box11134_15_gram22_run64_eq : (box11134_15_gram22_run32.bind (run row11134Orientation.signs 9 0xb398b09861949062b0529043608291625320)) = box11134_15_gram22_run64 := by decide +kernel

private theorem box11134_15_gram22_run : box11134_15_gram21_left.bind (run row11134Orientation.signs 73 0xb398b09861949062b052904360829162532082b9b493b183b24392439143321093b8b3989072b3425042603282312130321082b993b8b398b4937263b243b342213093b8b3986194b4934263b2439143b342321093b8b398b493b243b3422130321093b8b398b4934263b3422130321093b84263b243b342213032102130b398936432644263b643b2436043b34274324031) = box11134_15_gram22_run64 :=
  run_from_eq row11134Orientation.signs 32 41 0xb398b09861949062b052904360829162532082b9b493b183b24392439143321093b8b3989072b3425042603282312130321082b993b8b398b4937263b243b342213093b8b3986194b4934263b2439143b342321093b8b398b493b243b3422130321093b8b398b4934263b3422130321093b84263b243b342213032102130b398936432644263b643b2436043b34274324031 box11134_15_gram22_run0_eq (run_from_eq row11134Orientation.signs 32 9 0xb398b09861949062b052904360829162532082b9b493b183b24392439143321093b8b3989072b3425042603282312130321082b993b8b398b4937263b243b342213093b8b3986194b4934263b2439143b342 box11134_15_gram22_run32_eq (box11134_15_gram22_run64_eq))

private def box11134_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram22_run64 0 0 3 6 (128938737458455) false).map Grid.toRows)
private def box11134_15_gram22_left : Option (Grid 12) := box11134_15_gram22_leftRows.map Grid.ofRows
private theorem box11134_15_gram22_left_eq : splitChild? row11134Orientation.signs box11134_15_gram22_run64 0 0 3 6 (128938737458455) false = box11134_15_gram22_left := by decide +kernel

private def box11134_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_15_gram22_run64 0 0 3 6 (128938737458455) true).map Grid.toRows)
private def box11134_15_gram22_right : Option (Grid 12) := box11134_15_gram22_rightRows.map Grid.ofRows
private theorem box11134_15_gram22_right_eq : splitChild? row11134Orientation.signs box11134_15_gram22_run64 0 0 3 6 (128938737458455) true = box11134_15_gram22_right := by decide +kernel

private def box11134_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram22_left.bind (run row11134Orientation.signs 15 0xb2a5ba64b693a693b493a643b243b342b43293b8b398a397976493647463))).map Grid.toRows)
private def box11134_15_gram23_run0 : Option (Grid 12) := box11134_15_gram23_run0Rows.map Grid.ofRows
private theorem box11134_15_gram23_run0_eq : (box11134_15_gram22_left.bind (run row11134Orientation.signs 15 0xb2a5ba64b693a693b493a643b243b342b43293b8b398a397976493647463)) = box11134_15_gram23_run0 := by decide +kernel

private theorem box11134_15_gram23_run : box11134_15_gram22_left.bind (run row11134Orientation.signs 15 0xb2a5ba64b693a693b493a643b243b342b43293b8b398a397976493647463) = box11134_15_gram23_run0 :=
  box11134_15_gram23_run0_eq

def box11134_15_gram23 : Tree 12 := .close 15 0xb2a5ba64b693a693b493a643b243b342b43293b8b398a397976493647463
private theorem box11134_15_gram23_checked : box11134_15_gram23.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box11134_15_gram23_run (by decide +kernel)

private def box11134_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram22_right.bind (run row11134Orientation.signs 29 0x40b8b493807370636082b052b3428231842140218270213082b9b39850b6936492643264708360838763846372634263816370636543b243b621))).map Grid.toRows)
private def box11134_15_gram24_run0 : Option (Grid 12) := box11134_15_gram24_run0Rows.map Grid.ofRows
private theorem box11134_15_gram24_run0_eq : (box11134_15_gram22_right.bind (run row11134Orientation.signs 29 0x40b8b493807370636082b052b3428231842140218270213082b9b39850b6936492643264708360838763846372634263816370636543b243b621)) = box11134_15_gram24_run0 := by decide +kernel

private theorem box11134_15_gram24_run : box11134_15_gram22_right.bind (run row11134Orientation.signs 29 0x40b8b493807370636082b052b3428231842140218270213082b9b39850b6936492643264708360838763846372634263816370636543b243b621) = box11134_15_gram24_run0 :=
  box11134_15_gram24_run0_eq

def box11134_15_gram24 : Tree 12 := .close 29 0x40b8b493807370636082b052b3428231842140218270213082b9b39850b6936492643264708360838763846372634263816370636543b243b621
private theorem box11134_15_gram24_checked : box11134_15_gram24.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box11134_15_gram24_run (by decide +kernel)

def box11134_15_gram22 : Tree 12 := .split 73 0xb398b09861949062b052904360829162532082b9b493b183b24392439143321093b8b3989072b3425042603282312130321082b993b8b398b4937263b243b342213093b8b3986194b4934263b2439143b342321093b8b398b493b243b3422130321093b8b398b4934263b3422130321093b84263b243b342213032102130b398936432644263b643b2436043b34274324031 3 6 (128938737458455) box11134_15_gram23 box11134_15_gram24
private theorem box11134_15_gram22_checked : box11134_15_gram22.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box11134_15_gram22_run box11134_15_gram22_left_eq box11134_15_gram22_right_eq box11134_15_gram23_checked box11134_15_gram24_checked

private def box11134_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram21_right.bind (run row11134Orientation.signs 8 0x90b8b09890439062b042603232414031))).map Grid.toRows)
private def box11134_15_gram25_run0 : Option (Grid 12) := box11134_15_gram25_run0Rows.map Grid.ofRows
private theorem box11134_15_gram25_run0_eq : (box11134_15_gram21_right.bind (run row11134Orientation.signs 8 0x90b8b09890439062b042603232414031)) = box11134_15_gram25_run0 := by decide +kernel

private theorem box11134_15_gram25_run : box11134_15_gram21_right.bind (run row11134Orientation.signs 8 0x90b8b09890439062b042603232414031) = box11134_15_gram25_run0 :=
  box11134_15_gram25_run0_eq

def box11134_15_gram25 : Tree 12 := .close 8 0x90b8b09890439062b042603232414031
private theorem box11134_15_gram25_checked : box11134_15_gram25.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box11134_15_gram25_run (by decide +kernel)

def box11134_15_gram21 : Tree 12 := .split 12 0x2130b2439243b0523210b2432130b3989364326472638163 3 4 (41198522171612) box11134_15_gram22 box11134_15_gram25
private theorem box11134_15_gram21_checked : box11134_15_gram21.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box11134_15_gram21_run box11134_15_gram21_left_eq box11134_15_gram21_right_eq box11134_15_gram22_checked box11134_15_gram25_checked

def box11134_15_gram17 : Tree 12 := .split 2 0x50424031 3 6 (122843401116113) box11134_15_gram18 box11134_15_gram21
private theorem box11134_15_gram17_checked : box11134_15_gram17.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box11134_15_gram17_run box11134_15_gram17_left_eq box11134_15_gram17_right_eq box11134_15_gram18_checked box11134_15_gram21_checked

private def box11134_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram16_right.bind (run row11134Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11134_15_gram26_run0 : Option (Grid 12) := box11134_15_gram26_run0Rows.map Grid.ofRows
private theorem box11134_15_gram26_run0_eq : (box11134_15_gram16_right.bind (run row11134Orientation.signs 3 0x432032644031)) = box11134_15_gram26_run0 := by decide +kernel

private theorem box11134_15_gram26_run : box11134_15_gram16_right.bind (run row11134Orientation.signs 3 0x432032644031) = box11134_15_gram26_run0 :=
  box11134_15_gram26_run0_eq

def box11134_15_gram26 : Tree 12 := .close 3 0x432032644031
private theorem box11134_15_gram26_checked : box11134_15_gram26.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box11134_15_gram26_run (by decide +kernel)

def box11134_15_gram16 : Tree 12 := .split 0 0x0 3 4 (52520672389622) box11134_15_gram17 box11134_15_gram26
private theorem box11134_15_gram16_checked : box11134_15_gram16.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box11134_15_gram16_run box11134_15_gram16_left_eq box11134_15_gram16_right_eq box11134_15_gram17_checked box11134_15_gram26_checked

private def box11134_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram15_right.bind (run row11134Orientation.signs 32 0xb09880b4904343629062b05260324032b241b4218421502140212130321082b9b1989364926432649164426351b24362b1425142613242b1b24192418231b42121303210b19832649164b1424321613021303210b1983264608382739163816321636031))).map Grid.toRows)
private def box11134_15_gram27_run0 : Option (Grid 12) := box11134_15_gram27_run0Rows.map Grid.ofRows
private theorem box11134_15_gram27_run0_eq : (box11134_15_gram15_right.bind (run row11134Orientation.signs 32 0xb09880b4904343629062b05260324032b241b4218421502140212130321082b9b1989364926432649164426351b24362b1425142613242b1b24192418231b42121303210b19832649164b1424321613021303210b1983264608382739163816321636031)) = box11134_15_gram27_run0 := by decide +kernel

private def box11134_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram27_run0.bind (run row11134Orientation.signs 18 0xb09880b4904343629062b05260324032b241b4218421502140212130321082b9b1989364))).map Grid.toRows)
private def box11134_15_gram27_run32 : Option (Grid 12) := box11134_15_gram27_run32Rows.map Grid.ofRows
private theorem box11134_15_gram27_run32_eq : (box11134_15_gram27_run0.bind (run row11134Orientation.signs 18 0xb09880b4904343629062b05260324032b241b4218421502140212130321082b9b1989364)) = box11134_15_gram27_run32 := by decide +kernel

private theorem box11134_15_gram27_run : box11134_15_gram15_right.bind (run row11134Orientation.signs 50 0xb09880b4904343629062b05260324032b241b4218421502140212130321082b9b1989364926432649164426351b24362b1425142613242b1b24192418231b42121303210b19832649164b1424321613021303210b1983264608382739163816321636031) = box11134_15_gram27_run32 :=
  run_from_eq row11134Orientation.signs 32 18 0xb09880b4904343629062b05260324032b241b4218421502140212130321082b9b1989364926432649164426351b24362b1425142613242b1b24192418231b42121303210b19832649164b1424321613021303210b1983264608382739163816321636031 box11134_15_gram27_run0_eq (box11134_15_gram27_run32_eq)

def box11134_15_gram27 : Tree 12 := .close 50 0xb09880b4904343629062b05260324032b241b4218421502140212130321082b9b1989364926432649164426351b24362b1425142613242b1b24192418231b42121303210b19832649164b1424321613021303210b1983264608382739163816321636031
private theorem box11134_15_gram27_checked : box11134_15_gram27.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box11134_15_gram27_run (by decide +kernel)

def box11134_15_gram15 : Tree 12 := .split 1 0x6394 3 6 (135034073800798) box11134_15_gram16 box11134_15_gram27
private theorem box11134_15_gram15_checked : box11134_15_gram15.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box11134_15_gram15_run box11134_15_gram15_left_eq box11134_15_gram15_right_eq box11134_15_gram16_checked box11134_15_gram27_checked

private def box11134_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_15_gram14_right.bind (run row11134Orientation.signs 2 0xa065a643))).map Grid.toRows)
private def box11134_15_gram28_run0 : Option (Grid 12) := box11134_15_gram28_run0Rows.map Grid.ofRows
private theorem box11134_15_gram28_run0_eq : (box11134_15_gram14_right.bind (run row11134Orientation.signs 2 0xa065a643)) = box11134_15_gram28_run0 := by decide +kernel

private theorem box11134_15_gram28_run : box11134_15_gram14_right.bind (run row11134Orientation.signs 2 0xa065a643) = box11134_15_gram28_run0 :=
  box11134_15_gram28_run0_eq

def box11134_15_gram28 : Tree 12 := .close 2 0xa065a643
private theorem box11134_15_gram28_checked : box11134_15_gram28.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box11134_15_gram28_run (by decide +kernel)

def box11134_15_gram14 : Tree 12 := .split 5 0x32102130321021303261 3 4 (75164972825643) box11134_15_gram15 box11134_15_gram28
private theorem box11134_15_gram14_checked : box11134_15_gram14.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11134_15_gram14_run box11134_15_gram14_left_eq box11134_15_gram14_right_eq box11134_15_gram15_checked box11134_15_gram28_checked

def box11134_15_gram0 : Tree 12 := .split 0 0x0 3 6 (110652728431429) box11134_15_gram1 box11134_15_gram14
private theorem box11134_15_gram0_checked : box11134_15_gram0.checkToFrom row11134Orientation.signs (fun _ => false) box11134_15_start = true :=
  Tree.checkToFrom_split_eq box11134_15_gram0_run box11134_15_gram0_left_eq box11134_15_gram0_right_eq box11134_15_gram1_checked box11134_15_gram14_checked

def box11134_15 : CoherenceTree 12 := .box box11134_15_gram0

theorem box11134_15_checked : box11134_15.withAngles row11134Pattern row11134Orientation.signs row11134Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11134Pattern) (s := row11134Orientation.signs) (cuts := row11134Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11134_15_gram0)
    box11134_15_start_eq box11134_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
