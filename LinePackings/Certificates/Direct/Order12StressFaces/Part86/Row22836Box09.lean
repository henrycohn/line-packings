module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22836 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22836_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22836Pattern row22836Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box22836_9_start : Option (Grid 12) := box22836_9_startRows.map Grid.ofRows
private theorem box22836_9_start_eq : (some (angleStart row22836Pattern row22836Cuts (208590549928640, 208959985835573))) = box22836_9_start := by decide +kernel

private def box22836_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_start.bind (run row22836Orientation.signs 10 0x21303210a3b8b3a82153a3b8b3a8548143817351))).map Grid.toRows)
private def box22836_9_gram0_run0 : Option (Grid 12) := box22836_9_gram0_run0Rows.map Grid.ofRows
private theorem box22836_9_gram0_run0_eq : (box22836_9_start.bind (run row22836Orientation.signs 10 0x21303210a3b8b3a82153a3b8b3a8548143817351)) = box22836_9_gram0_run0 := by decide +kernel

private theorem box22836_9_gram0_run : box22836_9_start.bind (run row22836Orientation.signs 10 0x21303210a3b8b3a82153a3b8b3a8548143817351) = box22836_9_gram0_run0 :=
  box22836_9_gram0_run0_eq

private def box22836_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram0_run0 0 0 3 4 (127393702979731) false).map Grid.toRows)
private def box22836_9_gram0_left : Option (Grid 12) := box22836_9_gram0_leftRows.map Grid.ofRows
private theorem box22836_9_gram0_left_eq : splitChild? row22836Orientation.signs box22836_9_gram0_run0 0 0 3 4 (127393702979731) false = box22836_9_gram0_left := by decide +kernel

private def box22836_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram0_run0 0 0 3 4 (127393702979731) true).map Grid.toRows)
private def box22836_9_gram0_right : Option (Grid 12) := box22836_9_gram0_rightRows.map Grid.ofRows
private theorem box22836_9_gram0_right_eq : splitChild? row22836Orientation.signs box22836_9_gram0_run0 0 0 3 4 (127393702979731) true = box22836_9_gram0_right := by decide +kernel

private def box22836_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram0_left.bind (run row22836Orientation.signs 15 0x321021532130321021532130321021532130321021532130321021533210))).map Grid.toRows)
private def box22836_9_gram1_run0 : Option (Grid 12) := box22836_9_gram1_run0Rows.map Grid.ofRows
private theorem box22836_9_gram1_run0_eq : (box22836_9_gram0_left.bind (run row22836Orientation.signs 15 0x321021532130321021532130321021532130321021532130321021533210)) = box22836_9_gram1_run0 := by decide +kernel

private theorem box22836_9_gram1_run : box22836_9_gram0_left.bind (run row22836Orientation.signs 15 0x321021532130321021532130321021532130321021532130321021533210) = box22836_9_gram1_run0 :=
  box22836_9_gram1_run0_eq

private def box22836_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram1_run0 0 0 3 10 (-91611540559708) false).map Grid.toRows)
private def box22836_9_gram1_left : Option (Grid 12) := box22836_9_gram1_leftRows.map Grid.ofRows
private theorem box22836_9_gram1_left_eq : splitChild? row22836Orientation.signs box22836_9_gram1_run0 0 0 3 10 (-91611540559708) false = box22836_9_gram1_left := by decide +kernel

private def box22836_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram1_run0 0 0 3 10 (-91611540559708) true).map Grid.toRows)
private def box22836_9_gram1_right : Option (Grid 12) := box22836_9_gram1_rightRows.map Grid.ofRows
private theorem box22836_9_gram1_right_eq : splitChild? row22836Orientation.signs box22836_9_gram1_run0 0 0 3 10 (-91611540559708) true = box22836_9_gram1_right := by decide +kernel

private def box22836_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram1_left.bind (run row22836Orientation.signs 5 0x53baa3b8b3a8a583a532))).map Grid.toRows)
private def box22836_9_gram2_run0 : Option (Grid 12) := box22836_9_gram2_run0Rows.map Grid.ofRows
private theorem box22836_9_gram2_run0_eq : (box22836_9_gram1_left.bind (run row22836Orientation.signs 5 0x53baa3b8b3a8a583a532)) = box22836_9_gram2_run0 := by decide +kernel

private theorem box22836_9_gram2_run : box22836_9_gram1_left.bind (run row22836Orientation.signs 5 0x53baa3b8b3a8a583a532) = box22836_9_gram2_run0 :=
  box22836_9_gram2_run0_eq

def box22836_9_gram2 : Tree 12 := .close 5 0x53baa3b8b3a8a583a532
private theorem box22836_9_gram2_checked : box22836_9_gram2.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box22836_9_gram2_run (by decide +kernel)

private theorem box22836_9_gram3_run : box22836_9_gram1_right.bind (run row22836Orientation.signs 0 0x0) = box22836_9_gram1_right :=
  run_from_zero row22836Orientation.signs 0 box22836_9_gram1_right

private def box22836_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram1_right 0 0 3 4 (89721516863411) false).map Grid.toRows)
private def box22836_9_gram3_left : Option (Grid 12) := box22836_9_gram3_leftRows.map Grid.ofRows
private theorem box22836_9_gram3_left_eq : splitChild? row22836Orientation.signs box22836_9_gram1_right 0 0 3 4 (89721516863411) false = box22836_9_gram3_left := by decide +kernel

private def box22836_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram1_right 0 0 3 4 (89721516863411) true).map Grid.toRows)
private def box22836_9_gram3_right : Option (Grid 12) := box22836_9_gram3_rightRows.map Grid.ofRows
private theorem box22836_9_gram3_right_eq : splitChild? row22836Orientation.signs box22836_9_gram1_right 0 0 3 4 (89721516863411) true = box22836_9_gram3_right := by decide +kernel

private def box22836_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram3_left.bind (run row22836Orientation.signs 5 0x54838453854343515431))).map Grid.toRows)
private def box22836_9_gram4_run0 : Option (Grid 12) := box22836_9_gram4_run0Rows.map Grid.ofRows
private theorem box22836_9_gram4_run0_eq : (box22836_9_gram3_left.bind (run row22836Orientation.signs 5 0x54838453854343515431)) = box22836_9_gram4_run0 := by decide +kernel

private theorem box22836_9_gram4_run : box22836_9_gram3_left.bind (run row22836Orientation.signs 5 0x54838453854343515431) = box22836_9_gram4_run0 :=
  box22836_9_gram4_run0_eq

def box22836_9_gram4 : Tree 12 := .close 5 0x54838453854343515431
private theorem box22836_9_gram4_checked : box22836_9_gram4.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box22836_9_gram4_run (by decide +kernel)

private def box22836_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram3_right.bind (run row22836Orientation.signs 2 0x64904031))).map Grid.toRows)
private def box22836_9_gram5_run0 : Option (Grid 12) := box22836_9_gram5_run0Rows.map Grid.ofRows
private theorem box22836_9_gram5_run0_eq : (box22836_9_gram3_right.bind (run row22836Orientation.signs 2 0x64904031)) = box22836_9_gram5_run0 := by decide +kernel

private theorem box22836_9_gram5_run : box22836_9_gram3_right.bind (run row22836Orientation.signs 2 0x64904031) = box22836_9_gram5_run0 :=
  box22836_9_gram5_run0_eq

private def box22836_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram5_run0 0 0 3 10 (-59646916331018) false).map Grid.toRows)
private def box22836_9_gram5_left : Option (Grid 12) := box22836_9_gram5_leftRows.map Grid.ofRows
private theorem box22836_9_gram5_left_eq : splitChild? row22836Orientation.signs box22836_9_gram5_run0 0 0 3 10 (-59646916331018) false = box22836_9_gram5_left := by decide +kernel

private def box22836_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram5_run0 0 0 3 10 (-59646916331018) true).map Grid.toRows)
private def box22836_9_gram5_right : Option (Grid 12) := box22836_9_gram5_rightRows.map Grid.ofRows
private theorem box22836_9_gram5_right_eq : splitChild? row22836Orientation.signs box22836_9_gram5_run0 0 0 3 10 (-59646916331018) true = box22836_9_gram5_right := by decide +kernel

private def box22836_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram5_left.bind (run row22836Orientation.signs 11 0x42a742b6a274a2b3b253b432324042a7a2b3b253b3a8))).map Grid.toRows)
private def box22836_9_gram6_run0 : Option (Grid 12) := box22836_9_gram6_run0Rows.map Grid.ofRows
private theorem box22836_9_gram6_run0_eq : (box22836_9_gram5_left.bind (run row22836Orientation.signs 11 0x42a742b6a274a2b3b253b432324042a7a2b3b253b3a8)) = box22836_9_gram6_run0 := by decide +kernel

private theorem box22836_9_gram6_run : box22836_9_gram5_left.bind (run row22836Orientation.signs 11 0x42a742b6a274a2b3b253b432324042a7a2b3b253b3a8) = box22836_9_gram6_run0 :=
  box22836_9_gram6_run0_eq

def box22836_9_gram6 : Tree 12 := .close 11 0x42a742b6a274a2b3b253b432324042a7a2b3b253b3a8
private theorem box22836_9_gram6_checked : box22836_9_gram6.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box22836_9_gram6_run (by decide +kernel)

private def box22836_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram5_right.bind (run row22836Orientation.signs 2 0x63a9b3a8))).map Grid.toRows)
private def box22836_9_gram7_run0 : Option (Grid 12) := box22836_9_gram7_run0Rows.map Grid.ofRows
private theorem box22836_9_gram7_run0_eq : (box22836_9_gram5_right.bind (run row22836Orientation.signs 2 0x63a9b3a8)) = box22836_9_gram7_run0 := by decide +kernel

private theorem box22836_9_gram7_run : box22836_9_gram5_right.bind (run row22836Orientation.signs 2 0x63a9b3a8) = box22836_9_gram7_run0 :=
  box22836_9_gram7_run0_eq

private def box22836_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram7_run0 0 0 3 4 (108557609921571) false).map Grid.toRows)
private def box22836_9_gram7_left : Option (Grid 12) := box22836_9_gram7_leftRows.map Grid.ofRows
private theorem box22836_9_gram7_left_eq : splitChild? row22836Orientation.signs box22836_9_gram7_run0 0 0 3 4 (108557609921571) false = box22836_9_gram7_left := by decide +kernel

private def box22836_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram7_run0 0 0 3 4 (108557609921571) true).map Grid.toRows)
private def box22836_9_gram7_right : Option (Grid 12) := box22836_9_gram7_rightRows.map Grid.ofRows
private theorem box22836_9_gram7_right_eq : splitChild? row22836Orientation.signs box22836_9_gram7_run0 0 0 3 4 (108557609921571) true = box22836_9_gram7_right := by decide +kernel

private def box22836_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram7_left.bind (run row22836Orientation.signs 9 0xa3b6b37573a463a47394976464a3a6436340))).map Grid.toRows)
private def box22836_9_gram8_run0 : Option (Grid 12) := box22836_9_gram8_run0Rows.map Grid.ofRows
private theorem box22836_9_gram8_run0_eq : (box22836_9_gram7_left.bind (run row22836Orientation.signs 9 0xa3b6b37573a463a47394976464a3a6436340)) = box22836_9_gram8_run0 := by decide +kernel

private theorem box22836_9_gram8_run : box22836_9_gram7_left.bind (run row22836Orientation.signs 9 0xa3b6b37573a463a47394976464a3a6436340) = box22836_9_gram8_run0 :=
  box22836_9_gram8_run0_eq

def box22836_9_gram8 : Tree 12 := .close 9 0xa3b6b37573a463a47394976464a3a6436340
private theorem box22836_9_gram8_checked : box22836_9_gram8.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box22836_9_gram8_run (by decide +kernel)

private def box22836_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram7_right.bind (run row22836Orientation.signs 11 0x73a473949764a064a041649076a4a193914390434031))).map Grid.toRows)
private def box22836_9_gram9_run0 : Option (Grid 12) := box22836_9_gram9_run0Rows.map Grid.ofRows
private theorem box22836_9_gram9_run0_eq : (box22836_9_gram7_right.bind (run row22836Orientation.signs 11 0x73a473949764a064a041649076a4a193914390434031)) = box22836_9_gram9_run0 := by decide +kernel

private theorem box22836_9_gram9_run : box22836_9_gram7_right.bind (run row22836Orientation.signs 11 0x73a473949764a064a041649076a4a193914390434031) = box22836_9_gram9_run0 :=
  box22836_9_gram9_run0_eq

private def box22836_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram9_run0 0 0 3 10 (-43664604216673) false).map Grid.toRows)
private def box22836_9_gram9_left : Option (Grid 12) := box22836_9_gram9_leftRows.map Grid.ofRows
private theorem box22836_9_gram9_left_eq : splitChild? row22836Orientation.signs box22836_9_gram9_run0 0 0 3 10 (-43664604216673) false = box22836_9_gram9_left := by decide +kernel

private def box22836_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram9_run0 0 0 3 10 (-43664604216673) true).map Grid.toRows)
private def box22836_9_gram9_right : Option (Grid 12) := box22836_9_gram9_rightRows.map Grid.ofRows
private theorem box22836_9_gram9_right_eq : splitChild? row22836Orientation.signs box22836_9_gram9_run0 0 0 3 10 (-43664604216673) true = box22836_9_gram9_right := by decide +kernel

private def box22836_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram9_left.bind (run row22836Orientation.signs 3 0xb3a8b3757532))).map Grid.toRows)
private def box22836_9_gram10_run0 : Option (Grid 12) := box22836_9_gram10_run0Rows.map Grid.ofRows
private theorem box22836_9_gram10_run0_eq : (box22836_9_gram9_left.bind (run row22836Orientation.signs 3 0xb3a8b3757532)) = box22836_9_gram10_run0 := by decide +kernel

private theorem box22836_9_gram10_run : box22836_9_gram9_left.bind (run row22836Orientation.signs 3 0xb3a8b3757532) = box22836_9_gram10_run0 :=
  box22836_9_gram10_run0_eq

def box22836_9_gram10 : Tree 12 := .close 3 0xb3a8b3757532
private theorem box22836_9_gram10_checked : box22836_9_gram10.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box22836_9_gram10_run (by decide +kernel)

private def box22836_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram9_right.bind (run row22836Orientation.signs 3 0x10a3a143a043))).map Grid.toRows)
private def box22836_9_gram11_run0 : Option (Grid 12) := box22836_9_gram11_run0Rows.map Grid.ofRows
private theorem box22836_9_gram11_run0_eq : (box22836_9_gram9_right.bind (run row22836Orientation.signs 3 0x10a3a143a043)) = box22836_9_gram11_run0 := by decide +kernel

private theorem box22836_9_gram11_run : box22836_9_gram9_right.bind (run row22836Orientation.signs 3 0x10a3a143a043) = box22836_9_gram11_run0 :=
  box22836_9_gram11_run0_eq

def box22836_9_gram11 : Tree 12 := .close 3 0x10a3a143a043
private theorem box22836_9_gram11_checked : box22836_9_gram11.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box22836_9_gram11_run (by decide +kernel)

def box22836_9_gram9 : Tree 12 := .split 11 0x73a473949764a064a041649076a4a193914390434031 3 10 (-43664604216673) box22836_9_gram10 box22836_9_gram11
private theorem box22836_9_gram9_checked : box22836_9_gram9.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box22836_9_gram9_run box22836_9_gram9_left_eq box22836_9_gram9_right_eq box22836_9_gram10_checked box22836_9_gram11_checked

def box22836_9_gram7 : Tree 12 := .split 2 0x63a9b3a8 3 4 (108557609921571) box22836_9_gram8 box22836_9_gram9
private theorem box22836_9_gram7_checked : box22836_9_gram7.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box22836_9_gram7_run box22836_9_gram7_left_eq box22836_9_gram7_right_eq box22836_9_gram8_checked box22836_9_gram9_checked

def box22836_9_gram5 : Tree 12 := .split 2 0x64904031 3 10 (-59646916331018) box22836_9_gram6 box22836_9_gram7
private theorem box22836_9_gram5_checked : box22836_9_gram5.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box22836_9_gram5_run box22836_9_gram5_left_eq box22836_9_gram5_right_eq box22836_9_gram6_checked box22836_9_gram7_checked

def box22836_9_gram3 : Tree 12 := .split 0 0x0 3 4 (89721516863411) box22836_9_gram4 box22836_9_gram5
private theorem box22836_9_gram3_checked : box22836_9_gram3.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box22836_9_gram3_run box22836_9_gram3_left_eq box22836_9_gram3_right_eq box22836_9_gram4_checked box22836_9_gram5_checked

def box22836_9_gram1 : Tree 12 := .split 15 0x321021532130321021532130321021532130321021532130321021533210 3 10 (-91611540559708) box22836_9_gram2 box22836_9_gram3
private theorem box22836_9_gram1_checked : box22836_9_gram1.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box22836_9_gram1_run box22836_9_gram1_left_eq box22836_9_gram1_right_eq box22836_9_gram2_checked box22836_9_gram3_checked

private def box22836_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram0_right.bind (run row22836Orientation.signs 25 0x42a7a27442a7a27442a7a274423121303210215321303210215321303210215321303210215321303210a394215321303210))).map Grid.toRows)
private def box22836_9_gram12_run0 : Option (Grid 12) := box22836_9_gram12_run0Rows.map Grid.ofRows
private theorem box22836_9_gram12_run0_eq : (box22836_9_gram0_right.bind (run row22836Orientation.signs 25 0x42a7a27442a7a27442a7a274423121303210215321303210215321303210215321303210215321303210a394215321303210)) = box22836_9_gram12_run0 := by decide +kernel

private theorem box22836_9_gram12_run : box22836_9_gram0_right.bind (run row22836Orientation.signs 25 0x42a7a27442a7a27442a7a274423121303210215321303210215321303210215321303210215321303210a394215321303210) = box22836_9_gram12_run0 :=
  box22836_9_gram12_run0_eq

private def box22836_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram12_run0 0 0 3 10 (-73905923402084) false).map Grid.toRows)
private def box22836_9_gram12_left : Option (Grid 12) := box22836_9_gram12_leftRows.map Grid.ofRows
private theorem box22836_9_gram12_left_eq : splitChild? row22836Orientation.signs box22836_9_gram12_run0 0 0 3 10 (-73905923402084) false = box22836_9_gram12_left := by decide +kernel

private def box22836_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram12_run0 0 0 3 10 (-73905923402084) true).map Grid.toRows)
private def box22836_9_gram12_right : Option (Grid 12) := box22836_9_gram12_rightRows.map Grid.ofRows
private theorem box22836_9_gram12_right_eq : splitChild? row22836Orientation.signs box22836_9_gram12_run0 0 0 3 10 (-73905923402084) true = box22836_9_gram12_right := by decide +kernel

private def box22836_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram12_left.bind (run row22836Orientation.signs 10 0xa274a2b3b253423143baa3b8b3a842a7a274a243))).map Grid.toRows)
private def box22836_9_gram13_run0 : Option (Grid 12) := box22836_9_gram13_run0Rows.map Grid.ofRows
private theorem box22836_9_gram13_run0_eq : (box22836_9_gram12_left.bind (run row22836Orientation.signs 10 0xa274a2b3b253423143baa3b8b3a842a7a274a243)) = box22836_9_gram13_run0 := by decide +kernel

private theorem box22836_9_gram13_run : box22836_9_gram12_left.bind (run row22836Orientation.signs 10 0xa274a2b3b253423143baa3b8b3a842a7a274a243) = box22836_9_gram13_run0 :=
  box22836_9_gram13_run0_eq

def box22836_9_gram13 : Tree 12 := .close 10 0xa274a2b3b253423143baa3b8b3a842a7a274a243
private theorem box22836_9_gram13_checked : box22836_9_gram13.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box22836_9_gram13_run (by decide +kernel)

private theorem box22836_9_gram14_run : box22836_9_gram12_right.bind (run row22836Orientation.signs 0 0x0) = box22836_9_gram12_right :=
  run_from_zero row22836Orientation.signs 0 box22836_9_gram12_right

private def box22836_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram12_right 0 0 3 4 (165065889096051) false).map Grid.toRows)
private def box22836_9_gram14_left : Option (Grid 12) := box22836_9_gram14_leftRows.map Grid.ofRows
private theorem box22836_9_gram14_left_eq : splitChild? row22836Orientation.signs box22836_9_gram12_right 0 0 3 4 (165065889096051) false = box22836_9_gram14_left := by decide +kernel

private def box22836_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram12_right 0 0 3 4 (165065889096051) true).map Grid.toRows)
private def box22836_9_gram14_right : Option (Grid 12) := box22836_9_gram14_rightRows.map Grid.ofRows
private theorem box22836_9_gram14_right_eq : splitChild? row22836Orientation.signs box22836_9_gram12_right 0 0 3 4 (165065889096051) true = box22836_9_gram14_right := by decide +kernel

private def box22836_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram14_left.bind (run row22836Orientation.signs 1 0x4231))).map Grid.toRows)
private def box22836_9_gram15_run0 : Option (Grid 12) := box22836_9_gram15_run0Rows.map Grid.ofRows
private theorem box22836_9_gram15_run0_eq : (box22836_9_gram14_left.bind (run row22836Orientation.signs 1 0x4231)) = box22836_9_gram15_run0 := by decide +kernel

private theorem box22836_9_gram15_run : box22836_9_gram14_left.bind (run row22836Orientation.signs 1 0x4231) = box22836_9_gram15_run0 :=
  box22836_9_gram15_run0_eq

private def box22836_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram15_run0 0 0 3 10 (-50794107752206) false).map Grid.toRows)
private def box22836_9_gram15_left : Option (Grid 12) := box22836_9_gram15_leftRows.map Grid.ofRows
private theorem box22836_9_gram15_left_eq : splitChild? row22836Orientation.signs box22836_9_gram15_run0 0 0 3 10 (-50794107752206) false = box22836_9_gram15_left := by decide +kernel

private def box22836_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram15_run0 0 0 3 10 (-50794107752206) true).map Grid.toRows)
private def box22836_9_gram15_right : Option (Grid 12) := box22836_9_gram15_rightRows.map Grid.ofRows
private theorem box22836_9_gram15_right_eq : splitChild? row22836Orientation.signs box22836_9_gram15_run0 0 0 3 10 (-50794107752206) true = box22836_9_gram15_right := by decide +kernel

private def box22836_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram15_left.bind (run row22836Orientation.signs 7 0x42a7a274a2b3b253b3a842a7a274))).map Grid.toRows)
private def box22836_9_gram16_run0 : Option (Grid 12) := box22836_9_gram16_run0Rows.map Grid.ofRows
private theorem box22836_9_gram16_run0_eq : (box22836_9_gram15_left.bind (run row22836Orientation.signs 7 0x42a7a274a2b3b253b3a842a7a274)) = box22836_9_gram16_run0 := by decide +kernel

private theorem box22836_9_gram16_run : box22836_9_gram15_left.bind (run row22836Orientation.signs 7 0x42a7a274a2b3b253b3a842a7a274) = box22836_9_gram16_run0 :=
  box22836_9_gram16_run0_eq

def box22836_9_gram16 : Tree 12 := .close 7 0x42a7a274a2b3b253b3a842a7a274
private theorem box22836_9_gram16_checked : box22836_9_gram16.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box22836_9_gram16_run (by decide +kernel)

private def box22836_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram15_right.bind (run row22836Orientation.signs 1 0x63a9))).map Grid.toRows)
private def box22836_9_gram17_run0 : Option (Grid 12) := box22836_9_gram17_run0Rows.map Grid.ofRows
private theorem box22836_9_gram17_run0_eq : (box22836_9_gram15_right.bind (run row22836Orientation.signs 1 0x63a9)) = box22836_9_gram17_run0 := by decide +kernel

private theorem box22836_9_gram17_run : box22836_9_gram15_right.bind (run row22836Orientation.signs 1 0x63a9) = box22836_9_gram17_run0 :=
  box22836_9_gram17_run0_eq

private def box22836_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram17_run0 0 0 3 4 (146229796037891) false).map Grid.toRows)
private def box22836_9_gram17_left : Option (Grid 12) := box22836_9_gram17_leftRows.map Grid.ofRows
private theorem box22836_9_gram17_left_eq : splitChild? row22836Orientation.signs box22836_9_gram17_run0 0 0 3 4 (146229796037891) false = box22836_9_gram17_left := by decide +kernel

private def box22836_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram17_run0 0 0 3 4 (146229796037891) true).map Grid.toRows)
private def box22836_9_gram17_right : Option (Grid 12) := box22836_9_gram17_rightRows.map Grid.ofRows
private theorem box22836_9_gram17_right_eq : splitChild? row22836Orientation.signs box22836_9_gram17_run0 0 0 3 4 (146229796037891) true = box22836_9_gram17_right := by decide +kernel

private def box22836_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram17_left.bind (run row22836Orientation.signs 10 0x732070949764634076a464909143904380434031))).map Grid.toRows)
private def box22836_9_gram18_run0 : Option (Grid 12) := box22836_9_gram18_run0Rows.map Grid.ofRows
private theorem box22836_9_gram18_run0_eq : (box22836_9_gram17_left.bind (run row22836Orientation.signs 10 0x732070949764634076a464909143904380434031)) = box22836_9_gram18_run0 := by decide +kernel

private theorem box22836_9_gram18_run : box22836_9_gram17_left.bind (run row22836Orientation.signs 10 0x732070949764634076a464909143904380434031) = box22836_9_gram18_run0 :=
  box22836_9_gram18_run0_eq

private def box22836_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram18_run0 0 0 3 10 (-39238199927267) false).map Grid.toRows)
private def box22836_9_gram18_left : Option (Grid 12) := box22836_9_gram18_leftRows.map Grid.ofRows
private theorem box22836_9_gram18_left_eq : splitChild? row22836Orientation.signs box22836_9_gram18_run0 0 0 3 10 (-39238199927267) false = box22836_9_gram18_left := by decide +kernel

private def box22836_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram18_run0 0 0 3 10 (-39238199927267) true).map Grid.toRows)
private def box22836_9_gram18_right : Option (Grid 12) := box22836_9_gram18_rightRows.map Grid.ofRows
private theorem box22836_9_gram18_right_eq : splitChild? row22836Orientation.signs box22836_9_gram18_run0 0 0 3 10 (-39238199927267) true = box22836_9_gram18_right := by decide +kernel

private def box22836_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram18_left.bind (run row22836Orientation.signs 9 0x32a732a5a5b3a2b3a273b253b3a873a4b2a3))).map Grid.toRows)
private def box22836_9_gram19_run0 : Option (Grid 12) := box22836_9_gram19_run0Rows.map Grid.ofRows
private theorem box22836_9_gram19_run0_eq : (box22836_9_gram18_left.bind (run row22836Orientation.signs 9 0x32a732a5a5b3a2b3a273b253b3a873a4b2a3)) = box22836_9_gram19_run0 := by decide +kernel

private theorem box22836_9_gram19_run : box22836_9_gram18_left.bind (run row22836Orientation.signs 9 0x32a732a5a5b3a2b3a273b253b3a873a4b2a3) = box22836_9_gram19_run0 :=
  box22836_9_gram19_run0_eq

def box22836_9_gram19 : Tree 12 := .close 9 0x32a732a5a5b3a2b3a273b253b3a873a4b2a3
private theorem box22836_9_gram19_checked : box22836_9_gram19.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box22836_9_gram19_run (by decide +kernel)

private def box22836_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram18_right.bind (run row22836Orientation.signs 29 0x321032b621b6b375b17563a471a461a4a6b3b2a3a27375326340324042a7b375a273a14375326140a23063a9b3a873a4a06464a3a193a083a943))).map Grid.toRows)
private def box22836_9_gram20_run0 : Option (Grid 12) := box22836_9_gram20_run0Rows.map Grid.ofRows
private theorem box22836_9_gram20_run0_eq : (box22836_9_gram18_right.bind (run row22836Orientation.signs 29 0x321032b621b6b375b17563a471a461a4a6b3b2a3a27375326340324042a7b375a273a14375326140a23063a9b3a873a4a06464a3a193a083a943)) = box22836_9_gram20_run0 := by decide +kernel

private theorem box22836_9_gram20_run : box22836_9_gram18_right.bind (run row22836Orientation.signs 29 0x321032b621b6b375b17563a471a461a4a6b3b2a3a27375326340324042a7b375a273a14375326140a23063a9b3a873a4a06464a3a193a083a943) = box22836_9_gram20_run0 :=
  box22836_9_gram20_run0_eq

def box22836_9_gram20 : Tree 12 := .close 29 0x321032b621b6b375b17563a471a461a4a6b3b2a3a27375326340324042a7b375a273a14375326140a23063a9b3a873a4a06464a3a193a083a943
private theorem box22836_9_gram20_checked : box22836_9_gram20.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box22836_9_gram20_run (by decide +kernel)

def box22836_9_gram18 : Tree 12 := .split 10 0x732070949764634076a464909143904380434031 3 10 (-39238199927267) box22836_9_gram19 box22836_9_gram20
private theorem box22836_9_gram18_checked : box22836_9_gram18.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box22836_9_gram18_run box22836_9_gram18_left_eq box22836_9_gram18_right_eq box22836_9_gram19_checked box22836_9_gram20_checked

private def box22836_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram17_right.bind (run row22836Orientation.signs 11 0xa274976442a776a4a274649042a7a274904342314031))).map Grid.toRows)
private def box22836_9_gram21_run0 : Option (Grid 12) := box22836_9_gram21_run0Rows.map Grid.ofRows
private theorem box22836_9_gram21_run0_eq : (box22836_9_gram17_right.bind (run row22836Orientation.signs 11 0xa274976442a776a4a274649042a7a274904342314031)) = box22836_9_gram21_run0 := by decide +kernel

private theorem box22836_9_gram21_run : box22836_9_gram17_right.bind (run row22836Orientation.signs 11 0xa274976442a776a4a274649042a7a274904342314031) = box22836_9_gram21_run0 :=
  box22836_9_gram21_run0_eq

private def box22836_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram21_run0 0 0 3 10 (-39238199927267) false).map Grid.toRows)
private def box22836_9_gram21_left : Option (Grid 12) := box22836_9_gram21_leftRows.map Grid.ofRows
private theorem box22836_9_gram21_left_eq : splitChild? row22836Orientation.signs box22836_9_gram21_run0 0 0 3 10 (-39238199927267) false = box22836_9_gram21_left := by decide +kernel

private def box22836_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_9_gram21_run0 0 0 3 10 (-39238199927267) true).map Grid.toRows)
private def box22836_9_gram21_right : Option (Grid 12) := box22836_9_gram21_rightRows.map Grid.ofRows
private theorem box22836_9_gram21_right_eq : splitChild? row22836Orientation.signs box22836_9_gram21_run0 0 0 3 10 (-39238199927267) true = box22836_9_gram21_right := by decide +kernel

private def box22836_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram21_left.bind (run row22836Orientation.signs 5 0xb2a3b25353bab3a8a532))).map Grid.toRows)
private def box22836_9_gram22_run0 : Option (Grid 12) := box22836_9_gram22_run0Rows.map Grid.ofRows
private theorem box22836_9_gram22_run0_eq : (box22836_9_gram21_left.bind (run row22836Orientation.signs 5 0xb2a3b25353bab3a8a532)) = box22836_9_gram22_run0 := by decide +kernel

private theorem box22836_9_gram22_run : box22836_9_gram21_left.bind (run row22836Orientation.signs 5 0xb2a3b25353bab3a8a532) = box22836_9_gram22_run0 :=
  box22836_9_gram22_run0_eq

def box22836_9_gram22 : Tree 12 := .close 5 0xb2a3b25353bab3a8a532
private theorem box22836_9_gram22_checked : box22836_9_gram22.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box22836_9_gram22_run (by decide +kernel)

private def box22836_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram21_right.bind (run row22836Orientation.signs 32 0xa3b6b375a674b7a363527642753242313240213053ba42a7b375a573a273a25375627642423132402130321053ba42a7a5b3a573a273a25321537562764242313240213053ba42a7b375b7a365a3a573a27375627642324042a765a3a573a273753273207094a5b397a3a532732063a9b3a873a47094))).map Grid.toRows)
private def box22836_9_gram23_run0 : Option (Grid 12) := box22836_9_gram23_run0Rows.map Grid.ofRows
private theorem box22836_9_gram23_run0_eq : (box22836_9_gram21_right.bind (run row22836Orientation.signs 32 0xa3b6b375a674b7a363527642753242313240213053ba42a7b375a573a273a25375627642423132402130321053ba42a7a5b3a573a273a25321537562764242313240213053ba42a7b375b7a365a3a573a27375627642324042a765a3a573a273753273207094a5b397a3a532732063a9b3a873a47094)) = box22836_9_gram23_run0 := by decide +kernel

private def box22836_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram23_run0.bind (run row22836Orientation.signs 27 0xa3b6b375a674b7a363527642753242313240213053ba42a7b375a573a273a25375627642423132402130321053ba42a7a5b3a573a273))).map Grid.toRows)
private def box22836_9_gram23_run32 : Option (Grid 12) := box22836_9_gram23_run32Rows.map Grid.ofRows
private theorem box22836_9_gram23_run32_eq : (box22836_9_gram23_run0.bind (run row22836Orientation.signs 27 0xa3b6b375a674b7a363527642753242313240213053ba42a7b375a573a273a25375627642423132402130321053ba42a7a5b3a573a273)) = box22836_9_gram23_run32 := by decide +kernel

private theorem box22836_9_gram23_run : box22836_9_gram21_right.bind (run row22836Orientation.signs 59 0xa3b6b375a674b7a363527642753242313240213053ba42a7b375a573a273a25375627642423132402130321053ba42a7a5b3a573a273a25321537562764242313240213053ba42a7b375b7a365a3a573a27375627642324042a765a3a573a273753273207094a5b397a3a532732063a9b3a873a47094) = box22836_9_gram23_run32 :=
  run_from_eq row22836Orientation.signs 32 27 0xa3b6b375a674b7a363527642753242313240213053ba42a7b375a573a273a25375627642423132402130321053ba42a7a5b3a573a273a25321537562764242313240213053ba42a7b375b7a365a3a573a27375627642324042a765a3a573a273753273207094a5b397a3a532732063a9b3a873a47094 box22836_9_gram23_run0_eq (box22836_9_gram23_run32_eq)

def box22836_9_gram23 : Tree 12 := .close 59 0xa3b6b375a674b7a363527642753242313240213053ba42a7b375a573a273a25375627642423132402130321053ba42a7a5b3a573a273a25321537562764242313240213053ba42a7b375b7a365a3a573a27375627642324042a765a3a573a273753273207094a5b397a3a532732063a9b3a873a47094
private theorem box22836_9_gram23_checked : box22836_9_gram23.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box22836_9_gram23_run (by decide +kernel)

def box22836_9_gram21 : Tree 12 := .split 11 0xa274976442a776a4a274649042a7a274904342314031 3 10 (-39238199927267) box22836_9_gram22 box22836_9_gram23
private theorem box22836_9_gram21_checked : box22836_9_gram21.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box22836_9_gram21_run box22836_9_gram21_left_eq box22836_9_gram21_right_eq box22836_9_gram22_checked box22836_9_gram23_checked

def box22836_9_gram17 : Tree 12 := .split 1 0x63a9 3 4 (146229796037891) box22836_9_gram18 box22836_9_gram21
private theorem box22836_9_gram17_checked : box22836_9_gram17.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box22836_9_gram17_run box22836_9_gram17_left_eq box22836_9_gram17_right_eq box22836_9_gram18_checked box22836_9_gram21_checked

def box22836_9_gram15 : Tree 12 := .split 1 0x4231 3 10 (-50794107752206) box22836_9_gram16 box22836_9_gram17
private theorem box22836_9_gram15_checked : box22836_9_gram15.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box22836_9_gram15_run box22836_9_gram15_left_eq box22836_9_gram15_right_eq box22836_9_gram16_checked box22836_9_gram17_checked

private def box22836_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_9_gram14_right.bind (run row22836Orientation.signs 32 0x43212130321042a72184a27442a7a274a24342312130321042a72185a2744381825184318230813042a7a274a24380434231403142a743818130a24380434031))).map Grid.toRows)
private def box22836_9_gram24_run0 : Option (Grid 12) := box22836_9_gram24_run0Rows.map Grid.ofRows
private theorem box22836_9_gram24_run0_eq : (box22836_9_gram14_right.bind (run row22836Orientation.signs 32 0x43212130321042a72184a27442a7a274a24342312130321042a72185a2744381825184318230813042a7a274a24380434231403142a743818130a24380434031)) = box22836_9_gram24_run0 := by decide +kernel

private theorem box22836_9_gram24_run : box22836_9_gram14_right.bind (run row22836Orientation.signs 32 0x43212130321042a72184a27442a7a274a24342312130321042a72185a2744381825184318230813042a7a274a24380434231403142a743818130a24380434031) = box22836_9_gram24_run0 :=
  box22836_9_gram24_run0_eq

def box22836_9_gram24 : Tree 12 := .close 32 0x43212130321042a72184a27442a7a274a24342312130321042a72185a2744381825184318230813042a7a274a24380434231403142a743818130a24380434031
private theorem box22836_9_gram24_checked : box22836_9_gram24.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box22836_9_gram24_run (by decide +kernel)

def box22836_9_gram14 : Tree 12 := .split 0 0x0 3 4 (165065889096051) box22836_9_gram15 box22836_9_gram24
private theorem box22836_9_gram14_checked : box22836_9_gram14.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box22836_9_gram14_run box22836_9_gram14_left_eq box22836_9_gram14_right_eq box22836_9_gram15_checked box22836_9_gram24_checked

def box22836_9_gram12 : Tree 12 := .split 25 0x42a7a27442a7a27442a7a274423121303210215321303210215321303210215321303210215321303210a394215321303210 3 10 (-73905923402084) box22836_9_gram13 box22836_9_gram14
private theorem box22836_9_gram12_checked : box22836_9_gram12.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box22836_9_gram12_run box22836_9_gram12_left_eq box22836_9_gram12_right_eq box22836_9_gram13_checked box22836_9_gram14_checked

def box22836_9_gram0 : Tree 12 := .split 10 0x21303210a3b8b3a82153a3b8b3a8548143817351 3 4 (127393702979731) box22836_9_gram1 box22836_9_gram12
private theorem box22836_9_gram0_checked : box22836_9_gram0.checkToFrom row22836Orientation.signs (fun _ => false) box22836_9_start = true :=
  Tree.checkToFrom_split_eq box22836_9_gram0_run box22836_9_gram0_left_eq box22836_9_gram0_right_eq box22836_9_gram1_checked box22836_9_gram12_checked

def box22836_9 : CoherenceTree 12 := .box box22836_9_gram0

theorem box22836_9_checked : box22836_9.withAngles row22836Pattern row22836Orientation.signs row22836Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22836Pattern) (s := row22836Orientation.signs) (cuts := row22836Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box22836_9_gram0)
    box22836_9_start_eq box22836_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
