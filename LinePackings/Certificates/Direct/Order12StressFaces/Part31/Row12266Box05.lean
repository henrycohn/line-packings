module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12266 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12266_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12266Pattern row12266Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12266_5_start : Option (Grid 12) := box12266_5_startRows.map Grid.ofRows
private theorem box12266_5_start_eq : (some (angleStart row12266Pattern row12266Cuts (205635062673177, 206004498580110))) = box12266_5_start := by decide +kernel

private def box12266_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_start.bind (run row12266Orientation.signs 6 0x32102130321021303210a7b2))).map Grid.toRows)
private def box12266_5_gram0_run0 : Option (Grid 12) := box12266_5_gram0_run0Rows.map Grid.ofRows
private theorem box12266_5_gram0_run0_eq : (box12266_5_start.bind (run row12266Orientation.signs 6 0x32102130321021303210a7b2)) = box12266_5_gram0_run0 := by decide +kernel

private theorem box12266_5_gram0_run : box12266_5_start.bind (run row12266Orientation.signs 6 0x32102130321021303210a7b2) = box12266_5_gram0_run0 :=
  box12266_5_gram0_run0_eq

private def box12266_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram0_run0 0 0 3 4 (112494026408898) false).map Grid.toRows)
private def box12266_5_gram0_left : Option (Grid 12) := box12266_5_gram0_leftRows.map Grid.ofRows
private theorem box12266_5_gram0_left_eq : splitChild? row12266Orientation.signs box12266_5_gram0_run0 0 0 3 4 (112494026408898) false = box12266_5_gram0_left := by decide +kernel

private def box12266_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram0_run0 0 0 3 4 (112494026408898) true).map Grid.toRows)
private def box12266_5_gram0_right : Option (Grid 12) := box12266_5_gram0_rightRows.map Grid.ofRows
private theorem box12266_5_gram0_right_eq : splitChild? row12266Orientation.signs box12266_5_gram0_run0 0 0 3 4 (112494026408898) true = box12266_5_gram0_right := by decide +kernel

private def box12266_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram0_left.bind (run row12266Orientation.signs 1 0x7431))).map Grid.toRows)
private def box12266_5_gram1_run0 : Option (Grid 12) := box12266_5_gram1_run0Rows.map Grid.ofRows
private theorem box12266_5_gram1_run0_eq : (box12266_5_gram0_left.bind (run row12266Orientation.signs 1 0x7431)) = box12266_5_gram1_run0 := by decide +kernel

private theorem box12266_5_gram1_run : box12266_5_gram0_left.bind (run row12266Orientation.signs 1 0x7431) = box12266_5_gram1_run0 :=
  box12266_5_gram1_run0_eq

private def box12266_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram1_run0 0 0 3 6 (112494026408898) false).map Grid.toRows)
private def box12266_5_gram1_left : Option (Grid 12) := box12266_5_gram1_leftRows.map Grid.ofRows
private theorem box12266_5_gram1_left_eq : splitChild? row12266Orientation.signs box12266_5_gram1_run0 0 0 3 6 (112494026408898) false = box12266_5_gram1_left := by decide +kernel

private def box12266_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram1_run0 0 0 3 6 (112494026408898) true).map Grid.toRows)
private def box12266_5_gram1_right : Option (Grid 12) := box12266_5_gram1_rightRows.map Grid.ofRows
private theorem box12266_5_gram1_right_eq : splitChild? row12266Orientation.signs box12266_5_gram1_run0 0 0 3 6 (112494026408898) true = box12266_5_gram1_right := by decide +kernel

private theorem box12266_5_gram2_run : box12266_5_gram1_left.bind (run row12266Orientation.signs 0 0x0) = box12266_5_gram1_left :=
  run_from_zero row12266Orientation.signs 0 box12266_5_gram1_left

private def box12266_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram1_left 0 0 4 6 (-112494026408898) false).map Grid.toRows)
private def box12266_5_gram2_left : Option (Grid 12) := box12266_5_gram2_leftRows.map Grid.ofRows
private theorem box12266_5_gram2_left_eq : splitChild? row12266Orientation.signs box12266_5_gram1_left 0 0 4 6 (-112494026408898) false = box12266_5_gram2_left := by decide +kernel

private def box12266_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram1_left 0 0 4 6 (-112494026408898) true).map Grid.toRows)
private def box12266_5_gram2_right : Option (Grid 12) := box12266_5_gram2_rightRows.map Grid.ofRows
private theorem box12266_5_gram2_right_eq : splitChild? row12266Orientation.signs box12266_5_gram1_left 0 0 4 6 (-112494026408898) true = box12266_5_gram2_right := by decide +kernel

private theorem box12266_5_gram3_run : box12266_5_gram2_left.bind (run row12266Orientation.signs 0 0x0) = box12266_5_gram2_left :=
  run_from_zero row12266Orientation.signs 0 box12266_5_gram2_left

private def box12266_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram2_left 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box12266_5_gram3_left : Option (Grid 12) := box12266_5_gram3_leftRows.map Grid.ofRows
private theorem box12266_5_gram3_left_eq : splitChild? row12266Orientation.signs box12266_5_gram2_left 0 0 3 4 (65738790323292) false = box12266_5_gram3_left := by decide +kernel

private def box12266_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram2_left 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box12266_5_gram3_right : Option (Grid 12) := box12266_5_gram3_rightRows.map Grid.ofRows
private theorem box12266_5_gram3_right_eq : splitChild? row12266Orientation.signs box12266_5_gram2_left 0 0 3 4 (65738790323292) true = box12266_5_gram3_right := by decide +kernel

private def box12266_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram3_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_5_gram4_run0 : Option (Grid 12) := box12266_5_gram4_run0Rows.map Grid.ofRows
private theorem box12266_5_gram4_run0_eq : (box12266_5_gram3_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_5_gram4_run0 := by decide +kernel

private theorem box12266_5_gram4_run : box12266_5_gram3_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_5_gram4_run0 :=
  box12266_5_gram4_run0_eq

private def box12266_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram4_run0 0 0 3 6 (65738790323292) false).map Grid.toRows)
private def box12266_5_gram4_left : Option (Grid 12) := box12266_5_gram4_leftRows.map Grid.ofRows
private theorem box12266_5_gram4_left_eq : splitChild? row12266Orientation.signs box12266_5_gram4_run0 0 0 3 6 (65738790323292) false = box12266_5_gram4_left := by decide +kernel

private def box12266_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram4_run0 0 0 3 6 (65738790323292) true).map Grid.toRows)
private def box12266_5_gram4_right : Option (Grid 12) := box12266_5_gram4_rightRows.map Grid.ofRows
private theorem box12266_5_gram4_right_eq : splitChild? row12266Orientation.signs box12266_5_gram4_run0 0 0 3 6 (65738790323292) true = box12266_5_gram4_right := by decide +kernel

private def box12266_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram4_left.bind (run row12266Orientation.signs 3 0xa7b2a3767263))).map Grid.toRows)
private def box12266_5_gram5_run0 : Option (Grid 12) := box12266_5_gram5_run0Rows.map Grid.ofRows
private theorem box12266_5_gram5_run0_eq : (box12266_5_gram4_left.bind (run row12266Orientation.signs 3 0xa7b2a3767263)) = box12266_5_gram5_run0 := by decide +kernel

private theorem box12266_5_gram5_run : box12266_5_gram4_left.bind (run row12266Orientation.signs 3 0xa7b2a3767263) = box12266_5_gram5_run0 :=
  box12266_5_gram5_run0_eq

private def box12266_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram5_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box12266_5_gram5_left : Option (Grid 12) := box12266_5_gram5_leftRows.map Grid.ofRows
private theorem box12266_5_gram5_left_eq : splitChild? row12266Orientation.signs box12266_5_gram5_run0 0 0 4 6 (-159249262494504) false = box12266_5_gram5_left := by decide +kernel

private def box12266_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram5_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box12266_5_gram5_right : Option (Grid 12) := box12266_5_gram5_rightRows.map Grid.ofRows
private theorem box12266_5_gram5_right_eq : splitChild? row12266Orientation.signs box12266_5_gram5_run0 0 0 4 6 (-159249262494504) true = box12266_5_gram5_right := by decide +kernel

private def box12266_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram5_left.bind (run row12266Orientation.signs 3 0x74a6a796a964))).map Grid.toRows)
private def box12266_5_gram6_run0 : Option (Grid 12) := box12266_5_gram6_run0Rows.map Grid.ofRows
private theorem box12266_5_gram6_run0_eq : (box12266_5_gram5_left.bind (run row12266Orientation.signs 3 0x74a6a796a964)) = box12266_5_gram6_run0 := by decide +kernel

private theorem box12266_5_gram6_run : box12266_5_gram5_left.bind (run row12266Orientation.signs 3 0x74a6a796a964) = box12266_5_gram6_run0 :=
  box12266_5_gram6_run0_eq

private def box12266_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram6_run0 0 0 3 4 (42361172280489) false).map Grid.toRows)
private def box12266_5_gram6_left : Option (Grid 12) := box12266_5_gram6_leftRows.map Grid.ofRows
private theorem box12266_5_gram6_left_eq : splitChild? row12266Orientation.signs box12266_5_gram6_run0 0 0 3 4 (42361172280489) false = box12266_5_gram6_left := by decide +kernel

private def box12266_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram6_run0 0 0 3 4 (42361172280489) true).map Grid.toRows)
private def box12266_5_gram6_right : Option (Grid 12) := box12266_5_gram6_rightRows.map Grid.ofRows
private theorem box12266_5_gram6_right_eq : splitChild? row12266Orientation.signs box12266_5_gram6_run0 0 0 3 4 (42361172280489) true = box12266_5_gram6_right := by decide +kernel

private def box12266_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram6_left.bind (run row12266Orientation.signs 4 0x43a6a37663a4a394))).map Grid.toRows)
private def box12266_5_gram7_run0 : Option (Grid 12) := box12266_5_gram7_run0Rows.map Grid.ofRows
private theorem box12266_5_gram7_run0_eq : (box12266_5_gram6_left.bind (run row12266Orientation.signs 4 0x43a6a37663a4a394)) = box12266_5_gram7_run0 := by decide +kernel

private theorem box12266_5_gram7_run : box12266_5_gram6_left.bind (run row12266Orientation.signs 4 0x43a6a37663a4a394) = box12266_5_gram7_run0 :=
  box12266_5_gram7_run0_eq

def box12266_5_gram7 : Tree 12 := .close 4 0x43a6a37663a4a394
private theorem box12266_5_gram7_checked : box12266_5_gram7.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box12266_5_gram7_run (by decide +kernel)

private def box12266_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031))).map Grid.toRows)
private def box12266_5_gram8_run0 : Option (Grid 12) := box12266_5_gram8_run0Rows.map Grid.ofRows
private theorem box12266_5_gram8_run0_eq : (box12266_5_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031)) = box12266_5_gram8_run0 := by decide +kernel

private theorem box12266_5_gram8_run : box12266_5_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031) = box12266_5_gram8_run0 :=
  box12266_5_gram8_run0_eq

def box12266_5_gram8 : Tree 12 := .close 8 0x704374a6a796a9747430706360434031
private theorem box12266_5_gram8_checked : box12266_5_gram8.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box12266_5_gram8_run (by decide +kernel)

def box12266_5_gram6 : Tree 12 := .split 3 0x74a6a796a964 3 4 (42361172280489) box12266_5_gram7 box12266_5_gram8
private theorem box12266_5_gram6_checked : box12266_5_gram6.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box12266_5_gram6_run box12266_5_gram6_left_eq box12266_5_gram6_right_eq box12266_5_gram7_checked box12266_5_gram8_checked

private def box12266_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram5_right.bind (run row12266Orientation.signs 10 0x31949374917474a6a794743074a6a96470636043))).map Grid.toRows)
private def box12266_5_gram9_run0 : Option (Grid 12) := box12266_5_gram9_run0Rows.map Grid.ofRows
private theorem box12266_5_gram9_run0_eq : (box12266_5_gram5_right.bind (run row12266Orientation.signs 10 0x31949374917474a6a794743074a6a96470636043)) = box12266_5_gram9_run0 := by decide +kernel

private theorem box12266_5_gram9_run : box12266_5_gram5_right.bind (run row12266Orientation.signs 10 0x31949374917474a6a794743074a6a96470636043) = box12266_5_gram9_run0 :=
  box12266_5_gram9_run0_eq

def box12266_5_gram9 : Tree 12 := .close 10 0x31949374917474a6a794743074a6a96470636043
private theorem box12266_5_gram9_checked : box12266_5_gram9.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box12266_5_gram9_run (by decide +kernel)

def box12266_5_gram5 : Tree 12 := .split 3 0xa7b2a3767263 4 6 (-159249262494504) box12266_5_gram6 box12266_5_gram9
private theorem box12266_5_gram5_checked : box12266_5_gram5.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box12266_5_gram5_run box12266_5_gram5_left_eq box12266_5_gram5_right_eq box12266_5_gram6_checked box12266_5_gram9_checked

private def box12266_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram4_right.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_5_gram10_run0 : Option (Grid 12) := box12266_5_gram10_run0Rows.map Grid.ofRows
private theorem box12266_5_gram10_run0_eq : (box12266_5_gram4_right.bind (run row12266Orientation.signs 1 0xa376)) = box12266_5_gram10_run0 := by decide +kernel

private theorem box12266_5_gram10_run : box12266_5_gram4_right.bind (run row12266Orientation.signs 1 0xa376) = box12266_5_gram10_run0 :=
  box12266_5_gram10_run0_eq

private def box12266_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram10_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box12266_5_gram10_left : Option (Grid 12) := box12266_5_gram10_leftRows.map Grid.ofRows
private theorem box12266_5_gram10_left_eq : splitChild? row12266Orientation.signs box12266_5_gram10_run0 0 0 4 6 (-159249262494504) false = box12266_5_gram10_left := by decide +kernel

private def box12266_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram10_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box12266_5_gram10_right : Option (Grid 12) := box12266_5_gram10_rightRows.map Grid.ofRows
private theorem box12266_5_gram10_right_eq : splitChild? row12266Orientation.signs box12266_5_gram10_run0 0 0 4 6 (-159249262494504) true = box12266_5_gram10_right := by decide +kernel

private def box12266_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram10_left.bind (run row12266Orientation.signs 26 0xa34232414231423043a64296a37663a464a3a342a721a321213032107263a142213032a4a39493a64296a37692a642a6a796a964))).map Grid.toRows)
private def box12266_5_gram11_run0 : Option (Grid 12) := box12266_5_gram11_run0Rows.map Grid.ofRows
private theorem box12266_5_gram11_run0_eq : (box12266_5_gram10_left.bind (run row12266Orientation.signs 26 0xa34232414231423043a64296a37663a464a3a342a721a321213032107263a142213032a4a39493a64296a37692a642a6a796a964)) = box12266_5_gram11_run0 := by decide +kernel

private theorem box12266_5_gram11_run : box12266_5_gram10_left.bind (run row12266Orientation.signs 26 0xa34232414231423043a64296a37663a464a3a342a721a321213032107263a142213032a4a39493a64296a37692a642a6a796a964) = box12266_5_gram11_run0 :=
  box12266_5_gram11_run0_eq

def box12266_5_gram11 : Tree 12 := .close 26 0xa34232414231423043a64296a37663a464a3a342a721a321213032107263a142213032a4a39493a64296a37692a642a6a796a964
private theorem box12266_5_gram11_checked : box12266_5_gram11.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box12266_5_gram11_run (by decide +kernel)

private def box12266_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram10_right.bind (run row12266Orientation.signs 13 0x607370436043403174a643a6a376a794a39474a693a6a394a964))).map Grid.toRows)
private def box12266_5_gram12_run0 : Option (Grid 12) := box12266_5_gram12_run0Rows.map Grid.ofRows
private theorem box12266_5_gram12_run0_eq : (box12266_5_gram10_right.bind (run row12266Orientation.signs 13 0x607370436043403174a643a6a376a794a39474a693a6a394a964)) = box12266_5_gram12_run0 := by decide +kernel

private theorem box12266_5_gram12_run : box12266_5_gram10_right.bind (run row12266Orientation.signs 13 0x607370436043403174a643a6a376a794a39474a693a6a394a964) = box12266_5_gram12_run0 :=
  box12266_5_gram12_run0_eq

def box12266_5_gram12 : Tree 12 := .close 13 0x607370436043403174a643a6a376a794a39474a693a6a394a964
private theorem box12266_5_gram12_checked : box12266_5_gram12.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box12266_5_gram12_run (by decide +kernel)

def box12266_5_gram10 : Tree 12 := .split 1 0xa376 4 6 (-159249262494504) box12266_5_gram11 box12266_5_gram12
private theorem box12266_5_gram10_checked : box12266_5_gram10.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box12266_5_gram10_run box12266_5_gram10_left_eq box12266_5_gram10_right_eq box12266_5_gram11_checked box12266_5_gram12_checked

def box12266_5_gram4 : Tree 12 := .split 2 0x74314031 3 6 (65738790323292) box12266_5_gram5 box12266_5_gram10
private theorem box12266_5_gram4_checked : box12266_5_gram4.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box12266_5_gram4_run box12266_5_gram4_left_eq box12266_5_gram4_right_eq box12266_5_gram5_checked box12266_5_gram10_checked

private def box12266_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram3_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_5_gram13_run0 : Option (Grid 12) := box12266_5_gram13_run0Rows.map Grid.ofRows
private theorem box12266_5_gram13_run0_eq : (box12266_5_gram3_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_5_gram13_run0 := by decide +kernel

private theorem box12266_5_gram13_run : box12266_5_gram3_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_5_gram13_run0 :=
  box12266_5_gram13_run0_eq

private def box12266_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram13_run0 0 0 3 6 (65738790323292) false).map Grid.toRows)
private def box12266_5_gram13_left : Option (Grid 12) := box12266_5_gram13_leftRows.map Grid.ofRows
private theorem box12266_5_gram13_left_eq : splitChild? row12266Orientation.signs box12266_5_gram13_run0 0 0 3 6 (65738790323292) false = box12266_5_gram13_left := by decide +kernel

private def box12266_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram13_run0 0 0 3 6 (65738790323292) true).map Grid.toRows)
private def box12266_5_gram13_right : Option (Grid 12) := box12266_5_gram13_rightRows.map Grid.ofRows
private theorem box12266_5_gram13_right_eq : splitChild? row12266Orientation.signs box12266_5_gram13_run0 0 0 3 6 (65738790323292) true = box12266_5_gram13_right := by decide +kernel

private theorem box12266_5_gram14_run : box12266_5_gram13_left.bind (run row12266Orientation.signs 0 0x0) = box12266_5_gram13_left :=
  run_from_zero row12266Orientation.signs 0 box12266_5_gram13_left

private def box12266_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram13_left 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box12266_5_gram14_left : Option (Grid 12) := box12266_5_gram14_leftRows.map Grid.ofRows
private theorem box12266_5_gram14_left_eq : splitChild? row12266Orientation.signs box12266_5_gram13_left 0 0 4 6 (-159249262494504) false = box12266_5_gram14_left := by decide +kernel

private def box12266_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram13_left 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box12266_5_gram14_right : Option (Grid 12) := box12266_5_gram14_rightRows.map Grid.ofRows
private theorem box12266_5_gram14_right_eq : splitChild? row12266Orientation.signs box12266_5_gram13_left 0 0 4 6 (-159249262494504) true = box12266_5_gram14_right := by decide +kernel

private def box12266_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram14_left.bind (run row12266Orientation.signs 7 0x21303240429674a692a6a796a964))).map Grid.toRows)
private def box12266_5_gram15_run0 : Option (Grid 12) := box12266_5_gram15_run0Rows.map Grid.ofRows
private theorem box12266_5_gram15_run0_eq : (box12266_5_gram14_left.bind (run row12266Orientation.signs 7 0x21303240429674a692a6a796a964)) = box12266_5_gram15_run0 := by decide +kernel

private theorem box12266_5_gram15_run : box12266_5_gram14_left.bind (run row12266Orientation.signs 7 0x21303240429674a692a6a796a964) = box12266_5_gram15_run0 :=
  box12266_5_gram15_run0_eq

private def box12266_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram15_run0 0 0 3 4 (89116408366095) false).map Grid.toRows)
private def box12266_5_gram15_left : Option (Grid 12) := box12266_5_gram15_leftRows.map Grid.ofRows
private theorem box12266_5_gram15_left_eq : splitChild? row12266Orientation.signs box12266_5_gram15_run0 0 0 3 4 (89116408366095) false = box12266_5_gram15_left := by decide +kernel

private def box12266_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram15_run0 0 0 3 4 (89116408366095) true).map Grid.toRows)
private def box12266_5_gram15_right : Option (Grid 12) := box12266_5_gram15_rightRows.map Grid.ofRows
private theorem box12266_5_gram15_right_eq : splitChild? row12266Orientation.signs box12266_5_gram15_run0 0 0 3 4 (89116408366095) true = box12266_5_gram15_right := by decide +kernel

private def box12266_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram15_left.bind (run row12266Orientation.signs 10 0x70646073704374a6a796a9747430706360434031))).map Grid.toRows)
private def box12266_5_gram16_run0 : Option (Grid 12) := box12266_5_gram16_run0Rows.map Grid.ofRows
private theorem box12266_5_gram16_run0_eq : (box12266_5_gram15_left.bind (run row12266Orientation.signs 10 0x70646073704374a6a796a9747430706360434031)) = box12266_5_gram16_run0 := by decide +kernel

private theorem box12266_5_gram16_run : box12266_5_gram15_left.bind (run row12266Orientation.signs 10 0x70646073704374a6a796a9747430706360434031) = box12266_5_gram16_run0 :=
  box12266_5_gram16_run0_eq

def box12266_5_gram16 : Tree 12 := .close 10 0x70646073704374a6a796a9747430706360434031
private theorem box12266_5_gram16_checked : box12266_5_gram16.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box12266_5_gram16_run (by decide +kernel)

private def box12266_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram15_right.bind (run row12266Orientation.signs 30 0x9074704390626032431074a692747263426342314031a7213240a1402140743021304310a0767263426370636043a042603240313240431042314031))).map Grid.toRows)
private def box12266_5_gram17_run0 : Option (Grid 12) := box12266_5_gram17_run0Rows.map Grid.ofRows
private theorem box12266_5_gram17_run0_eq : (box12266_5_gram15_right.bind (run row12266Orientation.signs 30 0x9074704390626032431074a692747263426342314031a7213240a1402140743021304310a0767263426370636043a042603240313240431042314031)) = box12266_5_gram17_run0 := by decide +kernel

private theorem box12266_5_gram17_run : box12266_5_gram15_right.bind (run row12266Orientation.signs 30 0x9074704390626032431074a692747263426342314031a7213240a1402140743021304310a0767263426370636043a042603240313240431042314031) = box12266_5_gram17_run0 :=
  box12266_5_gram17_run0_eq

def box12266_5_gram17 : Tree 12 := .close 30 0x9074704390626032431074a692747263426342314031a7213240a1402140743021304310a0767263426370636043a042603240313240431042314031
private theorem box12266_5_gram17_checked : box12266_5_gram17.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box12266_5_gram17_run (by decide +kernel)

def box12266_5_gram15 : Tree 12 := .split 7 0x21303240429674a692a6a796a964 3 4 (89116408366095) box12266_5_gram16 box12266_5_gram17
private theorem box12266_5_gram15_checked : box12266_5_gram15.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box12266_5_gram15_run box12266_5_gram15_left_eq box12266_5_gram15_right_eq box12266_5_gram16_checked box12266_5_gram17_checked

private def box12266_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram14_right.bind (run row12266Orientation.signs 8 0x704374a6a794743074a6a96470636043))).map Grid.toRows)
private def box12266_5_gram18_run0 : Option (Grid 12) := box12266_5_gram18_run0Rows.map Grid.ofRows
private theorem box12266_5_gram18_run0_eq : (box12266_5_gram14_right.bind (run row12266Orientation.signs 8 0x704374a6a794743074a6a96470636043)) = box12266_5_gram18_run0 := by decide +kernel

private theorem box12266_5_gram18_run : box12266_5_gram14_right.bind (run row12266Orientation.signs 8 0x704374a6a794743074a6a96470636043) = box12266_5_gram18_run0 :=
  box12266_5_gram18_run0_eq

def box12266_5_gram18 : Tree 12 := .close 8 0x704374a6a794743074a6a96470636043
private theorem box12266_5_gram18_checked : box12266_5_gram18.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box12266_5_gram18_run (by decide +kernel)

def box12266_5_gram14 : Tree 12 := .split 0 0x0 4 6 (-159249262494504) box12266_5_gram15 box12266_5_gram18
private theorem box12266_5_gram14_checked : box12266_5_gram14.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box12266_5_gram14_run box12266_5_gram14_left_eq box12266_5_gram14_right_eq box12266_5_gram15_checked box12266_5_gram18_checked

private theorem box12266_5_gram19_run : box12266_5_gram13_right.bind (run row12266Orientation.signs 0 0x0) = box12266_5_gram13_right :=
  run_from_zero row12266Orientation.signs 0 box12266_5_gram13_right

private def box12266_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram13_right 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box12266_5_gram19_left : Option (Grid 12) := box12266_5_gram19_leftRows.map Grid.ofRows
private theorem box12266_5_gram19_left_eq : splitChild? row12266Orientation.signs box12266_5_gram13_right 0 0 4 6 (-159249262494504) false = box12266_5_gram19_left := by decide +kernel

private def box12266_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram13_right 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box12266_5_gram19_right : Option (Grid 12) := box12266_5_gram19_rightRows.map Grid.ofRows
private theorem box12266_5_gram19_right_eq : splitChild? row12266Orientation.signs box12266_5_gram13_right 0 0 4 6 (-159249262494504) true = box12266_5_gram19_right := by decide +kernel

private def box12266_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram19_left.bind (run row12266Orientation.signs 32 0xa04343a2a342a042403132404296927442a343a274a64296a37692767263a73232407263a3424231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964))).map Grid.toRows)
private def box12266_5_gram20_run0 : Option (Grid 12) := box12266_5_gram20_run0Rows.map Grid.ofRows
private theorem box12266_5_gram20_run0_eq : (box12266_5_gram19_left.bind (run row12266Orientation.signs 32 0xa04343a2a342a042403132404296927442a343a274a64296a37692767263a73232407263a3424231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964)) = box12266_5_gram20_run0 := by decide +kernel

private def box12266_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram20_run0.bind (run row12266Orientation.signs 5 0xa04343a2a342a0424031))).map Grid.toRows)
private def box12266_5_gram20_run32 : Option (Grid 12) := box12266_5_gram20_run32Rows.map Grid.ofRows
private theorem box12266_5_gram20_run32_eq : (box12266_5_gram20_run0.bind (run row12266Orientation.signs 5 0xa04343a2a342a0424031)) = box12266_5_gram20_run32 := by decide +kernel

private theorem box12266_5_gram20_run : box12266_5_gram19_left.bind (run row12266Orientation.signs 37 0xa04343a2a342a042403132404296927442a343a274a64296a37692767263a73232407263a3424231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964) = box12266_5_gram20_run32 :=
  run_from_eq row12266Orientation.signs 32 5 0xa04343a2a342a042403132404296927442a343a274a64296a37692767263a73232407263a3424231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964 box12266_5_gram20_run0_eq (box12266_5_gram20_run32_eq)

def box12266_5_gram20 : Tree 12 := .close 37 0xa04343a2a342a042403132404296927442a343a274a64296a37692767263a73232407263a3424231324021304231324021304276a3947263324093a64296a37674a692a642a6a796a964
private theorem box12266_5_gram20_checked : box12266_5_gram20.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box12266_5_gram20_run (by decide +kernel)

private def box12266_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram19_right.bind (run row12266Orientation.signs 3 0x74a64296a964))).map Grid.toRows)
private def box12266_5_gram21_run0 : Option (Grid 12) := box12266_5_gram21_run0Rows.map Grid.ofRows
private theorem box12266_5_gram21_run0_eq : (box12266_5_gram19_right.bind (run row12266Orientation.signs 3 0x74a64296a964)) = box12266_5_gram21_run0 := by decide +kernel

private theorem box12266_5_gram21_run : box12266_5_gram19_right.bind (run row12266Orientation.signs 3 0x74a64296a964) = box12266_5_gram21_run0 :=
  box12266_5_gram21_run0_eq

private def box12266_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram21_run0 0 0 3 4 (89116408366095) false).map Grid.toRows)
private def box12266_5_gram21_left : Option (Grid 12) := box12266_5_gram21_leftRows.map Grid.ofRows
private theorem box12266_5_gram21_left_eq : splitChild? row12266Orientation.signs box12266_5_gram21_run0 0 0 3 4 (89116408366095) false = box12266_5_gram21_left := by decide +kernel

private def box12266_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram21_run0 0 0 3 4 (89116408366095) true).map Grid.toRows)
private def box12266_5_gram21_right : Option (Grid 12) := box12266_5_gram21_rightRows.map Grid.ofRows
private theorem box12266_5_gram21_right_eq : splitChild? row12266Orientation.signs box12266_5_gram21_run0 0 0 3 4 (89116408366095) true = box12266_5_gram21_right := by decide +kernel

private def box12266_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram21_left.bind (run row12266Orientation.signs 7 0x704374a6a7947430706360434031))).map Grid.toRows)
private def box12266_5_gram22_run0 : Option (Grid 12) := box12266_5_gram22_run0Rows.map Grid.ofRows
private theorem box12266_5_gram22_run0_eq : (box12266_5_gram21_left.bind (run row12266Orientation.signs 7 0x704374a6a7947430706360434031)) = box12266_5_gram22_run0 := by decide +kernel

private theorem box12266_5_gram22_run : box12266_5_gram21_left.bind (run row12266Orientation.signs 7 0x704374a6a7947430706360434031) = box12266_5_gram22_run0 :=
  box12266_5_gram22_run0_eq

def box12266_5_gram22 : Tree 12 := .close 7 0x704374a6a7947430706360434031
private theorem box12266_5_gram22_checked : box12266_5_gram22.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box12266_5_gram22_run (by decide +kernel)

private def box12266_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram21_right.bind (run row12266Orientation.signs 23 0xa2737263a742a34274324231324021304310429692a44231403132402130429692767263324043104210a3944031))).map Grid.toRows)
private def box12266_5_gram23_run0 : Option (Grid 12) := box12266_5_gram23_run0Rows.map Grid.ofRows
private theorem box12266_5_gram23_run0_eq : (box12266_5_gram21_right.bind (run row12266Orientation.signs 23 0xa2737263a742a34274324231324021304310429692a44231403132402130429692767263324043104210a3944031)) = box12266_5_gram23_run0 := by decide +kernel

private theorem box12266_5_gram23_run : box12266_5_gram21_right.bind (run row12266Orientation.signs 23 0xa2737263a742a34274324231324021304310429692a44231403132402130429692767263324043104210a3944031) = box12266_5_gram23_run0 :=
  box12266_5_gram23_run0_eq

def box12266_5_gram23 : Tree 12 := .close 23 0xa2737263a742a34274324231324021304310429692a44231403132402130429692767263324043104210a3944031
private theorem box12266_5_gram23_checked : box12266_5_gram23.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box12266_5_gram23_run (by decide +kernel)

def box12266_5_gram21 : Tree 12 := .split 3 0x74a64296a964 3 4 (89116408366095) box12266_5_gram22 box12266_5_gram23
private theorem box12266_5_gram21_checked : box12266_5_gram21.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box12266_5_gram21_run box12266_5_gram21_left_eq box12266_5_gram21_right_eq box12266_5_gram22_checked box12266_5_gram23_checked

def box12266_5_gram19 : Tree 12 := .split 0 0x0 4 6 (-159249262494504) box12266_5_gram20 box12266_5_gram21
private theorem box12266_5_gram19_checked : box12266_5_gram19.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box12266_5_gram19_run box12266_5_gram19_left_eq box12266_5_gram19_right_eq box12266_5_gram20_checked box12266_5_gram21_checked

def box12266_5_gram13 : Tree 12 := .split 1 0x4031 3 6 (65738790323292) box12266_5_gram14 box12266_5_gram19
private theorem box12266_5_gram13_checked : box12266_5_gram13.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box12266_5_gram13_run box12266_5_gram13_left_eq box12266_5_gram13_right_eq box12266_5_gram14_checked box12266_5_gram19_checked

def box12266_5_gram3 : Tree 12 := .split 0 0x0 3 4 (65738790323292) box12266_5_gram4 box12266_5_gram13
private theorem box12266_5_gram3_checked : box12266_5_gram3.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box12266_5_gram3_run box12266_5_gram3_left_eq box12266_5_gram3_right_eq box12266_5_gram4_checked box12266_5_gram13_checked

private def box12266_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964))).map Grid.toRows)
private def box12266_5_gram24_run0 : Option (Grid 12) := box12266_5_gram24_run0Rows.map Grid.ofRows
private theorem box12266_5_gram24_run0_eq : (box12266_5_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964)) = box12266_5_gram24_run0 := by decide +kernel

private theorem box12266_5_gram24_run : box12266_5_gram2_right.bind (run row12266Orientation.signs 4 0x42a6749691a4a964) = box12266_5_gram24_run0 :=
  box12266_5_gram24_run0_eq

private def box12266_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram24_run0 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box12266_5_gram24_left : Option (Grid 12) := box12266_5_gram24_leftRows.map Grid.ofRows
private theorem box12266_5_gram24_left_eq : splitChild? row12266Orientation.signs box12266_5_gram24_run0 0 0 3 4 (65738790323292) false = box12266_5_gram24_left := by decide +kernel

private def box12266_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram24_run0 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box12266_5_gram24_right : Option (Grid 12) := box12266_5_gram24_rightRows.map Grid.ofRows
private theorem box12266_5_gram24_right_eq : splitChild? row12266Orientation.signs box12266_5_gram24_run0 0 0 3 4 (65738790323292) true = box12266_5_gram24_right := by decide +kernel

private def box12266_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram24_left.bind (run row12266Orientation.signs 9 0xa34161a4a794a19491436043934174314031))).map Grid.toRows)
private def box12266_5_gram25_run0 : Option (Grid 12) := box12266_5_gram25_run0Rows.map Grid.ofRows
private theorem box12266_5_gram25_run0_eq : (box12266_5_gram24_left.bind (run row12266Orientation.signs 9 0xa34161a4a794a19491436043934174314031)) = box12266_5_gram25_run0 := by decide +kernel

private theorem box12266_5_gram25_run : box12266_5_gram24_left.bind (run row12266Orientation.signs 9 0xa34161a4a794a19491436043934174314031) = box12266_5_gram25_run0 :=
  box12266_5_gram25_run0_eq

private def box12266_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram25_run0 0 0 3 6 (65738790323292) false).map Grid.toRows)
private def box12266_5_gram25_left : Option (Grid 12) := box12266_5_gram25_leftRows.map Grid.ofRows
private theorem box12266_5_gram25_left_eq : splitChild? row12266Orientation.signs box12266_5_gram25_run0 0 0 3 6 (65738790323292) false = box12266_5_gram25_left := by decide +kernel

private def box12266_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram25_run0 0 0 3 6 (65738790323292) true).map Grid.toRows)
private def box12266_5_gram25_right : Option (Grid 12) := box12266_5_gram25_rightRows.map Grid.ofRows
private theorem box12266_5_gram25_right_eq : splitChild? row12266Orientation.signs box12266_5_gram25_run0 0 0 3 6 (65738790323292) true = box12266_5_gram25_right := by decide +kernel

private def box12266_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram25_left.bind (run row12266Orientation.signs 5 0xa17661a4a19491a66173))).map Grid.toRows)
private def box12266_5_gram26_run0 : Option (Grid 12) := box12266_5_gram26_run0Rows.map Grid.ofRows
private theorem box12266_5_gram26_run0_eq : (box12266_5_gram25_left.bind (run row12266Orientation.signs 5 0xa17661a4a19491a66173)) = box12266_5_gram26_run0 := by decide +kernel

private theorem box12266_5_gram26_run : box12266_5_gram25_left.bind (run row12266Orientation.signs 5 0xa17661a4a19491a66173) = box12266_5_gram26_run0 :=
  box12266_5_gram26_run0_eq

def box12266_5_gram26 : Tree 12 := .close 5 0xa17661a4a19491a66173
private theorem box12266_5_gram26_checked : box12266_5_gram26.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box12266_5_gram26_run (by decide +kernel)

private def box12266_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram25_right.bind (run row12266Orientation.signs 13 0xa493a9434391a341934193a491a4a194a96464a3a376a1766130))).map Grid.toRows)
private def box12266_5_gram27_run0 : Option (Grid 12) := box12266_5_gram27_run0Rows.map Grid.ofRows
private theorem box12266_5_gram27_run0_eq : (box12266_5_gram25_right.bind (run row12266Orientation.signs 13 0xa493a9434391a341934193a491a4a194a96464a3a376a1766130)) = box12266_5_gram27_run0 := by decide +kernel

private theorem box12266_5_gram27_run : box12266_5_gram25_right.bind (run row12266Orientation.signs 13 0xa493a9434391a341934193a491a4a194a96464a3a376a1766130) = box12266_5_gram27_run0 :=
  box12266_5_gram27_run0_eq

def box12266_5_gram27 : Tree 12 := .close 13 0xa493a9434391a341934193a491a4a194a96464a3a376a1766130
private theorem box12266_5_gram27_checked : box12266_5_gram27.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box12266_5_gram27_run (by decide +kernel)

def box12266_5_gram25 : Tree 12 := .split 9 0xa34161a4a794a19491436043934174314031 3 6 (65738790323292) box12266_5_gram26 box12266_5_gram27
private theorem box12266_5_gram25_checked : box12266_5_gram25.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box12266_5_gram25_run box12266_5_gram25_left_eq box12266_5_gram25_right_eq box12266_5_gram26_checked box12266_5_gram27_checked

private def box12266_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram24_right.bind (run row12266Orientation.signs 8 0x32404210213032404210706360434031))).map Grid.toRows)
private def box12266_5_gram28_run0 : Option (Grid 12) := box12266_5_gram28_run0Rows.map Grid.ofRows
private theorem box12266_5_gram28_run0_eq : (box12266_5_gram24_right.bind (run row12266Orientation.signs 8 0x32404210213032404210706360434031)) = box12266_5_gram28_run0 := by decide +kernel

private theorem box12266_5_gram28_run : box12266_5_gram24_right.bind (run row12266Orientation.signs 8 0x32404210213032404210706360434031) = box12266_5_gram28_run0 :=
  box12266_5_gram28_run0_eq

private def box12266_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram28_run0 0 0 3 6 (65738790323292) false).map Grid.toRows)
private def box12266_5_gram28_left : Option (Grid 12) := box12266_5_gram28_leftRows.map Grid.ofRows
private theorem box12266_5_gram28_left_eq : splitChild? row12266Orientation.signs box12266_5_gram28_run0 0 0 3 6 (65738790323292) false = box12266_5_gram28_left := by decide +kernel

private def box12266_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram28_run0 0 0 3 6 (65738790323292) true).map Grid.toRows)
private def box12266_5_gram28_right : Option (Grid 12) := box12266_5_gram28_rightRows.map Grid.ofRows
private theorem box12266_5_gram28_right_eq : splitChild? row12266Orientation.signs box12266_5_gram28_run0 0 0 3 6 (65738790323292) true = box12266_5_gram28_right := by decide +kernel

private def box12266_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram28_left.bind (run row12266Orientation.signs 3 0x432042636432))).map Grid.toRows)
private def box12266_5_gram29_run0 : Option (Grid 12) := box12266_5_gram29_run0Rows.map Grid.ofRows
private theorem box12266_5_gram29_run0_eq : (box12266_5_gram28_left.bind (run row12266Orientation.signs 3 0x432042636432)) = box12266_5_gram29_run0 := by decide +kernel

private theorem box12266_5_gram29_run : box12266_5_gram28_left.bind (run row12266Orientation.signs 3 0x432042636432) = box12266_5_gram29_run0 :=
  box12266_5_gram29_run0_eq

def box12266_5_gram29 : Tree 12 := .close 3 0x432042636432
private theorem box12266_5_gram29_checked : box12266_5_gram29.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box12266_5_gram29_run (by decide +kernel)

private def box12266_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram28_right.bind (run row12266Orientation.signs 9 0x7430432074a6a79442637063604374306430))).map Grid.toRows)
private def box12266_5_gram30_run0 : Option (Grid 12) := box12266_5_gram30_run0Rows.map Grid.ofRows
private theorem box12266_5_gram30_run0_eq : (box12266_5_gram28_right.bind (run row12266Orientation.signs 9 0x7430432074a6a79442637063604374306430)) = box12266_5_gram30_run0 := by decide +kernel

private theorem box12266_5_gram30_run : box12266_5_gram28_right.bind (run row12266Orientation.signs 9 0x7430432074a6a79442637063604374306430) = box12266_5_gram30_run0 :=
  box12266_5_gram30_run0_eq

def box12266_5_gram30 : Tree 12 := .close 9 0x7430432074a6a79442637063604374306430
private theorem box12266_5_gram30_checked : box12266_5_gram30.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box12266_5_gram30_run (by decide +kernel)

def box12266_5_gram28 : Tree 12 := .split 8 0x32404210213032404210706360434031 3 6 (65738790323292) box12266_5_gram29 box12266_5_gram30
private theorem box12266_5_gram28_checked : box12266_5_gram28.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box12266_5_gram28_run box12266_5_gram28_left_eq box12266_5_gram28_right_eq box12266_5_gram29_checked box12266_5_gram30_checked

def box12266_5_gram24 : Tree 12 := .split 4 0x42a6749691a4a964 3 4 (65738790323292) box12266_5_gram25 box12266_5_gram28
private theorem box12266_5_gram24_checked : box12266_5_gram24.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box12266_5_gram24_run box12266_5_gram24_left_eq box12266_5_gram24_right_eq box12266_5_gram25_checked box12266_5_gram28_checked

def box12266_5_gram2 : Tree 12 := .split 0 0x0 4 6 (-112494026408898) box12266_5_gram3 box12266_5_gram24
private theorem box12266_5_gram2_checked : box12266_5_gram2.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12266_5_gram2_run box12266_5_gram2_left_eq box12266_5_gram2_right_eq box12266_5_gram3_checked box12266_5_gram24_checked

private def box12266_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram1_right.bind (run row12266Orientation.signs 1 0x9376))).map Grid.toRows)
private def box12266_5_gram31_run0 : Option (Grid 12) := box12266_5_gram31_run0Rows.map Grid.ofRows
private theorem box12266_5_gram31_run0_eq : (box12266_5_gram1_right.bind (run row12266Orientation.signs 1 0x9376)) = box12266_5_gram31_run0 := by decide +kernel

private theorem box12266_5_gram31_run : box12266_5_gram1_right.bind (run row12266Orientation.signs 1 0x9376) = box12266_5_gram31_run0 :=
  box12266_5_gram31_run0_eq

private def box12266_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram31_run0 0 0 4 6 (-112494026408898) false).map Grid.toRows)
private def box12266_5_gram31_left : Option (Grid 12) := box12266_5_gram31_leftRows.map Grid.ofRows
private theorem box12266_5_gram31_left_eq : splitChild? row12266Orientation.signs box12266_5_gram31_run0 0 0 4 6 (-112494026408898) false = box12266_5_gram31_left := by decide +kernel

private def box12266_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram31_run0 0 0 4 6 (-112494026408898) true).map Grid.toRows)
private def box12266_5_gram31_right : Option (Grid 12) := box12266_5_gram31_rightRows.map Grid.ofRows
private theorem box12266_5_gram31_right_eq : splitChild? row12266Orientation.signs box12266_5_gram31_run0 0 0 4 6 (-112494026408898) true = box12266_5_gram31_right := by decide +kernel

private theorem box12266_5_gram32_run : box12266_5_gram31_left.bind (run row12266Orientation.signs 0 0x0) = box12266_5_gram31_left :=
  run_from_zero row12266Orientation.signs 0 box12266_5_gram31_left

private def box12266_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram31_left 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box12266_5_gram32_left : Option (Grid 12) := box12266_5_gram32_leftRows.map Grid.ofRows
private theorem box12266_5_gram32_left_eq : splitChild? row12266Orientation.signs box12266_5_gram31_left 0 0 3 4 (65738790323292) false = box12266_5_gram32_left := by decide +kernel

private def box12266_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram31_left 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box12266_5_gram32_right : Option (Grid 12) := box12266_5_gram32_rightRows.map Grid.ofRows
private theorem box12266_5_gram32_right_eq : splitChild? row12266Orientation.signs box12266_5_gram31_left 0 0 3 4 (65738790323292) true = box12266_5_gram32_right := by decide +kernel

private def box12266_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram32_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_5_gram33_run0 : Option (Grid 12) := box12266_5_gram33_run0Rows.map Grid.ofRows
private theorem box12266_5_gram33_run0_eq : (box12266_5_gram32_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_5_gram33_run0 := by decide +kernel

private theorem box12266_5_gram33_run : box12266_5_gram32_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_5_gram33_run0 :=
  box12266_5_gram33_run0_eq

private def box12266_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram33_run0 0 0 3 6 (159249262494504) false).map Grid.toRows)
private def box12266_5_gram33_left : Option (Grid 12) := box12266_5_gram33_leftRows.map Grid.ofRows
private theorem box12266_5_gram33_left_eq : splitChild? row12266Orientation.signs box12266_5_gram33_run0 0 0 3 6 (159249262494504) false = box12266_5_gram33_left := by decide +kernel

private def box12266_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram33_run0 0 0 3 6 (159249262494504) true).map Grid.toRows)
private def box12266_5_gram33_right : Option (Grid 12) := box12266_5_gram33_rightRows.map Grid.ofRows
private theorem box12266_5_gram33_right_eq : splitChild? row12266Orientation.signs box12266_5_gram33_run0 0 0 3 6 (159249262494504) true = box12266_5_gram33_right := by decide +kernel

private def box12266_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram33_left.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_5_gram34_run0 : Option (Grid 12) := box12266_5_gram34_run0Rows.map Grid.ofRows
private theorem box12266_5_gram34_run0_eq : (box12266_5_gram33_left.bind (run row12266Orientation.signs 1 0xa376)) = box12266_5_gram34_run0 := by decide +kernel

private theorem box12266_5_gram34_run : box12266_5_gram33_left.bind (run row12266Orientation.signs 1 0xa376) = box12266_5_gram34_run0 :=
  box12266_5_gram34_run0_eq

private def box12266_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram34_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box12266_5_gram34_left : Option (Grid 12) := box12266_5_gram34_leftRows.map Grid.ofRows
private theorem box12266_5_gram34_left_eq : splitChild? row12266Orientation.signs box12266_5_gram34_run0 0 0 4 6 (-159249262494504) false = box12266_5_gram34_left := by decide +kernel

private def box12266_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram34_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box12266_5_gram34_right : Option (Grid 12) := box12266_5_gram34_rightRows.map Grid.ofRows
private theorem box12266_5_gram34_right_eq : splitChild? row12266Orientation.signs box12266_5_gram34_run0 0 0 4 6 (-159249262494504) true = box12266_5_gram34_right := by decide +kernel

private def box12266_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram34_left.bind (run row12266Orientation.signs 18 0x312032a442a3a3424230429632a492a3a94393a64296a376a39493a692a642a6a796a964))).map Grid.toRows)
private def box12266_5_gram35_run0 : Option (Grid 12) := box12266_5_gram35_run0Rows.map Grid.ofRows
private theorem box12266_5_gram35_run0_eq : (box12266_5_gram34_left.bind (run row12266Orientation.signs 18 0x312032a442a3a3424230429632a492a3a94393a64296a376a39493a692a642a6a796a964)) = box12266_5_gram35_run0 := by decide +kernel

private theorem box12266_5_gram35_run : box12266_5_gram34_left.bind (run row12266Orientation.signs 18 0x312032a442a3a3424230429632a492a3a94393a64296a376a39493a692a642a6a796a964) = box12266_5_gram35_run0 :=
  box12266_5_gram35_run0_eq

def box12266_5_gram35 : Tree 12 := .close 18 0x312032a442a3a3424230429632a492a3a94393a64296a376a39493a692a642a6a796a964
private theorem box12266_5_gram35_checked : box12266_5_gram35.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box12266_5_gram35_run (by decide +kernel)

private def box12266_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram34_right.bind (run row12266Orientation.signs 10 0x93a4a96464a3a376a794a39474a693a6a394a964))).map Grid.toRows)
private def box12266_5_gram36_run0 : Option (Grid 12) := box12266_5_gram36_run0Rows.map Grid.ofRows
private theorem box12266_5_gram36_run0_eq : (box12266_5_gram34_right.bind (run row12266Orientation.signs 10 0x93a4a96464a3a376a794a39474a693a6a394a964)) = box12266_5_gram36_run0 := by decide +kernel

private theorem box12266_5_gram36_run : box12266_5_gram34_right.bind (run row12266Orientation.signs 10 0x93a4a96464a3a376a794a39474a693a6a394a964) = box12266_5_gram36_run0 :=
  box12266_5_gram36_run0_eq

def box12266_5_gram36 : Tree 12 := .close 10 0x93a4a96464a3a376a794a39474a693a6a394a964
private theorem box12266_5_gram36_checked : box12266_5_gram36.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box12266_5_gram36_run (by decide +kernel)

def box12266_5_gram34 : Tree 12 := .split 1 0xa376 4 6 (-159249262494504) box12266_5_gram35 box12266_5_gram36
private theorem box12266_5_gram34_checked : box12266_5_gram34.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box12266_5_gram34_run box12266_5_gram34_left_eq box12266_5_gram34_right_eq box12266_5_gram35_checked box12266_5_gram36_checked

private def box12266_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram33_right.bind (run row12266Orientation.signs 14 0x3120219791a4a972a172927172612130321072636130213032766083))).map Grid.toRows)
private def box12266_5_gram37_run0 : Option (Grid 12) := box12266_5_gram37_run0Rows.map Grid.ofRows
private theorem box12266_5_gram37_run0_eq : (box12266_5_gram33_right.bind (run row12266Orientation.signs 14 0x3120219791a4a972a172927172612130321072636130213032766083)) = box12266_5_gram37_run0 := by decide +kernel

private theorem box12266_5_gram37_run : box12266_5_gram33_right.bind (run row12266Orientation.signs 14 0x3120219791a4a972a172927172612130321072636130213032766083) = box12266_5_gram37_run0 :=
  box12266_5_gram37_run0_eq

def box12266_5_gram37 : Tree 12 := .close 14 0x3120219791a4a972a172927172612130321072636130213032766083
private theorem box12266_5_gram37_checked : box12266_5_gram37.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box12266_5_gram37_run (by decide +kernel)

def box12266_5_gram33 : Tree 12 := .split 2 0x74314031 3 6 (159249262494504) box12266_5_gram34 box12266_5_gram37
private theorem box12266_5_gram33_checked : box12266_5_gram33.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box12266_5_gram33_run box12266_5_gram33_left_eq box12266_5_gram33_right_eq box12266_5_gram34_checked box12266_5_gram37_checked

private def box12266_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram32_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_5_gram38_run0 : Option (Grid 12) := box12266_5_gram38_run0Rows.map Grid.ofRows
private theorem box12266_5_gram38_run0_eq : (box12266_5_gram32_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_5_gram38_run0 := by decide +kernel

private theorem box12266_5_gram38_run : box12266_5_gram32_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_5_gram38_run0 :=
  box12266_5_gram38_run0_eq

private def box12266_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram38_run0 0 0 3 6 (159249262494504) false).map Grid.toRows)
private def box12266_5_gram38_left : Option (Grid 12) := box12266_5_gram38_leftRows.map Grid.ofRows
private theorem box12266_5_gram38_left_eq : splitChild? row12266Orientation.signs box12266_5_gram38_run0 0 0 3 6 (159249262494504) false = box12266_5_gram38_left := by decide +kernel

private def box12266_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram38_run0 0 0 3 6 (159249262494504) true).map Grid.toRows)
private def box12266_5_gram38_right : Option (Grid 12) := box12266_5_gram38_rightRows.map Grid.ofRows
private theorem box12266_5_gram38_right_eq : splitChild? row12266Orientation.signs box12266_5_gram38_run0 0 0 3 6 (159249262494504) true = box12266_5_gram38_right := by decide +kernel

private def box12266_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram38_left.bind (run row12266Orientation.signs 2 0xa3767063))).map Grid.toRows)
private def box12266_5_gram39_run0 : Option (Grid 12) := box12266_5_gram39_run0Rows.map Grid.ofRows
private theorem box12266_5_gram39_run0_eq : (box12266_5_gram38_left.bind (run row12266Orientation.signs 2 0xa3767063)) = box12266_5_gram39_run0 := by decide +kernel

private theorem box12266_5_gram39_run : box12266_5_gram38_left.bind (run row12266Orientation.signs 2 0xa3767063) = box12266_5_gram39_run0 :=
  box12266_5_gram39_run0_eq

private def box12266_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram39_run0 0 0 4 6 (-159249262494504) false).map Grid.toRows)
private def box12266_5_gram39_left : Option (Grid 12) := box12266_5_gram39_leftRows.map Grid.ofRows
private theorem box12266_5_gram39_left_eq : splitChild? row12266Orientation.signs box12266_5_gram39_run0 0 0 4 6 (-159249262494504) false = box12266_5_gram39_left := by decide +kernel

private def box12266_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram39_run0 0 0 4 6 (-159249262494504) true).map Grid.toRows)
private def box12266_5_gram39_right : Option (Grid 12) := box12266_5_gram39_rightRows.map Grid.ofRows
private theorem box12266_5_gram39_right_eq : splitChild? row12266Orientation.signs box12266_5_gram39_run0 0 0 4 6 (-159249262494504) true = box12266_5_gram39_right := by decide +kernel

private def box12266_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram39_left.bind (run row12266Orientation.signs 30 0xa273a243a342427172403240213074a6a3767042a73274324231324021304296427692a37263a342324093a64296a37674a692a642a6a796a396a964))).map Grid.toRows)
private def box12266_5_gram40_run0 : Option (Grid 12) := box12266_5_gram40_run0Rows.map Grid.ofRows
private theorem box12266_5_gram40_run0_eq : (box12266_5_gram39_left.bind (run row12266Orientation.signs 30 0xa273a243a342427172403240213074a6a3767042a73274324231324021304296427692a37263a342324093a64296a37674a692a642a6a796a396a964)) = box12266_5_gram40_run0 := by decide +kernel

private theorem box12266_5_gram40_run : box12266_5_gram39_left.bind (run row12266Orientation.signs 30 0xa273a243a342427172403240213074a6a3767042a73274324231324021304296427692a37263a342324093a64296a37674a692a642a6a796a396a964) = box12266_5_gram40_run0 :=
  box12266_5_gram40_run0_eq

def box12266_5_gram40 : Tree 12 := .close 30 0xa273a243a342427172403240213074a6a3767042a73274324231324021304296427692a37263a342324093a64296a37674a692a642a6a796a396a964
private theorem box12266_5_gram40_checked : box12266_5_gram40.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box12266_5_gram40_run (by decide +kernel)

private def box12266_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram39_right.bind (run row12266Orientation.signs 7 0x9041914374a693a64296a394a964))).map Grid.toRows)
private def box12266_5_gram41_run0 : Option (Grid 12) := box12266_5_gram41_run0Rows.map Grid.ofRows
private theorem box12266_5_gram41_run0_eq : (box12266_5_gram39_right.bind (run row12266Orientation.signs 7 0x9041914374a693a64296a394a964)) = box12266_5_gram41_run0 := by decide +kernel

private theorem box12266_5_gram41_run : box12266_5_gram39_right.bind (run row12266Orientation.signs 7 0x9041914374a693a64296a394a964) = box12266_5_gram41_run0 :=
  box12266_5_gram41_run0_eq

private def box12266_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram41_run0 0 0 3 4 (89116408366095) false).map Grid.toRows)
private def box12266_5_gram41_left : Option (Grid 12) := box12266_5_gram41_leftRows.map Grid.ofRows
private theorem box12266_5_gram41_left_eq : splitChild? row12266Orientation.signs box12266_5_gram41_run0 0 0 3 4 (89116408366095) false = box12266_5_gram41_left := by decide +kernel

private def box12266_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram41_run0 0 0 3 4 (89116408366095) true).map Grid.toRows)
private def box12266_5_gram41_right : Option (Grid 12) := box12266_5_gram41_rightRows.map Grid.ofRows
private theorem box12266_5_gram41_right_eq : splitChild? row12266Orientation.signs box12266_5_gram41_run0 0 0 3 4 (89116408366095) true = box12266_5_gram41_right := by decide +kernel

private def box12266_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram41_left.bind (run row12266Orientation.signs 20 0x74324271324021307420421074a6429692767263a7323240213042969276726332404210a3944031))).map Grid.toRows)
private def box12266_5_gram42_run0 : Option (Grid 12) := box12266_5_gram42_run0Rows.map Grid.ofRows
private theorem box12266_5_gram42_run0_eq : (box12266_5_gram41_left.bind (run row12266Orientation.signs 20 0x74324271324021307420421074a6429692767263a7323240213042969276726332404210a3944031)) = box12266_5_gram42_run0 := by decide +kernel

private theorem box12266_5_gram42_run : box12266_5_gram41_left.bind (run row12266Orientation.signs 20 0x74324271324021307420421074a6429692767263a7323240213042969276726332404210a3944031) = box12266_5_gram42_run0 :=
  box12266_5_gram42_run0_eq

def box12266_5_gram42 : Tree 12 := .close 20 0x74324271324021307420421074a6429692767263a7323240213042969276726332404210a3944031
private theorem box12266_5_gram42_checked : box12266_5_gram42.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box12266_5_gram42_run (by decide +kernel)

private def box12266_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram41_right.bind (run row12266Orientation.signs 28 0xa4204296a07670946094924390439062a042a7327432603292714231403132402130431042969276a3947263914340313240431042104031))).map Grid.toRows)
private def box12266_5_gram43_run0 : Option (Grid 12) := box12266_5_gram43_run0Rows.map Grid.ofRows
private theorem box12266_5_gram43_run0_eq : (box12266_5_gram41_right.bind (run row12266Orientation.signs 28 0xa4204296a07670946094924390439062a042a7327432603292714231403132402130431042969276a3947263914340313240431042104031)) = box12266_5_gram43_run0 := by decide +kernel

private theorem box12266_5_gram43_run : box12266_5_gram41_right.bind (run row12266Orientation.signs 28 0xa4204296a07670946094924390439062a042a7327432603292714231403132402130431042969276a3947263914340313240431042104031) = box12266_5_gram43_run0 :=
  box12266_5_gram43_run0_eq

def box12266_5_gram43 : Tree 12 := .close 28 0xa4204296a07670946094924390439062a042a7327432603292714231403132402130431042969276a3947263914340313240431042104031
private theorem box12266_5_gram43_checked : box12266_5_gram43.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram41_right = true :=
  Tree.checkToFrom_close_eq box12266_5_gram43_run (by decide +kernel)

def box12266_5_gram41 : Tree 12 := .split 7 0x9041914374a693a64296a394a964 3 4 (89116408366095) box12266_5_gram42 box12266_5_gram43
private theorem box12266_5_gram41_checked : box12266_5_gram41.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box12266_5_gram41_run box12266_5_gram41_left_eq box12266_5_gram41_right_eq box12266_5_gram42_checked box12266_5_gram43_checked

def box12266_5_gram39 : Tree 12 := .split 2 0xa3767063 4 6 (-159249262494504) box12266_5_gram40 box12266_5_gram41
private theorem box12266_5_gram39_checked : box12266_5_gram39.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box12266_5_gram39_run box12266_5_gram39_left_eq box12266_5_gram39_right_eq box12266_5_gram40_checked box12266_5_gram41_checked

private def box12266_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram38_right.bind (run row12266Orientation.signs 7 0x4320429692712130327691439362))).map Grid.toRows)
private def box12266_5_gram44_run0 : Option (Grid 12) := box12266_5_gram44_run0Rows.map Grid.ofRows
private theorem box12266_5_gram44_run0_eq : (box12266_5_gram38_right.bind (run row12266Orientation.signs 7 0x4320429692712130327691439362)) = box12266_5_gram44_run0 := by decide +kernel

private theorem box12266_5_gram44_run : box12266_5_gram38_right.bind (run row12266Orientation.signs 7 0x4320429692712130327691439362) = box12266_5_gram44_run0 :=
  box12266_5_gram44_run0_eq

def box12266_5_gram44 : Tree 12 := .close 7 0x4320429692712130327691439362
private theorem box12266_5_gram44_checked : box12266_5_gram44.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box12266_5_gram44_run (by decide +kernel)

def box12266_5_gram38 : Tree 12 := .split 1 0x4031 3 6 (159249262494504) box12266_5_gram39 box12266_5_gram44
private theorem box12266_5_gram38_checked : box12266_5_gram38.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box12266_5_gram38_run box12266_5_gram38_left_eq box12266_5_gram38_right_eq box12266_5_gram39_checked box12266_5_gram44_checked

def box12266_5_gram32 : Tree 12 := .split 0 0x0 3 4 (65738790323292) box12266_5_gram33 box12266_5_gram38
private theorem box12266_5_gram32_checked : box12266_5_gram32.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box12266_5_gram32_run box12266_5_gram32_left_eq box12266_5_gram32_right_eq box12266_5_gram33_checked box12266_5_gram38_checked

private def box12266_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram31_right.bind (run row12266Orientation.signs 4 0x42a67496a194a964))).map Grid.toRows)
private def box12266_5_gram45_run0 : Option (Grid 12) := box12266_5_gram45_run0Rows.map Grid.ofRows
private theorem box12266_5_gram45_run0_eq : (box12266_5_gram31_right.bind (run row12266Orientation.signs 4 0x42a67496a194a964)) = box12266_5_gram45_run0 := by decide +kernel

private theorem box12266_5_gram45_run : box12266_5_gram31_right.bind (run row12266Orientation.signs 4 0x42a67496a194a964) = box12266_5_gram45_run0 :=
  box12266_5_gram45_run0_eq

private def box12266_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram45_run0 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box12266_5_gram45_left : Option (Grid 12) := box12266_5_gram45_leftRows.map Grid.ofRows
private theorem box12266_5_gram45_left_eq : splitChild? row12266Orientation.signs box12266_5_gram45_run0 0 0 3 4 (65738790323292) false = box12266_5_gram45_left := by decide +kernel

private def box12266_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram45_run0 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box12266_5_gram45_right : Option (Grid 12) := box12266_5_gram45_rightRows.map Grid.ofRows
private theorem box12266_5_gram45_right_eq : splitChild? row12266Orientation.signs box12266_5_gram45_run0 0 0 3 4 (65738790323292) true = box12266_5_gram45_right := by decide +kernel

private def box12266_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram45_left.bind (run row12266Orientation.signs 13 0x94a3a9439341a3766394917493a491a4a943a376a794a3947431))).map Grid.toRows)
private def box12266_5_gram46_run0 : Option (Grid 12) := box12266_5_gram46_run0Rows.map Grid.ofRows
private theorem box12266_5_gram46_run0_eq : (box12266_5_gram45_left.bind (run row12266Orientation.signs 13 0x94a3a9439341a3766394917493a491a4a943a376a794a3947431)) = box12266_5_gram46_run0 := by decide +kernel

private theorem box12266_5_gram46_run : box12266_5_gram45_left.bind (run row12266Orientation.signs 13 0x94a3a9439341a3766394917493a491a4a943a376a794a3947431) = box12266_5_gram46_run0 :=
  box12266_5_gram46_run0_eq

def box12266_5_gram46 : Tree 12 := .close 13 0x94a3a9439341a3766394917493a491a4a943a376a794a3947431
private theorem box12266_5_gram46_checked : box12266_5_gram46.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box12266_5_gram46_run (by decide +kernel)

private def box12266_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram45_right.bind (run row12266Orientation.signs 10 0x32404210213032404210213032404210a3944031))).map Grid.toRows)
private def box12266_5_gram47_run0 : Option (Grid 12) := box12266_5_gram47_run0Rows.map Grid.ofRows
private theorem box12266_5_gram47_run0_eq : (box12266_5_gram45_right.bind (run row12266Orientation.signs 10 0x32404210213032404210213032404210a3944031)) = box12266_5_gram47_run0 := by decide +kernel

private theorem box12266_5_gram47_run : box12266_5_gram45_right.bind (run row12266Orientation.signs 10 0x32404210213032404210213032404210a3944031) = box12266_5_gram47_run0 :=
  box12266_5_gram47_run0_eq

private def box12266_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram47_run0 0 0 3 6 (159249262494504) false).map Grid.toRows)
private def box12266_5_gram47_left : Option (Grid 12) := box12266_5_gram47_leftRows.map Grid.ofRows
private theorem box12266_5_gram47_left_eq : splitChild? row12266Orientation.signs box12266_5_gram47_run0 0 0 3 6 (159249262494504) false = box12266_5_gram47_left := by decide +kernel

private def box12266_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_5_gram47_run0 0 0 3 6 (159249262494504) true).map Grid.toRows)
private def box12266_5_gram47_right : Option (Grid 12) := box12266_5_gram47_rightRows.map Grid.ofRows
private theorem box12266_5_gram47_right_eq : splitChild? row12266Orientation.signs box12266_5_gram47_run0 0 0 3 6 (159249262494504) true = box12266_5_gram47_right := by decide +kernel

private def box12266_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram47_left.bind (run row12266Orientation.signs 29 0xa076a0947094a94360439062743260323210219793a693a491a4a13292719041a37691a47263a172a042a732324074204210a376726370632130))).map Grid.toRows)
private def box12266_5_gram48_run0 : Option (Grid 12) := box12266_5_gram48_run0Rows.map Grid.ofRows
private theorem box12266_5_gram48_run0_eq : (box12266_5_gram47_left.bind (run row12266Orientation.signs 29 0xa076a0947094a94360439062743260323210219793a693a491a4a13292719041a37691a47263a172a042a732324074204210a376726370632130)) = box12266_5_gram48_run0 := by decide +kernel

private theorem box12266_5_gram48_run : box12266_5_gram47_left.bind (run row12266Orientation.signs 29 0xa076a0947094a94360439062743260323210219793a693a491a4a13292719041a37691a47263a172a042a732324074204210a376726370632130) = box12266_5_gram48_run0 :=
  box12266_5_gram48_run0_eq

def box12266_5_gram48 : Tree 12 := .close 29 0xa076a0947094a94360439062743260323210219793a693a491a4a13292719041a37691a47263a172a042a732324074204210a376726370632130
private theorem box12266_5_gram48_checked : box12266_5_gram48.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram47_left = true :=
  Tree.checkToFrom_close_eq box12266_5_gram48_run (by decide +kernel)

private def box12266_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram47_right.bind (run row12266Orientation.signs 2 0x43203276))).map Grid.toRows)
private def box12266_5_gram49_run0 : Option (Grid 12) := box12266_5_gram49_run0Rows.map Grid.ofRows
private theorem box12266_5_gram49_run0_eq : (box12266_5_gram47_right.bind (run row12266Orientation.signs 2 0x43203276)) = box12266_5_gram49_run0 := by decide +kernel

private theorem box12266_5_gram49_run : box12266_5_gram47_right.bind (run row12266Orientation.signs 2 0x43203276) = box12266_5_gram49_run0 :=
  box12266_5_gram49_run0_eq

def box12266_5_gram49 : Tree 12 := .close 2 0x43203276
private theorem box12266_5_gram49_checked : box12266_5_gram49.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram47_right = true :=
  Tree.checkToFrom_close_eq box12266_5_gram49_run (by decide +kernel)

def box12266_5_gram47 : Tree 12 := .split 10 0x32404210213032404210213032404210a3944031 3 6 (159249262494504) box12266_5_gram48 box12266_5_gram49
private theorem box12266_5_gram47_checked : box12266_5_gram47.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram45_right = true :=
  Tree.checkToFrom_split_eq box12266_5_gram47_run box12266_5_gram47_left_eq box12266_5_gram47_right_eq box12266_5_gram48_checked box12266_5_gram49_checked

def box12266_5_gram45 : Tree 12 := .split 4 0x42a67496a194a964 3 4 (65738790323292) box12266_5_gram46 box12266_5_gram47
private theorem box12266_5_gram45_checked : box12266_5_gram45.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box12266_5_gram45_run box12266_5_gram45_left_eq box12266_5_gram45_right_eq box12266_5_gram46_checked box12266_5_gram47_checked

def box12266_5_gram31 : Tree 12 := .split 1 0x9376 4 6 (-112494026408898) box12266_5_gram32 box12266_5_gram45
private theorem box12266_5_gram31_checked : box12266_5_gram31.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box12266_5_gram31_run box12266_5_gram31_left_eq box12266_5_gram31_right_eq box12266_5_gram32_checked box12266_5_gram45_checked

def box12266_5_gram1 : Tree 12 := .split 1 0x7431 3 6 (112494026408898) box12266_5_gram2 box12266_5_gram31
private theorem box12266_5_gram1_checked : box12266_5_gram1.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12266_5_gram1_run box12266_5_gram1_left_eq box12266_5_gram1_right_eq box12266_5_gram2_checked box12266_5_gram31_checked

private def box12266_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_5_gram0_right.bind (run row12266Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12266_5_gram50_run0 : Option (Grid 12) := box12266_5_gram50_run0Rows.map Grid.ofRows
private theorem box12266_5_gram50_run0_eq : (box12266_5_gram0_right.bind (run row12266Orientation.signs 1 0x3041)) = box12266_5_gram50_run0 := by decide +kernel

private theorem box12266_5_gram50_run : box12266_5_gram0_right.bind (run row12266Orientation.signs 1 0x3041) = box12266_5_gram50_run0 :=
  box12266_5_gram50_run0_eq

def box12266_5_gram50 : Tree 12 := .close 1 0x3041
private theorem box12266_5_gram50_checked : box12266_5_gram50.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box12266_5_gram50_run (by decide +kernel)

def box12266_5_gram0 : Tree 12 := .split 6 0x32102130321021303210a7b2 3 4 (112494026408898) box12266_5_gram1 box12266_5_gram50
private theorem box12266_5_gram0_checked : box12266_5_gram0.checkToFrom row12266Orientation.signs (fun _ => false) box12266_5_start = true :=
  Tree.checkToFrom_split_eq box12266_5_gram0_run box12266_5_gram0_left_eq box12266_5_gram0_right_eq box12266_5_gram1_checked box12266_5_gram50_checked

def box12266_5 : CoherenceTree 12 := .box box12266_5_gram0

theorem box12266_5_checked : box12266_5.withAngles row12266Pattern row12266Orientation.signs row12266Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12266Pattern) (s := row12266Orientation.signs) (cuts := row12266Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12266_5_gram0)
    box12266_5_start_eq box12266_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
