module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12266 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12266_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12266Pattern row12266Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12266_10_start : Option (Grid 12) := box12266_10_startRows.map Grid.ofRows
private theorem box12266_10_start_eq : (some (angleStart row12266Pattern row12266Cuts (207482242207841, 207851678114774))) = box12266_10_start := by decide +kernel

private def box12266_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_start.bind (run row12266Orientation.signs 9 0x32102130321021303210213032106397a7b2))).map Grid.toRows)
private def box12266_10_gram0_run0 : Option (Grid 12) := box12266_10_gram0_run0Rows.map Grid.ofRows
private theorem box12266_10_gram0_run0_eq : (box12266_10_start.bind (run row12266Orientation.signs 9 0x32102130321021303210213032106397a7b2)) = box12266_10_gram0_run0 := by decide +kernel

private theorem box12266_10_gram0_run : box12266_10_start.bind (run row12266Orientation.signs 9 0x32102130321021303210213032106397a7b2) = box12266_10_gram0_run0 :=
  box12266_10_gram0_run0_eq

private def box12266_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram0_run0 0 0 3 4 (116128698489512) false).map Grid.toRows)
private def box12266_10_gram0_left : Option (Grid 12) := box12266_10_gram0_leftRows.map Grid.ofRows
private theorem box12266_10_gram0_left_eq : splitChild? row12266Orientation.signs box12266_10_gram0_run0 0 0 3 4 (116128698489512) false = box12266_10_gram0_left := by decide +kernel

private def box12266_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram0_run0 0 0 3 4 (116128698489512) true).map Grid.toRows)
private def box12266_10_gram0_right : Option (Grid 12) := box12266_10_gram0_rightRows.map Grid.ofRows
private theorem box12266_10_gram0_right_eq : splitChild? row12266Orientation.signs box12266_10_gram0_run0 0 0 3 4 (116128698489512) true = box12266_10_gram0_right := by decide +kernel

private theorem box12266_10_gram1_run : box12266_10_gram0_left.bind (run row12266Orientation.signs 0 0x0) = box12266_10_gram0_left :=
  run_from_zero row12266Orientation.signs 0 box12266_10_gram0_left

private def box12266_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram0_left 0 0 4 6 (-116128698489512) false).map Grid.toRows)
private def box12266_10_gram1_left : Option (Grid 12) := box12266_10_gram1_leftRows.map Grid.ofRows
private theorem box12266_10_gram1_left_eq : splitChild? row12266Orientation.signs box12266_10_gram0_left 0 0 4 6 (-116128698489512) false = box12266_10_gram1_left := by decide +kernel

private def box12266_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram0_left 0 0 4 6 (-116128698489512) true).map Grid.toRows)
private def box12266_10_gram1_right : Option (Grid 12) := box12266_10_gram1_rightRows.map Grid.ofRows
private theorem box12266_10_gram1_right_eq : splitChild? row12266Orientation.signs box12266_10_gram0_left 0 0 4 6 (-116128698489512) true = box12266_10_gram1_right := by decide +kernel

private theorem box12266_10_gram2_run : box12266_10_gram1_left.bind (run row12266Orientation.signs 0 0x0) = box12266_10_gram1_left :=
  run_from_zero row12266Orientation.signs 0 box12266_10_gram1_left

private def box12266_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram1_left 0 0 3 6 (114965182942012) false).map Grid.toRows)
private def box12266_10_gram2_left : Option (Grid 12) := box12266_10_gram2_leftRows.map Grid.ofRows
private theorem box12266_10_gram2_left_eq : splitChild? row12266Orientation.signs box12266_10_gram1_left 0 0 3 6 (114965182942012) false = box12266_10_gram2_left := by decide +kernel

private def box12266_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram1_left 0 0 3 6 (114965182942012) true).map Grid.toRows)
private def box12266_10_gram2_right : Option (Grid 12) := box12266_10_gram2_rightRows.map Grid.ofRows
private theorem box12266_10_gram2_right_eq : splitChild? row12266Orientation.signs box12266_10_gram1_left 0 0 3 6 (114965182942012) true = box12266_10_gram2_right := by decide +kernel

private theorem box12266_10_gram3_run : box12266_10_gram2_left.bind (run row12266Orientation.signs 0 0x0) = box12266_10_gram2_left :=
  run_from_zero row12266Orientation.signs 0 box12266_10_gram2_left

private def box12266_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram2_left 0 0 3 4 (70267208676881) false).map Grid.toRows)
private def box12266_10_gram3_left : Option (Grid 12) := box12266_10_gram3_leftRows.map Grid.ofRows
private theorem box12266_10_gram3_left_eq : splitChild? row12266Orientation.signs box12266_10_gram2_left 0 0 3 4 (70267208676881) false = box12266_10_gram3_left := by decide +kernel

private def box12266_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram2_left 0 0 3 4 (70267208676881) true).map Grid.toRows)
private def box12266_10_gram3_right : Option (Grid 12) := box12266_10_gram3_rightRows.map Grid.ofRows
private theorem box12266_10_gram3_right_eq : splitChild? row12266Orientation.signs box12266_10_gram2_left 0 0 3 4 (70267208676881) true = box12266_10_gram3_right := by decide +kernel

private def box12266_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram3_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_10_gram4_run0 : Option (Grid 12) := box12266_10_gram4_run0Rows.map Grid.ofRows
private theorem box12266_10_gram4_run0_eq : (box12266_10_gram3_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_10_gram4_run0 := by decide +kernel

private theorem box12266_10_gram4_run : box12266_10_gram3_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_10_gram4_run0 :=
  box12266_10_gram4_run0_eq

private def box12266_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram4_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box12266_10_gram4_left : Option (Grid 12) := box12266_10_gram4_leftRows.map Grid.ofRows
private theorem box12266_10_gram4_left_eq : splitChild? row12266Orientation.signs box12266_10_gram4_run0 0 0 4 6 (-161990188302143) false = box12266_10_gram4_left := by decide +kernel

private def box12266_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram4_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box12266_10_gram4_right : Option (Grid 12) := box12266_10_gram4_rightRows.map Grid.ofRows
private theorem box12266_10_gram4_right_eq : splitChild? row12266Orientation.signs box12266_10_gram4_run0 0 0 4 6 (-161990188302143) true = box12266_10_gram4_right := by decide +kernel

private def box12266_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964))).map Grid.toRows)
private def box12266_10_gram5_run0 : Option (Grid 12) := box12266_10_gram5_run0Rows.map Grid.ofRows
private theorem box12266_10_gram5_run0_eq : (box12266_10_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964)) = box12266_10_gram5_run0 := by decide +kernel

private theorem box12266_10_gram5_run : box12266_10_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964) = box12266_10_gram5_run0 :=
  box12266_10_gram5_run0_eq

private def box12266_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram5_run0 0 0 3 6 (69685450903131) false).map Grid.toRows)
private def box12266_10_gram5_left : Option (Grid 12) := box12266_10_gram5_leftRows.map Grid.ofRows
private theorem box12266_10_gram5_left_eq : splitChild? row12266Orientation.signs box12266_10_gram5_run0 0 0 3 6 (69685450903131) false = box12266_10_gram5_left := by decide +kernel

private def box12266_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram5_run0 0 0 3 6 (69685450903131) true).map Grid.toRows)
private def box12266_10_gram5_right : Option (Grid 12) := box12266_10_gram5_rightRows.map Grid.ofRows
private theorem box12266_10_gram5_right_eq : splitChild? row12266Orientation.signs box12266_10_gram5_run0 0 0 3 6 (69685450903131) true = box12266_10_gram5_right := by decide +kernel

private def box12266_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram5_left.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_10_gram6_run0 : Option (Grid 12) := box12266_10_gram6_run0Rows.map Grid.ofRows
private theorem box12266_10_gram6_run0_eq : (box12266_10_gram5_left.bind (run row12266Orientation.signs 1 0xa376)) = box12266_10_gram6_run0 := by decide +kernel

private theorem box12266_10_gram6_run : box12266_10_gram5_left.bind (run row12266Orientation.signs 1 0xa376) = box12266_10_gram6_run0 :=
  box12266_10_gram6_run0_eq

private def box12266_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram6_run0 0 0 3 4 (47336463770565) false).map Grid.toRows)
private def box12266_10_gram6_left : Option (Grid 12) := box12266_10_gram6_leftRows.map Grid.ofRows
private theorem box12266_10_gram6_left_eq : splitChild? row12266Orientation.signs box12266_10_gram6_run0 0 0 3 4 (47336463770565) false = box12266_10_gram6_left := by decide +kernel

private def box12266_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram6_run0 0 0 3 4 (47336463770565) true).map Grid.toRows)
private def box12266_10_gram6_right : Option (Grid 12) := box12266_10_gram6_rightRows.map Grid.ofRows
private theorem box12266_10_gram6_right_eq : splitChild? row12266Orientation.signs box12266_10_gram6_run0 0 0 3 4 (47336463770565) true = box12266_10_gram6_right := by decide +kernel

private def box12266_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram6_left.bind (run row12266Orientation.signs 6 0x63a4a36464a3a364a3949364))).map Grid.toRows)
private def box12266_10_gram7_run0 : Option (Grid 12) := box12266_10_gram7_run0Rows.map Grid.ofRows
private theorem box12266_10_gram7_run0_eq : (box12266_10_gram6_left.bind (run row12266Orientation.signs 6 0x63a4a36464a3a364a3949364)) = box12266_10_gram7_run0 := by decide +kernel

private theorem box12266_10_gram7_run : box12266_10_gram6_left.bind (run row12266Orientation.signs 6 0x63a4a36464a3a364a3949364) = box12266_10_gram7_run0 :=
  box12266_10_gram7_run0_eq

def box12266_10_gram7 : Tree 12 := .close 6 0x63a4a36464a3a364a3949364
private theorem box12266_10_gram7_checked : box12266_10_gram7.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram7_run (by decide +kernel)

private def box12266_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031))).map Grid.toRows)
private def box12266_10_gram8_run0 : Option (Grid 12) := box12266_10_gram8_run0Rows.map Grid.ofRows
private theorem box12266_10_gram8_run0_eq : (box12266_10_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031)) = box12266_10_gram8_run0 := by decide +kernel

private theorem box12266_10_gram8_run : box12266_10_gram6_right.bind (run row12266Orientation.signs 8 0x704374a6a796a9747430706360434031) = box12266_10_gram8_run0 :=
  box12266_10_gram8_run0_eq

def box12266_10_gram8 : Tree 12 := .close 8 0x704374a6a796a9747430706360434031
private theorem box12266_10_gram8_checked : box12266_10_gram8.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram8_run (by decide +kernel)

def box12266_10_gram6 : Tree 12 := .split 1 0xa376 3 4 (47336463770565) box12266_10_gram7 box12266_10_gram8
private theorem box12266_10_gram6_checked : box12266_10_gram6.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram6_run box12266_10_gram6_left_eq box12266_10_gram6_right_eq box12266_10_gram7_checked box12266_10_gram8_checked

private def box12266_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376))).map Grid.toRows)
private def box12266_10_gram9_run0 : Option (Grid 12) := box12266_10_gram9_run0Rows.map Grid.ofRows
private theorem box12266_10_gram9_run0_eq : (box12266_10_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376)) = box12266_10_gram9_run0 := by decide +kernel

private theorem box12266_10_gram9_run : box12266_10_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376) = box12266_10_gram9_run0 :=
  box12266_10_gram9_run0_eq

private def box12266_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram9_run0 0 0 3 4 (47336463770565) false).map Grid.toRows)
private def box12266_10_gram9_left : Option (Grid 12) := box12266_10_gram9_leftRows.map Grid.ofRows
private theorem box12266_10_gram9_left_eq : splitChild? row12266Orientation.signs box12266_10_gram9_run0 0 0 3 4 (47336463770565) false = box12266_10_gram9_left := by decide +kernel

private def box12266_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram9_run0 0 0 3 4 (47336463770565) true).map Grid.toRows)
private def box12266_10_gram9_right : Option (Grid 12) := box12266_10_gram9_rightRows.map Grid.ofRows
private theorem box12266_10_gram9_right_eq : splitChild? row12266Orientation.signs box12266_10_gram9_run0 0 0 3 4 (47336463770565) true = box12266_10_gram9_right := by decide +kernel

private def box12266_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram9_left.bind (run row12266Orientation.signs 10 0x607370436043403143a6a37663a4a39493747431))).map Grid.toRows)
private def box12266_10_gram10_run0 : Option (Grid 12) := box12266_10_gram10_run0Rows.map Grid.ofRows
private theorem box12266_10_gram10_run0_eq : (box12266_10_gram9_left.bind (run row12266Orientation.signs 10 0x607370436043403143a6a37663a4a39493747431)) = box12266_10_gram10_run0 := by decide +kernel

private theorem box12266_10_gram10_run : box12266_10_gram9_left.bind (run row12266Orientation.signs 10 0x607370436043403143a6a37663a4a39493747431) = box12266_10_gram10_run0 :=
  box12266_10_gram10_run0_eq

def box12266_10_gram10 : Tree 12 := .close 10 0x607370436043403143a6a37663a4a39493747431
private theorem box12266_10_gram10_checked : box12266_10_gram10.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram10_run (by decide +kernel)

private def box12266_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram9_right.bind (run row12266Orientation.signs 25 0x42313240213043a64296a37663a432a4927464a342a37263a342a732423132402130427632a472634263a3423240a3944031))).map Grid.toRows)
private def box12266_10_gram11_run0 : Option (Grid 12) := box12266_10_gram11_run0Rows.map Grid.ofRows
private theorem box12266_10_gram11_run0_eq : (box12266_10_gram9_right.bind (run row12266Orientation.signs 25 0x42313240213043a64296a37663a432a4927464a342a37263a342a732423132402130427632a472634263a3423240a3944031)) = box12266_10_gram11_run0 := by decide +kernel

private theorem box12266_10_gram11_run : box12266_10_gram9_right.bind (run row12266Orientation.signs 25 0x42313240213043a64296a37663a432a4927464a342a37263a342a732423132402130427632a472634263a3423240a3944031) = box12266_10_gram11_run0 :=
  box12266_10_gram11_run0_eq

def box12266_10_gram11 : Tree 12 := .close 25 0x42313240213043a64296a37663a432a4927464a342a37263a342a732423132402130427632a472634263a3423240a3944031
private theorem box12266_10_gram11_checked : box12266_10_gram11.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram11_run (by decide +kernel)

def box12266_10_gram9 : Tree 12 := .split 2 0x93a6a376 3 4 (47336463770565) box12266_10_gram10 box12266_10_gram11
private theorem box12266_10_gram9_checked : box12266_10_gram9.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram9_run box12266_10_gram9_left_eq box12266_10_gram9_right_eq box12266_10_gram10_checked box12266_10_gram11_checked

def box12266_10_gram5 : Tree 12 := .split 6 0x429674a692a642a6a796a964 3 6 (69685450903131) box12266_10_gram6 box12266_10_gram9
private theorem box12266_10_gram5_checked : box12266_10_gram5.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram5_run box12266_10_gram5_left_eq box12266_10_gram5_right_eq box12266_10_gram6_checked box12266_10_gram9_checked

private def box12266_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram4_right.bind (run row12266Orientation.signs 9 0xa79474a6a79474a6a79474a6a79474a6a964))).map Grid.toRows)
private def box12266_10_gram12_run0 : Option (Grid 12) := box12266_10_gram12_run0Rows.map Grid.ofRows
private theorem box12266_10_gram12_run0_eq : (box12266_10_gram4_right.bind (run row12266Orientation.signs 9 0xa79474a6a79474a6a79474a6a79474a6a964)) = box12266_10_gram12_run0 := by decide +kernel

private theorem box12266_10_gram12_run : box12266_10_gram4_right.bind (run row12266Orientation.signs 9 0xa79474a6a79474a6a79474a6a79474a6a964) = box12266_10_gram12_run0 :=
  box12266_10_gram12_run0_eq

private def box12266_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram12_run0 0 0 3 6 (69685450903131) false).map Grid.toRows)
private def box12266_10_gram12_left : Option (Grid 12) := box12266_10_gram12_leftRows.map Grid.ofRows
private theorem box12266_10_gram12_left_eq : splitChild? row12266Orientation.signs box12266_10_gram12_run0 0 0 3 6 (69685450903131) false = box12266_10_gram12_left := by decide +kernel

private def box12266_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram12_run0 0 0 3 6 (69685450903131) true).map Grid.toRows)
private def box12266_10_gram12_right : Option (Grid 12) := box12266_10_gram12_rightRows.map Grid.ofRows
private theorem box12266_10_gram12_right_eq : splitChild? row12266Orientation.signs box12266_10_gram12_run0 0 0 3 6 (69685450903131) true = box12266_10_gram12_right := by decide +kernel

private def box12266_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram12_left.bind (run row12266Orientation.signs 15 0x4031437074a6a794407370437430407374a6a79474a6a794743070636043))).map Grid.toRows)
private def box12266_10_gram13_run0 : Option (Grid 12) := box12266_10_gram13_run0Rows.map Grid.ofRows
private theorem box12266_10_gram13_run0_eq : (box12266_10_gram12_left.bind (run row12266Orientation.signs 15 0x4031437074a6a794407370437430407374a6a79474a6a794743070636043)) = box12266_10_gram13_run0 := by decide +kernel

private theorem box12266_10_gram13_run : box12266_10_gram12_left.bind (run row12266Orientation.signs 15 0x4031437074a6a794407370437430407374a6a79474a6a794743070636043) = box12266_10_gram13_run0 :=
  box12266_10_gram13_run0_eq

def box12266_10_gram13 : Tree 12 := .close 15 0x4031437074a6a794407370437430407374a6a79474a6a794743070636043
private theorem box12266_10_gram13_checked : box12266_10_gram13.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram13_run (by decide +kernel)

private def box12266_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram12_right.bind (run row12266Orientation.signs 10 0x43a6a37663a4a39493a643a6a39493a6a376a394))).map Grid.toRows)
private def box12266_10_gram14_run0 : Option (Grid 12) := box12266_10_gram14_run0Rows.map Grid.ofRows
private theorem box12266_10_gram14_run0_eq : (box12266_10_gram12_right.bind (run row12266Orientation.signs 10 0x43a6a37663a4a39493a643a6a39493a6a376a394)) = box12266_10_gram14_run0 := by decide +kernel

private theorem box12266_10_gram14_run : box12266_10_gram12_right.bind (run row12266Orientation.signs 10 0x43a6a37663a4a39493a643a6a39493a6a376a394) = box12266_10_gram14_run0 :=
  box12266_10_gram14_run0_eq

def box12266_10_gram14 : Tree 12 := .close 10 0x43a6a37663a4a39493a643a6a39493a6a376a394
private theorem box12266_10_gram14_checked : box12266_10_gram14.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram14_run (by decide +kernel)

def box12266_10_gram12 : Tree 12 := .split 9 0xa79474a6a79474a6a79474a6a79474a6a964 3 6 (69685450903131) box12266_10_gram13 box12266_10_gram14
private theorem box12266_10_gram12_checked : box12266_10_gram12.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram12_run box12266_10_gram12_left_eq box12266_10_gram12_right_eq box12266_10_gram13_checked box12266_10_gram14_checked

def box12266_10_gram4 : Tree 12 := .split 2 0x74314031 4 6 (-161990188302143) box12266_10_gram5 box12266_10_gram12
private theorem box12266_10_gram4_checked : box12266_10_gram4.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram4_run box12266_10_gram4_left_eq box12266_10_gram4_right_eq box12266_10_gram5_checked box12266_10_gram12_checked

private def box12266_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram3_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_10_gram15_run0 : Option (Grid 12) := box12266_10_gram15_run0Rows.map Grid.ofRows
private theorem box12266_10_gram15_run0_eq : (box12266_10_gram3_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_10_gram15_run0 := by decide +kernel

private theorem box12266_10_gram15_run : box12266_10_gram3_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_10_gram15_run0 :=
  box12266_10_gram15_run0_eq

private def box12266_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram15_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box12266_10_gram15_left : Option (Grid 12) := box12266_10_gram15_leftRows.map Grid.ofRows
private theorem box12266_10_gram15_left_eq : splitChild? row12266Orientation.signs box12266_10_gram15_run0 0 0 4 6 (-161990188302143) false = box12266_10_gram15_left := by decide +kernel

private def box12266_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram15_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box12266_10_gram15_right : Option (Grid 12) := box12266_10_gram15_rightRows.map Grid.ofRows
private theorem box12266_10_gram15_right_eq : splitChild? row12266Orientation.signs box12266_10_gram15_run0 0 0 4 6 (-161990188302143) true = box12266_10_gram15_right := by decide +kernel

private def box12266_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram15_left.bind (run row12266Orientation.signs 7 0x21303240429674a692a642a6a964))).map Grid.toRows)
private def box12266_10_gram16_run0 : Option (Grid 12) := box12266_10_gram16_run0Rows.map Grid.ofRows
private theorem box12266_10_gram16_run0_eq : (box12266_10_gram15_left.bind (run row12266Orientation.signs 7 0x21303240429674a692a642a6a964)) = box12266_10_gram16_run0 := by decide +kernel

private theorem box12266_10_gram16_run : box12266_10_gram15_left.bind (run row12266Orientation.signs 7 0x21303240429674a692a642a6a964) = box12266_10_gram16_run0 :=
  box12266_10_gram16_run0_eq

private def box12266_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram16_run0 0 0 3 6 (69685450903131) false).map Grid.toRows)
private def box12266_10_gram16_left : Option (Grid 12) := box12266_10_gram16_leftRows.map Grid.ofRows
private theorem box12266_10_gram16_left_eq : splitChild? row12266Orientation.signs box12266_10_gram16_run0 0 0 3 6 (69685450903131) false = box12266_10_gram16_left := by decide +kernel

private def box12266_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram16_run0 0 0 3 6 (69685450903131) true).map Grid.toRows)
private def box12266_10_gram16_right : Option (Grid 12) := box12266_10_gram16_rightRows.map Grid.ofRows
private theorem box12266_10_gram16_right_eq : splitChild? row12266Orientation.signs box12266_10_gram16_run0 0 0 3 6 (69685450903131) true = box12266_10_gram16_right := by decide +kernel

private theorem box12266_10_gram17_run : box12266_10_gram16_left.bind (run row12266Orientation.signs 0 0x0) = box12266_10_gram16_left :=
  run_from_zero row12266Orientation.signs 0 box12266_10_gram16_left

private def box12266_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram16_left 0 0 3 4 (93197953583196) false).map Grid.toRows)
private def box12266_10_gram17_left : Option (Grid 12) := box12266_10_gram17_leftRows.map Grid.ofRows
private theorem box12266_10_gram17_left_eq : splitChild? row12266Orientation.signs box12266_10_gram16_left 0 0 3 4 (93197953583196) false = box12266_10_gram17_left := by decide +kernel

private def box12266_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram16_left 0 0 3 4 (93197953583196) true).map Grid.toRows)
private def box12266_10_gram17_right : Option (Grid 12) := box12266_10_gram17_rightRows.map Grid.ofRows
private theorem box12266_10_gram17_right_eq : splitChild? row12266Orientation.signs box12266_10_gram16_left 0 0 3 4 (93197953583196) true = box12266_10_gram17_right := by decide +kernel

private def box12266_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram17_left.bind (run row12266Orientation.signs 32 0x74a6a74242313240213074a672634263a74242313240213074a672634263a74242313240213074a6726342634231324021304231a7213240a1402130a07672634263a0424231a7213240a1402130a07672634263a04260324231324074302130426370636043423140313240))).map Grid.toRows)
private def box12266_10_gram18_run0 : Option (Grid 12) := box12266_10_gram18_run0Rows.map Grid.ofRows
private theorem box12266_10_gram18_run0_eq : (box12266_10_gram17_left.bind (run row12266Orientation.signs 32 0x74a6a74242313240213074a672634263a74242313240213074a672634263a74242313240213074a6726342634231324021304231a7213240a1402130a07672634263a0424231a7213240a1402130a07672634263a04260324231324074302130426370636043423140313240)) = box12266_10_gram18_run0 := by decide +kernel

private def box12266_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram18_run0.bind (run row12266Orientation.signs 22 0x74a6a74242313240213074a672634263a74242313240213074a672634263a74242313240213074a672634263))).map Grid.toRows)
private def box12266_10_gram18_run32 : Option (Grid 12) := box12266_10_gram18_run32Rows.map Grid.ofRows
private theorem box12266_10_gram18_run32_eq : (box12266_10_gram18_run0.bind (run row12266Orientation.signs 22 0x74a6a74242313240213074a672634263a74242313240213074a672634263a74242313240213074a672634263)) = box12266_10_gram18_run32 := by decide +kernel

private theorem box12266_10_gram18_run : box12266_10_gram17_left.bind (run row12266Orientation.signs 54 0x74a6a74242313240213074a672634263a74242313240213074a672634263a74242313240213074a6726342634231324021304231a7213240a1402130a07672634263a0424231a7213240a1402130a07672634263a04260324231324074302130426370636043423140313240) = box12266_10_gram18_run32 :=
  run_from_eq row12266Orientation.signs 32 22 0x74a6a74242313240213074a672634263a74242313240213074a672634263a74242313240213074a6726342634231324021304231a7213240a1402130a07672634263a0424231a7213240a1402130a07672634263a04260324231324074302130426370636043423140313240 box12266_10_gram18_run0_eq (box12266_10_gram18_run32_eq)

private def box12266_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram18_run32 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box12266_10_gram18_left : Option (Grid 12) := box12266_10_gram18_leftRows.map Grid.ofRows
private theorem box12266_10_gram18_left_eq : splitChild? row12266Orientation.signs box12266_10_gram18_run32 0 0 4 6 (-184920933208459) false = box12266_10_gram18_left := by decide +kernel

private def box12266_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram18_run32 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box12266_10_gram18_right : Option (Grid 12) := box12266_10_gram18_rightRows.map Grid.ofRows
private theorem box12266_10_gram18_right_eq : splitChild? row12266Orientation.signs box12266_10_gram18_run32 0 0 4 6 (-184920933208459) true = box12266_10_gram18_right := by decide +kernel

private def box12266_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram18_left.bind (run row12266Orientation.signs 16 0x907470649073607370439062743074a693749274936470636043a74242312130))).map Grid.toRows)
private def box12266_10_gram19_run0 : Option (Grid 12) := box12266_10_gram19_run0Rows.map Grid.ofRows
private theorem box12266_10_gram19_run0_eq : (box12266_10_gram18_left.bind (run row12266Orientation.signs 16 0x907470649073607370439062743074a693749274936470636043a74242312130)) = box12266_10_gram19_run0 := by decide +kernel

private theorem box12266_10_gram19_run : box12266_10_gram18_left.bind (run row12266Orientation.signs 16 0x907470649073607370439062743074a693749274936470636043a74242312130) = box12266_10_gram19_run0 :=
  box12266_10_gram19_run0_eq

def box12266_10_gram19 : Tree 12 := .close 16 0x907470649073607370439062743074a693749274936470636043a74242312130
private theorem box12266_10_gram19_checked : box12266_10_gram19.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram19_run (by decide +kernel)

private def box12266_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram18_right.bind (run row12266Orientation.signs 11 0x706260424271724172313240214074a6a794a9644263))).map Grid.toRows)
private def box12266_10_gram20_run0 : Option (Grid 12) := box12266_10_gram20_run0Rows.map Grid.ofRows
private theorem box12266_10_gram20_run0_eq : (box12266_10_gram18_right.bind (run row12266Orientation.signs 11 0x706260424271724172313240214074a6a794a9644263)) = box12266_10_gram20_run0 := by decide +kernel

private theorem box12266_10_gram20_run : box12266_10_gram18_right.bind (run row12266Orientation.signs 11 0x706260424271724172313240214074a6a794a9644263) = box12266_10_gram20_run0 :=
  box12266_10_gram20_run0_eq

def box12266_10_gram20 : Tree 12 := .close 11 0x706260424271724172313240214074a6a794a9644263
private theorem box12266_10_gram20_checked : box12266_10_gram20.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram20_run (by decide +kernel)

def box12266_10_gram18 : Tree 12 := .split 54 0x74a6a74242313240213074a672634263a74242313240213074a672634263a74242313240213074a6726342634231324021304231a7213240a1402130a07672634263a0424231a7213240a1402130a07672634263a04260324231324074302130426370636043423140313240 4 6 (-184920933208459) box12266_10_gram19 box12266_10_gram20
private theorem box12266_10_gram18_checked : box12266_10_gram18.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram18_run box12266_10_gram18_left_eq box12266_10_gram18_right_eq box12266_10_gram19_checked box12266_10_gram20_checked

private def box12266_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram17_right.bind (run row12266Orientation.signs 32 0xa073a0437043a372a342a7327240743074a64296a076709492749062a74274a64296927472634231a7213240a14074302130431074a64296a07692747263426342314031a7213240a14074302130431074a6a07672634263a342a042603242314031a7213240a140214021304310a0767263426370636043a04260324231403132402130431042634231403132404310a39442314031))).map Grid.toRows)
private def box12266_10_gram21_run0 : Option (Grid 12) := box12266_10_gram21_run0Rows.map Grid.ofRows
private theorem box12266_10_gram21_run0_eq : (box12266_10_gram17_right.bind (run row12266Orientation.signs 32 0xa073a0437043a372a342a7327240743074a64296a076709492749062a74274a64296927472634231a7213240a14074302130431074a64296a07692747263426342314031a7213240a14074302130431074a6a07672634263a342a042603242314031a7213240a140214021304310a0767263426370636043a04260324231403132402130431042634231403132404310a39442314031)) = box12266_10_gram21_run0 := by decide +kernel

private def box12266_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram21_run0.bind (run row12266Orientation.signs 32 0xa073a0437043a372a342a7327240743074a64296a076709492749062a74274a64296927472634231a7213240a14074302130431074a64296a07692747263426342314031a7213240a14074302130431074a6a0767263))).map Grid.toRows)
private def box12266_10_gram21_run32 : Option (Grid 12) := box12266_10_gram21_run32Rows.map Grid.ofRows
private theorem box12266_10_gram21_run32_eq : (box12266_10_gram21_run0.bind (run row12266Orientation.signs 32 0xa073a0437043a372a342a7327240743074a64296a076709492749062a74274a64296927472634231a7213240a14074302130431074a64296a07692747263426342314031a7213240a14074302130431074a6a0767263)) = box12266_10_gram21_run32 := by decide +kernel

private def box12266_10_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram21_run32.bind (run row12266Orientation.signs 11 0xa073a0437043a372a342a7327240743074a64296a076))).map Grid.toRows)
private def box12266_10_gram21_run64 : Option (Grid 12) := box12266_10_gram21_run64Rows.map Grid.ofRows
private theorem box12266_10_gram21_run64_eq : (box12266_10_gram21_run32.bind (run row12266Orientation.signs 11 0xa073a0437043a372a342a7327240743074a64296a076)) = box12266_10_gram21_run64 := by decide +kernel

private theorem box12266_10_gram21_run : box12266_10_gram17_right.bind (run row12266Orientation.signs 75 0xa073a0437043a372a342a7327240743074a64296a076709492749062a74274a64296927472634231a7213240a14074302130431074a64296a07692747263426342314031a7213240a14074302130431074a6a07672634263a342a042603242314031a7213240a140214021304310a0767263426370636043a04260324231403132402130431042634231403132404310a39442314031) = box12266_10_gram21_run64 :=
  run_from_eq row12266Orientation.signs 32 43 0xa073a0437043a372a342a7327240743074a64296a076709492749062a74274a64296927472634231a7213240a14074302130431074a64296a07692747263426342314031a7213240a14074302130431074a6a07672634263a342a042603242314031a7213240a140214021304310a0767263426370636043a04260324231403132402130431042634231403132404310a39442314031 box12266_10_gram21_run0_eq (run_from_eq row12266Orientation.signs 32 11 0xa073a0437043a372a342a7327240743074a64296a076709492749062a74274a64296927472634231a7213240a14074302130431074a64296a07692747263426342314031a7213240a14074302130431074a6a0767263 box12266_10_gram21_run32_eq (box12266_10_gram21_run64_eq))

def box12266_10_gram21 : Tree 12 := .close 75 0xa073a0437043a372a342a7327240743074a64296a076709492749062a74274a64296927472634231a7213240a14074302130431074a64296a07692747263426342314031a7213240a14074302130431074a6a07672634263a342a042603242314031a7213240a140214021304310a0767263426370636043a04260324231403132402130431042634231403132404310a39442314031
private theorem box12266_10_gram21_checked : box12266_10_gram21.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram21_run (by decide +kernel)

def box12266_10_gram17 : Tree 12 := .split 0 0x0 3 4 (93197953583196) box12266_10_gram18 box12266_10_gram21
private theorem box12266_10_gram17_checked : box12266_10_gram17.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram17_run box12266_10_gram17_left_eq box12266_10_gram17_right_eq box12266_10_gram18_checked box12266_10_gram21_checked

private def box12266_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram16_right.bind (run row12266Orientation.signs 11 0x4231324042312130324042313240a396a37642767263))).map Grid.toRows)
private def box12266_10_gram22_run0 : Option (Grid 12) := box12266_10_gram22_run0Rows.map Grid.ofRows
private theorem box12266_10_gram22_run0_eq : (box12266_10_gram16_right.bind (run row12266Orientation.signs 11 0x4231324042312130324042313240a396a37642767263)) = box12266_10_gram22_run0 := by decide +kernel

private theorem box12266_10_gram22_run : box12266_10_gram16_right.bind (run row12266Orientation.signs 11 0x4231324042312130324042313240a396a37642767263) = box12266_10_gram22_run0 :=
  box12266_10_gram22_run0_eq

private def box12266_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram22_run0 0 0 3 4 (93197953583196) false).map Grid.toRows)
private def box12266_10_gram22_left : Option (Grid 12) := box12266_10_gram22_leftRows.map Grid.ofRows
private theorem box12266_10_gram22_left_eq : splitChild? row12266Orientation.signs box12266_10_gram22_run0 0 0 3 4 (93197953583196) false = box12266_10_gram22_left := by decide +kernel

private def box12266_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram22_run0 0 0 3 4 (93197953583196) true).map Grid.toRows)
private def box12266_10_gram22_right : Option (Grid 12) := box12266_10_gram22_rightRows.map Grid.ofRows
private theorem box12266_10_gram22_right_eq : splitChild? row12266Orientation.signs box12266_10_gram22_run0 0 0 3 4 (93197953583196) true = box12266_10_gram22_right := by decide +kernel

private def box12266_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram22_left.bind (run row12266Orientation.signs 17 0x4320429632a4927492a342a374a693a6a376a73232407263a3424231403132402130))).map Grid.toRows)
private def box12266_10_gram23_run0 : Option (Grid 12) := box12266_10_gram23_run0Rows.map Grid.ofRows
private theorem box12266_10_gram23_run0_eq : (box12266_10_gram22_left.bind (run row12266Orientation.signs 17 0x4320429632a4927492a342a374a693a6a376a73232407263a3424231403132402130)) = box12266_10_gram23_run0 := by decide +kernel

private theorem box12266_10_gram23_run : box12266_10_gram22_left.bind (run row12266Orientation.signs 17 0x4320429632a4927492a342a374a693a6a376a73232407263a3424231403132402130) = box12266_10_gram23_run0 :=
  box12266_10_gram23_run0_eq

def box12266_10_gram23 : Tree 12 := .close 17 0x4320429632a4927492a342a374a693a6a376a73232407263a3424231403132402130
private theorem box12266_10_gram23_checked : box12266_10_gram23.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram23_run (by decide +kernel)

private def box12266_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram22_right.bind (run row12266Orientation.signs 26 0xa342324043104296a376927442a3a732743240313240431074a6a376a342a73242314031324043107263a3424231403132402130))).map Grid.toRows)
private def box12266_10_gram24_run0 : Option (Grid 12) := box12266_10_gram24_run0Rows.map Grid.ofRows
private theorem box12266_10_gram24_run0_eq : (box12266_10_gram22_right.bind (run row12266Orientation.signs 26 0xa342324043104296a376927442a3a732743240313240431074a6a376a342a73242314031324043107263a3424231403132402130)) = box12266_10_gram24_run0 := by decide +kernel

private theorem box12266_10_gram24_run : box12266_10_gram22_right.bind (run row12266Orientation.signs 26 0xa342324043104296a376927442a3a732743240313240431074a6a376a342a73242314031324043107263a3424231403132402130) = box12266_10_gram24_run0 :=
  box12266_10_gram24_run0_eq

def box12266_10_gram24 : Tree 12 := .close 26 0xa342324043104296a376927442a3a732743240313240431074a6a376a342a73242314031324043107263a3424231403132402130
private theorem box12266_10_gram24_checked : box12266_10_gram24.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram24_run (by decide +kernel)

def box12266_10_gram22 : Tree 12 := .split 11 0x4231324042312130324042313240a396a37642767263 3 4 (93197953583196) box12266_10_gram23 box12266_10_gram24
private theorem box12266_10_gram22_checked : box12266_10_gram22.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram22_run box12266_10_gram22_left_eq box12266_10_gram22_right_eq box12266_10_gram23_checked box12266_10_gram24_checked

def box12266_10_gram16 : Tree 12 := .split 7 0x21303240429674a692a642a6a964 3 6 (69685450903131) box12266_10_gram17 box12266_10_gram22
private theorem box12266_10_gram16_checked : box12266_10_gram16.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram16_run box12266_10_gram16_left_eq box12266_10_gram16_right_eq box12266_10_gram17_checked box12266_10_gram22_checked

private def box12266_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram15_right.bind (run row12266Orientation.signs 2 0x74a6a964))).map Grid.toRows)
private def box12266_10_gram25_run0 : Option (Grid 12) := box12266_10_gram25_run0Rows.map Grid.ofRows
private theorem box12266_10_gram25_run0_eq : (box12266_10_gram15_right.bind (run row12266Orientation.signs 2 0x74a6a964)) = box12266_10_gram25_run0 := by decide +kernel

private theorem box12266_10_gram25_run : box12266_10_gram15_right.bind (run row12266Orientation.signs 2 0x74a6a964) = box12266_10_gram25_run0 :=
  box12266_10_gram25_run0_eq

private def box12266_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram25_run0 0 0 3 6 (69685450903131) false).map Grid.toRows)
private def box12266_10_gram25_left : Option (Grid 12) := box12266_10_gram25_leftRows.map Grid.ofRows
private theorem box12266_10_gram25_left_eq : splitChild? row12266Orientation.signs box12266_10_gram25_run0 0 0 3 6 (69685450903131) false = box12266_10_gram25_left := by decide +kernel

private def box12266_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram25_run0 0 0 3 6 (69685450903131) true).map Grid.toRows)
private def box12266_10_gram25_right : Option (Grid 12) := box12266_10_gram25_rightRows.map Grid.ofRows
private theorem box12266_10_gram25_right_eq : splitChild? row12266Orientation.signs box12266_10_gram25_run0 0 0 3 6 (69685450903131) true = box12266_10_gram25_right := by decide +kernel

private def box12266_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram25_left.bind (run row12266Orientation.signs 8 0x70646073704374a6a794743070636043))).map Grid.toRows)
private def box12266_10_gram26_run0 : Option (Grid 12) := box12266_10_gram26_run0Rows.map Grid.ofRows
private theorem box12266_10_gram26_run0_eq : (box12266_10_gram25_left.bind (run row12266Orientation.signs 8 0x70646073704374a6a794743070636043)) = box12266_10_gram26_run0 := by decide +kernel

private theorem box12266_10_gram26_run : box12266_10_gram25_left.bind (run row12266Orientation.signs 8 0x70646073704374a6a794743070636043) = box12266_10_gram26_run0 :=
  box12266_10_gram26_run0_eq

def box12266_10_gram26 : Tree 12 := .close 8 0x70646073704374a6a794743070636043
private theorem box12266_10_gram26_checked : box12266_10_gram26.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram26_run (by decide +kernel)

private theorem box12266_10_gram27_run : box12266_10_gram25_right.bind (run row12266Orientation.signs 0 0x0) = box12266_10_gram25_right :=
  run_from_zero row12266Orientation.signs 0 box12266_10_gram25_right

private def box12266_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram25_right 0 0 3 4 (93197953583196) false).map Grid.toRows)
private def box12266_10_gram27_left : Option (Grid 12) := box12266_10_gram27_leftRows.map Grid.ofRows
private theorem box12266_10_gram27_left_eq : splitChild? row12266Orientation.signs box12266_10_gram25_right 0 0 3 4 (93197953583196) false = box12266_10_gram27_left := by decide +kernel

private def box12266_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram25_right 0 0 3 4 (93197953583196) true).map Grid.toRows)
private def box12266_10_gram27_right : Option (Grid 12) := box12266_10_gram27_rightRows.map Grid.ofRows
private theorem box12266_10_gram27_right_eq : splitChild? row12266Orientation.signs box12266_10_gram25_right 0 0 3 4 (93197953583196) true = box12266_10_gram27_right := by decide +kernel

private def box12266_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram27_left.bind (run row12266Orientation.signs 3 0xa39474314031))).map Grid.toRows)
private def box12266_10_gram28_run0 : Option (Grid 12) := box12266_10_gram28_run0Rows.map Grid.ofRows
private theorem box12266_10_gram28_run0_eq : (box12266_10_gram27_left.bind (run row12266Orientation.signs 3 0xa39474314031)) = box12266_10_gram28_run0 := by decide +kernel

private theorem box12266_10_gram28_run : box12266_10_gram27_left.bind (run row12266Orientation.signs 3 0xa39474314031) = box12266_10_gram28_run0 :=
  box12266_10_gram28_run0_eq

private def box12266_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram28_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box12266_10_gram28_left : Option (Grid 12) := box12266_10_gram28_leftRows.map Grid.ofRows
private theorem box12266_10_gram28_left_eq : splitChild? row12266Orientation.signs box12266_10_gram28_run0 0 0 4 6 (-139059443395828) false = box12266_10_gram28_left := by decide +kernel

private def box12266_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram28_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box12266_10_gram28_right : Option (Grid 12) := box12266_10_gram28_rightRows.map Grid.ofRows
private theorem box12266_10_gram28_right_eq : splitChild? row12266Orientation.signs box12266_10_gram28_run0 0 0 4 6 (-139059443395828) true = box12266_10_gram28_right := by decide +kernel

private def box12266_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram28_left.bind (run row12266Orientation.signs 20 0x4032423142a03270217072403240214072304296a0766073a0437043324074a692a6a7964296a964))).map Grid.toRows)
private def box12266_10_gram29_run0 : Option (Grid 12) := box12266_10_gram29_run0Rows.map Grid.ofRows
private theorem box12266_10_gram29_run0_eq : (box12266_10_gram28_left.bind (run row12266Orientation.signs 20 0x4032423142a03270217072403240214072304296a0766073a0437043324074a692a6a7964296a964)) = box12266_10_gram29_run0 := by decide +kernel

private theorem box12266_10_gram29_run : box12266_10_gram28_left.bind (run row12266Orientation.signs 20 0x4032423142a03270217072403240214072304296a0766073a0437043324074a692a6a7964296a964) = box12266_10_gram29_run0 :=
  box12266_10_gram29_run0_eq

def box12266_10_gram29 : Tree 12 := .close 20 0x4032423142a03270217072403240214072304296a0766073a0437043324074a692a6a7964296a964
private theorem box12266_10_gram29_checked : box12266_10_gram29.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram29_run (by decide +kernel)

private def box12266_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram28_right.bind (run row12266Orientation.signs 7 0x40737063634074a6a794a9646043))).map Grid.toRows)
private def box12266_10_gram30_run0 : Option (Grid 12) := box12266_10_gram30_run0Rows.map Grid.ofRows
private theorem box12266_10_gram30_run0_eq : (box12266_10_gram28_right.bind (run row12266Orientation.signs 7 0x40737063634074a6a794a9646043)) = box12266_10_gram30_run0 := by decide +kernel

private theorem box12266_10_gram30_run : box12266_10_gram28_right.bind (run row12266Orientation.signs 7 0x40737063634074a6a794a9646043) = box12266_10_gram30_run0 :=
  box12266_10_gram30_run0_eq

def box12266_10_gram30 : Tree 12 := .close 7 0x40737063634074a6a794a9646043
private theorem box12266_10_gram30_checked : box12266_10_gram30.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram30_run (by decide +kernel)

def box12266_10_gram28 : Tree 12 := .split 3 0xa39474314031 4 6 (-139059443395828) box12266_10_gram29 box12266_10_gram30
private theorem box12266_10_gram28_checked : box12266_10_gram28.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram28_run box12266_10_gram28_left_eq box12266_10_gram28_right_eq box12266_10_gram29_checked box12266_10_gram30_checked

private def box12266_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram27_right.bind (run row12266Orientation.signs 3 0x403143104031))).map Grid.toRows)
private def box12266_10_gram31_run0 : Option (Grid 12) := box12266_10_gram31_run0Rows.map Grid.ofRows
private theorem box12266_10_gram31_run0_eq : (box12266_10_gram27_right.bind (run row12266Orientation.signs 3 0x403143104031)) = box12266_10_gram31_run0 := by decide +kernel

private theorem box12266_10_gram31_run : box12266_10_gram27_right.bind (run row12266Orientation.signs 3 0x403143104031) = box12266_10_gram31_run0 :=
  box12266_10_gram31_run0_eq

private def box12266_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram31_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box12266_10_gram31_left : Option (Grid 12) := box12266_10_gram31_leftRows.map Grid.ofRows
private theorem box12266_10_gram31_left_eq : splitChild? row12266Orientation.signs box12266_10_gram31_run0 0 0 4 6 (-139059443395828) false = box12266_10_gram31_left := by decide +kernel

private def box12266_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram31_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box12266_10_gram31_right : Option (Grid 12) := box12266_10_gram31_rightRows.map Grid.ofRows
private theorem box12266_10_gram31_right_eq : splitChild? row12266Orientation.signs box12266_10_gram31_run0 0 0 4 6 (-139059443395828) true = box12266_10_gram31_right := by decide +kernel

private def box12266_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram31_left.bind (run row12266Orientation.signs 25 0xa076a064607370436043a0427042743260324231324021304296726332404310421074a692a6a7964296a964743140314310))).map Grid.toRows)
private def box12266_10_gram32_run0 : Option (Grid 12) := box12266_10_gram32_run0Rows.map Grid.ofRows
private theorem box12266_10_gram32_run0_eq : (box12266_10_gram31_left.bind (run row12266Orientation.signs 25 0xa076a064607370436043a0427042743260324231324021304296726332404310421074a692a6a7964296a964743140314310)) = box12266_10_gram32_run0 := by decide +kernel

private theorem box12266_10_gram32_run : box12266_10_gram31_left.bind (run row12266Orientation.signs 25 0xa076a064607370436043a0427042743260324231324021304296726332404310421074a692a6a7964296a964743140314310) = box12266_10_gram32_run0 :=
  box12266_10_gram32_run0_eq

def box12266_10_gram32 : Tree 12 := .close 25 0xa076a064607370436043a0427042743260324231324021304296726332404310421074a692a6a7964296a964743140314310
private theorem box12266_10_gram32_checked : box12266_10_gram32.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram32_run (by decide +kernel)

private def box12266_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram31_right.bind (run row12266Orientation.signs 3 0x634060434310))).map Grid.toRows)
private def box12266_10_gram33_run0 : Option (Grid 12) := box12266_10_gram33_run0Rows.map Grid.ofRows
private theorem box12266_10_gram33_run0_eq : (box12266_10_gram31_right.bind (run row12266Orientation.signs 3 0x634060434310)) = box12266_10_gram33_run0 := by decide +kernel

private theorem box12266_10_gram33_run : box12266_10_gram31_right.bind (run row12266Orientation.signs 3 0x634060434310) = box12266_10_gram33_run0 :=
  box12266_10_gram33_run0_eq

def box12266_10_gram33 : Tree 12 := .close 3 0x634060434310
private theorem box12266_10_gram33_checked : box12266_10_gram33.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram33_run (by decide +kernel)

def box12266_10_gram31 : Tree 12 := .split 3 0x403143104031 4 6 (-139059443395828) box12266_10_gram32 box12266_10_gram33
private theorem box12266_10_gram31_checked : box12266_10_gram31.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram31_run box12266_10_gram31_left_eq box12266_10_gram31_right_eq box12266_10_gram32_checked box12266_10_gram33_checked

def box12266_10_gram27 : Tree 12 := .split 0 0x0 3 4 (93197953583196) box12266_10_gram28 box12266_10_gram31
private theorem box12266_10_gram27_checked : box12266_10_gram27.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram27_run box12266_10_gram27_left_eq box12266_10_gram27_right_eq box12266_10_gram28_checked box12266_10_gram31_checked

def box12266_10_gram25 : Tree 12 := .split 2 0x74a6a964 3 6 (69685450903131) box12266_10_gram26 box12266_10_gram27
private theorem box12266_10_gram25_checked : box12266_10_gram25.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram25_run box12266_10_gram25_left_eq box12266_10_gram25_right_eq box12266_10_gram26_checked box12266_10_gram27_checked

def box12266_10_gram15 : Tree 12 := .split 1 0x4031 4 6 (-161990188302143) box12266_10_gram16 box12266_10_gram25
private theorem box12266_10_gram15_checked : box12266_10_gram15.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram15_run box12266_10_gram15_left_eq box12266_10_gram15_right_eq box12266_10_gram16_checked box12266_10_gram25_checked

def box12266_10_gram3 : Tree 12 := .split 0 0x0 3 4 (70267208676881) box12266_10_gram4 box12266_10_gram15
private theorem box12266_10_gram3_checked : box12266_10_gram3.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram3_run box12266_10_gram3_left_eq box12266_10_gram3_right_eq box12266_10_gram4_checked box12266_10_gram15_checked

private def box12266_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram2_right.bind (run row12266Orientation.signs 2 0xa3769376))).map Grid.toRows)
private def box12266_10_gram34_run0 : Option (Grid 12) := box12266_10_gram34_run0Rows.map Grid.ofRows
private theorem box12266_10_gram34_run0_eq : (box12266_10_gram2_right.bind (run row12266Orientation.signs 2 0xa3769376)) = box12266_10_gram34_run0 := by decide +kernel

private theorem box12266_10_gram34_run : box12266_10_gram2_right.bind (run row12266Orientation.signs 2 0xa3769376) = box12266_10_gram34_run0 :=
  box12266_10_gram34_run0_eq

private def box12266_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram34_run0 0 0 3 4 (70267208676881) false).map Grid.toRows)
private def box12266_10_gram34_left : Option (Grid 12) := box12266_10_gram34_leftRows.map Grid.ofRows
private theorem box12266_10_gram34_left_eq : splitChild? row12266Orientation.signs box12266_10_gram34_run0 0 0 3 4 (70267208676881) false = box12266_10_gram34_left := by decide +kernel

private def box12266_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram34_run0 0 0 3 4 (70267208676881) true).map Grid.toRows)
private def box12266_10_gram34_right : Option (Grid 12) := box12266_10_gram34_rightRows.map Grid.ofRows
private theorem box12266_10_gram34_right_eq : splitChild? row12266Orientation.signs box12266_10_gram34_run0 0 0 3 4 (70267208676881) true = box12266_10_gram34_right := by decide +kernel

private def box12266_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram34_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_10_gram35_run0 : Option (Grid 12) := box12266_10_gram35_run0Rows.map Grid.ofRows
private theorem box12266_10_gram35_run0_eq : (box12266_10_gram34_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_10_gram35_run0 := by decide +kernel

private theorem box12266_10_gram35_run : box12266_10_gram34_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_10_gram35_run0 :=
  box12266_10_gram35_run0_eq

private def box12266_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram35_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box12266_10_gram35_left : Option (Grid 12) := box12266_10_gram35_leftRows.map Grid.ofRows
private theorem box12266_10_gram35_left_eq : splitChild? row12266Orientation.signs box12266_10_gram35_run0 0 0 4 6 (-161990188302143) false = box12266_10_gram35_left := by decide +kernel

private def box12266_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram35_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box12266_10_gram35_right : Option (Grid 12) := box12266_10_gram35_rightRows.map Grid.ofRows
private theorem box12266_10_gram35_right_eq : splitChild? row12266Orientation.signs box12266_10_gram35_run0 0 0 4 6 (-161990188302143) true = box12266_10_gram35_right := by decide +kernel

private def box12266_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram35_left.bind (run row12266Orientation.signs 9 0xa39493a64296a37674a692a6a7966394a964))).map Grid.toRows)
private def box12266_10_gram36_run0 : Option (Grid 12) := box12266_10_gram36_run0Rows.map Grid.ofRows
private theorem box12266_10_gram36_run0_eq : (box12266_10_gram35_left.bind (run row12266Orientation.signs 9 0xa39493a64296a37674a692a6a7966394a964)) = box12266_10_gram36_run0 := by decide +kernel

private theorem box12266_10_gram36_run : box12266_10_gram35_left.bind (run row12266Orientation.signs 9 0xa39493a64296a37674a692a6a7966394a964) = box12266_10_gram36_run0 :=
  box12266_10_gram36_run0_eq

private def box12266_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram36_run0 0 0 3 6 (154896429028324) false).map Grid.toRows)
private def box12266_10_gram36_left : Option (Grid 12) := box12266_10_gram36_leftRows.map Grid.ofRows
private theorem box12266_10_gram36_left_eq : splitChild? row12266Orientation.signs box12266_10_gram36_run0 0 0 3 6 (154896429028324) false = box12266_10_gram36_left := by decide +kernel

private def box12266_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram36_run0 0 0 3 6 (154896429028324) true).map Grid.toRows)
private def box12266_10_gram36_right : Option (Grid 12) := box12266_10_gram36_rightRows.map Grid.ofRows
private theorem box12266_10_gram36_right_eq : splitChild? row12266Orientation.signs box12266_10_gram36_run0 0 0 3 6 (154896429028324) true = box12266_10_gram36_right := by decide +kernel

private def box12266_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram36_left.bind (run row12266Orientation.signs 32 0x714343a27142743242717241742142302130321072a932a974a693a6a7964296a37692a3a7937263a943a342213093a6a396429632a492a3a94393a6a37642767263))).map Grid.toRows)
private def box12266_10_gram37_run0 : Option (Grid 12) := box12266_10_gram37_run0Rows.map Grid.ofRows
private theorem box12266_10_gram37_run0_eq : (box12266_10_gram36_left.bind (run row12266Orientation.signs 32 0x714343a27142743242717241742142302130321072a932a974a693a6a7964296a37692a3a7937263a943a342213093a6a396429632a492a3a94393a6a37642767263)) = box12266_10_gram37_run0 := by decide +kernel

private def box12266_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram37_run0.bind (run row12266Orientation.signs 1 0x7143))).map Grid.toRows)
private def box12266_10_gram37_run32 : Option (Grid 12) := box12266_10_gram37_run32Rows.map Grid.ofRows
private theorem box12266_10_gram37_run32_eq : (box12266_10_gram37_run0.bind (run row12266Orientation.signs 1 0x7143)) = box12266_10_gram37_run32 := by decide +kernel

private theorem box12266_10_gram37_run : box12266_10_gram36_left.bind (run row12266Orientation.signs 33 0x714343a27142743242717241742142302130321072a932a974a693a6a7964296a37692a3a7937263a943a342213093a6a396429632a492a3a94393a6a37642767263) = box12266_10_gram37_run32 :=
  run_from_eq row12266Orientation.signs 32 1 0x714343a27142743242717241742142302130321072a932a974a693a6a7964296a37692a3a7937263a943a342213093a6a396429632a492a3a94393a6a37642767263 box12266_10_gram37_run0_eq (box12266_10_gram37_run32_eq)

def box12266_10_gram37 : Tree 12 := .close 33 0x714343a27142743242717241742142302130321072a932a974a693a6a7964296a37692a3a7937263a943a342213093a6a396429632a492a3a94393a6a37642767263
private theorem box12266_10_gram37_checked : box12266_10_gram37.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram37_run (by decide +kernel)

private def box12266_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram36_right.bind (run row12266Orientation.signs 7 0xa396a376a974a793749393a6a376))).map Grid.toRows)
private def box12266_10_gram38_run0 : Option (Grid 12) := box12266_10_gram38_run0Rows.map Grid.ofRows
private theorem box12266_10_gram38_run0_eq : (box12266_10_gram36_right.bind (run row12266Orientation.signs 7 0xa396a376a974a793749393a6a376)) = box12266_10_gram38_run0 := by decide +kernel

private theorem box12266_10_gram38_run : box12266_10_gram36_right.bind (run row12266Orientation.signs 7 0xa396a376a974a793749393a6a376) = box12266_10_gram38_run0 :=
  box12266_10_gram38_run0_eq

def box12266_10_gram38 : Tree 12 := .close 7 0xa396a376a974a793749393a6a376
private theorem box12266_10_gram38_checked : box12266_10_gram38.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram38_run (by decide +kernel)

def box12266_10_gram36 : Tree 12 := .split 9 0xa39493a64296a37674a692a6a7966394a964 3 6 (154896429028324) box12266_10_gram37 box12266_10_gram38
private theorem box12266_10_gram36_checked : box12266_10_gram36.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram36_run box12266_10_gram36_left_eq box12266_10_gram36_right_eq box12266_10_gram37_checked box12266_10_gram38_checked

private def box12266_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram35_right.bind (run row12266Orientation.signs 17 0xa794a394a19474a693a6a376a794a39474a6a79474a6a79474a6a794914374a6a964))).map Grid.toRows)
private def box12266_10_gram39_run0 : Option (Grid 12) := box12266_10_gram39_run0Rows.map Grid.ofRows
private theorem box12266_10_gram39_run0_eq : (box12266_10_gram35_right.bind (run row12266Orientation.signs 17 0xa794a394a19474a693a6a376a794a39474a6a79474a6a79474a6a794914374a6a964)) = box12266_10_gram39_run0 := by decide +kernel

private theorem box12266_10_gram39_run : box12266_10_gram35_right.bind (run row12266Orientation.signs 17 0xa794a394a19474a693a6a376a794a39474a6a79474a6a79474a6a794914374a6a964) = box12266_10_gram39_run0 :=
  box12266_10_gram39_run0_eq

private def box12266_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram39_run0 0 0 3 6 (160244914980893) false).map Grid.toRows)
private def box12266_10_gram39_left : Option (Grid 12) := box12266_10_gram39_leftRows.map Grid.ofRows
private theorem box12266_10_gram39_left_eq : splitChild? row12266Orientation.signs box12266_10_gram39_run0 0 0 3 6 (160244914980893) false = box12266_10_gram39_left := by decide +kernel

private def box12266_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram39_run0 0 0 3 6 (160244914980893) true).map Grid.toRows)
private def box12266_10_gram39_right : Option (Grid 12) := box12266_10_gram39_rightRows.map Grid.ofRows
private theorem box12266_10_gram39_right_eq : splitChild? row12266Orientation.signs box12266_10_gram39_run0 0 0 3 6 (160244914980893) true = box12266_10_gram39_right := by decide +kernel

private def box12266_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram39_left.bind (run row12266Orientation.signs 11 0x64a343a6a37663a4a794a394a96464a393a643a6a376))).map Grid.toRows)
private def box12266_10_gram40_run0 : Option (Grid 12) := box12266_10_gram40_run0Rows.map Grid.ofRows
private theorem box12266_10_gram40_run0_eq : (box12266_10_gram39_left.bind (run row12266Orientation.signs 11 0x64a343a6a37663a4a794a394a96464a393a643a6a376)) = box12266_10_gram40_run0 := by decide +kernel

private theorem box12266_10_gram40_run : box12266_10_gram39_left.bind (run row12266Orientation.signs 11 0x64a343a6a37663a4a794a394a96464a393a643a6a376) = box12266_10_gram40_run0 :=
  box12266_10_gram40_run0_eq

def box12266_10_gram40 : Tree 12 := .close 11 0x64a343a6a37663a4a794a394a96464a393a643a6a376
private theorem box12266_10_gram40_checked : box12266_10_gram40.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram40_run (by decide +kernel)

private def box12266_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram39_right.bind (run row12266Orientation.signs 18 0xa973a9439743a73272613210439774a693a6a376a3947263a7216130213093a632766083))).map Grid.toRows)
private def box12266_10_gram41_run0 : Option (Grid 12) := box12266_10_gram41_run0Rows.map Grid.ofRows
private theorem box12266_10_gram41_run0_eq : (box12266_10_gram39_right.bind (run row12266Orientation.signs 18 0xa973a9439743a73272613210439774a693a6a376a3947263a7216130213093a632766083)) = box12266_10_gram41_run0 := by decide +kernel

private theorem box12266_10_gram41_run : box12266_10_gram39_right.bind (run row12266Orientation.signs 18 0xa973a9439743a73272613210439774a693a6a376a3947263a7216130213093a632766083) = box12266_10_gram41_run0 :=
  box12266_10_gram41_run0_eq

def box12266_10_gram41 : Tree 12 := .close 18 0xa973a9439743a73272613210439774a693a6a376a3947263a7216130213093a632766083
private theorem box12266_10_gram41_checked : box12266_10_gram41.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram41_run (by decide +kernel)

def box12266_10_gram39 : Tree 12 := .split 17 0xa794a394a19474a693a6a376a794a39474a6a79474a6a79474a6a794914374a6a964 3 6 (160244914980893) box12266_10_gram40 box12266_10_gram41
private theorem box12266_10_gram39_checked : box12266_10_gram39.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram39_run box12266_10_gram39_left_eq box12266_10_gram39_right_eq box12266_10_gram40_checked box12266_10_gram41_checked

def box12266_10_gram35 : Tree 12 := .split 2 0x74314031 4 6 (-161990188302143) box12266_10_gram36 box12266_10_gram39
private theorem box12266_10_gram35_checked : box12266_10_gram35.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram35_run box12266_10_gram35_left_eq box12266_10_gram35_right_eq box12266_10_gram36_checked box12266_10_gram39_checked

private def box12266_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram34_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_10_gram42_run0 : Option (Grid 12) := box12266_10_gram42_run0Rows.map Grid.ofRows
private theorem box12266_10_gram42_run0_eq : (box12266_10_gram34_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_10_gram42_run0 := by decide +kernel

private theorem box12266_10_gram42_run : box12266_10_gram34_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_10_gram42_run0 :=
  box12266_10_gram42_run0_eq

private def box12266_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram42_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box12266_10_gram42_left : Option (Grid 12) := box12266_10_gram42_leftRows.map Grid.ofRows
private theorem box12266_10_gram42_left_eq : splitChild? row12266Orientation.signs box12266_10_gram42_run0 0 0 4 6 (-161990188302143) false = box12266_10_gram42_left := by decide +kernel

private def box12266_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram42_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box12266_10_gram42_right : Option (Grid 12) := box12266_10_gram42_rightRows.map Grid.ofRows
private theorem box12266_10_gram42_right_eq : splitChild? row12266Orientation.signs box12266_10_gram42_run0 0 0 4 6 (-161990188302143) true = box12266_10_gram42_right := by decide +kernel

private def box12266_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram42_left.bind (run row12266Orientation.signs 21 0x42313240213042313240213042313240213042313240213042633240429692a642a6a796a3966394a964))).map Grid.toRows)
private def box12266_10_gram43_run0 : Option (Grid 12) := box12266_10_gram43_run0Rows.map Grid.ofRows
private theorem box12266_10_gram43_run0_eq : (box12266_10_gram42_left.bind (run row12266Orientation.signs 21 0x42313240213042313240213042313240213042313240213042633240429692a642a6a796a3966394a964)) = box12266_10_gram43_run0 := by decide +kernel

private theorem box12266_10_gram43_run : box12266_10_gram42_left.bind (run row12266Orientation.signs 21 0x42313240213042313240213042313240213042313240213042633240429692a642a6a796a3966394a964) = box12266_10_gram43_run0 :=
  box12266_10_gram43_run0_eq

private def box12266_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram43_run0 0 0 3 6 (150742449647525) false).map Grid.toRows)
private def box12266_10_gram43_left : Option (Grid 12) := box12266_10_gram43_leftRows.map Grid.ofRows
private theorem box12266_10_gram43_left_eq : splitChild? row12266Orientation.signs box12266_10_gram43_run0 0 0 3 6 (150742449647525) false = box12266_10_gram43_left := by decide +kernel

private def box12266_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram43_run0 0 0 3 6 (150742449647525) true).map Grid.toRows)
private def box12266_10_gram43_right : Option (Grid 12) := box12266_10_gram43_rightRows.map Grid.ofRows
private theorem box12266_10_gram43_right_eq : splitChild? row12266Orientation.signs box12266_10_gram43_run0 0 0 3 6 (150742449647525) true = box12266_10_gram43_right := by decide +kernel

private def box12266_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram43_left.bind (run row12266Orientation.signs 29 0x3276729442a3a24343a2a3427432427132402130742074a64296a37692a372634263a732324093a64296a376927672637063a342423132402130))).map Grid.toRows)
private def box12266_10_gram44_run0 : Option (Grid 12) := box12266_10_gram44_run0Rows.map Grid.ofRows
private theorem box12266_10_gram44_run0_eq : (box12266_10_gram43_left.bind (run row12266Orientation.signs 29 0x3276729442a3a24343a2a3427432427132402130742074a64296a37692a372634263a732324093a64296a376927672637063a342423132402130)) = box12266_10_gram44_run0 := by decide +kernel

private theorem box12266_10_gram44_run : box12266_10_gram43_left.bind (run row12266Orientation.signs 29 0x3276729442a3a24343a2a3427432427132402130742074a64296a37692a372634263a732324093a64296a376927672637063a342423132402130) = box12266_10_gram44_run0 :=
  box12266_10_gram44_run0_eq

def box12266_10_gram44 : Tree 12 := .close 29 0x3276729442a3a24343a2a3427432427132402130742074a64296a37692a372634263a732324093a64296a376927672637063a342423132402130
private theorem box12266_10_gram44_checked : box12266_10_gram44.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram44_run (by decide +kernel)

private def box12266_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram43_right.bind (run row12266Orientation.signs 13 0x93424231324042302130432093a64296a3769276327672634263))).map Grid.toRows)
private def box12266_10_gram45_run0 : Option (Grid 12) := box12266_10_gram45_run0Rows.map Grid.ofRows
private theorem box12266_10_gram45_run0_eq : (box12266_10_gram43_right.bind (run row12266Orientation.signs 13 0x93424231324042302130432093a64296a3769276327672634263)) = box12266_10_gram45_run0 := by decide +kernel

private theorem box12266_10_gram45_run : box12266_10_gram43_right.bind (run row12266Orientation.signs 13 0x93424231324042302130432093a64296a3769276327672634263) = box12266_10_gram45_run0 :=
  box12266_10_gram45_run0_eq

def box12266_10_gram45 : Tree 12 := .close 13 0x93424231324042302130432093a64296a3769276327672634263
private theorem box12266_10_gram45_checked : box12266_10_gram45.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram45_run (by decide +kernel)

def box12266_10_gram43 : Tree 12 := .split 21 0x42313240213042313240213042313240213042313240213042633240429692a642a6a796a3966394a964 3 6 (150742449647525) box12266_10_gram44 box12266_10_gram45
private theorem box12266_10_gram43_checked : box12266_10_gram43.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram43_run box12266_10_gram43_left_eq box12266_10_gram43_right_eq box12266_10_gram44_checked box12266_10_gram45_checked

private def box12266_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram42_right.bind (run row12266Orientation.signs 5 0x914374a693a6a394a964))).map Grid.toRows)
private def box12266_10_gram46_run0 : Option (Grid 12) := box12266_10_gram46_run0Rows.map Grid.ofRows
private theorem box12266_10_gram46_run0_eq : (box12266_10_gram42_right.bind (run row12266Orientation.signs 5 0x914374a693a6a394a964)) = box12266_10_gram46_run0 := by decide +kernel

private theorem box12266_10_gram46_run : box12266_10_gram42_right.bind (run row12266Orientation.signs 5 0x914374a693a6a394a964) = box12266_10_gram46_run0 :=
  box12266_10_gram46_run0_eq

private def box12266_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram46_run0 0 0 3 6 (160244914980893) false).map Grid.toRows)
private def box12266_10_gram46_left : Option (Grid 12) := box12266_10_gram46_leftRows.map Grid.ofRows
private theorem box12266_10_gram46_left_eq : splitChild? row12266Orientation.signs box12266_10_gram46_run0 0 0 3 6 (160244914980893) false = box12266_10_gram46_left := by decide +kernel

private def box12266_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram46_run0 0 0 3 6 (160244914980893) true).map Grid.toRows)
private def box12266_10_gram46_right : Option (Grid 12) := box12266_10_gram46_rightRows.map Grid.ofRows
private theorem box12266_10_gram46_right_eq : splitChild? row12266Orientation.signs box12266_10_gram46_run0 0 0 3 6 (160244914980893) true = box12266_10_gram46_right := by decide +kernel

private def box12266_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram46_left.bind (run row12266Orientation.signs 4 0x93a6a37672637063))).map Grid.toRows)
private def box12266_10_gram47_run0 : Option (Grid 12) := box12266_10_gram47_run0Rows.map Grid.ofRows
private theorem box12266_10_gram47_run0_eq : (box12266_10_gram46_left.bind (run row12266Orientation.signs 4 0x93a6a37672637063)) = box12266_10_gram47_run0 := by decide +kernel

private theorem box12266_10_gram47_run : box12266_10_gram46_left.bind (run row12266Orientation.signs 4 0x93a6a37672637063) = box12266_10_gram47_run0 :=
  box12266_10_gram47_run0_eq

private def box12266_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram47_run0 0 0 3 4 (93197953583196) false).map Grid.toRows)
private def box12266_10_gram47_left : Option (Grid 12) := box12266_10_gram47_leftRows.map Grid.ofRows
private theorem box12266_10_gram47_left_eq : splitChild? row12266Orientation.signs box12266_10_gram47_run0 0 0 3 4 (93197953583196) false = box12266_10_gram47_left := by decide +kernel

private def box12266_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram47_run0 0 0 3 4 (93197953583196) true).map Grid.toRows)
private def box12266_10_gram47_right : Option (Grid 12) := box12266_10_gram47_rightRows.map Grid.ofRows
private theorem box12266_10_gram47_right_eq : splitChild? row12266Orientation.signs box12266_10_gram47_run0 0 0 3 4 (93197953583196) true = box12266_10_gram47_right := by decide +kernel

private def box12266_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram47_left.bind (run row12266Orientation.signs 3 0x421074314031))).map Grid.toRows)
private def box12266_10_gram48_run0 : Option (Grid 12) := box12266_10_gram48_run0Rows.map Grid.ofRows
private theorem box12266_10_gram48_run0_eq : (box12266_10_gram47_left.bind (run row12266Orientation.signs 3 0x421074314031)) = box12266_10_gram48_run0 := by decide +kernel

private theorem box12266_10_gram48_run : box12266_10_gram47_left.bind (run row12266Orientation.signs 3 0x421074314031) = box12266_10_gram48_run0 :=
  box12266_10_gram48_run0_eq

private def box12266_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram48_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box12266_10_gram48_left : Option (Grid 12) := box12266_10_gram48_leftRows.map Grid.ofRows
private theorem box12266_10_gram48_left_eq : splitChild? row12266Orientation.signs box12266_10_gram48_run0 0 0 4 6 (-139059443395828) false = box12266_10_gram48_left := by decide +kernel

private def box12266_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram48_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box12266_10_gram48_right : Option (Grid 12) := box12266_10_gram48_rightRows.map Grid.ofRows
private theorem box12266_10_gram48_right_eq : splitChild? row12266Orientation.signs box12266_10_gram48_run0 0 0 4 6 (-139059443395828) true = box12266_10_gram48_right := by decide +kernel

private def box12266_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram48_left.bind (run row12266Orientation.signs 11 0x74204296427672637043324074a692a6a7964296a964))).map Grid.toRows)
private def box12266_10_gram49_run0 : Option (Grid 12) := box12266_10_gram49_run0Rows.map Grid.ofRows
private theorem box12266_10_gram49_run0_eq : (box12266_10_gram48_left.bind (run row12266Orientation.signs 11 0x74204296427672637043324074a692a6a7964296a964)) = box12266_10_gram49_run0 := by decide +kernel

private theorem box12266_10_gram49_run : box12266_10_gram48_left.bind (run row12266Orientation.signs 11 0x74204296427672637043324074a692a6a7964296a964) = box12266_10_gram49_run0 :=
  box12266_10_gram49_run0_eq

def box12266_10_gram49 : Tree 12 := .close 11 0x74204296427672637043324074a692a6a7964296a964
private theorem box12266_10_gram49_checked : box12266_10_gram49.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram49_run (by decide +kernel)

private def box12266_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram48_right.bind (run row12266Orientation.signs 18 0x7042703242317240324021402130429692a37043324074a693a64296a376a794a394a964))).map Grid.toRows)
private def box12266_10_gram50_run0 : Option (Grid 12) := box12266_10_gram50_run0Rows.map Grid.ofRows
private theorem box12266_10_gram50_run0_eq : (box12266_10_gram48_right.bind (run row12266Orientation.signs 18 0x7042703242317240324021402130429692a37043324074a693a64296a376a794a394a964)) = box12266_10_gram50_run0 := by decide +kernel

private theorem box12266_10_gram50_run : box12266_10_gram48_right.bind (run row12266Orientation.signs 18 0x7042703242317240324021402130429692a37043324074a693a64296a376a794a394a964) = box12266_10_gram50_run0 :=
  box12266_10_gram50_run0_eq

def box12266_10_gram50 : Tree 12 := .close 18 0x7042703242317240324021402130429692a37043324074a693a64296a376a794a394a964
private theorem box12266_10_gram50_checked : box12266_10_gram50.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram50_run (by decide +kernel)

def box12266_10_gram48 : Tree 12 := .split 3 0x421074314031 4 6 (-139059443395828) box12266_10_gram49 box12266_10_gram50
private theorem box12266_10_gram48_checked : box12266_10_gram48.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram47_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram48_run box12266_10_gram48_left_eq box12266_10_gram48_right_eq box12266_10_gram49_checked box12266_10_gram50_checked

private def box12266_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram47_right.bind (run row12266Orientation.signs 23 0x743272403240742074a6429672639243a73242313240213042969276a39472633240431042104296927140319143))).map Grid.toRows)
private def box12266_10_gram51_run0 : Option (Grid 12) := box12266_10_gram51_run0Rows.map Grid.ofRows
private theorem box12266_10_gram51_run0_eq : (box12266_10_gram47_right.bind (run row12266Orientation.signs 23 0x743272403240742074a6429672639243a73242313240213042969276a39472633240431042104296927140319143)) = box12266_10_gram51_run0 := by decide +kernel

private theorem box12266_10_gram51_run : box12266_10_gram47_right.bind (run row12266Orientation.signs 23 0x743272403240742074a6429672639243a73242313240213042969276a39472633240431042104296927140319143) = box12266_10_gram51_run0 :=
  box12266_10_gram51_run0_eq

def box12266_10_gram51 : Tree 12 := .close 23 0x743272403240742074a6429672639243a73242313240213042969276a39472633240431042104296927140319143
private theorem box12266_10_gram51_checked : box12266_10_gram51.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram51_run (by decide +kernel)

def box12266_10_gram47 : Tree 12 := .split 4 0x93a6a37672637063 3 4 (93197953583196) box12266_10_gram48 box12266_10_gram51
private theorem box12266_10_gram47_checked : box12266_10_gram47.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram47_run box12266_10_gram47_left_eq box12266_10_gram47_right_eq box12266_10_gram48_checked box12266_10_gram51_checked

private def box12266_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram46_right.bind (run row12266Orientation.signs 5 0x43204296927121303276))).map Grid.toRows)
private def box12266_10_gram52_run0 : Option (Grid 12) := box12266_10_gram52_run0Rows.map Grid.ofRows
private theorem box12266_10_gram52_run0_eq : (box12266_10_gram46_right.bind (run row12266Orientation.signs 5 0x43204296927121303276)) = box12266_10_gram52_run0 := by decide +kernel

private theorem box12266_10_gram52_run : box12266_10_gram46_right.bind (run row12266Orientation.signs 5 0x43204296927121303276) = box12266_10_gram52_run0 :=
  box12266_10_gram52_run0_eq

def box12266_10_gram52 : Tree 12 := .close 5 0x43204296927121303276
private theorem box12266_10_gram52_checked : box12266_10_gram52.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram52_run (by decide +kernel)

def box12266_10_gram46 : Tree 12 := .split 5 0x914374a693a6a394a964 3 6 (160244914980893) box12266_10_gram47 box12266_10_gram52
private theorem box12266_10_gram46_checked : box12266_10_gram46.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram46_run box12266_10_gram46_left_eq box12266_10_gram46_right_eq box12266_10_gram47_checked box12266_10_gram52_checked

def box12266_10_gram42 : Tree 12 := .split 1 0x4031 4 6 (-161990188302143) box12266_10_gram43 box12266_10_gram46
private theorem box12266_10_gram42_checked : box12266_10_gram42.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram42_run box12266_10_gram42_left_eq box12266_10_gram42_right_eq box12266_10_gram43_checked box12266_10_gram46_checked

def box12266_10_gram34 : Tree 12 := .split 2 0xa3769376 3 4 (70267208676881) box12266_10_gram35 box12266_10_gram42
private theorem box12266_10_gram34_checked : box12266_10_gram34.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram34_run box12266_10_gram34_left_eq box12266_10_gram34_right_eq box12266_10_gram35_checked box12266_10_gram42_checked

def box12266_10_gram2 : Tree 12 := .split 0 0x0 3 6 (114965182942012) box12266_10_gram3 box12266_10_gram34
private theorem box12266_10_gram2_checked : box12266_10_gram2.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram2_run box12266_10_gram2_left_eq box12266_10_gram2_right_eq box12266_10_gram3_checked box12266_10_gram34_checked

private def box12266_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram1_right.bind (run row12266Orientation.signs 3 0x42a67496a964))).map Grid.toRows)
private def box12266_10_gram53_run0 : Option (Grid 12) := box12266_10_gram53_run0Rows.map Grid.ofRows
private theorem box12266_10_gram53_run0_eq : (box12266_10_gram1_right.bind (run row12266Orientation.signs 3 0x42a67496a964)) = box12266_10_gram53_run0 := by decide +kernel

private theorem box12266_10_gram53_run : box12266_10_gram1_right.bind (run row12266Orientation.signs 3 0x42a67496a964) = box12266_10_gram53_run0 :=
  box12266_10_gram53_run0_eq

private def box12266_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram53_run0 0 0 3 6 (114965182942012) false).map Grid.toRows)
private def box12266_10_gram53_left : Option (Grid 12) := box12266_10_gram53_leftRows.map Grid.ofRows
private theorem box12266_10_gram53_left_eq : splitChild? row12266Orientation.signs box12266_10_gram53_run0 0 0 3 6 (114965182942012) false = box12266_10_gram53_left := by decide +kernel

private def box12266_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram53_run0 0 0 3 6 (114965182942012) true).map Grid.toRows)
private def box12266_10_gram53_right : Option (Grid 12) := box12266_10_gram53_rightRows.map Grid.ofRows
private theorem box12266_10_gram53_right_eq : splitChild? row12266Orientation.signs box12266_10_gram53_run0 0 0 3 6 (114965182942012) true = box12266_10_gram53_right := by decide +kernel

private theorem box12266_10_gram54_run : box12266_10_gram53_left.bind (run row12266Orientation.signs 0 0x0) = box12266_10_gram53_left :=
  run_from_zero row12266Orientation.signs 0 box12266_10_gram53_left

private def box12266_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram53_left 0 0 3 4 (70267208676881) false).map Grid.toRows)
private def box12266_10_gram54_left : Option (Grid 12) := box12266_10_gram54_leftRows.map Grid.ofRows
private theorem box12266_10_gram54_left_eq : splitChild? row12266Orientation.signs box12266_10_gram53_left 0 0 3 4 (70267208676881) false = box12266_10_gram54_left := by decide +kernel

private def box12266_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram53_left 0 0 3 4 (70267208676881) true).map Grid.toRows)
private def box12266_10_gram54_right : Option (Grid 12) := box12266_10_gram54_rightRows.map Grid.ofRows
private theorem box12266_10_gram54_right_eq : splitChild? row12266Orientation.signs box12266_10_gram53_left 0 0 3 4 (70267208676881) true = box12266_10_gram54_right := by decide +kernel

private def box12266_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram54_left.bind (run row12266Orientation.signs 3 0xa79474314031))).map Grid.toRows)
private def box12266_10_gram55_run0 : Option (Grid 12) := box12266_10_gram55_run0Rows.map Grid.ofRows
private theorem box12266_10_gram55_run0_eq : (box12266_10_gram54_left.bind (run row12266Orientation.signs 3 0xa79474314031)) = box12266_10_gram55_run0 := by decide +kernel

private theorem box12266_10_gram55_run : box12266_10_gram54_left.bind (run row12266Orientation.signs 3 0xa79474314031) = box12266_10_gram55_run0 :=
  box12266_10_gram55_run0_eq

private def box12266_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram55_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box12266_10_gram55_left : Option (Grid 12) := box12266_10_gram55_leftRows.map Grid.ofRows
private theorem box12266_10_gram55_left_eq : splitChild? row12266Orientation.signs box12266_10_gram55_run0 0 0 4 6 (-70267208676881) false = box12266_10_gram55_left := by decide +kernel

private def box12266_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram55_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box12266_10_gram55_right : Option (Grid 12) := box12266_10_gram55_rightRows.map Grid.ofRows
private theorem box12266_10_gram55_right_eq : splitChild? row12266Orientation.signs box12266_10_gram55_run0 0 0 4 6 (-70267208676881) true = box12266_10_gram55_right := by decide +kernel

private def box12266_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram55_left.bind (run row12266Orientation.signs 5 0x74939341917474a691a4))).map Grid.toRows)
private def box12266_10_gram56_run0 : Option (Grid 12) := box12266_10_gram56_run0Rows.map Grid.ofRows
private theorem box12266_10_gram56_run0_eq : (box12266_10_gram55_left.bind (run row12266Orientation.signs 5 0x74939341917474a691a4)) = box12266_10_gram56_run0 := by decide +kernel

private theorem box12266_10_gram56_run : box12266_10_gram55_left.bind (run row12266Orientation.signs 5 0x74939341917474a691a4) = box12266_10_gram56_run0 :=
  box12266_10_gram56_run0_eq

def box12266_10_gram56 : Tree 12 := .close 5 0x74939341917474a691a4
private theorem box12266_10_gram56_checked : box12266_10_gram56.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram56_run (by decide +kernel)

private def box12266_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram55_right.bind (run row12266Orientation.signs 4 0x6073704374966043))).map Grid.toRows)
private def box12266_10_gram57_run0 : Option (Grid 12) := box12266_10_gram57_run0Rows.map Grid.ofRows
private theorem box12266_10_gram57_run0_eq : (box12266_10_gram55_right.bind (run row12266Orientation.signs 4 0x6073704374966043)) = box12266_10_gram57_run0 := by decide +kernel

private theorem box12266_10_gram57_run : box12266_10_gram55_right.bind (run row12266Orientation.signs 4 0x6073704374966043) = box12266_10_gram57_run0 :=
  box12266_10_gram57_run0_eq

def box12266_10_gram57 : Tree 12 := .close 4 0x6073704374966043
private theorem box12266_10_gram57_checked : box12266_10_gram57.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram57_run (by decide +kernel)

def box12266_10_gram55 : Tree 12 := .split 3 0xa79474314031 4 6 (-70267208676881) box12266_10_gram56 box12266_10_gram57
private theorem box12266_10_gram55_checked : box12266_10_gram55.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram55_run box12266_10_gram55_left_eq box12266_10_gram55_right_eq box12266_10_gram56_checked box12266_10_gram57_checked

private def box12266_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram54_right.bind (run row12266Orientation.signs 7 0x3240421021303240421060434031))).map Grid.toRows)
private def box12266_10_gram58_run0 : Option (Grid 12) := box12266_10_gram58_run0Rows.map Grid.ofRows
private theorem box12266_10_gram58_run0_eq : (box12266_10_gram54_right.bind (run row12266Orientation.signs 7 0x3240421021303240421060434031)) = box12266_10_gram58_run0 := by decide +kernel

private theorem box12266_10_gram58_run : box12266_10_gram54_right.bind (run row12266Orientation.signs 7 0x3240421021303240421060434031) = box12266_10_gram58_run0 :=
  box12266_10_gram58_run0_eq

private def box12266_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram58_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box12266_10_gram58_left : Option (Grid 12) := box12266_10_gram58_leftRows.map Grid.ofRows
private theorem box12266_10_gram58_left_eq : splitChild? row12266Orientation.signs box12266_10_gram58_run0 0 0 4 6 (-70267208676881) false = box12266_10_gram58_left := by decide +kernel

private def box12266_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram58_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box12266_10_gram58_right : Option (Grid 12) := box12266_10_gram58_rightRows.map Grid.ofRows
private theorem box12266_10_gram58_right_eq : splitChild? row12266Orientation.signs box12266_10_gram58_run0 0 0 4 6 (-70267208676881) true = box12266_10_gram58_right := by decide +kernel

private theorem box12266_10_gram59_run : box12266_10_gram58_left.bind (run row12266Orientation.signs 0 0x0) = box12266_10_gram58_left :=
  run_from_zero row12266Orientation.signs 0 box12266_10_gram58_left

private def box12266_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram58_left 0 0 3 6 (69685450903131) false).map Grid.toRows)
private def box12266_10_gram59_left : Option (Grid 12) := box12266_10_gram59_leftRows.map Grid.ofRows
private theorem box12266_10_gram59_left_eq : splitChild? row12266Orientation.signs box12266_10_gram58_left 0 0 3 6 (69685450903131) false = box12266_10_gram59_left := by decide +kernel

private def box12266_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram58_left 0 0 3 6 (69685450903131) true).map Grid.toRows)
private def box12266_10_gram59_right : Option (Grid 12) := box12266_10_gram59_rightRows.map Grid.ofRows
private theorem box12266_10_gram59_right_eq : splitChild? row12266Orientation.signs box12266_10_gram58_left 0 0 3 6 (69685450903131) true = box12266_10_gram59_right := by decide +kernel

private def box12266_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram59_left.bind (run row12266Orientation.signs 2 0x43204263))).map Grid.toRows)
private def box12266_10_gram60_run0 : Option (Grid 12) := box12266_10_gram60_run0Rows.map Grid.ofRows
private theorem box12266_10_gram60_run0_eq : (box12266_10_gram59_left.bind (run row12266Orientation.signs 2 0x43204263)) = box12266_10_gram60_run0 := by decide +kernel

private theorem box12266_10_gram60_run : box12266_10_gram59_left.bind (run row12266Orientation.signs 2 0x43204263) = box12266_10_gram60_run0 :=
  box12266_10_gram60_run0_eq

def box12266_10_gram60 : Tree 12 := .close 2 0x43204263
private theorem box12266_10_gram60_checked : box12266_10_gram60.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram59_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram60_run (by decide +kernel)

private def box12266_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram59_right.bind (run row12266Orientation.signs 8 0x64324231436063403240432042636043))).map Grid.toRows)
private def box12266_10_gram61_run0 : Option (Grid 12) := box12266_10_gram61_run0Rows.map Grid.ofRows
private theorem box12266_10_gram61_run0_eq : (box12266_10_gram59_right.bind (run row12266Orientation.signs 8 0x64324231436063403240432042636043)) = box12266_10_gram61_run0 := by decide +kernel

private theorem box12266_10_gram61_run : box12266_10_gram59_right.bind (run row12266Orientation.signs 8 0x64324231436063403240432042636043) = box12266_10_gram61_run0 :=
  box12266_10_gram61_run0_eq

def box12266_10_gram61 : Tree 12 := .close 8 0x64324231436063403240432042636043
private theorem box12266_10_gram61_checked : box12266_10_gram61.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram61_run (by decide +kernel)

def box12266_10_gram59 : Tree 12 := .split 0 0x0 3 6 (69685450903131) box12266_10_gram60 box12266_10_gram61
private theorem box12266_10_gram59_checked : box12266_10_gram59.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram59_run box12266_10_gram59_left_eq box12266_10_gram59_right_eq box12266_10_gram60_checked box12266_10_gram61_checked

private def box12266_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram58_right.bind (run row12266Orientation.signs 3 0x406360326340))).map Grid.toRows)
private def box12266_10_gram62_run0 : Option (Grid 12) := box12266_10_gram62_run0Rows.map Grid.ofRows
private theorem box12266_10_gram62_run0_eq : (box12266_10_gram58_right.bind (run row12266Orientation.signs 3 0x406360326340)) = box12266_10_gram62_run0 := by decide +kernel

private theorem box12266_10_gram62_run : box12266_10_gram58_right.bind (run row12266Orientation.signs 3 0x406360326340) = box12266_10_gram62_run0 :=
  box12266_10_gram62_run0_eq

def box12266_10_gram62 : Tree 12 := .close 3 0x406360326340
private theorem box12266_10_gram62_checked : box12266_10_gram62.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram62_run (by decide +kernel)

def box12266_10_gram58 : Tree 12 := .split 7 0x3240421021303240421060434031 4 6 (-70267208676881) box12266_10_gram59 box12266_10_gram62
private theorem box12266_10_gram58_checked : box12266_10_gram58.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram58_run box12266_10_gram58_left_eq box12266_10_gram58_right_eq box12266_10_gram59_checked box12266_10_gram62_checked

def box12266_10_gram54 : Tree 12 := .split 0 0x0 3 4 (70267208676881) box12266_10_gram55 box12266_10_gram58
private theorem box12266_10_gram54_checked : box12266_10_gram54.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram54_run box12266_10_gram54_left_eq box12266_10_gram54_right_eq box12266_10_gram55_checked box12266_10_gram58_checked

private def box12266_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram53_right.bind (run row12266Orientation.signs 1 0x9376))).map Grid.toRows)
private def box12266_10_gram63_run0 : Option (Grid 12) := box12266_10_gram63_run0Rows.map Grid.ofRows
private theorem box12266_10_gram63_run0_eq : (box12266_10_gram53_right.bind (run row12266Orientation.signs 1 0x9376)) = box12266_10_gram63_run0 := by decide +kernel

private theorem box12266_10_gram63_run : box12266_10_gram53_right.bind (run row12266Orientation.signs 1 0x9376) = box12266_10_gram63_run0 :=
  box12266_10_gram63_run0_eq

private def box12266_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram63_run0 0 0 3 4 (70267208676881) false).map Grid.toRows)
private def box12266_10_gram63_left : Option (Grid 12) := box12266_10_gram63_leftRows.map Grid.ofRows
private theorem box12266_10_gram63_left_eq : splitChild? row12266Orientation.signs box12266_10_gram63_run0 0 0 3 4 (70267208676881) false = box12266_10_gram63_left := by decide +kernel

private def box12266_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram63_run0 0 0 3 4 (70267208676881) true).map Grid.toRows)
private def box12266_10_gram63_right : Option (Grid 12) := box12266_10_gram63_rightRows.map Grid.ofRows
private theorem box12266_10_gram63_right_eq : splitChild? row12266Orientation.signs box12266_10_gram63_run0 0 0 3 4 (70267208676881) true = box12266_10_gram63_right := by decide +kernel

private def box12266_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram63_left.bind (run row12266Orientation.signs 17 0x63a4a3946394936464a36493639793a4a39493a6a376639493a4a376a794a3947431))).map Grid.toRows)
private def box12266_10_gram64_run0 : Option (Grid 12) := box12266_10_gram64_run0Rows.map Grid.ofRows
private theorem box12266_10_gram64_run0_eq : (box12266_10_gram63_left.bind (run row12266Orientation.signs 17 0x63a4a3946394936464a36493639793a4a39493a6a376639493a4a376a794a3947431)) = box12266_10_gram64_run0 := by decide +kernel

private theorem box12266_10_gram64_run : box12266_10_gram63_left.bind (run row12266Orientation.signs 17 0x63a4a3946394936464a36493639793a4a39493a6a376639493a4a376a794a3947431) = box12266_10_gram64_run0 :=
  box12266_10_gram64_run0_eq

def box12266_10_gram64 : Tree 12 := .close 17 0x63a4a3946394936464a36493639793a4a39493a6a376639493a4a376a794a3947431
private theorem box12266_10_gram64_checked : box12266_10_gram64.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram64_run (by decide +kernel)

private def box12266_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram63_right.bind (run row12266Orientation.signs 4 0x32404210a3944031))).map Grid.toRows)
private def box12266_10_gram65_run0 : Option (Grid 12) := box12266_10_gram65_run0Rows.map Grid.ofRows
private theorem box12266_10_gram65_run0_eq : (box12266_10_gram63_right.bind (run row12266Orientation.signs 4 0x32404210a3944031)) = box12266_10_gram65_run0 := by decide +kernel

private theorem box12266_10_gram65_run : box12266_10_gram63_right.bind (run row12266Orientation.signs 4 0x32404210a3944031) = box12266_10_gram65_run0 :=
  box12266_10_gram65_run0_eq

private def box12266_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram65_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box12266_10_gram65_left : Option (Grid 12) := box12266_10_gram65_leftRows.map Grid.ofRows
private theorem box12266_10_gram65_left_eq : splitChild? row12266Orientation.signs box12266_10_gram65_run0 0 0 4 6 (-70267208676881) false = box12266_10_gram65_left := by decide +kernel

private def box12266_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram65_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box12266_10_gram65_right : Option (Grid 12) := box12266_10_gram65_rightRows.map Grid.ofRows
private theorem box12266_10_gram65_right_eq : splitChild? row12266Orientation.signs box12266_10_gram65_run0 0 0 4 6 (-70267208676881) true = box12266_10_gram65_right := by decide +kernel

private def box12266_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram65_left.bind (run row12266Orientation.signs 7 0x421021303240421091a4a9642130))).map Grid.toRows)
private def box12266_10_gram66_run0 : Option (Grid 12) := box12266_10_gram66_run0Rows.map Grid.ofRows
private theorem box12266_10_gram66_run0_eq : (box12266_10_gram65_left.bind (run row12266Orientation.signs 7 0x421021303240421091a4a9642130)) = box12266_10_gram66_run0 := by decide +kernel

private theorem box12266_10_gram66_run : box12266_10_gram65_left.bind (run row12266Orientation.signs 7 0x421021303240421091a4a9642130) = box12266_10_gram66_run0 :=
  box12266_10_gram66_run0_eq

private def box12266_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram66_run0 0 0 3 6 (160244914980893) false).map Grid.toRows)
private def box12266_10_gram66_left : Option (Grid 12) := box12266_10_gram66_leftRows.map Grid.ofRows
private theorem box12266_10_gram66_left_eq : splitChild? row12266Orientation.signs box12266_10_gram66_run0 0 0 3 6 (160244914980893) false = box12266_10_gram66_left := by decide +kernel

private def box12266_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_10_gram66_run0 0 0 3 6 (160244914980893) true).map Grid.toRows)
private def box12266_10_gram66_right : Option (Grid 12) := box12266_10_gram66_rightRows.map Grid.ofRows
private theorem box12266_10_gram66_right_eq : splitChild? row12266Orientation.signs box12266_10_gram66_run0 0 0 3 6 (160244914980893) true = box12266_10_gram66_right := by decide +kernel

private def box12266_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram66_left.bind (run row12266Orientation.signs 32 0x907470649062604260329271427142312170324074204210219774a6917472637043a73232402130742074a64296a37692767263a73232404296a376927672637063))).map Grid.toRows)
private def box12266_10_gram67_run0 : Option (Grid 12) := box12266_10_gram67_run0Rows.map Grid.ofRows
private theorem box12266_10_gram67_run0_eq : (box12266_10_gram66_left.bind (run row12266Orientation.signs 32 0x907470649062604260329271427142312170324074204210219774a6917472637043a73232402130742074a64296a37692767263a73232404296a376927672637063)) = box12266_10_gram67_run0 := by decide +kernel

private def box12266_10_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram67_run0.bind (run row12266Orientation.signs 1 0x9074))).map Grid.toRows)
private def box12266_10_gram67_run32 : Option (Grid 12) := box12266_10_gram67_run32Rows.map Grid.ofRows
private theorem box12266_10_gram67_run32_eq : (box12266_10_gram67_run0.bind (run row12266Orientation.signs 1 0x9074)) = box12266_10_gram67_run32 := by decide +kernel

private theorem box12266_10_gram67_run : box12266_10_gram66_left.bind (run row12266Orientation.signs 33 0x907470649062604260329271427142312170324074204210219774a6917472637043a73232402130742074a64296a37692767263a73232404296a376927672637063) = box12266_10_gram67_run32 :=
  run_from_eq row12266Orientation.signs 32 1 0x907470649062604260329271427142312170324074204210219774a6917472637043a73232402130742074a64296a37692767263a73232404296a376927672637063 box12266_10_gram67_run0_eq (box12266_10_gram67_run32_eq)

def box12266_10_gram67 : Tree 12 := .close 33 0x907470649062604260329271427142312170324074204210219774a6917472637043a73232402130742074a64296a37692767263a73232404296a376927672637063
private theorem box12266_10_gram67_checked : box12266_10_gram67.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram66_left = true :=
  Tree.checkToFrom_close_eq box12266_10_gram67_run (by decide +kernel)

private def box12266_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram66_right.bind (run row12266Orientation.signs 2 0x43203276))).map Grid.toRows)
private def box12266_10_gram68_run0 : Option (Grid 12) := box12266_10_gram68_run0Rows.map Grid.ofRows
private theorem box12266_10_gram68_run0_eq : (box12266_10_gram66_right.bind (run row12266Orientation.signs 2 0x43203276)) = box12266_10_gram68_run0 := by decide +kernel

private theorem box12266_10_gram68_run : box12266_10_gram66_right.bind (run row12266Orientation.signs 2 0x43203276) = box12266_10_gram68_run0 :=
  box12266_10_gram68_run0_eq

def box12266_10_gram68 : Tree 12 := .close 2 0x43203276
private theorem box12266_10_gram68_checked : box12266_10_gram68.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram66_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram68_run (by decide +kernel)

def box12266_10_gram66 : Tree 12 := .split 7 0x421021303240421091a4a9642130 3 6 (160244914980893) box12266_10_gram67 box12266_10_gram68
private theorem box12266_10_gram66_checked : box12266_10_gram66.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram65_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram66_run box12266_10_gram66_left_eq box12266_10_gram66_right_eq box12266_10_gram67_checked box12266_10_gram68_checked

private def box12266_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram65_right.bind (run row12266Orientation.signs 8 0x60426032423132402140421042a62130))).map Grid.toRows)
private def box12266_10_gram69_run0 : Option (Grid 12) := box12266_10_gram69_run0Rows.map Grid.ofRows
private theorem box12266_10_gram69_run0_eq : (box12266_10_gram65_right.bind (run row12266Orientation.signs 8 0x60426032423132402140421042a62130)) = box12266_10_gram69_run0 := by decide +kernel

private theorem box12266_10_gram69_run : box12266_10_gram65_right.bind (run row12266Orientation.signs 8 0x60426032423132402140421042a62130) = box12266_10_gram69_run0 :=
  box12266_10_gram69_run0_eq

def box12266_10_gram69 : Tree 12 := .close 8 0x60426032423132402140421042a62130
private theorem box12266_10_gram69_checked : box12266_10_gram69.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram69_run (by decide +kernel)

def box12266_10_gram65 : Tree 12 := .split 4 0x32404210a3944031 4 6 (-70267208676881) box12266_10_gram66 box12266_10_gram69
private theorem box12266_10_gram65_checked : box12266_10_gram65.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram63_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram65_run box12266_10_gram65_left_eq box12266_10_gram65_right_eq box12266_10_gram66_checked box12266_10_gram69_checked

def box12266_10_gram63 : Tree 12 := .split 1 0x9376 3 4 (70267208676881) box12266_10_gram64 box12266_10_gram65
private theorem box12266_10_gram63_checked : box12266_10_gram63.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram63_run box12266_10_gram63_left_eq box12266_10_gram63_right_eq box12266_10_gram64_checked box12266_10_gram65_checked

def box12266_10_gram53 : Tree 12 := .split 3 0x42a67496a964 3 6 (114965182942012) box12266_10_gram54 box12266_10_gram63
private theorem box12266_10_gram53_checked : box12266_10_gram53.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12266_10_gram53_run box12266_10_gram53_left_eq box12266_10_gram53_right_eq box12266_10_gram54_checked box12266_10_gram63_checked

def box12266_10_gram1 : Tree 12 := .split 0 0x0 4 6 (-116128698489512) box12266_10_gram2 box12266_10_gram53
private theorem box12266_10_gram1_checked : box12266_10_gram1.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12266_10_gram1_run box12266_10_gram1_left_eq box12266_10_gram1_right_eq box12266_10_gram2_checked box12266_10_gram53_checked

private def box12266_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_10_gram0_right.bind (run row12266Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12266_10_gram70_run0 : Option (Grid 12) := box12266_10_gram70_run0Rows.map Grid.ofRows
private theorem box12266_10_gram70_run0_eq : (box12266_10_gram0_right.bind (run row12266Orientation.signs 1 0x3041)) = box12266_10_gram70_run0 := by decide +kernel

private theorem box12266_10_gram70_run : box12266_10_gram0_right.bind (run row12266Orientation.signs 1 0x3041) = box12266_10_gram70_run0 :=
  box12266_10_gram70_run0_eq

def box12266_10_gram70 : Tree 12 := .close 1 0x3041
private theorem box12266_10_gram70_checked : box12266_10_gram70.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box12266_10_gram70_run (by decide +kernel)

def box12266_10_gram0 : Tree 12 := .split 9 0x32102130321021303210213032106397a7b2 3 4 (116128698489512) box12266_10_gram1 box12266_10_gram70
private theorem box12266_10_gram0_checked : box12266_10_gram0.checkToFrom row12266Orientation.signs (fun _ => false) box12266_10_start = true :=
  Tree.checkToFrom_split_eq box12266_10_gram0_run box12266_10_gram0_left_eq box12266_10_gram0_right_eq box12266_10_gram1_checked box12266_10_gram70_checked

def box12266_10 : CoherenceTree 12 := .box box12266_10_gram0

theorem box12266_10_checked : box12266_10.withAngles row12266Pattern row12266Orientation.signs row12266Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12266Pattern) (s := row12266Orientation.signs) (cuts := row12266Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12266_10_gram0)
    box12266_10_start_eq box12266_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
