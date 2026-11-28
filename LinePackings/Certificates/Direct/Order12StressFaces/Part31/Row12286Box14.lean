module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12286 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12286_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12286Pattern row12286Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12286_14_start : Option (Grid 12) := box12286_14_startRows.map Grid.ofRows
private theorem box12286_14_start_eq : (some (angleStart row12286Pattern row12286Cuts (208959985835573, 209329421742506))) = box12286_14_start := by decide +kernel

private def box12286_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_start.bind (run row12286Orientation.signs 1 0xb397))).map Grid.toRows)
private def box12286_14_gram0_run0 : Option (Grid 12) := box12286_14_gram0_run0Rows.map Grid.ofRows
private theorem box12286_14_gram0_run0_eq : (box12286_14_start.bind (run row12286Orientation.signs 1 0xb397)) = box12286_14_gram0_run0 := by decide +kernel

private theorem box12286_14_gram0_run : box12286_14_start.bind (run row12286Orientation.signs 1 0xb397) = box12286_14_gram0_run0 :=
  box12286_14_gram0_run0_eq

private def box12286_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram0_run0 0 0 6 11 (-112068619191461) false).map Grid.toRows)
private def box12286_14_gram0_left : Option (Grid 12) := box12286_14_gram0_leftRows.map Grid.ofRows
private theorem box12286_14_gram0_left_eq : splitChild? row12286Orientation.signs box12286_14_gram0_run0 0 0 6 11 (-112068619191461) false = box12286_14_gram0_left := by decide +kernel

private def box12286_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram0_run0 0 0 6 11 (-112068619191461) true).map Grid.toRows)
private def box12286_14_gram0_right : Option (Grid 12) := box12286_14_gram0_rightRows.map Grid.ofRows
private theorem box12286_14_gram0_right_eq : splitChild? row12286Orientation.signs box12286_14_gram0_run0 0 0 6 11 (-112068619191461) true = box12286_14_gram0_right := by decide +kernel

private def box12286_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram0_left.bind (run row12286Orientation.signs 2 0x64ba64b9))).map Grid.toRows)
private def box12286_14_gram1_run0 : Option (Grid 12) := box12286_14_gram1_run0Rows.map Grid.ofRows
private theorem box12286_14_gram1_run0_eq : (box12286_14_gram0_left.bind (run row12286Orientation.signs 2 0x64ba64b9)) = box12286_14_gram1_run0 := by decide +kernel

private theorem box12286_14_gram1_run : box12286_14_gram0_left.bind (run row12286Orientation.signs 2 0x64ba64b9) = box12286_14_gram1_run0 :=
  box12286_14_gram1_run0_eq

private def box12286_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram1_run0 0 0 5 6 (95708308774893) false).map Grid.toRows)
private def box12286_14_gram1_left : Option (Grid 12) := box12286_14_gram1_leftRows.map Grid.ofRows
private theorem box12286_14_gram1_left_eq : splitChild? row12286Orientation.signs box12286_14_gram1_run0 0 0 5 6 (95708308774893) false = box12286_14_gram1_left := by decide +kernel

private def box12286_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram1_run0 0 0 5 6 (95708308774893) true).map Grid.toRows)
private def box12286_14_gram1_right : Option (Grid 12) := box12286_14_gram1_rightRows.map Grid.ofRows
private theorem box12286_14_gram1_right_eq : splitChild? row12286Orientation.signs box12286_14_gram1_run0 0 0 5 6 (95708308774893) true = box12286_14_gram1_right := by decide +kernel

private def box12286_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram1_left.bind (run row12286Orientation.signs 18 0x326021303210b685b8656582608232602130429686958295926565826082829592658652))).map Grid.toRows)
private def box12286_14_gram2_run0 : Option (Grid 12) := box12286_14_gram2_run0Rows.map Grid.ofRows
private theorem box12286_14_gram2_run0_eq : (box12286_14_gram1_left.bind (run row12286Orientation.signs 18 0x326021303210b685b8656582608232602130429686958295926565826082829592658652)) = box12286_14_gram2_run0 := by decide +kernel

private theorem box12286_14_gram2_run : box12286_14_gram1_left.bind (run row12286Orientation.signs 18 0x326021303210b685b8656582608232602130429686958295926565826082829592658652) = box12286_14_gram2_run0 :=
  box12286_14_gram2_run0_eq

private def box12286_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram2_run0 0 0 6 11 (-134862116395754) false).map Grid.toRows)
private def box12286_14_gram2_left : Option (Grid 12) := box12286_14_gram2_leftRows.map Grid.ofRows
private theorem box12286_14_gram2_left_eq : splitChild? row12286Orientation.signs box12286_14_gram2_run0 0 0 6 11 (-134862116395754) false = box12286_14_gram2_left := by decide +kernel

private def box12286_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram2_run0 0 0 6 11 (-134862116395754) true).map Grid.toRows)
private def box12286_14_gram2_right : Option (Grid 12) := box12286_14_gram2_rightRows.map Grid.ofRows
private theorem box12286_14_gram2_right_eq : splitChild? row12286Orientation.signs box12286_14_gram2_run0 0 0 6 11 (-134862116395754) true = box12286_14_gram2_right := by decide +kernel

private def box12286_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram2_left.bind (run row12286Orientation.signs 17 0x61a4a142427174a64296a17661a4a1727261613064ba64b963b7a7b672b621303210))).map Grid.toRows)
private def box12286_14_gram3_run0 : Option (Grid 12) := box12286_14_gram3_run0Rows.map Grid.ofRows
private theorem box12286_14_gram3_run0_eq : (box12286_14_gram2_left.bind (run row12286Orientation.signs 17 0x61a4a142427174a64296a17661a4a1727261613064ba64b963b7a7b672b621303210)) = box12286_14_gram3_run0 := by decide +kernel

private theorem box12286_14_gram3_run : box12286_14_gram2_left.bind (run row12286Orientation.signs 17 0x61a4a142427174a64296a17661a4a1727261613064ba64b963b7a7b672b621303210) = box12286_14_gram3_run0 :=
  box12286_14_gram3_run0_eq

def box12286_14_gram3 : Tree 12 := .close 17 0x61a4a142427174a64296a17661a4a1727261613064ba64b963b7a7b672b621303210
private theorem box12286_14_gram3_checked : box12286_14_gram3.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box12286_14_gram3_run (by decide +kernel)

private def box12286_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram2_right.bind (run row12286Orientation.signs 2 0x74a6a7b6))).map Grid.toRows)
private def box12286_14_gram4_run0 : Option (Grid 12) := box12286_14_gram4_run0Rows.map Grid.ofRows
private theorem box12286_14_gram4_run0_eq : (box12286_14_gram2_right.bind (run row12286Orientation.signs 2 0x74a6a7b6)) = box12286_14_gram4_run0 := by decide +kernel

private theorem box12286_14_gram4_run : box12286_14_gram2_right.bind (run row12286Orientation.signs 2 0x74a6a7b6) = box12286_14_gram4_run0 :=
  box12286_14_gram4_run0_eq

private def box12286_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram4_run0 0 0 5 6 (78484926643461) false).map Grid.toRows)
private def box12286_14_gram4_left : Option (Grid 12) := box12286_14_gram4_leftRows.map Grid.ofRows
private theorem box12286_14_gram4_left_eq : splitChild? row12286Orientation.signs box12286_14_gram4_run0 0 0 5 6 (78484926643461) false = box12286_14_gram4_left := by decide +kernel

private def box12286_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram4_run0 0 0 5 6 (78484926643461) true).map Grid.toRows)
private def box12286_14_gram4_right : Option (Grid 12) := box12286_14_gram4_rightRows.map Grid.ofRows
private theorem box12286_14_gram4_right_eq : splitChild? row12286Orientation.signs box12286_14_gram4_run0 0 0 5 6 (78484926643461) true = box12286_14_gram4_right := by decide +kernel

private def box12286_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram4_left.bind (run row12286Orientation.signs 22 0x3041409664954375754360829052431075b674a6658250824052402153604296508664958295926550628652))).map Grid.toRows)
private def box12286_14_gram5_run0 : Option (Grid 12) := box12286_14_gram5_run0Rows.map Grid.ofRows
private theorem box12286_14_gram5_run0_eq : (box12286_14_gram4_left.bind (run row12286Orientation.signs 22 0x3041409664954375754360829052431075b674a6658250824052402153604296508664958295926550628652)) = box12286_14_gram5_run0 := by decide +kernel

private theorem box12286_14_gram5_run : box12286_14_gram4_left.bind (run row12286Orientation.signs 22 0x3041409664954375754360829052431075b674a6658250824052402153604296508664958295926550628652) = box12286_14_gram5_run0 :=
  box12286_14_gram5_run0_eq

def box12286_14_gram5 : Tree 12 := .close 22 0x3041409664954375754360829052431075b674a6658250824052402153604296508664958295926550628652
private theorem box12286_14_gram5_checked : box12286_14_gram5.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box12286_14_gram5_run (by decide +kernel)

private def box12286_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram4_right.bind (run row12286Orientation.signs 17 0x21303210213032104031536032604065608250824296508686958295846592654265))).map Grid.toRows)
private def box12286_14_gram6_run0 : Option (Grid 12) := box12286_14_gram6_run0Rows.map Grid.ofRows
private theorem box12286_14_gram6_run0_eq : (box12286_14_gram4_right.bind (run row12286Orientation.signs 17 0x21303210213032104031536032604065608250824296508686958295846592654265)) = box12286_14_gram6_run0 := by decide +kernel

private theorem box12286_14_gram6_run : box12286_14_gram4_right.bind (run row12286Orientation.signs 17 0x21303210213032104031536032604065608250824296508686958295846592654265) = box12286_14_gram6_run0 :=
  box12286_14_gram6_run0_eq

private def box12286_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram6_run0 0 0 6 11 (-123465367793608) false).map Grid.toRows)
private def box12286_14_gram6_left : Option (Grid 12) := box12286_14_gram6_leftRows.map Grid.ofRows
private theorem box12286_14_gram6_left_eq : splitChild? row12286Orientation.signs box12286_14_gram6_run0 0 0 6 11 (-123465367793608) false = box12286_14_gram6_left := by decide +kernel

private def box12286_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram6_run0 0 0 6 11 (-123465367793608) true).map Grid.toRows)
private def box12286_14_gram6_right : Option (Grid 12) := box12286_14_gram6_rightRows.map Grid.ofRows
private theorem box12286_14_gram6_right_eq : splitChild? row12286Orientation.signs box12286_14_gram6_run0 0 0 6 11 (-123465367793608) true = box12286_14_gram6_right := by decide +kernel

private def box12286_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram6_left.bind (run row12286Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12286_14_gram7_run0 : Option (Grid 12) := box12286_14_gram7_run0Rows.map Grid.ofRows
private theorem box12286_14_gram7_run0_eq : (box12286_14_gram6_left.bind (run row12286Orientation.signs 1 0xb065)) = box12286_14_gram7_run0 := by decide +kernel

private theorem box12286_14_gram7_run : box12286_14_gram6_left.bind (run row12286Orientation.signs 1 0xb065) = box12286_14_gram7_run0 :=
  box12286_14_gram7_run0_eq

def box12286_14_gram7 : Tree 12 := .close 1 0xb065
private theorem box12286_14_gram7_checked : box12286_14_gram7.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box12286_14_gram7_run (by decide +kernel)

private def box12286_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram6_right.bind (run row12286Orientation.signs 23 0x431040966094907474539052504240316480431040314310437540524271403174a643757062a7b675b672b64310))).map Grid.toRows)
private def box12286_14_gram8_run0 : Option (Grid 12) := box12286_14_gram8_run0Rows.map Grid.ofRows
private theorem box12286_14_gram8_run0_eq : (box12286_14_gram6_right.bind (run row12286Orientation.signs 23 0x431040966094907474539052504240316480431040314310437540524271403174a643757062a7b675b672b64310)) = box12286_14_gram8_run0 := by decide +kernel

private theorem box12286_14_gram8_run : box12286_14_gram6_right.bind (run row12286Orientation.signs 23 0x431040966094907474539052504240316480431040314310437540524271403174a643757062a7b675b672b64310) = box12286_14_gram8_run0 :=
  box12286_14_gram8_run0_eq

def box12286_14_gram8 : Tree 12 := .close 23 0x431040966094907474539052504240316480431040314310437540524271403174a643757062a7b675b672b64310
private theorem box12286_14_gram8_checked : box12286_14_gram8.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box12286_14_gram8_run (by decide +kernel)

def box12286_14_gram6 : Tree 12 := .split 17 0x21303210213032104031536032604065608250824296508686958295846592654265 6 11 (-123465367793608) box12286_14_gram7 box12286_14_gram8
private theorem box12286_14_gram6_checked : box12286_14_gram6.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box12286_14_gram6_run box12286_14_gram6_left_eq box12286_14_gram6_right_eq box12286_14_gram7_checked box12286_14_gram8_checked

def box12286_14_gram4 : Tree 12 := .split 2 0x74a6a7b6 5 6 (78484926643461) box12286_14_gram5 box12286_14_gram6
private theorem box12286_14_gram4_checked : box12286_14_gram4.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12286_14_gram4_run box12286_14_gram4_left_eq box12286_14_gram4_right_eq box12286_14_gram5_checked box12286_14_gram6_checked

def box12286_14_gram2 : Tree 12 := .split 18 0x326021303210b685b8656582608232602130429686958295926565826082829592658652 6 11 (-134862116395754) box12286_14_gram3 box12286_14_gram4
private theorem box12286_14_gram2_checked : box12286_14_gram2.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12286_14_gram2_run box12286_14_gram2_left_eq box12286_14_gram2_right_eq box12286_14_gram3_checked box12286_14_gram4_checked

private def box12286_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram1_right.bind (run row12286Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12286_14_gram9_run0 : Option (Grid 12) := box12286_14_gram9_run0Rows.map Grid.ofRows
private theorem box12286_14_gram9_run0_eq : (box12286_14_gram1_right.bind (run row12286Orientation.signs 1 0xb065)) = box12286_14_gram9_run0 := by decide +kernel

private theorem box12286_14_gram9_run : box12286_14_gram1_right.bind (run row12286Orientation.signs 1 0xb065) = box12286_14_gram9_run0 :=
  box12286_14_gram9_run0_eq

def box12286_14_gram9 : Tree 12 := .close 1 0xb065
private theorem box12286_14_gram9_checked : box12286_14_gram9.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box12286_14_gram9_run (by decide +kernel)

def box12286_14_gram1 : Tree 12 := .split 2 0x64ba64b9 5 6 (95708308774893) box12286_14_gram2 box12286_14_gram9
private theorem box12286_14_gram1_checked : box12286_14_gram1.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12286_14_gram1_run box12286_14_gram1_left_eq box12286_14_gram1_right_eq box12286_14_gram2_checked box12286_14_gram9_checked

private theorem box12286_14_gram10_run : box12286_14_gram0_right.bind (run row12286Orientation.signs 0 0x0) = box12286_14_gram0_right :=
  run_from_zero row12286Orientation.signs 0 box12286_14_gram0_right

private def box12286_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram0_right 0 0 5 6 (129428356423446) false).map Grid.toRows)
private def box12286_14_gram10_left : Option (Grid 12) := box12286_14_gram10_leftRows.map Grid.ofRows
private theorem box12286_14_gram10_left_eq : splitChild? row12286Orientation.signs box12286_14_gram0_right 0 0 5 6 (129428356423446) false = box12286_14_gram10_left := by decide +kernel

private def box12286_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram0_right 0 0 5 6 (129428356423446) true).map Grid.toRows)
private def box12286_14_gram10_right : Option (Grid 12) := box12286_14_gram10_rightRows.map Grid.ofRows
private theorem box12286_14_gram10_right_eq : splitChild? row12286Orientation.signs box12286_14_gram0_right 0 0 5 6 (129428356423446) true = box12286_14_gram10_right := by decide +kernel

private theorem box12286_14_gram11_run : box12286_14_gram10_left.bind (run row12286Orientation.signs 0 0x0) = box12286_14_gram10_left :=
  run_from_zero row12286Orientation.signs 0 box12286_14_gram10_left

private def box12286_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram10_left 0 0 6 11 (-70423490725086) false).map Grid.toRows)
private def box12286_14_gram11_left : Option (Grid 12) := box12286_14_gram11_leftRows.map Grid.ofRows
private theorem box12286_14_gram11_left_eq : splitChild? row12286Orientation.signs box12286_14_gram10_left 0 0 6 11 (-70423490725086) false = box12286_14_gram11_left := by decide +kernel

private def box12286_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram10_left 0 0 6 11 (-70423490725086) true).map Grid.toRows)
private def box12286_14_gram11_right : Option (Grid 12) := box12286_14_gram11_rightRows.map Grid.ofRows
private theorem box12286_14_gram11_right_eq : splitChild? row12286Orientation.signs box12286_14_gram10_left 0 0 6 11 (-70423490725086) true = box12286_14_gram11_right := by decide +kernel

private theorem box12286_14_gram12_run : box12286_14_gram11_left.bind (run row12286Orientation.signs 0 0x0) = box12286_14_gram11_left :=
  run_from_zero row12286Orientation.signs 0 box12286_14_gram11_left

private def box12286_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram11_left 0 0 5 6 (93251511405726) false).map Grid.toRows)
private def box12286_14_gram12_left : Option (Grid 12) := box12286_14_gram12_leftRows.map Grid.ofRows
private theorem box12286_14_gram12_left_eq : splitChild? row12286Orientation.signs box12286_14_gram11_left 0 0 5 6 (93251511405726) false = box12286_14_gram12_left := by decide +kernel

private def box12286_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram11_left 0 0 5 6 (93251511405726) true).map Grid.toRows)
private def box12286_14_gram12_right : Option (Grid 12) := box12286_14_gram12_rightRows.map Grid.ofRows
private theorem box12286_14_gram12_right_eq : splitChild? row12286Orientation.signs box12286_14_gram11_left 0 0 5 6 (93251511405726) true = box12286_14_gram12_right := by decide +kernel

private def box12286_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram12_left.bind (run row12286Orientation.signs 22 0x2130321021303210213032102130905232606582608250825062869564958295926565826082b05282959265))).map Grid.toRows)
private def box12286_14_gram13_run0 : Option (Grid 12) := box12286_14_gram13_run0Rows.map Grid.ofRows
private theorem box12286_14_gram13_run0_eq : (box12286_14_gram12_left.bind (run row12286Orientation.signs 22 0x2130321021303210213032102130905232606582608250825062869564958295926565826082b05282959265)) = box12286_14_gram13_run0 := by decide +kernel

private theorem box12286_14_gram13_run : box12286_14_gram12_left.bind (run row12286Orientation.signs 22 0x2130321021303210213032102130905232606582608250825062869564958295926565826082b05282959265) = box12286_14_gram13_run0 :=
  box12286_14_gram13_run0_eq

private def box12286_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram13_run0 0 0 6 11 (-91246054958274) false).map Grid.toRows)
private def box12286_14_gram13_left : Option (Grid 12) := box12286_14_gram13_leftRows.map Grid.ofRows
private theorem box12286_14_gram13_left_eq : splitChild? row12286Orientation.signs box12286_14_gram13_run0 0 0 6 11 (-91246054958274) false = box12286_14_gram13_left := by decide +kernel

private def box12286_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram13_run0 0 0 6 11 (-91246054958274) true).map Grid.toRows)
private def box12286_14_gram13_right : Option (Grid 12) := box12286_14_gram13_rightRows.map Grid.ofRows
private theorem box12286_14_gram13_right_eq : splitChild? row12286Orientation.signs box12286_14_gram13_run0 0 0 6 11 (-91246054958274) true = box12286_14_gram13_right := by decide +kernel

private def box12286_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram13_left.bind (run row12286Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12286_14_gram14_run0 : Option (Grid 12) := box12286_14_gram14_run0Rows.map Grid.ofRows
private theorem box12286_14_gram14_run0_eq : (box12286_14_gram13_left.bind (run row12286Orientation.signs 1 0xa7b6)) = box12286_14_gram14_run0 := by decide +kernel

private theorem box12286_14_gram14_run : box12286_14_gram13_left.bind (run row12286Orientation.signs 1 0xa7b6) = box12286_14_gram14_run0 :=
  box12286_14_gram14_run0_eq

private def box12286_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram14_run0 0 0 5 6 (77545112096363) false).map Grid.toRows)
private def box12286_14_gram14_left : Option (Grid 12) := box12286_14_gram14_leftRows.map Grid.ofRows
private theorem box12286_14_gram14_left_eq : splitChild? row12286Orientation.signs box12286_14_gram14_run0 0 0 5 6 (77545112096363) false = box12286_14_gram14_left := by decide +kernel

private def box12286_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram14_run0 0 0 5 6 (77545112096363) true).map Grid.toRows)
private def box12286_14_gram14_right : Option (Grid 12) := box12286_14_gram14_rightRows.map Grid.ofRows
private theorem box12286_14_gram14_right_eq : splitChild? row12286Orientation.signs box12286_14_gram14_run0 0 0 5 6 (77545112096363) true = box12286_14_gram14_right := by decide +kernel

private def box12286_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram14_left.bind (run row12286Orientation.signs 32 0x619491747453916275b16130213063204310321075b674a6b1a640965386b176a1769165635461546453b152a142514242515360326061302130632051204310321042964096635464539052514240315360326021306320431032104296409663546082508240312130431040969052403153603260431040966495829592656582608250829052402182954295926550628652))).map Grid.toRows)
private def box12286_14_gram15_run0 : Option (Grid 12) := box12286_14_gram15_run0Rows.map Grid.ofRows
private theorem box12286_14_gram15_run0_eq : (box12286_14_gram14_left.bind (run row12286Orientation.signs 32 0x619491747453916275b16130213063204310321075b674a6b1a640965386b176a1769165635461546453b152a142514242515360326061302130632051204310321042964096635464539052514240315360326021306320431032104296409663546082508240312130431040969052403153603260431040966495829592656582608250829052402182954295926550628652)) = box12286_14_gram15_run0 := by decide +kernel

private def box12286_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram15_run0.bind (run row12286Orientation.signs 32 0x619491747453916275b16130213063204310321075b674a6b1a640965386b176a1769165635461546453b152a1425142425153603260613021306320512043103210429640966354645390525142403153603260))).map Grid.toRows)
private def box12286_14_gram15_run32 : Option (Grid 12) := box12286_14_gram15_run32Rows.map Grid.ofRows
private theorem box12286_14_gram15_run32_eq : (box12286_14_gram15_run0.bind (run row12286Orientation.signs 32 0x619491747453916275b16130213063204310321075b674a6b1a640965386b176a1769165635461546453b152a1425142425153603260613021306320512043103210429640966354645390525142403153603260)) = box12286_14_gram15_run32 := by decide +kernel

private def box12286_14_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram15_run32.bind (run row12286Orientation.signs 10 0x619491747453916275b161302130632043103210))).map Grid.toRows)
private def box12286_14_gram15_run64 : Option (Grid 12) := box12286_14_gram15_run64Rows.map Grid.ofRows
private theorem box12286_14_gram15_run64_eq : (box12286_14_gram15_run32.bind (run row12286Orientation.signs 10 0x619491747453916275b161302130632043103210)) = box12286_14_gram15_run64 := by decide +kernel

private theorem box12286_14_gram15_run : box12286_14_gram14_left.bind (run row12286Orientation.signs 74 0x619491747453916275b16130213063204310321075b674a6b1a640965386b176a1769165635461546453b152a142514242515360326061302130632051204310321042964096635464539052514240315360326021306320431032104296409663546082508240312130431040969052403153603260431040966495829592656582608250829052402182954295926550628652) = box12286_14_gram15_run64 :=
  run_from_eq row12286Orientation.signs 32 42 0x619491747453916275b16130213063204310321075b674a6b1a640965386b176a1769165635461546453b152a142514242515360326061302130632051204310321042964096635464539052514240315360326021306320431032104296409663546082508240312130431040969052403153603260431040966495829592656582608250829052402182954295926550628652 box12286_14_gram15_run0_eq (run_from_eq row12286Orientation.signs 32 10 0x619491747453916275b16130213063204310321075b674a6b1a640965386b176a1769165635461546453b152a1425142425153603260613021306320512043103210429640966354645390525142403153603260 box12286_14_gram15_run32_eq (box12286_14_gram15_run64_eq))

def box12286_14_gram15 : Tree 12 := .close 74 0x619491747453916275b16130213063204310321075b674a6b1a640965386b176a1769165635461546453b152a142514242515360326061302130632051204310321042964096635464539052514240315360326021306320431032104296409663546082508240312130431040969052403153603260431040966495829592656582608250829052402182954295926550628652
private theorem box12286_14_gram15_checked : box12286_14_gram15.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box12286_14_gram15_run (by decide +kernel)

private def box12286_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram14_right.bind (run row12286Orientation.signs 17 0x51426320321021303210213032102130326051206082508290524296649582959265))).map Grid.toRows)
private def box12286_14_gram16_run0 : Option (Grid 12) := box12286_14_gram16_run0Rows.map Grid.ofRows
private theorem box12286_14_gram16_run0_eq : (box12286_14_gram14_right.bind (run row12286Orientation.signs 17 0x51426320321021303210213032102130326051206082508290524296649582959265)) = box12286_14_gram16_run0 := by decide +kernel

private theorem box12286_14_gram16_run : box12286_14_gram14_right.bind (run row12286Orientation.signs 17 0x51426320321021303210213032102130326051206082508290524296649582959265) = box12286_14_gram16_run0 :=
  box12286_14_gram16_run0_eq

private def box12286_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram16_run0 0 0 6 11 (-101657337074868) false).map Grid.toRows)
private def box12286_14_gram16_left : Option (Grid 12) := box12286_14_gram16_leftRows.map Grid.ofRows
private theorem box12286_14_gram16_left_eq : splitChild? row12286Orientation.signs box12286_14_gram16_run0 0 0 6 11 (-101657337074868) false = box12286_14_gram16_left := by decide +kernel

private def box12286_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram16_run0 0 0 6 11 (-101657337074868) true).map Grid.toRows)
private def box12286_14_gram16_right : Option (Grid 12) := box12286_14_gram16_rightRows.map Grid.ofRows
private theorem box12286_14_gram16_right_eq : splitChild? row12286Orientation.signs box12286_14_gram16_run0 0 0 6 11 (-101657337074868) true = box12286_14_gram16_right := by decide +kernel

private def box12286_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram16_left.bind (run row12286Orientation.signs 6 0x517474a6a7b697b675b672b6))).map Grid.toRows)
private def box12286_14_gram17_run0 : Option (Grid 12) := box12286_14_gram17_run0Rows.map Grid.ofRows
private theorem box12286_14_gram17_run0_eq : (box12286_14_gram16_left.bind (run row12286Orientation.signs 6 0x517474a6a7b697b675b672b6)) = box12286_14_gram17_run0 := by decide +kernel

private theorem box12286_14_gram17_run : box12286_14_gram16_left.bind (run row12286Orientation.signs 6 0x517474a6a7b697b675b672b6) = box12286_14_gram17_run0 :=
  box12286_14_gram17_run0_eq

private def box12286_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram17_run0 0 0 5 6 (85398311751044) false).map Grid.toRows)
private def box12286_14_gram17_left : Option (Grid 12) := box12286_14_gram17_leftRows.map Grid.ofRows
private theorem box12286_14_gram17_left_eq : splitChild? row12286Orientation.signs box12286_14_gram17_run0 0 0 5 6 (85398311751044) false = box12286_14_gram17_left := by decide +kernel

private def box12286_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram17_run0 0 0 5 6 (85398311751044) true).map Grid.toRows)
private def box12286_14_gram17_right : Option (Grid 12) := box12286_14_gram17_rightRows.map Grid.ofRows
private theorem box12286_14_gram17_right_eq : splitChild? row12286Orientation.signs box12286_14_gram17_run0 0 0 5 6 (85398311751044) true = box12286_14_gram17_right := by decide +kernel

private def box12286_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram17_left.bind (run row12286Orientation.signs 32 0x907474537043905250424271403172604310437570657094745375434031431053864031632043104096437590524031536043104375406560825082405175b674a642965386508686956495829592655360))).map Grid.toRows)
private def box12286_14_gram18_run0 : Option (Grid 12) := box12286_14_gram18_run0Rows.map Grid.ofRows
private theorem box12286_14_gram18_run0_eq : (box12286_14_gram17_left.bind (run row12286Orientation.signs 32 0x907474537043905250424271403172604310437570657094745375434031431053864031632043104096437590524031536043104375406560825082405175b674a642965386508686956495829592655360)) = box12286_14_gram18_run0 := by decide +kernel

private def box12286_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram18_run0.bind (run row12286Orientation.signs 9 0x907474537043905250424271403172604310))).map Grid.toRows)
private def box12286_14_gram18_run32 : Option (Grid 12) := box12286_14_gram18_run32Rows.map Grid.ofRows
private theorem box12286_14_gram18_run32_eq : (box12286_14_gram18_run0.bind (run row12286Orientation.signs 9 0x907474537043905250424271403172604310)) = box12286_14_gram18_run32 := by decide +kernel

private theorem box12286_14_gram18_run : box12286_14_gram17_left.bind (run row12286Orientation.signs 41 0x907474537043905250424271403172604310437570657094745375434031431053864031632043104096437590524031536043104375406560825082405175b674a642965386508686956495829592655360) = box12286_14_gram18_run32 :=
  run_from_eq row12286Orientation.signs 32 9 0x907474537043905250424271403172604310437570657094745375434031431053864031632043104096437590524031536043104375406560825082405175b674a642965386508686956495829592655360 box12286_14_gram18_run0_eq (box12286_14_gram18_run32_eq)

def box12286_14_gram18 : Tree 12 := .close 41 0x907474537043905250424271403172604310437570657094745375434031431053864031632043104096437590524031536043104375406560825082405175b674a642965386508686956495829592655360
private theorem box12286_14_gram18_checked : box12286_14_gram18.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box12286_14_gram18_run (by decide +kernel)

private def box12286_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram17_right.bind (run row12286Orientation.signs 32 0x6054407370434052504242714031649072606430423021304310437570947453706290524031536032606320431043754265406560825082405175b674a65386508686956495829592655360))).map Grid.toRows)
private def box12286_14_gram19_run0 : Option (Grid 12) := box12286_14_gram19_run0Rows.map Grid.ofRows
private theorem box12286_14_gram19_run0_eq : (box12286_14_gram17_right.bind (run row12286Orientation.signs 32 0x6054407370434052504242714031649072606430423021304310437570947453706290524031536032606320431043754265406560825082405175b674a65386508686956495829592655360)) = box12286_14_gram19_run0 := by decide +kernel

private def box12286_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram19_run0.bind (run row12286Orientation.signs 6 0x605440737043405250424271))).map Grid.toRows)
private def box12286_14_gram19_run32 : Option (Grid 12) := box12286_14_gram19_run32Rows.map Grid.ofRows
private theorem box12286_14_gram19_run32_eq : (box12286_14_gram19_run0.bind (run row12286Orientation.signs 6 0x605440737043405250424271)) = box12286_14_gram19_run32 := by decide +kernel

private theorem box12286_14_gram19_run : box12286_14_gram17_right.bind (run row12286Orientation.signs 38 0x6054407370434052504242714031649072606430423021304310437570947453706290524031536032606320431043754265406560825082405175b674a65386508686956495829592655360) = box12286_14_gram19_run32 :=
  run_from_eq row12286Orientation.signs 32 6 0x6054407370434052504242714031649072606430423021304310437570947453706290524031536032606320431043754265406560825082405175b674a65386508686956495829592655360 box12286_14_gram19_run0_eq (box12286_14_gram19_run32_eq)

def box12286_14_gram19 : Tree 12 := .close 38 0x6054407370434052504242714031649072606430423021304310437570947453706290524031536032606320431043754265406560825082405175b674a65386508686956495829592655360
private theorem box12286_14_gram19_checked : box12286_14_gram19.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box12286_14_gram19_run (by decide +kernel)

def box12286_14_gram17 : Tree 12 := .split 6 0x517474a6a7b697b675b672b6 5 6 (85398311751044) box12286_14_gram18 box12286_14_gram19
private theorem box12286_14_gram17_checked : box12286_14_gram17.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box12286_14_gram17_run box12286_14_gram17_left_eq box12286_14_gram17_right_eq box12286_14_gram18_checked box12286_14_gram19_checked

private def box12286_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram16_right.bind (run row12286Orientation.signs 4 0xa9b7a7b697b672b6))).map Grid.toRows)
private def box12286_14_gram20_run0 : Option (Grid 12) := box12286_14_gram20_run0Rows.map Grid.ofRows
private theorem box12286_14_gram20_run0_eq : (box12286_14_gram16_right.bind (run row12286Orientation.signs 4 0xa9b7a7b697b672b6)) = box12286_14_gram20_run0 := by decide +kernel

private theorem box12286_14_gram20_run : box12286_14_gram16_right.bind (run row12286Orientation.signs 4 0xa9b7a7b697b672b6) = box12286_14_gram20_run0 :=
  box12286_14_gram20_run0_eq

private def box12286_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram20_run0 0 0 5 6 (85398311751044) false).map Grid.toRows)
private def box12286_14_gram20_left : Option (Grid 12) := box12286_14_gram20_leftRows.map Grid.ofRows
private theorem box12286_14_gram20_left_eq : splitChild? row12286Orientation.signs box12286_14_gram20_run0 0 0 5 6 (85398311751044) false = box12286_14_gram20_left := by decide +kernel

private def box12286_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram20_run0 0 0 5 6 (85398311751044) true).map Grid.toRows)
private def box12286_14_gram20_right : Option (Grid 12) := box12286_14_gram20_rightRows.map Grid.ofRows
private theorem box12286_14_gram20_right_eq : splitChild? row12286Orientation.signs box12286_14_gram20_run0 0 0 5 6 (85398311751044) true = box12286_14_gram20_right := by decide +kernel

private def box12286_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram20_left.bind (run row12286Orientation.signs 24 0x61a5a16561a4a1945164a172514291706130a5b972b964a942a9a9b697b670b6b296b086b89586956495b96592656052))).map Grid.toRows)
private def box12286_14_gram21_run0 : Option (Grid 12) := box12286_14_gram21_run0Rows.map Grid.ofRows
private theorem box12286_14_gram21_run0_eq : (box12286_14_gram20_left.bind (run row12286Orientation.signs 24 0x61a5a16561a4a1945164a172514291706130a5b972b964a942a9a9b697b670b6b296b086b89586956495b96592656052)) = box12286_14_gram21_run0 := by decide +kernel

private theorem box12286_14_gram21_run : box12286_14_gram20_left.bind (run row12286Orientation.signs 24 0x61a5a16561a4a1945164a172514291706130a5b972b964a942a9a9b697b670b6b296b086b89586956495b96592656052) = box12286_14_gram21_run0 :=
  box12286_14_gram21_run0_eq

def box12286_14_gram21 : Tree 12 := .close 24 0x61a5a16561a4a1945164a172514291706130a5b972b964a942a9a9b697b670b6b296b086b89586956495b96592656052
private theorem box12286_14_gram21_checked : box12286_14_gram21.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box12286_14_gram21_run (by decide +kernel)

private def box12286_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram20_right.bind (run row12286Orientation.signs 32 0xa1766154a14251424271726164517421613021306320321074a642963286619474539152645142514321613021306320431032105142403121304310536032605120426540656082508275b674a68695829542959265))).map Grid.toRows)
private def box12286_14_gram22_run0 : Option (Grid 12) := box12286_14_gram22_run0Rows.map Grid.ofRows
private theorem box12286_14_gram22_run0_eq : (box12286_14_gram20_right.bind (run row12286Orientation.signs 32 0xa1766154a14251424271726164517421613021306320321074a642963286619474539152645142514321613021306320431032105142403121304310536032605120426540656082508275b674a68695829542959265)) = box12286_14_gram22_run0 := by decide +kernel

private def box12286_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram22_run0.bind (run row12286Orientation.signs 11 0xa1766154a14251424271726164517421613021306320))).map Grid.toRows)
private def box12286_14_gram22_run32 : Option (Grid 12) := box12286_14_gram22_run32Rows.map Grid.ofRows
private theorem box12286_14_gram22_run32_eq : (box12286_14_gram22_run0.bind (run row12286Orientation.signs 11 0xa1766154a14251424271726164517421613021306320)) = box12286_14_gram22_run32 := by decide +kernel

private theorem box12286_14_gram22_run : box12286_14_gram20_right.bind (run row12286Orientation.signs 43 0xa1766154a14251424271726164517421613021306320321074a642963286619474539152645142514321613021306320431032105142403121304310536032605120426540656082508275b674a68695829542959265) = box12286_14_gram22_run32 :=
  run_from_eq row12286Orientation.signs 32 11 0xa1766154a14251424271726164517421613021306320321074a642963286619474539152645142514321613021306320431032105142403121304310536032605120426540656082508275b674a68695829542959265 box12286_14_gram22_run0_eq (box12286_14_gram22_run32_eq)

def box12286_14_gram22 : Tree 12 := .close 43 0xa1766154a14251424271726164517421613021306320321074a642963286619474539152645142514321613021306320431032105142403121304310536032605120426540656082508275b674a68695829542959265
private theorem box12286_14_gram22_checked : box12286_14_gram22.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box12286_14_gram22_run (by decide +kernel)

def box12286_14_gram20 : Tree 12 := .split 4 0xa9b7a7b697b672b6 5 6 (85398311751044) box12286_14_gram21 box12286_14_gram22
private theorem box12286_14_gram20_checked : box12286_14_gram20.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box12286_14_gram20_run box12286_14_gram20_left_eq box12286_14_gram20_right_eq box12286_14_gram21_checked box12286_14_gram22_checked

def box12286_14_gram16 : Tree 12 := .split 17 0x51426320321021303210213032102130326051206082508290524296649582959265 6 11 (-101657337074868) box12286_14_gram17 box12286_14_gram20
private theorem box12286_14_gram16_checked : box12286_14_gram16.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box12286_14_gram16_run box12286_14_gram16_left_eq box12286_14_gram16_right_eq box12286_14_gram17_checked box12286_14_gram20_checked

def box12286_14_gram14 : Tree 12 := .split 1 0xa7b6 5 6 (77545112096363) box12286_14_gram15 box12286_14_gram16
private theorem box12286_14_gram14_checked : box12286_14_gram14.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box12286_14_gram14_run box12286_14_gram14_left_eq box12286_14_gram14_right_eq box12286_14_gram15_checked box12286_14_gram16_checked

private def box12286_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram13_right.bind (run row12286Orientation.signs 4 0xb2a5a7b6a5b63210))).map Grid.toRows)
private def box12286_14_gram23_run0 : Option (Grid 12) := box12286_14_gram23_run0Rows.map Grid.ofRows
private theorem box12286_14_gram23_run0_eq : (box12286_14_gram13_right.bind (run row12286Orientation.signs 4 0xb2a5a7b6a5b63210)) = box12286_14_gram23_run0 := by decide +kernel

private theorem box12286_14_gram23_run : box12286_14_gram13_right.bind (run row12286Orientation.signs 4 0xb2a5a7b6a5b63210) = box12286_14_gram23_run0 :=
  box12286_14_gram23_run0_eq

private def box12286_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram23_run0 0 0 5 6 (77545112096363) false).map Grid.toRows)
private def box12286_14_gram23_left : Option (Grid 12) := box12286_14_gram23_leftRows.map Grid.ofRows
private theorem box12286_14_gram23_left_eq : splitChild? row12286Orientation.signs box12286_14_gram23_run0 0 0 5 6 (77545112096363) false = box12286_14_gram23_left := by decide +kernel

private def box12286_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram23_run0 0 0 5 6 (77545112096363) true).map Grid.toRows)
private def box12286_14_gram23_right : Option (Grid 12) := box12286_14_gram23_rightRows.map Grid.ofRows
private theorem box12286_14_gram23_right_eq : splitChild? row12286Orientation.signs box12286_14_gram23_run0 0 0 5 6 (77545112096363) true = box12286_14_gram23_right := by decide +kernel

private def box12286_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram23_left.bind (run row12286Orientation.signs 32 0x615451b264828462514242712170b13061306320b1205120741074ba64ba70b9b49863b760b7b397409797b672b670b6b4a674a64296b086b07664958295b385b285b965b8658465926560825062865260525360))).map Grid.toRows)
private def box12286_14_gram24_run0 : Option (Grid 12) := box12286_14_gram24_run0Rows.map Grid.ofRows
private theorem box12286_14_gram24_run0_eq : (box12286_14_gram23_left.bind (run row12286Orientation.signs 32 0x615451b264828462514242712170b13061306320b1205120741074ba64ba70b9b49863b760b7b397409797b672b670b6b4a674a64296b086b07664958295b385b285b965b8658465926560825062865260525360)) = box12286_14_gram24_run0 := by decide +kernel

private def box12286_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram24_run0.bind (run row12286Orientation.signs 10 0x615451b264828462514242712170b13061306320))).map Grid.toRows)
private def box12286_14_gram24_run32 : Option (Grid 12) := box12286_14_gram24_run32Rows.map Grid.ofRows
private theorem box12286_14_gram24_run32_eq : (box12286_14_gram24_run0.bind (run row12286Orientation.signs 10 0x615451b264828462514242712170b13061306320)) = box12286_14_gram24_run32 := by decide +kernel

private theorem box12286_14_gram24_run : box12286_14_gram23_left.bind (run row12286Orientation.signs 42 0x615451b264828462514242712170b13061306320b1205120741074ba64ba70b9b49863b760b7b397409797b672b670b6b4a674a64296b086b07664958295b385b285b965b8658465926560825062865260525360) = box12286_14_gram24_run32 :=
  run_from_eq row12286Orientation.signs 32 10 0x615451b264828462514242712170b13061306320b1205120741074ba64ba70b9b49863b760b7b397409797b672b670b6b4a674a64296b086b07664958295b385b285b965b8658465926560825062865260525360 box12286_14_gram24_run0_eq (box12286_14_gram24_run32_eq)

def box12286_14_gram24 : Tree 12 := .close 42 0x615451b264828462514242712170b13061306320b1205120741074ba64ba70b9b49863b760b7b397409797b672b670b6b4a674a64296b086b07664958295b385b285b965b8658465926560825062865260525360
private theorem box12286_14_gram24_checked : box12286_14_gram24.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box12286_14_gram24_run (by decide +kernel)

private def box12286_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram23_right.bind (run row12286Orientation.signs 14 0x61baa194917061306320b120a9b670b6b086b865a9b7b1978695b965))).map Grid.toRows)
private def box12286_14_gram25_run0 : Option (Grid 12) := box12286_14_gram25_run0Rows.map Grid.ofRows
private theorem box12286_14_gram25_run0_eq : (box12286_14_gram23_right.bind (run row12286Orientation.signs 14 0x61baa194917061306320b120a9b670b6b086b865a9b7b1978695b965)) = box12286_14_gram25_run0 := by decide +kernel

private theorem box12286_14_gram25_run : box12286_14_gram23_right.bind (run row12286Orientation.signs 14 0x61baa194917061306320b120a9b670b6b086b865a9b7b1978695b965) = box12286_14_gram25_run0 :=
  box12286_14_gram25_run0_eq

def box12286_14_gram25 : Tree 12 := .close 14 0x61baa194917061306320b120a9b670b6b086b865a9b7b1978695b965
private theorem box12286_14_gram25_checked : box12286_14_gram25.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box12286_14_gram25_run (by decide +kernel)

def box12286_14_gram23 : Tree 12 := .split 4 0xb2a5a7b6a5b63210 5 6 (77545112096363) box12286_14_gram24 box12286_14_gram25
private theorem box12286_14_gram23_checked : box12286_14_gram23.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box12286_14_gram23_run box12286_14_gram23_left_eq box12286_14_gram23_right_eq box12286_14_gram24_checked box12286_14_gram25_checked

def box12286_14_gram13 : Tree 12 := .split 22 0x2130321021303210213032102130905232606582608250825062869564958295926565826082b05282959265 6 11 (-91246054958274) box12286_14_gram14 box12286_14_gram23
private theorem box12286_14_gram13_checked : box12286_14_gram13.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box12286_14_gram13_run box12286_14_gram13_left_eq box12286_14_gram13_right_eq box12286_14_gram14_checked box12286_14_gram23_checked

private def box12286_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram12_right.bind (run row12286Orientation.signs 6 0x2130b0623260608264a58695))).map Grid.toRows)
private def box12286_14_gram26_run0 : Option (Grid 12) := box12286_14_gram26_run0Rows.map Grid.ofRows
private theorem box12286_14_gram26_run0_eq : (box12286_14_gram12_right.bind (run row12286Orientation.signs 6 0x2130b0623260608264a58695)) = box12286_14_gram26_run0 := by decide +kernel

private theorem box12286_14_gram26_run : box12286_14_gram12_right.bind (run row12286Orientation.signs 6 0x2130b0623260608264a58695) = box12286_14_gram26_run0 :=
  box12286_14_gram26_run0_eq

private def box12286_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram26_run0 0 0 6 11 (-91246054958274) false).map Grid.toRows)
private def box12286_14_gram26_left : Option (Grid 12) := box12286_14_gram26_leftRows.map Grid.ofRows
private theorem box12286_14_gram26_left_eq : splitChild? row12286Orientation.signs box12286_14_gram26_run0 0 0 6 11 (-91246054958274) false = box12286_14_gram26_left := by decide +kernel

private def box12286_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram26_run0 0 0 6 11 (-91246054958274) true).map Grid.toRows)
private def box12286_14_gram26_right : Option (Grid 12) := box12286_14_gram26_rightRows.map Grid.ofRows
private theorem box12286_14_gram26_right_eq : splitChild? row12286Orientation.signs box12286_14_gram26_run0 0 0 6 11 (-91246054958274) true = box12286_14_gram26_right := by decide +kernel

private def box12286_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram26_left.bind (run row12286Orientation.signs 5 0x3210a7b672b621303210))).map Grid.toRows)
private def box12286_14_gram27_run0 : Option (Grid 12) := box12286_14_gram27_run0Rows.map Grid.ofRows
private theorem box12286_14_gram27_run0_eq : (box12286_14_gram26_left.bind (run row12286Orientation.signs 5 0x3210a7b672b621303210)) = box12286_14_gram27_run0 := by decide +kernel

private theorem box12286_14_gram27_run : box12286_14_gram26_left.bind (run row12286Orientation.signs 5 0x3210a7b672b621303210) = box12286_14_gram27_run0 :=
  box12286_14_gram27_run0_eq

private def box12286_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram27_run0 0 0 5 6 (111339933914586) false).map Grid.toRows)
private def box12286_14_gram27_left : Option (Grid 12) := box12286_14_gram27_leftRows.map Grid.ofRows
private theorem box12286_14_gram27_left_eq : splitChild? row12286Orientation.signs box12286_14_gram27_run0 0 0 5 6 (111339933914586) false = box12286_14_gram27_left := by decide +kernel

private def box12286_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram27_run0 0 0 5 6 (111339933914586) true).map Grid.toRows)
private def box12286_14_gram27_right : Option (Grid 12) := box12286_14_gram27_rightRows.map Grid.ofRows
private theorem box12286_14_gram27_right_eq : splitChild? row12286Orientation.signs box12286_14_gram27_run0 0 0 5 6 (111339933914586) true = box12286_14_gram27_right := by decide +kernel

private def box12286_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram27_left.bind (run row12286Orientation.signs 32 0xa17661546452a1425142427172614251213074a642963286514274516451613021306320321074a66194645291525142425121303210514221303260512050864265608275b64296869582959265))).map Grid.toRows)
private def box12286_14_gram28_run0 : Option (Grid 12) := box12286_14_gram28_run0Rows.map Grid.ofRows
private theorem box12286_14_gram28_run0_eq : (box12286_14_gram27_left.bind (run row12286Orientation.signs 32 0xa17661546452a1425142427172614251213074a642963286514274516451613021306320321074a66194645291525142425121303210514221303260512050864265608275b64296869582959265)) = box12286_14_gram28_run0 := by decide +kernel

private def box12286_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram28_run0.bind (run row12286Orientation.signs 7 0xa17661546452a142514242717261))).map Grid.toRows)
private def box12286_14_gram28_run32 : Option (Grid 12) := box12286_14_gram28_run32Rows.map Grid.ofRows
private theorem box12286_14_gram28_run32_eq : (box12286_14_gram28_run0.bind (run row12286Orientation.signs 7 0xa17661546452a142514242717261)) = box12286_14_gram28_run32 := by decide +kernel

private theorem box12286_14_gram28_run : box12286_14_gram27_left.bind (run row12286Orientation.signs 39 0xa17661546452a1425142427172614251213074a642963286514274516451613021306320321074a66194645291525142425121303210514221303260512050864265608275b64296869582959265) = box12286_14_gram28_run32 :=
  run_from_eq row12286Orientation.signs 32 7 0xa17661546452a1425142427172614251213074a642963286514274516451613021306320321074a66194645291525142425121303210514221303260512050864265608275b64296869582959265 box12286_14_gram28_run0_eq (box12286_14_gram28_run32_eq)

def box12286_14_gram28 : Tree 12 := .close 39 0xa17661546452a1425142427172614251213074a642963286514274516451613021306320321074a66194645291525142425121303210514221303260512050864265608275b64296869582959265
private theorem box12286_14_gram28_checked : box12286_14_gram28.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box12286_14_gram28_run (by decide +kernel)

private def box12286_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram27_right.bind (run row12286Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12286_14_gram29_run0 : Option (Grid 12) := box12286_14_gram29_run0Rows.map Grid.ofRows
private theorem box12286_14_gram29_run0_eq : (box12286_14_gram27_right.bind (run row12286Orientation.signs 1 0xb065)) = box12286_14_gram29_run0 := by decide +kernel

private theorem box12286_14_gram29_run : box12286_14_gram27_right.bind (run row12286Orientation.signs 1 0xb065) = box12286_14_gram29_run0 :=
  box12286_14_gram29_run0_eq

def box12286_14_gram29 : Tree 12 := .close 1 0xb065
private theorem box12286_14_gram29_checked : box12286_14_gram29.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box12286_14_gram29_run (by decide +kernel)

def box12286_14_gram27 : Tree 12 := .split 5 0x3210a7b672b621303210 5 6 (111339933914586) box12286_14_gram28 box12286_14_gram29
private theorem box12286_14_gram27_checked : box12286_14_gram27.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box12286_14_gram27_run box12286_14_gram27_left_eq box12286_14_gram27_right_eq box12286_14_gram28_checked box12286_14_gram29_checked

private def box12286_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram26_right.bind (run row12286Orientation.signs 4 0x3210a7b621303210))).map Grid.toRows)
private def box12286_14_gram30_run0 : Option (Grid 12) := box12286_14_gram30_run0Rows.map Grid.ofRows
private theorem box12286_14_gram30_run0_eq : (box12286_14_gram26_right.bind (run row12286Orientation.signs 4 0x3210a7b621303210)) = box12286_14_gram30_run0 := by decide +kernel

private theorem box12286_14_gram30_run : box12286_14_gram26_right.bind (run row12286Orientation.signs 4 0x3210a7b621303210) = box12286_14_gram30_run0 :=
  box12286_14_gram30_run0_eq

private def box12286_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram30_run0 0 0 5 6 (111339933914586) false).map Grid.toRows)
private def box12286_14_gram30_left : Option (Grid 12) := box12286_14_gram30_leftRows.map Grid.ofRows
private theorem box12286_14_gram30_left_eq : splitChild? row12286Orientation.signs box12286_14_gram30_run0 0 0 5 6 (111339933914586) false = box12286_14_gram30_left := by decide +kernel

private def box12286_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram30_run0 0 0 5 6 (111339933914586) true).map Grid.toRows)
private def box12286_14_gram30_right : Option (Grid 12) := box12286_14_gram30_rightRows.map Grid.ofRows
private theorem box12286_14_gram30_right_eq : splitChild? row12286Orientation.signs box12286_14_gram30_run0 0 0 5 6 (111339933914586) true = box12286_14_gram30_right := by decide +kernel

private def box12286_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram30_left.bind (run row12286Orientation.signs 32 0xa2412130321042963286a17663546154645351424321613021304296538632866451632043103210645251424251403161302130632043103210514221303260512050864265406560825082536042965086869582959265))).map Grid.toRows)
private def box12286_14_gram31_run0 : Option (Grid 12) := box12286_14_gram31_run0Rows.map Grid.ofRows
private theorem box12286_14_gram31_run0_eq : (box12286_14_gram30_left.bind (run row12286Orientation.signs 32 0xa2412130321042963286a17663546154645351424321613021304296538632866451632043103210645251424251403161302130632043103210514221303260512050864265406560825082536042965086869582959265)) = box12286_14_gram31_run0 := by decide +kernel

private def box12286_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram31_run0.bind (run row12286Orientation.signs 12 0xa2412130321042963286a176635461546453514243216130))).map Grid.toRows)
private def box12286_14_gram31_run32 : Option (Grid 12) := box12286_14_gram31_run32Rows.map Grid.ofRows
private theorem box12286_14_gram31_run32_eq : (box12286_14_gram31_run0.bind (run row12286Orientation.signs 12 0xa2412130321042963286a176635461546453514243216130)) = box12286_14_gram31_run32 := by decide +kernel

private theorem box12286_14_gram31_run : box12286_14_gram30_left.bind (run row12286Orientation.signs 44 0xa2412130321042963286a17663546154645351424321613021304296538632866451632043103210645251424251403161302130632043103210514221303260512050864265406560825082536042965086869582959265) = box12286_14_gram31_run32 :=
  run_from_eq row12286Orientation.signs 32 12 0xa2412130321042963286a17663546154645351424321613021304296538632866451632043103210645251424251403161302130632043103210514221303260512050864265406560825082536042965086869582959265 box12286_14_gram31_run0_eq (box12286_14_gram31_run32_eq)

def box12286_14_gram31 : Tree 12 := .close 44 0xa2412130321042963286a17663546154645351424321613021304296538632866451632043103210645251424251403161302130632043103210514221303260512050864265406560825082536042965086869582959265
private theorem box12286_14_gram31_checked : box12286_14_gram31.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box12286_14_gram31_run (by decide +kernel)

private def box12286_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram30_right.bind (run row12286Orientation.signs 31 0xa1b7b1a7b1a671a6b186b176a1768165615464526152a142514242512130326061306320b1205120b086508660825142429664a586958295b865b2659265))).map Grid.toRows)
private def box12286_14_gram32_run0 : Option (Grid 12) := box12286_14_gram32_run0Rows.map Grid.ofRows
private theorem box12286_14_gram32_run0_eq : (box12286_14_gram30_right.bind (run row12286Orientation.signs 31 0xa1b7b1a7b1a671a6b186b176a1768165615464526152a142514242512130326061306320b1205120b086508660825142429664a586958295b865b2659265)) = box12286_14_gram32_run0 := by decide +kernel

private theorem box12286_14_gram32_run : box12286_14_gram30_right.bind (run row12286Orientation.signs 31 0xa1b7b1a7b1a671a6b186b176a1768165615464526152a142514242512130326061306320b1205120b086508660825142429664a586958295b865b2659265) = box12286_14_gram32_run0 :=
  box12286_14_gram32_run0_eq

def box12286_14_gram32 : Tree 12 := .close 31 0xa1b7b1a7b1a671a6b186b176a1768165615464526152a142514242512130326061306320b1205120b086508660825142429664a586958295b865b2659265
private theorem box12286_14_gram32_checked : box12286_14_gram32.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box12286_14_gram32_run (by decide +kernel)

def box12286_14_gram30 : Tree 12 := .split 4 0x3210a7b621303210 5 6 (111339933914586) box12286_14_gram31 box12286_14_gram32
private theorem box12286_14_gram30_checked : box12286_14_gram30.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box12286_14_gram30_run box12286_14_gram30_left_eq box12286_14_gram30_right_eq box12286_14_gram31_checked box12286_14_gram32_checked

def box12286_14_gram26 : Tree 12 := .split 6 0x2130b0623260608264a58695 6 11 (-91246054958274) box12286_14_gram27 box12286_14_gram30
private theorem box12286_14_gram26_checked : box12286_14_gram26.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box12286_14_gram26_run box12286_14_gram26_left_eq box12286_14_gram26_right_eq box12286_14_gram27_checked box12286_14_gram30_checked

def box12286_14_gram12 : Tree 12 := .split 0 0x0 5 6 (93251511405726) box12286_14_gram13 box12286_14_gram26
private theorem box12286_14_gram12_checked : box12286_14_gram12.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box12286_14_gram12_run box12286_14_gram12_left_eq box12286_14_gram12_right_eq box12286_14_gram13_checked box12286_14_gram26_checked

private def box12286_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram11_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6))).map Grid.toRows)
private def box12286_14_gram33_run0 : Option (Grid 12) := box12286_14_gram33_run0Rows.map Grid.ofRows
private theorem box12286_14_gram33_run0_eq : (box12286_14_gram11_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6)) = box12286_14_gram33_run0 := by decide +kernel

private theorem box12286_14_gram33_run : box12286_14_gram11_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6) = box12286_14_gram33_run0 :=
  box12286_14_gram33_run0_eq

def box12286_14_gram33 : Tree 12 := .close 2 0xa6b7a7b6
private theorem box12286_14_gram33_checked : box12286_14_gram33.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box12286_14_gram33_run (by decide +kernel)

def box12286_14_gram11 : Tree 12 := .split 0 0x0 6 11 (-70423490725086) box12286_14_gram12 box12286_14_gram33
private theorem box12286_14_gram11_checked : box12286_14_gram11.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box12286_14_gram11_run box12286_14_gram11_left_eq box12286_14_gram11_right_eq box12286_14_gram12_checked box12286_14_gram33_checked

private def box12286_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram10_right.bind (run row12286Orientation.signs 6 0x213032102130321064a5a765))).map Grid.toRows)
private def box12286_14_gram34_run0 : Option (Grid 12) := box12286_14_gram34_run0Rows.map Grid.ofRows
private theorem box12286_14_gram34_run0_eq : (box12286_14_gram10_right.bind (run row12286Orientation.signs 6 0x213032102130321064a5a765)) = box12286_14_gram34_run0 := by decide +kernel

private theorem box12286_14_gram34_run : box12286_14_gram10_right.bind (run row12286Orientation.signs 6 0x213032102130321064a5a765) = box12286_14_gram34_run0 :=
  box12286_14_gram34_run0_eq

private def box12286_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram34_run0 0 0 6 11 (-70423490725086) false).map Grid.toRows)
private def box12286_14_gram34_left : Option (Grid 12) := box12286_14_gram34_leftRows.map Grid.ofRows
private theorem box12286_14_gram34_left_eq : splitChild? row12286Orientation.signs box12286_14_gram34_run0 0 0 6 11 (-70423490725086) false = box12286_14_gram34_left := by decide +kernel

private def box12286_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_14_gram34_run0 0 0 6 11 (-70423490725086) true).map Grid.toRows)
private def box12286_14_gram34_right : Option (Grid 12) := box12286_14_gram34_rightRows.map Grid.ofRows
private theorem box12286_14_gram34_right_eq : splitChild? row12286Orientation.signs box12286_14_gram34_run0 0 0 6 11 (-70423490725086) true = box12286_14_gram34_right := by decide +kernel

private def box12286_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram34_left.bind (run row12286Orientation.signs 32 0xa17661a4a1424251a241613021306320512032105086a17560825142326021305120a5b675b64296508692b542a586958295b26592656082326065b9a5b6b6958295b985b865608292b586958295b265926565b9b985b8653210))).map Grid.toRows)
private def box12286_14_gram35_run0 : Option (Grid 12) := box12286_14_gram35_run0Rows.map Grid.ofRows
private theorem box12286_14_gram35_run0_eq : (box12286_14_gram34_left.bind (run row12286Orientation.signs 32 0xa17661a4a1424251a241613021306320512032105086a17560825142326021305120a5b675b64296508692b542a586958295b26592656082326065b9a5b6b6958295b985b865608292b586958295b265926565b9b985b8653210)) = box12286_14_gram35_run0 := by decide +kernel

private def box12286_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram35_run0.bind (run row12286Orientation.signs 13 0xa17661a4a1424251a241613021306320512032105086a1756082))).map Grid.toRows)
private def box12286_14_gram35_run32 : Option (Grid 12) := box12286_14_gram35_run32Rows.map Grid.ofRows
private theorem box12286_14_gram35_run32_eq : (box12286_14_gram35_run0.bind (run row12286Orientation.signs 13 0xa17661a4a1424251a241613021306320512032105086a1756082)) = box12286_14_gram35_run32 := by decide +kernel

private theorem box12286_14_gram35_run : box12286_14_gram34_left.bind (run row12286Orientation.signs 45 0xa17661a4a1424251a241613021306320512032105086a17560825142326021305120a5b675b64296508692b542a586958295b26592656082326065b9a5b6b6958295b985b865608292b586958295b265926565b9b985b8653210) = box12286_14_gram35_run32 :=
  run_from_eq row12286Orientation.signs 32 13 0xa17661a4a1424251a241613021306320512032105086a17560825142326021305120a5b675b64296508692b542a586958295b26592656082326065b9a5b6b6958295b985b865608292b586958295b265926565b9b985b8653210 box12286_14_gram35_run0_eq (box12286_14_gram35_run32_eq)

def box12286_14_gram35 : Tree 12 := .close 45 0xa17661a4a1424251a241613021306320512032105086a17560825142326021305120a5b675b64296508692b542a586958295b26592656082326065b9a5b6b6958295b985b865608292b586958295b265926565b9b985b8653210
private theorem box12286_14_gram35_checked : box12286_14_gram35.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box12286_14_gram35_run (by decide +kernel)

private def box12286_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_14_gram34_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6))).map Grid.toRows)
private def box12286_14_gram36_run0 : Option (Grid 12) := box12286_14_gram36_run0Rows.map Grid.ofRows
private theorem box12286_14_gram36_run0_eq : (box12286_14_gram34_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6)) = box12286_14_gram36_run0 := by decide +kernel

private theorem box12286_14_gram36_run : box12286_14_gram34_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6) = box12286_14_gram36_run0 :=
  box12286_14_gram36_run0_eq

def box12286_14_gram36 : Tree 12 := .close 2 0xa6b7a7b6
private theorem box12286_14_gram36_checked : box12286_14_gram36.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box12286_14_gram36_run (by decide +kernel)

def box12286_14_gram34 : Tree 12 := .split 6 0x213032102130321064a5a765 6 11 (-70423490725086) box12286_14_gram35 box12286_14_gram36
private theorem box12286_14_gram34_checked : box12286_14_gram34.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box12286_14_gram34_run box12286_14_gram34_left_eq box12286_14_gram34_right_eq box12286_14_gram35_checked box12286_14_gram36_checked

def box12286_14_gram10 : Tree 12 := .split 0 0x0 5 6 (129428356423446) box12286_14_gram11 box12286_14_gram34
private theorem box12286_14_gram10_checked : box12286_14_gram10.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12286_14_gram10_run box12286_14_gram10_left_eq box12286_14_gram10_right_eq box12286_14_gram11_checked box12286_14_gram34_checked

def box12286_14_gram0 : Tree 12 := .split 1 0xb397 6 11 (-112068619191461) box12286_14_gram1 box12286_14_gram10
private theorem box12286_14_gram0_checked : box12286_14_gram0.checkToFrom row12286Orientation.signs (fun _ => false) box12286_14_start = true :=
  Tree.checkToFrom_split_eq box12286_14_gram0_run box12286_14_gram0_left_eq box12286_14_gram0_right_eq box12286_14_gram1_checked box12286_14_gram10_checked

def box12286_14 : CoherenceTree 12 := .box box12286_14_gram0

theorem box12286_14_checked : box12286_14.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12286Pattern) (s := row12286Orientation.signs) (cuts := row12286Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12286_14_gram0)
    box12286_14_start_eq box12286_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
