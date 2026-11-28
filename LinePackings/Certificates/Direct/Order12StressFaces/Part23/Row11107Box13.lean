module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11107 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11107_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11107Pattern row11107Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11107_13_start : Option (Grid 12) := box11107_13_startRows.map Grid.ofRows
private theorem box11107_13_start_eq : (some (angleStart row11107Pattern row11107Cuts (208959985835573, 209329421742506))) = box11107_13_start := by decide +kernel

private def box11107_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_start.bind (run row11107Orientation.signs 5 0x402121404021b4a9b387))).map Grid.toRows)
private def box11107_13_gram0_run0 : Option (Grid 12) := box11107_13_gram0_run0Rows.map Grid.ofRows
private theorem box11107_13_gram0_run0_eq : (box11107_13_start.bind (run row11107Orientation.signs 5 0x402121404021b4a9b387)) = box11107_13_gram0_run0 := by decide +kernel

private theorem box11107_13_gram0_run : box11107_13_start.bind (run row11107Orientation.signs 5 0x402121404021b4a9b387) = box11107_13_gram0_run0 :=
  box11107_13_gram0_run0_eq

private def box11107_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram0_run0 0 0 1 9 (121023470286590) false).map Grid.toRows)
private def box11107_13_gram0_left : Option (Grid 12) := box11107_13_gram0_leftRows.map Grid.ofRows
private theorem box11107_13_gram0_left_eq : splitChild? row11107Orientation.signs box11107_13_gram0_run0 0 0 1 9 (121023470286590) false = box11107_13_gram0_left := by decide +kernel

private def box11107_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram0_run0 0 0 1 9 (121023470286590) true).map Grid.toRows)
private def box11107_13_gram0_right : Option (Grid 12) := box11107_13_gram0_rightRows.map Grid.ofRows
private theorem box11107_13_gram0_right_eq : splitChild? row11107Orientation.signs box11107_13_gram0_run0 0 0 1 9 (121023470286590) true = box11107_13_gram0_right := by decide +kernel

private def box11107_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram0_left.bind (run row11107Orientation.signs 1 0xa194))).map Grid.toRows)
private def box11107_13_gram1_run0 : Option (Grid 12) := box11107_13_gram1_run0Rows.map Grid.ofRows
private theorem box11107_13_gram1_run0_eq : (box11107_13_gram0_left.bind (run row11107Orientation.signs 1 0xa194)) = box11107_13_gram1_run0 := by decide +kernel

private theorem box11107_13_gram1_run : box11107_13_gram0_left.bind (run row11107Orientation.signs 1 0xa194) = box11107_13_gram1_run0 :=
  box11107_13_gram1_run0_eq

private def box11107_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram1_run0 0 0 3 9 (121023470286590) false).map Grid.toRows)
private def box11107_13_gram1_left : Option (Grid 12) := box11107_13_gram1_leftRows.map Grid.ofRows
private theorem box11107_13_gram1_left_eq : splitChild? row11107Orientation.signs box11107_13_gram1_run0 0 0 3 9 (121023470286590) false = box11107_13_gram1_left := by decide +kernel

private def box11107_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram1_run0 0 0 3 9 (121023470286590) true).map Grid.toRows)
private def box11107_13_gram1_right : Option (Grid 12) := box11107_13_gram1_rightRows.map Grid.ofRows
private theorem box11107_13_gram1_right_eq : splitChild? row11107Orientation.signs box11107_13_gram1_run0 0 0 3 9 (121023470286590) true = box11107_13_gram1_right := by decide +kernel

private def box11107_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram1_left.bind (run row11107Orientation.signs 1 0xa398))).map Grid.toRows)
private def box11107_13_gram2_run0 : Option (Grid 12) := box11107_13_gram2_run0Rows.map Grid.ofRows
private theorem box11107_13_gram2_run0_eq : (box11107_13_gram1_left.bind (run row11107Orientation.signs 1 0xa398)) = box11107_13_gram2_run0 := by decide +kernel

private theorem box11107_13_gram2_run : box11107_13_gram1_left.bind (run row11107Orientation.signs 1 0xa398) = box11107_13_gram2_run0 :=
  box11107_13_gram2_run0_eq

private def box11107_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram2_run0 0 0 1 9 (76870494558632) false).map Grid.toRows)
private def box11107_13_gram2_left : Option (Grid 12) := box11107_13_gram2_leftRows.map Grid.ofRows
private theorem box11107_13_gram2_left_eq : splitChild? row11107Orientation.signs box11107_13_gram2_run0 0 0 1 9 (76870494558632) false = box11107_13_gram2_left := by decide +kernel

private def box11107_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram2_run0 0 0 1 9 (76870494558632) true).map Grid.toRows)
private def box11107_13_gram2_right : Option (Grid 12) := box11107_13_gram2_rightRows.map Grid.ofRows
private theorem box11107_13_gram2_right_eq : splitChild? row11107Orientation.signs box11107_13_gram2_run0 0 0 1 9 (76870494558632) true = box11107_13_gram2_right := by decide +kernel

private def box11107_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram2_left.bind (run row11107Orientation.signs 7 0x61b7b197769171b9b1a9b1a4a194))).map Grid.toRows)
private def box11107_13_gram3_run0 : Option (Grid 12) := box11107_13_gram3_run0Rows.map Grid.ofRows
private theorem box11107_13_gram3_run0_eq : (box11107_13_gram2_left.bind (run row11107Orientation.signs 7 0x61b7b197769171b9b1a9b1a4a194)) = box11107_13_gram3_run0 := by decide +kernel

private theorem box11107_13_gram3_run : box11107_13_gram2_left.bind (run row11107Orientation.signs 7 0x61b7b197769171b9b1a9b1a4a194) = box11107_13_gram3_run0 :=
  box11107_13_gram3_run0_eq

def box11107_13_gram3 : Tree 12 := .close 7 0x61b7b197769171b9b1a9b1a4a194
private theorem box11107_13_gram3_checked : box11107_13_gram3.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram3_run (by decide +kernel)

private theorem box11107_13_gram4_run : box11107_13_gram2_right.bind (run row11107Orientation.signs 0 0x0) = box11107_13_gram2_right :=
  run_from_zero row11107Orientation.signs 0 box11107_13_gram2_right

private def box11107_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram2_right 0 0 3 9 (76870494558632) false).map Grid.toRows)
private def box11107_13_gram4_left : Option (Grid 12) := box11107_13_gram4_leftRows.map Grid.ofRows
private theorem box11107_13_gram4_left_eq : splitChild? row11107Orientation.signs box11107_13_gram2_right 0 0 3 9 (76870494558632) false = box11107_13_gram4_left := by decide +kernel

private def box11107_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram2_right 0 0 3 9 (76870494558632) true).map Grid.toRows)
private def box11107_13_gram4_right : Option (Grid 12) := box11107_13_gram4_rightRows.map Grid.ofRows
private theorem box11107_13_gram4_right_eq : splitChild? row11107Orientation.signs box11107_13_gram2_right 0 0 3 9 (76870494558632) true = box11107_13_gram4_right := by decide +kernel

private def box11107_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram4_left.bind (run row11107Orientation.signs 5 0x93baa3b9b3a9b397a391))).map Grid.toRows)
private def box11107_13_gram5_run0 : Option (Grid 12) := box11107_13_gram5_run0Rows.map Grid.ofRows
private theorem box11107_13_gram5_run0_eq : (box11107_13_gram4_left.bind (run row11107Orientation.signs 5 0x93baa3b9b3a9b397a391)) = box11107_13_gram5_run0 := by decide +kernel

private theorem box11107_13_gram5_run : box11107_13_gram4_left.bind (run row11107Orientation.signs 5 0x93baa3b9b3a9b397a391) = box11107_13_gram5_run0 :=
  box11107_13_gram5_run0_eq

def box11107_13_gram5 : Tree 12 := .close 5 0x93baa3b9b3a9b397a391
private theorem box11107_13_gram5_checked : box11107_13_gram5.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram5_run (by decide +kernel)

private def box11107_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram4_right.bind (run row11107Orientation.signs 5 0xa931a3b9a3b7b3979783))).map Grid.toRows)
private def box11107_13_gram6_run0 : Option (Grid 12) := box11107_13_gram6_run0Rows.map Grid.ofRows
private theorem box11107_13_gram6_run0_eq : (box11107_13_gram4_right.bind (run row11107Orientation.signs 5 0xa931a3b9a3b7b3979783)) = box11107_13_gram6_run0 := by decide +kernel

private theorem box11107_13_gram6_run : box11107_13_gram4_right.bind (run row11107Orientation.signs 5 0xa931a3b9a3b7b3979783) = box11107_13_gram6_run0 :=
  box11107_13_gram6_run0_eq

def box11107_13_gram6 : Tree 12 := .close 5 0xa931a3b9a3b7b3979783
private theorem box11107_13_gram6_checked : box11107_13_gram6.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram6_run (by decide +kernel)

def box11107_13_gram4 : Tree 12 := .split 0 0x0 3 9 (76870494558632) box11107_13_gram5 box11107_13_gram6
private theorem box11107_13_gram4_checked : box11107_13_gram4.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram4_run box11107_13_gram4_left_eq box11107_13_gram4_right_eq box11107_13_gram5_checked box11107_13_gram6_checked

def box11107_13_gram2 : Tree 12 := .split 1 0xa398 1 9 (76870494558632) box11107_13_gram3 box11107_13_gram4
private theorem box11107_13_gram2_checked : box11107_13_gram2.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram2_run box11107_13_gram2_left_eq box11107_13_gram2_right_eq box11107_13_gram3_checked box11107_13_gram4_checked

private def box11107_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram1_right.bind (run row11107Orientation.signs 3 0x403143104391))).map Grid.toRows)
private def box11107_13_gram7_run0 : Option (Grid 12) := box11107_13_gram7_run0Rows.map Grid.ofRows
private theorem box11107_13_gram7_run0_eq : (box11107_13_gram1_right.bind (run row11107Orientation.signs 3 0x403143104391)) = box11107_13_gram7_run0 := by decide +kernel

private theorem box11107_13_gram7_run : box11107_13_gram1_right.bind (run row11107Orientation.signs 3 0x403143104391) = box11107_13_gram7_run0 :=
  box11107_13_gram7_run0_eq

private def box11107_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram7_run0 0 0 1 9 (76870494558632) false).map Grid.toRows)
private def box11107_13_gram7_left : Option (Grid 12) := box11107_13_gram7_leftRows.map Grid.ofRows
private theorem box11107_13_gram7_left_eq : splitChild? row11107Orientation.signs box11107_13_gram7_run0 0 0 1 9 (76870494558632) false = box11107_13_gram7_left := by decide +kernel

private def box11107_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram7_run0 0 0 1 9 (76870494558632) true).map Grid.toRows)
private def box11107_13_gram7_right : Option (Grid 12) := box11107_13_gram7_rightRows.map Grid.ofRows
private theorem box11107_13_gram7_right_eq : splitChild? row11107Orientation.signs box11107_13_gram7_run0 0 0 1 9 (76870494558632) true = box11107_13_gram7_right := by decide +kernel

private def box11107_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram7_left.bind (run row11107Orientation.signs 5 0xa9b79783a79193414310))).map Grid.toRows)
private def box11107_13_gram8_run0 : Option (Grid 12) := box11107_13_gram8_run0Rows.map Grid.ofRows
private theorem box11107_13_gram8_run0_eq : (box11107_13_gram7_left.bind (run row11107Orientation.signs 5 0xa9b79783a79193414310)) = box11107_13_gram8_run0 := by decide +kernel

private theorem box11107_13_gram8_run : box11107_13_gram7_left.bind (run row11107Orientation.signs 5 0xa9b79783a79193414310) = box11107_13_gram8_run0 :=
  box11107_13_gram8_run0_eq

def box11107_13_gram8 : Tree 12 := .close 5 0xa9b79783a79193414310
private theorem box11107_13_gram8_checked : box11107_13_gram8.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram8_run (by decide +kernel)

private def box11107_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram7_right.bind (run row11107Orientation.signs 6 0x4031431040314310a7914391))).map Grid.toRows)
private def box11107_13_gram9_run0 : Option (Grid 12) := box11107_13_gram9_run0Rows.map Grid.ofRows
private theorem box11107_13_gram9_run0_eq : (box11107_13_gram7_right.bind (run row11107Orientation.signs 6 0x4031431040314310a7914391)) = box11107_13_gram9_run0 := by decide +kernel

private theorem box11107_13_gram9_run : box11107_13_gram7_right.bind (run row11107Orientation.signs 6 0x4031431040314310a7914391) = box11107_13_gram9_run0 :=
  box11107_13_gram9_run0_eq

private def box11107_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram9_run0 0 0 3 9 (154305360036306) false).map Grid.toRows)
private def box11107_13_gram9_left : Option (Grid 12) := box11107_13_gram9_leftRows.map Grid.ofRows
private theorem box11107_13_gram9_left_eq : splitChild? row11107Orientation.signs box11107_13_gram9_run0 0 0 3 9 (154305360036306) false = box11107_13_gram9_left := by decide +kernel

private def box11107_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram9_run0 0 0 3 9 (154305360036306) true).map Grid.toRows)
private def box11107_13_gram9_right : Option (Grid 12) := box11107_13_gram9_rightRows.map Grid.ofRows
private theorem box11107_13_gram9_right_eq : splitChild? row11107Orientation.signs box11107_13_gram9_run0 0 0 3 9 (154305360036306) true = box11107_13_gram9_right := by decide +kernel

private def box11107_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram9_left.bind (run row11107Orientation.signs 4 0x97baa7b9a9b79783))).map Grid.toRows)
private def box11107_13_gram10_run0 : Option (Grid 12) := box11107_13_gram10_run0Rows.map Grid.ofRows
private theorem box11107_13_gram10_run0_eq : (box11107_13_gram9_left.bind (run row11107Orientation.signs 4 0x97baa7b9a9b79783)) = box11107_13_gram10_run0 := by decide +kernel

private theorem box11107_13_gram10_run : box11107_13_gram9_left.bind (run row11107Orientation.signs 4 0x97baa7b9a9b79783) = box11107_13_gram10_run0 :=
  box11107_13_gram10_run0_eq

def box11107_13_gram10 : Tree 12 := .close 4 0x97baa7b9a9b79783
private theorem box11107_13_gram10_checked : box11107_13_gram10.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram10_run (by decide +kernel)

private def box11107_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram9_right.bind (run row11107Orientation.signs 12 0xa9b79783a791934143109783934140314310439140314310))).map Grid.toRows)
private def box11107_13_gram11_run0 : Option (Grid 12) := box11107_13_gram11_run0Rows.map Grid.ofRows
private theorem box11107_13_gram11_run0_eq : (box11107_13_gram9_right.bind (run row11107Orientation.signs 12 0xa9b79783a791934143109783934140314310439140314310)) = box11107_13_gram11_run0 := by decide +kernel

private theorem box11107_13_gram11_run : box11107_13_gram9_right.bind (run row11107Orientation.signs 12 0xa9b79783a791934143109783934140314310439140314310) = box11107_13_gram11_run0 :=
  box11107_13_gram11_run0_eq

def box11107_13_gram11 : Tree 12 := .close 12 0xa9b79783a791934143109783934140314310439140314310
private theorem box11107_13_gram11_checked : box11107_13_gram11.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram11_run (by decide +kernel)

def box11107_13_gram9 : Tree 12 := .split 6 0x4031431040314310a7914391 3 9 (154305360036306) box11107_13_gram10 box11107_13_gram11
private theorem box11107_13_gram9_checked : box11107_13_gram9.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram9_run box11107_13_gram9_left_eq box11107_13_gram9_right_eq box11107_13_gram10_checked box11107_13_gram11_checked

def box11107_13_gram7 : Tree 12 := .split 3 0x403143104391 1 9 (76870494558632) box11107_13_gram8 box11107_13_gram9
private theorem box11107_13_gram7_checked : box11107_13_gram7.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram7_run box11107_13_gram7_left_eq box11107_13_gram7_right_eq box11107_13_gram8_checked box11107_13_gram9_checked

def box11107_13_gram1 : Tree 12 := .split 1 0xa194 3 9 (121023470286590) box11107_13_gram2 box11107_13_gram7
private theorem box11107_13_gram1_checked : box11107_13_gram1.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram1_run box11107_13_gram1_left_eq box11107_13_gram1_right_eq box11107_13_gram2_checked box11107_13_gram7_checked

private theorem box11107_13_gram12_run : box11107_13_gram0_right.bind (run row11107Orientation.signs 0 0x0) = box11107_13_gram0_right :=
  run_from_zero row11107Orientation.signs 0 box11107_13_gram0_right

private def box11107_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram0_right 0 0 3 9 (121023470286590) false).map Grid.toRows)
private def box11107_13_gram12_left : Option (Grid 12) := box11107_13_gram12_leftRows.map Grid.ofRows
private theorem box11107_13_gram12_left_eq : splitChild? row11107Orientation.signs box11107_13_gram0_right 0 0 3 9 (121023470286590) false = box11107_13_gram12_left := by decide +kernel

private def box11107_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram0_right 0 0 3 9 (121023470286590) true).map Grid.toRows)
private def box11107_13_gram12_right : Option (Grid 12) := box11107_13_gram12_rightRows.map Grid.ofRows
private theorem box11107_13_gram12_right_eq : splitChild? row11107Orientation.signs box11107_13_gram0_right 0 0 3 9 (121023470286590) true = box11107_13_gram12_right := by decide +kernel

private theorem box11107_13_gram13_run : box11107_13_gram12_left.bind (run row11107Orientation.signs 0 0x0) = box11107_13_gram12_left :=
  run_from_zero row11107Orientation.signs 0 box11107_13_gram12_left

private def box11107_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram12_left 0 0 1 9 (165176446014548) false).map Grid.toRows)
private def box11107_13_gram13_left : Option (Grid 12) := box11107_13_gram13_leftRows.map Grid.ofRows
private theorem box11107_13_gram13_left_eq : splitChild? row11107Orientation.signs box11107_13_gram12_left 0 0 1 9 (165176446014548) false = box11107_13_gram13_left := by decide +kernel

private def box11107_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram12_left 0 0 1 9 (165176446014548) true).map Grid.toRows)
private def box11107_13_gram13_right : Option (Grid 12) := box11107_13_gram13_rightRows.map Grid.ofRows
private theorem box11107_13_gram13_right_eq : splitChild? row11107Orientation.signs box11107_13_gram12_left 0 0 1 9 (165176446014548) true = box11107_13_gram13_right := by decide +kernel

private theorem box11107_13_gram14_run : box11107_13_gram13_left.bind (run row11107Orientation.signs 0 0x0) = box11107_13_gram13_left :=
  run_from_zero row11107Orientation.signs 0 box11107_13_gram13_left

private def box11107_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram13_left 0 0 3 9 (76870494558632) false).map Grid.toRows)
private def box11107_13_gram14_left : Option (Grid 12) := box11107_13_gram14_leftRows.map Grid.ofRows
private theorem box11107_13_gram14_left_eq : splitChild? row11107Orientation.signs box11107_13_gram13_left 0 0 3 9 (76870494558632) false = box11107_13_gram14_left := by decide +kernel

private def box11107_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram13_left 0 0 3 9 (76870494558632) true).map Grid.toRows)
private def box11107_13_gram14_right : Option (Grid 12) := box11107_13_gram14_rightRows.map Grid.ofRows
private theorem box11107_13_gram14_right_eq : splitChild? row11107Orientation.signs box11107_13_gram13_left 0 0 3 9 (76870494558632) true = box11107_13_gram14_right := by decide +kernel

private def box11107_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram14_left.bind (run row11107Orientation.signs 13 0x91b7b197b1a4b9a3b4a3b493a193439193baa3b9a398a3b7b397))).map Grid.toRows)
private def box11107_13_gram15_run0 : Option (Grid 12) := box11107_13_gram15_run0Rows.map Grid.ofRows
private theorem box11107_13_gram15_run0_eq : (box11107_13_gram14_left.bind (run row11107Orientation.signs 13 0x91b7b197b1a4b9a3b4a3b493a193439193baa3b9a398a3b7b397)) = box11107_13_gram15_run0 := by decide +kernel

private theorem box11107_13_gram15_run : box11107_13_gram14_left.bind (run row11107Orientation.signs 13 0x91b7b197b1a4b9a3b4a3b493a193439193baa3b9a398a3b7b397) = box11107_13_gram15_run0 :=
  box11107_13_gram15_run0_eq

def box11107_13_gram15 : Tree 12 := .close 13 0x91b7b197b1a4b9a3b4a3b493a193439193baa3b9a398a3b7b397
private theorem box11107_13_gram15_checked : box11107_13_gram15.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram15_run (by decide +kernel)

private def box11107_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram14_right.bind (run row11107Orientation.signs 11 0xb931b197b1a4b493a193a341a3b9a3b7b39797834391))).map Grid.toRows)
private def box11107_13_gram16_run0 : Option (Grid 12) := box11107_13_gram16_run0Rows.map Grid.ofRows
private theorem box11107_13_gram16_run0_eq : (box11107_13_gram14_right.bind (run row11107Orientation.signs 11 0xb931b197b1a4b493a193a341a3b9a3b7b39797834391)) = box11107_13_gram16_run0 := by decide +kernel

private theorem box11107_13_gram16_run : box11107_13_gram14_right.bind (run row11107Orientation.signs 11 0xb931b197b1a4b493a193a341a3b9a3b7b39797834391) = box11107_13_gram16_run0 :=
  box11107_13_gram16_run0_eq

def box11107_13_gram16 : Tree 12 := .close 11 0xb931b197b1a4b493a193a341a3b9a3b7b39797834391
private theorem box11107_13_gram16_checked : box11107_13_gram16.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram16_run (by decide +kernel)

def box11107_13_gram14 : Tree 12 := .split 0 0x0 3 9 (76870494558632) box11107_13_gram15 box11107_13_gram16
private theorem box11107_13_gram14_checked : box11107_13_gram14.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram14_run box11107_13_gram14_left_eq box11107_13_gram14_right_eq box11107_13_gram15_checked box11107_13_gram16_checked

private def box11107_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram13_right.bind (run row11107Orientation.signs 2 0xb1969341))).map Grid.toRows)
private def box11107_13_gram17_run0 : Option (Grid 12) := box11107_13_gram17_run0Rows.map Grid.ofRows
private theorem box11107_13_gram17_run0_eq : (box11107_13_gram13_right.bind (run row11107Orientation.signs 2 0xb1969341)) = box11107_13_gram17_run0 := by decide +kernel

private theorem box11107_13_gram17_run : box11107_13_gram13_right.bind (run row11107Orientation.signs 2 0xb1969341) = box11107_13_gram17_run0 :=
  box11107_13_gram17_run0_eq

private def box11107_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram17_run0 0 0 3 9 (78091489459794) false).map Grid.toRows)
private def box11107_13_gram17_left : Option (Grid 12) := box11107_13_gram17_leftRows.map Grid.ofRows
private theorem box11107_13_gram17_left_eq : splitChild? row11107Orientation.signs box11107_13_gram17_run0 0 0 3 9 (78091489459794) false = box11107_13_gram17_left := by decide +kernel

private def box11107_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram17_run0 0 0 3 9 (78091489459794) true).map Grid.toRows)
private def box11107_13_gram17_right : Option (Grid 12) := box11107_13_gram17_rightRows.map Grid.ofRows
private theorem box11107_13_gram17_right_eq : splitChild? row11107Orientation.signs box11107_13_gram17_run0 0 0 3 9 (78091489459794) true = box11107_13_gram17_right := by decide +kernel

private def box11107_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram17_left.bind (run row11107Orientation.signs 20 0x91b7b19791b6b194b9a3b493a9839783b1837183b873b173439193baa3b9b3a9a398a3b7b3978193))).map Grid.toRows)
private def box11107_13_gram18_run0 : Option (Grid 12) := box11107_13_gram18_run0Rows.map Grid.ofRows
private theorem box11107_13_gram18_run0_eq : (box11107_13_gram17_left.bind (run row11107Orientation.signs 20 0x91b7b19791b6b194b9a3b493a9839783b1837183b873b173439193baa3b9b3a9a398a3b7b3978193)) = box11107_13_gram18_run0 := by decide +kernel

private theorem box11107_13_gram18_run : box11107_13_gram17_left.bind (run row11107Orientation.signs 20 0x91b7b19791b6b194b9a3b493a9839783b1837183b873b173439193baa3b9b3a9a398a3b7b3978193) = box11107_13_gram18_run0 :=
  box11107_13_gram18_run0_eq

def box11107_13_gram18 : Tree 12 := .close 20 0x91b7b19791b6b194b9a3b493a9839783b1837183b873b173439193baa3b9b3a9a398a3b7b3978193
private theorem box11107_13_gram18_checked : box11107_13_gram18.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram18_run (by decide +kernel)

private def box11107_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram17_right.bind (run row11107Orientation.signs 14 0xb971b93171b991b6b196619491b6b197b183b873b173b39781939783))).map Grid.toRows)
private def box11107_13_gram19_run0 : Option (Grid 12) := box11107_13_gram19_run0Rows.map Grid.ofRows
private theorem box11107_13_gram19_run0_eq : (box11107_13_gram17_right.bind (run row11107Orientation.signs 14 0xb971b93171b991b6b196619491b6b197b183b873b173b39781939783)) = box11107_13_gram19_run0 := by decide +kernel

private theorem box11107_13_gram19_run : box11107_13_gram17_right.bind (run row11107Orientation.signs 14 0xb971b93171b991b6b196619491b6b197b183b873b173b39781939783) = box11107_13_gram19_run0 :=
  box11107_13_gram19_run0_eq

def box11107_13_gram19 : Tree 12 := .close 14 0xb971b93171b991b6b196619491b6b197b183b873b173b39781939783
private theorem box11107_13_gram19_checked : box11107_13_gram19.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram19_run (by decide +kernel)

def box11107_13_gram17 : Tree 12 := .split 2 0xb1969341 3 9 (78091489459794) box11107_13_gram18 box11107_13_gram19
private theorem box11107_13_gram17_checked : box11107_13_gram17.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram17_run box11107_13_gram17_left_eq box11107_13_gram17_right_eq box11107_13_gram18_checked box11107_13_gram19_checked

def box11107_13_gram13 : Tree 12 := .split 0 0x0 1 9 (165176446014548) box11107_13_gram14 box11107_13_gram17
private theorem box11107_13_gram13_checked : box11107_13_gram13.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram13_run box11107_13_gram13_left_eq box11107_13_gram13_right_eq box11107_13_gram14_checked box11107_13_gram17_checked

private theorem box11107_13_gram20_run : box11107_13_gram12_right.bind (run row11107Orientation.signs 0 0x0) = box11107_13_gram12_right :=
  run_from_zero row11107Orientation.signs 0 box11107_13_gram12_right

private def box11107_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram12_right 0 0 1 9 (165176446014548) false).map Grid.toRows)
private def box11107_13_gram20_left : Option (Grid 12) := box11107_13_gram20_leftRows.map Grid.ofRows
private theorem box11107_13_gram20_left_eq : splitChild? row11107Orientation.signs box11107_13_gram12_right 0 0 1 9 (165176446014548) false = box11107_13_gram20_left := by decide +kernel

private def box11107_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram12_right 0 0 1 9 (165176446014548) true).map Grid.toRows)
private def box11107_13_gram20_right : Option (Grid 12) := box11107_13_gram20_rightRows.map Grid.ofRows
private theorem box11107_13_gram20_right_eq : splitChild? row11107Orientation.signs box11107_13_gram12_right 0 0 1 9 (165176446014548) true = box11107_13_gram20_right := by decide +kernel

private theorem box11107_13_gram21_run : box11107_13_gram20_left.bind (run row11107Orientation.signs 0 0x0) = box11107_13_gram20_left :=
  run_from_zero row11107Orientation.signs 0 box11107_13_gram20_left

private def box11107_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram20_left 0 0 3 9 (165176446014548) false).map Grid.toRows)
private def box11107_13_gram21_left : Option (Grid 12) := box11107_13_gram21_leftRows.map Grid.ofRows
private theorem box11107_13_gram21_left_eq : splitChild? row11107Orientation.signs box11107_13_gram20_left 0 0 3 9 (165176446014548) false = box11107_13_gram21_left := by decide +kernel

private def box11107_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram20_left 0 0 3 9 (165176446014548) true).map Grid.toRows)
private def box11107_13_gram21_right : Option (Grid 12) := box11107_13_gram21_rightRows.map Grid.ofRows
private theorem box11107_13_gram21_right_eq : splitChild? row11107Orientation.signs box11107_13_gram20_left 0 0 3 9 (165176446014548) true = box11107_13_gram21_right := by decide +kernel

private def box11107_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram21_left.bind (run row11107Orientation.signs 1 0x9783))).map Grid.toRows)
private def box11107_13_gram22_run0 : Option (Grid 12) := box11107_13_gram22_run0Rows.map Grid.ofRows
private theorem box11107_13_gram22_run0_eq : (box11107_13_gram21_left.bind (run row11107Orientation.signs 1 0x9783)) = box11107_13_gram22_run0 := by decide +kernel

private theorem box11107_13_gram22_run : box11107_13_gram21_left.bind (run row11107Orientation.signs 1 0x9783) = box11107_13_gram22_run0 :=
  box11107_13_gram22_run0_eq

private def box11107_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram22_run0 0 0 1 9 (143099958150569) false).map Grid.toRows)
private def box11107_13_gram22_left : Option (Grid 12) := box11107_13_gram22_leftRows.map Grid.ofRows
private theorem box11107_13_gram22_left_eq : splitChild? row11107Orientation.signs box11107_13_gram22_run0 0 0 1 9 (143099958150569) false = box11107_13_gram22_left := by decide +kernel

private def box11107_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram22_run0 0 0 1 9 (143099958150569) true).map Grid.toRows)
private def box11107_13_gram22_right : Option (Grid 12) := box11107_13_gram22_rightRows.map Grid.ofRows
private theorem box11107_13_gram22_right_eq : splitChild? row11107Orientation.signs box11107_13_gram22_run0 0 0 1 9 (143099958150569) true = box11107_13_gram22_right := by decide +kernel

private def box11107_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram22_left.bind (run row11107Orientation.signs 2 0xa791a197))).map Grid.toRows)
private def box11107_13_gram23_run0 : Option (Grid 12) := box11107_13_gram23_run0Rows.map Grid.ofRows
private theorem box11107_13_gram23_run0_eq : (box11107_13_gram22_left.bind (run row11107Orientation.signs 2 0xa791a197)) = box11107_13_gram23_run0 := by decide +kernel

private theorem box11107_13_gram23_run : box11107_13_gram22_left.bind (run row11107Orientation.signs 2 0xa791a197) = box11107_13_gram23_run0 :=
  box11107_13_gram23_run0_eq

private def box11107_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram23_run0 0 0 3 9 (143099958150569) false).map Grid.toRows)
private def box11107_13_gram23_left : Option (Grid 12) := box11107_13_gram23_leftRows.map Grid.ofRows
private theorem box11107_13_gram23_left_eq : splitChild? row11107Orientation.signs box11107_13_gram23_run0 0 0 3 9 (143099958150569) false = box11107_13_gram23_left := by decide +kernel

private def box11107_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram23_run0 0 0 3 9 (143099958150569) true).map Grid.toRows)
private def box11107_13_gram23_right : Option (Grid 12) := box11107_13_gram23_rightRows.map Grid.ofRows
private theorem box11107_13_gram23_right_eq : splitChild? row11107Orientation.signs box11107_13_gram23_run0 0 0 3 9 (143099958150569) true = box11107_13_gram23_right := by decide +kernel

private def box11107_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram23_left.bind (run row11107Orientation.signs 2 0xa9b79783))).map Grid.toRows)
private def box11107_13_gram24_run0 : Option (Grid 12) := box11107_13_gram24_run0Rows.map Grid.ofRows
private theorem box11107_13_gram24_run0_eq : (box11107_13_gram23_left.bind (run row11107Orientation.signs 2 0xa9b79783)) = box11107_13_gram24_run0 := by decide +kernel

private theorem box11107_13_gram24_run : box11107_13_gram23_left.bind (run row11107Orientation.signs 2 0xa9b79783) = box11107_13_gram24_run0 :=
  box11107_13_gram24_run0_eq

def box11107_13_gram24 : Tree 12 := .close 2 0xa9b79783
private theorem box11107_13_gram24_checked : box11107_13_gram24.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram24_run (by decide +kernel)

private def box11107_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram23_right.bind (run row11107Orientation.signs 2 0xa9b79783))).map Grid.toRows)
private def box11107_13_gram25_run0 : Option (Grid 12) := box11107_13_gram25_run0Rows.map Grid.ofRows
private theorem box11107_13_gram25_run0_eq : (box11107_13_gram23_right.bind (run row11107Orientation.signs 2 0xa9b79783)) = box11107_13_gram25_run0 := by decide +kernel

private theorem box11107_13_gram25_run : box11107_13_gram23_right.bind (run row11107Orientation.signs 2 0xa9b79783) = box11107_13_gram25_run0 :=
  box11107_13_gram25_run0_eq

def box11107_13_gram25 : Tree 12 := .close 2 0xa9b79783
private theorem box11107_13_gram25_checked : box11107_13_gram25.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram25_run (by decide +kernel)

def box11107_13_gram23 : Tree 12 := .split 2 0xa791a197 3 9 (143099958150569) box11107_13_gram24 box11107_13_gram25
private theorem box11107_13_gram23_checked : box11107_13_gram23.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram23_run box11107_13_gram23_left_eq box11107_13_gram23_right_eq box11107_13_gram24_checked box11107_13_gram25_checked

private def box11107_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram22_right.bind (run row11107Orientation.signs 4 0xa791a197b1966194))).map Grid.toRows)
private def box11107_13_gram26_run0 : Option (Grid 12) := box11107_13_gram26_run0Rows.map Grid.ofRows
private theorem box11107_13_gram26_run0_eq : (box11107_13_gram22_right.bind (run row11107Orientation.signs 4 0xa791a197b1966194)) = box11107_13_gram26_run0 := by decide +kernel

private theorem box11107_13_gram26_run : box11107_13_gram22_right.bind (run row11107Orientation.signs 4 0xa791a197b1966194) = box11107_13_gram26_run0 :=
  box11107_13_gram26_run0_eq

private def box11107_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram26_run0 0 0 3 9 (143099958150569) false).map Grid.toRows)
private def box11107_13_gram26_left : Option (Grid 12) := box11107_13_gram26_leftRows.map Grid.ofRows
private theorem box11107_13_gram26_left_eq : splitChild? row11107Orientation.signs box11107_13_gram26_run0 0 0 3 9 (143099958150569) false = box11107_13_gram26_left := by decide +kernel

private def box11107_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram26_run0 0 0 3 9 (143099958150569) true).map Grid.toRows)
private def box11107_13_gram26_right : Option (Grid 12) := box11107_13_gram26_rightRows.map Grid.ofRows
private theorem box11107_13_gram26_right_eq : splitChild? row11107Orientation.signs box11107_13_gram26_run0 0 0 3 9 (143099958150569) true = box11107_13_gram26_right := by decide +kernel

private def box11107_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram26_left.bind (run row11107Orientation.signs 5 0x31b7b397b19771939783))).map Grid.toRows)
private def box11107_13_gram27_run0 : Option (Grid 12) := box11107_13_gram27_run0Rows.map Grid.ofRows
private theorem box11107_13_gram27_run0_eq : (box11107_13_gram26_left.bind (run row11107Orientation.signs 5 0x31b7b397b19771939783)) = box11107_13_gram27_run0 := by decide +kernel

private theorem box11107_13_gram27_run : box11107_13_gram26_left.bind (run row11107Orientation.signs 5 0x31b7b397b19771939783) = box11107_13_gram27_run0 :=
  box11107_13_gram27_run0_eq

def box11107_13_gram27 : Tree 12 := .close 5 0x31b7b397b19771939783
private theorem box11107_13_gram27_checked : box11107_13_gram27.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram27_run (by decide +kernel)

private def box11107_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram26_right.bind (run row11107Orientation.signs 10 0x917497a17491a97174baa7b97193978374834391))).map Grid.toRows)
private def box11107_13_gram28_run0 : Option (Grid 12) := box11107_13_gram28_run0Rows.map Grid.ofRows
private theorem box11107_13_gram28_run0_eq : (box11107_13_gram26_right.bind (run row11107Orientation.signs 10 0x917497a17491a97174baa7b97193978374834391)) = box11107_13_gram28_run0 := by decide +kernel

private theorem box11107_13_gram28_run : box11107_13_gram26_right.bind (run row11107Orientation.signs 10 0x917497a17491a97174baa7b97193978374834391) = box11107_13_gram28_run0 :=
  box11107_13_gram28_run0_eq

def box11107_13_gram28 : Tree 12 := .close 10 0x917497a17491a97174baa7b97193978374834391
private theorem box11107_13_gram28_checked : box11107_13_gram28.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram28_run (by decide +kernel)

def box11107_13_gram26 : Tree 12 := .split 4 0xa791a197b1966194 3 9 (143099958150569) box11107_13_gram27 box11107_13_gram28
private theorem box11107_13_gram26_checked : box11107_13_gram26.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram26_run box11107_13_gram26_left_eq box11107_13_gram26_right_eq box11107_13_gram27_checked box11107_13_gram28_checked

def box11107_13_gram22 : Tree 12 := .split 1 0x9783 1 9 (143099958150569) box11107_13_gram23 box11107_13_gram26
private theorem box11107_13_gram22_checked : box11107_13_gram22.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram22_run box11107_13_gram22_left_eq box11107_13_gram22_right_eq box11107_13_gram23_checked box11107_13_gram26_checked

private theorem box11107_13_gram29_run : box11107_13_gram21_right.bind (run row11107Orientation.signs 0 0x0) = box11107_13_gram21_right :=
  run_from_zero row11107Orientation.signs 0 box11107_13_gram21_right

private def box11107_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram21_right 0 0 1 9 (143099958150569) false).map Grid.toRows)
private def box11107_13_gram29_left : Option (Grid 12) := box11107_13_gram29_leftRows.map Grid.ofRows
private theorem box11107_13_gram29_left_eq : splitChild? row11107Orientation.signs box11107_13_gram21_right 0 0 1 9 (143099958150569) false = box11107_13_gram29_left := by decide +kernel

private def box11107_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram21_right 0 0 1 9 (143099958150569) true).map Grid.toRows)
private def box11107_13_gram29_right : Option (Grid 12) := box11107_13_gram29_rightRows.map Grid.ofRows
private theorem box11107_13_gram29_right_eq : splitChild? row11107Orientation.signs box11107_13_gram21_right 0 0 1 9 (143099958150569) true = box11107_13_gram29_right := by decide +kernel

private def box11107_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram29_left.bind (run row11107Orientation.signs 21 0x21634031632132402130431063944031324063204310609490414031431040313210a194619443919031))).map Grid.toRows)
private def box11107_13_gram30_run0 : Option (Grid 12) := box11107_13_gram30_run0Rows.map Grid.ofRows
private theorem box11107_13_gram30_run0_eq : (box11107_13_gram29_left.bind (run row11107Orientation.signs 21 0x21634031632132402130431063944031324063204310609490414031431040313210a194619443919031)) = box11107_13_gram30_run0 := by decide +kernel

private theorem box11107_13_gram30_run : box11107_13_gram29_left.bind (run row11107Orientation.signs 21 0x21634031632132402130431063944031324063204310609490414031431040313210a194619443919031) = box11107_13_gram30_run0 :=
  box11107_13_gram30_run0_eq

private def box11107_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram30_run0 0 0 3 9 (181047462424315) false).map Grid.toRows)
private def box11107_13_gram30_left : Option (Grid 12) := box11107_13_gram30_leftRows.map Grid.ofRows
private theorem box11107_13_gram30_left_eq : splitChild? row11107Orientation.signs box11107_13_gram30_run0 0 0 3 9 (181047462424315) false = box11107_13_gram30_left := by decide +kernel

private def box11107_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram30_run0 0 0 3 9 (181047462424315) true).map Grid.toRows)
private def box11107_13_gram30_right : Option (Grid 12) := box11107_13_gram30_rightRows.map Grid.ofRows
private theorem box11107_13_gram30_right_eq : splitChild? row11107Orientation.signs box11107_13_gram30_run0 0 0 3 9 (181047462424315) true = box11107_13_gram30_right := by decide +kernel

private def box11107_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram30_left.bind (run row11107Orientation.signs 8 0x74baa7b9b4a9a9b797837483a7918490))).map Grid.toRows)
private def box11107_13_gram31_run0 : Option (Grid 12) := box11107_13_gram31_run0Rows.map Grid.ofRows
private theorem box11107_13_gram31_run0_eq : (box11107_13_gram30_left.bind (run row11107Orientation.signs 8 0x74baa7b9b4a9a9b797837483a7918490)) = box11107_13_gram31_run0 := by decide +kernel

private theorem box11107_13_gram31_run : box11107_13_gram30_left.bind (run row11107Orientation.signs 8 0x74baa7b9b4a9a9b797837483a7918490) = box11107_13_gram31_run0 :=
  box11107_13_gram31_run0_eq

def box11107_13_gram31 : Tree 12 := .close 8 0x74baa7b9b4a9a9b797837483a7918490
private theorem box11107_13_gram31_checked : box11107_13_gram31.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram31_run (by decide +kernel)

private def box11107_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram30_right.bind (run row11107Orientation.signs 17 0x63b7b396768386916321213032106394819321636391439193416321213043103210))).map Grid.toRows)
private def box11107_13_gram32_run0 : Option (Grid 12) := box11107_13_gram32_run0Rows.map Grid.ofRows
private theorem box11107_13_gram32_run0_eq : (box11107_13_gram30_right.bind (run row11107Orientation.signs 17 0x63b7b396768386916321213032106394819321636391439193416321213043103210)) = box11107_13_gram32_run0 := by decide +kernel

private theorem box11107_13_gram32_run : box11107_13_gram30_right.bind (run row11107Orientation.signs 17 0x63b7b396768386916321213032106394819321636391439193416321213043103210) = box11107_13_gram32_run0 :=
  box11107_13_gram32_run0_eq

def box11107_13_gram32 : Tree 12 := .close 17 0x63b7b396768386916321213032106394819321636391439193416321213043103210
private theorem box11107_13_gram32_checked : box11107_13_gram32.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram32_run (by decide +kernel)

def box11107_13_gram30 : Tree 12 := .split 21 0x21634031632132402130431063944031324063204310609490414031431040313210a194619443919031 3 9 (181047462424315) box11107_13_gram31 box11107_13_gram32
private theorem box11107_13_gram30_checked : box11107_13_gram30.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram30_run box11107_13_gram30_left_eq box11107_13_gram30_right_eq box11107_13_gram31_checked box11107_13_gram32_checked

private def box11107_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram29_right.bind (run row11107Orientation.signs 4 0x3210b19661944391))).map Grid.toRows)
private def box11107_13_gram33_run0 : Option (Grid 12) := box11107_13_gram33_run0Rows.map Grid.ofRows
private theorem box11107_13_gram33_run0_eq : (box11107_13_gram29_right.bind (run row11107Orientation.signs 4 0x3210b19661944391)) = box11107_13_gram33_run0 := by decide +kernel

private theorem box11107_13_gram33_run : box11107_13_gram29_right.bind (run row11107Orientation.signs 4 0x3210b19661944391) = box11107_13_gram33_run0 :=
  box11107_13_gram33_run0_eq

private def box11107_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram33_run0 0 0 3 9 (187252933878527) false).map Grid.toRows)
private def box11107_13_gram33_left : Option (Grid 12) := box11107_13_gram33_leftRows.map Grid.ofRows
private theorem box11107_13_gram33_left_eq : splitChild? row11107Orientation.signs box11107_13_gram33_run0 0 0 3 9 (187252933878527) false = box11107_13_gram33_left := by decide +kernel

private def box11107_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram33_run0 0 0 3 9 (187252933878527) true).map Grid.toRows)
private def box11107_13_gram33_right : Option (Grid 12) := box11107_13_gram33_rightRows.map Grid.ofRows
private theorem box11107_13_gram33_right_eq : splitChild? row11107Orientation.signs box11107_13_gram33_run0 0 0 3 9 (187252933878527) true = box11107_13_gram33_right := by decide +kernel

private def box11107_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram33_left.bind (run row11107Orientation.signs 1 0x9783))).map Grid.toRows)
private def box11107_13_gram34_run0 : Option (Grid 12) := box11107_13_gram34_run0Rows.map Grid.ofRows
private theorem box11107_13_gram34_run0_eq : (box11107_13_gram33_left.bind (run row11107Orientation.signs 1 0x9783)) = box11107_13_gram34_run0 := by decide +kernel

private theorem box11107_13_gram34_run : box11107_13_gram33_left.bind (run row11107Orientation.signs 1 0x9783) = box11107_13_gram34_run0 :=
  box11107_13_gram34_run0_eq

private def box11107_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram34_run0 0 0 1 9 (154138202082558) false).map Grid.toRows)
private def box11107_13_gram34_left : Option (Grid 12) := box11107_13_gram34_leftRows.map Grid.ofRows
private theorem box11107_13_gram34_left_eq : splitChild? row11107Orientation.signs box11107_13_gram34_run0 0 0 1 9 (154138202082558) false = box11107_13_gram34_left := by decide +kernel

private def box11107_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram34_run0 0 0 1 9 (154138202082558) true).map Grid.toRows)
private def box11107_13_gram34_right : Option (Grid 12) := box11107_13_gram34_rightRows.map Grid.ofRows
private theorem box11107_13_gram34_right_eq : splitChild? row11107Orientation.signs box11107_13_gram34_run0 0 0 1 9 (154138202082558) true = box11107_13_gram34_right := by decide +kernel

private def box11107_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram34_left.bind (run row11107Orientation.signs 4 0x8490a19740319031))).map Grid.toRows)
private def box11107_13_gram35_run0 : Option (Grid 12) := box11107_13_gram35_run0Rows.map Grid.ofRows
private theorem box11107_13_gram35_run0_eq : (box11107_13_gram34_left.bind (run row11107Orientation.signs 4 0x8490a19740319031)) = box11107_13_gram35_run0 := by decide +kernel

private theorem box11107_13_gram35_run : box11107_13_gram34_left.bind (run row11107Orientation.signs 4 0x8490a19740319031) = box11107_13_gram35_run0 :=
  box11107_13_gram35_run0_eq

private def box11107_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram35_run0 0 0 3 9 (176214689946537) false).map Grid.toRows)
private def box11107_13_gram35_left : Option (Grid 12) := box11107_13_gram35_leftRows.map Grid.ofRows
private theorem box11107_13_gram35_left_eq : splitChild? row11107Orientation.signs box11107_13_gram35_run0 0 0 3 9 (176214689946537) false = box11107_13_gram35_left := by decide +kernel

private def box11107_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram35_run0 0 0 3 9 (176214689946537) true).map Grid.toRows)
private def box11107_13_gram35_right : Option (Grid 12) := box11107_13_gram35_rightRows.map Grid.ofRows
private theorem box11107_13_gram35_right_eq : splitChild? row11107Orientation.signs box11107_13_gram35_run0 0 0 3 9 (176214689946537) true = box11107_13_gram35_right := by decide +kernel

private def box11107_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram35_left.bind (run row11107Orientation.signs 3 0xa9b79783a791))).map Grid.toRows)
private def box11107_13_gram36_run0 : Option (Grid 12) := box11107_13_gram36_run0Rows.map Grid.ofRows
private theorem box11107_13_gram36_run0_eq : (box11107_13_gram35_left.bind (run row11107Orientation.signs 3 0xa9b79783a791)) = box11107_13_gram36_run0 := by decide +kernel

private theorem box11107_13_gram36_run : box11107_13_gram35_left.bind (run row11107Orientation.signs 3 0xa9b79783a791) = box11107_13_gram36_run0 :=
  box11107_13_gram36_run0_eq

def box11107_13_gram36 : Tree 12 := .close 3 0xa9b79783a791
private theorem box11107_13_gram36_checked : box11107_13_gram36.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram36_run (by decide +kernel)

private def box11107_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram35_right.bind (run row11107Orientation.signs 8 0x74baa7b9b4a9a9b797837483a7914391))).map Grid.toRows)
private def box11107_13_gram37_run0 : Option (Grid 12) := box11107_13_gram37_run0Rows.map Grid.ofRows
private theorem box11107_13_gram37_run0_eq : (box11107_13_gram35_right.bind (run row11107Orientation.signs 8 0x74baa7b9b4a9a9b797837483a7914391)) = box11107_13_gram37_run0 := by decide +kernel

private theorem box11107_13_gram37_run : box11107_13_gram35_right.bind (run row11107Orientation.signs 8 0x74baa7b9b4a9a9b797837483a7914391) = box11107_13_gram37_run0 :=
  box11107_13_gram37_run0_eq

def box11107_13_gram37 : Tree 12 := .close 8 0x74baa7b9b4a9a9b797837483a7914391
private theorem box11107_13_gram37_checked : box11107_13_gram37.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram37_run (by decide +kernel)

def box11107_13_gram35 : Tree 12 := .split 4 0x8490a19740319031 3 9 (176214689946537) box11107_13_gram36 box11107_13_gram37
private theorem box11107_13_gram35_checked : box11107_13_gram35.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram35_run box11107_13_gram35_left_eq box11107_13_gram35_right_eq box11107_13_gram36_checked box11107_13_gram37_checked

private def box11107_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram34_right.bind (run row11107Orientation.signs 5 0xa9b7a791a1b7b197b196))).map Grid.toRows)
private def box11107_13_gram38_run0 : Option (Grid 12) := box11107_13_gram38_run0Rows.map Grid.ofRows
private theorem box11107_13_gram38_run0_eq : (box11107_13_gram34_right.bind (run row11107Orientation.signs 5 0xa9b7a791a1b7b197b196)) = box11107_13_gram38_run0 := by decide +kernel

private theorem box11107_13_gram38_run : box11107_13_gram34_right.bind (run row11107Orientation.signs 5 0xa9b7a791a1b7b197b196) = box11107_13_gram38_run0 :=
  box11107_13_gram38_run0_eq

def box11107_13_gram38 : Tree 12 := .close 5 0xa9b7a791a1b7b197b196
private theorem box11107_13_gram38_checked : box11107_13_gram38.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram38_run (by decide +kernel)

def box11107_13_gram34 : Tree 12 := .split 1 0x9783 1 9 (154138202082558) box11107_13_gram35 box11107_13_gram38
private theorem box11107_13_gram34_checked : box11107_13_gram34.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram34_run box11107_13_gram34_left_eq box11107_13_gram34_right_eq box11107_13_gram35_checked box11107_13_gram38_checked

private def box11107_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram33_right.bind (run row11107Orientation.signs 32 0x8761864186317631632184902130321081b971b961b991b7b197b8732163b132632121303210b387b396b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b396216363212130321063942163213043103210639421634081632184903240213063204310609421634081904140318490324063204310609440818490b897819397836391439190314031))).map Grid.toRows)
private def box11107_13_gram39_run0 : Option (Grid 12) := box11107_13_gram39_run0Rows.map Grid.ofRows
private theorem box11107_13_gram39_run0_eq : (box11107_13_gram33_right.bind (run row11107Orientation.signs 32 0x8761864186317631632184902130321081b971b961b991b7b197b8732163b132632121303210b387b396b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b396216363212130321063942163213043103210639421634081632184903240213063204310609421634081904140318490324063204310609440818490b897819397836391439190314031)) = box11107_13_gram39_run0 := by decide +kernel

private def box11107_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram39_run0.bind (run row11107Orientation.signs 32 0x8761864186317631632184902130321081b971b961b991b7b197b8732163b132632121303210b387b396b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b39621636321213032106394))).map Grid.toRows)
private def box11107_13_gram39_run32 : Option (Grid 12) := box11107_13_gram39_run32Rows.map Grid.ofRows
private theorem box11107_13_gram39_run32_eq : (box11107_13_gram39_run0.bind (run row11107Orientation.signs 32 0x8761864186317631632184902130321081b971b961b991b7b197b8732163b132632121303210b387b396b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b39621636321213032106394)) = box11107_13_gram39_run32 := by decide +kernel

private def box11107_13_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram39_run32.bind (run row11107Orientation.signs 11 0x8761864186317631632184902130321081b971b961b9))).map Grid.toRows)
private def box11107_13_gram39_run64 : Option (Grid 12) := box11107_13_gram39_run64Rows.map Grid.ofRows
private theorem box11107_13_gram39_run64_eq : (box11107_13_gram39_run32.bind (run row11107Orientation.signs 11 0x8761864186317631632184902130321081b971b961b9)) = box11107_13_gram39_run64 := by decide +kernel

private theorem box11107_13_gram39_run : box11107_13_gram33_right.bind (run row11107Orientation.signs 75 0x8761864186317631632184902130321081b971b961b991b7b197b8732163b132632121303210b387b396b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b396216363212130321063942163213043103210639421634081632184903240213063204310609421634081904140318490324063204310609440818490b897819397836391439190314031) = box11107_13_gram39_run64 :=
  run_from_eq row11107Orientation.signs 32 43 0x8761864186317631632184902130321081b971b961b991b7b197b8732163b132632121303210b387b396b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b396216363212130321063942163213043103210639421634081632184903240213063204310609421634081904140318490324063204310609440818490b897819397836391439190314031 box11107_13_gram39_run0_eq (run_from_eq row11107Orientation.signs 32 11 0x8761864186317631632184902130321081b971b961b991b7b197b8732163b132632121303210b387b396b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b39621636321213032106394 box11107_13_gram39_run32_eq (box11107_13_gram39_run64_eq))

def box11107_13_gram39 : Tree 12 := .close 75 0x8761864186317631632184902130321081b971b961b991b7b197b8732163b132632121303210b387b396b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b396216363212130321063942163213043103210639421634081632184903240213063204310609421634081904140318490324063204310609440818490b897819397836391439190314031
private theorem box11107_13_gram39_checked : box11107_13_gram39.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram39_run (by decide +kernel)

def box11107_13_gram33 : Tree 12 := .split 4 0x3210b19661944391 3 9 (187252933878527) box11107_13_gram34 box11107_13_gram39
private theorem box11107_13_gram33_checked : box11107_13_gram33.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram33_run box11107_13_gram33_left_eq box11107_13_gram33_right_eq box11107_13_gram34_checked box11107_13_gram39_checked

def box11107_13_gram29 : Tree 12 := .split 0 0x0 1 9 (143099958150569) box11107_13_gram30 box11107_13_gram33
private theorem box11107_13_gram29_checked : box11107_13_gram29.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram29_run box11107_13_gram29_left_eq box11107_13_gram29_right_eq box11107_13_gram30_checked box11107_13_gram33_checked

def box11107_13_gram21 : Tree 12 := .split 0 0x0 3 9 (165176446014548) box11107_13_gram22 box11107_13_gram29
private theorem box11107_13_gram21_checked : box11107_13_gram21.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram21_run box11107_13_gram21_left_eq box11107_13_gram21_right_eq box11107_13_gram22_checked box11107_13_gram29_checked

private theorem box11107_13_gram40_run : box11107_13_gram20_right.bind (run row11107Orientation.signs 0 0x0) = box11107_13_gram20_right :=
  run_from_zero row11107Orientation.signs 0 box11107_13_gram20_right

private def box11107_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram20_right 0 0 3 9 (165176446014548) false).map Grid.toRows)
private def box11107_13_gram40_left : Option (Grid 12) := box11107_13_gram40_leftRows.map Grid.ofRows
private theorem box11107_13_gram40_left_eq : splitChild? row11107Orientation.signs box11107_13_gram20_right 0 0 3 9 (165176446014548) false = box11107_13_gram40_left := by decide +kernel

private def box11107_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram20_right 0 0 3 9 (165176446014548) true).map Grid.toRows)
private def box11107_13_gram40_right : Option (Grid 12) := box11107_13_gram40_rightRows.map Grid.ofRows
private theorem box11107_13_gram40_right_eq : splitChild? row11107Orientation.signs box11107_13_gram20_right 0 0 3 9 (165176446014548) true = box11107_13_gram40_right := by decide +kernel

private theorem box11107_13_gram41_run : box11107_13_gram40_left.bind (run row11107Orientation.signs 0 0x0) = box11107_13_gram40_left :=
  run_from_zero row11107Orientation.signs 0 box11107_13_gram40_left

private def box11107_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram40_left 0 0 1 9 (187252933878527) false).map Grid.toRows)
private def box11107_13_gram41_left : Option (Grid 12) := box11107_13_gram41_leftRows.map Grid.ofRows
private theorem box11107_13_gram41_left_eq : splitChild? row11107Orientation.signs box11107_13_gram40_left 0 0 1 9 (187252933878527) false = box11107_13_gram41_left := by decide +kernel

private def box11107_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram40_left 0 0 1 9 (187252933878527) true).map Grid.toRows)
private def box11107_13_gram41_right : Option (Grid 12) := box11107_13_gram41_rightRows.map Grid.ofRows
private theorem box11107_13_gram41_right_eq : splitChild? row11107Orientation.signs box11107_13_gram40_left 0 0 1 9 (187252933878527) true = box11107_13_gram41_right := by decide +kernel

private def box11107_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram41_left.bind (run row11107Orientation.signs 2 0xb1966194))).map Grid.toRows)
private def box11107_13_gram42_run0 : Option (Grid 12) := box11107_13_gram42_run0Rows.map Grid.ofRows
private theorem box11107_13_gram42_run0_eq : (box11107_13_gram41_left.bind (run row11107Orientation.signs 2 0xb1966194)) = box11107_13_gram42_run0 := by decide +kernel

private theorem box11107_13_gram42_run : box11107_13_gram41_left.bind (run row11107Orientation.signs 2 0xb1966194) = box11107_13_gram42_run0 :=
  box11107_13_gram42_run0_eq

private def box11107_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram42_run0 0 0 3 9 (143099958150569) false).map Grid.toRows)
private def box11107_13_gram42_left : Option (Grid 12) := box11107_13_gram42_leftRows.map Grid.ofRows
private theorem box11107_13_gram42_left_eq : splitChild? row11107Orientation.signs box11107_13_gram42_run0 0 0 3 9 (143099958150569) false = box11107_13_gram42_left := by decide +kernel

private def box11107_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram42_run0 0 0 3 9 (143099958150569) true).map Grid.toRows)
private def box11107_13_gram42_right : Option (Grid 12) := box11107_13_gram42_rightRows.map Grid.ofRows
private theorem box11107_13_gram42_right_eq : splitChild? row11107Orientation.signs box11107_13_gram42_run0 0 0 3 9 (143099958150569) true = box11107_13_gram42_right := by decide +kernel

private def box11107_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram42_left.bind (run row11107Orientation.signs 5 0x31b7b397b19771939783))).map Grid.toRows)
private def box11107_13_gram43_run0 : Option (Grid 12) := box11107_13_gram43_run0Rows.map Grid.ofRows
private theorem box11107_13_gram43_run0_eq : (box11107_13_gram42_left.bind (run row11107Orientation.signs 5 0x31b7b397b19771939783)) = box11107_13_gram43_run0 := by decide +kernel

private theorem box11107_13_gram43_run : box11107_13_gram42_left.bind (run row11107Orientation.signs 5 0x31b7b397b19771939783) = box11107_13_gram43_run0 :=
  box11107_13_gram43_run0_eq

def box11107_13_gram43 : Tree 12 := .close 5 0x31b7b397b19771939783
private theorem box11107_13_gram43_checked : box11107_13_gram43.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram43_run (by decide +kernel)

private def box11107_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram42_right.bind (run row11107Orientation.signs 8 0x703171b9b1a9a197a7b9709397839031))).map Grid.toRows)
private def box11107_13_gram44_run0 : Option (Grid 12) := box11107_13_gram44_run0Rows.map Grid.ofRows
private theorem box11107_13_gram44_run0_eq : (box11107_13_gram42_right.bind (run row11107Orientation.signs 8 0x703171b9b1a9a197a7b9709397839031)) = box11107_13_gram44_run0 := by decide +kernel

private theorem box11107_13_gram44_run : box11107_13_gram42_right.bind (run row11107Orientation.signs 8 0x703171b9b1a9a197a7b9709397839031) = box11107_13_gram44_run0 :=
  box11107_13_gram44_run0_eq

def box11107_13_gram44 : Tree 12 := .close 8 0x703171b9b1a9a197a7b9709397839031
private theorem box11107_13_gram44_checked : box11107_13_gram44.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram44_run (by decide +kernel)

def box11107_13_gram42 : Tree 12 := .split 2 0xb1966194 3 9 (143099958150569) box11107_13_gram43 box11107_13_gram44
private theorem box11107_13_gram42_checked : box11107_13_gram42.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram42_run box11107_13_gram42_left_eq box11107_13_gram42_right_eq box11107_13_gram43_checked box11107_13_gram44_checked

private def box11107_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram41_right.bind (run row11107Orientation.signs 1 0xb196))).map Grid.toRows)
private def box11107_13_gram45_run0 : Option (Grid 12) := box11107_13_gram45_run0Rows.map Grid.ofRows
private theorem box11107_13_gram45_run0_eq : (box11107_13_gram41_right.bind (run row11107Orientation.signs 1 0xb196)) = box11107_13_gram45_run0 := by decide +kernel

private theorem box11107_13_gram45_run : box11107_13_gram41_right.bind (run row11107Orientation.signs 1 0xb196) = box11107_13_gram45_run0 :=
  box11107_13_gram45_run0_eq

private def box11107_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram45_run0 0 0 3 9 (143099958150569) false).map Grid.toRows)
private def box11107_13_gram45_left : Option (Grid 12) := box11107_13_gram45_leftRows.map Grid.ofRows
private theorem box11107_13_gram45_left_eq : splitChild? row11107Orientation.signs box11107_13_gram45_run0 0 0 3 9 (143099958150569) false = box11107_13_gram45_left := by decide +kernel

private def box11107_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram45_run0 0 0 3 9 (143099958150569) true).map Grid.toRows)
private def box11107_13_gram45_right : Option (Grid 12) := box11107_13_gram45_rightRows.map Grid.ofRows
private theorem box11107_13_gram45_right_eq : splitChild? row11107Orientation.signs box11107_13_gram45_run0 0 0 3 9 (143099958150569) true = box11107_13_gram45_right := by decide +kernel

private def box11107_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram45_left.bind (run row11107Orientation.signs 6 0xb183b873b173b39781939783))).map Grid.toRows)
private def box11107_13_gram46_run0 : Option (Grid 12) := box11107_13_gram46_run0Rows.map Grid.ofRows
private theorem box11107_13_gram46_run0_eq : (box11107_13_gram45_left.bind (run row11107Orientation.signs 6 0xb183b873b173b39781939783)) = box11107_13_gram46_run0 := by decide +kernel

private theorem box11107_13_gram46_run : box11107_13_gram45_left.bind (run row11107Orientation.signs 6 0xb183b873b173b39781939783) = box11107_13_gram46_run0 :=
  box11107_13_gram46_run0_eq

def box11107_13_gram46 : Tree 12 := .close 6 0xb183b873b173b39781939783
private theorem box11107_13_gram46_checked : box11107_13_gram46.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram46_run (by decide +kernel)

private def box11107_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram45_right.bind (run row11107Orientation.signs 10 0x71b9b1a971a9a1b7b197a1977183a7b981939783))).map Grid.toRows)
private def box11107_13_gram47_run0 : Option (Grid 12) := box11107_13_gram47_run0Rows.map Grid.ofRows
private theorem box11107_13_gram47_run0_eq : (box11107_13_gram45_right.bind (run row11107Orientation.signs 10 0x71b9b1a971a9a1b7b197a1977183a7b981939783)) = box11107_13_gram47_run0 := by decide +kernel

private theorem box11107_13_gram47_run : box11107_13_gram45_right.bind (run row11107Orientation.signs 10 0x71b9b1a971a9a1b7b197a1977183a7b981939783) = box11107_13_gram47_run0 :=
  box11107_13_gram47_run0_eq

def box11107_13_gram47 : Tree 12 := .close 10 0x71b9b1a971a9a1b7b197a1977183a7b981939783
private theorem box11107_13_gram47_checked : box11107_13_gram47.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram47_run (by decide +kernel)

def box11107_13_gram45 : Tree 12 := .split 1 0xb196 3 9 (143099958150569) box11107_13_gram46 box11107_13_gram47
private theorem box11107_13_gram45_checked : box11107_13_gram45.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram41_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram45_run box11107_13_gram45_left_eq box11107_13_gram45_right_eq box11107_13_gram46_checked box11107_13_gram47_checked

def box11107_13_gram41 : Tree 12 := .split 0 0x0 1 9 (187252933878527) box11107_13_gram42 box11107_13_gram45
private theorem box11107_13_gram41_checked : box11107_13_gram41.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram41_run box11107_13_gram41_left_eq box11107_13_gram41_right_eq box11107_13_gram42_checked box11107_13_gram45_checked

private def box11107_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram40_right.bind (run row11107Orientation.signs 1 0x8193))).map Grid.toRows)
private def box11107_13_gram48_run0 : Option (Grid 12) := box11107_13_gram48_run0Rows.map Grid.ofRows
private theorem box11107_13_gram48_run0_eq : (box11107_13_gram40_right.bind (run row11107Orientation.signs 1 0x8193)) = box11107_13_gram48_run0 := by decide +kernel

private theorem box11107_13_gram48_run : box11107_13_gram40_right.bind (run row11107Orientation.signs 1 0x8193) = box11107_13_gram48_run0 :=
  box11107_13_gram48_run0_eq

private def box11107_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram48_run0 0 0 1 9 (187252933878527) false).map Grid.toRows)
private def box11107_13_gram48_left : Option (Grid 12) := box11107_13_gram48_leftRows.map Grid.ofRows
private theorem box11107_13_gram48_left_eq : splitChild? row11107Orientation.signs box11107_13_gram48_run0 0 0 1 9 (187252933878527) false = box11107_13_gram48_left := by decide +kernel

private def box11107_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram48_run0 0 0 1 9 (187252933878527) true).map Grid.toRows)
private def box11107_13_gram48_right : Option (Grid 12) := box11107_13_gram48_rightRows.map Grid.ofRows
private theorem box11107_13_gram48_right_eq : splitChild? row11107Orientation.signs box11107_13_gram48_run0 0 0 1 9 (187252933878527) true = box11107_13_gram48_right := by decide +kernel

private theorem box11107_13_gram49_run : box11107_13_gram48_left.bind (run row11107Orientation.signs 0 0x0) = box11107_13_gram48_left :=
  run_from_zero row11107Orientation.signs 0 box11107_13_gram48_left

private def box11107_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram48_left 0 0 3 9 (187252933878527) false).map Grid.toRows)
private def box11107_13_gram49_left : Option (Grid 12) := box11107_13_gram49_leftRows.map Grid.ofRows
private theorem box11107_13_gram49_left_eq : splitChild? row11107Orientation.signs box11107_13_gram48_left 0 0 3 9 (187252933878527) false = box11107_13_gram49_left := by decide +kernel

private def box11107_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram48_left 0 0 3 9 (187252933878527) true).map Grid.toRows)
private def box11107_13_gram49_right : Option (Grid 12) := box11107_13_gram49_rightRows.map Grid.ofRows
private theorem box11107_13_gram49_right_eq : splitChild? row11107Orientation.signs box11107_13_gram48_left 0 0 3 9 (187252933878527) true = box11107_13_gram49_right := by decide +kernel

private def box11107_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram49_left.bind (run row11107Orientation.signs 1 0x9783))).map Grid.toRows)
private def box11107_13_gram50_run0 : Option (Grid 12) := box11107_13_gram50_run0Rows.map Grid.ofRows
private theorem box11107_13_gram50_run0_eq : (box11107_13_gram49_left.bind (run row11107Orientation.signs 1 0x9783)) = box11107_13_gram50_run0 := by decide +kernel

private theorem box11107_13_gram50_run : box11107_13_gram49_left.bind (run row11107Orientation.signs 1 0x9783) = box11107_13_gram50_run0 :=
  box11107_13_gram50_run0_eq

private def box11107_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram50_run0 0 0 1 9 (176214689946537) false).map Grid.toRows)
private def box11107_13_gram50_left : Option (Grid 12) := box11107_13_gram50_leftRows.map Grid.ofRows
private theorem box11107_13_gram50_left_eq : splitChild? row11107Orientation.signs box11107_13_gram50_run0 0 0 1 9 (176214689946537) false = box11107_13_gram50_left := by decide +kernel

private def box11107_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram50_run0 0 0 1 9 (176214689946537) true).map Grid.toRows)
private def box11107_13_gram50_right : Option (Grid 12) := box11107_13_gram50_rightRows.map Grid.ofRows
private theorem box11107_13_gram50_right_eq : splitChild? row11107Orientation.signs box11107_13_gram50_run0 0 0 1 9 (176214689946537) true = box11107_13_gram50_right := by decide +kernel

private def box11107_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram50_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194))).map Grid.toRows)
private def box11107_13_gram51_run0 : Option (Grid 12) := box11107_13_gram51_run0Rows.map Grid.ofRows
private theorem box11107_13_gram51_run0_eq : (box11107_13_gram50_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194)) = box11107_13_gram51_run0 := by decide +kernel

private theorem box11107_13_gram51_run : box11107_13_gram50_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194) = box11107_13_gram51_run0 :=
  box11107_13_gram51_run0_eq

def box11107_13_gram51 : Tree 12 := .close 6 0xa9b7a791a1b9b197b1966194
private theorem box11107_13_gram51_checked : box11107_13_gram51.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram51_run (by decide +kernel)

private def box11107_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram50_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194))).map Grid.toRows)
private def box11107_13_gram52_run0 : Option (Grid 12) := box11107_13_gram52_run0Rows.map Grid.ofRows
private theorem box11107_13_gram52_run0_eq : (box11107_13_gram50_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194)) = box11107_13_gram52_run0 := by decide +kernel

private theorem box11107_13_gram52_run : box11107_13_gram50_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194) = box11107_13_gram52_run0 :=
  box11107_13_gram52_run0_eq

def box11107_13_gram52 : Tree 12 := .close 6 0xa9b7a791a1b9b197b1966194
private theorem box11107_13_gram52_checked : box11107_13_gram52.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram52_run (by decide +kernel)

def box11107_13_gram50 : Tree 12 := .split 1 0x9783 1 9 (176214689946537) box11107_13_gram51 box11107_13_gram52
private theorem box11107_13_gram50_checked : box11107_13_gram50.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram50_run box11107_13_gram50_left_eq box11107_13_gram50_right_eq box11107_13_gram51_checked box11107_13_gram52_checked

private def box11107_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram49_right.bind (run row11107Orientation.signs 1 0x9783))).map Grid.toRows)
private def box11107_13_gram53_run0 : Option (Grid 12) := box11107_13_gram53_run0Rows.map Grid.ofRows
private theorem box11107_13_gram53_run0_eq : (box11107_13_gram49_right.bind (run row11107Orientation.signs 1 0x9783)) = box11107_13_gram53_run0 := by decide +kernel

private theorem box11107_13_gram53_run : box11107_13_gram49_right.bind (run row11107Orientation.signs 1 0x9783) = box11107_13_gram53_run0 :=
  box11107_13_gram53_run0_eq

private def box11107_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram53_run0 0 0 1 9 (176214689946537) false).map Grid.toRows)
private def box11107_13_gram53_left : Option (Grid 12) := box11107_13_gram53_leftRows.map Grid.ofRows
private theorem box11107_13_gram53_left_eq : splitChild? row11107Orientation.signs box11107_13_gram53_run0 0 0 1 9 (176214689946537) false = box11107_13_gram53_left := by decide +kernel

private def box11107_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram53_run0 0 0 1 9 (176214689946537) true).map Grid.toRows)
private def box11107_13_gram53_right : Option (Grid 12) := box11107_13_gram53_rightRows.map Grid.ofRows
private theorem box11107_13_gram53_right_eq : splitChild? row11107Orientation.signs box11107_13_gram53_run0 0 0 1 9 (176214689946537) true = box11107_13_gram53_right := by decide +kernel

private def box11107_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram53_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194))).map Grid.toRows)
private def box11107_13_gram54_run0 : Option (Grid 12) := box11107_13_gram54_run0Rows.map Grid.ofRows
private theorem box11107_13_gram54_run0_eq : (box11107_13_gram53_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194)) = box11107_13_gram54_run0 := by decide +kernel

private theorem box11107_13_gram54_run : box11107_13_gram53_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194) = box11107_13_gram54_run0 :=
  box11107_13_gram54_run0_eq

def box11107_13_gram54 : Tree 12 := .close 6 0xa9b7a791a1b9b197b1966194
private theorem box11107_13_gram54_checked : box11107_13_gram54.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram54_run (by decide +kernel)

private def box11107_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram53_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194))).map Grid.toRows)
private def box11107_13_gram55_run0 : Option (Grid 12) := box11107_13_gram55_run0Rows.map Grid.ofRows
private theorem box11107_13_gram55_run0_eq : (box11107_13_gram53_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194)) = box11107_13_gram55_run0 := by decide +kernel

private theorem box11107_13_gram55_run : box11107_13_gram53_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194) = box11107_13_gram55_run0 :=
  box11107_13_gram55_run0_eq

def box11107_13_gram55 : Tree 12 := .close 6 0xa9b7a791a1b9b197b1966194
private theorem box11107_13_gram55_checked : box11107_13_gram55.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram55_run (by decide +kernel)

def box11107_13_gram53 : Tree 12 := .split 1 0x9783 1 9 (176214689946537) box11107_13_gram54 box11107_13_gram55
private theorem box11107_13_gram53_checked : box11107_13_gram53.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram49_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram53_run box11107_13_gram53_left_eq box11107_13_gram53_right_eq box11107_13_gram54_checked box11107_13_gram55_checked

def box11107_13_gram49 : Tree 12 := .split 0 0x0 3 9 (187252933878527) box11107_13_gram50 box11107_13_gram53
private theorem box11107_13_gram49_checked : box11107_13_gram49.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram49_run box11107_13_gram49_left_eq box11107_13_gram49_right_eq box11107_13_gram50_checked box11107_13_gram53_checked

private def box11107_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram48_right.bind (run row11107Orientation.signs 8 0x4081819484903210b196845343919031))).map Grid.toRows)
private def box11107_13_gram56_run0 : Option (Grid 12) := box11107_13_gram56_run0Rows.map Grid.ofRows
private theorem box11107_13_gram56_run0_eq : (box11107_13_gram48_right.bind (run row11107Orientation.signs 8 0x4081819484903210b196845343919031)) = box11107_13_gram56_run0 := by decide +kernel

private theorem box11107_13_gram56_run : box11107_13_gram48_right.bind (run row11107Orientation.signs 8 0x4081819484903210b196845343919031) = box11107_13_gram56_run0 :=
  box11107_13_gram56_run0_eq

private def box11107_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram56_run0 0 0 3 9 (187252933878527) false).map Grid.toRows)
private def box11107_13_gram56_left : Option (Grid 12) := box11107_13_gram56_leftRows.map Grid.ofRows
private theorem box11107_13_gram56_left_eq : splitChild? row11107Orientation.signs box11107_13_gram56_run0 0 0 3 9 (187252933878527) false = box11107_13_gram56_left := by decide +kernel

private def box11107_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram56_run0 0 0 3 9 (187252933878527) true).map Grid.toRows)
private def box11107_13_gram56_right : Option (Grid 12) := box11107_13_gram56_rightRows.map Grid.ofRows
private theorem box11107_13_gram56_right_eq : splitChild? row11107Orientation.signs box11107_13_gram56_run0 0 0 3 9 (187252933878527) true = box11107_13_gram56_right := by decide +kernel

private def box11107_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram56_left.bind (run row11107Orientation.signs 6 0x819484904081849081939783))).map Grid.toRows)
private def box11107_13_gram57_run0 : Option (Grid 12) := box11107_13_gram57_run0Rows.map Grid.ofRows
private theorem box11107_13_gram57_run0_eq : (box11107_13_gram56_left.bind (run row11107Orientation.signs 6 0x819484904081849081939783)) = box11107_13_gram57_run0 := by decide +kernel

private theorem box11107_13_gram57_run : box11107_13_gram56_left.bind (run row11107Orientation.signs 6 0x819484904081849081939783) = box11107_13_gram57_run0 :=
  box11107_13_gram57_run0_eq

private def box11107_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram57_run0 0 0 1 9 (198291177810516) false).map Grid.toRows)
private def box11107_13_gram57_left : Option (Grid 12) := box11107_13_gram57_leftRows.map Grid.ofRows
private theorem box11107_13_gram57_left_eq : splitChild? row11107Orientation.signs box11107_13_gram57_run0 0 0 1 9 (198291177810516) false = box11107_13_gram57_left := by decide +kernel

private def box11107_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram57_run0 0 0 1 9 (198291177810516) true).map Grid.toRows)
private def box11107_13_gram57_right : Option (Grid 12) := box11107_13_gram57_rightRows.map Grid.ofRows
private theorem box11107_13_gram57_right_eq : splitChild? row11107Orientation.signs box11107_13_gram57_run0 0 0 1 9 (198291177810516) true = box11107_13_gram57_right := by decide +kernel

private def box11107_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram57_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194))).map Grid.toRows)
private def box11107_13_gram58_run0 : Option (Grid 12) := box11107_13_gram58_run0Rows.map Grid.ofRows
private theorem box11107_13_gram58_run0_eq : (box11107_13_gram57_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194)) = box11107_13_gram58_run0 := by decide +kernel

private theorem box11107_13_gram58_run : box11107_13_gram57_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194) = box11107_13_gram58_run0 :=
  box11107_13_gram58_run0_eq

def box11107_13_gram58 : Tree 12 := .close 6 0xa9b7a791a1b9b197b1966194
private theorem box11107_13_gram58_checked : box11107_13_gram58.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram58_run (by decide +kernel)

private def box11107_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram57_right.bind (run row11107Orientation.signs 12 0x74baa7b9b4a9a9b77483a791a1b9b197a197b19671834391))).map Grid.toRows)
private def box11107_13_gram59_run0 : Option (Grid 12) := box11107_13_gram59_run0Rows.map Grid.ofRows
private theorem box11107_13_gram59_run0_eq : (box11107_13_gram57_right.bind (run row11107Orientation.signs 12 0x74baa7b9b4a9a9b77483a791a1b9b197a197b19671834391)) = box11107_13_gram59_run0 := by decide +kernel

private theorem box11107_13_gram59_run : box11107_13_gram57_right.bind (run row11107Orientation.signs 12 0x74baa7b9b4a9a9b77483a791a1b9b197a197b19671834391) = box11107_13_gram59_run0 :=
  box11107_13_gram59_run0_eq

def box11107_13_gram59 : Tree 12 := .close 12 0x74baa7b9b4a9a9b77483a791a1b9b197a197b19671834391
private theorem box11107_13_gram59_checked : box11107_13_gram59.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram59_run (by decide +kernel)

def box11107_13_gram57 : Tree 12 := .split 6 0x819484904081849081939783 1 9 (198291177810516) box11107_13_gram58 box11107_13_gram59
private theorem box11107_13_gram57_checked : box11107_13_gram57.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box11107_13_gram57_run box11107_13_gram57_left_eq box11107_13_gram57_right_eq box11107_13_gram58_checked box11107_13_gram59_checked

private def box11107_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram56_right.bind (run row11107Orientation.signs 32 0xa1b9b197a197b38781b371838043a791b081b871b3714031b180a1b94398b197a197b387819481b37183b081b871b3718490b180b387819481b38043a791b081b871b3718490b180b387b081b8714031b1804398b1977183b081b871b18081947183b081b8718490b19781947183b1738043b062a041b231403184904398b3878194609471838043b871403184902130a1b9b1a94398b197a1978194718380434031849032404398819480434031849043988043408184904398b897819397839031))).map Grid.toRows)
private def box11107_13_gram60_run0 : Option (Grid 12) := box11107_13_gram60_run0Rows.map Grid.ofRows
private theorem box11107_13_gram60_run0_eq : (box11107_13_gram56_right.bind (run row11107Orientation.signs 32 0xa1b9b197a197b38781b371838043a791b081b871b3714031b180a1b94398b197a197b387819481b37183b081b871b3718490b180b387819481b38043a791b081b871b3718490b180b387b081b8714031b1804398b1977183b081b871b18081947183b081b8718490b19781947183b1738043b062a041b231403184904398b3878194609471838043b871403184902130a1b9b1a94398b197a1978194718380434031849032404398819480434031849043988043408184904398b897819397839031)) = box11107_13_gram60_run0 := by decide +kernel

private def box11107_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram60_run0.bind (run row11107Orientation.signs 32 0xa1b9b197a197b38781b371838043a791b081b871b3714031b180a1b94398b197a197b387819481b37183b081b871b3718490b180b387819481b38043a791b081b871b3718490b180b387b081b8714031b1804398b1977183b081b871b18081947183b081b8718490b19781947183b1738043b062a041b231403184904398b3878194))).map Grid.toRows)
private def box11107_13_gram60_run32 : Option (Grid 12) := box11107_13_gram60_run32Rows.map Grid.ofRows
private theorem box11107_13_gram60_run32_eq : (box11107_13_gram60_run0.bind (run row11107Orientation.signs 32 0xa1b9b197a197b38781b371838043a791b081b871b3714031b180a1b94398b197a197b387819481b37183b081b871b3718490b180b387819481b38043a791b081b871b3718490b180b387b081b8714031b1804398b1977183b081b871b18081947183b081b8718490b19781947183b1738043b062a041b231403184904398b3878194)) = box11107_13_gram60_run32 := by decide +kernel

private def box11107_13_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram60_run32.bind (run row11107Orientation.signs 32 0xa1b9b197a197b38781b371838043a791b081b871b3714031b180a1b94398b197a197b387819481b37183b081b871b3718490b180b387819481b38043a791b081b871))).map Grid.toRows)
private def box11107_13_gram60_run64 : Option (Grid 12) := box11107_13_gram60_run64Rows.map Grid.ofRows
private theorem box11107_13_gram60_run64_eq : (box11107_13_gram60_run32.bind (run row11107Orientation.signs 32 0xa1b9b197a197b38781b371838043a791b081b871b3714031b180a1b94398b197a197b387819481b37183b081b871b3718490b180b387819481b38043a791b081b871)) = box11107_13_gram60_run64 := by decide +kernel

private def box11107_13_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram60_run64.bind (run row11107Orientation.signs 1 0xa1b9))).map Grid.toRows)
private def box11107_13_gram60_run96 : Option (Grid 12) := box11107_13_gram60_run96Rows.map Grid.ofRows
private theorem box11107_13_gram60_run96_eq : (box11107_13_gram60_run64.bind (run row11107Orientation.signs 1 0xa1b9)) = box11107_13_gram60_run96 := by decide +kernel

private theorem box11107_13_gram60_run : box11107_13_gram56_right.bind (run row11107Orientation.signs 97 0xa1b9b197a197b38781b371838043a791b081b871b3714031b180a1b94398b197a197b387819481b37183b081b871b3718490b180b387819481b38043a791b081b871b3718490b180b387b081b8714031b1804398b1977183b081b871b18081947183b081b8718490b19781947183b1738043b062a041b231403184904398b3878194609471838043b871403184902130a1b9b1a94398b197a1978194718380434031849032404398819480434031849043988043408184904398b897819397839031) = box11107_13_gram60_run96 :=
  run_from_eq row11107Orientation.signs 32 65 0xa1b9b197a197b38781b371838043a791b081b871b3714031b180a1b94398b197a197b387819481b37183b081b871b3718490b180b387819481b38043a791b081b871b3718490b180b387b081b8714031b1804398b1977183b081b871b18081947183b081b8718490b19781947183b1738043b062a041b231403184904398b3878194609471838043b871403184902130a1b9b1a94398b197a1978194718380434031849032404398819480434031849043988043408184904398b897819397839031 box11107_13_gram60_run0_eq (run_from_eq row11107Orientation.signs 32 33 0xa1b9b197a197b38781b371838043a791b081b871b3714031b180a1b94398b197a197b387819481b37183b081b871b3718490b180b387819481b38043a791b081b871b3718490b180b387b081b8714031b1804398b1977183b081b871b18081947183b081b8718490b19781947183b1738043b062a041b231403184904398b3878194 box11107_13_gram60_run32_eq (run_from_eq row11107Orientation.signs 32 1 0xa1b9b197a197b38781b371838043a791b081b871b3714031b180a1b94398b197a197b387819481b37183b081b871b3718490b180b387819481b38043a791b081b871 box11107_13_gram60_run64_eq (box11107_13_gram60_run96_eq)))

private def box11107_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram60_run96 0 0 1 9 (198291177810516) false).map Grid.toRows)
private def box11107_13_gram60_left : Option (Grid 12) := box11107_13_gram60_leftRows.map Grid.ofRows
private theorem box11107_13_gram60_left_eq : splitChild? row11107Orientation.signs box11107_13_gram60_run96 0 0 1 9 (198291177810516) false = box11107_13_gram60_left := by decide +kernel

private def box11107_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_13_gram60_run96 0 0 1 9 (198291177810516) true).map Grid.toRows)
private def box11107_13_gram60_right : Option (Grid 12) := box11107_13_gram60_rightRows.map Grid.ofRows
private theorem box11107_13_gram60_right_eq : splitChild? row11107Orientation.signs box11107_13_gram60_run96 0 0 1 9 (198291177810516) true = box11107_13_gram60_right := by decide +kernel

private def box11107_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram60_left.bind (run row11107Orientation.signs 14 0x649774b6b483748376b17691b461b180b197619481b3718380434391))).map Grid.toRows)
private def box11107_13_gram61_run0 : Option (Grid 12) := box11107_13_gram61_run0Rows.map Grid.ofRows
private theorem box11107_13_gram61_run0_eq : (box11107_13_gram60_left.bind (run row11107Orientation.signs 14 0x649774b6b483748376b17691b461b180b197619481b3718380434391)) = box11107_13_gram61_run0 := by decide +kernel

private theorem box11107_13_gram61_run : box11107_13_gram60_left.bind (run row11107Orientation.signs 14 0x649774b6b483748376b17691b461b180b197619481b3718380434391) = box11107_13_gram61_run0 :=
  box11107_13_gram61_run0_eq

def box11107_13_gram61 : Tree 12 := .close 14 0x649774b6b483748376b17691b461b180b197619481b3718380434391
private theorem box11107_13_gram61_checked : box11107_13_gram61.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box11107_13_gram61_run (by decide +kernel)

private def box11107_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_13_gram60_right.bind (run row11107Orientation.signs 28 0xa9b7a7647483a6b176b17681a790b180a0b94398b197a19786948194619481b3718370838043a7914391b0817081b871b37190318490b180))).map Grid.toRows)
private def box11107_13_gram62_run0 : Option (Grid 12) := box11107_13_gram62_run0Rows.map Grid.ofRows
private theorem box11107_13_gram62_run0_eq : (box11107_13_gram60_right.bind (run row11107Orientation.signs 28 0xa9b7a7647483a6b176b17681a790b180a0b94398b197a19786948194619481b3718370838043a7914391b0817081b871b37190318490b180)) = box11107_13_gram62_run0 := by decide +kernel

private theorem box11107_13_gram62_run : box11107_13_gram60_right.bind (run row11107Orientation.signs 28 0xa9b7a7647483a6b176b17681a790b180a0b94398b197a19786948194619481b3718370838043a7914391b0817081b871b37190318490b180) = box11107_13_gram62_run0 :=
  box11107_13_gram62_run0_eq

def box11107_13_gram62 : Tree 12 := .close 28 0xa9b7a7647483a6b176b17681a790b180a0b94398b197a19786948194619481b3718370838043a7914391b0817081b871b37190318490b180
private theorem box11107_13_gram62_checked : box11107_13_gram62.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box11107_13_gram62_run (by decide +kernel)

def box11107_13_gram60 : Tree 12 := .split 97 0xa1b9b197a197b38781b371838043a791b081b871b3714031b180a1b94398b197a197b387819481b37183b081b871b3718490b180b387819481b38043a791b081b871b3718490b180b387b081b8714031b1804398b1977183b081b871b18081947183b081b8718490b19781947183b1738043b062a041b231403184904398b3878194609471838043b871403184902130a1b9b1a94398b197a1978194718380434031849032404398819480434031849043988043408184904398b897819397839031 1 9 (198291177810516) box11107_13_gram61 box11107_13_gram62
private theorem box11107_13_gram60_checked : box11107_13_gram60.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram60_run box11107_13_gram60_left_eq box11107_13_gram60_right_eq box11107_13_gram61_checked box11107_13_gram62_checked

def box11107_13_gram56 : Tree 12 := .split 8 0x4081819484903210b196845343919031 3 9 (187252933878527) box11107_13_gram57 box11107_13_gram60
private theorem box11107_13_gram56_checked : box11107_13_gram56.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram48_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram56_run box11107_13_gram56_left_eq box11107_13_gram56_right_eq box11107_13_gram57_checked box11107_13_gram60_checked

def box11107_13_gram48 : Tree 12 := .split 1 0x8193 1 9 (187252933878527) box11107_13_gram49 box11107_13_gram56
private theorem box11107_13_gram48_checked : box11107_13_gram48.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram48_run box11107_13_gram48_left_eq box11107_13_gram48_right_eq box11107_13_gram49_checked box11107_13_gram56_checked

def box11107_13_gram40 : Tree 12 := .split 0 0x0 3 9 (165176446014548) box11107_13_gram41 box11107_13_gram48
private theorem box11107_13_gram40_checked : box11107_13_gram40.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram40_run box11107_13_gram40_left_eq box11107_13_gram40_right_eq box11107_13_gram41_checked box11107_13_gram48_checked

def box11107_13_gram20 : Tree 12 := .split 0 0x0 1 9 (165176446014548) box11107_13_gram21 box11107_13_gram40
private theorem box11107_13_gram20_checked : box11107_13_gram20.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram20_run box11107_13_gram20_left_eq box11107_13_gram20_right_eq box11107_13_gram21_checked box11107_13_gram40_checked

def box11107_13_gram12 : Tree 12 := .split 0 0x0 3 9 (121023470286590) box11107_13_gram13 box11107_13_gram20
private theorem box11107_13_gram12_checked : box11107_13_gram12.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11107_13_gram12_run box11107_13_gram12_left_eq box11107_13_gram12_right_eq box11107_13_gram13_checked box11107_13_gram20_checked

def box11107_13_gram0 : Tree 12 := .split 5 0x402121404021b4a9b387 1 9 (121023470286590) box11107_13_gram1 box11107_13_gram12
private theorem box11107_13_gram0_checked : box11107_13_gram0.checkToFrom row11107Orientation.signs (fun _ => false) box11107_13_start = true :=
  Tree.checkToFrom_split_eq box11107_13_gram0_run box11107_13_gram0_left_eq box11107_13_gram0_right_eq box11107_13_gram1_checked box11107_13_gram12_checked

def box11107_13 : CoherenceTree 12 := .box box11107_13_gram0

theorem box11107_13_checked : box11107_13.withAngles row11107Pattern row11107Orientation.signs row11107Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11107Pattern) (s := row11107Orientation.signs) (cuts := row11107Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11107_13_gram0)
    box11107_13_start_eq box11107_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
