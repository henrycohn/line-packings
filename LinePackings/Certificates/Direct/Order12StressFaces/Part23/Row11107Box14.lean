module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11107 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11107_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11107Pattern row11107Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11107_14_start : Option (Grid 12) := box11107_14_startRows.map Grid.ofRows
private theorem box11107_14_start_eq : (some (angleStart row11107Pattern row11107Cuts (209329421742506, 209698857649439))) = box11107_14_start := by decide +kernel

private def box11107_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_start.bind (run row11107Orientation.signs 3 0xb4a9b3874021))).map Grid.toRows)
private def box11107_14_gram0_run0 : Option (Grid 12) := box11107_14_gram0_run0Rows.map Grid.ofRows
private theorem box11107_14_gram0_run0_eq : (box11107_14_start.bind (run row11107Orientation.signs 3 0xb4a9b3874021)) = box11107_14_gram0_run0 := by decide +kernel

private theorem box11107_14_gram0_run : box11107_14_start.bind (run row11107Orientation.signs 3 0xb4a9b3874021) = box11107_14_gram0_run0 :=
  box11107_14_gram0_run0_eq

private def box11107_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram0_run0 0 0 1 9 (121726370613165) false).map Grid.toRows)
private def box11107_14_gram0_left : Option (Grid 12) := box11107_14_gram0_leftRows.map Grid.ofRows
private theorem box11107_14_gram0_left_eq : splitChild? row11107Orientation.signs box11107_14_gram0_run0 0 0 1 9 (121726370613165) false = box11107_14_gram0_left := by decide +kernel

private def box11107_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram0_run0 0 0 1 9 (121726370613165) true).map Grid.toRows)
private def box11107_14_gram0_right : Option (Grid 12) := box11107_14_gram0_rightRows.map Grid.ofRows
private theorem box11107_14_gram0_right_eq : splitChild? row11107Orientation.signs box11107_14_gram0_run0 0 0 1 9 (121726370613165) true = box11107_14_gram0_right := by decide +kernel

private def box11107_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram0_left.bind (run row11107Orientation.signs 1 0xa194))).map Grid.toRows)
private def box11107_14_gram1_run0 : Option (Grid 12) := box11107_14_gram1_run0Rows.map Grid.ofRows
private theorem box11107_14_gram1_run0_eq : (box11107_14_gram0_left.bind (run row11107Orientation.signs 1 0xa194)) = box11107_14_gram1_run0 := by decide +kernel

private theorem box11107_14_gram1_run : box11107_14_gram0_left.bind (run row11107Orientation.signs 1 0xa194) = box11107_14_gram1_run0 :=
  box11107_14_gram1_run0_eq

private def box11107_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram1_run0 0 0 3 9 (121726370613165) false).map Grid.toRows)
private def box11107_14_gram1_left : Option (Grid 12) := box11107_14_gram1_leftRows.map Grid.ofRows
private theorem box11107_14_gram1_left_eq : splitChild? row11107Orientation.signs box11107_14_gram1_run0 0 0 3 9 (121726370613165) false = box11107_14_gram1_left := by decide +kernel

private def box11107_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram1_run0 0 0 3 9 (121726370613165) true).map Grid.toRows)
private def box11107_14_gram1_right : Option (Grid 12) := box11107_14_gram1_rightRows.map Grid.ofRows
private theorem box11107_14_gram1_right_eq : splitChild? row11107Orientation.signs box11107_14_gram1_run0 0 0 3 9 (121726370613165) true = box11107_14_gram1_right := by decide +kernel

private def box11107_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram1_left.bind (run row11107Orientation.signs 1 0xa398))).map Grid.toRows)
private def box11107_14_gram2_run0 : Option (Grid 12) := box11107_14_gram2_run0Rows.map Grid.ofRows
private theorem box11107_14_gram2_run0_eq : (box11107_14_gram1_left.bind (run row11107Orientation.signs 1 0xa398)) = box11107_14_gram2_run0 := by decide +kernel

private theorem box11107_14_gram2_run : box11107_14_gram1_left.bind (run row11107Orientation.signs 1 0xa398) = box11107_14_gram2_run0 :=
  box11107_14_gram2_run0_eq

private def box11107_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram2_run0 0 0 1 9 (77740127095028) false).map Grid.toRows)
private def box11107_14_gram2_left : Option (Grid 12) := box11107_14_gram2_leftRows.map Grid.ofRows
private theorem box11107_14_gram2_left_eq : splitChild? row11107Orientation.signs box11107_14_gram2_run0 0 0 1 9 (77740127095028) false = box11107_14_gram2_left := by decide +kernel

private def box11107_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram2_run0 0 0 1 9 (77740127095028) true).map Grid.toRows)
private def box11107_14_gram2_right : Option (Grid 12) := box11107_14_gram2_rightRows.map Grid.ofRows
private theorem box11107_14_gram2_right_eq : splitChild? row11107Orientation.signs box11107_14_gram2_run0 0 0 1 9 (77740127095028) true = box11107_14_gram2_right := by decide +kernel

private def box11107_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram2_left.bind (run row11107Orientation.signs 7 0x91ba91b7b19771b9b1a9b1a4a194))).map Grid.toRows)
private def box11107_14_gram3_run0 : Option (Grid 12) := box11107_14_gram3_run0Rows.map Grid.ofRows
private theorem box11107_14_gram3_run0_eq : (box11107_14_gram2_left.bind (run row11107Orientation.signs 7 0x91ba91b7b19771b9b1a9b1a4a194)) = box11107_14_gram3_run0 := by decide +kernel

private theorem box11107_14_gram3_run : box11107_14_gram2_left.bind (run row11107Orientation.signs 7 0x91ba91b7b19771b9b1a9b1a4a194) = box11107_14_gram3_run0 :=
  box11107_14_gram3_run0_eq

def box11107_14_gram3 : Tree 12 := .close 7 0x91ba91b7b19771b9b1a9b1a4a194
private theorem box11107_14_gram3_checked : box11107_14_gram3.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram3_run (by decide +kernel)

private theorem box11107_14_gram4_run : box11107_14_gram2_right.bind (run row11107Orientation.signs 0 0x0) = box11107_14_gram2_right :=
  run_from_zero row11107Orientation.signs 0 box11107_14_gram2_right

private def box11107_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram2_right 0 0 3 9 (77740127095028) false).map Grid.toRows)
private def box11107_14_gram4_left : Option (Grid 12) := box11107_14_gram4_leftRows.map Grid.ofRows
private theorem box11107_14_gram4_left_eq : splitChild? row11107Orientation.signs box11107_14_gram2_right 0 0 3 9 (77740127095028) false = box11107_14_gram4_left := by decide +kernel

private def box11107_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram2_right 0 0 3 9 (77740127095028) true).map Grid.toRows)
private def box11107_14_gram4_right : Option (Grid 12) := box11107_14_gram4_rightRows.map Grid.ofRows
private theorem box11107_14_gram4_right_eq : splitChild? row11107Orientation.signs box11107_14_gram2_right 0 0 3 9 (77740127095028) true = box11107_14_gram4_right := by decide +kernel

private def box11107_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram4_left.bind (run row11107Orientation.signs 5 0x93baa3b9b3a9b397a391))).map Grid.toRows)
private def box11107_14_gram5_run0 : Option (Grid 12) := box11107_14_gram5_run0Rows.map Grid.ofRows
private theorem box11107_14_gram5_run0_eq : (box11107_14_gram4_left.bind (run row11107Orientation.signs 5 0x93baa3b9b3a9b397a391)) = box11107_14_gram5_run0 := by decide +kernel

private theorem box11107_14_gram5_run : box11107_14_gram4_left.bind (run row11107Orientation.signs 5 0x93baa3b9b3a9b397a391) = box11107_14_gram5_run0 :=
  box11107_14_gram5_run0_eq

def box11107_14_gram5 : Tree 12 := .close 5 0x93baa3b9b3a9b397a391
private theorem box11107_14_gram5_checked : box11107_14_gram5.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram5_run (by decide +kernel)

private def box11107_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram4_right.bind (run row11107Orientation.signs 7 0x91a393baa3b9a3b7b3979783a391))).map Grid.toRows)
private def box11107_14_gram6_run0 : Option (Grid 12) := box11107_14_gram6_run0Rows.map Grid.ofRows
private theorem box11107_14_gram6_run0_eq : (box11107_14_gram4_right.bind (run row11107Orientation.signs 7 0x91a393baa3b9a3b7b3979783a391)) = box11107_14_gram6_run0 := by decide +kernel

private theorem box11107_14_gram6_run : box11107_14_gram4_right.bind (run row11107Orientation.signs 7 0x91a393baa3b9a3b7b3979783a391) = box11107_14_gram6_run0 :=
  box11107_14_gram6_run0_eq

def box11107_14_gram6 : Tree 12 := .close 7 0x91a393baa3b9a3b7b3979783a391
private theorem box11107_14_gram6_checked : box11107_14_gram6.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram6_run (by decide +kernel)

def box11107_14_gram4 : Tree 12 := .split 0 0x0 3 9 (77740127095028) box11107_14_gram5 box11107_14_gram6
private theorem box11107_14_gram4_checked : box11107_14_gram4.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram4_run box11107_14_gram4_left_eq box11107_14_gram4_right_eq box11107_14_gram5_checked box11107_14_gram6_checked

def box11107_14_gram2 : Tree 12 := .split 1 0xa398 1 9 (77740127095028) box11107_14_gram3 box11107_14_gram4
private theorem box11107_14_gram2_checked : box11107_14_gram2.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram2_run box11107_14_gram2_left_eq box11107_14_gram2_right_eq box11107_14_gram3_checked box11107_14_gram4_checked

private def box11107_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram1_right.bind (run row11107Orientation.signs 4 0x4031431040314391))).map Grid.toRows)
private def box11107_14_gram7_run0 : Option (Grid 12) := box11107_14_gram7_run0Rows.map Grid.ofRows
private theorem box11107_14_gram7_run0_eq : (box11107_14_gram1_right.bind (run row11107Orientation.signs 4 0x4031431040314391)) = box11107_14_gram7_run0 := by decide +kernel

private theorem box11107_14_gram7_run : box11107_14_gram1_right.bind (run row11107Orientation.signs 4 0x4031431040314391) = box11107_14_gram7_run0 :=
  box11107_14_gram7_run0_eq

private def box11107_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram7_run0 0 0 1 9 (77740127095028) false).map Grid.toRows)
private def box11107_14_gram7_left : Option (Grid 12) := box11107_14_gram7_leftRows.map Grid.ofRows
private theorem box11107_14_gram7_left_eq : splitChild? row11107Orientation.signs box11107_14_gram7_run0 0 0 1 9 (77740127095028) false = box11107_14_gram7_left := by decide +kernel

private def box11107_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram7_run0 0 0 1 9 (77740127095028) true).map Grid.toRows)
private def box11107_14_gram7_right : Option (Grid 12) := box11107_14_gram7_rightRows.map Grid.ofRows
private theorem box11107_14_gram7_right_eq : splitChild? row11107Orientation.signs box11107_14_gram7_run0 0 0 1 9 (77740127095028) true = box11107_14_gram7_right := by decide +kernel

private def box11107_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram7_left.bind (run row11107Orientation.signs 5 0xa9b79783a79193414310))).map Grid.toRows)
private def box11107_14_gram8_run0 : Option (Grid 12) := box11107_14_gram8_run0Rows.map Grid.ofRows
private theorem box11107_14_gram8_run0_eq : (box11107_14_gram7_left.bind (run row11107Orientation.signs 5 0xa9b79783a79193414310)) = box11107_14_gram8_run0 := by decide +kernel

private theorem box11107_14_gram8_run : box11107_14_gram7_left.bind (run row11107Orientation.signs 5 0xa9b79783a79193414310) = box11107_14_gram8_run0 :=
  box11107_14_gram8_run0_eq

def box11107_14_gram8 : Tree 12 := .close 5 0xa9b79783a79193414310
private theorem box11107_14_gram8_checked : box11107_14_gram8.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram8_run (by decide +kernel)

private def box11107_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram7_right.bind (run row11107Orientation.signs 1 0x4391))).map Grid.toRows)
private def box11107_14_gram9_run0 : Option (Grid 12) := box11107_14_gram9_run0Rows.map Grid.ofRows
private theorem box11107_14_gram9_run0_eq : (box11107_14_gram7_right.bind (run row11107Orientation.signs 1 0x4391)) = box11107_14_gram9_run0 := by decide +kernel

private theorem box11107_14_gram9_run : box11107_14_gram7_right.bind (run row11107Orientation.signs 1 0x4391) = box11107_14_gram9_run0 :=
  box11107_14_gram9_run0_eq

private def box11107_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram9_run0 0 0 3 9 (154761952876141) false).map Grid.toRows)
private def box11107_14_gram9_left : Option (Grid 12) := box11107_14_gram9_leftRows.map Grid.ofRows
private theorem box11107_14_gram9_left_eq : splitChild? row11107Orientation.signs box11107_14_gram9_run0 0 0 3 9 (154761952876141) false = box11107_14_gram9_left := by decide +kernel

private def box11107_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram9_run0 0 0 3 9 (154761952876141) true).map Grid.toRows)
private def box11107_14_gram9_right : Option (Grid 12) := box11107_14_gram9_rightRows.map Grid.ofRows
private theorem box11107_14_gram9_right_eq : splitChild? row11107Orientation.signs box11107_14_gram9_run0 0 0 3 9 (154761952876141) true = box11107_14_gram9_right := by decide +kernel

private def box11107_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram9_left.bind (run row11107Orientation.signs 3 0xa971a7b99783))).map Grid.toRows)
private def box11107_14_gram10_run0 : Option (Grid 12) := box11107_14_gram10_run0Rows.map Grid.ofRows
private theorem box11107_14_gram10_run0_eq : (box11107_14_gram9_left.bind (run row11107Orientation.signs 3 0xa971a7b99783)) = box11107_14_gram10_run0 := by decide +kernel

private theorem box11107_14_gram10_run : box11107_14_gram9_left.bind (run row11107Orientation.signs 3 0xa971a7b99783) = box11107_14_gram10_run0 :=
  box11107_14_gram10_run0_eq

def box11107_14_gram10 : Tree 12 := .close 3 0xa971a7b99783
private theorem box11107_14_gram10_checked : box11107_14_gram10.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram10_run (by decide +kernel)

private def box11107_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram9_right.bind (run row11107Orientation.signs 17 0xa74174baa7b9b4a9a9b797837483a791934143108493934140314310439140314310))).map Grid.toRows)
private def box11107_14_gram11_run0 : Option (Grid 12) := box11107_14_gram11_run0Rows.map Grid.ofRows
private theorem box11107_14_gram11_run0_eq : (box11107_14_gram9_right.bind (run row11107Orientation.signs 17 0xa74174baa7b9b4a9a9b797837483a791934143108493934140314310439140314310)) = box11107_14_gram11_run0 := by decide +kernel

private theorem box11107_14_gram11_run : box11107_14_gram9_right.bind (run row11107Orientation.signs 17 0xa74174baa7b9b4a9a9b797837483a791934143108493934140314310439140314310) = box11107_14_gram11_run0 :=
  box11107_14_gram11_run0_eq

def box11107_14_gram11 : Tree 12 := .close 17 0xa74174baa7b9b4a9a9b797837483a791934143108493934140314310439140314310
private theorem box11107_14_gram11_checked : box11107_14_gram11.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram11_run (by decide +kernel)

def box11107_14_gram9 : Tree 12 := .split 1 0x4391 3 9 (154761952876141) box11107_14_gram10 box11107_14_gram11
private theorem box11107_14_gram9_checked : box11107_14_gram9.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram9_run box11107_14_gram9_left_eq box11107_14_gram9_right_eq box11107_14_gram10_checked box11107_14_gram11_checked

def box11107_14_gram7 : Tree 12 := .split 4 0x4031431040314391 1 9 (77740127095028) box11107_14_gram8 box11107_14_gram9
private theorem box11107_14_gram7_checked : box11107_14_gram7.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram7_run box11107_14_gram7_left_eq box11107_14_gram7_right_eq box11107_14_gram8_checked box11107_14_gram9_checked

def box11107_14_gram1 : Tree 12 := .split 1 0xa194 3 9 (121726370613165) box11107_14_gram2 box11107_14_gram7
private theorem box11107_14_gram1_checked : box11107_14_gram1.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram1_run box11107_14_gram1_left_eq box11107_14_gram1_right_eq box11107_14_gram2_checked box11107_14_gram7_checked

private theorem box11107_14_gram12_run : box11107_14_gram0_right.bind (run row11107Orientation.signs 0 0x0) = box11107_14_gram0_right :=
  run_from_zero row11107Orientation.signs 0 box11107_14_gram0_right

private def box11107_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram0_right 0 0 3 9 (121726370613165) false).map Grid.toRows)
private def box11107_14_gram12_left : Option (Grid 12) := box11107_14_gram12_leftRows.map Grid.ofRows
private theorem box11107_14_gram12_left_eq : splitChild? row11107Orientation.signs box11107_14_gram0_right 0 0 3 9 (121726370613165) false = box11107_14_gram12_left := by decide +kernel

private def box11107_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram0_right 0 0 3 9 (121726370613165) true).map Grid.toRows)
private def box11107_14_gram12_right : Option (Grid 12) := box11107_14_gram12_rightRows.map Grid.ofRows
private theorem box11107_14_gram12_right_eq : splitChild? row11107Orientation.signs box11107_14_gram0_right 0 0 3 9 (121726370613165) true = box11107_14_gram12_right := by decide +kernel

private def box11107_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram12_left.bind (run row11107Orientation.signs 1 0xa398))).map Grid.toRows)
private def box11107_14_gram13_run0 : Option (Grid 12) := box11107_14_gram13_run0Rows.map Grid.ofRows
private theorem box11107_14_gram13_run0_eq : (box11107_14_gram12_left.bind (run row11107Orientation.signs 1 0xa398)) = box11107_14_gram13_run0 := by decide +kernel

private theorem box11107_14_gram13_run : box11107_14_gram12_left.bind (run row11107Orientation.signs 1 0xa398) = box11107_14_gram13_run0 :=
  box11107_14_gram13_run0_eq

private def box11107_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram13_run0 0 0 1 9 (165712614131302) false).map Grid.toRows)
private def box11107_14_gram13_left : Option (Grid 12) := box11107_14_gram13_leftRows.map Grid.ofRows
private theorem box11107_14_gram13_left_eq : splitChild? row11107Orientation.signs box11107_14_gram13_run0 0 0 1 9 (165712614131302) false = box11107_14_gram13_left := by decide +kernel

private def box11107_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram13_run0 0 0 1 9 (165712614131302) true).map Grid.toRows)
private def box11107_14_gram13_right : Option (Grid 12) := box11107_14_gram13_rightRows.map Grid.ofRows
private theorem box11107_14_gram13_right_eq : splitChild? row11107Orientation.signs box11107_14_gram13_run0 0 0 1 9 (165712614131302) true = box11107_14_gram13_right := by decide +kernel

private theorem box11107_14_gram14_run : box11107_14_gram13_left.bind (run row11107Orientation.signs 0 0x0) = box11107_14_gram13_left :=
  run_from_zero row11107Orientation.signs 0 box11107_14_gram13_left

private def box11107_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram13_left 0 0 3 9 (77740127095028) false).map Grid.toRows)
private def box11107_14_gram14_left : Option (Grid 12) := box11107_14_gram14_leftRows.map Grid.ofRows
private theorem box11107_14_gram14_left_eq : splitChild? row11107Orientation.signs box11107_14_gram13_left 0 0 3 9 (77740127095028) false = box11107_14_gram14_left := by decide +kernel

private def box11107_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram13_left 0 0 3 9 (77740127095028) true).map Grid.toRows)
private def box11107_14_gram14_right : Option (Grid 12) := box11107_14_gram14_rightRows.map Grid.ofRows
private theorem box11107_14_gram14_right_eq : splitChild? row11107Orientation.signs box11107_14_gram13_left 0 0 3 9 (77740127095028) true = box11107_14_gram14_right := by decide +kernel

private def box11107_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram14_left.bind (run row11107Orientation.signs 14 0x91b7b197b1a4b9a3b4a3b493a1939783439193baa3b9a398a3b7b397))).map Grid.toRows)
private def box11107_14_gram15_run0 : Option (Grid 12) := box11107_14_gram15_run0Rows.map Grid.ofRows
private theorem box11107_14_gram15_run0_eq : (box11107_14_gram14_left.bind (run row11107Orientation.signs 14 0x91b7b197b1a4b9a3b4a3b493a1939783439193baa3b9a398a3b7b397)) = box11107_14_gram15_run0 := by decide +kernel

private theorem box11107_14_gram15_run : box11107_14_gram14_left.bind (run row11107Orientation.signs 14 0x91b7b197b1a4b9a3b4a3b493a1939783439193baa3b9a398a3b7b397) = box11107_14_gram15_run0 :=
  box11107_14_gram15_run0_eq

def box11107_14_gram15 : Tree 12 := .close 14 0x91b7b197b1a4b9a3b4a3b493a1939783439193baa3b9a398a3b7b397
private theorem box11107_14_gram15_checked : box11107_14_gram15.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram15_run (by decide +kernel)

private def box11107_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram14_right.bind (run row11107Orientation.signs 20 0x91b7b9a7b19797a3a793a97393a1a391a7b9a3b9b1a4b493a193a931a3b9a3b7b397a19797834391))).map Grid.toRows)
private def box11107_14_gram16_run0 : Option (Grid 12) := box11107_14_gram16_run0Rows.map Grid.ofRows
private theorem box11107_14_gram16_run0_eq : (box11107_14_gram14_right.bind (run row11107Orientation.signs 20 0x91b7b9a7b19797a3a793a97393a1a391a7b9a3b9b1a4b493a193a931a3b9a3b7b397a19797834391)) = box11107_14_gram16_run0 := by decide +kernel

private theorem box11107_14_gram16_run : box11107_14_gram14_right.bind (run row11107Orientation.signs 20 0x91b7b9a7b19797a3a793a97393a1a391a7b9a3b9b1a4b493a193a931a3b9a3b7b397a19797834391) = box11107_14_gram16_run0 :=
  box11107_14_gram16_run0_eq

def box11107_14_gram16 : Tree 12 := .close 20 0x91b7b9a7b19797a3a793a97393a1a391a7b9a3b9b1a4b493a193a931a3b9a3b7b397a19797834391
private theorem box11107_14_gram16_checked : box11107_14_gram16.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram16_run (by decide +kernel)

def box11107_14_gram14 : Tree 12 := .split 0 0x0 3 9 (77740127095028) box11107_14_gram15 box11107_14_gram16
private theorem box11107_14_gram14_checked : box11107_14_gram14.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram14_run box11107_14_gram14_left_eq box11107_14_gram14_right_eq box11107_14_gram15_checked box11107_14_gram16_checked

private def box11107_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram13_right.bind (run row11107Orientation.signs 1 0x9341))).map Grid.toRows)
private def box11107_14_gram17_run0 : Option (Grid 12) := box11107_14_gram17_run0Rows.map Grid.ofRows
private theorem box11107_14_gram17_run0_eq : (box11107_14_gram13_right.bind (run row11107Orientation.signs 1 0x9341)) = box11107_14_gram17_run0 := by decide +kernel

private theorem box11107_14_gram17_run : box11107_14_gram13_right.bind (run row11107Orientation.signs 1 0x9341) = box11107_14_gram17_run0 :=
  box11107_14_gram17_run0_eq

private def box11107_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram17_run0 0 0 3 9 (78872505006629) false).map Grid.toRows)
private def box11107_14_gram17_left : Option (Grid 12) := box11107_14_gram17_leftRows.map Grid.ofRows
private theorem box11107_14_gram17_left_eq : splitChild? row11107Orientation.signs box11107_14_gram17_run0 0 0 3 9 (78872505006629) false = box11107_14_gram17_left := by decide +kernel

private def box11107_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram17_run0 0 0 3 9 (78872505006629) true).map Grid.toRows)
private def box11107_14_gram17_right : Option (Grid 12) := box11107_14_gram17_rightRows.map Grid.ofRows
private theorem box11107_14_gram17_right_eq : splitChild? row11107Orientation.signs box11107_14_gram17_run0 0 0 3 9 (78872505006629) true = box11107_14_gram17_right := by decide +kernel

private def box11107_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram17_left.bind (run row11107Orientation.signs 8 0xa9b7a793978393baa3b9a398a3b7b397))).map Grid.toRows)
private def box11107_14_gram18_run0 : Option (Grid 12) := box11107_14_gram18_run0Rows.map Grid.ofRows
private theorem box11107_14_gram18_run0_eq : (box11107_14_gram17_left.bind (run row11107Orientation.signs 8 0xa9b7a793978393baa3b9a398a3b7b397)) = box11107_14_gram18_run0 := by decide +kernel

private theorem box11107_14_gram18_run : box11107_14_gram17_left.bind (run row11107Orientation.signs 8 0xa9b7a793978393baa3b9a398a3b7b397) = box11107_14_gram18_run0 :=
  box11107_14_gram18_run0_eq

def box11107_14_gram18 : Tree 12 := .close 8 0xa9b7a793978393baa3b9a398a3b7b397
private theorem box11107_14_gram18_checked : box11107_14_gram18.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram18_run (by decide +kernel)

private def box11107_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram17_right.bind (run row11107Orientation.signs 23 0xb971b93171b9b397b19791b6b1966194978393b1b96191b6b1966194b19791b6b197b183b873b173b39781939783))).map Grid.toRows)
private def box11107_14_gram19_run0 : Option (Grid 12) := box11107_14_gram19_run0Rows.map Grid.ofRows
private theorem box11107_14_gram19_run0_eq : (box11107_14_gram17_right.bind (run row11107Orientation.signs 23 0xb971b93171b9b397b19791b6b1966194978393b1b96191b6b1966194b19791b6b197b183b873b173b39781939783)) = box11107_14_gram19_run0 := by decide +kernel

private theorem box11107_14_gram19_run : box11107_14_gram17_right.bind (run row11107Orientation.signs 23 0xb971b93171b9b397b19791b6b1966194978393b1b96191b6b1966194b19791b6b197b183b873b173b39781939783) = box11107_14_gram19_run0 :=
  box11107_14_gram19_run0_eq

def box11107_14_gram19 : Tree 12 := .close 23 0xb971b93171b9b397b19791b6b1966194978393b1b96191b6b1966194b19791b6b197b183b873b173b39781939783
private theorem box11107_14_gram19_checked : box11107_14_gram19.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram19_run (by decide +kernel)

def box11107_14_gram17 : Tree 12 := .split 1 0x9341 3 9 (78872505006629) box11107_14_gram18 box11107_14_gram19
private theorem box11107_14_gram17_checked : box11107_14_gram17.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram17_run box11107_14_gram17_left_eq box11107_14_gram17_right_eq box11107_14_gram18_checked box11107_14_gram19_checked

def box11107_14_gram13 : Tree 12 := .split 1 0xa398 1 9 (165712614131302) box11107_14_gram14 box11107_14_gram17
private theorem box11107_14_gram13_checked : box11107_14_gram13.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram13_run box11107_14_gram13_left_eq box11107_14_gram13_right_eq box11107_14_gram14_checked box11107_14_gram17_checked

private theorem box11107_14_gram20_run : box11107_14_gram12_right.bind (run row11107Orientation.signs 0 0x0) = box11107_14_gram12_right :=
  run_from_zero row11107Orientation.signs 0 box11107_14_gram12_right

private def box11107_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram12_right 0 0 1 9 (165712614131302) false).map Grid.toRows)
private def box11107_14_gram20_left : Option (Grid 12) := box11107_14_gram20_leftRows.map Grid.ofRows
private theorem box11107_14_gram20_left_eq : splitChild? row11107Orientation.signs box11107_14_gram12_right 0 0 1 9 (165712614131302) false = box11107_14_gram20_left := by decide +kernel

private def box11107_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram12_right 0 0 1 9 (165712614131302) true).map Grid.toRows)
private def box11107_14_gram20_right : Option (Grid 12) := box11107_14_gram20_rightRows.map Grid.ofRows
private theorem box11107_14_gram20_right_eq : splitChild? row11107Orientation.signs box11107_14_gram12_right 0 0 1 9 (165712614131302) true = box11107_14_gram20_right := by decide +kernel

private theorem box11107_14_gram21_run : box11107_14_gram20_left.bind (run row11107Orientation.signs 0 0x0) = box11107_14_gram20_left :=
  run_from_zero row11107Orientation.signs 0 box11107_14_gram20_left

private def box11107_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram20_left 0 0 3 9 (165712614131302) false).map Grid.toRows)
private def box11107_14_gram21_left : Option (Grid 12) := box11107_14_gram21_leftRows.map Grid.ofRows
private theorem box11107_14_gram21_left_eq : splitChild? row11107Orientation.signs box11107_14_gram20_left 0 0 3 9 (165712614131302) false = box11107_14_gram21_left := by decide +kernel

private def box11107_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram20_left 0 0 3 9 (165712614131302) true).map Grid.toRows)
private def box11107_14_gram21_right : Option (Grid 12) := box11107_14_gram21_rightRows.map Grid.ofRows
private theorem box11107_14_gram21_right_eq : splitChild? row11107Orientation.signs box11107_14_gram20_left 0 0 3 9 (165712614131302) true = box11107_14_gram21_right := by decide +kernel

private def box11107_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram21_left.bind (run row11107Orientation.signs 3 0xb387b8979783))).map Grid.toRows)
private def box11107_14_gram22_run0 : Option (Grid 12) := box11107_14_gram22_run0Rows.map Grid.ofRows
private theorem box11107_14_gram22_run0_eq : (box11107_14_gram21_left.bind (run row11107Orientation.signs 3 0xb387b8979783)) = box11107_14_gram22_run0 := by decide +kernel

private theorem box11107_14_gram22_run : box11107_14_gram21_left.bind (run row11107Orientation.signs 3 0xb387b8979783) = box11107_14_gram22_run0 :=
  box11107_14_gram22_run0_eq

private def box11107_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram22_run0 0 0 1 9 (143719492372233) false).map Grid.toRows)
private def box11107_14_gram22_left : Option (Grid 12) := box11107_14_gram22_leftRows.map Grid.ofRows
private theorem box11107_14_gram22_left_eq : splitChild? row11107Orientation.signs box11107_14_gram22_run0 0 0 1 9 (143719492372233) false = box11107_14_gram22_left := by decide +kernel

private def box11107_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram22_run0 0 0 1 9 (143719492372233) true).map Grid.toRows)
private def box11107_14_gram22_right : Option (Grid 12) := box11107_14_gram22_rightRows.map Grid.ofRows
private theorem box11107_14_gram22_right_eq : splitChild? row11107Orientation.signs box11107_14_gram22_run0 0 0 1 9 (143719492372233) true = box11107_14_gram22_right := by decide +kernel

private def box11107_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram22_left.bind (run row11107Orientation.signs 2 0xa791a194))).map Grid.toRows)
private def box11107_14_gram23_run0 : Option (Grid 12) := box11107_14_gram23_run0Rows.map Grid.ofRows
private theorem box11107_14_gram23_run0_eq : (box11107_14_gram22_left.bind (run row11107Orientation.signs 2 0xa791a194)) = box11107_14_gram23_run0 := by decide +kernel

private theorem box11107_14_gram23_run : box11107_14_gram22_left.bind (run row11107Orientation.signs 2 0xa791a194) = box11107_14_gram23_run0 :=
  box11107_14_gram23_run0_eq

private def box11107_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram23_run0 0 0 3 9 (143719492372233) false).map Grid.toRows)
private def box11107_14_gram23_left : Option (Grid 12) := box11107_14_gram23_leftRows.map Grid.ofRows
private theorem box11107_14_gram23_left_eq : splitChild? row11107Orientation.signs box11107_14_gram23_run0 0 0 3 9 (143719492372233) false = box11107_14_gram23_left := by decide +kernel

private def box11107_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram23_run0 0 0 3 9 (143719492372233) true).map Grid.toRows)
private def box11107_14_gram23_right : Option (Grid 12) := box11107_14_gram23_rightRows.map Grid.ofRows
private theorem box11107_14_gram23_right_eq : splitChild? row11107Orientation.signs box11107_14_gram23_run0 0 0 3 9 (143719492372233) true = box11107_14_gram23_right := by decide +kernel

private def box11107_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram23_left.bind (run row11107Orientation.signs 2 0xa9b79783))).map Grid.toRows)
private def box11107_14_gram24_run0 : Option (Grid 12) := box11107_14_gram24_run0Rows.map Grid.ofRows
private theorem box11107_14_gram24_run0_eq : (box11107_14_gram23_left.bind (run row11107Orientation.signs 2 0xa9b79783)) = box11107_14_gram24_run0 := by decide +kernel

private theorem box11107_14_gram24_run : box11107_14_gram23_left.bind (run row11107Orientation.signs 2 0xa9b79783) = box11107_14_gram24_run0 :=
  box11107_14_gram24_run0_eq

def box11107_14_gram24 : Tree 12 := .close 2 0xa9b79783
private theorem box11107_14_gram24_checked : box11107_14_gram24.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram24_run (by decide +kernel)

private def box11107_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram23_right.bind (run row11107Orientation.signs 6 0x974174baa7b9b4a9a9b79783))).map Grid.toRows)
private def box11107_14_gram25_run0 : Option (Grid 12) := box11107_14_gram25_run0Rows.map Grid.ofRows
private theorem box11107_14_gram25_run0_eq : (box11107_14_gram23_right.bind (run row11107Orientation.signs 6 0x974174baa7b9b4a9a9b79783)) = box11107_14_gram25_run0 := by decide +kernel

private theorem box11107_14_gram25_run : box11107_14_gram23_right.bind (run row11107Orientation.signs 6 0x974174baa7b9b4a9a9b79783) = box11107_14_gram25_run0 :=
  box11107_14_gram25_run0_eq

def box11107_14_gram25 : Tree 12 := .close 6 0x974174baa7b9b4a9a9b79783
private theorem box11107_14_gram25_checked : box11107_14_gram25.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram25_run (by decide +kernel)

def box11107_14_gram23 : Tree 12 := .split 2 0xa791a194 3 9 (143719492372233) box11107_14_gram24 box11107_14_gram25
private theorem box11107_14_gram23_checked : box11107_14_gram23.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram23_run box11107_14_gram23_left_eq box11107_14_gram23_right_eq box11107_14_gram24_checked box11107_14_gram25_checked

private def box11107_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram22_right.bind (run row11107Orientation.signs 3 0xb1966194a791))).map Grid.toRows)
private def box11107_14_gram26_run0 : Option (Grid 12) := box11107_14_gram26_run0Rows.map Grid.ofRows
private theorem box11107_14_gram26_run0_eq : (box11107_14_gram22_right.bind (run row11107Orientation.signs 3 0xb1966194a791)) = box11107_14_gram26_run0 := by decide +kernel

private theorem box11107_14_gram26_run : box11107_14_gram22_right.bind (run row11107Orientation.signs 3 0xb1966194a791) = box11107_14_gram26_run0 :=
  box11107_14_gram26_run0_eq

private def box11107_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram26_run0 0 0 3 9 (143719492372233) false).map Grid.toRows)
private def box11107_14_gram26_left : Option (Grid 12) := box11107_14_gram26_leftRows.map Grid.ofRows
private theorem box11107_14_gram26_left_eq : splitChild? row11107Orientation.signs box11107_14_gram26_run0 0 0 3 9 (143719492372233) false = box11107_14_gram26_left := by decide +kernel

private def box11107_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram26_run0 0 0 3 9 (143719492372233) true).map Grid.toRows)
private def box11107_14_gram26_right : Option (Grid 12) := box11107_14_gram26_rightRows.map Grid.ofRows
private theorem box11107_14_gram26_right_eq : splitChild? row11107Orientation.signs box11107_14_gram26_run0 0 0 3 9 (143719492372233) true = box11107_14_gram26_right := by decide +kernel

private def box11107_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram26_left.bind (run row11107Orientation.signs 5 0x31b7b397b19771939783))).map Grid.toRows)
private def box11107_14_gram27_run0 : Option (Grid 12) := box11107_14_gram27_run0Rows.map Grid.ofRows
private theorem box11107_14_gram27_run0_eq : (box11107_14_gram26_left.bind (run row11107Orientation.signs 5 0x31b7b397b19771939783)) = box11107_14_gram27_run0 := by decide +kernel

private theorem box11107_14_gram27_run : box11107_14_gram26_left.bind (run row11107Orientation.signs 5 0x31b7b397b19771939783) = box11107_14_gram27_run0 :=
  box11107_14_gram27_run0_eq

def box11107_14_gram27 : Tree 12 := .close 5 0x31b7b397b19771939783
private theorem box11107_14_gram27_checked : box11107_14_gram27.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram27_run (by decide +kernel)

private def box11107_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram26_right.bind (run row11107Orientation.signs 13 0x71a4a194719397a1a7917491a97174baa7b97193978374834391))).map Grid.toRows)
private def box11107_14_gram28_run0 : Option (Grid 12) := box11107_14_gram28_run0Rows.map Grid.ofRows
private theorem box11107_14_gram28_run0_eq : (box11107_14_gram26_right.bind (run row11107Orientation.signs 13 0x71a4a194719397a1a7917491a97174baa7b97193978374834391)) = box11107_14_gram28_run0 := by decide +kernel

private theorem box11107_14_gram28_run : box11107_14_gram26_right.bind (run row11107Orientation.signs 13 0x71a4a194719397a1a7917491a97174baa7b97193978374834391) = box11107_14_gram28_run0 :=
  box11107_14_gram28_run0_eq

def box11107_14_gram28 : Tree 12 := .close 13 0x71a4a194719397a1a7917491a97174baa7b97193978374834391
private theorem box11107_14_gram28_checked : box11107_14_gram28.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram28_run (by decide +kernel)

def box11107_14_gram26 : Tree 12 := .split 3 0xb1966194a791 3 9 (143719492372233) box11107_14_gram27 box11107_14_gram28
private theorem box11107_14_gram26_checked : box11107_14_gram26.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram26_run box11107_14_gram26_left_eq box11107_14_gram26_right_eq box11107_14_gram27_checked box11107_14_gram28_checked

def box11107_14_gram22 : Tree 12 := .split 3 0xb387b8979783 1 9 (143719492372233) box11107_14_gram23 box11107_14_gram26
private theorem box11107_14_gram22_checked : box11107_14_gram22.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram22_run box11107_14_gram22_left_eq box11107_14_gram22_right_eq box11107_14_gram23_checked box11107_14_gram26_checked

private theorem box11107_14_gram29_run : box11107_14_gram21_right.bind (run row11107Orientation.signs 0 0x0) = box11107_14_gram21_right :=
  run_from_zero row11107Orientation.signs 0 box11107_14_gram21_right

private def box11107_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram21_right 0 0 1 9 (143719492372233) false).map Grid.toRows)
private def box11107_14_gram29_left : Option (Grid 12) := box11107_14_gram29_leftRows.map Grid.ofRows
private theorem box11107_14_gram29_left_eq : splitChild? row11107Orientation.signs box11107_14_gram21_right 0 0 1 9 (143719492372233) false = box11107_14_gram29_left := by decide +kernel

private def box11107_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram21_right 0 0 1 9 (143719492372233) true).map Grid.toRows)
private def box11107_14_gram29_right : Option (Grid 12) := box11107_14_gram29_rightRows.map Grid.ofRows
private theorem box11107_14_gram29_right_eq : splitChild? row11107Orientation.signs box11107_14_gram21_right 0 0 1 9 (143719492372233) true = box11107_14_gram29_right := by decide +kernel

private def box11107_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram29_left.bind (run row11107Orientation.signs 32 0x21634031632121303210639421636321213043103210639421634031632121304310321063942163403163212130431032106394216340316321213043106394216340313240632043106394609490414031431032104031619443919031))).map Grid.toRows)
private def box11107_14_gram30_run0 : Option (Grid 12) := box11107_14_gram30_run0Rows.map Grid.ofRows
private theorem box11107_14_gram30_run0_eq : (box11107_14_gram29_left.bind (run row11107Orientation.signs 32 0x21634031632121303210639421636321213043103210639421634031632121304310321063942163403163212130431032106394216340316321213043106394216340313240632043106394609490414031431032104031619443919031)) = box11107_14_gram30_run0 := by decide +kernel

private def box11107_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram30_run0.bind (run row11107Orientation.signs 15 0x216340316321213032106394216363212130431032106394216340316321))).map Grid.toRows)
private def box11107_14_gram30_run32 : Option (Grid 12) := box11107_14_gram30_run32Rows.map Grid.ofRows
private theorem box11107_14_gram30_run32_eq : (box11107_14_gram30_run0.bind (run row11107Orientation.signs 15 0x216340316321213032106394216363212130431032106394216340316321)) = box11107_14_gram30_run32 := by decide +kernel

private theorem box11107_14_gram30_run : box11107_14_gram29_left.bind (run row11107Orientation.signs 47 0x21634031632121303210639421636321213043103210639421634031632121304310321063942163403163212130431032106394216340316321213043106394216340313240632043106394609490414031431032104031619443919031) = box11107_14_gram30_run32 :=
  run_from_eq row11107Orientation.signs 32 15 0x21634031632121303210639421636321213043103210639421634031632121304310321063942163403163212130431032106394216340316321213043106394216340313240632043106394609490414031431032104031619443919031 box11107_14_gram30_run0_eq (box11107_14_gram30_run32_eq)

private def box11107_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram30_run32 0 0 3 9 (181374149167953) false).map Grid.toRows)
private def box11107_14_gram30_left : Option (Grid 12) := box11107_14_gram30_leftRows.map Grid.ofRows
private theorem box11107_14_gram30_left_eq : splitChild? row11107Orientation.signs box11107_14_gram30_run32 0 0 3 9 (181374149167953) false = box11107_14_gram30_left := by decide +kernel

private def box11107_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram30_run32 0 0 3 9 (181374149167953) true).map Grid.toRows)
private def box11107_14_gram30_right : Option (Grid 12) := box11107_14_gram30_rightRows.map Grid.ofRows
private theorem box11107_14_gram30_right_eq : splitChild? row11107Orientation.signs box11107_14_gram30_run32 0 0 3 9 (181374149167953) true = box11107_14_gram30_right := by decide +kernel

private def box11107_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram30_left.bind (run row11107Orientation.signs 3 0xa971a7b99783))).map Grid.toRows)
private def box11107_14_gram31_run0 : Option (Grid 12) := box11107_14_gram31_run0Rows.map Grid.ofRows
private theorem box11107_14_gram31_run0_eq : (box11107_14_gram30_left.bind (run row11107Orientation.signs 3 0xa971a7b99783)) = box11107_14_gram31_run0 := by decide +kernel

private theorem box11107_14_gram31_run : box11107_14_gram30_left.bind (run row11107Orientation.signs 3 0xa971a7b99783) = box11107_14_gram31_run0 :=
  box11107_14_gram31_run0_eq

def box11107_14_gram31 : Tree 12 := .close 3 0xa971a7b99783
private theorem box11107_14_gram31_checked : box11107_14_gram31.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram31_run (by decide +kernel)

private def box11107_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram30_right.bind (run row11107Orientation.signs 25 0x90639341904160314031431063b7b39676836032869140316321213032106394819321636391439193416321213043103210))).map Grid.toRows)
private def box11107_14_gram32_run0 : Option (Grid 12) := box11107_14_gram32_run0Rows.map Grid.ofRows
private theorem box11107_14_gram32_run0_eq : (box11107_14_gram30_right.bind (run row11107Orientation.signs 25 0x90639341904160314031431063b7b39676836032869140316321213032106394819321636391439193416321213043103210)) = box11107_14_gram32_run0 := by decide +kernel

private theorem box11107_14_gram32_run : box11107_14_gram30_right.bind (run row11107Orientation.signs 25 0x90639341904160314031431063b7b39676836032869140316321213032106394819321636391439193416321213043103210) = box11107_14_gram32_run0 :=
  box11107_14_gram32_run0_eq

def box11107_14_gram32 : Tree 12 := .close 25 0x90639341904160314031431063b7b39676836032869140316321213032106394819321636391439193416321213043103210
private theorem box11107_14_gram32_checked : box11107_14_gram32.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram32_run (by decide +kernel)

def box11107_14_gram30 : Tree 12 := .split 47 0x21634031632121303210639421636321213043103210639421634031632121304310321063942163403163212130431032106394216340316321213043106394216340313240632043106394609490414031431032104031619443919031 3 9 (181374149167953) box11107_14_gram31 box11107_14_gram32
private theorem box11107_14_gram30_checked : box11107_14_gram30.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram30_run box11107_14_gram30_left_eq box11107_14_gram30_right_eq box11107_14_gram31_checked box11107_14_gram32_checked

private def box11107_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram29_right.bind (run row11107Orientation.signs 3 0x3210b1966194))).map Grid.toRows)
private def box11107_14_gram33_run0 : Option (Grid 12) := box11107_14_gram33_run0Rows.map Grid.ofRows
private theorem box11107_14_gram33_run0_eq : (box11107_14_gram29_right.bind (run row11107Orientation.signs 3 0x3210b1966194)) = box11107_14_gram33_run0 := by decide +kernel

private theorem box11107_14_gram33_run : box11107_14_gram29_right.bind (run row11107Orientation.signs 3 0x3210b1966194) = box11107_14_gram33_run0 :=
  box11107_14_gram33_run0_eq

private def box11107_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram33_run0 0 0 3 9 (187705735890370) false).map Grid.toRows)
private def box11107_14_gram33_left : Option (Grid 12) := box11107_14_gram33_leftRows.map Grid.ofRows
private theorem box11107_14_gram33_left_eq : splitChild? row11107Orientation.signs box11107_14_gram33_run0 0 0 3 9 (187705735890370) false = box11107_14_gram33_left := by decide +kernel

private def box11107_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram33_run0 0 0 3 9 (187705735890370) true).map Grid.toRows)
private def box11107_14_gram33_right : Option (Grid 12) := box11107_14_gram33_rightRows.map Grid.ofRows
private theorem box11107_14_gram33_right_eq : splitChild? row11107Orientation.signs box11107_14_gram33_run0 0 0 3 9 (187705735890370) true = box11107_14_gram33_right := by decide +kernel

private def box11107_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram33_left.bind (run row11107Orientation.signs 1 0x9783))).map Grid.toRows)
private def box11107_14_gram34_run0 : Option (Grid 12) := box11107_14_gram34_run0Rows.map Grid.ofRows
private theorem box11107_14_gram34_run0_eq : (box11107_14_gram33_left.bind (run row11107Orientation.signs 1 0x9783)) = box11107_14_gram34_run0 := by decide +kernel

private theorem box11107_14_gram34_run : box11107_14_gram33_left.bind (run row11107Orientation.signs 1 0x9783) = box11107_14_gram34_run0 :=
  box11107_14_gram34_run0_eq

private def box11107_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram34_run0 0 0 1 9 (154716053251767) false).map Grid.toRows)
private def box11107_14_gram34_left : Option (Grid 12) := box11107_14_gram34_leftRows.map Grid.ofRows
private theorem box11107_14_gram34_left_eq : splitChild? row11107Orientation.signs box11107_14_gram34_run0 0 0 1 9 (154716053251767) false = box11107_14_gram34_left := by decide +kernel

private def box11107_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram34_run0 0 0 1 9 (154716053251767) true).map Grid.toRows)
private def box11107_14_gram34_right : Option (Grid 12) := box11107_14_gram34_rightRows.map Grid.ofRows
private theorem box11107_14_gram34_right_eq : splitChild? row11107Orientation.signs box11107_14_gram34_run0 0 0 1 9 (154716053251767) true = box11107_14_gram34_right := by decide +kernel

private def box11107_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram34_left.bind (run row11107Orientation.signs 5 0x8490a197403143919031))).map Grid.toRows)
private def box11107_14_gram35_run0 : Option (Grid 12) := box11107_14_gram35_run0Rows.map Grid.ofRows
private theorem box11107_14_gram35_run0_eq : (box11107_14_gram34_left.bind (run row11107Orientation.signs 5 0x8490a197403143919031)) = box11107_14_gram35_run0 := by decide +kernel

private theorem box11107_14_gram35_run : box11107_14_gram34_left.bind (run row11107Orientation.signs 5 0x8490a197403143919031) = box11107_14_gram35_run0 :=
  box11107_14_gram35_run0_eq

private def box11107_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram35_run0 0 0 3 9 (176709175010836) false).map Grid.toRows)
private def box11107_14_gram35_left : Option (Grid 12) := box11107_14_gram35_leftRows.map Grid.ofRows
private theorem box11107_14_gram35_left_eq : splitChild? row11107Orientation.signs box11107_14_gram35_run0 0 0 3 9 (176709175010836) false = box11107_14_gram35_left := by decide +kernel

private def box11107_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram35_run0 0 0 3 9 (176709175010836) true).map Grid.toRows)
private def box11107_14_gram35_right : Option (Grid 12) := box11107_14_gram35_rightRows.map Grid.ofRows
private theorem box11107_14_gram35_right_eq : splitChild? row11107Orientation.signs box11107_14_gram35_run0 0 0 3 9 (176709175010836) true = box11107_14_gram35_right := by decide +kernel

private def box11107_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram35_left.bind (run row11107Orientation.signs 7 0x74baa7b9b4a9a9b797837483a791))).map Grid.toRows)
private def box11107_14_gram36_run0 : Option (Grid 12) := box11107_14_gram36_run0Rows.map Grid.ofRows
private theorem box11107_14_gram36_run0_eq : (box11107_14_gram35_left.bind (run row11107Orientation.signs 7 0x74baa7b9b4a9a9b797837483a791)) = box11107_14_gram36_run0 := by decide +kernel

private theorem box11107_14_gram36_run : box11107_14_gram35_left.bind (run row11107Orientation.signs 7 0x74baa7b9b4a9a9b797837483a791) = box11107_14_gram36_run0 :=
  box11107_14_gram36_run0_eq

def box11107_14_gram36 : Tree 12 := .close 7 0x74baa7b9b4a9a9b797837483a791
private theorem box11107_14_gram36_checked : box11107_14_gram36.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram36_run (by decide +kernel)

private def box11107_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram35_right.bind (run row11107Orientation.signs 7 0x74baa7b9b4a9a9b797837483a791))).map Grid.toRows)
private def box11107_14_gram37_run0 : Option (Grid 12) := box11107_14_gram37_run0Rows.map Grid.ofRows
private theorem box11107_14_gram37_run0_eq : (box11107_14_gram35_right.bind (run row11107Orientation.signs 7 0x74baa7b9b4a9a9b797837483a791)) = box11107_14_gram37_run0 := by decide +kernel

private theorem box11107_14_gram37_run : box11107_14_gram35_right.bind (run row11107Orientation.signs 7 0x74baa7b9b4a9a9b797837483a791) = box11107_14_gram37_run0 :=
  box11107_14_gram37_run0_eq

def box11107_14_gram37 : Tree 12 := .close 7 0x74baa7b9b4a9a9b797837483a791
private theorem box11107_14_gram37_checked : box11107_14_gram37.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram37_run (by decide +kernel)

def box11107_14_gram35 : Tree 12 := .split 5 0x8490a197403143919031 3 9 (176709175010836) box11107_14_gram36 box11107_14_gram37
private theorem box11107_14_gram35_checked : box11107_14_gram35.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram35_run box11107_14_gram35_left_eq box11107_14_gram35_right_eq box11107_14_gram36_checked box11107_14_gram37_checked

private def box11107_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram34_right.bind (run row11107Orientation.signs 7 0xa9b7a791a1b7b197a197b1966194))).map Grid.toRows)
private def box11107_14_gram38_run0 : Option (Grid 12) := box11107_14_gram38_run0Rows.map Grid.ofRows
private theorem box11107_14_gram38_run0_eq : (box11107_14_gram34_right.bind (run row11107Orientation.signs 7 0xa9b7a791a1b7b197a197b1966194)) = box11107_14_gram38_run0 := by decide +kernel

private theorem box11107_14_gram38_run : box11107_14_gram34_right.bind (run row11107Orientation.signs 7 0xa9b7a791a1b7b197a197b1966194) = box11107_14_gram38_run0 :=
  box11107_14_gram38_run0_eq

def box11107_14_gram38 : Tree 12 := .close 7 0xa9b7a791a1b7b197a197b1966194
private theorem box11107_14_gram38_checked : box11107_14_gram38.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram38_run (by decide +kernel)

def box11107_14_gram34 : Tree 12 := .split 1 0x9783 1 9 (154716053251767) box11107_14_gram35 box11107_14_gram38
private theorem box11107_14_gram34_checked : box11107_14_gram34.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram34_run box11107_14_gram34_left_eq box11107_14_gram34_right_eq box11107_14_gram35_checked box11107_14_gram38_checked

private def box11107_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram33_right.bind (run row11107Orientation.signs 32 0x71b961b991b7b1977293b1632163b1329261632121303210b387b3967683b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b396b8732163632121303210b396216363212130321063942163632121303210216363213240213063204310639421634081603184909240324063204081904160314031849063204310609440818490403181939783639143919031))).map Grid.toRows)
private def box11107_14_gram39_run0 : Option (Grid 12) := box11107_14_gram39_run0Rows.map Grid.ofRows
private theorem box11107_14_gram39_run0_eq : (box11107_14_gram33_right.bind (run row11107Orientation.signs 32 0x71b961b991b7b1977293b1632163b1329261632121303210b387b3967683b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b396b8732163632121303210b396216363212130321063942163632121303210216363213240213063204310639421634081603184909240324063204081904160314031849063204310609440818490403181939783639143919031)) = box11107_14_gram39_run0 := by decide +kernel

private def box11107_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram39_run0.bind (run row11107Orientation.signs 32 0x71b961b991b7b1977293b1632163b1329261632121303210b387b3967683b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b396b8732163632121303210b3962163632121303210639421636321))).map Grid.toRows)
private def box11107_14_gram39_run32 : Option (Grid 12) := box11107_14_gram39_run32Rows.map Grid.ofRows
private theorem box11107_14_gram39_run32_eq : (box11107_14_gram39_run0.bind (run row11107Orientation.signs 32 0x71b961b991b7b1977293b1632163b1329261632121303210b387b3967683b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b396b8732163632121303210b3962163632121303210639421636321)) = box11107_14_gram39_run32 := by decide +kernel

private def box11107_14_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram39_run32.bind (run row11107Orientation.signs 13 0x71b961b991b7b1977293b1632163b1329261632121303210b387))).map Grid.toRows)
private def box11107_14_gram39_run64 : Option (Grid 12) := box11107_14_gram39_run64Rows.map Grid.ofRows
private theorem box11107_14_gram39_run64_eq : (box11107_14_gram39_run32.bind (run row11107Orientation.signs 13 0x71b961b991b7b1977293b1632163b1329261632121303210b387)) = box11107_14_gram39_run64 := by decide +kernel

private theorem box11107_14_gram39_run : box11107_14_gram33_right.bind (run row11107Orientation.signs 77 0x71b961b991b7b1977293b1632163b1329261632121303210b387b3967683b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b396b8732163632121303210b396216363212130321063942163632121303210216363213240213063204310639421634081603184909240324063204081904160314031849063204310609440818490403181939783639143919031) = box11107_14_gram39_run64 :=
  run_from_eq row11107Orientation.signs 32 45 0x71b961b991b7b1977293b1632163b1329261632121303210b387b3967683b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b396b8732163632121303210b396216363212130321063942163632121303210216363213240213063204310639421634081603184909240324063204081904160314031849063204310609440818490403181939783639143919031 box11107_14_gram39_run0_eq (run_from_eq row11107Orientation.signs 32 13 0x71b961b991b7b1977293b1632163b1329261632121303210b387b3967683b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b396b8732163632121303210b3962163632121303210639421636321 box11107_14_gram39_run32_eq (box11107_14_gram39_run64_eq))

private def box11107_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram39_run64 0 0 3 9 (198702296769904) false).map Grid.toRows)
private def box11107_14_gram39_left : Option (Grid 12) := box11107_14_gram39_leftRows.map Grid.ofRows
private theorem box11107_14_gram39_left_eq : splitChild? row11107Orientation.signs box11107_14_gram39_run64 0 0 3 9 (198702296769904) false = box11107_14_gram39_left := by decide +kernel

private def box11107_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram39_run64 0 0 3 9 (198702296769904) true).map Grid.toRows)
private def box11107_14_gram39_right : Option (Grid 12) := box11107_14_gram39_rightRows.map Grid.ofRows
private theorem box11107_14_gram39_right_eq : splitChild? row11107Orientation.signs box11107_14_gram39_run64 0 0 3 9 (198702296769904) true = box11107_14_gram39_right := by decide +kernel

private def box11107_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram39_left.bind (run row11107Orientation.signs 7 0xb271b26172617631723121303210))).map Grid.toRows)
private def box11107_14_gram40_run0 : Option (Grid 12) := box11107_14_gram40_run0Rows.map Grid.ofRows
private theorem box11107_14_gram40_run0_eq : (box11107_14_gram39_left.bind (run row11107Orientation.signs 7 0xb271b26172617631723121303210)) = box11107_14_gram40_run0 := by decide +kernel

private theorem box11107_14_gram40_run : box11107_14_gram39_left.bind (run row11107Orientation.signs 7 0xb271b26172617631723121303210) = box11107_14_gram40_run0 :=
  box11107_14_gram40_run0_eq

def box11107_14_gram40 : Tree 12 := .close 7 0xb271b26172617631723121303210
private theorem box11107_14_gram40_checked : box11107_14_gram40.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram40_run (by decide +kernel)

private def box11107_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram39_right.bind (run row11107Orientation.signs 7 0xb271b26172617631723121303210))).map Grid.toRows)
private def box11107_14_gram41_run0 : Option (Grid 12) := box11107_14_gram41_run0Rows.map Grid.ofRows
private theorem box11107_14_gram41_run0_eq : (box11107_14_gram39_right.bind (run row11107Orientation.signs 7 0xb271b26172617631723121303210)) = box11107_14_gram41_run0 := by decide +kernel

private theorem box11107_14_gram41_run : box11107_14_gram39_right.bind (run row11107Orientation.signs 7 0xb271b26172617631723121303210) = box11107_14_gram41_run0 :=
  box11107_14_gram41_run0_eq

def box11107_14_gram41 : Tree 12 := .close 7 0xb271b26172617631723121303210
private theorem box11107_14_gram41_checked : box11107_14_gram41.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram41_run (by decide +kernel)

def box11107_14_gram39 : Tree 12 := .split 77 0x71b961b991b7b1977293b1632163b1329261632121303210b387b3967683b873b2632163632121303210b1a9b387b396b8732163a142632121303210b387b396b8732163632121303210b396216363212130321063942163632121303210216363213240213063204310639421634081603184909240324063204081904160314031849063204310609440818490403181939783639143919031 3 9 (198702296769904) box11107_14_gram40 box11107_14_gram41
private theorem box11107_14_gram39_checked : box11107_14_gram39.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram39_run box11107_14_gram39_left_eq box11107_14_gram39_right_eq box11107_14_gram40_checked box11107_14_gram41_checked

def box11107_14_gram33 : Tree 12 := .split 3 0x3210b1966194 3 9 (187705735890370) box11107_14_gram34 box11107_14_gram39
private theorem box11107_14_gram33_checked : box11107_14_gram33.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram33_run box11107_14_gram33_left_eq box11107_14_gram33_right_eq box11107_14_gram34_checked box11107_14_gram39_checked

def box11107_14_gram29 : Tree 12 := .split 0 0x0 1 9 (143719492372233) box11107_14_gram30 box11107_14_gram33
private theorem box11107_14_gram29_checked : box11107_14_gram29.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram29_run box11107_14_gram29_left_eq box11107_14_gram29_right_eq box11107_14_gram30_checked box11107_14_gram33_checked

def box11107_14_gram21 : Tree 12 := .split 0 0x0 3 9 (165712614131302) box11107_14_gram22 box11107_14_gram29
private theorem box11107_14_gram21_checked : box11107_14_gram21.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram21_run box11107_14_gram21_left_eq box11107_14_gram21_right_eq box11107_14_gram22_checked box11107_14_gram29_checked

private theorem box11107_14_gram42_run : box11107_14_gram20_right.bind (run row11107Orientation.signs 0 0x0) = box11107_14_gram20_right :=
  run_from_zero row11107Orientation.signs 0 box11107_14_gram20_right

private def box11107_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram20_right 0 0 3 9 (165712614131302) false).map Grid.toRows)
private def box11107_14_gram42_left : Option (Grid 12) := box11107_14_gram42_leftRows.map Grid.ofRows
private theorem box11107_14_gram42_left_eq : splitChild? row11107Orientation.signs box11107_14_gram20_right 0 0 3 9 (165712614131302) false = box11107_14_gram42_left := by decide +kernel

private def box11107_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram20_right 0 0 3 9 (165712614131302) true).map Grid.toRows)
private def box11107_14_gram42_right : Option (Grid 12) := box11107_14_gram42_rightRows.map Grid.ofRows
private theorem box11107_14_gram42_right_eq : splitChild? row11107Orientation.signs box11107_14_gram20_right 0 0 3 9 (165712614131302) true = box11107_14_gram42_right := by decide +kernel

private def box11107_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram42_left.bind (run row11107Orientation.signs 2 0xb387b897))).map Grid.toRows)
private def box11107_14_gram43_run0 : Option (Grid 12) := box11107_14_gram43_run0Rows.map Grid.ofRows
private theorem box11107_14_gram43_run0_eq : (box11107_14_gram42_left.bind (run row11107Orientation.signs 2 0xb387b897)) = box11107_14_gram43_run0 := by decide +kernel

private theorem box11107_14_gram43_run : box11107_14_gram42_left.bind (run row11107Orientation.signs 2 0xb387b897) = box11107_14_gram43_run0 :=
  box11107_14_gram43_run0_eq

private def box11107_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram43_run0 0 0 1 9 (187705735890370) false).map Grid.toRows)
private def box11107_14_gram43_left : Option (Grid 12) := box11107_14_gram43_leftRows.map Grid.ofRows
private theorem box11107_14_gram43_left_eq : splitChild? row11107Orientation.signs box11107_14_gram43_run0 0 0 1 9 (187705735890370) false = box11107_14_gram43_left := by decide +kernel

private def box11107_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram43_run0 0 0 1 9 (187705735890370) true).map Grid.toRows)
private def box11107_14_gram43_right : Option (Grid 12) := box11107_14_gram43_rightRows.map Grid.ofRows
private theorem box11107_14_gram43_right_eq : splitChild? row11107Orientation.signs box11107_14_gram43_run0 0 0 1 9 (187705735890370) true = box11107_14_gram43_right := by decide +kernel

private def box11107_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram43_left.bind (run row11107Orientation.signs 2 0xb1966194))).map Grid.toRows)
private def box11107_14_gram44_run0 : Option (Grid 12) := box11107_14_gram44_run0Rows.map Grid.ofRows
private theorem box11107_14_gram44_run0_eq : (box11107_14_gram43_left.bind (run row11107Orientation.signs 2 0xb1966194)) = box11107_14_gram44_run0 := by decide +kernel

private theorem box11107_14_gram44_run : box11107_14_gram43_left.bind (run row11107Orientation.signs 2 0xb1966194) = box11107_14_gram44_run0 :=
  box11107_14_gram44_run0_eq

private def box11107_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram44_run0 0 0 3 9 (143719492372233) false).map Grid.toRows)
private def box11107_14_gram44_left : Option (Grid 12) := box11107_14_gram44_leftRows.map Grid.ofRows
private theorem box11107_14_gram44_left_eq : splitChild? row11107Orientation.signs box11107_14_gram44_run0 0 0 3 9 (143719492372233) false = box11107_14_gram44_left := by decide +kernel

private def box11107_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram44_run0 0 0 3 9 (143719492372233) true).map Grid.toRows)
private def box11107_14_gram44_right : Option (Grid 12) := box11107_14_gram44_rightRows.map Grid.ofRows
private theorem box11107_14_gram44_right_eq : splitChild? row11107Orientation.signs box11107_14_gram44_run0 0 0 3 9 (143719492372233) true = box11107_14_gram44_right := by decide +kernel

private def box11107_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram44_left.bind (run row11107Orientation.signs 5 0x31b7b397b19771939783))).map Grid.toRows)
private def box11107_14_gram45_run0 : Option (Grid 12) := box11107_14_gram45_run0Rows.map Grid.ofRows
private theorem box11107_14_gram45_run0_eq : (box11107_14_gram44_left.bind (run row11107Orientation.signs 5 0x31b7b397b19771939783)) = box11107_14_gram45_run0 := by decide +kernel

private theorem box11107_14_gram45_run : box11107_14_gram44_left.bind (run row11107Orientation.signs 5 0x31b7b397b19771939783) = box11107_14_gram45_run0 :=
  box11107_14_gram45_run0_eq

def box11107_14_gram45 : Tree 12 := .close 5 0x31b7b397b19771939783
private theorem box11107_14_gram45_checked : box11107_14_gram45.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram45_run (by decide +kernel)

private def box11107_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram44_right.bind (run row11107Orientation.signs 9 0x703171b9b1a9a197a971a7b9709397839031))).map Grid.toRows)
private def box11107_14_gram46_run0 : Option (Grid 12) := box11107_14_gram46_run0Rows.map Grid.ofRows
private theorem box11107_14_gram46_run0_eq : (box11107_14_gram44_right.bind (run row11107Orientation.signs 9 0x703171b9b1a9a197a971a7b9709397839031)) = box11107_14_gram46_run0 := by decide +kernel

private theorem box11107_14_gram46_run : box11107_14_gram44_right.bind (run row11107Orientation.signs 9 0x703171b9b1a9a197a971a7b9709397839031) = box11107_14_gram46_run0 :=
  box11107_14_gram46_run0_eq

def box11107_14_gram46 : Tree 12 := .close 9 0x703171b9b1a9a197a971a7b9709397839031
private theorem box11107_14_gram46_checked : box11107_14_gram46.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram46_run (by decide +kernel)

def box11107_14_gram44 : Tree 12 := .split 2 0xb1966194 3 9 (143719492372233) box11107_14_gram45 box11107_14_gram46
private theorem box11107_14_gram44_checked : box11107_14_gram44.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram44_run box11107_14_gram44_left_eq box11107_14_gram44_right_eq box11107_14_gram45_checked box11107_14_gram46_checked

private def box11107_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram43_right.bind (run row11107Orientation.signs 1 0xb196))).map Grid.toRows)
private def box11107_14_gram47_run0 : Option (Grid 12) := box11107_14_gram47_run0Rows.map Grid.ofRows
private theorem box11107_14_gram47_run0_eq : (box11107_14_gram43_right.bind (run row11107Orientation.signs 1 0xb196)) = box11107_14_gram47_run0 := by decide +kernel

private theorem box11107_14_gram47_run : box11107_14_gram43_right.bind (run row11107Orientation.signs 1 0xb196) = box11107_14_gram47_run0 :=
  box11107_14_gram47_run0_eq

private def box11107_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram47_run0 0 0 3 9 (143719492372233) false).map Grid.toRows)
private def box11107_14_gram47_left : Option (Grid 12) := box11107_14_gram47_leftRows.map Grid.ofRows
private theorem box11107_14_gram47_left_eq : splitChild? row11107Orientation.signs box11107_14_gram47_run0 0 0 3 9 (143719492372233) false = box11107_14_gram47_left := by decide +kernel

private def box11107_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram47_run0 0 0 3 9 (143719492372233) true).map Grid.toRows)
private def box11107_14_gram47_right : Option (Grid 12) := box11107_14_gram47_rightRows.map Grid.ofRows
private theorem box11107_14_gram47_right_eq : splitChild? row11107Orientation.signs box11107_14_gram47_run0 0 0 3 9 (143719492372233) true = box11107_14_gram47_right := by decide +kernel

private def box11107_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram47_left.bind (run row11107Orientation.signs 6 0xb183b873b173b39781939783))).map Grid.toRows)
private def box11107_14_gram48_run0 : Option (Grid 12) := box11107_14_gram48_run0Rows.map Grid.ofRows
private theorem box11107_14_gram48_run0_eq : (box11107_14_gram47_left.bind (run row11107Orientation.signs 6 0xb183b873b173b39781939783)) = box11107_14_gram48_run0 := by decide +kernel

private theorem box11107_14_gram48_run : box11107_14_gram47_left.bind (run row11107Orientation.signs 6 0xb183b873b173b39781939783) = box11107_14_gram48_run0 :=
  box11107_14_gram48_run0_eq

def box11107_14_gram48 : Tree 12 := .close 6 0xb183b873b173b39781939783
private theorem box11107_14_gram48_checked : box11107_14_gram48.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram48_run (by decide +kernel)

private def box11107_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram47_right.bind (run row11107Orientation.signs 8 0x71baa1b9b197a1977183a7b981939783))).map Grid.toRows)
private def box11107_14_gram49_run0 : Option (Grid 12) := box11107_14_gram49_run0Rows.map Grid.ofRows
private theorem box11107_14_gram49_run0_eq : (box11107_14_gram47_right.bind (run row11107Orientation.signs 8 0x71baa1b9b197a1977183a7b981939783)) = box11107_14_gram49_run0 := by decide +kernel

private theorem box11107_14_gram49_run : box11107_14_gram47_right.bind (run row11107Orientation.signs 8 0x71baa1b9b197a1977183a7b981939783) = box11107_14_gram49_run0 :=
  box11107_14_gram49_run0_eq

def box11107_14_gram49 : Tree 12 := .close 8 0x71baa1b9b197a1977183a7b981939783
private theorem box11107_14_gram49_checked : box11107_14_gram49.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram49_run (by decide +kernel)

def box11107_14_gram47 : Tree 12 := .split 1 0xb196 3 9 (143719492372233) box11107_14_gram48 box11107_14_gram49
private theorem box11107_14_gram47_checked : box11107_14_gram47.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram47_run box11107_14_gram47_left_eq box11107_14_gram47_right_eq box11107_14_gram48_checked box11107_14_gram49_checked

def box11107_14_gram43 : Tree 12 := .split 2 0xb387b897 1 9 (187705735890370) box11107_14_gram44 box11107_14_gram47
private theorem box11107_14_gram43_checked : box11107_14_gram43.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram43_run box11107_14_gram43_left_eq box11107_14_gram43_right_eq box11107_14_gram44_checked box11107_14_gram47_checked

private theorem box11107_14_gram50_run : box11107_14_gram42_right.bind (run row11107Orientation.signs 0 0x0) = box11107_14_gram42_right :=
  run_from_zero row11107Orientation.signs 0 box11107_14_gram42_right

private def box11107_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram42_right 0 0 1 9 (187705735890370) false).map Grid.toRows)
private def box11107_14_gram50_left : Option (Grid 12) := box11107_14_gram50_leftRows.map Grid.ofRows
private theorem box11107_14_gram50_left_eq : splitChild? row11107Orientation.signs box11107_14_gram42_right 0 0 1 9 (187705735890370) false = box11107_14_gram50_left := by decide +kernel

private def box11107_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram42_right 0 0 1 9 (187705735890370) true).map Grid.toRows)
private def box11107_14_gram50_right : Option (Grid 12) := box11107_14_gram50_rightRows.map Grid.ofRows
private theorem box11107_14_gram50_right_eq : splitChild? row11107Orientation.signs box11107_14_gram42_right 0 0 1 9 (187705735890370) true = box11107_14_gram50_right := by decide +kernel

private theorem box11107_14_gram51_run : box11107_14_gram50_left.bind (run row11107Orientation.signs 0 0x0) = box11107_14_gram50_left :=
  run_from_zero row11107Orientation.signs 0 box11107_14_gram50_left

private def box11107_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram50_left 0 0 3 9 (187705735890370) false).map Grid.toRows)
private def box11107_14_gram51_left : Option (Grid 12) := box11107_14_gram51_leftRows.map Grid.ofRows
private theorem box11107_14_gram51_left_eq : splitChild? row11107Orientation.signs box11107_14_gram50_left 0 0 3 9 (187705735890370) false = box11107_14_gram51_left := by decide +kernel

private def box11107_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram50_left 0 0 3 9 (187705735890370) true).map Grid.toRows)
private def box11107_14_gram51_right : Option (Grid 12) := box11107_14_gram51_rightRows.map Grid.ofRows
private theorem box11107_14_gram51_right_eq : splitChild? row11107Orientation.signs box11107_14_gram50_left 0 0 3 9 (187705735890370) true = box11107_14_gram51_right := by decide +kernel

private def box11107_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram51_left.bind (run row11107Orientation.signs 1 0x9783))).map Grid.toRows)
private def box11107_14_gram52_run0 : Option (Grid 12) := box11107_14_gram52_run0Rows.map Grid.ofRows
private theorem box11107_14_gram52_run0_eq : (box11107_14_gram51_left.bind (run row11107Orientation.signs 1 0x9783)) = box11107_14_gram52_run0 := by decide +kernel

private theorem box11107_14_gram52_run : box11107_14_gram51_left.bind (run row11107Orientation.signs 1 0x9783) = box11107_14_gram52_run0 :=
  box11107_14_gram52_run0_eq

private def box11107_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram52_run0 0 0 1 9 (176709175010836) false).map Grid.toRows)
private def box11107_14_gram52_left : Option (Grid 12) := box11107_14_gram52_leftRows.map Grid.ofRows
private theorem box11107_14_gram52_left_eq : splitChild? row11107Orientation.signs box11107_14_gram52_run0 0 0 1 9 (176709175010836) false = box11107_14_gram52_left := by decide +kernel

private def box11107_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram52_run0 0 0 1 9 (176709175010836) true).map Grid.toRows)
private def box11107_14_gram52_right : Option (Grid 12) := box11107_14_gram52_rightRows.map Grid.ofRows
private theorem box11107_14_gram52_right_eq : splitChild? row11107Orientation.signs box11107_14_gram52_run0 0 0 1 9 (176709175010836) true = box11107_14_gram52_right := by decide +kernel

private def box11107_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram52_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194))).map Grid.toRows)
private def box11107_14_gram53_run0 : Option (Grid 12) := box11107_14_gram53_run0Rows.map Grid.ofRows
private theorem box11107_14_gram53_run0_eq : (box11107_14_gram52_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194)) = box11107_14_gram53_run0 := by decide +kernel

private theorem box11107_14_gram53_run : box11107_14_gram52_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194) = box11107_14_gram53_run0 :=
  box11107_14_gram53_run0_eq

def box11107_14_gram53 : Tree 12 := .close 6 0xa9b7a791a1b9b197b1966194
private theorem box11107_14_gram53_checked : box11107_14_gram53.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram53_run (by decide +kernel)

private def box11107_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram52_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194))).map Grid.toRows)
private def box11107_14_gram54_run0 : Option (Grid 12) := box11107_14_gram54_run0Rows.map Grid.ofRows
private theorem box11107_14_gram54_run0_eq : (box11107_14_gram52_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194)) = box11107_14_gram54_run0 := by decide +kernel

private theorem box11107_14_gram54_run : box11107_14_gram52_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194) = box11107_14_gram54_run0 :=
  box11107_14_gram54_run0_eq

def box11107_14_gram54 : Tree 12 := .close 6 0xa9b7a791a1b9b197b1966194
private theorem box11107_14_gram54_checked : box11107_14_gram54.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram54_run (by decide +kernel)

def box11107_14_gram52 : Tree 12 := .split 1 0x9783 1 9 (176709175010836) box11107_14_gram53 box11107_14_gram54
private theorem box11107_14_gram52_checked : box11107_14_gram52.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram52_run box11107_14_gram52_left_eq box11107_14_gram52_right_eq box11107_14_gram53_checked box11107_14_gram54_checked

private theorem box11107_14_gram55_run : box11107_14_gram51_right.bind (run row11107Orientation.signs 0 0x0) = box11107_14_gram51_right :=
  run_from_zero row11107Orientation.signs 0 box11107_14_gram51_right

private def box11107_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram51_right 0 0 3 9 (198702296769904) false).map Grid.toRows)
private def box11107_14_gram55_left : Option (Grid 12) := box11107_14_gram55_leftRows.map Grid.ofRows
private theorem box11107_14_gram55_left_eq : splitChild? row11107Orientation.signs box11107_14_gram51_right 0 0 3 9 (198702296769904) false = box11107_14_gram55_left := by decide +kernel

private def box11107_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram51_right 0 0 3 9 (198702296769904) true).map Grid.toRows)
private def box11107_14_gram55_right : Option (Grid 12) := box11107_14_gram55_rightRows.map Grid.ofRows
private theorem box11107_14_gram55_right_eq : splitChild? row11107Orientation.signs box11107_14_gram51_right 0 0 3 9 (198702296769904) true = box11107_14_gram55_right := by decide +kernel

private def box11107_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram55_left.bind (run row11107Orientation.signs 1 0x9783))).map Grid.toRows)
private def box11107_14_gram56_run0 : Option (Grid 12) := box11107_14_gram56_run0Rows.map Grid.ofRows
private theorem box11107_14_gram56_run0_eq : (box11107_14_gram55_left.bind (run row11107Orientation.signs 1 0x9783)) = box11107_14_gram56_run0 := by decide +kernel

private theorem box11107_14_gram56_run : box11107_14_gram55_left.bind (run row11107Orientation.signs 1 0x9783) = box11107_14_gram56_run0 :=
  box11107_14_gram56_run0_eq

private def box11107_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram56_run0 0 0 1 9 (176709175010836) false).map Grid.toRows)
private def box11107_14_gram56_left : Option (Grid 12) := box11107_14_gram56_leftRows.map Grid.ofRows
private theorem box11107_14_gram56_left_eq : splitChild? row11107Orientation.signs box11107_14_gram56_run0 0 0 1 9 (176709175010836) false = box11107_14_gram56_left := by decide +kernel

private def box11107_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram56_run0 0 0 1 9 (176709175010836) true).map Grid.toRows)
private def box11107_14_gram56_right : Option (Grid 12) := box11107_14_gram56_rightRows.map Grid.ofRows
private theorem box11107_14_gram56_right_eq : splitChild? row11107Orientation.signs box11107_14_gram56_run0 0 0 1 9 (176709175010836) true = box11107_14_gram56_right := by decide +kernel

private def box11107_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram56_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194))).map Grid.toRows)
private def box11107_14_gram57_run0 : Option (Grid 12) := box11107_14_gram57_run0Rows.map Grid.ofRows
private theorem box11107_14_gram57_run0_eq : (box11107_14_gram56_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194)) = box11107_14_gram57_run0 := by decide +kernel

private theorem box11107_14_gram57_run : box11107_14_gram56_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194) = box11107_14_gram57_run0 :=
  box11107_14_gram57_run0_eq

def box11107_14_gram57 : Tree 12 := .close 6 0xa9b7a791a1b9b197b1966194
private theorem box11107_14_gram57_checked : box11107_14_gram57.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram57_run (by decide +kernel)

private def box11107_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram56_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194))).map Grid.toRows)
private def box11107_14_gram58_run0 : Option (Grid 12) := box11107_14_gram58_run0Rows.map Grid.ofRows
private theorem box11107_14_gram58_run0_eq : (box11107_14_gram56_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194)) = box11107_14_gram58_run0 := by decide +kernel

private theorem box11107_14_gram58_run : box11107_14_gram56_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194) = box11107_14_gram58_run0 :=
  box11107_14_gram58_run0_eq

def box11107_14_gram58 : Tree 12 := .close 6 0xa9b7a791a1b9b197b1966194
private theorem box11107_14_gram58_checked : box11107_14_gram58.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram58_run (by decide +kernel)

def box11107_14_gram56 : Tree 12 := .split 1 0x9783 1 9 (176709175010836) box11107_14_gram57 box11107_14_gram58
private theorem box11107_14_gram56_checked : box11107_14_gram56.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram56_run box11107_14_gram56_left_eq box11107_14_gram56_right_eq box11107_14_gram57_checked box11107_14_gram58_checked

private def box11107_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram55_right.bind (run row11107Orientation.signs 1 0x9783))).map Grid.toRows)
private def box11107_14_gram59_run0 : Option (Grid 12) := box11107_14_gram59_run0Rows.map Grid.ofRows
private theorem box11107_14_gram59_run0_eq : (box11107_14_gram55_right.bind (run row11107Orientation.signs 1 0x9783)) = box11107_14_gram59_run0 := by decide +kernel

private theorem box11107_14_gram59_run : box11107_14_gram55_right.bind (run row11107Orientation.signs 1 0x9783) = box11107_14_gram59_run0 :=
  box11107_14_gram59_run0_eq

private def box11107_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram59_run0 0 0 1 9 (176709175010836) false).map Grid.toRows)
private def box11107_14_gram59_left : Option (Grid 12) := box11107_14_gram59_leftRows.map Grid.ofRows
private theorem box11107_14_gram59_left_eq : splitChild? row11107Orientation.signs box11107_14_gram59_run0 0 0 1 9 (176709175010836) false = box11107_14_gram59_left := by decide +kernel

private def box11107_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram59_run0 0 0 1 9 (176709175010836) true).map Grid.toRows)
private def box11107_14_gram59_right : Option (Grid 12) := box11107_14_gram59_rightRows.map Grid.ofRows
private theorem box11107_14_gram59_right_eq : splitChild? row11107Orientation.signs box11107_14_gram59_run0 0 0 1 9 (176709175010836) true = box11107_14_gram59_right := by decide +kernel

private def box11107_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram59_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194))).map Grid.toRows)
private def box11107_14_gram60_run0 : Option (Grid 12) := box11107_14_gram60_run0Rows.map Grid.ofRows
private theorem box11107_14_gram60_run0_eq : (box11107_14_gram59_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194)) = box11107_14_gram60_run0 := by decide +kernel

private theorem box11107_14_gram60_run : box11107_14_gram59_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194) = box11107_14_gram60_run0 :=
  box11107_14_gram60_run0_eq

def box11107_14_gram60 : Tree 12 := .close 6 0xa9b7a791a1b9b197b1966194
private theorem box11107_14_gram60_checked : box11107_14_gram60.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram60_run (by decide +kernel)

private def box11107_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram59_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194))).map Grid.toRows)
private def box11107_14_gram61_run0 : Option (Grid 12) := box11107_14_gram61_run0Rows.map Grid.ofRows
private theorem box11107_14_gram61_run0_eq : (box11107_14_gram59_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194)) = box11107_14_gram61_run0 := by decide +kernel

private theorem box11107_14_gram61_run : box11107_14_gram59_right.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194) = box11107_14_gram61_run0 :=
  box11107_14_gram61_run0_eq

def box11107_14_gram61 : Tree 12 := .close 6 0xa9b7a791a1b9b197b1966194
private theorem box11107_14_gram61_checked : box11107_14_gram61.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram61_run (by decide +kernel)

def box11107_14_gram59 : Tree 12 := .split 1 0x9783 1 9 (176709175010836) box11107_14_gram60 box11107_14_gram61
private theorem box11107_14_gram59_checked : box11107_14_gram59.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram59_run box11107_14_gram59_left_eq box11107_14_gram59_right_eq box11107_14_gram60_checked box11107_14_gram61_checked

def box11107_14_gram55 : Tree 12 := .split 0 0x0 3 9 (198702296769904) box11107_14_gram56 box11107_14_gram59
private theorem box11107_14_gram55_checked : box11107_14_gram55.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram55_run box11107_14_gram55_left_eq box11107_14_gram55_right_eq box11107_14_gram56_checked box11107_14_gram59_checked

def box11107_14_gram51 : Tree 12 := .split 0 0x0 3 9 (187705735890370) box11107_14_gram52 box11107_14_gram55
private theorem box11107_14_gram51_checked : box11107_14_gram51.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram51_run box11107_14_gram51_left_eq box11107_14_gram51_right_eq box11107_14_gram52_checked box11107_14_gram55_checked

private def box11107_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram50_right.bind (run row11107Orientation.signs 2 0x84534391))).map Grid.toRows)
private def box11107_14_gram62_run0 : Option (Grid 12) := box11107_14_gram62_run0Rows.map Grid.ofRows
private theorem box11107_14_gram62_run0_eq : (box11107_14_gram50_right.bind (run row11107Orientation.signs 2 0x84534391)) = box11107_14_gram62_run0 := by decide +kernel

private theorem box11107_14_gram62_run : box11107_14_gram50_right.bind (run row11107Orientation.signs 2 0x84534391) = box11107_14_gram62_run0 :=
  box11107_14_gram62_run0_eq

private def box11107_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram62_run0 0 0 3 9 (187705735890370) false).map Grid.toRows)
private def box11107_14_gram62_left : Option (Grid 12) := box11107_14_gram62_leftRows.map Grid.ofRows
private theorem box11107_14_gram62_left_eq : splitChild? row11107Orientation.signs box11107_14_gram62_run0 0 0 3 9 (187705735890370) false = box11107_14_gram62_left := by decide +kernel

private def box11107_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram62_run0 0 0 3 9 (187705735890370) true).map Grid.toRows)
private def box11107_14_gram62_right : Option (Grid 12) := box11107_14_gram62_rightRows.map Grid.ofRows
private theorem box11107_14_gram62_right_eq : splitChild? row11107Orientation.signs box11107_14_gram62_run0 0 0 3 9 (187705735890370) true = box11107_14_gram62_right := by decide +kernel

private def box11107_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram62_left.bind (run row11107Orientation.signs 5 0x40818490819397839031))).map Grid.toRows)
private def box11107_14_gram63_run0 : Option (Grid 12) := box11107_14_gram63_run0Rows.map Grid.ofRows
private theorem box11107_14_gram63_run0_eq : (box11107_14_gram62_left.bind (run row11107Orientation.signs 5 0x40818490819397839031)) = box11107_14_gram63_run0 := by decide +kernel

private theorem box11107_14_gram63_run : box11107_14_gram62_left.bind (run row11107Orientation.signs 5 0x40818490819397839031) = box11107_14_gram63_run0 :=
  box11107_14_gram63_run0_eq

private def box11107_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram63_run0 0 0 1 9 (198702296769904) false).map Grid.toRows)
private def box11107_14_gram63_left : Option (Grid 12) := box11107_14_gram63_leftRows.map Grid.ofRows
private theorem box11107_14_gram63_left_eq : splitChild? row11107Orientation.signs box11107_14_gram63_run0 0 0 1 9 (198702296769904) false = box11107_14_gram63_left := by decide +kernel

private def box11107_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram63_run0 0 0 1 9 (198702296769904) true).map Grid.toRows)
private def box11107_14_gram63_right : Option (Grid 12) := box11107_14_gram63_rightRows.map Grid.ofRows
private theorem box11107_14_gram63_right_eq : splitChild? row11107Orientation.signs box11107_14_gram63_run0 0 0 1 9 (198702296769904) true = box11107_14_gram63_right := by decide +kernel

private def box11107_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram63_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194))).map Grid.toRows)
private def box11107_14_gram64_run0 : Option (Grid 12) := box11107_14_gram64_run0Rows.map Grid.ofRows
private theorem box11107_14_gram64_run0_eq : (box11107_14_gram63_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194)) = box11107_14_gram64_run0 := by decide +kernel

private theorem box11107_14_gram64_run : box11107_14_gram63_left.bind (run row11107Orientation.signs 6 0xa9b7a791a1b9b197b1966194) = box11107_14_gram64_run0 :=
  box11107_14_gram64_run0_eq

def box11107_14_gram64 : Tree 12 := .close 6 0xa9b7a791a1b9b197b1966194
private theorem box11107_14_gram64_checked : box11107_14_gram64.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram64_run (by decide +kernel)

private def box11107_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram63_right.bind (run row11107Orientation.signs 9 0xa9b7a791a1b9b197a1977183b19681948490))).map Grid.toRows)
private def box11107_14_gram65_run0 : Option (Grid 12) := box11107_14_gram65_run0Rows.map Grid.ofRows
private theorem box11107_14_gram65_run0_eq : (box11107_14_gram63_right.bind (run row11107Orientation.signs 9 0xa9b7a791a1b9b197a1977183b19681948490)) = box11107_14_gram65_run0 := by decide +kernel

private theorem box11107_14_gram65_run : box11107_14_gram63_right.bind (run row11107Orientation.signs 9 0xa9b7a791a1b9b197a1977183b19681948490) = box11107_14_gram65_run0 :=
  box11107_14_gram65_run0_eq

def box11107_14_gram65 : Tree 12 := .close 9 0xa9b7a791a1b9b197a1977183b19681948490
private theorem box11107_14_gram65_checked : box11107_14_gram65.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram65_run (by decide +kernel)

def box11107_14_gram63 : Tree 12 := .split 5 0x40818490819397839031 1 9 (198702296769904) box11107_14_gram64 box11107_14_gram65
private theorem box11107_14_gram63_checked : box11107_14_gram63.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box11107_14_gram63_run box11107_14_gram63_left_eq box11107_14_gram63_right_eq box11107_14_gram64_checked box11107_14_gram65_checked

private def box11107_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram62_right.bind (run row11107Orientation.signs 16 0x804340314398819484908043403184904398403184904398b897819397839031))).map Grid.toRows)
private def box11107_14_gram66_run0 : Option (Grid 12) := box11107_14_gram66_run0Rows.map Grid.ofRows
private theorem box11107_14_gram66_run0_eq : (box11107_14_gram62_right.bind (run row11107Orientation.signs 16 0x804340314398819484908043403184904398403184904398b897819397839031)) = box11107_14_gram66_run0 := by decide +kernel

private theorem box11107_14_gram66_run : box11107_14_gram62_right.bind (run row11107Orientation.signs 16 0x804340314398819484908043403184904398403184904398b897819397839031) = box11107_14_gram66_run0 :=
  box11107_14_gram66_run0_eq

private def box11107_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram66_run0 0 0 1 9 (198702296769904) false).map Grid.toRows)
private def box11107_14_gram66_left : Option (Grid 12) := box11107_14_gram66_leftRows.map Grid.ofRows
private theorem box11107_14_gram66_left_eq : splitChild? row11107Orientation.signs box11107_14_gram66_run0 0 0 1 9 (198702296769904) false = box11107_14_gram66_left := by decide +kernel

private def box11107_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_14_gram66_run0 0 0 1 9 (198702296769904) true).map Grid.toRows)
private def box11107_14_gram66_right : Option (Grid 12) := box11107_14_gram66_rightRows.map Grid.ofRows
private theorem box11107_14_gram66_right_eq : splitChild? row11107Orientation.signs box11107_14_gram66_run0 0 0 1 9 (198702296769904) true = box11107_14_gram66_right := by decide +kernel

private def box11107_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram66_left.bind (run row11107Orientation.signs 32 0x94baa9b7b483a791b871b371b461b180a1b9b197a197b097b3877183a791b0817081b871a1b9b1a9b197a197b196b096819461946094819371838043439190318490))).map Grid.toRows)
private def box11107_14_gram67_run0 : Option (Grid 12) := box11107_14_gram67_run0Rows.map Grid.ofRows
private theorem box11107_14_gram67_run0_eq : (box11107_14_gram66_left.bind (run row11107Orientation.signs 32 0x94baa9b7b483a791b871b371b461b180a1b9b197a197b097b3877183a791b0817081b871a1b9b1a9b197a197b196b096819461946094819371838043439190318490)) = box11107_14_gram67_run0 := by decide +kernel

private def box11107_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram67_run0.bind (run row11107Orientation.signs 1 0x94ba))).map Grid.toRows)
private def box11107_14_gram67_run32 : Option (Grid 12) := box11107_14_gram67_run32Rows.map Grid.ofRows
private theorem box11107_14_gram67_run32_eq : (box11107_14_gram67_run0.bind (run row11107Orientation.signs 1 0x94ba)) = box11107_14_gram67_run32 := by decide +kernel

private theorem box11107_14_gram67_run : box11107_14_gram66_left.bind (run row11107Orientation.signs 33 0x94baa9b7b483a791b871b371b461b180a1b9b197a197b097b3877183a791b0817081b871a1b9b1a9b197a197b196b096819461946094819371838043439190318490) = box11107_14_gram67_run32 :=
  run_from_eq row11107Orientation.signs 32 1 0x94baa9b7b483a791b871b371b461b180a1b9b197a197b097b3877183a791b0817081b871a1b9b1a9b197a197b196b096819461946094819371838043439190318490 box11107_14_gram67_run0_eq (box11107_14_gram67_run32_eq)

def box11107_14_gram67 : Tree 12 := .close 33 0x94baa9b7b483a791b871b371b461b180a1b9b197a197b097b3877183a791b0817081b871a1b9b1a9b197a197b196b096819461946094819371838043439190318490
private theorem box11107_14_gram67_checked : box11107_14_gram67.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box11107_14_gram67_run (by decide +kernel)

private def box11107_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_14_gram66_right.bind (run row11107Orientation.signs 29 0x81768673816376b163b1b361b387b183b873b1736381b371b387869481947183b8718490b1a9b197a197b1966394819461947183804343919031))).map Grid.toRows)
private def box11107_14_gram68_run0 : Option (Grid 12) := box11107_14_gram68_run0Rows.map Grid.ofRows
private theorem box11107_14_gram68_run0_eq : (box11107_14_gram66_right.bind (run row11107Orientation.signs 29 0x81768673816376b163b1b361b387b183b873b1736381b371b387869481947183b8718490b1a9b197a197b1966394819461947183804343919031)) = box11107_14_gram68_run0 := by decide +kernel

private theorem box11107_14_gram68_run : box11107_14_gram66_right.bind (run row11107Orientation.signs 29 0x81768673816376b163b1b361b387b183b873b1736381b371b387869481947183b8718490b1a9b197a197b1966394819461947183804343919031) = box11107_14_gram68_run0 :=
  box11107_14_gram68_run0_eq

def box11107_14_gram68 : Tree 12 := .close 29 0x81768673816376b163b1b361b387b183b873b1736381b371b387869481947183b8718490b1a9b197a197b1966394819461947183804343919031
private theorem box11107_14_gram68_checked : box11107_14_gram68.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box11107_14_gram68_run (by decide +kernel)

def box11107_14_gram66 : Tree 12 := .split 16 0x804340314398819484908043403184904398403184904398b897819397839031 1 9 (198702296769904) box11107_14_gram67 box11107_14_gram68
private theorem box11107_14_gram66_checked : box11107_14_gram66.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram66_run box11107_14_gram66_left_eq box11107_14_gram66_right_eq box11107_14_gram67_checked box11107_14_gram68_checked

def box11107_14_gram62 : Tree 12 := .split 2 0x84534391 3 9 (187705735890370) box11107_14_gram63 box11107_14_gram66
private theorem box11107_14_gram62_checked : box11107_14_gram62.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram62_run box11107_14_gram62_left_eq box11107_14_gram62_right_eq box11107_14_gram63_checked box11107_14_gram66_checked

def box11107_14_gram50 : Tree 12 := .split 0 0x0 1 9 (187705735890370) box11107_14_gram51 box11107_14_gram62
private theorem box11107_14_gram50_checked : box11107_14_gram50.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram50_run box11107_14_gram50_left_eq box11107_14_gram50_right_eq box11107_14_gram51_checked box11107_14_gram62_checked

def box11107_14_gram42 : Tree 12 := .split 0 0x0 3 9 (165712614131302) box11107_14_gram43 box11107_14_gram50
private theorem box11107_14_gram42_checked : box11107_14_gram42.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram42_run box11107_14_gram42_left_eq box11107_14_gram42_right_eq box11107_14_gram43_checked box11107_14_gram50_checked

def box11107_14_gram20 : Tree 12 := .split 0 0x0 1 9 (165712614131302) box11107_14_gram21 box11107_14_gram42
private theorem box11107_14_gram20_checked : box11107_14_gram20.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram20_run box11107_14_gram20_left_eq box11107_14_gram20_right_eq box11107_14_gram21_checked box11107_14_gram42_checked

def box11107_14_gram12 : Tree 12 := .split 0 0x0 3 9 (121726370613165) box11107_14_gram13 box11107_14_gram20
private theorem box11107_14_gram12_checked : box11107_14_gram12.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11107_14_gram12_run box11107_14_gram12_left_eq box11107_14_gram12_right_eq box11107_14_gram13_checked box11107_14_gram20_checked

def box11107_14_gram0 : Tree 12 := .split 3 0xb4a9b3874021 1 9 (121726370613165) box11107_14_gram1 box11107_14_gram12
private theorem box11107_14_gram0_checked : box11107_14_gram0.checkToFrom row11107Orientation.signs (fun _ => false) box11107_14_start = true :=
  Tree.checkToFrom_split_eq box11107_14_gram0_run box11107_14_gram0_left_eq box11107_14_gram0_right_eq box11107_14_gram1_checked box11107_14_gram12_checked

def box11107_14 : CoherenceTree 12 := .box box11107_14_gram0

theorem box11107_14_checked : box11107_14.withAngles row11107Pattern row11107Orientation.signs row11107Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11107Pattern) (s := row11107Orientation.signs) (cuts := row11107Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11107_14_gram0)
    box11107_14_start_eq box11107_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
