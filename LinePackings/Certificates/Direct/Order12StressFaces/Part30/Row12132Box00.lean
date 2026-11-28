module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12132 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12132_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12132Pattern row12132Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12132_0_start : Option (Grid 12) := box12132_0_startRows.map Grid.ofRows
private theorem box12132_0_start_eq : (some (angleStart row12132Pattern row12132Cuts (203787883138514, 204157319045446))) = box12132_0_start := by decide +kernel

private def box12132_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_start.bind (run row12132Orientation.signs 8 0x2130a19491a4a19491a4a19440315120))).map Grid.toRows)
private def box12132_0_gram0_run0 : Option (Grid 12) := box12132_0_gram0_run0Rows.map Grid.ofRows
private theorem box12132_0_gram0_run0_eq : (box12132_0_start.bind (run row12132Orientation.signs 8 0x2130a19491a4a19491a4a19440315120)) = box12132_0_gram0_run0 := by decide +kernel

private theorem box12132_0_gram0_run : box12132_0_start.bind (run row12132Orientation.signs 8 0x2130a19491a4a19491a4a19440315120) = box12132_0_gram0_run0 :=
  box12132_0_gram0_run0_eq

private def box12132_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram0_run0 0 0 1 5 (12616747045667) false).map Grid.toRows)
private def box12132_0_gram0_left : Option (Grid 12) := box12132_0_gram0_leftRows.map Grid.ofRows
private theorem box12132_0_gram0_left_eq : splitChild? row12132Orientation.signs box12132_0_gram0_run0 0 0 1 5 (12616747045667) false = box12132_0_gram0_left := by decide +kernel

private def box12132_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram0_run0 0 0 1 5 (12616747045667) true).map Grid.toRows)
private def box12132_0_gram0_right : Option (Grid 12) := box12132_0_gram0_rightRows.map Grid.ofRows
private theorem box12132_0_gram0_right_eq : splitChild? row12132Orientation.signs box12132_0_gram0_run0 0 0 1 5 (12616747045667) true = box12132_0_gram0_right := by decide +kernel

private theorem box12132_0_gram1_run : box12132_0_gram0_left.bind (run row12132Orientation.signs 0 0x0) = box12132_0_gram0_left :=
  run_from_zero row12132Orientation.signs 0 box12132_0_gram0_left

private def box12132_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram0_left 0 0 1 5 (-83153538954222) false).map Grid.toRows)
private def box12132_0_gram1_left : Option (Grid 12) := box12132_0_gram1_leftRows.map Grid.ofRows
private theorem box12132_0_gram1_left_eq : splitChild? row12132Orientation.signs box12132_0_gram0_left 0 0 1 5 (-83153538954222) false = box12132_0_gram1_left := by decide +kernel

private def box12132_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram0_left 0 0 1 5 (-83153538954222) true).map Grid.toRows)
private def box12132_0_gram1_right : Option (Grid 12) := box12132_0_gram1_rightRows.map Grid.ofRows
private theorem box12132_0_gram1_right_eq : splitChild? row12132Orientation.signs box12132_0_gram0_left 0 0 1 5 (-83153538954222) true = box12132_0_gram1_right := by decide +kernel

private theorem box12132_0_gram2_run : box12132_0_gram1_left.bind (run row12132Orientation.signs 0 0x0) = box12132_0_gram1_left :=
  run_from_zero row12132Orientation.signs 0 box12132_0_gram1_left

private def box12132_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram1_left 0 0 3 10 (-108883598559678) false).map Grid.toRows)
private def box12132_0_gram2_left : Option (Grid 12) := box12132_0_gram2_leftRows.map Grid.ofRows
private theorem box12132_0_gram2_left_eq : splitChild? row12132Orientation.signs box12132_0_gram1_left 0 0 3 10 (-108883598559678) false = box12132_0_gram2_left := by decide +kernel

private def box12132_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram1_left 0 0 3 10 (-108883598559678) true).map Grid.toRows)
private def box12132_0_gram2_right : Option (Grid 12) := box12132_0_gram2_rightRows.map Grid.ofRows
private theorem box12132_0_gram2_right_eq : splitChild? row12132Orientation.signs box12132_0_gram1_left 0 0 3 10 (-108883598559678) true = box12132_0_gram2_right := by decide +kernel

private theorem box12132_0_gram3_run : box12132_0_gram2_left.bind (run row12132Orientation.signs 0 0x0) = box12132_0_gram2_left :=
  run_from_zero row12132Orientation.signs 0 box12132_0_gram2_left

private def box12132_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram2_left 0 0 1 10 (66230232457562) false).map Grid.toRows)
private def box12132_0_gram3_left : Option (Grid 12) := box12132_0_gram3_leftRows.map Grid.ofRows
private theorem box12132_0_gram3_left_eq : splitChild? row12132Orientation.signs box12132_0_gram2_left 0 0 1 10 (66230232457562) false = box12132_0_gram3_left := by decide +kernel

private def box12132_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram2_left 0 0 1 10 (66230232457562) true).map Grid.toRows)
private def box12132_0_gram3_right : Option (Grid 12) := box12132_0_gram3_rightRows.map Grid.ofRows
private theorem box12132_0_gram3_right_eq : splitChild? row12132Orientation.signs box12132_0_gram2_left 0 0 1 10 (66230232457562) true = box12132_0_gram3_right := by decide +kernel

private def box12132_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram3_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_0_gram4_run0 : Option (Grid 12) := box12132_0_gram4_run0Rows.map Grid.ofRows
private theorem box12132_0_gram4_run0_eq : (box12132_0_gram3_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_0_gram4_run0 := by decide +kernel

private theorem box12132_0_gram4_run : box12132_0_gram3_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_0_gram4_run0 :=
  box12132_0_gram4_run0_eq

private def box12132_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram4_run0 0 0 1 5 (-131038681954167) false).map Grid.toRows)
private def box12132_0_gram4_left : Option (Grid 12) := box12132_0_gram4_leftRows.map Grid.ofRows
private theorem box12132_0_gram4_left_eq : splitChild? row12132Orientation.signs box12132_0_gram4_run0 0 0 1 5 (-131038681954167) false = box12132_0_gram4_left := by decide +kernel

private def box12132_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram4_run0 0 0 1 5 (-131038681954167) true).map Grid.toRows)
private def box12132_0_gram4_right : Option (Grid 12) := box12132_0_gram4_rightRows.map Grid.ofRows
private theorem box12132_0_gram4_right_eq : splitChild? row12132Orientation.signs box12132_0_gram4_run0 0 0 1 5 (-131038681954167) true = box12132_0_gram4_right := by decide +kernel

private def box12132_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram4_left.bind (run row12132Orientation.signs 4 0x71a991a7975454a1))).map Grid.toRows)
private def box12132_0_gram5_run0 : Option (Grid 12) := box12132_0_gram5_run0Rows.map Grid.ofRows
private theorem box12132_0_gram5_run0_eq : (box12132_0_gram4_left.bind (run row12132Orientation.signs 4 0x71a991a7975454a1)) = box12132_0_gram5_run0 := by decide +kernel

private theorem box12132_0_gram5_run : box12132_0_gram4_left.bind (run row12132Orientation.signs 4 0x71a991a7975454a1) = box12132_0_gram5_run0 :=
  box12132_0_gram5_run0_eq

def box12132_0_gram5 : Tree 12 := .close 4 0x71a991a7975454a1
private theorem box12132_0_gram5_checked : box12132_0_gram5.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box12132_0_gram5_run (by decide +kernel)

private def box12132_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram4_right.bind (run row12132Orientation.signs 5 0x41a991a7a19797a19751))).map Grid.toRows)
private def box12132_0_gram6_run0 : Option (Grid 12) := box12132_0_gram6_run0Rows.map Grid.ofRows
private theorem box12132_0_gram6_run0_eq : (box12132_0_gram4_right.bind (run row12132Orientation.signs 5 0x41a991a7a19797a19751)) = box12132_0_gram6_run0 := by decide +kernel

private theorem box12132_0_gram6_run : box12132_0_gram4_right.bind (run row12132Orientation.signs 5 0x41a991a7a19797a19751) = box12132_0_gram6_run0 :=
  box12132_0_gram6_run0_eq

def box12132_0_gram6 : Tree 12 := .close 5 0x41a991a7a19797a19751
private theorem box12132_0_gram6_checked : box12132_0_gram6.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box12132_0_gram6_run (by decide +kernel)

def box12132_0_gram4 : Tree 12 := .split 1 0x91a4 1 5 (-131038681954167) box12132_0_gram5 box12132_0_gram6
private theorem box12132_0_gram4_checked : box12132_0_gram4.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box12132_0_gram4_run box12132_0_gram4_left_eq box12132_0_gram4_right_eq box12132_0_gram5_checked box12132_0_gram6_checked

private def box12132_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram3_right.bind (run row12132Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12132_0_gram7_run0 : Option (Grid 12) := box12132_0_gram7_run0Rows.map Grid.ofRows
private theorem box12132_0_gram7_run0_eq : (box12132_0_gram3_right.bind (run row12132Orientation.signs 1 0x51a4)) = box12132_0_gram7_run0 := by decide +kernel

private theorem box12132_0_gram7_run : box12132_0_gram3_right.bind (run row12132Orientation.signs 1 0x51a4) = box12132_0_gram7_run0 :=
  box12132_0_gram7_run0_eq

def box12132_0_gram7 : Tree 12 := .close 1 0x51a4
private theorem box12132_0_gram7_checked : box12132_0_gram7.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box12132_0_gram7_run (by decide +kernel)

def box12132_0_gram3 : Tree 12 := .split 0 0x0 1 10 (66230232457562) box12132_0_gram4 box12132_0_gram7
private theorem box12132_0_gram3_checked : box12132_0_gram3.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box12132_0_gram3_run box12132_0_gram3_left_eq box12132_0_gram3_right_eq box12132_0_gram4_checked box12132_0_gram7_checked

private theorem box12132_0_gram8_run : box12132_0_gram2_right.bind (run row12132Orientation.signs 0 0x0) = box12132_0_gram2_right :=
  run_from_zero row12132Orientation.signs 0 box12132_0_gram2_right

private def box12132_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram2_right 0 0 1 10 (68327649306633) false).map Grid.toRows)
private def box12132_0_gram8_left : Option (Grid 12) := box12132_0_gram8_leftRows.map Grid.ofRows
private theorem box12132_0_gram8_left_eq : splitChild? row12132Orientation.signs box12132_0_gram2_right 0 0 1 10 (68327649306633) false = box12132_0_gram8_left := by decide +kernel

private def box12132_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram2_right 0 0 1 10 (68327649306633) true).map Grid.toRows)
private def box12132_0_gram8_right : Option (Grid 12) := box12132_0_gram8_rightRows.map Grid.ofRows
private theorem box12132_0_gram8_right_eq : splitChild? row12132Orientation.signs box12132_0_gram2_right 0 0 1 10 (68327649306633) true = box12132_0_gram8_right := by decide +kernel

private def box12132_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram8_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_0_gram9_run0 : Option (Grid 12) := box12132_0_gram9_run0Rows.map Grid.ofRows
private theorem box12132_0_gram9_run0_eq : (box12132_0_gram8_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_0_gram9_run0 := by decide +kernel

private theorem box12132_0_gram9_run : box12132_0_gram8_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_0_gram9_run0 :=
  box12132_0_gram9_run0_eq

private def box12132_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram9_run0 0 0 1 5 (-131038681954167) false).map Grid.toRows)
private def box12132_0_gram9_left : Option (Grid 12) := box12132_0_gram9_leftRows.map Grid.ofRows
private theorem box12132_0_gram9_left_eq : splitChild? row12132Orientation.signs box12132_0_gram9_run0 0 0 1 5 (-131038681954167) false = box12132_0_gram9_left := by decide +kernel

private def box12132_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram9_run0 0 0 1 5 (-131038681954167) true).map Grid.toRows)
private def box12132_0_gram9_right : Option (Grid 12) := box12132_0_gram9_rightRows.map Grid.ofRows
private theorem box12132_0_gram9_right_eq : splitChild? row12132Orientation.signs box12132_0_gram9_run0 0 0 1 5 (-131038681954167) true = box12132_0_gram9_right := by decide +kernel

private def box12132_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051))).map Grid.toRows)
private def box12132_0_gram10_run0 : Option (Grid 12) := box12132_0_gram10_run0Rows.map Grid.ofRows
private theorem box12132_0_gram10_run0_eq : (box12132_0_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051)) = box12132_0_gram10_run0 := by decide +kernel

private theorem box12132_0_gram10_run : box12132_0_gram9_left.bind (run row12132Orientation.signs 3 0x403143104051) = box12132_0_gram10_run0 :=
  box12132_0_gram10_run0_eq

def box12132_0_gram10 : Tree 12 := .close 3 0x403143104051
private theorem box12132_0_gram10_checked : box12132_0_gram10.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box12132_0_gram10_run (by decide +kernel)

private def box12132_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram9_right.bind (run row12132Orientation.signs 5 0x41a991a7a19797a19751))).map Grid.toRows)
private def box12132_0_gram11_run0 : Option (Grid 12) := box12132_0_gram11_run0Rows.map Grid.ofRows
private theorem box12132_0_gram11_run0_eq : (box12132_0_gram9_right.bind (run row12132Orientation.signs 5 0x41a991a7a19797a19751)) = box12132_0_gram11_run0 := by decide +kernel

private theorem box12132_0_gram11_run : box12132_0_gram9_right.bind (run row12132Orientation.signs 5 0x41a991a7a19797a19751) = box12132_0_gram11_run0 :=
  box12132_0_gram11_run0_eq

def box12132_0_gram11 : Tree 12 := .close 5 0x41a991a7a19797a19751
private theorem box12132_0_gram11_checked : box12132_0_gram11.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box12132_0_gram11_run (by decide +kernel)

def box12132_0_gram9 : Tree 12 := .split 1 0x91a4 1 5 (-131038681954167) box12132_0_gram10 box12132_0_gram11
private theorem box12132_0_gram9_checked : box12132_0_gram9.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box12132_0_gram9_run box12132_0_gram9_left_eq box12132_0_gram9_right_eq box12132_0_gram10_checked box12132_0_gram11_checked

private def box12132_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram8_right.bind (run row12132Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12132_0_gram12_run0 : Option (Grid 12) := box12132_0_gram12_run0Rows.map Grid.ofRows
private theorem box12132_0_gram12_run0_eq : (box12132_0_gram8_right.bind (run row12132Orientation.signs 1 0x51a4)) = box12132_0_gram12_run0 := by decide +kernel

private theorem box12132_0_gram12_run : box12132_0_gram8_right.bind (run row12132Orientation.signs 1 0x51a4) = box12132_0_gram12_run0 :=
  box12132_0_gram12_run0_eq

def box12132_0_gram12 : Tree 12 := .close 1 0x51a4
private theorem box12132_0_gram12_checked : box12132_0_gram12.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box12132_0_gram12_run (by decide +kernel)

def box12132_0_gram8 : Tree 12 := .split 0 0x0 1 10 (68327649306633) box12132_0_gram9 box12132_0_gram12
private theorem box12132_0_gram8_checked : box12132_0_gram8.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box12132_0_gram8_run box12132_0_gram8_left_eq box12132_0_gram8_right_eq box12132_0_gram9_checked box12132_0_gram12_checked

def box12132_0_gram2 : Tree 12 := .split 0 0x0 3 10 (-108883598559678) box12132_0_gram3 box12132_0_gram8
private theorem box12132_0_gram2_checked : box12132_0_gram2.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box12132_0_gram2_run box12132_0_gram2_left_eq box12132_0_gram2_right_eq box12132_0_gram3_checked box12132_0_gram8_checked

private def box12132_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram1_right.bind (run row12132Orientation.signs 2 0x54719751))).map Grid.toRows)
private def box12132_0_gram13_run0 : Option (Grid 12) := box12132_0_gram13_run0Rows.map Grid.ofRows
private theorem box12132_0_gram13_run0_eq : (box12132_0_gram1_right.bind (run row12132Orientation.signs 2 0x54719751)) = box12132_0_gram13_run0 := by decide +kernel

private theorem box12132_0_gram13_run : box12132_0_gram1_right.bind (run row12132Orientation.signs 2 0x54719751) = box12132_0_gram13_run0 :=
  box12132_0_gram13_run0_eq

private def box12132_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram13_run0 0 0 3 10 (-108883598559678) false).map Grid.toRows)
private def box12132_0_gram13_left : Option (Grid 12) := box12132_0_gram13_leftRows.map Grid.ofRows
private theorem box12132_0_gram13_left_eq : splitChild? row12132Orientation.signs box12132_0_gram13_run0 0 0 3 10 (-108883598559678) false = box12132_0_gram13_left := by decide +kernel

private def box12132_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram13_run0 0 0 3 10 (-108883598559678) true).map Grid.toRows)
private def box12132_0_gram13_right : Option (Grid 12) := box12132_0_gram13_rightRows.map Grid.ofRows
private theorem box12132_0_gram13_right_eq : splitChild? row12132Orientation.signs box12132_0_gram13_run0 0 0 3 10 (-108883598559678) true = box12132_0_gram13_right := by decide +kernel

private theorem box12132_0_gram14_run : box12132_0_gram13_left.bind (run row12132Orientation.signs 0 0x0) = box12132_0_gram13_left :=
  run_from_zero row12132Orientation.signs 0 box12132_0_gram13_left

private def box12132_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram13_left 0 0 1 10 (79616981292903) false).map Grid.toRows)
private def box12132_0_gram14_left : Option (Grid 12) := box12132_0_gram14_leftRows.map Grid.ofRows
private theorem box12132_0_gram14_left_eq : splitChild? row12132Orientation.signs box12132_0_gram13_left 0 0 1 10 (79616981292903) false = box12132_0_gram14_left := by decide +kernel

private def box12132_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram13_left 0 0 1 10 (79616981292903) true).map Grid.toRows)
private def box12132_0_gram14_right : Option (Grid 12) := box12132_0_gram14_rightRows.map Grid.ofRows
private theorem box12132_0_gram14_right_eq : splitChild? row12132Orientation.signs box12132_0_gram13_left 0 0 1 10 (79616981292903) true = box12132_0_gram14_right := by decide +kernel

private def box12132_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram14_left.bind (run row12132Orientation.signs 5 0xa197a19497a191a791a4))).map Grid.toRows)
private def box12132_0_gram15_run0 : Option (Grid 12) := box12132_0_gram15_run0Rows.map Grid.ofRows
private theorem box12132_0_gram15_run0_eq : (box12132_0_gram14_left.bind (run row12132Orientation.signs 5 0xa197a19497a191a791a4)) = box12132_0_gram15_run0 := by decide +kernel

private theorem box12132_0_gram15_run : box12132_0_gram14_left.bind (run row12132Orientation.signs 5 0xa197a19497a191a791a4) = box12132_0_gram15_run0 :=
  box12132_0_gram15_run0_eq

def box12132_0_gram15 : Tree 12 := .close 5 0xa197a19497a191a791a4
private theorem box12132_0_gram15_checked : box12132_0_gram15.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box12132_0_gram15_run (by decide +kernel)

private def box12132_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram14_right.bind (run row12132Orientation.signs 6 0x715454a17591547191a451a4))).map Grid.toRows)
private def box12132_0_gram16_run0 : Option (Grid 12) := box12132_0_gram16_run0Rows.map Grid.ofRows
private theorem box12132_0_gram16_run0_eq : (box12132_0_gram14_right.bind (run row12132Orientation.signs 6 0x715454a17591547191a451a4)) = box12132_0_gram16_run0 := by decide +kernel

private theorem box12132_0_gram16_run : box12132_0_gram14_right.bind (run row12132Orientation.signs 6 0x715454a17591547191a451a4) = box12132_0_gram16_run0 :=
  box12132_0_gram16_run0_eq

def box12132_0_gram16 : Tree 12 := .close 6 0x715454a17591547191a451a4
private theorem box12132_0_gram16_checked : box12132_0_gram16.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box12132_0_gram16_run (by decide +kernel)

def box12132_0_gram14 : Tree 12 := .split 0 0x0 1 10 (79616981292903) box12132_0_gram15 box12132_0_gram16
private theorem box12132_0_gram14_checked : box12132_0_gram14.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box12132_0_gram14_run box12132_0_gram14_left_eq box12132_0_gram14_right_eq box12132_0_gram15_checked box12132_0_gram16_checked

private theorem box12132_0_gram17_run : box12132_0_gram13_right.bind (run row12132Orientation.signs 0 0x0) = box12132_0_gram13_right :=
  run_from_zero row12132Orientation.signs 0 box12132_0_gram13_right

private def box12132_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram13_right 0 0 1 10 (79616981292903) false).map Grid.toRows)
private def box12132_0_gram17_left : Option (Grid 12) := box12132_0_gram17_leftRows.map Grid.ofRows
private theorem box12132_0_gram17_left_eq : splitChild? row12132Orientation.signs box12132_0_gram13_right 0 0 1 10 (79616981292903) false = box12132_0_gram17_left := by decide +kernel

private def box12132_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram13_right 0 0 1 10 (79616981292903) true).map Grid.toRows)
private def box12132_0_gram17_right : Option (Grid 12) := box12132_0_gram17_rightRows.map Grid.ofRows
private theorem box12132_0_gram17_right_eq : splitChild? row12132Orientation.signs box12132_0_gram13_right 0 0 1 10 (79616981292903) true = box12132_0_gram17_right := by decide +kernel

private def box12132_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram17_left.bind (run row12132Orientation.signs 5 0xa197a19497a191a791a4))).map Grid.toRows)
private def box12132_0_gram18_run0 : Option (Grid 12) := box12132_0_gram18_run0Rows.map Grid.ofRows
private theorem box12132_0_gram18_run0_eq : (box12132_0_gram17_left.bind (run row12132Orientation.signs 5 0xa197a19497a191a791a4)) = box12132_0_gram18_run0 := by decide +kernel

private theorem box12132_0_gram18_run : box12132_0_gram17_left.bind (run row12132Orientation.signs 5 0xa197a19497a191a791a4) = box12132_0_gram18_run0 :=
  box12132_0_gram18_run0_eq

def box12132_0_gram18 : Tree 12 := .close 5 0xa197a19497a191a791a4
private theorem box12132_0_gram18_checked : box12132_0_gram18.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box12132_0_gram18_run (by decide +kernel)

private def box12132_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram17_right.bind (run row12132Orientation.signs 6 0x715454a17591547191a451a4))).map Grid.toRows)
private def box12132_0_gram19_run0 : Option (Grid 12) := box12132_0_gram19_run0Rows.map Grid.ofRows
private theorem box12132_0_gram19_run0_eq : (box12132_0_gram17_right.bind (run row12132Orientation.signs 6 0x715454a17591547191a451a4)) = box12132_0_gram19_run0 := by decide +kernel

private theorem box12132_0_gram19_run : box12132_0_gram17_right.bind (run row12132Orientation.signs 6 0x715454a17591547191a451a4) = box12132_0_gram19_run0 :=
  box12132_0_gram19_run0_eq

def box12132_0_gram19 : Tree 12 := .close 6 0x715454a17591547191a451a4
private theorem box12132_0_gram19_checked : box12132_0_gram19.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box12132_0_gram19_run (by decide +kernel)

def box12132_0_gram17 : Tree 12 := .split 0 0x0 1 10 (79616981292903) box12132_0_gram18 box12132_0_gram19
private theorem box12132_0_gram17_checked : box12132_0_gram17.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box12132_0_gram17_run box12132_0_gram17_left_eq box12132_0_gram17_right_eq box12132_0_gram18_checked box12132_0_gram19_checked

def box12132_0_gram13 : Tree 12 := .split 2 0x54719751 3 10 (-108883598559678) box12132_0_gram14 box12132_0_gram17
private theorem box12132_0_gram13_checked : box12132_0_gram13.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box12132_0_gram13_run box12132_0_gram13_left_eq box12132_0_gram13_right_eq box12132_0_gram14_checked box12132_0_gram17_checked

def box12132_0_gram1 : Tree 12 := .split 0 0x0 1 5 (-83153538954222) box12132_0_gram2 box12132_0_gram13
private theorem box12132_0_gram1_checked : box12132_0_gram1.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12132_0_gram1_run box12132_0_gram1_left_eq box12132_0_gram1_right_eq box12132_0_gram2_checked box12132_0_gram13_checked

private theorem box12132_0_gram20_run : box12132_0_gram0_right.bind (run row12132Orientation.signs 0 0x0) = box12132_0_gram0_right :=
  run_from_zero row12132Orientation.signs 0 box12132_0_gram0_right

private def box12132_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram0_right 0 0 1 5 (108387033045556) false).map Grid.toRows)
private def box12132_0_gram20_left : Option (Grid 12) := box12132_0_gram20_leftRows.map Grid.ofRows
private theorem box12132_0_gram20_left_eq : splitChild? row12132Orientation.signs box12132_0_gram0_right 0 0 1 5 (108387033045556) false = box12132_0_gram20_left := by decide +kernel

private def box12132_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram0_right 0 0 1 5 (108387033045556) true).map Grid.toRows)
private def box12132_0_gram20_right : Option (Grid 12) := box12132_0_gram20_rightRows.map Grid.ofRows
private theorem box12132_0_gram20_right_eq : splitChild? row12132Orientation.signs box12132_0_gram0_right 0 0 1 5 (108387033045556) true = box12132_0_gram20_right := by decide +kernel

private theorem box12132_0_gram21_run : box12132_0_gram20_left.bind (run row12132Orientation.signs 0 0x0) = box12132_0_gram20_left :=
  run_from_zero row12132Orientation.signs 0 box12132_0_gram20_left

private def box12132_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram20_left 0 0 3 10 (-108883598559678) false).map Grid.toRows)
private def box12132_0_gram21_left : Option (Grid 12) := box12132_0_gram21_leftRows.map Grid.ofRows
private theorem box12132_0_gram21_left_eq : splitChild? row12132Orientation.signs box12132_0_gram20_left 0 0 3 10 (-108883598559678) false = box12132_0_gram21_left := by decide +kernel

private def box12132_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram20_left 0 0 3 10 (-108883598559678) true).map Grid.toRows)
private def box12132_0_gram21_right : Option (Grid 12) := box12132_0_gram21_rightRows.map Grid.ofRows
private theorem box12132_0_gram21_right_eq : splitChild? row12132Orientation.signs box12132_0_gram20_left 0 0 3 10 (-108883598559678) true = box12132_0_gram21_right := by decide +kernel

private theorem box12132_0_gram22_run : box12132_0_gram21_left.bind (run row12132Orientation.signs 0 0x0) = box12132_0_gram21_left :=
  run_from_zero row12132Orientation.signs 0 box12132_0_gram21_left

private def box12132_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram21_left 0 0 1 10 (81041264451234) false).map Grid.toRows)
private def box12132_0_gram22_left : Option (Grid 12) := box12132_0_gram22_leftRows.map Grid.ofRows
private theorem box12132_0_gram22_left_eq : splitChild? row12132Orientation.signs box12132_0_gram21_left 0 0 1 10 (81041264451234) false = box12132_0_gram22_left := by decide +kernel

private def box12132_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram21_left 0 0 1 10 (81041264451234) true).map Grid.toRows)
private def box12132_0_gram22_right : Option (Grid 12) := box12132_0_gram22_rightRows.map Grid.ofRows
private theorem box12132_0_gram22_right_eq : splitChild? row12132Orientation.signs box12132_0_gram21_left 0 0 1 10 (81041264451234) true = box12132_0_gram22_right := by decide +kernel

private def box12132_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram22_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_0_gram23_run0 : Option (Grid 12) := box12132_0_gram23_run0Rows.map Grid.ofRows
private theorem box12132_0_gram23_run0_eq : (box12132_0_gram22_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_0_gram23_run0 := by decide +kernel

private theorem box12132_0_gram23_run : box12132_0_gram22_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_0_gram23_run0 :=
  box12132_0_gram23_run0_eq

private def box12132_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram23_run0 0 0 1 5 (60501890045611) false).map Grid.toRows)
private def box12132_0_gram23_left : Option (Grid 12) := box12132_0_gram23_leftRows.map Grid.ofRows
private theorem box12132_0_gram23_left_eq : splitChild? row12132Orientation.signs box12132_0_gram23_run0 0 0 1 5 (60501890045611) false = box12132_0_gram23_left := by decide +kernel

private def box12132_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram23_run0 0 0 1 5 (60501890045611) true).map Grid.toRows)
private def box12132_0_gram23_right : Option (Grid 12) := box12132_0_gram23_rightRows.map Grid.ofRows
private theorem box12132_0_gram23_right_eq : splitChild? row12132Orientation.signs box12132_0_gram23_run0 0 0 1 5 (60501890045611) true = box12132_0_gram23_right := by decide +kernel

private def box12132_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram23_left.bind (run row12132Orientation.signs 9 0x91a7a19771959175517497a175a154a19751))).map Grid.toRows)
private def box12132_0_gram24_run0 : Option (Grid 12) := box12132_0_gram24_run0Rows.map Grid.ofRows
private theorem box12132_0_gram24_run0_eq : (box12132_0_gram23_left.bind (run row12132Orientation.signs 9 0x91a7a19771959175517497a175a154a19751)) = box12132_0_gram24_run0 := by decide +kernel

private theorem box12132_0_gram24_run : box12132_0_gram23_left.bind (run row12132Orientation.signs 9 0x91a7a19771959175517497a175a154a19751) = box12132_0_gram24_run0 :=
  box12132_0_gram24_run0_eq

def box12132_0_gram24 : Tree 12 := .close 9 0x91a7a19771959175517497a175a154a19751
private theorem box12132_0_gram24_checked : box12132_0_gram24.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box12132_0_gram24_run (by decide +kernel)

private def box12132_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram23_right.bind (run row12132Orientation.signs 12 0x32512130321053a751a771a52153754153a751a7754154a1))).map Grid.toRows)
private def box12132_0_gram25_run0 : Option (Grid 12) := box12132_0_gram25_run0Rows.map Grid.ofRows
private theorem box12132_0_gram25_run0_eq : (box12132_0_gram23_right.bind (run row12132Orientation.signs 12 0x32512130321053a751a771a52153754153a751a7754154a1)) = box12132_0_gram25_run0 := by decide +kernel

private theorem box12132_0_gram25_run : box12132_0_gram23_right.bind (run row12132Orientation.signs 12 0x32512130321053a751a771a52153754153a751a7754154a1) = box12132_0_gram25_run0 :=
  box12132_0_gram25_run0_eq

def box12132_0_gram25 : Tree 12 := .close 12 0x32512130321053a751a771a52153754153a751a7754154a1
private theorem box12132_0_gram25_checked : box12132_0_gram25.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box12132_0_gram25_run (by decide +kernel)

def box12132_0_gram23 : Tree 12 := .split 1 0x91a4 1 5 (60501890045611) box12132_0_gram24 box12132_0_gram25
private theorem box12132_0_gram23_checked : box12132_0_gram23.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box12132_0_gram23_run box12132_0_gram23_left_eq box12132_0_gram23_right_eq box12132_0_gram24_checked box12132_0_gram25_checked

private def box12132_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram22_right.bind (run row12132Orientation.signs 10 0x97a1973171a993a791a4a19493a1975191a4a371))).map Grid.toRows)
private def box12132_0_gram26_run0 : Option (Grid 12) := box12132_0_gram26_run0Rows.map Grid.ofRows
private theorem box12132_0_gram26_run0_eq : (box12132_0_gram22_right.bind (run row12132Orientation.signs 10 0x97a1973171a993a791a4a19493a1975191a4a371)) = box12132_0_gram26_run0 := by decide +kernel

private theorem box12132_0_gram26_run : box12132_0_gram22_right.bind (run row12132Orientation.signs 10 0x97a1973171a993a791a4a19493a1975191a4a371) = box12132_0_gram26_run0 :=
  box12132_0_gram26_run0_eq

def box12132_0_gram26 : Tree 12 := .close 10 0x97a1973171a993a791a4a19493a1975191a4a371
private theorem box12132_0_gram26_checked : box12132_0_gram26.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box12132_0_gram26_run (by decide +kernel)

def box12132_0_gram22 : Tree 12 := .split 0 0x0 1 10 (81041264451234) box12132_0_gram23 box12132_0_gram26
private theorem box12132_0_gram22_checked : box12132_0_gram22.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box12132_0_gram22_run box12132_0_gram22_left_eq box12132_0_gram22_right_eq box12132_0_gram23_checked box12132_0_gram26_checked

private theorem box12132_0_gram27_run : box12132_0_gram21_right.bind (run row12132Orientation.signs 0 0x0) = box12132_0_gram21_right :=
  run_from_zero row12132Orientation.signs 0 box12132_0_gram21_right

private def box12132_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram21_right 0 0 1 10 (81041264451234) false).map Grid.toRows)
private def box12132_0_gram27_left : Option (Grid 12) := box12132_0_gram27_leftRows.map Grid.ofRows
private theorem box12132_0_gram27_left_eq : splitChild? row12132Orientation.signs box12132_0_gram21_right 0 0 1 10 (81041264451234) false = box12132_0_gram27_left := by decide +kernel

private def box12132_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram21_right 0 0 1 10 (81041264451234) true).map Grid.toRows)
private def box12132_0_gram27_right : Option (Grid 12) := box12132_0_gram27_rightRows.map Grid.ofRows
private theorem box12132_0_gram27_right_eq : splitChild? row12132Orientation.signs box12132_0_gram21_right 0 0 1 10 (81041264451234) true = box12132_0_gram27_right := by decide +kernel

private def box12132_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram27_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_0_gram28_run0 : Option (Grid 12) := box12132_0_gram28_run0Rows.map Grid.ofRows
private theorem box12132_0_gram28_run0_eq : (box12132_0_gram27_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_0_gram28_run0 := by decide +kernel

private theorem box12132_0_gram28_run : box12132_0_gram27_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_0_gram28_run0 :=
  box12132_0_gram28_run0_eq

private def box12132_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram28_run0 0 0 1 5 (60501890045611) false).map Grid.toRows)
private def box12132_0_gram28_left : Option (Grid 12) := box12132_0_gram28_leftRows.map Grid.ofRows
private theorem box12132_0_gram28_left_eq : splitChild? row12132Orientation.signs box12132_0_gram28_run0 0 0 1 5 (60501890045611) false = box12132_0_gram28_left := by decide +kernel

private def box12132_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram28_run0 0 0 1 5 (60501890045611) true).map Grid.toRows)
private def box12132_0_gram28_right : Option (Grid 12) := box12132_0_gram28_rightRows.map Grid.ofRows
private theorem box12132_0_gram28_right_eq : splitChild? row12132Orientation.signs box12132_0_gram28_run0 0 0 1 5 (60501890045611) true = box12132_0_gram28_right := by decide +kernel

private def box12132_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram28_left.bind (run row12132Orientation.signs 9 0x91a7a19771959175517497a175a154a19751))).map Grid.toRows)
private def box12132_0_gram29_run0 : Option (Grid 12) := box12132_0_gram29_run0Rows.map Grid.ofRows
private theorem box12132_0_gram29_run0_eq : (box12132_0_gram28_left.bind (run row12132Orientation.signs 9 0x91a7a19771959175517497a175a154a19751)) = box12132_0_gram29_run0 := by decide +kernel

private theorem box12132_0_gram29_run : box12132_0_gram28_left.bind (run row12132Orientation.signs 9 0x91a7a19771959175517497a175a154a19751) = box12132_0_gram29_run0 :=
  box12132_0_gram29_run0_eq

def box12132_0_gram29 : Tree 12 := .close 9 0x91a7a19771959175517497a175a154a19751
private theorem box12132_0_gram29_checked : box12132_0_gram29.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box12132_0_gram29_run (by decide +kernel)

private def box12132_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram28_right.bind (run row12132Orientation.signs 12 0x705275a172a1a25175412130321021a554a151a7754154a1))).map Grid.toRows)
private def box12132_0_gram30_run0 : Option (Grid 12) := box12132_0_gram30_run0Rows.map Grid.ofRows
private theorem box12132_0_gram30_run0_eq : (box12132_0_gram28_right.bind (run row12132Orientation.signs 12 0x705275a172a1a25175412130321021a554a151a7754154a1)) = box12132_0_gram30_run0 := by decide +kernel

private theorem box12132_0_gram30_run : box12132_0_gram28_right.bind (run row12132Orientation.signs 12 0x705275a172a1a25175412130321021a554a151a7754154a1) = box12132_0_gram30_run0 :=
  box12132_0_gram30_run0_eq

def box12132_0_gram30 : Tree 12 := .close 12 0x705275a172a1a25175412130321021a554a151a7754154a1
private theorem box12132_0_gram30_checked : box12132_0_gram30.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box12132_0_gram30_run (by decide +kernel)

def box12132_0_gram28 : Tree 12 := .split 1 0x91a4 1 5 (60501890045611) box12132_0_gram29 box12132_0_gram30
private theorem box12132_0_gram28_checked : box12132_0_gram28.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box12132_0_gram28_run box12132_0_gram28_left_eq box12132_0_gram28_right_eq box12132_0_gram29_checked box12132_0_gram30_checked

private def box12132_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram27_right.bind (run row12132Orientation.signs 8 0x705275a1759171a991a4a194975191a4))).map Grid.toRows)
private def box12132_0_gram31_run0 : Option (Grid 12) := box12132_0_gram31_run0Rows.map Grid.ofRows
private theorem box12132_0_gram31_run0_eq : (box12132_0_gram27_right.bind (run row12132Orientation.signs 8 0x705275a1759171a991a4a194975191a4)) = box12132_0_gram31_run0 := by decide +kernel

private theorem box12132_0_gram31_run : box12132_0_gram27_right.bind (run row12132Orientation.signs 8 0x705275a1759171a991a4a194975191a4) = box12132_0_gram31_run0 :=
  box12132_0_gram31_run0_eq

def box12132_0_gram31 : Tree 12 := .close 8 0x705275a1759171a991a4a194975191a4
private theorem box12132_0_gram31_checked : box12132_0_gram31.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box12132_0_gram31_run (by decide +kernel)

def box12132_0_gram27 : Tree 12 := .split 0 0x0 1 10 (81041264451234) box12132_0_gram28 box12132_0_gram31
private theorem box12132_0_gram27_checked : box12132_0_gram27.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box12132_0_gram27_run box12132_0_gram27_left_eq box12132_0_gram27_right_eq box12132_0_gram28_checked box12132_0_gram31_checked

def box12132_0_gram21 : Tree 12 := .split 0 0x0 3 10 (-108883598559678) box12132_0_gram22 box12132_0_gram27
private theorem box12132_0_gram21_checked : box12132_0_gram21.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box12132_0_gram21_run box12132_0_gram21_left_eq box12132_0_gram21_right_eq box12132_0_gram22_checked box12132_0_gram27_checked

private theorem box12132_0_gram32_run : box12132_0_gram20_right.bind (run row12132Orientation.signs 0 0x0) = box12132_0_gram20_right :=
  run_from_zero row12132Orientation.signs 0 box12132_0_gram20_right

private def box12132_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram20_right 0 0 3 10 (-108883598559678) false).map Grid.toRows)
private def box12132_0_gram32_left : Option (Grid 12) := box12132_0_gram32_leftRows.map Grid.ofRows
private theorem box12132_0_gram32_left_eq : splitChild? row12132Orientation.signs box12132_0_gram20_right 0 0 3 10 (-108883598559678) false = box12132_0_gram32_left := by decide +kernel

private def box12132_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram20_right 0 0 3 10 (-108883598559678) true).map Grid.toRows)
private def box12132_0_gram32_right : Option (Grid 12) := box12132_0_gram32_rightRows.map Grid.ofRows
private theorem box12132_0_gram32_right_eq : splitChild? row12132Orientation.signs box12132_0_gram20_right 0 0 3 10 (-108883598559678) true = box12132_0_gram32_right := by decide +kernel

private theorem box12132_0_gram33_run : box12132_0_gram32_left.bind (run row12132Orientation.signs 0 0x0) = box12132_0_gram32_left :=
  run_from_zero row12132Orientation.signs 0 box12132_0_gram32_left

private def box12132_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram32_left 0 0 1 10 (81041264451234) false).map Grid.toRows)
private def box12132_0_gram33_left : Option (Grid 12) := box12132_0_gram33_leftRows.map Grid.ofRows
private theorem box12132_0_gram33_left_eq : splitChild? row12132Orientation.signs box12132_0_gram32_left 0 0 1 10 (81041264451234) false = box12132_0_gram33_left := by decide +kernel

private def box12132_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram32_left 0 0 1 10 (81041264451234) true).map Grid.toRows)
private def box12132_0_gram33_right : Option (Grid 12) := box12132_0_gram33_rightRows.map Grid.ofRows
private theorem box12132_0_gram33_right_eq : splitChild? row12132Orientation.signs box12132_0_gram32_left 0 0 1 10 (81041264451234) true = box12132_0_gram33_right := by decide +kernel

private def box12132_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram33_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5))).map Grid.toRows)
private def box12132_0_gram34_run0 : Option (Grid 12) := box12132_0_gram34_run0Rows.map Grid.ofRows
private theorem box12132_0_gram34_run0_eq : (box12132_0_gram33_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5)) = box12132_0_gram34_run0 := by decide +kernel

private theorem box12132_0_gram34_run : box12132_0_gram33_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5) = box12132_0_gram34_run0 :=
  box12132_0_gram34_run0_eq

private def box12132_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram34_run0 0 0 1 5 (156272176045501) false).map Grid.toRows)
private def box12132_0_gram34_left : Option (Grid 12) := box12132_0_gram34_leftRows.map Grid.ofRows
private theorem box12132_0_gram34_left_eq : splitChild? row12132Orientation.signs box12132_0_gram34_run0 0 0 1 5 (156272176045501) false = box12132_0_gram34_left := by decide +kernel

private def box12132_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram34_run0 0 0 1 5 (156272176045501) true).map Grid.toRows)
private def box12132_0_gram34_right : Option (Grid 12) := box12132_0_gram34_rightRows.map Grid.ofRows
private theorem box12132_0_gram34_right_eq : splitChild? row12132Orientation.signs box12132_0_gram34_run0 0 0 1 5 (156272176045501) true = box12132_0_gram34_right := by decide +kernel

private def box12132_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram34_left.bind (run row12132Orientation.signs 12 0x4273724343a24271a2514251723121304210321021a5a251))).map Grid.toRows)
private def box12132_0_gram35_run0 : Option (Grid 12) := box12132_0_gram35_run0Rows.map Grid.ofRows
private theorem box12132_0_gram35_run0_eq : (box12132_0_gram34_left.bind (run row12132Orientation.signs 12 0x4273724343a24271a2514251723121304210321021a5a251)) = box12132_0_gram35_run0 := by decide +kernel

private theorem box12132_0_gram35_run : box12132_0_gram34_left.bind (run row12132Orientation.signs 12 0x4273724343a24271a2514251723121304210321021a5a251) = box12132_0_gram35_run0 :=
  box12132_0_gram35_run0_eq

def box12132_0_gram35 : Tree 12 := .close 12 0x4273724343a24271a2514251723121304210321021a5a251
private theorem box12132_0_gram35_checked : box12132_0_gram35.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box12132_0_gram35_run (by decide +kernel)

private def box12132_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram34_right.bind (run row12132Orientation.signs 8 0x21a5a285a85121308210321081a52153))).map Grid.toRows)
private def box12132_0_gram36_run0 : Option (Grid 12) := box12132_0_gram36_run0Rows.map Grid.ofRows
private theorem box12132_0_gram36_run0_eq : (box12132_0_gram34_right.bind (run row12132Orientation.signs 8 0x21a5a285a85121308210321081a52153)) = box12132_0_gram36_run0 := by decide +kernel

private theorem box12132_0_gram36_run : box12132_0_gram34_right.bind (run row12132Orientation.signs 8 0x21a5a285a85121308210321081a52153) = box12132_0_gram36_run0 :=
  box12132_0_gram36_run0_eq

def box12132_0_gram36 : Tree 12 := .close 8 0x21a5a285a85121308210321081a52153
private theorem box12132_0_gram36_checked : box12132_0_gram36.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box12132_0_gram36_run (by decide +kernel)

def box12132_0_gram34 : Tree 12 := .split 5 0x213032102130321021a5 1 5 (156272176045501) box12132_0_gram35 box12132_0_gram36
private theorem box12132_0_gram34_checked : box12132_0_gram34.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram33_left = true :=
  Tree.checkToFrom_split_eq box12132_0_gram34_run box12132_0_gram34_left_eq box12132_0_gram34_right_eq box12132_0_gram35_checked box12132_0_gram36_checked

private def box12132_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram33_right.bind (run row12132Orientation.signs 17 0x917591a4a19475a3513297a1a37153212130321053a721a591a4a194759191a4a371))).map Grid.toRows)
private def box12132_0_gram37_run0 : Option (Grid 12) := box12132_0_gram37_run0Rows.map Grid.ofRows
private theorem box12132_0_gram37_run0_eq : (box12132_0_gram33_right.bind (run row12132Orientation.signs 17 0x917591a4a19475a3513297a1a37153212130321053a721a591a4a194759191a4a371)) = box12132_0_gram37_run0 := by decide +kernel

private theorem box12132_0_gram37_run : box12132_0_gram33_right.bind (run row12132Orientation.signs 17 0x917591a4a19475a3513297a1a37153212130321053a721a591a4a194759191a4a371) = box12132_0_gram37_run0 :=
  box12132_0_gram37_run0_eq

def box12132_0_gram37 : Tree 12 := .close 17 0x917591a4a19475a3513297a1a37153212130321053a721a591a4a194759191a4a371
private theorem box12132_0_gram37_checked : box12132_0_gram37.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box12132_0_gram37_run (by decide +kernel)

def box12132_0_gram33 : Tree 12 := .split 0 0x0 1 10 (81041264451234) box12132_0_gram34 box12132_0_gram37
private theorem box12132_0_gram33_checked : box12132_0_gram33.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram32_left = true :=
  Tree.checkToFrom_split_eq box12132_0_gram33_run box12132_0_gram33_left_eq box12132_0_gram33_right_eq box12132_0_gram34_checked box12132_0_gram37_checked

private def box12132_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram32_right.bind (run row12132Orientation.signs 1 0x93a7))).map Grid.toRows)
private def box12132_0_gram38_run0 : Option (Grid 12) := box12132_0_gram38_run0Rows.map Grid.ofRows
private theorem box12132_0_gram38_run0_eq : (box12132_0_gram32_right.bind (run row12132Orientation.signs 1 0x93a7)) = box12132_0_gram38_run0 := by decide +kernel

private theorem box12132_0_gram38_run : box12132_0_gram32_right.bind (run row12132Orientation.signs 1 0x93a7) = box12132_0_gram38_run0 :=
  box12132_0_gram38_run0_eq

private def box12132_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram38_run0 0 0 1 10 (81041264451234) false).map Grid.toRows)
private def box12132_0_gram38_left : Option (Grid 12) := box12132_0_gram38_leftRows.map Grid.ofRows
private theorem box12132_0_gram38_left_eq : splitChild? row12132Orientation.signs box12132_0_gram38_run0 0 0 1 10 (81041264451234) false = box12132_0_gram38_left := by decide +kernel

private def box12132_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram38_run0 0 0 1 10 (81041264451234) true).map Grid.toRows)
private def box12132_0_gram38_right : Option (Grid 12) := box12132_0_gram38_rightRows.map Grid.ofRows
private theorem box12132_0_gram38_right_eq : splitChild? row12132Orientation.signs box12132_0_gram38_run0 0 0 1 10 (81041264451234) true = box12132_0_gram38_right := by decide +kernel

private def box12132_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram38_left.bind (run row12132Orientation.signs 3 0x2130321021a5))).map Grid.toRows)
private def box12132_0_gram39_run0 : Option (Grid 12) := box12132_0_gram39_run0Rows.map Grid.ofRows
private theorem box12132_0_gram39_run0_eq : (box12132_0_gram38_left.bind (run row12132Orientation.signs 3 0x2130321021a5)) = box12132_0_gram39_run0 := by decide +kernel

private theorem box12132_0_gram39_run : box12132_0_gram38_left.bind (run row12132Orientation.signs 3 0x2130321021a5) = box12132_0_gram39_run0 :=
  box12132_0_gram39_run0_eq

private def box12132_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram39_run0 0 0 1 5 (156272176045501) false).map Grid.toRows)
private def box12132_0_gram39_left : Option (Grid 12) := box12132_0_gram39_leftRows.map Grid.ofRows
private theorem box12132_0_gram39_left_eq : splitChild? row12132Orientation.signs box12132_0_gram39_run0 0 0 1 5 (156272176045501) false = box12132_0_gram39_left := by decide +kernel

private def box12132_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_0_gram39_run0 0 0 1 5 (156272176045501) true).map Grid.toRows)
private def box12132_0_gram39_right : Option (Grid 12) := box12132_0_gram39_rightRows.map Grid.ofRows
private theorem box12132_0_gram39_right_eq : splitChild? row12132Orientation.signs box12132_0_gram39_run0 0 0 1 5 (156272176045501) true = box12132_0_gram39_right := by decide +kernel

private def box12132_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram39_left.bind (run row12132Orientation.signs 7 0xa251a231a3212130321021a5a251))).map Grid.toRows)
private def box12132_0_gram40_run0 : Option (Grid 12) := box12132_0_gram40_run0Rows.map Grid.ofRows
private theorem box12132_0_gram40_run0_eq : (box12132_0_gram39_left.bind (run row12132Orientation.signs 7 0xa251a231a3212130321021a5a251)) = box12132_0_gram40_run0 := by decide +kernel

private theorem box12132_0_gram40_run : box12132_0_gram39_left.bind (run row12132Orientation.signs 7 0xa251a231a3212130321021a5a251) = box12132_0_gram40_run0 :=
  box12132_0_gram40_run0_eq

def box12132_0_gram40 : Tree 12 := .close 7 0xa251a231a3212130321021a5a251
private theorem box12132_0_gram40_checked : box12132_0_gram40.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box12132_0_gram40_run (by decide +kernel)

private def box12132_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram39_right.bind (run row12132Orientation.signs 5 0xa152a231213032102153))).map Grid.toRows)
private def box12132_0_gram41_run0 : Option (Grid 12) := box12132_0_gram41_run0Rows.map Grid.ofRows
private theorem box12132_0_gram41_run0_eq : (box12132_0_gram39_right.bind (run row12132Orientation.signs 5 0xa152a231213032102153)) = box12132_0_gram41_run0 := by decide +kernel

private theorem box12132_0_gram41_run : box12132_0_gram39_right.bind (run row12132Orientation.signs 5 0xa152a231213032102153) = box12132_0_gram41_run0 :=
  box12132_0_gram41_run0_eq

def box12132_0_gram41 : Tree 12 := .close 5 0xa152a231213032102153
private theorem box12132_0_gram41_checked : box12132_0_gram41.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box12132_0_gram41_run (by decide +kernel)

def box12132_0_gram39 : Tree 12 := .split 3 0x2130321021a5 1 5 (156272176045501) box12132_0_gram40 box12132_0_gram41
private theorem box12132_0_gram39_checked : box12132_0_gram39.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram38_left = true :=
  Tree.checkToFrom_split_eq box12132_0_gram39_run box12132_0_gram39_left_eq box12132_0_gram39_right_eq box12132_0_gram40_checked box12132_0_gram41_checked

private def box12132_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_0_gram38_right.bind (run row12132Orientation.signs 21 0x7532759153917291329192319210321093a791a4a19497a193a190312130321021a591a4a19493a191a4))).map Grid.toRows)
private def box12132_0_gram42_run0 : Option (Grid 12) := box12132_0_gram42_run0Rows.map Grid.ofRows
private theorem box12132_0_gram42_run0_eq : (box12132_0_gram38_right.bind (run row12132Orientation.signs 21 0x7532759153917291329192319210321093a791a4a19497a193a190312130321021a591a4a19493a191a4)) = box12132_0_gram42_run0 := by decide +kernel

private theorem box12132_0_gram42_run : box12132_0_gram38_right.bind (run row12132Orientation.signs 21 0x7532759153917291329192319210321093a791a4a19497a193a190312130321021a591a4a19493a191a4) = box12132_0_gram42_run0 :=
  box12132_0_gram42_run0_eq

def box12132_0_gram42 : Tree 12 := .close 21 0x7532759153917291329192319210321093a791a4a19497a193a190312130321021a591a4a19493a191a4
private theorem box12132_0_gram42_checked : box12132_0_gram42.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box12132_0_gram42_run (by decide +kernel)

def box12132_0_gram38 : Tree 12 := .split 1 0x93a7 1 10 (81041264451234) box12132_0_gram39 box12132_0_gram42
private theorem box12132_0_gram38_checked : box12132_0_gram38.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram32_right = true :=
  Tree.checkToFrom_split_eq box12132_0_gram38_run box12132_0_gram38_left_eq box12132_0_gram38_right_eq box12132_0_gram39_checked box12132_0_gram42_checked

def box12132_0_gram32 : Tree 12 := .split 0 0x0 3 10 (-108883598559678) box12132_0_gram33 box12132_0_gram38
private theorem box12132_0_gram32_checked : box12132_0_gram32.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box12132_0_gram32_run box12132_0_gram32_left_eq box12132_0_gram32_right_eq box12132_0_gram33_checked box12132_0_gram38_checked

def box12132_0_gram20 : Tree 12 := .split 0 0x0 1 5 (108387033045556) box12132_0_gram21 box12132_0_gram32
private theorem box12132_0_gram20_checked : box12132_0_gram20.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12132_0_gram20_run box12132_0_gram20_left_eq box12132_0_gram20_right_eq box12132_0_gram21_checked box12132_0_gram32_checked

def box12132_0_gram0 : Tree 12 := .split 8 0x2130a19491a4a19491a4a19440315120 1 5 (12616747045667) box12132_0_gram1 box12132_0_gram20
private theorem box12132_0_gram0_checked : box12132_0_gram0.checkToFrom row12132Orientation.signs (fun _ => false) box12132_0_start = true :=
  Tree.checkToFrom_split_eq box12132_0_gram0_run box12132_0_gram0_left_eq box12132_0_gram0_right_eq box12132_0_gram1_checked box12132_0_gram20_checked

def box12132_0 : CoherenceTree 12 := .box box12132_0_gram0

theorem box12132_0_checked : box12132_0.withAngles row12132Pattern row12132Orientation.signs row12132Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12132Pattern) (s := row12132Orientation.signs) (cuts := row12132Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12132_0_gram0)
    box12132_0_start_eq box12132_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
