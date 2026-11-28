module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273))).map Grid.toRows)
private def box27686_31_gram2_run0 : Option (Grid 12) := box27686_31_gram2_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2_run0_eq : (box27686_31_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273)) = box27686_31_gram2_run0 := by decide +kernel

private theorem box27686_31_gram2_run : box27686_31_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273) = box27686_31_gram2_run0 :=
  box27686_31_gram2_run0_eq

private def box27686_31_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2_run0 0 0 1 7 (-120062480888715) false).map Grid.toRows)
private def box27686_31_gram2_left : Option (Grid 12) := box27686_31_gram2_leftRows.map Grid.ofRows
private theorem box27686_31_gram2_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2_run0 0 0 1 7 (-120062480888715) false = box27686_31_gram2_left := by decide +kernel

private def box27686_31_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2_run0 0 0 1 7 (-120062480888715) true).map Grid.toRows)
private def box27686_31_gram2_right : Option (Grid 12) := box27686_31_gram2_rightRows.map Grid.ofRows
private theorem box27686_31_gram2_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2_run0 0 0 1 7 (-120062480888715) true = box27686_31_gram2_right := by decide +kernel

private def box27686_31_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27686_31_gram3_run0 : Option (Grid 12) := box27686_31_gram3_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3_run0_eq : (box27686_31_gram2_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_31_gram3_run0 := by decide +kernel

private theorem box27686_31_gram3_run : box27686_31_gram2_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_31_gram3_run0 :=
  box27686_31_gram3_run0_eq

private def box27686_31_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3_run0 0 0 1 10 (120062480888714) false).map Grid.toRows)
private def box27686_31_gram3_left : Option (Grid 12) := box27686_31_gram3_leftRows.map Grid.ofRows
private theorem box27686_31_gram3_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3_run0 0 0 1 10 (120062480888714) false = box27686_31_gram3_left := by decide +kernel

private def box27686_31_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3_run0 0 0 1 10 (120062480888714) true).map Grid.toRows)
private def box27686_31_gram3_right : Option (Grid 12) := box27686_31_gram3_rightRows.map Grid.ofRows
private theorem box27686_31_gram3_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3_run0 0 0 1 10 (120062480888714) true = box27686_31_gram3_right := by decide +kernel

private theorem box27686_31_gram4_run : box27686_31_gram3_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3_left

private def box27686_31_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3_left 0 0 1 7 (-164880669269077) false).map Grid.toRows)
private def box27686_31_gram4_left : Option (Grid 12) := box27686_31_gram4_leftRows.map Grid.ofRows
private theorem box27686_31_gram4_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3_left 0 0 1 7 (-164880669269077) false = box27686_31_gram4_left := by decide +kernel

private def box27686_31_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3_left 0 0 1 7 (-164880669269077) true).map Grid.toRows)
private def box27686_31_gram4_right : Option (Grid 12) := box27686_31_gram4_rightRows.map Grid.ofRows
private theorem box27686_31_gram4_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3_left 0 0 1 7 (-164880669269077) true = box27686_31_gram4_right := by decide +kernel

private def box27686_31_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram4_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_31_gram5_run0 : Option (Grid 12) := box27686_31_gram5_run0Rows.map Grid.ofRows
private theorem box27686_31_gram5_run0_eq : (box27686_31_gram4_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_31_gram5_run0 := by decide +kernel

private theorem box27686_31_gram5_run : box27686_31_gram4_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_31_gram5_run0 :=
  box27686_31_gram5_run0_eq

def box27686_31_gram5 : Tree 12 := .close 1 0x7210
private theorem box27686_31_gram5_checked : box27686_31_gram5.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram4_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram5_run (by decide +kernel)

private theorem box27686_31_gram6_run : box27686_31_gram4_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram4_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram4_right

private def box27686_31_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram4_right 0 0 1 10 (75244292508352) false).map Grid.toRows)
private def box27686_31_gram6_left : Option (Grid 12) := box27686_31_gram6_leftRows.map Grid.ofRows
private theorem box27686_31_gram6_left_eq : splitChild? row27686Orientation.signs box27686_31_gram4_right 0 0 1 10 (75244292508352) false = box27686_31_gram6_left := by decide +kernel

private def box27686_31_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram4_right 0 0 1 10 (75244292508352) true).map Grid.toRows)
private def box27686_31_gram6_right : Option (Grid 12) := box27686_31_gram6_rightRows.map Grid.ofRows
private theorem box27686_31_gram6_right_eq : splitChild? row27686Orientation.signs box27686_31_gram4_right 0 0 1 10 (75244292508352) true = box27686_31_gram6_right := by decide +kernel

private def box27686_31_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram6_left.bind (run row27686Orientation.signs 13 0x4173439191739740974191739741917497317031734143a7a471))).map Grid.toRows)
private def box27686_31_gram7_run0 : Option (Grid 12) := box27686_31_gram7_run0Rows.map Grid.ofRows
private theorem box27686_31_gram7_run0_eq : (box27686_31_gram6_left.bind (run row27686Orientation.signs 13 0x4173439191739740974191739741917497317031734143a7a471)) = box27686_31_gram7_run0 := by decide +kernel

private theorem box27686_31_gram7_run : box27686_31_gram6_left.bind (run row27686Orientation.signs 13 0x4173439191739740974191739741917497317031734143a7a471) = box27686_31_gram7_run0 :=
  box27686_31_gram7_run0_eq

def box27686_31_gram7 : Tree 12 := .close 13 0x4173439191739740974191739741917497317031734143a7a471
private theorem box27686_31_gram7_checked : box27686_31_gram7.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram6_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram7_run (by decide +kernel)

private def box27686_31_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram6_right.bind (run row27686Orientation.signs 2 0x43a7a471))).map Grid.toRows)
private def box27686_31_gram8_run0 : Option (Grid 12) := box27686_31_gram8_run0Rows.map Grid.ofRows
private theorem box27686_31_gram8_run0_eq : (box27686_31_gram6_right.bind (run row27686Orientation.signs 2 0x43a7a471)) = box27686_31_gram8_run0 := by decide +kernel

private theorem box27686_31_gram8_run : box27686_31_gram6_right.bind (run row27686Orientation.signs 2 0x43a7a471) = box27686_31_gram8_run0 :=
  box27686_31_gram8_run0_eq

private def box27686_31_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram8_run0 0 0 1 7 (-142471575078896) false).map Grid.toRows)
private def box27686_31_gram8_left : Option (Grid 12) := box27686_31_gram8_leftRows.map Grid.ofRows
private theorem box27686_31_gram8_left_eq : splitChild? row27686Orientation.signs box27686_31_gram8_run0 0 0 1 7 (-142471575078896) false = box27686_31_gram8_left := by decide +kernel

private def box27686_31_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram8_run0 0 0 1 7 (-142471575078896) true).map Grid.toRows)
private def box27686_31_gram8_right : Option (Grid 12) := box27686_31_gram8_rightRows.map Grid.ofRows
private theorem box27686_31_gram8_right_eq : splitChild? row27686Orientation.signs box27686_31_gram8_run0 0 0 1 7 (-142471575078896) true = box27686_31_gram8_right := by decide +kernel

private def box27686_31_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram8_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_31_gram9_run0 : Option (Grid 12) := box27686_31_gram9_run0Rows.map Grid.ofRows
private theorem box27686_31_gram9_run0_eq : (box27686_31_gram8_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_31_gram9_run0 := by decide +kernel

private theorem box27686_31_gram9_run : box27686_31_gram8_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_31_gram9_run0 :=
  box27686_31_gram9_run0_eq

def box27686_31_gram9 : Tree 12 := .close 3 0x714343717341
private theorem box27686_31_gram9_checked : box27686_31_gram9.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram8_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram9_run (by decide +kernel)

private def box27686_31_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram8_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_31_gram10_run0 : Option (Grid 12) := box27686_31_gram10_run0Rows.map Grid.ofRows
private theorem box27686_31_gram10_run0_eq : (box27686_31_gram8_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_31_gram10_run0 := by decide +kernel

private theorem box27686_31_gram10_run : box27686_31_gram8_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_31_gram10_run0 :=
  box27686_31_gram10_run0_eq

def box27686_31_gram10 : Tree 12 := .close 3 0x714343717341
private theorem box27686_31_gram10_checked : box27686_31_gram10.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram8_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram10_run (by decide +kernel)

def box27686_31_gram8 : Tree 12 := .split 2 0x43a7a471 1 7 (-142471575078896) box27686_31_gram9 box27686_31_gram10
private theorem box27686_31_gram8_checked : box27686_31_gram8.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram6_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram8_run box27686_31_gram8_left_eq box27686_31_gram8_right_eq box27686_31_gram9_checked box27686_31_gram10_checked

def box27686_31_gram6 : Tree 12 := .split 0 0x0 1 10 (75244292508352) box27686_31_gram7 box27686_31_gram8
private theorem box27686_31_gram6_checked : box27686_31_gram6.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram4_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram6_run box27686_31_gram6_left_eq box27686_31_gram6_right_eq box27686_31_gram7_checked box27686_31_gram8_checked

def box27686_31_gram4 : Tree 12 := .split 0 0x0 1 7 (-164880669269077) box27686_31_gram5 box27686_31_gram6
private theorem box27686_31_gram4_checked : box27686_31_gram4.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram4_run box27686_31_gram4_left_eq box27686_31_gram4_right_eq box27686_31_gram5_checked box27686_31_gram6_checked

private theorem box27686_31_gram11_run : box27686_31_gram3_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3_right

private def box27686_31_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3_right 0 0 1 10 (164880669269076) false).map Grid.toRows)
private def box27686_31_gram11_left : Option (Grid 12) := box27686_31_gram11_leftRows.map Grid.ofRows
private theorem box27686_31_gram11_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3_right 0 0 1 10 (164880669269076) false = box27686_31_gram11_left := by decide +kernel

private def box27686_31_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3_right 0 0 1 10 (164880669269076) true).map Grid.toRows)
private def box27686_31_gram11_right : Option (Grid 12) := box27686_31_gram11_rightRows.map Grid.ofRows
private theorem box27686_31_gram11_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3_right 0 0 1 10 (164880669269076) true = box27686_31_gram11_right := by decide +kernel

private theorem box27686_31_gram12_run : box27686_31_gram11_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram11_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram11_left

private def box27686_31_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram11_left 0 0 1 7 (-164880669269077) false).map Grid.toRows)
private def box27686_31_gram12_left : Option (Grid 12) := box27686_31_gram12_leftRows.map Grid.ofRows
private theorem box27686_31_gram12_left_eq : splitChild? row27686Orientation.signs box27686_31_gram11_left 0 0 1 7 (-164880669269077) false = box27686_31_gram12_left := by decide +kernel

private def box27686_31_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram11_left 0 0 1 7 (-164880669269077) true).map Grid.toRows)
private def box27686_31_gram12_right : Option (Grid 12) := box27686_31_gram12_rightRows.map Grid.ofRows
private theorem box27686_31_gram12_right_eq : splitChild? row27686Orientation.signs box27686_31_gram11_left 0 0 1 7 (-164880669269077) true = box27686_31_gram12_right := by decide +kernel

private def box27686_31_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram12_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_31_gram13_run0 : Option (Grid 12) := box27686_31_gram13_run0Rows.map Grid.ofRows
private theorem box27686_31_gram13_run0_eq : (box27686_31_gram12_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_31_gram13_run0 := by decide +kernel

private theorem box27686_31_gram13_run : box27686_31_gram12_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_31_gram13_run0 :=
  box27686_31_gram13_run0_eq

def box27686_31_gram13 : Tree 12 := .close 1 0x7210
private theorem box27686_31_gram13_checked : box27686_31_gram13.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram12_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram13_run (by decide +kernel)

private def box27686_31_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram12_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341))).map Grid.toRows)
private def box27686_31_gram14_run0 : Option (Grid 12) := box27686_31_gram14_run0Rows.map Grid.ofRows
private theorem box27686_31_gram14_run0_eq : (box27686_31_gram12_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341)) = box27686_31_gram14_run0 := by decide +kernel

private theorem box27686_31_gram14_run : box27686_31_gram12_right.bind (run row27686Orientation.signs 6 0x7341437575a154a1a4717341) = box27686_31_gram14_run0 :=
  box27686_31_gram14_run0_eq

def box27686_31_gram14 : Tree 12 := .close 6 0x7341437575a154a1a4717341
private theorem box27686_31_gram14_checked : box27686_31_gram14.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram12_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram14_run (by decide +kernel)

def box27686_31_gram12 : Tree 12 := .split 0 0x0 1 7 (-164880669269077) box27686_31_gram13 box27686_31_gram14
private theorem box27686_31_gram12_checked : box27686_31_gram12.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram11_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram12_run box27686_31_gram12_left_eq box27686_31_gram12_right_eq box27686_31_gram13_checked box27686_31_gram14_checked

private def box27686_31_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram11_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_31_gram15_run0 : Option (Grid 12) := box27686_31_gram15_run0Rows.map Grid.ofRows
private theorem box27686_31_gram15_run0_eq : (box27686_31_gram11_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_31_gram15_run0 := by decide +kernel

private theorem box27686_31_gram15_run : box27686_31_gram11_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_31_gram15_run0 :=
  box27686_31_gram15_run0_eq

def box27686_31_gram15 : Tree 12 := .close 1 0xa031
private theorem box27686_31_gram15_checked : box27686_31_gram15.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram11_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram15_run (by decide +kernel)

def box27686_31_gram11 : Tree 12 := .split 0 0x0 1 10 (164880669269076) box27686_31_gram12 box27686_31_gram15
private theorem box27686_31_gram11_checked : box27686_31_gram11.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram11_run box27686_31_gram11_left_eq box27686_31_gram11_right_eq box27686_31_gram12_checked box27686_31_gram15_checked

def box27686_31_gram3 : Tree 12 := .split 1 0x9174 1 10 (120062480888714) box27686_31_gram4 box27686_31_gram11
private theorem box27686_31_gram3_checked : box27686_31_gram3.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3_run box27686_31_gram3_left_eq box27686_31_gram3_right_eq box27686_31_gram4_checked box27686_31_gram11_checked

private theorem box27686_31_gram16_run : box27686_31_gram2_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2_right

private def box27686_31_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2_right 0 0 1 10 (120062480888714) false).map Grid.toRows)
private def box27686_31_gram16_left : Option (Grid 12) := box27686_31_gram16_leftRows.map Grid.ofRows
private theorem box27686_31_gram16_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2_right 0 0 1 10 (120062480888714) false = box27686_31_gram16_left := by decide +kernel

private def box27686_31_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2_right 0 0 1 10 (120062480888714) true).map Grid.toRows)
private def box27686_31_gram16_right : Option (Grid 12) := box27686_31_gram16_rightRows.map Grid.ofRows
private theorem box27686_31_gram16_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2_right 0 0 1 10 (120062480888714) true = box27686_31_gram16_right := by decide +kernel

private theorem box27686_31_gram17_run : box27686_31_gram16_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram16_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram16_left

private def box27686_31_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram16_left 0 0 3 7 (-118360050340675) false).map Grid.toRows)
private def box27686_31_gram17_left : Option (Grid 12) := box27686_31_gram17_leftRows.map Grid.ofRows
private theorem box27686_31_gram17_left_eq : splitChild? row27686Orientation.signs box27686_31_gram16_left 0 0 3 7 (-118360050340675) false = box27686_31_gram17_left := by decide +kernel

private def box27686_31_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram16_left 0 0 3 7 (-118360050340675) true).map Grid.toRows)
private def box27686_31_gram17_right : Option (Grid 12) := box27686_31_gram17_rightRows.map Grid.ofRows
private theorem box27686_31_gram17_right_eq : splitChild? row27686Orientation.signs box27686_31_gram16_left 0 0 3 7 (-118360050340675) true = box27686_31_gram17_right := by decide +kernel

private def box27686_31_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram17_left.bind (run row27686Orientation.signs 2 0x73417183))).map Grid.toRows)
private def box27686_31_gram18_run0 : Option (Grid 12) := box27686_31_gram18_run0Rows.map Grid.ofRows
private theorem box27686_31_gram18_run0_eq : (box27686_31_gram17_left.bind (run row27686Orientation.signs 2 0x73417183)) = box27686_31_gram18_run0 := by decide +kernel

private theorem box27686_31_gram18_run : box27686_31_gram17_left.bind (run row27686Orientation.signs 2 0x73417183) = box27686_31_gram18_run0 :=
  box27686_31_gram18_run0_eq

def box27686_31_gram18 : Tree 12 := .close 2 0x73417183
private theorem box27686_31_gram18_checked : box27686_31_gram18.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram17_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram18_run (by decide +kernel)

private theorem box27686_31_gram19_run : box27686_31_gram17_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram17_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram17_right

private def box27686_31_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram17_right 0 0 1 7 (-75244292508353) false).map Grid.toRows)
private def box27686_31_gram19_left : Option (Grid 12) := box27686_31_gram19_leftRows.map Grid.ofRows
private theorem box27686_31_gram19_left_eq : splitChild? row27686Orientation.signs box27686_31_gram17_right 0 0 1 7 (-75244292508353) false = box27686_31_gram19_left := by decide +kernel

private def box27686_31_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram17_right 0 0 1 7 (-75244292508353) true).map Grid.toRows)
private def box27686_31_gram19_right : Option (Grid 12) := box27686_31_gram19_rightRows.map Grid.ofRows
private theorem box27686_31_gram19_right_eq : splitChild? row27686Orientation.signs box27686_31_gram17_right 0 0 1 7 (-75244292508353) true = box27686_31_gram19_right := by decide +kernel

private def box27686_31_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram19_left.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_31_gram20_run0 : Option (Grid 12) := box27686_31_gram20_run0Rows.map Grid.ofRows
private theorem box27686_31_gram20_run0_eq : (box27686_31_gram19_left.bind (run row27686Orientation.signs 1 0x8731)) = box27686_31_gram20_run0 := by decide +kernel

private theorem box27686_31_gram20_run : box27686_31_gram19_left.bind (run row27686Orientation.signs 1 0x8731) = box27686_31_gram20_run0 :=
  box27686_31_gram20_run0_eq

private def box27686_31_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram20_run0 0 0 1 10 (75244292508352) false).map Grid.toRows)
private def box27686_31_gram20_left : Option (Grid 12) := box27686_31_gram20_leftRows.map Grid.ofRows
private theorem box27686_31_gram20_left_eq : splitChild? row27686Orientation.signs box27686_31_gram20_run0 0 0 1 10 (75244292508352) false = box27686_31_gram20_left := by decide +kernel

private def box27686_31_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram20_run0 0 0 1 10 (75244292508352) true).map Grid.toRows)
private def box27686_31_gram20_right : Option (Grid 12) := box27686_31_gram20_rightRows.map Grid.ofRows
private theorem box27686_31_gram20_right_eq : splitChild? row27686Orientation.signs box27686_31_gram20_run0 0 0 1 10 (75244292508352) true = box27686_31_gram20_right := by decide +kernel

private def box27686_31_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram20_left.bind (run row27686Orientation.signs 5 0x734184a743a787a1a471))).map Grid.toRows)
private def box27686_31_gram21_run0 : Option (Grid 12) := box27686_31_gram21_run0Rows.map Grid.ofRows
private theorem box27686_31_gram21_run0_eq : (box27686_31_gram20_left.bind (run row27686Orientation.signs 5 0x734184a743a787a1a471)) = box27686_31_gram21_run0 := by decide +kernel

private theorem box27686_31_gram21_run : box27686_31_gram20_left.bind (run row27686Orientation.signs 5 0x734184a743a787a1a471) = box27686_31_gram21_run0 :=
  box27686_31_gram21_run0_eq

private def box27686_31_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram21_run0 0 0 1 7 (-97653386698534) false).map Grid.toRows)
private def box27686_31_gram21_left : Option (Grid 12) := box27686_31_gram21_leftRows.map Grid.ofRows
private theorem box27686_31_gram21_left_eq : splitChild? row27686Orientation.signs box27686_31_gram21_run0 0 0 1 7 (-97653386698534) false = box27686_31_gram21_left := by decide +kernel

private def box27686_31_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram21_run0 0 0 1 7 (-97653386698534) true).map Grid.toRows)
private def box27686_31_gram21_right : Option (Grid 12) := box27686_31_gram21_rightRows.map Grid.ofRows
private theorem box27686_31_gram21_right_eq : splitChild? row27686Orientation.signs box27686_31_gram21_run0 0 0 1 7 (-97653386698534) true = box27686_31_gram21_right := by decide +kernel

private def box27686_31_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram21_left.bind (run row27686Orientation.signs 6 0x807380438471437173417031))).map Grid.toRows)
private def box27686_31_gram22_run0 : Option (Grid 12) := box27686_31_gram22_run0Rows.map Grid.ofRows
private theorem box27686_31_gram22_run0_eq : (box27686_31_gram21_left.bind (run row27686Orientation.signs 6 0x807380438471437173417031)) = box27686_31_gram22_run0 := by decide +kernel

private theorem box27686_31_gram22_run : box27686_31_gram21_left.bind (run row27686Orientation.signs 6 0x807380438471437173417031) = box27686_31_gram22_run0 :=
  box27686_31_gram22_run0_eq

def box27686_31_gram22 : Tree 12 := .close 6 0x807380438471437173417031
private theorem box27686_31_gram22_checked : box27686_31_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram21_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram22_run (by decide +kernel)

private def box27686_31_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram21_right.bind (run row27686Orientation.signs 4 0x9173914343717341))).map Grid.toRows)
private def box27686_31_gram23_run0 : Option (Grid 12) := box27686_31_gram23_run0Rows.map Grid.ofRows
private theorem box27686_31_gram23_run0_eq : (box27686_31_gram21_right.bind (run row27686Orientation.signs 4 0x9173914343717341)) = box27686_31_gram23_run0 := by decide +kernel

private theorem box27686_31_gram23_run : box27686_31_gram21_right.bind (run row27686Orientation.signs 4 0x9173914343717341) = box27686_31_gram23_run0 :=
  box27686_31_gram23_run0_eq

def box27686_31_gram23 : Tree 12 := .close 4 0x9173914343717341
private theorem box27686_31_gram23_checked : box27686_31_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram21_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram23_run (by decide +kernel)

def box27686_31_gram21 : Tree 12 := .split 5 0x734184a743a787a1a471 1 7 (-97653386698534) box27686_31_gram22 box27686_31_gram23
private theorem box27686_31_gram21_checked : box27686_31_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram20_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram21_run box27686_31_gram21_left_eq box27686_31_gram21_right_eq box27686_31_gram22_checked box27686_31_gram23_checked

private def box27686_31_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram20_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_31_gram24_run0 : Option (Grid 12) := box27686_31_gram24_run0Rows.map Grid.ofRows
private theorem box27686_31_gram24_run0_eq : (box27686_31_gram20_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_31_gram24_run0 := by decide +kernel

private theorem box27686_31_gram24_run : box27686_31_gram20_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_31_gram24_run0 :=
  box27686_31_gram24_run0_eq

private def box27686_31_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram24_run0 0 0 1 7 (-97653386698534) false).map Grid.toRows)
private def box27686_31_gram24_left : Option (Grid 12) := box27686_31_gram24_leftRows.map Grid.ofRows
private theorem box27686_31_gram24_left_eq : splitChild? row27686Orientation.signs box27686_31_gram24_run0 0 0 1 7 (-97653386698534) false = box27686_31_gram24_left := by decide +kernel

private def box27686_31_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram24_run0 0 0 1 7 (-97653386698534) true).map Grid.toRows)
private def box27686_31_gram24_right : Option (Grid 12) := box27686_31_gram24_rightRows.map Grid.ofRows
private theorem box27686_31_gram24_right_eq : splitChild? row27686Orientation.signs box27686_31_gram24_run0 0 0 1 7 (-97653386698534) true = box27686_31_gram24_right := by decide +kernel

private def box27686_31_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram24_left.bind (run row27686Orientation.signs 8 0x70537543504354715371437173417031))).map Grid.toRows)
private def box27686_31_gram25_run0 : Option (Grid 12) := box27686_31_gram25_run0Rows.map Grid.ofRows
private theorem box27686_31_gram25_run0_eq : (box27686_31_gram24_left.bind (run row27686Orientation.signs 8 0x70537543504354715371437173417031)) = box27686_31_gram25_run0 := by decide +kernel

private theorem box27686_31_gram25_run : box27686_31_gram24_left.bind (run row27686Orientation.signs 8 0x70537543504354715371437173417031) = box27686_31_gram25_run0 :=
  box27686_31_gram25_run0_eq

def box27686_31_gram25 : Tree 12 := .close 8 0x70537543504354715371437173417031
private theorem box27686_31_gram25_checked : box27686_31_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram24_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram25_run (by decide +kernel)

private def box27686_31_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram24_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341))).map Grid.toRows)
private def box27686_31_gram26_run0 : Option (Grid 12) := box27686_31_gram26_run0Rows.map Grid.ofRows
private theorem box27686_31_gram26_run0_eq : (box27686_31_gram24_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341)) = box27686_31_gram26_run0 := by decide +kernel

private theorem box27686_31_gram26_run : box27686_31_gram24_right.bind (run row27686Orientation.signs 5 0x754375a1547143717341) = box27686_31_gram26_run0 :=
  box27686_31_gram26_run0_eq

def box27686_31_gram26 : Tree 12 := .close 5 0x754375a1547143717341
private theorem box27686_31_gram26_checked : box27686_31_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram24_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram26_run (by decide +kernel)

def box27686_31_gram24 : Tree 12 := .split 1 0x75a1 1 7 (-97653386698534) box27686_31_gram25 box27686_31_gram26
private theorem box27686_31_gram24_checked : box27686_31_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram20_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram24_run box27686_31_gram24_left_eq box27686_31_gram24_right_eq box27686_31_gram25_checked box27686_31_gram26_checked

def box27686_31_gram20 : Tree 12 := .split 1 0x8731 1 10 (75244292508352) box27686_31_gram21 box27686_31_gram24
private theorem box27686_31_gram20_checked : box27686_31_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram19_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram20_run box27686_31_gram20_left_eq box27686_31_gram20_right_eq box27686_31_gram21_checked box27686_31_gram24_checked

private def box27686_31_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram19_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_31_gram27_run0 : Option (Grid 12) := box27686_31_gram27_run0Rows.map Grid.ofRows
private theorem box27686_31_gram27_run0_eq : (box27686_31_gram19_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_31_gram27_run0 := by decide +kernel

private theorem box27686_31_gram27_run : box27686_31_gram19_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_31_gram27_run0 :=
  box27686_31_gram27_run0_eq

private def box27686_31_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram27_run0 0 0 1 10 (75244292508352) false).map Grid.toRows)
private def box27686_31_gram27_left : Option (Grid 12) := box27686_31_gram27_leftRows.map Grid.ofRows
private theorem box27686_31_gram27_left_eq : splitChild? row27686Orientation.signs box27686_31_gram27_run0 0 0 1 10 (75244292508352) false = box27686_31_gram27_left := by decide +kernel

private def box27686_31_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram27_run0 0 0 1 10 (75244292508352) true).map Grid.toRows)
private def box27686_31_gram27_right : Option (Grid 12) := box27686_31_gram27_rightRows.map Grid.ofRows
private theorem box27686_31_gram27_right_eq : splitChild? row27686Orientation.signs box27686_31_gram27_run0 0 0 1 10 (75244292508352) true = box27686_31_gram27_right := by decide +kernel

private def box27686_31_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram27_left.bind (run row27686Orientation.signs 21 0x21a7a2532130321021a7a2532130321021a7a253213032102130321021a7a25332102130321021a7a371))).map Grid.toRows)
private def box27686_31_gram28_run0 : Option (Grid 12) := box27686_31_gram28_run0Rows.map Grid.ofRows
private theorem box27686_31_gram28_run0_eq : (box27686_31_gram27_left.bind (run row27686Orientation.signs 21 0x21a7a2532130321021a7a2532130321021a7a253213032102130321021a7a25332102130321021a7a371)) = box27686_31_gram28_run0 := by decide +kernel

private theorem box27686_31_gram28_run : box27686_31_gram27_left.bind (run row27686Orientation.signs 21 0x21a7a2532130321021a7a2532130321021a7a253213032102130321021a7a25332102130321021a7a371) = box27686_31_gram28_run0 :=
  box27686_31_gram28_run0_eq

private def box27686_31_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram28_run0 0 0 3 7 (-94927271198524) false).map Grid.toRows)
private def box27686_31_gram28_left : Option (Grid 12) := box27686_31_gram28_leftRows.map Grid.ofRows
private theorem box27686_31_gram28_left_eq : splitChild? row27686Orientation.signs box27686_31_gram28_run0 0 0 3 7 (-94927271198524) false = box27686_31_gram28_left := by decide +kernel

private def box27686_31_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram28_run0 0 0 3 7 (-94927271198524) true).map Grid.toRows)
private def box27686_31_gram28_right : Option (Grid 12) := box27686_31_gram28_rightRows.map Grid.ofRows
private theorem box27686_31_gram28_right_eq : splitChild? row27686Orientation.signs box27686_31_gram28_run0 0 0 3 7 (-94927271198524) true = box27686_31_gram28_right := by decide +kernel

private def box27686_31_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram28_left.bind (run row27686Orientation.signs 12 0x734173212130321021a7a273a2537132a371437121303210))).map Grid.toRows)
private def box27686_31_gram29_run0 : Option (Grid 12) := box27686_31_gram29_run0Rows.map Grid.ofRows
private theorem box27686_31_gram29_run0_eq : (box27686_31_gram28_left.bind (run row27686Orientation.signs 12 0x734173212130321021a7a273a2537132a371437121303210)) = box27686_31_gram29_run0 := by decide +kernel

private theorem box27686_31_gram29_run : box27686_31_gram28_left.bind (run row27686Orientation.signs 12 0x734173212130321021a7a273a2537132a371437121303210) = box27686_31_gram29_run0 :=
  box27686_31_gram29_run0_eq

def box27686_31_gram29 : Tree 12 := .close 12 0x734173212130321021a7a273a2537132a371437121303210
private theorem box27686_31_gram29_checked : box27686_31_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram28_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram29_run (by decide +kernel)

private def box27686_31_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram28_right.bind (run row27686Orientation.signs 6 0x327173412130321021737132))).map Grid.toRows)
private def box27686_31_gram30_run0 : Option (Grid 12) := box27686_31_gram30_run0Rows.map Grid.ofRows
private theorem box27686_31_gram30_run0_eq : (box27686_31_gram28_right.bind (run row27686Orientation.signs 6 0x327173412130321021737132)) = box27686_31_gram30_run0 := by decide +kernel

private theorem box27686_31_gram30_run : box27686_31_gram28_right.bind (run row27686Orientation.signs 6 0x327173412130321021737132) = box27686_31_gram30_run0 :=
  box27686_31_gram30_run0_eq

def box27686_31_gram30 : Tree 12 := .close 6 0x327173412130321021737132
private theorem box27686_31_gram30_checked : box27686_31_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram28_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram30_run (by decide +kernel)

def box27686_31_gram28 : Tree 12 := .split 21 0x21a7a2532130321021a7a2532130321021a7a253213032102130321021a7a25332102130321021a7a371 3 7 (-94927271198524) box27686_31_gram29 box27686_31_gram30
private theorem box27686_31_gram28_checked : box27686_31_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram27_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram28_run box27686_31_gram28_left_eq box27686_31_gram28_right_eq box27686_31_gram29_checked box27686_31_gram30_checked

private def box27686_31_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram27_right.bind (run row27686Orientation.signs 8 0x21303270703270313270734171a3a371))).map Grid.toRows)
private def box27686_31_gram31_run0 : Option (Grid 12) := box27686_31_gram31_run0Rows.map Grid.ofRows
private theorem box27686_31_gram31_run0_eq : (box27686_31_gram27_right.bind (run row27686Orientation.signs 8 0x21303270703270313270734171a3a371)) = box27686_31_gram31_run0 := by decide +kernel

private theorem box27686_31_gram31_run : box27686_31_gram27_right.bind (run row27686Orientation.signs 8 0x21303270703270313270734171a3a371) = box27686_31_gram31_run0 :=
  box27686_31_gram31_run0_eq

private def box27686_31_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram31_run0 0 0 1 10 (97019231961088) false).map Grid.toRows)
private def box27686_31_gram31_left : Option (Grid 12) := box27686_31_gram31_leftRows.map Grid.ofRows
private theorem box27686_31_gram31_left_eq : splitChild? row27686Orientation.signs box27686_31_gram31_run0 0 0 1 10 (97019231961088) false = box27686_31_gram31_left := by decide +kernel

private def box27686_31_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram31_run0 0 0 1 10 (97019231961088) true).map Grid.toRows)
private def box27686_31_gram31_right : Option (Grid 12) := box27686_31_gram31_rightRows.map Grid.ofRows
private theorem box27686_31_gram31_right_eq : splitChild? row27686Orientation.signs box27686_31_gram31_run0 0 0 1 10 (97019231961088) true = box27686_31_gram31_right := by decide +kernel

private def box27686_31_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram31_left.bind (run row27686Orientation.signs 28 0x732121303210217371327341213032102173713221303210217321303210217373412130321021a771a3a25353a1a37143712130321021a7))).map Grid.toRows)
private def box27686_31_gram32_run0 : Option (Grid 12) := box27686_31_gram32_run0Rows.map Grid.ofRows
private theorem box27686_31_gram32_run0_eq : (box27686_31_gram31_left.bind (run row27686Orientation.signs 28 0x732121303210217371327341213032102173713221303210217321303210217373412130321021a771a3a25353a1a37143712130321021a7)) = box27686_31_gram32_run0 := by decide +kernel

private theorem box27686_31_gram32_run : box27686_31_gram31_left.bind (run row27686Orientation.signs 28 0x732121303210217371327341213032102173713221303210217321303210217373412130321021a771a3a25353a1a37143712130321021a7) = box27686_31_gram32_run0 :=
  box27686_31_gram32_run0_eq

def box27686_31_gram32 : Tree 12 := .close 28 0x732121303210217371327341213032102173713221303210217321303210217373412130321021a771a3a25353a1a37143712130321021a7
private theorem box27686_31_gram32_checked : box27686_31_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram31_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram32_run (by decide +kernel)

private def box27686_31_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram31_right.bind (run row27686Orientation.signs 2 0x734171a3))).map Grid.toRows)
private def box27686_31_gram33_run0 : Option (Grid 12) := box27686_31_gram33_run0Rows.map Grid.ofRows
private theorem box27686_31_gram33_run0_eq : (box27686_31_gram31_right.bind (run row27686Orientation.signs 2 0x734171a3)) = box27686_31_gram33_run0 := by decide +kernel

private theorem box27686_31_gram33_run : box27686_31_gram31_right.bind (run row27686Orientation.signs 2 0x734171a3) = box27686_31_gram33_run0 :=
  box27686_31_gram33_run0_eq

def box27686_31_gram33 : Tree 12 := .close 2 0x734171a3
private theorem box27686_31_gram33_checked : box27686_31_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram31_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram33_run (by decide +kernel)

def box27686_31_gram31 : Tree 12 := .split 8 0x21303270703270313270734171a3a371 1 10 (97019231961088) box27686_31_gram32 box27686_31_gram33
private theorem box27686_31_gram31_checked : box27686_31_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram31_run box27686_31_gram31_left_eq box27686_31_gram31_right_eq box27686_31_gram32_checked box27686_31_gram33_checked

def box27686_31_gram27 : Tree 12 := .split 1 0x4371 1 10 (75244292508352) box27686_31_gram28 box27686_31_gram31
private theorem box27686_31_gram27_checked : box27686_31_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram19_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram27_run box27686_31_gram27_left_eq box27686_31_gram27_right_eq box27686_31_gram28_checked box27686_31_gram31_checked

def box27686_31_gram19 : Tree 12 := .split 0 0x0 1 7 (-75244292508353) box27686_31_gram20 box27686_31_gram27
private theorem box27686_31_gram19_checked : box27686_31_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram17_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram19_run box27686_31_gram19_left_eq box27686_31_gram19_right_eq box27686_31_gram20_checked box27686_31_gram27_checked

def box27686_31_gram17 : Tree 12 := .split 0 0x0 3 7 (-118360050340675) box27686_31_gram18 box27686_31_gram19
private theorem box27686_31_gram17_checked : box27686_31_gram17.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram16_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram17_run box27686_31_gram17_left_eq box27686_31_gram17_right_eq box27686_31_gram18_checked box27686_31_gram19_checked

private def box27686_31_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram16_right.bind (run row27686Orientation.signs 10 0x5473754375a154714371734171a3a17373a1a371))).map Grid.toRows)
private def box27686_31_gram34_run0 : Option (Grid 12) := box27686_31_gram34_run0Rows.map Grid.ofRows
private theorem box27686_31_gram34_run0_eq : (box27686_31_gram16_right.bind (run row27686Orientation.signs 10 0x5473754375a154714371734171a3a17373a1a371)) = box27686_31_gram34_run0 := by decide +kernel

private theorem box27686_31_gram34_run : box27686_31_gram16_right.bind (run row27686Orientation.signs 10 0x5473754375a154714371734171a3a17373a1a371) = box27686_31_gram34_run0 :=
  box27686_31_gram34_run0_eq

def box27686_31_gram34 : Tree 12 := .close 10 0x5473754375a154714371734171a3a17373a1a371
private theorem box27686_31_gram34_checked : box27686_31_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram16_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram34_run (by decide +kernel)

def box27686_31_gram16 : Tree 12 := .split 0 0x0 1 10 (120062480888714) box27686_31_gram17 box27686_31_gram34
private theorem box27686_31_gram16_checked : box27686_31_gram16.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram16_run box27686_31_gram16_left_eq box27686_31_gram16_right_eq box27686_31_gram17_checked box27686_31_gram34_checked

def box27686_31_gram2 : Tree 12 := .split 2 0x75a3a273 1 7 (-120062480888715) box27686_31_gram3 box27686_31_gram16
theorem box27686_31_gram2_checked : box27686_31_gram2.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2_run box27686_31_gram2_left_eq box27686_31_gram2_right_eq box27686_31_gram3_checked box27686_31_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
