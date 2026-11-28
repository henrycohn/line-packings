module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273))).map Grid.toRows)
private def box27686_30_gram2_run0 : Option (Grid 12) := box27686_30_gram2_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2_run0_eq : (box27686_30_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273)) = box27686_30_gram2_run0 := by decide +kernel

private theorem box27686_30_gram2_run : box27686_30_gram1_left.bind (run row27686Orientation.signs 2 0x75a3a273) = box27686_30_gram2_run0 :=
  box27686_30_gram2_run0_eq

private def box27686_30_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2_run0 0 0 1 7 (-119695255824787) false).map Grid.toRows)
private def box27686_30_gram2_left : Option (Grid 12) := box27686_30_gram2_leftRows.map Grid.ofRows
private theorem box27686_30_gram2_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2_run0 0 0 1 7 (-119695255824787) false = box27686_30_gram2_left := by decide +kernel

private def box27686_30_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2_run0 0 0 1 7 (-119695255824787) true).map Grid.toRows)
private def box27686_30_gram2_right : Option (Grid 12) := box27686_30_gram2_rightRows.map Grid.ofRows
private theorem box27686_30_gram2_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2_run0 0 0 1 7 (-119695255824787) true = box27686_30_gram2_right := by decide +kernel

private def box27686_30_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27686_30_gram3_run0 : Option (Grid 12) := box27686_30_gram3_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3_run0_eq : (box27686_30_gram2_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_30_gram3_run0 := by decide +kernel

private theorem box27686_30_gram3_run : box27686_30_gram2_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_30_gram3_run0 :=
  box27686_30_gram3_run0_eq

private def box27686_30_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3_run0 0 0 1 10 (119695255824787) false).map Grid.toRows)
private def box27686_30_gram3_left : Option (Grid 12) := box27686_30_gram3_leftRows.map Grid.ofRows
private theorem box27686_30_gram3_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3_run0 0 0 1 10 (119695255824787) false = box27686_30_gram3_left := by decide +kernel

private def box27686_30_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3_run0 0 0 1 10 (119695255824787) true).map Grid.toRows)
private def box27686_30_gram3_right : Option (Grid 12) := box27686_30_gram3_rightRows.map Grid.ofRows
private theorem box27686_30_gram3_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3_run0 0 0 1 10 (119695255824787) true = box27686_30_gram3_right := by decide +kernel

private theorem box27686_30_gram4_run : box27686_30_gram3_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3_left

private def box27686_30_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3_left 0 0 1 7 (-164604697760380) false).map Grid.toRows)
private def box27686_30_gram4_left : Option (Grid 12) := box27686_30_gram4_leftRows.map Grid.ofRows
private theorem box27686_30_gram4_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3_left 0 0 1 7 (-164604697760380) false = box27686_30_gram4_left := by decide +kernel

private def box27686_30_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3_left 0 0 1 7 (-164604697760380) true).map Grid.toRows)
private def box27686_30_gram4_right : Option (Grid 12) := box27686_30_gram4_rightRows.map Grid.ofRows
private theorem box27686_30_gram4_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3_left 0 0 1 7 (-164604697760380) true = box27686_30_gram4_right := by decide +kernel

private def box27686_30_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram4_left.bind (run row27686Orientation.signs 1 0x3170))).map Grid.toRows)
private def box27686_30_gram5_run0 : Option (Grid 12) := box27686_30_gram5_run0Rows.map Grid.ofRows
private theorem box27686_30_gram5_run0_eq : (box27686_30_gram4_left.bind (run row27686Orientation.signs 1 0x3170)) = box27686_30_gram5_run0 := by decide +kernel

private theorem box27686_30_gram5_run : box27686_30_gram4_left.bind (run row27686Orientation.signs 1 0x3170) = box27686_30_gram5_run0 :=
  box27686_30_gram5_run0_eq

def box27686_30_gram5 : Tree 12 := .close 1 0x3170
private theorem box27686_30_gram5_checked : box27686_30_gram5.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram4_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram5_run (by decide +kernel)

private theorem box27686_30_gram6_run : box27686_30_gram4_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram4_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram4_right

private def box27686_30_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram4_right 0 0 1 10 (74785813889194) false).map Grid.toRows)
private def box27686_30_gram6_left : Option (Grid 12) := box27686_30_gram6_leftRows.map Grid.ofRows
private theorem box27686_30_gram6_left_eq : splitChild? row27686Orientation.signs box27686_30_gram4_right 0 0 1 10 (74785813889194) false = box27686_30_gram6_left := by decide +kernel

private def box27686_30_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram4_right 0 0 1 10 (74785813889194) true).map Grid.toRows)
private def box27686_30_gram6_right : Option (Grid 12) := box27686_30_gram6_rightRows.map Grid.ofRows
private theorem box27686_30_gram6_right_eq : splitChild? row27686Orientation.signs box27686_30_gram4_right 0 0 1 10 (74785813889194) true = box27686_30_gram6_right := by decide +kernel

private def box27686_30_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram6_left.bind (run row27686Orientation.signs 9 0x734143919173974191749731734143a7a471))).map Grid.toRows)
private def box27686_30_gram7_run0 : Option (Grid 12) := box27686_30_gram7_run0Rows.map Grid.ofRows
private theorem box27686_30_gram7_run0_eq : (box27686_30_gram6_left.bind (run row27686Orientation.signs 9 0x734143919173974191749731734143a7a471)) = box27686_30_gram7_run0 := by decide +kernel

private theorem box27686_30_gram7_run : box27686_30_gram6_left.bind (run row27686Orientation.signs 9 0x734143919173974191749731734143a7a471) = box27686_30_gram7_run0 :=
  box27686_30_gram7_run0_eq

def box27686_30_gram7 : Tree 12 := .close 9 0x734143919173974191749731734143a7a471
private theorem box27686_30_gram7_checked : box27686_30_gram7.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram6_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram7_run (by decide +kernel)

private def box27686_30_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram6_right.bind (run row27686Orientation.signs 11 0x41734391917397409741917497317031734143a7a471))).map Grid.toRows)
private def box27686_30_gram8_run0 : Option (Grid 12) := box27686_30_gram8_run0Rows.map Grid.ofRows
private theorem box27686_30_gram8_run0_eq : (box27686_30_gram6_right.bind (run row27686Orientation.signs 11 0x41734391917397409741917497317031734143a7a471)) = box27686_30_gram8_run0 := by decide +kernel

private theorem box27686_30_gram8_run : box27686_30_gram6_right.bind (run row27686Orientation.signs 11 0x41734391917397409741917497317031734143a7a471) = box27686_30_gram8_run0 :=
  box27686_30_gram8_run0_eq

def box27686_30_gram8 : Tree 12 := .close 11 0x41734391917397409741917497317031734143a7a471
private theorem box27686_30_gram8_checked : box27686_30_gram8.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram6_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram8_run (by decide +kernel)

def box27686_30_gram6 : Tree 12 := .split 0 0x0 1 10 (74785813889194) box27686_30_gram7 box27686_30_gram8
private theorem box27686_30_gram6_checked : box27686_30_gram6.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram4_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram6_run box27686_30_gram6_left_eq box27686_30_gram6_right_eq box27686_30_gram7_checked box27686_30_gram8_checked

def box27686_30_gram4 : Tree 12 := .split 0 0x0 1 7 (-164604697760380) box27686_30_gram5 box27686_30_gram6
private theorem box27686_30_gram4_checked : box27686_30_gram4.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram4_run box27686_30_gram4_left_eq box27686_30_gram4_right_eq box27686_30_gram5_checked box27686_30_gram6_checked

private theorem box27686_30_gram9_run : box27686_30_gram3_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3_right

private def box27686_30_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3_right 0 0 1 7 (-164604697760380) false).map Grid.toRows)
private def box27686_30_gram9_left : Option (Grid 12) := box27686_30_gram9_leftRows.map Grid.ofRows
private theorem box27686_30_gram9_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3_right 0 0 1 7 (-164604697760380) false = box27686_30_gram9_left := by decide +kernel

private def box27686_30_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3_right 0 0 1 7 (-164604697760380) true).map Grid.toRows)
private def box27686_30_gram9_right : Option (Grid 12) := box27686_30_gram9_rightRows.map Grid.ofRows
private theorem box27686_30_gram9_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3_right 0 0 1 7 (-164604697760380) true = box27686_30_gram9_right := by decide +kernel

private def box27686_30_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram9_left.bind (run row27686Orientation.signs 1 0x3170))).map Grid.toRows)
private def box27686_30_gram10_run0 : Option (Grid 12) := box27686_30_gram10_run0Rows.map Grid.ofRows
private theorem box27686_30_gram10_run0_eq : (box27686_30_gram9_left.bind (run row27686Orientation.signs 1 0x3170)) = box27686_30_gram10_run0 := by decide +kernel

private theorem box27686_30_gram10_run : box27686_30_gram9_left.bind (run row27686Orientation.signs 1 0x3170) = box27686_30_gram10_run0 :=
  box27686_30_gram10_run0_eq

def box27686_30_gram10 : Tree 12 := .close 1 0x3170
private theorem box27686_30_gram10_checked : box27686_30_gram10.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram9_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram10_run (by decide +kernel)

private def box27686_30_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram9_right.bind (run row27686Orientation.signs 2 0xa0737341))).map Grid.toRows)
private def box27686_30_gram11_run0 : Option (Grid 12) := box27686_30_gram11_run0Rows.map Grid.ofRows
private theorem box27686_30_gram11_run0_eq : (box27686_30_gram9_right.bind (run row27686Orientation.signs 2 0xa0737341)) = box27686_30_gram11_run0 := by decide +kernel

private theorem box27686_30_gram11_run : box27686_30_gram9_right.bind (run row27686Orientation.signs 2 0xa0737341) = box27686_30_gram11_run0 :=
  box27686_30_gram11_run0_eq

private def box27686_30_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram11_run0 0 0 1 10 (164071365192079) false).map Grid.toRows)
private def box27686_30_gram11_left : Option (Grid 12) := box27686_30_gram11_leftRows.map Grid.ofRows
private theorem box27686_30_gram11_left_eq : splitChild? row27686Orientation.signs box27686_30_gram11_run0 0 0 1 10 (164071365192079) false = box27686_30_gram11_left := by decide +kernel

private def box27686_30_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram11_run0 0 0 1 10 (164071365192079) true).map Grid.toRows)
private def box27686_30_gram11_right : Option (Grid 12) := box27686_30_gram11_rightRows.map Grid.ofRows
private theorem box27686_30_gram11_right_eq : splitChild? row27686Orientation.signs box27686_30_gram11_run0 0 0 1 10 (164071365192079) true = box27686_30_gram11_right := by decide +kernel

private def box27686_30_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram11_left.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471))).map Grid.toRows)
private def box27686_30_gram12_run0 : Option (Grid 12) := box27686_30_gram12_run0Rows.map Grid.ofRows
private theorem box27686_30_gram12_run0_eq : (box27686_30_gram11_left.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471)) = box27686_30_gram12_run0 := by decide +kernel

private theorem box27686_30_gram12_run : box27686_30_gram11_left.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471) = box27686_30_gram12_run0 :=
  box27686_30_gram12_run0_eq

def box27686_30_gram12 : Tree 12 := .close 5 0x7341437575a154a1a471
private theorem box27686_30_gram12_checked : box27686_30_gram12.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram11_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram12_run (by decide +kernel)

private def box27686_30_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram11_right.bind (run row27686Orientation.signs 1 0x30a1))).map Grid.toRows)
private def box27686_30_gram13_run0 : Option (Grid 12) := box27686_30_gram13_run0Rows.map Grid.ofRows
private theorem box27686_30_gram13_run0_eq : (box27686_30_gram11_right.bind (run row27686Orientation.signs 1 0x30a1)) = box27686_30_gram13_run0 := by decide +kernel

private theorem box27686_30_gram13_run : box27686_30_gram11_right.bind (run row27686Orientation.signs 1 0x30a1) = box27686_30_gram13_run0 :=
  box27686_30_gram13_run0_eq

def box27686_30_gram13 : Tree 12 := .close 1 0x30a1
private theorem box27686_30_gram13_checked : box27686_30_gram13.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram11_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram13_run (by decide +kernel)

def box27686_30_gram11 : Tree 12 := .split 2 0xa0737341 1 10 (164071365192079) box27686_30_gram12 box27686_30_gram13
private theorem box27686_30_gram11_checked : box27686_30_gram11.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram9_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram11_run box27686_30_gram11_left_eq box27686_30_gram11_right_eq box27686_30_gram12_checked box27686_30_gram13_checked

def box27686_30_gram9 : Tree 12 := .split 0 0x0 1 7 (-164604697760380) box27686_30_gram10 box27686_30_gram11
private theorem box27686_30_gram9_checked : box27686_30_gram9.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram9_run box27686_30_gram9_left_eq box27686_30_gram9_right_eq box27686_30_gram10_checked box27686_30_gram11_checked

def box27686_30_gram3 : Tree 12 := .split 1 0x9174 1 10 (119695255824787) box27686_30_gram4 box27686_30_gram9
private theorem box27686_30_gram3_checked : box27686_30_gram3.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3_run box27686_30_gram3_left_eq box27686_30_gram3_right_eq box27686_30_gram4_checked box27686_30_gram9_checked

private theorem box27686_30_gram14_run : box27686_30_gram2_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2_right

private def box27686_30_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2_right 0 0 1 10 (119695255824787) false).map Grid.toRows)
private def box27686_30_gram14_left : Option (Grid 12) := box27686_30_gram14_leftRows.map Grid.ofRows
private theorem box27686_30_gram14_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2_right 0 0 1 10 (119695255824787) false = box27686_30_gram14_left := by decide +kernel

private def box27686_30_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2_right 0 0 1 10 (119695255824787) true).map Grid.toRows)
private def box27686_30_gram14_right : Option (Grid 12) := box27686_30_gram14_rightRows.map Grid.ofRows
private theorem box27686_30_gram14_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2_right 0 0 1 10 (119695255824787) true = box27686_30_gram14_right := by decide +kernel

private theorem box27686_30_gram15_run : box27686_30_gram14_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram14_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram14_left

private def box27686_30_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram14_left 0 0 3 7 (-118970632285730) false).map Grid.toRows)
private def box27686_30_gram15_left : Option (Grid 12) := box27686_30_gram15_leftRows.map Grid.ofRows
private theorem box27686_30_gram15_left_eq : splitChild? row27686Orientation.signs box27686_30_gram14_left 0 0 3 7 (-118970632285730) false = box27686_30_gram15_left := by decide +kernel

private def box27686_30_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram14_left 0 0 3 7 (-118970632285730) true).map Grid.toRows)
private def box27686_30_gram15_right : Option (Grid 12) := box27686_30_gram15_rightRows.map Grid.ofRows
private theorem box27686_30_gram15_right_eq : splitChild? row27686Orientation.signs box27686_30_gram14_left 0 0 3 7 (-118970632285730) true = box27686_30_gram15_right := by decide +kernel

private def box27686_30_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram15_left.bind (run row27686Orientation.signs 2 0x73417183))).map Grid.toRows)
private def box27686_30_gram16_run0 : Option (Grid 12) := box27686_30_gram16_run0Rows.map Grid.ofRows
private theorem box27686_30_gram16_run0_eq : (box27686_30_gram15_left.bind (run row27686Orientation.signs 2 0x73417183)) = box27686_30_gram16_run0 := by decide +kernel

private theorem box27686_30_gram16_run : box27686_30_gram15_left.bind (run row27686Orientation.signs 2 0x73417183) = box27686_30_gram16_run0 :=
  box27686_30_gram16_run0_eq

def box27686_30_gram16 : Tree 12 := .close 2 0x73417183
private theorem box27686_30_gram16_checked : box27686_30_gram16.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram15_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram16_run (by decide +kernel)

private theorem box27686_30_gram17_run : box27686_30_gram15_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram15_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram15_right

private def box27686_30_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram15_right 0 0 1 7 (-74785813889195) false).map Grid.toRows)
private def box27686_30_gram17_left : Option (Grid 12) := box27686_30_gram17_leftRows.map Grid.ofRows
private theorem box27686_30_gram17_left_eq : splitChild? row27686Orientation.signs box27686_30_gram15_right 0 0 1 7 (-74785813889195) false = box27686_30_gram17_left := by decide +kernel

private def box27686_30_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram15_right 0 0 1 7 (-74785813889195) true).map Grid.toRows)
private def box27686_30_gram17_right : Option (Grid 12) := box27686_30_gram17_rightRows.map Grid.ofRows
private theorem box27686_30_gram17_right_eq : splitChild? row27686Orientation.signs box27686_30_gram15_right 0 0 1 7 (-74785813889195) true = box27686_30_gram17_right := by decide +kernel

private def box27686_30_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram17_left.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_30_gram18_run0 : Option (Grid 12) := box27686_30_gram18_run0Rows.map Grid.ofRows
private theorem box27686_30_gram18_run0_eq : (box27686_30_gram17_left.bind (run row27686Orientation.signs 1 0x8731)) = box27686_30_gram18_run0 := by decide +kernel

private theorem box27686_30_gram18_run : box27686_30_gram17_left.bind (run row27686Orientation.signs 1 0x8731) = box27686_30_gram18_run0 :=
  box27686_30_gram18_run0_eq

private def box27686_30_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram18_run0 0 0 1 10 (74785813889194) false).map Grid.toRows)
private def box27686_30_gram18_left : Option (Grid 12) := box27686_30_gram18_leftRows.map Grid.ofRows
private theorem box27686_30_gram18_left_eq : splitChild? row27686Orientation.signs box27686_30_gram18_run0 0 0 1 10 (74785813889194) false = box27686_30_gram18_left := by decide +kernel

private def box27686_30_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram18_run0 0 0 1 10 (74785813889194) true).map Grid.toRows)
private def box27686_30_gram18_right : Option (Grid 12) := box27686_30_gram18_rightRows.map Grid.ofRows
private theorem box27686_30_gram18_right_eq : splitChild? row27686Orientation.signs box27686_30_gram18_run0 0 0 1 10 (74785813889194) true = box27686_30_gram18_right := by decide +kernel

private def box27686_30_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram18_left.bind (run row27686Orientation.signs 5 0x734184a743a787a1a471))).map Grid.toRows)
private def box27686_30_gram19_run0 : Option (Grid 12) := box27686_30_gram19_run0Rows.map Grid.ofRows
private theorem box27686_30_gram19_run0_eq : (box27686_30_gram18_left.bind (run row27686Orientation.signs 5 0x734184a743a787a1a471)) = box27686_30_gram19_run0 := by decide +kernel

private theorem box27686_30_gram19_run : box27686_30_gram18_left.bind (run row27686Orientation.signs 5 0x734184a743a787a1a471) = box27686_30_gram19_run0 :=
  box27686_30_gram19_run0_eq

private def box27686_30_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram19_run0 0 0 1 7 (-97240534856991) false).map Grid.toRows)
private def box27686_30_gram19_left : Option (Grid 12) := box27686_30_gram19_leftRows.map Grid.ofRows
private theorem box27686_30_gram19_left_eq : splitChild? row27686Orientation.signs box27686_30_gram19_run0 0 0 1 7 (-97240534856991) false = box27686_30_gram19_left := by decide +kernel

private def box27686_30_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram19_run0 0 0 1 7 (-97240534856991) true).map Grid.toRows)
private def box27686_30_gram19_right : Option (Grid 12) := box27686_30_gram19_rightRows.map Grid.ofRows
private theorem box27686_30_gram19_right_eq : splitChild? row27686Orientation.signs box27686_30_gram19_run0 0 0 1 7 (-97240534856991) true = box27686_30_gram19_right := by decide +kernel

private def box27686_30_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram19_left.bind (run row27686Orientation.signs 6 0x807380438471437173417031))).map Grid.toRows)
private def box27686_30_gram20_run0 : Option (Grid 12) := box27686_30_gram20_run0Rows.map Grid.ofRows
private theorem box27686_30_gram20_run0_eq : (box27686_30_gram19_left.bind (run row27686Orientation.signs 6 0x807380438471437173417031)) = box27686_30_gram20_run0 := by decide +kernel

private theorem box27686_30_gram20_run : box27686_30_gram19_left.bind (run row27686Orientation.signs 6 0x807380438471437173417031) = box27686_30_gram20_run0 :=
  box27686_30_gram20_run0_eq

def box27686_30_gram20 : Tree 12 := .close 6 0x807380438471437173417031
private theorem box27686_30_gram20_checked : box27686_30_gram20.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram19_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram20_run (by decide +kernel)

private def box27686_30_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram19_right.bind (run row27686Orientation.signs 4 0x9173914343717341))).map Grid.toRows)
private def box27686_30_gram21_run0 : Option (Grid 12) := box27686_30_gram21_run0Rows.map Grid.ofRows
private theorem box27686_30_gram21_run0_eq : (box27686_30_gram19_right.bind (run row27686Orientation.signs 4 0x9173914343717341)) = box27686_30_gram21_run0 := by decide +kernel

private theorem box27686_30_gram21_run : box27686_30_gram19_right.bind (run row27686Orientation.signs 4 0x9173914343717341) = box27686_30_gram21_run0 :=
  box27686_30_gram21_run0_eq

def box27686_30_gram21 : Tree 12 := .close 4 0x9173914343717341
private theorem box27686_30_gram21_checked : box27686_30_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram19_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram21_run (by decide +kernel)

def box27686_30_gram19 : Tree 12 := .split 5 0x734184a743a787a1a471 1 7 (-97240534856991) box27686_30_gram20 box27686_30_gram21
private theorem box27686_30_gram19_checked : box27686_30_gram19.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram18_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram19_run box27686_30_gram19_left_eq box27686_30_gram19_right_eq box27686_30_gram20_checked box27686_30_gram21_checked

private theorem box27686_30_gram22_run : box27686_30_gram18_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram18_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram18_right

private def box27686_30_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram18_right 0 0 1 10 (97240534856990) false).map Grid.toRows)
private def box27686_30_gram22_left : Option (Grid 12) := box27686_30_gram22_leftRows.map Grid.ofRows
private theorem box27686_30_gram22_left_eq : splitChild? row27686Orientation.signs box27686_30_gram18_right 0 0 1 10 (97240534856990) false = box27686_30_gram22_left := by decide +kernel

private def box27686_30_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram18_right 0 0 1 10 (97240534856990) true).map Grid.toRows)
private def box27686_30_gram22_right : Option (Grid 12) := box27686_30_gram22_rightRows.map Grid.ofRows
private theorem box27686_30_gram22_right_eq : splitChild? row27686Orientation.signs box27686_30_gram18_right 0 0 1 10 (97240534856990) true = box27686_30_gram22_right := by decide +kernel

private def box27686_30_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram22_left.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471))).map Grid.toRows)
private def box27686_30_gram23_run0 : Option (Grid 12) := box27686_30_gram23_run0Rows.map Grid.ofRows
private theorem box27686_30_gram23_run0_eq : (box27686_30_gram22_left.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471)) = box27686_30_gram23_run0 := by decide +kernel

private theorem box27686_30_gram23_run : box27686_30_gram22_left.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471) = box27686_30_gram23_run0 :=
  box27686_30_gram23_run0_eq

def box27686_30_gram23 : Tree 12 := .close 5 0x7341437575a154a1a471
private theorem box27686_30_gram23_checked : box27686_30_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram22_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram23_run (by decide +kernel)

private def box27686_30_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram22_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471))).map Grid.toRows)
private def box27686_30_gram24_run0 : Option (Grid 12) := box27686_30_gram24_run0Rows.map Grid.ofRows
private theorem box27686_30_gram24_run0_eq : (box27686_30_gram22_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471)) = box27686_30_gram24_run0 := by decide +kernel

private theorem box27686_30_gram24_run : box27686_30_gram22_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471) = box27686_30_gram24_run0 :=
  box27686_30_gram24_run0_eq

def box27686_30_gram24 : Tree 12 := .close 5 0x7341437575a154a1a471
private theorem box27686_30_gram24_checked : box27686_30_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram22_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram24_run (by decide +kernel)

def box27686_30_gram22 : Tree 12 := .split 0 0x0 1 10 (97240534856990) box27686_30_gram23 box27686_30_gram24
private theorem box27686_30_gram22_checked : box27686_30_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram18_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram22_run box27686_30_gram22_left_eq box27686_30_gram22_right_eq box27686_30_gram23_checked box27686_30_gram24_checked

def box27686_30_gram18 : Tree 12 := .split 1 0x8731 1 10 (74785813889194) box27686_30_gram19 box27686_30_gram22
private theorem box27686_30_gram18_checked : box27686_30_gram18.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram17_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram18_run box27686_30_gram18_left_eq box27686_30_gram18_right_eq box27686_30_gram19_checked box27686_30_gram22_checked

private theorem box27686_30_gram25_run : box27686_30_gram17_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram17_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram17_right

private def box27686_30_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram17_right 0 0 1 10 (74785813889194) false).map Grid.toRows)
private def box27686_30_gram25_left : Option (Grid 12) := box27686_30_gram25_leftRows.map Grid.ofRows
private theorem box27686_30_gram25_left_eq : splitChild? row27686Orientation.signs box27686_30_gram17_right 0 0 1 10 (74785813889194) false = box27686_30_gram25_left := by decide +kernel

private def box27686_30_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram17_right 0 0 1 10 (74785813889194) true).map Grid.toRows)
private def box27686_30_gram25_right : Option (Grid 12) := box27686_30_gram25_rightRows.map Grid.ofRows
private theorem box27686_30_gram25_right_eq : splitChild? row27686Orientation.signs box27686_30_gram17_right 0 0 1 10 (74785813889194) true = box27686_30_gram25_right := by decide +kernel

private def box27686_30_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram25_left.bind (run row27686Orientation.signs 22 0x21a7a2532130321021a7a2532130321021a7a2532130321021a7a25321303210213032102130321021a7a371))).map Grid.toRows)
private def box27686_30_gram26_run0 : Option (Grid 12) := box27686_30_gram26_run0Rows.map Grid.ofRows
private theorem box27686_30_gram26_run0_eq : (box27686_30_gram25_left.bind (run row27686Orientation.signs 22 0x21a7a2532130321021a7a2532130321021a7a2532130321021a7a25321303210213032102130321021a7a371)) = box27686_30_gram26_run0 := by decide +kernel

private theorem box27686_30_gram26_run : box27686_30_gram25_left.bind (run row27686Orientation.signs 22 0x21a7a2532130321021a7a2532130321021a7a2532130321021a7a25321303210213032102130321021a7a371) = box27686_30_gram26_run0 :=
  box27686_30_gram26_run0_eq

private def box27686_30_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram26_run0 0 0 3 7 (-95507434287037) false).map Grid.toRows)
private def box27686_30_gram26_left : Option (Grid 12) := box27686_30_gram26_leftRows.map Grid.ofRows
private theorem box27686_30_gram26_left_eq : splitChild? row27686Orientation.signs box27686_30_gram26_run0 0 0 3 7 (-95507434287037) false = box27686_30_gram26_left := by decide +kernel

private def box27686_30_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram26_run0 0 0 3 7 (-95507434287037) true).map Grid.toRows)
private def box27686_30_gram26_right : Option (Grid 12) := box27686_30_gram26_rightRows.map Grid.ofRows
private theorem box27686_30_gram26_right_eq : splitChild? row27686Orientation.signs box27686_30_gram26_run0 0 0 3 7 (-95507434287037) true = box27686_30_gram26_right := by decide +kernel

private def box27686_30_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram26_left.bind (run row27686Orientation.signs 3 0x734171324371))).map Grid.toRows)
private def box27686_30_gram27_run0 : Option (Grid 12) := box27686_30_gram27_run0Rows.map Grid.ofRows
private theorem box27686_30_gram27_run0_eq : (box27686_30_gram26_left.bind (run row27686Orientation.signs 3 0x734171324371)) = box27686_30_gram27_run0 := by decide +kernel

private theorem box27686_30_gram27_run : box27686_30_gram26_left.bind (run row27686Orientation.signs 3 0x734171324371) = box27686_30_gram27_run0 :=
  box27686_30_gram27_run0_eq

def box27686_30_gram27 : Tree 12 := .close 3 0x734171324371
private theorem box27686_30_gram27_checked : box27686_30_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram26_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram27_run (by decide +kernel)

private def box27686_30_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram26_right.bind (run row27686Orientation.signs 10 0x7321217021303210217371327032703121303210))).map Grid.toRows)
private def box27686_30_gram28_run0 : Option (Grid 12) := box27686_30_gram28_run0Rows.map Grid.ofRows
private theorem box27686_30_gram28_run0_eq : (box27686_30_gram26_right.bind (run row27686Orientation.signs 10 0x7321217021303210217371327032703121303210)) = box27686_30_gram28_run0 := by decide +kernel

private theorem box27686_30_gram28_run : box27686_30_gram26_right.bind (run row27686Orientation.signs 10 0x7321217021303210217371327032703121303210) = box27686_30_gram28_run0 :=
  box27686_30_gram28_run0_eq

def box27686_30_gram28 : Tree 12 := .close 10 0x7321217021303210217371327032703121303210
private theorem box27686_30_gram28_checked : box27686_30_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram26_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram28_run (by decide +kernel)

def box27686_30_gram26 : Tree 12 := .split 22 0x21a7a2532130321021a7a2532130321021a7a2532130321021a7a25321303210213032102130321021a7a371 3 7 (-95507434287037) box27686_30_gram27 box27686_30_gram28
private theorem box27686_30_gram26_checked : box27686_30_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram25_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram26_run box27686_30_gram26_left_eq box27686_30_gram26_right_eq box27686_30_gram27_checked box27686_30_gram28_checked

private def box27686_30_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram25_right.bind (run row27686Orientation.signs 9 0x21303270703232707031734171a3a3714371))).map Grid.toRows)
private def box27686_30_gram29_run0 : Option (Grid 12) := box27686_30_gram29_run0Rows.map Grid.ofRows
private theorem box27686_30_gram29_run0_eq : (box27686_30_gram25_right.bind (run row27686Orientation.signs 9 0x21303270703232707031734171a3a3714371)) = box27686_30_gram29_run0 := by decide +kernel

private theorem box27686_30_gram29_run : box27686_30_gram25_right.bind (run row27686Orientation.signs 9 0x21303270703232707031734171a3a3714371) = box27686_30_gram29_run0 :=
  box27686_30_gram29_run0_eq

private def box27686_30_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram29_run0 0 0 1 10 (96992024858556) false).map Grid.toRows)
private def box27686_30_gram29_left : Option (Grid 12) := box27686_30_gram29_leftRows.map Grid.ofRows
private theorem box27686_30_gram29_left_eq : splitChild? row27686Orientation.signs box27686_30_gram29_run0 0 0 1 10 (96992024858556) false = box27686_30_gram29_left := by decide +kernel

private def box27686_30_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram29_run0 0 0 1 10 (96992024858556) true).map Grid.toRows)
private def box27686_30_gram29_right : Option (Grid 12) := box27686_30_gram29_rightRows.map Grid.ofRows
private theorem box27686_30_gram29_right_eq : splitChild? row27686Orientation.signs box27686_30_gram29_run0 0 0 1 10 (96992024858556) true = box27686_30_gram29_right := by decide +kernel

private def box27686_30_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram29_left.bind (run row27686Orientation.signs 31 0x7310713270323271734170317321213032102173713221303210217321303210217373412130321021a771a3a253a37143712130321021a771a353a1a371))).map Grid.toRows)
private def box27686_30_gram30_run0 : Option (Grid 12) := box27686_30_gram30_run0Rows.map Grid.ofRows
private theorem box27686_30_gram30_run0_eq : (box27686_30_gram29_left.bind (run row27686Orientation.signs 31 0x7310713270323271734170317321213032102173713221303210217321303210217373412130321021a771a3a253a37143712130321021a771a353a1a371)) = box27686_30_gram30_run0 := by decide +kernel

private theorem box27686_30_gram30_run : box27686_30_gram29_left.bind (run row27686Orientation.signs 31 0x7310713270323271734170317321213032102173713221303210217321303210217373412130321021a771a3a253a37143712130321021a771a353a1a371) = box27686_30_gram30_run0 :=
  box27686_30_gram30_run0_eq

def box27686_30_gram30 : Tree 12 := .close 31 0x7310713270323271734170317321213032102173713221303210217321303210217373412130321021a771a3a253a37143712130321021a771a353a1a371
private theorem box27686_30_gram30_checked : box27686_30_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram29_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram30_run (by decide +kernel)

private def box27686_30_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram29_right.bind (run row27686Orientation.signs 2 0x734171a3))).map Grid.toRows)
private def box27686_30_gram31_run0 : Option (Grid 12) := box27686_30_gram31_run0Rows.map Grid.ofRows
private theorem box27686_30_gram31_run0_eq : (box27686_30_gram29_right.bind (run row27686Orientation.signs 2 0x734171a3)) = box27686_30_gram31_run0 := by decide +kernel

private theorem box27686_30_gram31_run : box27686_30_gram29_right.bind (run row27686Orientation.signs 2 0x734171a3) = box27686_30_gram31_run0 :=
  box27686_30_gram31_run0_eq

def box27686_30_gram31 : Tree 12 := .close 2 0x734171a3
private theorem box27686_30_gram31_checked : box27686_30_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram29_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram31_run (by decide +kernel)

def box27686_30_gram29 : Tree 12 := .split 9 0x21303270703232707031734171a3a3714371 1 10 (96992024858556) box27686_30_gram30 box27686_30_gram31
private theorem box27686_30_gram29_checked : box27686_30_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram29_run box27686_30_gram29_left_eq box27686_30_gram29_right_eq box27686_30_gram30_checked box27686_30_gram31_checked

def box27686_30_gram25 : Tree 12 := .split 0 0x0 1 10 (74785813889194) box27686_30_gram26 box27686_30_gram29
private theorem box27686_30_gram25_checked : box27686_30_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram17_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram25_run box27686_30_gram25_left_eq box27686_30_gram25_right_eq box27686_30_gram26_checked box27686_30_gram29_checked

def box27686_30_gram17 : Tree 12 := .split 0 0x0 1 7 (-74785813889195) box27686_30_gram18 box27686_30_gram25
private theorem box27686_30_gram17_checked : box27686_30_gram17.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram15_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram17_run box27686_30_gram17_left_eq box27686_30_gram17_right_eq box27686_30_gram18_checked box27686_30_gram25_checked

def box27686_30_gram15 : Tree 12 := .split 0 0x0 3 7 (-118970632285730) box27686_30_gram16 box27686_30_gram17
private theorem box27686_30_gram15_checked : box27686_30_gram15.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram14_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram15_run box27686_30_gram15_left_eq box27686_30_gram15_right_eq box27686_30_gram16_checked box27686_30_gram17_checked

private def box27686_30_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram14_right.bind (run row27686Orientation.signs 10 0x5473754375a154714371734171a3a17373a1a371))).map Grid.toRows)
private def box27686_30_gram32_run0 : Option (Grid 12) := box27686_30_gram32_run0Rows.map Grid.ofRows
private theorem box27686_30_gram32_run0_eq : (box27686_30_gram14_right.bind (run row27686Orientation.signs 10 0x5473754375a154714371734171a3a17373a1a371)) = box27686_30_gram32_run0 := by decide +kernel

private theorem box27686_30_gram32_run : box27686_30_gram14_right.bind (run row27686Orientation.signs 10 0x5473754375a154714371734171a3a17373a1a371) = box27686_30_gram32_run0 :=
  box27686_30_gram32_run0_eq

def box27686_30_gram32 : Tree 12 := .close 10 0x5473754375a154714371734171a3a17373a1a371
private theorem box27686_30_gram32_checked : box27686_30_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram14_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram32_run (by decide +kernel)

def box27686_30_gram14 : Tree 12 := .split 0 0x0 1 10 (119695255824787) box27686_30_gram15 box27686_30_gram32
private theorem box27686_30_gram14_checked : box27686_30_gram14.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram14_run box27686_30_gram14_left_eq box27686_30_gram14_right_eq box27686_30_gram15_checked box27686_30_gram32_checked

def box27686_30_gram2 : Tree 12 := .split 2 0x75a3a273 1 7 (-119695255824787) box27686_30_gram3 box27686_30_gram14
theorem box27686_30_gram2_checked : box27686_30_gram2.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2_run box27686_30_gram2_left_eq box27686_30_gram2_right_eq box27686_30_gram3_checked box27686_30_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
