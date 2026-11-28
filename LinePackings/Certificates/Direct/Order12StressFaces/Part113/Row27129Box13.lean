module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27129 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27129_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27129Pattern row27129Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27129_13_start : Option (Grid 12) := box27129_13_startRows.map Grid.ofRows
private theorem box27129_13_start_eq : (some (angleStart row27129Pattern row27129Cuts (208590549928640, 208959985835573))) = box27129_13_start := by decide +kernel

private def box27129_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_start.bind (run row27129Orientation.signs 7 0x649554a350a3a043549190419031))).map Grid.toRows)
private def box27129_13_gram0_run0 : Option (Grid 12) := box27129_13_gram0_run0Rows.map Grid.ofRows
private theorem box27129_13_gram0_run0_eq : (box27129_13_start.bind (run row27129Orientation.signs 7 0x649554a350a3a043549190419031)) = box27129_13_gram0_run0 := by decide +kernel

private theorem box27129_13_gram0_run : box27129_13_start.bind (run row27129Orientation.signs 7 0x649554a350a3a043549190419031) = box27129_13_gram0_run0 :=
  box27129_13_gram0_run0_eq

private def box27129_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram0_run0 0 0 0 6 (118321138968950) false).map Grid.toRows)
private def box27129_13_gram0_left : Option (Grid 12) := box27129_13_gram0_leftRows.map Grid.ofRows
private theorem box27129_13_gram0_left_eq : splitChild? row27129Orientation.signs box27129_13_gram0_run0 0 0 0 6 (118321138968950) false = box27129_13_gram0_left := by decide +kernel

private def box27129_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram0_run0 0 0 0 6 (118321138968950) true).map Grid.toRows)
private def box27129_13_gram0_right : Option (Grid 12) := box27129_13_gram0_rightRows.map Grid.ofRows
private theorem box27129_13_gram0_right_eq : splitChild? row27129Orientation.signs box27129_13_gram0_run0 0 0 0 6 (118321138968950) true = box27129_13_gram0_right := by decide +kernel

private theorem box27129_13_gram1_run : box27129_13_gram0_left.bind (run row27129Orientation.signs 0 0x0) = box27129_13_gram0_left :=
  run_from_zero row27129Orientation.signs 0 box27129_13_gram0_left

private def box27129_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram0_left 0 0 4 6 (-131144320349063) false).map Grid.toRows)
private def box27129_13_gram1_left : Option (Grid 12) := box27129_13_gram1_leftRows.map Grid.ofRows
private theorem box27129_13_gram1_left_eq : splitChild? row27129Orientation.signs box27129_13_gram0_left 0 0 4 6 (-131144320349063) false = box27129_13_gram1_left := by decide +kernel

private def box27129_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram0_left 0 0 4 6 (-131144320349063) true).map Grid.toRows)
private def box27129_13_gram1_right : Option (Grid 12) := box27129_13_gram1_rightRows.map Grid.ofRows
private theorem box27129_13_gram1_right_eq : splitChild? row27129Orientation.signs box27129_13_gram0_left 0 0 4 6 (-131144320349063) true = box27129_13_gram1_right := by decide +kernel

private theorem box27129_13_gram2_run : box27129_13_gram1_left.bind (run row27129Orientation.signs 0 0x0) = box27129_13_gram1_left :=
  run_from_zero row27129Orientation.signs 0 box27129_13_gram1_left

private def box27129_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram1_left 0 0 0 6 (73001715535639) false).map Grid.toRows)
private def box27129_13_gram2_left : Option (Grid 12) := box27129_13_gram2_leftRows.map Grid.ofRows
private theorem box27129_13_gram2_left_eq : splitChild? row27129Orientation.signs box27129_13_gram1_left 0 0 0 6 (73001715535639) false = box27129_13_gram2_left := by decide +kernel

private def box27129_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram1_left 0 0 0 6 (73001715535639) true).map Grid.toRows)
private def box27129_13_gram2_right : Option (Grid 12) := box27129_13_gram2_rightRows.map Grid.ofRows
private theorem box27129_13_gram2_right_eq : splitChild? row27129Orientation.signs box27129_13_gram1_left 0 0 0 6 (73001715535639) true = box27129_13_gram2_right := by decide +kernel

private theorem box27129_13_gram3_run : box27129_13_gram2_left.bind (run row27129Orientation.signs 0 0x0) = box27129_13_gram2_left :=
  run_from_zero row27129Orientation.signs 0 box27129_13_gram2_left

private def box27129_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram2_left 0 0 4 6 (-170052153092318) false).map Grid.toRows)
private def box27129_13_gram3_left : Option (Grid 12) := box27129_13_gram3_leftRows.map Grid.ofRows
private theorem box27129_13_gram3_left_eq : splitChild? row27129Orientation.signs box27129_13_gram2_left 0 0 4 6 (-170052153092318) false = box27129_13_gram3_left := by decide +kernel

private def box27129_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram2_left 0 0 4 6 (-170052153092318) true).map Grid.toRows)
private def box27129_13_gram3_right : Option (Grid 12) := box27129_13_gram3_rightRows.map Grid.ofRows
private theorem box27129_13_gram3_right_eq : splitChild? row27129Orientation.signs box27129_13_gram2_left 0 0 4 6 (-170052153092318) true = box27129_13_gram3_right := by decide +kernel

private def box27129_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram3_left.bind (run row27129Orientation.signs 7 0x409690a460a4a094a964a0649064))).map Grid.toRows)
private def box27129_13_gram4_run0 : Option (Grid 12) := box27129_13_gram4_run0Rows.map Grid.ofRows
private theorem box27129_13_gram4_run0_eq : (box27129_13_gram3_left.bind (run row27129Orientation.signs 7 0x409690a460a4a094a964a0649064)) = box27129_13_gram4_run0 := by decide +kernel

private theorem box27129_13_gram4_run : box27129_13_gram3_left.bind (run row27129Orientation.signs 7 0x409690a460a4a094a964a0649064) = box27129_13_gram4_run0 :=
  box27129_13_gram4_run0_eq

def box27129_13_gram4 : Tree 12 := .close 7 0x409690a460a4a094a964a0649064
private theorem box27129_13_gram4_checked : box27129_13_gram4.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box27129_13_gram4_run (by decide +kernel)

private def box27129_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram3_right.bind (run row27129Orientation.signs 3 0x506450415460))).map Grid.toRows)
private def box27129_13_gram5_run0 : Option (Grid 12) := box27129_13_gram5_run0Rows.map Grid.ofRows
private theorem box27129_13_gram5_run0_eq : (box27129_13_gram3_right.bind (run row27129Orientation.signs 3 0x506450415460)) = box27129_13_gram5_run0 := by decide +kernel

private theorem box27129_13_gram5_run : box27129_13_gram3_right.bind (run row27129Orientation.signs 3 0x506450415460) = box27129_13_gram5_run0 :=
  box27129_13_gram5_run0_eq

def box27129_13_gram5 : Tree 12 := .close 3 0x506450415460
private theorem box27129_13_gram5_checked : box27129_13_gram5.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box27129_13_gram5_run (by decide +kernel)

def box27129_13_gram3 : Tree 12 := .split 0 0x0 4 6 (-170052153092318) box27129_13_gram4 box27129_13_gram5
private theorem box27129_13_gram3_checked : box27129_13_gram3.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box27129_13_gram3_run box27129_13_gram3_left_eq box27129_13_gram3_right_eq box27129_13_gram4_checked box27129_13_gram5_checked

private theorem box27129_13_gram6_run : box27129_13_gram2_right.bind (run row27129Orientation.signs 0 0x0) = box27129_13_gram2_right :=
  run_from_zero row27129Orientation.signs 0 box27129_13_gram2_right

private def box27129_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram2_right 0 0 4 6 (-170052153092318) false).map Grid.toRows)
private def box27129_13_gram6_left : Option (Grid 12) := box27129_13_gram6_leftRows.map Grid.ofRows
private theorem box27129_13_gram6_left_eq : splitChild? row27129Orientation.signs box27129_13_gram2_right 0 0 4 6 (-170052153092318) false = box27129_13_gram6_left := by decide +kernel

private def box27129_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram2_right 0 0 4 6 (-170052153092318) true).map Grid.toRows)
private def box27129_13_gram6_right : Option (Grid 12) := box27129_13_gram6_rightRows.map Grid.ofRows
private theorem box27129_13_gram6_right_eq : splitChild? row27129Orientation.signs box27129_13_gram2_right 0 0 4 6 (-170052153092318) true = box27129_13_gram6_right := by decide +kernel

private theorem box27129_13_gram7_run : box27129_13_gram6_left.bind (run row27129Orientation.signs 0 0x0) = box27129_13_gram6_left :=
  run_from_zero row27129Orientation.signs 0 box27129_13_gram6_left

private def box27129_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram6_left 0 0 0 6 (95661427252294) false).map Grid.toRows)
private def box27129_13_gram7_left : Option (Grid 12) := box27129_13_gram7_leftRows.map Grid.ofRows
private theorem box27129_13_gram7_left_eq : splitChild? row27129Orientation.signs box27129_13_gram6_left 0 0 0 6 (95661427252294) false = box27129_13_gram7_left := by decide +kernel

private def box27129_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram6_left 0 0 0 6 (95661427252294) true).map Grid.toRows)
private def box27129_13_gram7_right : Option (Grid 12) := box27129_13_gram7_rightRows.map Grid.ofRows
private theorem box27129_13_gram7_right_eq : splitChild? row27129Orientation.signs box27129_13_gram6_left 0 0 0 6 (95661427252294) true = box27129_13_gram7_right := by decide +kernel

private theorem box27129_13_gram8_run : box27129_13_gram7_left.bind (run row27129Orientation.signs 0 0x0) = box27129_13_gram7_left :=
  run_from_zero row27129Orientation.signs 0 box27129_13_gram7_left

private def box27129_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram7_left 0 0 4 6 (-189506069463946) false).map Grid.toRows)
private def box27129_13_gram8_left : Option (Grid 12) := box27129_13_gram8_leftRows.map Grid.ofRows
private theorem box27129_13_gram8_left_eq : splitChild? row27129Orientation.signs box27129_13_gram7_left 0 0 4 6 (-189506069463946) false = box27129_13_gram8_left := by decide +kernel

private def box27129_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram7_left 0 0 4 6 (-189506069463946) true).map Grid.toRows)
private def box27129_13_gram8_right : Option (Grid 12) := box27129_13_gram8_rightRows.map Grid.ofRows
private theorem box27129_13_gram8_right_eq : splitChild? row27129Orientation.signs box27129_13_gram7_left 0 0 4 6 (-189506069463946) true = box27129_13_gram8_right := by decide +kernel

private def box27129_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram8_left.bind (run row27129Orientation.signs 4 0xa094a964a0649064))).map Grid.toRows)
private def box27129_13_gram9_run0 : Option (Grid 12) := box27129_13_gram9_run0Rows.map Grid.ofRows
private theorem box27129_13_gram9_run0_eq : (box27129_13_gram8_left.bind (run row27129Orientation.signs 4 0xa094a964a0649064)) = box27129_13_gram9_run0 := by decide +kernel

private theorem box27129_13_gram9_run : box27129_13_gram8_left.bind (run row27129Orientation.signs 4 0xa094a964a0649064) = box27129_13_gram9_run0 :=
  box27129_13_gram9_run0_eq

def box27129_13_gram9 : Tree 12 := .close 4 0xa094a964a0649064
private theorem box27129_13_gram9_checked : box27129_13_gram9.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27129_13_gram9_run (by decide +kernel)

private def box27129_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram8_right.bind (run row27129Orientation.signs 4 0xa094a964a0649064))).map Grid.toRows)
private def box27129_13_gram10_run0 : Option (Grid 12) := box27129_13_gram10_run0Rows.map Grid.ofRows
private theorem box27129_13_gram10_run0_eq : (box27129_13_gram8_right.bind (run row27129Orientation.signs 4 0xa094a964a0649064)) = box27129_13_gram10_run0 := by decide +kernel

private theorem box27129_13_gram10_run : box27129_13_gram8_right.bind (run row27129Orientation.signs 4 0xa094a964a0649064) = box27129_13_gram10_run0 :=
  box27129_13_gram10_run0_eq

def box27129_13_gram10 : Tree 12 := .close 4 0xa094a964a0649064
private theorem box27129_13_gram10_checked : box27129_13_gram10.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27129_13_gram10_run (by decide +kernel)

def box27129_13_gram8 : Tree 12 := .split 0 0x0 4 6 (-189506069463946) box27129_13_gram9 box27129_13_gram10
private theorem box27129_13_gram8_checked : box27129_13_gram8.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box27129_13_gram8_run box27129_13_gram8_left_eq box27129_13_gram8_right_eq box27129_13_gram9_checked box27129_13_gram10_checked

private def box27129_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120))).map Grid.toRows)
private def box27129_13_gram11_run0 : Option (Grid 12) := box27129_13_gram11_run0Rows.map Grid.ofRows
private theorem box27129_13_gram11_run0_eq : (box27129_13_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120)) = box27129_13_gram11_run0 := by decide +kernel

private theorem box27129_13_gram11_run : box27129_13_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120) = box27129_13_gram11_run0 :=
  box27129_13_gram11_run0_eq

private def box27129_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram11_run0 0 0 4 6 (-189506069463946) false).map Grid.toRows)
private def box27129_13_gram11_left : Option (Grid 12) := box27129_13_gram11_leftRows.map Grid.ofRows
private theorem box27129_13_gram11_left_eq : splitChild? row27129Orientation.signs box27129_13_gram11_run0 0 0 4 6 (-189506069463946) false = box27129_13_gram11_left := by decide +kernel

private def box27129_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram11_run0 0 0 4 6 (-189506069463946) true).map Grid.toRows)
private def box27129_13_gram11_right : Option (Grid 12) := box27129_13_gram11_rightRows.map Grid.ofRows
private theorem box27129_13_gram11_right_eq : splitChild? row27129Orientation.signs box27129_13_gram11_run0 0 0 4 6 (-189506069463946) true = box27129_13_gram11_right := by decide +kernel

private def box27129_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram11_left.bind (run row27129Orientation.signs 2 0xa194a964))).map Grid.toRows)
private def box27129_13_gram12_run0 : Option (Grid 12) := box27129_13_gram12_run0Rows.map Grid.ofRows
private theorem box27129_13_gram12_run0_eq : (box27129_13_gram11_left.bind (run row27129Orientation.signs 2 0xa194a964)) = box27129_13_gram12_run0 := by decide +kernel

private theorem box27129_13_gram12_run : box27129_13_gram11_left.bind (run row27129Orientation.signs 2 0xa194a964) = box27129_13_gram12_run0 :=
  box27129_13_gram12_run0_eq

private def box27129_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram12_run0 0 0 0 6 (106991283110622) false).map Grid.toRows)
private def box27129_13_gram12_left : Option (Grid 12) := box27129_13_gram12_leftRows.map Grid.ofRows
private theorem box27129_13_gram12_left_eq : splitChild? row27129Orientation.signs box27129_13_gram12_run0 0 0 0 6 (106991283110622) false = box27129_13_gram12_left := by decide +kernel

private def box27129_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram12_run0 0 0 0 6 (106991283110622) true).map Grid.toRows)
private def box27129_13_gram12_right : Option (Grid 12) := box27129_13_gram12_rightRows.map Grid.ofRows
private theorem box27129_13_gram12_right_eq : splitChild? row27129Orientation.signs box27129_13_gram12_run0 0 0 0 6 (106991283110622) true = box27129_13_gram12_right := by decide +kernel

private def box27129_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram12_left.bind (run row27129Orientation.signs 5 0x90649061904191606140))).map Grid.toRows)
private def box27129_13_gram13_run0 : Option (Grid 12) := box27129_13_gram13_run0Rows.map Grid.ofRows
private theorem box27129_13_gram13_run0_eq : (box27129_13_gram12_left.bind (run row27129Orientation.signs 5 0x90649061904191606140)) = box27129_13_gram13_run0 := by decide +kernel

private theorem box27129_13_gram13_run : box27129_13_gram12_left.bind (run row27129Orientation.signs 5 0x90649061904191606140) = box27129_13_gram13_run0 :=
  box27129_13_gram13_run0_eq

def box27129_13_gram13 : Tree 12 := .close 5 0x90649061904191606140
private theorem box27129_13_gram13_checked : box27129_13_gram13.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box27129_13_gram13_run (by decide +kernel)

private def box27129_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram12_right.bind (run row27129Orientation.signs 11 0x40a660a4a064a053a062a29192615061216061406120))).map Grid.toRows)
private def box27129_13_gram14_run0 : Option (Grid 12) := box27129_13_gram14_run0Rows.map Grid.ofRows
private theorem box27129_13_gram14_run0_eq : (box27129_13_gram12_right.bind (run row27129Orientation.signs 11 0x40a660a4a064a053a062a29192615061216061406120)) = box27129_13_gram14_run0 := by decide +kernel

private theorem box27129_13_gram14_run : box27129_13_gram12_right.bind (run row27129Orientation.signs 11 0x40a660a4a064a053a062a29192615061216061406120) = box27129_13_gram14_run0 :=
  box27129_13_gram14_run0_eq

def box27129_13_gram14 : Tree 12 := .close 11 0x40a660a4a064a053a062a29192615061216061406120
private theorem box27129_13_gram14_checked : box27129_13_gram14.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box27129_13_gram14_run (by decide +kernel)

def box27129_13_gram12 : Tree 12 := .split 2 0xa194a964 0 6 (106991283110622) box27129_13_gram13 box27129_13_gram14
private theorem box27129_13_gram12_checked : box27129_13_gram12.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box27129_13_gram12_run box27129_13_gram12_left_eq box27129_13_gram12_right_eq box27129_13_gram13_checked box27129_13_gram14_checked

private def box27129_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram11_right.bind (run row27129Orientation.signs 2 0x60949064))).map Grid.toRows)
private def box27129_13_gram15_run0 : Option (Grid 12) := box27129_13_gram15_run0Rows.map Grid.ofRows
private theorem box27129_13_gram15_run0_eq : (box27129_13_gram11_right.bind (run row27129Orientation.signs 2 0x60949064)) = box27129_13_gram15_run0 := by decide +kernel

private theorem box27129_13_gram15_run : box27129_13_gram11_right.bind (run row27129Orientation.signs 2 0x60949064) = box27129_13_gram15_run0 :=
  box27129_13_gram15_run0_eq

def box27129_13_gram15 : Tree 12 := .close 2 0x60949064
private theorem box27129_13_gram15_checked : box27129_13_gram15.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27129_13_gram15_run (by decide +kernel)

def box27129_13_gram11 : Tree 12 := .split 3 0x906161406120 4 6 (-189506069463946) box27129_13_gram12 box27129_13_gram15
private theorem box27129_13_gram11_checked : box27129_13_gram11.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box27129_13_gram11_run box27129_13_gram11_left_eq box27129_13_gram11_right_eq box27129_13_gram12_checked box27129_13_gram15_checked

def box27129_13_gram7 : Tree 12 := .split 0 0x0 0 6 (95661427252294) box27129_13_gram8 box27129_13_gram11
private theorem box27129_13_gram7_checked : box27129_13_gram7.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box27129_13_gram7_run box27129_13_gram7_left_eq box27129_13_gram7_right_eq box27129_13_gram8_checked box27129_13_gram11_checked

private def box27129_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram6_right.bind (run row27129Orientation.signs 5 0x60a4a06464a0a096a964))).map Grid.toRows)
private def box27129_13_gram16_run0 : Option (Grid 12) := box27129_13_gram16_run0Rows.map Grid.ofRows
private theorem box27129_13_gram16_run0_eq : (box27129_13_gram6_right.bind (run row27129Orientation.signs 5 0x60a4a06464a0a096a964)) = box27129_13_gram16_run0 := by decide +kernel

private theorem box27129_13_gram16_run : box27129_13_gram6_right.bind (run row27129Orientation.signs 5 0x60a4a06464a0a096a964) = box27129_13_gram16_run0 :=
  box27129_13_gram16_run0_eq

def box27129_13_gram16 : Tree 12 := .close 5 0x60a4a06464a0a096a964
private theorem box27129_13_gram16_checked : box27129_13_gram16.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box27129_13_gram16_run (by decide +kernel)

def box27129_13_gram6 : Tree 12 := .split 0 0x0 4 6 (-170052153092318) box27129_13_gram7 box27129_13_gram16
private theorem box27129_13_gram6_checked : box27129_13_gram6.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27129_13_gram6_run box27129_13_gram6_left_eq box27129_13_gram6_right_eq box27129_13_gram7_checked box27129_13_gram16_checked

def box27129_13_gram2 : Tree 12 := .split 0 0x0 0 6 (73001715535639) box27129_13_gram3 box27129_13_gram6
private theorem box27129_13_gram2_checked : box27129_13_gram2.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27129_13_gram2_run box27129_13_gram2_left_eq box27129_13_gram2_right_eq box27129_13_gram3_checked box27129_13_gram6_checked

private def box27129_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram1_right.bind (run row27129Orientation.signs 14 0x912092a690a690a460a4a9646054504164a054105496a096a9645064))).map Grid.toRows)
private def box27129_13_gram17_run0 : Option (Grid 12) := box27129_13_gram17_run0Rows.map Grid.ofRows
private theorem box27129_13_gram17_run0_eq : (box27129_13_gram1_right.bind (run row27129Orientation.signs 14 0x912092a690a690a460a4a9646054504164a054105496a096a9645064)) = box27129_13_gram17_run0 := by decide +kernel

private theorem box27129_13_gram17_run : box27129_13_gram1_right.bind (run row27129Orientation.signs 14 0x912092a690a690a460a4a9646054504164a054105496a096a9645064) = box27129_13_gram17_run0 :=
  box27129_13_gram17_run0_eq

def box27129_13_gram17 : Tree 12 := .close 14 0x912092a690a690a460a4a9646054504164a054105496a096a9645064
private theorem box27129_13_gram17_checked : box27129_13_gram17.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27129_13_gram17_run (by decide +kernel)

def box27129_13_gram1 : Tree 12 := .split 0 0x0 4 6 (-131144320349063) box27129_13_gram2 box27129_13_gram17
private theorem box27129_13_gram1_checked : box27129_13_gram1.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27129_13_gram1_run box27129_13_gram1_left_eq box27129_13_gram1_right_eq box27129_13_gram2_checked box27129_13_gram17_checked

private def box27129_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram0_right.bind (run row27129Orientation.signs 6 0x619595616195956161956120))).map Grid.toRows)
private def box27129_13_gram18_run0 : Option (Grid 12) := box27129_13_gram18_run0Rows.map Grid.ofRows
private theorem box27129_13_gram18_run0_eq : (box27129_13_gram0_right.bind (run row27129Orientation.signs 6 0x619595616195956161956120)) = box27129_13_gram18_run0 := by decide +kernel

private theorem box27129_13_gram18_run : box27129_13_gram0_right.bind (run row27129Orientation.signs 6 0x619595616195956161956120) = box27129_13_gram18_run0 :=
  box27129_13_gram18_run0_eq

private def box27129_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram18_run0 0 0 4 6 (-131144320349063) false).map Grid.toRows)
private def box27129_13_gram18_left : Option (Grid 12) := box27129_13_gram18_leftRows.map Grid.ofRows
private theorem box27129_13_gram18_left_eq : splitChild? row27129Orientation.signs box27129_13_gram18_run0 0 0 4 6 (-131144320349063) false = box27129_13_gram18_left := by decide +kernel

private def box27129_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram18_run0 0 0 4 6 (-131144320349063) true).map Grid.toRows)
private def box27129_13_gram18_right : Option (Grid 12) := box27129_13_gram18_rightRows.map Grid.ofRows
private theorem box27129_13_gram18_right_eq : splitChild? row27129Orientation.signs box27129_13_gram18_run0 0 0 4 6 (-131144320349063) true = box27129_13_gram18_right := by decide +kernel

private theorem box27129_13_gram19_run : box27129_13_gram18_left.bind (run row27129Orientation.signs 0 0x0) = box27129_13_gram18_left :=
  run_from_zero row27129Orientation.signs 0 box27129_13_gram18_left

private def box27129_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram18_left 0 0 0 6 (163640562402261) false).map Grid.toRows)
private def box27129_13_gram19_left : Option (Grid 12) := box27129_13_gram19_leftRows.map Grid.ofRows
private theorem box27129_13_gram19_left_eq : splitChild? row27129Orientation.signs box27129_13_gram18_left 0 0 0 6 (163640562402261) false = box27129_13_gram19_left := by decide +kernel

private def box27129_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram18_left 0 0 0 6 (163640562402261) true).map Grid.toRows)
private def box27129_13_gram19_right : Option (Grid 12) := box27129_13_gram19_rightRows.map Grid.ofRows
private theorem box27129_13_gram19_right_eq : splitChild? row27129Orientation.signs box27129_13_gram18_left 0 0 0 6 (163640562402261) true = box27129_13_gram19_right := by decide +kernel

private def box27129_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram19_left.bind (run row27129Orientation.signs 1 0x7062))).map Grid.toRows)
private def box27129_13_gram20_run0 : Option (Grid 12) := box27129_13_gram20_run0Rows.map Grid.ofRows
private theorem box27129_13_gram20_run0_eq : (box27129_13_gram19_left.bind (run row27129Orientation.signs 1 0x7062)) = box27129_13_gram20_run0 := by decide +kernel

private theorem box27129_13_gram20_run : box27129_13_gram19_left.bind (run row27129Orientation.signs 1 0x7062) = box27129_13_gram20_run0 :=
  box27129_13_gram20_run0_eq

private def box27129_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram20_run0 0 0 4 6 (-170052153092318) false).map Grid.toRows)
private def box27129_13_gram20_left : Option (Grid 12) := box27129_13_gram20_leftRows.map Grid.ofRows
private theorem box27129_13_gram20_left_eq : splitChild? row27129Orientation.signs box27129_13_gram20_run0 0 0 4 6 (-170052153092318) false = box27129_13_gram20_left := by decide +kernel

private def box27129_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram20_run0 0 0 4 6 (-170052153092318) true).map Grid.toRows)
private def box27129_13_gram20_right : Option (Grid 12) := box27129_13_gram20_rightRows.map Grid.ofRows
private theorem box27129_13_gram20_right_eq : splitChild? row27129Orientation.signs box27129_13_gram20_run0 0 0 4 6 (-170052153092318) true = box27129_13_gram20_right := by decide +kernel

private def box27129_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram20_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_13_gram21_run0 : Option (Grid 12) := box27129_13_gram21_run0Rows.map Grid.ofRows
private theorem box27129_13_gram21_run0_eq : (box27129_13_gram20_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_13_gram21_run0 := by decide +kernel

private theorem box27129_13_gram21_run : box27129_13_gram20_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_13_gram21_run0 :=
  box27129_13_gram21_run0_eq

private def box27129_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram21_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27129_13_gram21_left : Option (Grid 12) := box27129_13_gram21_leftRows.map Grid.ofRows
private theorem box27129_13_gram21_left_eq : splitChild? row27129Orientation.signs box27129_13_gram21_run0 0 0 0 6 (140980850685605) false = box27129_13_gram21_left := by decide +kernel

private def box27129_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram21_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27129_13_gram21_right : Option (Grid 12) := box27129_13_gram21_rightRows.map Grid.ofRows
private theorem box27129_13_gram21_right_eq : splitChild? row27129Orientation.signs box27129_13_gram21_run0 0 0 0 6 (140980850685605) true = box27129_13_gram21_right := by decide +kernel

private def box27129_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram21_left.bind (run row27129Orientation.signs 32 0x825385727542853282918271856192615261534198218621652154a032407140214042305410321082a752a742a671a570a561a43294a2538691829192615261506153413241504142319821932175a054a07540a1402140321052a742a661a4a062754270429261423154a0a290a940a1402140a13052a742a6a062a290a0624231526075403210a2964296a0535461926152619061506121606140))).map Grid.toRows)
private def box27129_13_gram22_run0 : Option (Grid 12) := box27129_13_gram22_run0Rows.map Grid.ofRows
private theorem box27129_13_gram22_run0_eq : (box27129_13_gram21_left.bind (run row27129Orientation.signs 32 0x825385727542853282918271856192615261534198218621652154a032407140214042305410321082a752a742a671a570a561a43294a2538691829192615261506153413241504142319821932175a054a07540a1402140321052a742a661a4a062754270429261423154a0a290a940a1402140a13052a742a6a062a290a0624231526075403210a2964296a0535461926152619061506121606140)) = box27129_13_gram22_run0 := by decide +kernel

private def box27129_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram22_run0.bind (run row27129Orientation.signs 32 0x825385727542853282918271856192615261534198218621652154a032407140214042305410321082a752a742a671a570a561a43294a2538691829192615261506153413241504142319821932175a054a07540a1402140321052a7))).map Grid.toRows)
private def box27129_13_gram22_run32 : Option (Grid 12) := box27129_13_gram22_run32Rows.map Grid.ofRows
private theorem box27129_13_gram22_run32_eq : (box27129_13_gram22_run0.bind (run row27129Orientation.signs 32 0x825385727542853282918271856192615261534198218621652154a032407140214042305410321082a752a742a671a570a561a43294a2538691829192615261506153413241504142319821932175a054a07540a1402140321052a7)) = box27129_13_gram22_run32 := by decide +kernel

private def box27129_13_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram22_run32.bind (run row27129Orientation.signs 14 0x825385727542853282918271856192615261534198218621652154a0))).map Grid.toRows)
private def box27129_13_gram22_run64 : Option (Grid 12) := box27129_13_gram22_run64Rows.map Grid.ofRows
private theorem box27129_13_gram22_run64_eq : (box27129_13_gram22_run32.bind (run row27129Orientation.signs 14 0x825385727542853282918271856192615261534198218621652154a0)) = box27129_13_gram22_run64 := by decide +kernel

private theorem box27129_13_gram22_run : box27129_13_gram21_left.bind (run row27129Orientation.signs 78 0x825385727542853282918271856192615261534198218621652154a032407140214042305410321082a752a742a671a570a561a43294a2538691829192615261506153413241504142319821932175a054a07540a1402140321052a742a661a4a062754270429261423154a0a290a940a1402140a13052a742a6a062a290a0624231526075403210a2964296a0535461926152619061506121606140) = box27129_13_gram22_run64 :=
  run_from_eq row27129Orientation.signs 32 46 0x825385727542853282918271856192615261534198218621652154a032407140214042305410321082a752a742a671a570a561a43294a2538691829192615261506153413241504142319821932175a054a07540a1402140321052a742a661a4a062754270429261423154a0a290a940a1402140a13052a742a6a062a290a0624231526075403210a2964296a0535461926152619061506121606140 box27129_13_gram22_run0_eq (run_from_eq row27129Orientation.signs 32 14 0x825385727542853282918271856192615261534198218621652154a032407140214042305410321082a752a742a671a570a561a43294a2538691829192615261506153413241504142319821932175a054a07540a1402140321052a7 box27129_13_gram22_run32_eq (box27129_13_gram22_run64_eq))

def box27129_13_gram22 : Tree 12 := .close 78 0x825385727542853282918271856192615261534198218621652154a032407140214042305410321082a752a742a671a570a561a43294a2538691829192615261506153413241504142319821932175a054a07540a1402140321052a742a661a4a062754270429261423154a0a290a940a1402140a13052a742a6a062a290a0624231526075403210a2964296a0535461926152619061506121606140
private theorem box27129_13_gram22_checked : box27129_13_gram22.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box27129_13_gram22_run (by decide +kernel)

private def box27129_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram21_right.bind (run row27129Orientation.signs 32 0x2176716561a47654765252616451652175a054a07540a140714021404230a1307620321052a742a632a670a550a46394a053a0625041a29042902190754093409120712093106310a094a0539062706254619261906150614260216061406120))).map Grid.toRows)
private def box27129_13_gram23_run0 : Option (Grid 12) := box27129_13_gram23_run0Rows.map Grid.ofRows
private theorem box27129_13_gram23_run0_eq : (box27129_13_gram21_right.bind (run row27129Orientation.signs 32 0x2176716561a47654765252616451652175a054a07540a140714021404230a1307620321052a742a632a670a550a46394a053a0625041a29042902190754093409120712093106310a094a0539062706254619261906150614260216061406120)) = box27129_13_gram23_run0 := by decide +kernel

private def box27129_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram23_run0.bind (run row27129Orientation.signs 16 0x2176716561a47654765252616451652175a054a07540a140714021404230a130))).map Grid.toRows)
private def box27129_13_gram23_run32 : Option (Grid 12) := box27129_13_gram23_run32Rows.map Grid.ofRows
private theorem box27129_13_gram23_run32_eq : (box27129_13_gram23_run0.bind (run row27129Orientation.signs 16 0x2176716561a47654765252616451652175a054a07540a140714021404230a130)) = box27129_13_gram23_run32 := by decide +kernel

private theorem box27129_13_gram23_run : box27129_13_gram21_right.bind (run row27129Orientation.signs 48 0x2176716561a47654765252616451652175a054a07540a140714021404230a1307620321052a742a632a670a550a46394a053a0625041a29042902190754093409120712093106310a094a0539062706254619261906150614260216061406120) = box27129_13_gram23_run32 :=
  run_from_eq row27129Orientation.signs 32 16 0x2176716561a47654765252616451652175a054a07540a140714021404230a1307620321052a742a632a670a550a46394a053a0625041a29042902190754093409120712093106310a094a0539062706254619261906150614260216061406120 box27129_13_gram23_run0_eq (box27129_13_gram23_run32_eq)

def box27129_13_gram23 : Tree 12 := .close 48 0x2176716561a47654765252616451652175a054a07540a140714021404230a1307620321052a742a632a670a550a46394a053a0625041a29042902190754093409120712093106310a094a0539062706254619261906150614260216061406120
private theorem box27129_13_gram23_checked : box27129_13_gram23.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box27129_13_gram23_run (by decide +kernel)

def box27129_13_gram21 : Tree 12 := .split 1 0xa964 0 6 (140980850685605) box27129_13_gram22 box27129_13_gram23
private theorem box27129_13_gram21_checked : box27129_13_gram21.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box27129_13_gram21_run box27129_13_gram21_left_eq box27129_13_gram21_right_eq box27129_13_gram22_checked box27129_13_gram23_checked

private def box27129_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram20_right.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_13_gram24_run0 : Option (Grid 12) := box27129_13_gram24_run0Rows.map Grid.ofRows
private theorem box27129_13_gram24_run0_eq : (box27129_13_gram20_right.bind (run row27129Orientation.signs 1 0xa964)) = box27129_13_gram24_run0 := by decide +kernel

private theorem box27129_13_gram24_run : box27129_13_gram20_right.bind (run row27129Orientation.signs 1 0xa964) = box27129_13_gram24_run0 :=
  box27129_13_gram24_run0_eq

private def box27129_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram24_run0 0 0 0 6 (140980850685605) false).map Grid.toRows)
private def box27129_13_gram24_left : Option (Grid 12) := box27129_13_gram24_leftRows.map Grid.ofRows
private theorem box27129_13_gram24_left_eq : splitChild? row27129Orientation.signs box27129_13_gram24_run0 0 0 0 6 (140980850685605) false = box27129_13_gram24_left := by decide +kernel

private def box27129_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram24_run0 0 0 0 6 (140980850685605) true).map Grid.toRows)
private def box27129_13_gram24_right : Option (Grid 12) := box27129_13_gram24_rightRows.map Grid.ofRows
private theorem box27129_13_gram24_right_eq : splitChild? row27129Orientation.signs box27129_13_gram24_run0 0 0 0 6 (140980850685605) true = box27129_13_gram24_right := by decide +kernel

private theorem box27129_13_gram25_run : box27129_13_gram24_left.bind (run row27129Orientation.signs 0 0x0) = box27129_13_gram24_left :=
  run_from_zero row27129Orientation.signs 0 box27129_13_gram24_left

private def box27129_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram24_left 0 0 4 6 (-150598236720691) false).map Grid.toRows)
private def box27129_13_gram25_left : Option (Grid 12) := box27129_13_gram25_leftRows.map Grid.ofRows
private theorem box27129_13_gram25_left_eq : splitChild? row27129Orientation.signs box27129_13_gram24_left 0 0 4 6 (-150598236720691) false = box27129_13_gram25_left := by decide +kernel

private def box27129_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram24_left 0 0 4 6 (-150598236720691) true).map Grid.toRows)
private def box27129_13_gram25_right : Option (Grid 12) := box27129_13_gram25_rightRows.map Grid.ofRows
private theorem box27129_13_gram25_right_eq : splitChild? row27129Orientation.signs box27129_13_gram24_left 0 0 4 6 (-150598236720691) true = box27129_13_gram25_right := by decide +kernel

private def box27129_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram25_left.bind (run row27129Orientation.signs 4 0x6094906490616140))).map Grid.toRows)
private def box27129_13_gram26_run0 : Option (Grid 12) := box27129_13_gram26_run0Rows.map Grid.ofRows
private theorem box27129_13_gram26_run0_eq : (box27129_13_gram25_left.bind (run row27129Orientation.signs 4 0x6094906490616140)) = box27129_13_gram26_run0 := by decide +kernel

private theorem box27129_13_gram26_run : box27129_13_gram25_left.bind (run row27129Orientation.signs 4 0x6094906490616140) = box27129_13_gram26_run0 :=
  box27129_13_gram26_run0_eq

def box27129_13_gram26 : Tree 12 := .close 4 0x6094906490616140
private theorem box27129_13_gram26_checked : box27129_13_gram26.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box27129_13_gram26_run (by decide +kernel)

private def box27129_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram25_right.bind (run row27129Orientation.signs 4 0x9061904191606140))).map Grid.toRows)
private def box27129_13_gram27_run0 : Option (Grid 12) := box27129_13_gram27_run0Rows.map Grid.ofRows
private theorem box27129_13_gram27_run0_eq : (box27129_13_gram25_right.bind (run row27129Orientation.signs 4 0x9061904191606140)) = box27129_13_gram27_run0 := by decide +kernel

private theorem box27129_13_gram27_run : box27129_13_gram25_right.bind (run row27129Orientation.signs 4 0x9061904191606140) = box27129_13_gram27_run0 :=
  box27129_13_gram27_run0_eq

def box27129_13_gram27 : Tree 12 := .close 4 0x9061904191606140
private theorem box27129_13_gram27_checked : box27129_13_gram27.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box27129_13_gram27_run (by decide +kernel)

def box27129_13_gram25 : Tree 12 := .split 0 0x0 4 6 (-150598236720691) box27129_13_gram26 box27129_13_gram27
private theorem box27129_13_gram25_checked : box27129_13_gram25.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box27129_13_gram25_run box27129_13_gram25_left_eq box27129_13_gram25_right_eq box27129_13_gram26_checked box27129_13_gram27_checked

private def box27129_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram24_right.bind (run row27129Orientation.signs 19 0x4230321042a6a276764232414231214042a6a294926142313210429661959561926121606120))).map Grid.toRows)
private def box27129_13_gram28_run0 : Option (Grid 12) := box27129_13_gram28_run0Rows.map Grid.ofRows
private theorem box27129_13_gram28_run0_eq : (box27129_13_gram24_right.bind (run row27129Orientation.signs 19 0x4230321042a6a276764232414231214042a6a294926142313210429661959561926121606120)) = box27129_13_gram28_run0 := by decide +kernel

private theorem box27129_13_gram28_run : box27129_13_gram24_right.bind (run row27129Orientation.signs 19 0x4230321042a6a276764232414231214042a6a294926142313210429661959561926121606120) = box27129_13_gram28_run0 :=
  box27129_13_gram28_run0_eq

def box27129_13_gram28 : Tree 12 := .close 19 0x4230321042a6a276764232414231214042a6a294926142313210429661959561926121606120
private theorem box27129_13_gram28_checked : box27129_13_gram28.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box27129_13_gram28_run (by decide +kernel)

def box27129_13_gram24 : Tree 12 := .split 1 0xa964 0 6 (140980850685605) box27129_13_gram25 box27129_13_gram28
private theorem box27129_13_gram24_checked : box27129_13_gram24.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box27129_13_gram24_run box27129_13_gram24_left_eq box27129_13_gram24_right_eq box27129_13_gram25_checked box27129_13_gram28_checked

def box27129_13_gram20 : Tree 12 := .split 1 0x7062 4 6 (-170052153092318) box27129_13_gram21 box27129_13_gram24
private theorem box27129_13_gram20_checked : box27129_13_gram20.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box27129_13_gram20_run box27129_13_gram20_left_eq box27129_13_gram20_right_eq box27129_13_gram21_checked box27129_13_gram24_checked

private def box27129_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram19_right.bind (run row27129Orientation.signs 5 0x61202196926121606120))).map Grid.toRows)
private def box27129_13_gram29_run0 : Option (Grid 12) := box27129_13_gram29_run0Rows.map Grid.ofRows
private theorem box27129_13_gram29_run0_eq : (box27129_13_gram19_right.bind (run row27129Orientation.signs 5 0x61202196926121606120)) = box27129_13_gram29_run0 := by decide +kernel

private theorem box27129_13_gram29_run : box27129_13_gram19_right.bind (run row27129Orientation.signs 5 0x61202196926121606120) = box27129_13_gram29_run0 :=
  box27129_13_gram29_run0_eq

def box27129_13_gram29 : Tree 12 := .close 5 0x61202196926121606120
private theorem box27129_13_gram29_checked : box27129_13_gram29.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box27129_13_gram29_run (by decide +kernel)

def box27129_13_gram19 : Tree 12 := .split 0 0x0 0 6 (163640562402261) box27129_13_gram20 box27129_13_gram29
private theorem box27129_13_gram19_checked : box27129_13_gram19.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box27129_13_gram19_run box27129_13_gram19_left_eq box27129_13_gram19_right_eq box27129_13_gram20_checked box27129_13_gram29_checked

private def box27129_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram18_right.bind (run row27129Orientation.signs 2 0x549676a4))).map Grid.toRows)
private def box27129_13_gram30_run0 : Option (Grid 12) := box27129_13_gram30_run0Rows.map Grid.ofRows
private theorem box27129_13_gram30_run0_eq : (box27129_13_gram18_right.bind (run row27129Orientation.signs 2 0x549676a4)) = box27129_13_gram30_run0 := by decide +kernel

private theorem box27129_13_gram30_run : box27129_13_gram18_right.bind (run row27129Orientation.signs 2 0x549676a4) = box27129_13_gram30_run0 :=
  box27129_13_gram30_run0_eq

private def box27129_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram30_run0 0 0 0 6 (163640562402261) false).map Grid.toRows)
private def box27129_13_gram30_left : Option (Grid 12) := box27129_13_gram30_leftRows.map Grid.ofRows
private theorem box27129_13_gram30_left_eq : splitChild? row27129Orientation.signs box27129_13_gram30_run0 0 0 0 6 (163640562402261) false = box27129_13_gram30_left := by decide +kernel

private def box27129_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_13_gram30_run0 0 0 0 6 (163640562402261) true).map Grid.toRows)
private def box27129_13_gram30_right : Option (Grid 12) := box27129_13_gram30_rightRows.map Grid.ofRows
private theorem box27129_13_gram30_right_eq : splitChild? row27129Orientation.signs box27129_13_gram30_run0 0 0 0 6 (163640562402261) true = box27129_13_gram30_right := by decide +kernel

private def box27129_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram30_left.bind (run row27129Orientation.signs 20 0x31646354617354636453654361436372637032707640734071407130732070627640321070622160))).map Grid.toRows)
private def box27129_13_gram31_run0 : Option (Grid 12) := box27129_13_gram31_run0Rows.map Grid.ofRows
private theorem box27129_13_gram31_run0_eq : (box27129_13_gram30_left.bind (run row27129Orientation.signs 20 0x31646354617354636453654361436372637032707640734071407130732070627640321070622160)) = box27129_13_gram31_run0 := by decide +kernel

private theorem box27129_13_gram31_run : box27129_13_gram30_left.bind (run row27129Orientation.signs 20 0x31646354617354636453654361436372637032707640734071407130732070627640321070622160) = box27129_13_gram31_run0 :=
  box27129_13_gram31_run0_eq

def box27129_13_gram31 : Tree 12 := .close 20 0x31646354617354636453654361436372637032707640734071407130732070627640321070622160
private theorem box27129_13_gram31_checked : box27129_13_gram31.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box27129_13_gram31_run (by decide +kernel)

private def box27129_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_13_gram30_right.bind (run row27129Orientation.signs 5 0x61202196926121606120))).map Grid.toRows)
private def box27129_13_gram32_run0 : Option (Grid 12) := box27129_13_gram32_run0Rows.map Grid.ofRows
private theorem box27129_13_gram32_run0_eq : (box27129_13_gram30_right.bind (run row27129Orientation.signs 5 0x61202196926121606120)) = box27129_13_gram32_run0 := by decide +kernel

private theorem box27129_13_gram32_run : box27129_13_gram30_right.bind (run row27129Orientation.signs 5 0x61202196926121606120) = box27129_13_gram32_run0 :=
  box27129_13_gram32_run0_eq

def box27129_13_gram32 : Tree 12 := .close 5 0x61202196926121606120
private theorem box27129_13_gram32_checked : box27129_13_gram32.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box27129_13_gram32_run (by decide +kernel)

def box27129_13_gram30 : Tree 12 := .split 2 0x549676a4 0 6 (163640562402261) box27129_13_gram31 box27129_13_gram32
private theorem box27129_13_gram30_checked : box27129_13_gram30.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box27129_13_gram30_run box27129_13_gram30_left_eq box27129_13_gram30_right_eq box27129_13_gram31_checked box27129_13_gram32_checked

def box27129_13_gram18 : Tree 12 := .split 6 0x619595616195956161956120 4 6 (-131144320349063) box27129_13_gram19 box27129_13_gram30
private theorem box27129_13_gram18_checked : box27129_13_gram18.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27129_13_gram18_run box27129_13_gram18_left_eq box27129_13_gram18_right_eq box27129_13_gram19_checked box27129_13_gram30_checked

def box27129_13_gram0 : Tree 12 := .split 7 0x649554a350a3a043549190419031 0 6 (118321138968950) box27129_13_gram1 box27129_13_gram18
private theorem box27129_13_gram0_checked : box27129_13_gram0.checkToFrom row27129Orientation.signs (fun _ => false) box27129_13_start = true :=
  Tree.checkToFrom_split_eq box27129_13_gram0_run box27129_13_gram0_left_eq box27129_13_gram0_right_eq box27129_13_gram1_checked box27129_13_gram18_checked

def box27129_13 : CoherenceTree 12 := .box box27129_13_gram0

theorem box27129_13_checked : box27129_13.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27129Pattern) (s := row27129Orientation.signs) (cuts := row27129Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27129_13_gram0)
    box27129_13_start_eq box27129_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
