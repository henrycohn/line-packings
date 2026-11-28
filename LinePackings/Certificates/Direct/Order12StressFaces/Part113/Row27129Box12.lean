module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27129 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27129_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27129Pattern row27129Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27129_12_start : Option (Grid 12) := box27129_12_startRows.map Grid.ofRows
private theorem box27129_12_start_eq : (some (angleStart row27129Pattern row27129Cuts (208221114021707, 208590549928640))) = box27129_12_start := by decide +kernel

private def box27129_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_start.bind (run row27129Orientation.signs 7 0x649554a350a3a043549190419031))).map Grid.toRows)
private def box27129_12_gram0_run0 : Option (Grid 12) := box27129_12_gram0_run0Rows.map Grid.ofRows
private theorem box27129_12_gram0_run0_eq : (box27129_12_start.bind (run row27129Orientation.signs 7 0x649554a350a3a043549190419031)) = box27129_12_gram0_run0 := by decide +kernel

private theorem box27129_12_gram0_run : box27129_12_start.bind (run row27129Orientation.signs 7 0x649554a350a3a043549190419031) = box27129_12_gram0_run0 :=
  box27129_12_gram0_run0_eq

private def box27129_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram0_run0 0 0 0 6 (117589355706549) false).map Grid.toRows)
private def box27129_12_gram0_left : Option (Grid 12) := box27129_12_gram0_leftRows.map Grid.ofRows
private theorem box27129_12_gram0_left_eq : splitChild? row27129Orientation.signs box27129_12_gram0_run0 0 0 0 6 (117589355706549) false = box27129_12_gram0_left := by decide +kernel

private def box27129_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram0_run0 0 0 0 6 (117589355706549) true).map Grid.toRows)
private def box27129_12_gram0_right : Option (Grid 12) := box27129_12_gram0_rightRows.map Grid.ofRows
private theorem box27129_12_gram0_right_eq : splitChild? row27129Orientation.signs box27129_12_gram0_run0 0 0 0 6 (117589355706549) true = box27129_12_gram0_right := by decide +kernel

private theorem box27129_12_gram1_run : box27129_12_gram0_left.bind (run row27129Orientation.signs 0 0x0) = box27129_12_gram0_left :=
  run_from_zero row27129Orientation.signs 0 box27129_12_gram0_left

private def box27129_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram0_left 0 0 4 6 (-129650662833183) false).map Grid.toRows)
private def box27129_12_gram1_left : Option (Grid 12) := box27129_12_gram1_leftRows.map Grid.ofRows
private theorem box27129_12_gram1_left_eq : splitChild? row27129Orientation.signs box27129_12_gram0_left 0 0 4 6 (-129650662833183) false = box27129_12_gram1_left := by decide +kernel

private def box27129_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram0_left 0 0 4 6 (-129650662833183) true).map Grid.toRows)
private def box27129_12_gram1_right : Option (Grid 12) := box27129_12_gram1_rightRows.map Grid.ofRows
private theorem box27129_12_gram1_right_eq : splitChild? row27129Orientation.signs box27129_12_gram0_left 0 0 4 6 (-129650662833183) true = box27129_12_gram1_right := by decide +kernel

private theorem box27129_12_gram2_run : box27129_12_gram1_left.bind (run row27129Orientation.signs 0 0x0) = box27129_12_gram1_left :=
  run_from_zero row27129Orientation.signs 0 box27129_12_gram1_left

private def box27129_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram1_left 0 0 0 6 (72088758595503) false).map Grid.toRows)
private def box27129_12_gram2_left : Option (Grid 12) := box27129_12_gram2_leftRows.map Grid.ofRows
private theorem box27129_12_gram2_left_eq : splitChild? row27129Orientation.signs box27129_12_gram1_left 0 0 0 6 (72088758595503) false = box27129_12_gram2_left := by decide +kernel

private def box27129_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram1_left 0 0 0 6 (72088758595503) true).map Grid.toRows)
private def box27129_12_gram2_right : Option (Grid 12) := box27129_12_gram2_rightRows.map Grid.ofRows
private theorem box27129_12_gram2_right_eq : splitChild? row27129Orientation.signs box27129_12_gram1_left 0 0 0 6 (72088758595503) true = box27129_12_gram2_right := by decide +kernel

private theorem box27129_12_gram3_run : box27129_12_gram2_left.bind (run row27129Orientation.signs 0 0x0) = box27129_12_gram2_left :=
  run_from_zero row27129Orientation.signs 0 box27129_12_gram2_left

private def box27129_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram2_left 0 0 4 6 (-169120606380912) false).map Grid.toRows)
private def box27129_12_gram3_left : Option (Grid 12) := box27129_12_gram3_leftRows.map Grid.ofRows
private theorem box27129_12_gram3_left_eq : splitChild? row27129Orientation.signs box27129_12_gram2_left 0 0 4 6 (-169120606380912) false = box27129_12_gram3_left := by decide +kernel

private def box27129_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram2_left 0 0 4 6 (-169120606380912) true).map Grid.toRows)
private def box27129_12_gram3_right : Option (Grid 12) := box27129_12_gram3_rightRows.map Grid.ofRows
private theorem box27129_12_gram3_right_eq : splitChild? row27129Orientation.signs box27129_12_gram2_left 0 0 4 6 (-169120606380912) true = box27129_12_gram3_right := by decide +kernel

private def box27129_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram3_left.bind (run row27129Orientation.signs 5 0x60a4a094a964a0649064))).map Grid.toRows)
private def box27129_12_gram4_run0 : Option (Grid 12) := box27129_12_gram4_run0Rows.map Grid.ofRows
private theorem box27129_12_gram4_run0_eq : (box27129_12_gram3_left.bind (run row27129Orientation.signs 5 0x60a4a094a964a0649064)) = box27129_12_gram4_run0 := by decide +kernel

private theorem box27129_12_gram4_run : box27129_12_gram3_left.bind (run row27129Orientation.signs 5 0x60a4a094a964a0649064) = box27129_12_gram4_run0 :=
  box27129_12_gram4_run0_eq

def box27129_12_gram4 : Tree 12 := .close 5 0x60a4a094a964a0649064
private theorem box27129_12_gram4_checked : box27129_12_gram4.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box27129_12_gram4_run (by decide +kernel)

private def box27129_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram3_right.bind (run row27129Orientation.signs 3 0x506450415460))).map Grid.toRows)
private def box27129_12_gram5_run0 : Option (Grid 12) := box27129_12_gram5_run0Rows.map Grid.ofRows
private theorem box27129_12_gram5_run0_eq : (box27129_12_gram3_right.bind (run row27129Orientation.signs 3 0x506450415460)) = box27129_12_gram5_run0 := by decide +kernel

private theorem box27129_12_gram5_run : box27129_12_gram3_right.bind (run row27129Orientation.signs 3 0x506450415460) = box27129_12_gram5_run0 :=
  box27129_12_gram5_run0_eq

def box27129_12_gram5 : Tree 12 := .close 3 0x506450415460
private theorem box27129_12_gram5_checked : box27129_12_gram5.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box27129_12_gram5_run (by decide +kernel)

def box27129_12_gram3 : Tree 12 := .split 0 0x0 4 6 (-169120606380912) box27129_12_gram4 box27129_12_gram5
private theorem box27129_12_gram3_checked : box27129_12_gram3.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box27129_12_gram3_run box27129_12_gram3_left_eq box27129_12_gram3_right_eq box27129_12_gram4_checked box27129_12_gram5_checked

private def box27129_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram2_right.bind (run row27129Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27129_12_gram6_run0 : Option (Grid 12) := box27129_12_gram6_run0Rows.map Grid.ofRows
private theorem box27129_12_gram6_run0_eq : (box27129_12_gram2_right.bind (run row27129Orientation.signs 1 0x6120)) = box27129_12_gram6_run0 := by decide +kernel

private theorem box27129_12_gram6_run : box27129_12_gram2_right.bind (run row27129Orientation.signs 1 0x6120) = box27129_12_gram6_run0 :=
  box27129_12_gram6_run0_eq

private def box27129_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram6_run0 0 0 4 6 (-169120606380912) false).map Grid.toRows)
private def box27129_12_gram6_left : Option (Grid 12) := box27129_12_gram6_leftRows.map Grid.ofRows
private theorem box27129_12_gram6_left_eq : splitChild? row27129Orientation.signs box27129_12_gram6_run0 0 0 4 6 (-169120606380912) false = box27129_12_gram6_left := by decide +kernel

private def box27129_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram6_run0 0 0 4 6 (-169120606380912) true).map Grid.toRows)
private def box27129_12_gram6_right : Option (Grid 12) := box27129_12_gram6_rightRows.map Grid.ofRows
private theorem box27129_12_gram6_right_eq : splitChild? row27129Orientation.signs box27129_12_gram6_run0 0 0 4 6 (-169120606380912) true = box27129_12_gram6_right := by decide +kernel

private theorem box27129_12_gram7_run : box27129_12_gram6_left.bind (run row27129Orientation.signs 0 0x0) = box27129_12_gram6_left :=
  run_from_zero row27129Orientation.signs 0 box27129_12_gram6_left

private def box27129_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram6_left 0 0 0 6 (94839057151026) false).map Grid.toRows)
private def box27129_12_gram7_left : Option (Grid 12) := box27129_12_gram7_leftRows.map Grid.ofRows
private theorem box27129_12_gram7_left_eq : splitChild? row27129Orientation.signs box27129_12_gram6_left 0 0 0 6 (94839057151026) false = box27129_12_gram7_left := by decide +kernel

private def box27129_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram6_left 0 0 0 6 (94839057151026) true).map Grid.toRows)
private def box27129_12_gram7_right : Option (Grid 12) := box27129_12_gram7_rightRows.map Grid.ofRows
private theorem box27129_12_gram7_right_eq : splitChild? row27129Orientation.signs box27129_12_gram6_left 0 0 0 6 (94839057151026) true = box27129_12_gram7_right := by decide +kernel

private def box27129_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram7_left.bind (run row27129Orientation.signs 2 0x90616140))).map Grid.toRows)
private def box27129_12_gram8_run0 : Option (Grid 12) := box27129_12_gram8_run0Rows.map Grid.ofRows
private theorem box27129_12_gram8_run0_eq : (box27129_12_gram7_left.bind (run row27129Orientation.signs 2 0x90616140)) = box27129_12_gram8_run0 := by decide +kernel

private theorem box27129_12_gram8_run : box27129_12_gram7_left.bind (run row27129Orientation.signs 2 0x90616140) = box27129_12_gram8_run0 :=
  box27129_12_gram8_run0_eq

private def box27129_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram8_run0 0 0 4 6 (-188855578154776) false).map Grid.toRows)
private def box27129_12_gram8_left : Option (Grid 12) := box27129_12_gram8_leftRows.map Grid.ofRows
private theorem box27129_12_gram8_left_eq : splitChild? row27129Orientation.signs box27129_12_gram8_run0 0 0 4 6 (-188855578154776) false = box27129_12_gram8_left := by decide +kernel

private def box27129_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram8_run0 0 0 4 6 (-188855578154776) true).map Grid.toRows)
private def box27129_12_gram8_right : Option (Grid 12) := box27129_12_gram8_rightRows.map Grid.ofRows
private theorem box27129_12_gram8_right_eq : splitChild? row27129Orientation.signs box27129_12_gram8_run0 0 0 4 6 (-188855578154776) true = box27129_12_gram8_right := by decide +kernel

private def box27129_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram8_left.bind (run row27129Orientation.signs 4 0xa094a964a0649064))).map Grid.toRows)
private def box27129_12_gram9_run0 : Option (Grid 12) := box27129_12_gram9_run0Rows.map Grid.ofRows
private theorem box27129_12_gram9_run0_eq : (box27129_12_gram8_left.bind (run row27129Orientation.signs 4 0xa094a964a0649064)) = box27129_12_gram9_run0 := by decide +kernel

private theorem box27129_12_gram9_run : box27129_12_gram8_left.bind (run row27129Orientation.signs 4 0xa094a964a0649064) = box27129_12_gram9_run0 :=
  box27129_12_gram9_run0_eq

def box27129_12_gram9 : Tree 12 := .close 4 0xa094a964a0649064
private theorem box27129_12_gram9_checked : box27129_12_gram9.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27129_12_gram9_run (by decide +kernel)

private def box27129_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram8_right.bind (run row27129Orientation.signs 2 0x60949064))).map Grid.toRows)
private def box27129_12_gram10_run0 : Option (Grid 12) := box27129_12_gram10_run0Rows.map Grid.ofRows
private theorem box27129_12_gram10_run0_eq : (box27129_12_gram8_right.bind (run row27129Orientation.signs 2 0x60949064)) = box27129_12_gram10_run0 := by decide +kernel

private theorem box27129_12_gram10_run : box27129_12_gram8_right.bind (run row27129Orientation.signs 2 0x60949064) = box27129_12_gram10_run0 :=
  box27129_12_gram10_run0_eq

def box27129_12_gram10 : Tree 12 := .close 2 0x60949064
private theorem box27129_12_gram10_checked : box27129_12_gram10.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27129_12_gram10_run (by decide +kernel)

def box27129_12_gram8 : Tree 12 := .split 2 0x90616140 4 6 (-188855578154776) box27129_12_gram9 box27129_12_gram10
private theorem box27129_12_gram8_checked : box27129_12_gram8.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box27129_12_gram8_run box27129_12_gram8_left_eq box27129_12_gram8_right_eq box27129_12_gram9_checked box27129_12_gram10_checked

private def box27129_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120))).map Grid.toRows)
private def box27129_12_gram11_run0 : Option (Grid 12) := box27129_12_gram11_run0Rows.map Grid.ofRows
private theorem box27129_12_gram11_run0_eq : (box27129_12_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120)) = box27129_12_gram11_run0 := by decide +kernel

private theorem box27129_12_gram11_run : box27129_12_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120) = box27129_12_gram11_run0 :=
  box27129_12_gram11_run0_eq

private def box27129_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram11_run0 0 0 4 6 (-188855578154776) false).map Grid.toRows)
private def box27129_12_gram11_left : Option (Grid 12) := box27129_12_gram11_leftRows.map Grid.ofRows
private theorem box27129_12_gram11_left_eq : splitChild? row27129Orientation.signs box27129_12_gram11_run0 0 0 4 6 (-188855578154776) false = box27129_12_gram11_left := by decide +kernel

private def box27129_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram11_run0 0 0 4 6 (-188855578154776) true).map Grid.toRows)
private def box27129_12_gram11_right : Option (Grid 12) := box27129_12_gram11_rightRows.map Grid.ofRows
private theorem box27129_12_gram11_right_eq : splitChild? row27129Orientation.signs box27129_12_gram11_run0 0 0 4 6 (-188855578154776) true = box27129_12_gram11_right := by decide +kernel

private def box27129_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram11_left.bind (run row27129Orientation.signs 3 0x639493a4a964))).map Grid.toRows)
private def box27129_12_gram12_run0 : Option (Grid 12) := box27129_12_gram12_run0Rows.map Grid.ofRows
private theorem box27129_12_gram12_run0_eq : (box27129_12_gram11_left.bind (run row27129Orientation.signs 3 0x639493a4a964)) = box27129_12_gram12_run0 := by decide +kernel

private theorem box27129_12_gram12_run : box27129_12_gram11_left.bind (run row27129Orientation.signs 3 0x639493a4a964) = box27129_12_gram12_run0 :=
  box27129_12_gram12_run0_eq

private def box27129_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram12_run0 0 0 0 6 (106214206428787) false).map Grid.toRows)
private def box27129_12_gram12_left : Option (Grid 12) := box27129_12_gram12_leftRows.map Grid.ofRows
private theorem box27129_12_gram12_left_eq : splitChild? row27129Orientation.signs box27129_12_gram12_run0 0 0 0 6 (106214206428787) false = box27129_12_gram12_left := by decide +kernel

private def box27129_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram12_run0 0 0 0 6 (106214206428787) true).map Grid.toRows)
private def box27129_12_gram12_right : Option (Grid 12) := box27129_12_gram12_rightRows.map Grid.ofRows
private theorem box27129_12_gram12_right_eq : splitChild? row27129Orientation.signs box27129_12_gram12_run0 0 0 0 6 (106214206428787) true = box27129_12_gram12_right := by decide +kernel

private def box27129_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram12_left.bind (run row27129Orientation.signs 4 0x3160614061306310))).map Grid.toRows)
private def box27129_12_gram13_run0 : Option (Grid 12) := box27129_12_gram13_run0Rows.map Grid.ofRows
private theorem box27129_12_gram13_run0_eq : (box27129_12_gram12_left.bind (run row27129Orientation.signs 4 0x3160614061306310)) = box27129_12_gram13_run0 := by decide +kernel

private theorem box27129_12_gram13_run : box27129_12_gram12_left.bind (run row27129Orientation.signs 4 0x3160614061306310) = box27129_12_gram13_run0 :=
  box27129_12_gram13_run0_eq

def box27129_12_gram13 : Tree 12 := .close 4 0x3160614061306310
private theorem box27129_12_gram13_checked : box27129_12_gram13.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box27129_12_gram13_run (by decide +kernel)

private def box27129_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram12_right.bind (run row27129Orientation.signs 10 0x60a4a064a053a062a29192615061216061406120))).map Grid.toRows)
private def box27129_12_gram14_run0 : Option (Grid 12) := box27129_12_gram14_run0Rows.map Grid.ofRows
private theorem box27129_12_gram14_run0_eq : (box27129_12_gram12_right.bind (run row27129Orientation.signs 10 0x60a4a064a053a062a29192615061216061406120)) = box27129_12_gram14_run0 := by decide +kernel

private theorem box27129_12_gram14_run : box27129_12_gram12_right.bind (run row27129Orientation.signs 10 0x60a4a064a053a062a29192615061216061406120) = box27129_12_gram14_run0 :=
  box27129_12_gram14_run0_eq

def box27129_12_gram14 : Tree 12 := .close 10 0x60a4a064a053a062a29192615061216061406120
private theorem box27129_12_gram14_checked : box27129_12_gram14.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box27129_12_gram14_run (by decide +kernel)

def box27129_12_gram12 : Tree 12 := .split 3 0x639493a4a964 0 6 (106214206428787) box27129_12_gram13 box27129_12_gram14
private theorem box27129_12_gram12_checked : box27129_12_gram12.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box27129_12_gram12_run box27129_12_gram12_left_eq box27129_12_gram12_right_eq box27129_12_gram13_checked box27129_12_gram14_checked

private def box27129_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram11_right.bind (run row27129Orientation.signs 2 0x60949064))).map Grid.toRows)
private def box27129_12_gram15_run0 : Option (Grid 12) := box27129_12_gram15_run0Rows.map Grid.ofRows
private theorem box27129_12_gram15_run0_eq : (box27129_12_gram11_right.bind (run row27129Orientation.signs 2 0x60949064)) = box27129_12_gram15_run0 := by decide +kernel

private theorem box27129_12_gram15_run : box27129_12_gram11_right.bind (run row27129Orientation.signs 2 0x60949064) = box27129_12_gram15_run0 :=
  box27129_12_gram15_run0_eq

def box27129_12_gram15 : Tree 12 := .close 2 0x60949064
private theorem box27129_12_gram15_checked : box27129_12_gram15.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box27129_12_gram15_run (by decide +kernel)

def box27129_12_gram11 : Tree 12 := .split 3 0x906161406120 4 6 (-188855578154776) box27129_12_gram12 box27129_12_gram15
private theorem box27129_12_gram11_checked : box27129_12_gram11.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box27129_12_gram11_run box27129_12_gram11_left_eq box27129_12_gram11_right_eq box27129_12_gram12_checked box27129_12_gram15_checked

def box27129_12_gram7 : Tree 12 := .split 0 0x0 0 6 (94839057151026) box27129_12_gram8 box27129_12_gram11
private theorem box27129_12_gram7_checked : box27129_12_gram7.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box27129_12_gram7_run box27129_12_gram7_left_eq box27129_12_gram7_right_eq box27129_12_gram8_checked box27129_12_gram11_checked

private def box27129_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram6_right.bind (run row27129Orientation.signs 7 0xa094a964a064906464a0a096a964))).map Grid.toRows)
private def box27129_12_gram16_run0 : Option (Grid 12) := box27129_12_gram16_run0Rows.map Grid.ofRows
private theorem box27129_12_gram16_run0_eq : (box27129_12_gram6_right.bind (run row27129Orientation.signs 7 0xa094a964a064906464a0a096a964)) = box27129_12_gram16_run0 := by decide +kernel

private theorem box27129_12_gram16_run : box27129_12_gram6_right.bind (run row27129Orientation.signs 7 0xa094a964a064906464a0a096a964) = box27129_12_gram16_run0 :=
  box27129_12_gram16_run0_eq

def box27129_12_gram16 : Tree 12 := .close 7 0xa094a964a064906464a0a096a964
private theorem box27129_12_gram16_checked : box27129_12_gram16.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27129_12_gram16_run (by decide +kernel)

def box27129_12_gram6 : Tree 12 := .split 1 0x6120 4 6 (-169120606380912) box27129_12_gram7 box27129_12_gram16
private theorem box27129_12_gram6_checked : box27129_12_gram6.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27129_12_gram6_run box27129_12_gram6_left_eq box27129_12_gram6_right_eq box27129_12_gram7_checked box27129_12_gram16_checked

def box27129_12_gram2 : Tree 12 := .split 0 0x0 0 6 (72088758595503) box27129_12_gram3 box27129_12_gram6
private theorem box27129_12_gram2_checked : box27129_12_gram2.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27129_12_gram2_run box27129_12_gram2_left_eq box27129_12_gram2_right_eq box27129_12_gram3_checked box27129_12_gram6_checked

private def box27129_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram1_right.bind (run row27129Orientation.signs 13 0x912092a690a690a4a9646054504164a054105496a096a9645064))).map Grid.toRows)
private def box27129_12_gram17_run0 : Option (Grid 12) := box27129_12_gram17_run0Rows.map Grid.ofRows
private theorem box27129_12_gram17_run0_eq : (box27129_12_gram1_right.bind (run row27129Orientation.signs 13 0x912092a690a690a4a9646054504164a054105496a096a9645064)) = box27129_12_gram17_run0 := by decide +kernel

private theorem box27129_12_gram17_run : box27129_12_gram1_right.bind (run row27129Orientation.signs 13 0x912092a690a690a4a9646054504164a054105496a096a9645064) = box27129_12_gram17_run0 :=
  box27129_12_gram17_run0_eq

def box27129_12_gram17 : Tree 12 := .close 13 0x912092a690a690a4a9646054504164a054105496a096a9645064
private theorem box27129_12_gram17_checked : box27129_12_gram17.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box27129_12_gram17_run (by decide +kernel)

def box27129_12_gram1 : Tree 12 := .split 0 0x0 4 6 (-129650662833183) box27129_12_gram2 box27129_12_gram17
private theorem box27129_12_gram1_checked : box27129_12_gram1.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27129_12_gram1_run box27129_12_gram1_left_eq box27129_12_gram1_right_eq box27129_12_gram2_checked box27129_12_gram17_checked

private def box27129_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram0_right.bind (run row27129Orientation.signs 9 0x619595615061619595616195956161956120))).map Grid.toRows)
private def box27129_12_gram18_run0 : Option (Grid 12) := box27129_12_gram18_run0Rows.map Grid.ofRows
private theorem box27129_12_gram18_run0_eq : (box27129_12_gram0_right.bind (run row27129Orientation.signs 9 0x619595615061619595616195956161956120)) = box27129_12_gram18_run0 := by decide +kernel

private theorem box27129_12_gram18_run : box27129_12_gram0_right.bind (run row27129Orientation.signs 9 0x619595615061619595616195956161956120) = box27129_12_gram18_run0 :=
  box27129_12_gram18_run0_eq

private def box27129_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram18_run0 0 0 4 6 (-129650662833183) false).map Grid.toRows)
private def box27129_12_gram18_left : Option (Grid 12) := box27129_12_gram18_leftRows.map Grid.ofRows
private theorem box27129_12_gram18_left_eq : splitChild? row27129Orientation.signs box27129_12_gram18_run0 0 0 4 6 (-129650662833183) false = box27129_12_gram18_left := by decide +kernel

private def box27129_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram18_run0 0 0 4 6 (-129650662833183) true).map Grid.toRows)
private def box27129_12_gram18_right : Option (Grid 12) := box27129_12_gram18_rightRows.map Grid.ofRows
private theorem box27129_12_gram18_right_eq : splitChild? row27129Orientation.signs box27129_12_gram18_run0 0 0 4 6 (-129650662833183) true = box27129_12_gram18_right := by decide +kernel

private theorem box27129_12_gram19_run : box27129_12_gram18_left.bind (run row27129Orientation.signs 0 0x0) = box27129_12_gram18_left :=
  run_from_zero row27129Orientation.signs 0 box27129_12_gram18_left

private def box27129_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram18_left 0 0 0 6 (163089952817594) false).map Grid.toRows)
private def box27129_12_gram19_left : Option (Grid 12) := box27129_12_gram19_leftRows.map Grid.ofRows
private theorem box27129_12_gram19_left_eq : splitChild? row27129Orientation.signs box27129_12_gram18_left 0 0 0 6 (163089952817594) false = box27129_12_gram19_left := by decide +kernel

private def box27129_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram18_left 0 0 0 6 (163089952817594) true).map Grid.toRows)
private def box27129_12_gram19_right : Option (Grid 12) := box27129_12_gram19_rightRows.map Grid.ofRows
private theorem box27129_12_gram19_right_eq : splitChild? row27129Orientation.signs box27129_12_gram18_left 0 0 0 6 (163089952817594) true = box27129_12_gram19_right := by decide +kernel

private def box27129_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram19_left.bind (run row27129Orientation.signs 1 0x7062))).map Grid.toRows)
private def box27129_12_gram20_run0 : Option (Grid 12) := box27129_12_gram20_run0Rows.map Grid.ofRows
private theorem box27129_12_gram20_run0_eq : (box27129_12_gram19_left.bind (run row27129Orientation.signs 1 0x7062)) = box27129_12_gram20_run0 := by decide +kernel

private theorem box27129_12_gram20_run : box27129_12_gram19_left.bind (run row27129Orientation.signs 1 0x7062) = box27129_12_gram20_run0 :=
  box27129_12_gram20_run0_eq

private def box27129_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram20_run0 0 0 4 6 (-169120606380912) false).map Grid.toRows)
private def box27129_12_gram20_left : Option (Grid 12) := box27129_12_gram20_leftRows.map Grid.ofRows
private theorem box27129_12_gram20_left_eq : splitChild? row27129Orientation.signs box27129_12_gram20_run0 0 0 4 6 (-169120606380912) false = box27129_12_gram20_left := by decide +kernel

private def box27129_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram20_run0 0 0 4 6 (-169120606380912) true).map Grid.toRows)
private def box27129_12_gram20_right : Option (Grid 12) := box27129_12_gram20_rightRows.map Grid.ofRows
private theorem box27129_12_gram20_right_eq : splitChild? row27129Orientation.signs box27129_12_gram20_run0 0 0 4 6 (-169120606380912) true = box27129_12_gram20_right := by decide +kernel

private def box27129_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram20_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_12_gram21_run0 : Option (Grid 12) := box27129_12_gram21_run0Rows.map Grid.ofRows
private theorem box27129_12_gram21_run0_eq : (box27129_12_gram20_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_12_gram21_run0 := by decide +kernel

private theorem box27129_12_gram21_run : box27129_12_gram20_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_12_gram21_run0 :=
  box27129_12_gram21_run0_eq

private def box27129_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram21_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27129_12_gram21_left : Option (Grid 12) := box27129_12_gram21_leftRows.map Grid.ofRows
private theorem box27129_12_gram21_left_eq : splitChild? row27129Orientation.signs box27129_12_gram21_run0 0 0 0 6 (140339654262071) false = box27129_12_gram21_left := by decide +kernel

private def box27129_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram21_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27129_12_gram21_right : Option (Grid 12) := box27129_12_gram21_rightRows.map Grid.ofRows
private theorem box27129_12_gram21_right_eq : splitChild? row27129Orientation.signs box27129_12_gram21_run0 0 0 0 6 (140339654262071) true = box27129_12_gram21_right := by decide +kernel

private def box27129_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram21_left.bind (run row27129Orientation.signs 32 0x91629142928182719261982121404230321082a742a6716561a43294a2537642754292615261423176219321a14071402140423076207120321052a742a671a570a561a43294a062754270429261526150414231932154a0a290a940a1402140a130541052a742a6a062a290a062423175403210a2964296a05392619061506121606140))).map Grid.toRows)
private def box27129_12_gram22_run0 : Option (Grid 12) := box27129_12_gram22_run0Rows.map Grid.ofRows
private theorem box27129_12_gram22_run0_eq : (box27129_12_gram21_left.bind (run row27129Orientation.signs 32 0x91629142928182719261982121404230321082a742a6716561a43294a2537642754292615261423176219321a14071402140423076207120321052a742a671a570a561a43294a062754270429261526150414231932154a0a290a940a1402140a130541052a742a6a062a290a062423175403210a2964296a05392619061506121606140)) = box27129_12_gram22_run0 := by decide +kernel

private def box27129_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram22_run0.bind (run row27129Orientation.signs 32 0x91629142928182719261982121404230321082a742a6716561a43294a2537642754292615261423176219321a14071402140423076207120321052a742a671a570a561a4))).map Grid.toRows)
private def box27129_12_gram22_run32 : Option (Grid 12) := box27129_12_gram22_run32Rows.map Grid.ofRows
private theorem box27129_12_gram22_run32_eq : (box27129_12_gram22_run0.bind (run row27129Orientation.signs 32 0x91629142928182719261982121404230321082a742a6716561a43294a2537642754292615261423176219321a14071402140423076207120321052a742a671a570a561a4)) = box27129_12_gram22_run32 := by decide +kernel

private def box27129_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram22_run32.bind (run row27129Orientation.signs 2 0x91629142))).map Grid.toRows)
private def box27129_12_gram22_run64 : Option (Grid 12) := box27129_12_gram22_run64Rows.map Grid.ofRows
private theorem box27129_12_gram22_run64_eq : (box27129_12_gram22_run32.bind (run row27129Orientation.signs 2 0x91629142)) = box27129_12_gram22_run64 := by decide +kernel

private theorem box27129_12_gram22_run : box27129_12_gram21_left.bind (run row27129Orientation.signs 66 0x91629142928182719261982121404230321082a742a6716561a43294a2537642754292615261423176219321a14071402140423076207120321052a742a671a570a561a43294a062754270429261526150414231932154a0a290a940a1402140a130541052a742a6a062a290a062423175403210a2964296a05392619061506121606140) = box27129_12_gram22_run64 :=
  run_from_eq row27129Orientation.signs 32 34 0x91629142928182719261982121404230321082a742a6716561a43294a2537642754292615261423176219321a14071402140423076207120321052a742a671a570a561a43294a062754270429261526150414231932154a0a290a940a1402140a130541052a742a6a062a290a062423175403210a2964296a05392619061506121606140 box27129_12_gram22_run0_eq (run_from_eq row27129Orientation.signs 32 2 0x91629142928182719261982121404230321082a742a6716561a43294a2537642754292615261423176219321a14071402140423076207120321052a742a671a570a561a4 box27129_12_gram22_run32_eq (box27129_12_gram22_run64_eq))

def box27129_12_gram22 : Tree 12 := .close 66 0x91629142928182719261982121404230321082a742a6716561a43294a2537642754292615261423176219321a14071402140423076207120321052a742a671a570a561a43294a062754270429261526150414231932154a0a290a940a1402140a130541052a742a6a062a290a062423175403210a2964296a05392619061506121606140
private theorem box27129_12_gram22_checked : box27129_12_gram22.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box27129_12_gram22_run (by decide +kernel)

private def box27129_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram21_right.bind (run row27129Orientation.signs 32 0x407550a475427042526150614231652154a021404230321052a742a632a66394a0625041a29042907540934093106310a053a06290627062a29154619261906150614260216061406120))).map Grid.toRows)
private def box27129_12_gram23_run0 : Option (Grid 12) := box27129_12_gram23_run0Rows.map Grid.ofRows
private theorem box27129_12_gram23_run0_eq : (box27129_12_gram21_right.bind (run row27129Orientation.signs 32 0x407550a475427042526150614231652154a021404230321052a742a632a66394a0625041a29042907540934093106310a053a06290627062a29154619261906150614260216061406120)) = box27129_12_gram23_run0 := by decide +kernel

private def box27129_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram23_run0.bind (run row27129Orientation.signs 5 0x407550a4754270425261))).map Grid.toRows)
private def box27129_12_gram23_run32 : Option (Grid 12) := box27129_12_gram23_run32Rows.map Grid.ofRows
private theorem box27129_12_gram23_run32_eq : (box27129_12_gram23_run0.bind (run row27129Orientation.signs 5 0x407550a4754270425261)) = box27129_12_gram23_run32 := by decide +kernel

private theorem box27129_12_gram23_run : box27129_12_gram21_right.bind (run row27129Orientation.signs 37 0x407550a475427042526150614231652154a021404230321052a742a632a66394a0625041a29042907540934093106310a053a06290627062a29154619261906150614260216061406120) = box27129_12_gram23_run32 :=
  run_from_eq row27129Orientation.signs 32 5 0x407550a475427042526150614231652154a021404230321052a742a632a66394a0625041a29042907540934093106310a053a06290627062a29154619261906150614260216061406120 box27129_12_gram23_run0_eq (box27129_12_gram23_run32_eq)

def box27129_12_gram23 : Tree 12 := .close 37 0x407550a475427042526150614231652154a021404230321052a742a632a66394a0625041a29042907540934093106310a053a06290627062a29154619261906150614260216061406120
private theorem box27129_12_gram23_checked : box27129_12_gram23.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box27129_12_gram23_run (by decide +kernel)

def box27129_12_gram21 : Tree 12 := .split 1 0xa964 0 6 (140339654262071) box27129_12_gram22 box27129_12_gram23
private theorem box27129_12_gram21_checked : box27129_12_gram21.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box27129_12_gram21_run box27129_12_gram21_left_eq box27129_12_gram21_right_eq box27129_12_gram22_checked box27129_12_gram23_checked

private def box27129_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram20_right.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_12_gram24_run0 : Option (Grid 12) := box27129_12_gram24_run0Rows.map Grid.ofRows
private theorem box27129_12_gram24_run0_eq : (box27129_12_gram20_right.bind (run row27129Orientation.signs 1 0xa964)) = box27129_12_gram24_run0 := by decide +kernel

private theorem box27129_12_gram24_run : box27129_12_gram20_right.bind (run row27129Orientation.signs 1 0xa964) = box27129_12_gram24_run0 :=
  box27129_12_gram24_run0_eq

private def box27129_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram24_run0 0 0 0 6 (140339654262071) false).map Grid.toRows)
private def box27129_12_gram24_left : Option (Grid 12) := box27129_12_gram24_leftRows.map Grid.ofRows
private theorem box27129_12_gram24_left_eq : splitChild? row27129Orientation.signs box27129_12_gram24_run0 0 0 0 6 (140339654262071) false = box27129_12_gram24_left := by decide +kernel

private def box27129_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram24_run0 0 0 0 6 (140339654262071) true).map Grid.toRows)
private def box27129_12_gram24_right : Option (Grid 12) := box27129_12_gram24_rightRows.map Grid.ofRows
private theorem box27129_12_gram24_right_eq : splitChild? row27129Orientation.signs box27129_12_gram24_run0 0 0 0 6 (140339654262071) true = box27129_12_gram24_right := by decide +kernel

private theorem box27129_12_gram25_run : box27129_12_gram24_left.bind (run row27129Orientation.signs 0 0x0) = box27129_12_gram24_left :=
  run_from_zero row27129Orientation.signs 0 box27129_12_gram24_left

private def box27129_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram24_left 0 0 4 6 (-149385634607048) false).map Grid.toRows)
private def box27129_12_gram25_left : Option (Grid 12) := box27129_12_gram25_leftRows.map Grid.ofRows
private theorem box27129_12_gram25_left_eq : splitChild? row27129Orientation.signs box27129_12_gram24_left 0 0 4 6 (-149385634607048) false = box27129_12_gram25_left := by decide +kernel

private def box27129_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram24_left 0 0 4 6 (-149385634607048) true).map Grid.toRows)
private def box27129_12_gram25_right : Option (Grid 12) := box27129_12_gram25_rightRows.map Grid.ofRows
private theorem box27129_12_gram25_right_eq : splitChild? row27129Orientation.signs box27129_12_gram24_left 0 0 4 6 (-149385634607048) true = box27129_12_gram25_right := by decide +kernel

private def box27129_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram25_left.bind (run row27129Orientation.signs 4 0x6094906490616140))).map Grid.toRows)
private def box27129_12_gram26_run0 : Option (Grid 12) := box27129_12_gram26_run0Rows.map Grid.ofRows
private theorem box27129_12_gram26_run0_eq : (box27129_12_gram25_left.bind (run row27129Orientation.signs 4 0x6094906490616140)) = box27129_12_gram26_run0 := by decide +kernel

private theorem box27129_12_gram26_run : box27129_12_gram25_left.bind (run row27129Orientation.signs 4 0x6094906490616140) = box27129_12_gram26_run0 :=
  box27129_12_gram26_run0_eq

def box27129_12_gram26 : Tree 12 := .close 4 0x6094906490616140
private theorem box27129_12_gram26_checked : box27129_12_gram26.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box27129_12_gram26_run (by decide +kernel)

private def box27129_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram25_right.bind (run row27129Orientation.signs 4 0x9061904191606140))).map Grid.toRows)
private def box27129_12_gram27_run0 : Option (Grid 12) := box27129_12_gram27_run0Rows.map Grid.ofRows
private theorem box27129_12_gram27_run0_eq : (box27129_12_gram25_right.bind (run row27129Orientation.signs 4 0x9061904191606140)) = box27129_12_gram27_run0 := by decide +kernel

private theorem box27129_12_gram27_run : box27129_12_gram25_right.bind (run row27129Orientation.signs 4 0x9061904191606140) = box27129_12_gram27_run0 :=
  box27129_12_gram27_run0_eq

def box27129_12_gram27 : Tree 12 := .close 4 0x9061904191606140
private theorem box27129_12_gram27_checked : box27129_12_gram27.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box27129_12_gram27_run (by decide +kernel)

def box27129_12_gram25 : Tree 12 := .split 0 0x0 4 6 (-149385634607048) box27129_12_gram26 box27129_12_gram27
private theorem box27129_12_gram25_checked : box27129_12_gram25.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box27129_12_gram25_run box27129_12_gram25_left_eq box27129_12_gram25_right_eq box27129_12_gram26_checked box27129_12_gram27_checked

private def box27129_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram24_right.bind (run row27129Orientation.signs 21 0x4230321042a6a276764232414231214042a6a29492614231216032104296619595619261426021606120))).map Grid.toRows)
private def box27129_12_gram28_run0 : Option (Grid 12) := box27129_12_gram28_run0Rows.map Grid.ofRows
private theorem box27129_12_gram28_run0_eq : (box27129_12_gram24_right.bind (run row27129Orientation.signs 21 0x4230321042a6a276764232414231214042a6a29492614231216032104296619595619261426021606120)) = box27129_12_gram28_run0 := by decide +kernel

private theorem box27129_12_gram28_run : box27129_12_gram24_right.bind (run row27129Orientation.signs 21 0x4230321042a6a276764232414231214042a6a29492614231216032104296619595619261426021606120) = box27129_12_gram28_run0 :=
  box27129_12_gram28_run0_eq

def box27129_12_gram28 : Tree 12 := .close 21 0x4230321042a6a276764232414231214042a6a29492614231216032104296619595619261426021606120
private theorem box27129_12_gram28_checked : box27129_12_gram28.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box27129_12_gram28_run (by decide +kernel)

def box27129_12_gram24 : Tree 12 := .split 1 0xa964 0 6 (140339654262071) box27129_12_gram25 box27129_12_gram28
private theorem box27129_12_gram24_checked : box27129_12_gram24.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box27129_12_gram24_run box27129_12_gram24_left_eq box27129_12_gram24_right_eq box27129_12_gram25_checked box27129_12_gram28_checked

def box27129_12_gram20 : Tree 12 := .split 1 0x7062 4 6 (-169120606380912) box27129_12_gram21 box27129_12_gram24
private theorem box27129_12_gram20_checked : box27129_12_gram20.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box27129_12_gram20_run box27129_12_gram20_left_eq box27129_12_gram20_right_eq box27129_12_gram21_checked box27129_12_gram24_checked

private def box27129_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram19_right.bind (run row27129Orientation.signs 5 0x61202196926121606120))).map Grid.toRows)
private def box27129_12_gram29_run0 : Option (Grid 12) := box27129_12_gram29_run0Rows.map Grid.ofRows
private theorem box27129_12_gram29_run0_eq : (box27129_12_gram19_right.bind (run row27129Orientation.signs 5 0x61202196926121606120)) = box27129_12_gram29_run0 := by decide +kernel

private theorem box27129_12_gram29_run : box27129_12_gram19_right.bind (run row27129Orientation.signs 5 0x61202196926121606120) = box27129_12_gram29_run0 :=
  box27129_12_gram29_run0_eq

def box27129_12_gram29 : Tree 12 := .close 5 0x61202196926121606120
private theorem box27129_12_gram29_checked : box27129_12_gram29.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box27129_12_gram29_run (by decide +kernel)

def box27129_12_gram19 : Tree 12 := .split 0 0x0 0 6 (163089952817594) box27129_12_gram20 box27129_12_gram29
private theorem box27129_12_gram19_checked : box27129_12_gram19.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box27129_12_gram19_run box27129_12_gram19_left_eq box27129_12_gram19_right_eq box27129_12_gram20_checked box27129_12_gram29_checked

private def box27129_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram18_right.bind (run row27129Orientation.signs 3 0x7062549676a4))).map Grid.toRows)
private def box27129_12_gram30_run0 : Option (Grid 12) := box27129_12_gram30_run0Rows.map Grid.ofRows
private theorem box27129_12_gram30_run0_eq : (box27129_12_gram18_right.bind (run row27129Orientation.signs 3 0x7062549676a4)) = box27129_12_gram30_run0 := by decide +kernel

private theorem box27129_12_gram30_run : box27129_12_gram18_right.bind (run row27129Orientation.signs 3 0x7062549676a4) = box27129_12_gram30_run0 :=
  box27129_12_gram30_run0_eq

private def box27129_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram30_run0 0 0 0 6 (163089952817594) false).map Grid.toRows)
private def box27129_12_gram30_left : Option (Grid 12) := box27129_12_gram30_leftRows.map Grid.ofRows
private theorem box27129_12_gram30_left_eq : splitChild? row27129Orientation.signs box27129_12_gram30_run0 0 0 0 6 (163089952817594) false = box27129_12_gram30_left := by decide +kernel

private def box27129_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_12_gram30_run0 0 0 0 6 (163089952817594) true).map Grid.toRows)
private def box27129_12_gram30_right : Option (Grid 12) := box27129_12_gram30_rightRows.map Grid.ofRows
private theorem box27129_12_gram30_right_eq : splitChild? row27129Orientation.signs box27129_12_gram30_run0 0 0 0 6 (163089952817594) true = box27129_12_gram30_right := by decide +kernel

private def box27129_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram30_left.bind (run row27129Orientation.signs 15 0x506454636453654363726072637032707640734073203210706221607640))).map Grid.toRows)
private def box27129_12_gram31_run0 : Option (Grid 12) := box27129_12_gram31_run0Rows.map Grid.ofRows
private theorem box27129_12_gram31_run0_eq : (box27129_12_gram30_left.bind (run row27129Orientation.signs 15 0x506454636453654363726072637032707640734073203210706221607640)) = box27129_12_gram31_run0 := by decide +kernel

private theorem box27129_12_gram31_run : box27129_12_gram30_left.bind (run row27129Orientation.signs 15 0x506454636453654363726072637032707640734073203210706221607640) = box27129_12_gram31_run0 :=
  box27129_12_gram31_run0_eq

def box27129_12_gram31 : Tree 12 := .close 15 0x506454636453654363726072637032707640734073203210706221607640
private theorem box27129_12_gram31_checked : box27129_12_gram31.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box27129_12_gram31_run (by decide +kernel)

private def box27129_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_12_gram30_right.bind (run row27129Orientation.signs 5 0x61202196926121606120))).map Grid.toRows)
private def box27129_12_gram32_run0 : Option (Grid 12) := box27129_12_gram32_run0Rows.map Grid.ofRows
private theorem box27129_12_gram32_run0_eq : (box27129_12_gram30_right.bind (run row27129Orientation.signs 5 0x61202196926121606120)) = box27129_12_gram32_run0 := by decide +kernel

private theorem box27129_12_gram32_run : box27129_12_gram30_right.bind (run row27129Orientation.signs 5 0x61202196926121606120) = box27129_12_gram32_run0 :=
  box27129_12_gram32_run0_eq

def box27129_12_gram32 : Tree 12 := .close 5 0x61202196926121606120
private theorem box27129_12_gram32_checked : box27129_12_gram32.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box27129_12_gram32_run (by decide +kernel)

def box27129_12_gram30 : Tree 12 := .split 3 0x7062549676a4 0 6 (163089952817594) box27129_12_gram31 box27129_12_gram32
private theorem box27129_12_gram30_checked : box27129_12_gram30.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box27129_12_gram30_run box27129_12_gram30_left_eq box27129_12_gram30_right_eq box27129_12_gram31_checked box27129_12_gram32_checked

def box27129_12_gram18 : Tree 12 := .split 9 0x619595615061619595616195956161956120 4 6 (-129650662833183) box27129_12_gram19 box27129_12_gram30
private theorem box27129_12_gram18_checked : box27129_12_gram18.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27129_12_gram18_run box27129_12_gram18_left_eq box27129_12_gram18_right_eq box27129_12_gram19_checked box27129_12_gram30_checked

def box27129_12_gram0 : Tree 12 := .split 7 0x649554a350a3a043549190419031 0 6 (117589355706549) box27129_12_gram1 box27129_12_gram18
private theorem box27129_12_gram0_checked : box27129_12_gram0.checkToFrom row27129Orientation.signs (fun _ => false) box27129_12_start = true :=
  Tree.checkToFrom_split_eq box27129_12_gram0_run box27129_12_gram0_left_eq box27129_12_gram0_right_eq box27129_12_gram1_checked box27129_12_gram18_checked

def box27129_12 : CoherenceTree 12 := .box box27129_12_gram0

theorem box27129_12_checked : box27129_12.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27129Pattern) (s := row27129Orientation.signs) (cuts := row27129Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27129_12_gram0)
    box27129_12_start_eq box27129_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
