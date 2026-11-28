module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27129 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27129_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27129Pattern row27129Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27129_15_start : Option (Grid 12) := box27129_15_startRows.map Grid.ofRows
private theorem box27129_15_start_eq : (some (angleStart row27129Pattern row27129Cuts (209329421742506, 209698857649439))) = box27129_15_start := by decide +kernel

private def box27129_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_start.bind (run row27129Orientation.signs 7 0x649554a350a3a043549190419031))).map Grid.toRows)
private def box27129_15_gram0_run0 : Option (Grid 12) := box27129_15_gram0_run0Rows.map Grid.ofRows
private theorem box27129_15_gram0_run0_eq : (box27129_15_start.bind (run row27129Orientation.signs 7 0x649554a350a3a043549190419031)) = box27129_15_gram0_run0 := by decide +kernel

private theorem box27129_15_gram0_run : box27129_15_start.bind (run row27129Orientation.signs 7 0x649554a350a3a043549190419031) = box27129_15_gram0_run0 :=
  box27129_15_gram0_run0_eq

private def box27129_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram0_run0 0 0 0 6 (119787614801520) false).map Grid.toRows)
private def box27129_15_gram0_left : Option (Grid 12) := box27129_15_gram0_leftRows.map Grid.ofRows
private theorem box27129_15_gram0_left_eq : splitChild? row27129Orientation.signs box27129_15_gram0_run0 0 0 0 6 (119787614801520) false = box27129_15_gram0_left := by decide +kernel

private def box27129_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram0_run0 0 0 0 6 (119787614801520) true).map Grid.toRows)
private def box27129_15_gram0_right : Option (Grid 12) := box27129_15_gram0_rightRows.map Grid.ofRows
private theorem box27129_15_gram0_right_eq : splitChild? row27129Orientation.signs box27129_15_gram0_run0 0 0 0 6 (119787614801520) true = box27129_15_gram0_right := by decide +kernel

private theorem box27129_15_gram1_run : box27129_15_gram0_left.bind (run row27129Orientation.signs 0 0x0) = box27129_15_gram0_left :=
  run_from_zero row27129Orientation.signs 0 box27129_15_gram0_left

private def box27129_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram0_left 0 0 4 6 (-134216810307455) false).map Grid.toRows)
private def box27129_15_gram1_left : Option (Grid 12) := box27129_15_gram1_leftRows.map Grid.ofRows
private theorem box27129_15_gram1_left_eq : splitChild? row27129Orientation.signs box27129_15_gram0_left 0 0 4 6 (-134216810307455) false = box27129_15_gram1_left := by decide +kernel

private def box27129_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram0_left 0 0 4 6 (-134216810307455) true).map Grid.toRows)
private def box27129_15_gram1_right : Option (Grid 12) := box27129_15_gram1_rightRows.map Grid.ofRows
private theorem box27129_15_gram1_right_eq : splitChild? row27129Orientation.signs box27129_15_gram0_left 0 0 4 6 (-134216810307455) true = box27129_15_gram1_right := by decide +kernel

private theorem box27129_15_gram2_run : box27129_15_gram1_left.bind (run row27129Orientation.signs 0 0x0) = box27129_15_gram1_left :=
  run_from_zero row27129Orientation.signs 0 box27129_15_gram1_left

private def box27129_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram1_left 0 0 0 6 (74831993377561) false).map Grid.toRows)
private def box27129_15_gram2_left : Option (Grid 12) := box27129_15_gram2_leftRows.map Grid.ofRows
private theorem box27129_15_gram2_left_eq : splitChild? row27129Orientation.signs box27129_15_gram1_left 0 0 0 6 (74831993377561) false = box27129_15_gram2_left := by decide +kernel

private def box27129_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram1_left 0 0 0 6 (74831993377561) true).map Grid.toRows)
private def box27129_15_gram2_right : Option (Grid 12) := box27129_15_gram2_rightRows.map Grid.ofRows
private theorem box27129_15_gram2_right_eq : splitChild? row27129Orientation.signs box27129_15_gram1_left 0 0 0 6 (74831993377561) true = box27129_15_gram2_right := by decide +kernel

private theorem box27129_15_gram3_run : box27129_15_gram2_left.bind (run row27129Orientation.signs 0 0x0) = box27129_15_gram2_left :=
  run_from_zero row27129Orientation.signs 0 box27129_15_gram2_left

private def box27129_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram2_left 0 0 4 6 (-171957833978447) false).map Grid.toRows)
private def box27129_15_gram3_left : Option (Grid 12) := box27129_15_gram3_leftRows.map Grid.ofRows
private theorem box27129_15_gram3_left_eq : splitChild? row27129Orientation.signs box27129_15_gram2_left 0 0 4 6 (-171957833978447) false = box27129_15_gram3_left := by decide +kernel

private def box27129_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram2_left 0 0 4 6 (-171957833978447) true).map Grid.toRows)
private def box27129_15_gram3_right : Option (Grid 12) := box27129_15_gram3_rightRows.map Grid.ofRows
private theorem box27129_15_gram3_right_eq : splitChild? row27129Orientation.signs box27129_15_gram2_left 0 0 4 6 (-171957833978447) true = box27129_15_gram3_right := by decide +kernel

private def box27129_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram3_left.bind (run row27129Orientation.signs 5 0x40a6a096a964a0649064))).map Grid.toRows)
private def box27129_15_gram4_run0 : Option (Grid 12) := box27129_15_gram4_run0Rows.map Grid.ofRows
private theorem box27129_15_gram4_run0_eq : (box27129_15_gram3_left.bind (run row27129Orientation.signs 5 0x40a6a096a964a0649064)) = box27129_15_gram4_run0 := by decide +kernel

private theorem box27129_15_gram4_run : box27129_15_gram3_left.bind (run row27129Orientation.signs 5 0x40a6a096a964a0649064) = box27129_15_gram4_run0 :=
  box27129_15_gram4_run0_eq

def box27129_15_gram4 : Tree 12 := .close 5 0x40a6a096a964a0649064
private theorem box27129_15_gram4_checked : box27129_15_gram4.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box27129_15_gram4_run (by decide +kernel)

private def box27129_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram3_right.bind (run row27129Orientation.signs 3 0xa096a964a064))).map Grid.toRows)
private def box27129_15_gram5_run0 : Option (Grid 12) := box27129_15_gram5_run0Rows.map Grid.ofRows
private theorem box27129_15_gram5_run0_eq : (box27129_15_gram3_right.bind (run row27129Orientation.signs 3 0xa096a964a064)) = box27129_15_gram5_run0 := by decide +kernel

private theorem box27129_15_gram5_run : box27129_15_gram3_right.bind (run row27129Orientation.signs 3 0xa096a964a064) = box27129_15_gram5_run0 :=
  box27129_15_gram5_run0_eq

def box27129_15_gram5 : Tree 12 := .close 3 0xa096a964a064
private theorem box27129_15_gram5_checked : box27129_15_gram5.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box27129_15_gram5_run (by decide +kernel)

def box27129_15_gram3 : Tree 12 := .split 0 0x0 4 6 (-171957833978447) box27129_15_gram4 box27129_15_gram5
private theorem box27129_15_gram3_checked : box27129_15_gram3.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box27129_15_gram3_run box27129_15_gram3_left_eq box27129_15_gram3_right_eq box27129_15_gram4_checked box27129_15_gram5_checked

private theorem box27129_15_gram6_run : box27129_15_gram2_right.bind (run row27129Orientation.signs 0 0x0) = box27129_15_gram2_right :=
  run_from_zero row27129Orientation.signs 0 box27129_15_gram2_right

private def box27129_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram2_right 0 0 4 6 (-171957833978447) false).map Grid.toRows)
private def box27129_15_gram6_left : Option (Grid 12) := box27129_15_gram6_leftRows.map Grid.ofRows
private theorem box27129_15_gram6_left_eq : splitChild? row27129Orientation.signs box27129_15_gram2_right 0 0 4 6 (-171957833978447) false = box27129_15_gram6_left := by decide +kernel

private def box27129_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram2_right 0 0 4 6 (-171957833978447) true).map Grid.toRows)
private def box27129_15_gram6_right : Option (Grid 12) := box27129_15_gram6_rightRows.map Grid.ofRows
private theorem box27129_15_gram6_right_eq : splitChild? row27129Orientation.signs box27129_15_gram2_right 0 0 4 6 (-171957833978447) true = box27129_15_gram6_right := by decide +kernel

private theorem box27129_15_gram7_run : box27129_15_gram6_left.bind (run row27129Orientation.signs 0 0x0) = box27129_15_gram6_left :=
  run_from_zero row27129Orientation.signs 0 box27129_15_gram6_left

private def box27129_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram6_left 0 0 0 6 (97309804089540) false).map Grid.toRows)
private def box27129_15_gram7_left : Option (Grid 12) := box27129_15_gram7_leftRows.map Grid.ofRows
private theorem box27129_15_gram7_left_eq : splitChild? row27129Orientation.signs box27129_15_gram6_left 0 0 0 6 (97309804089540) false = box27129_15_gram7_left := by decide +kernel

private def box27129_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram6_left 0 0 0 6 (97309804089540) true).map Grid.toRows)
private def box27129_15_gram7_right : Option (Grid 12) := box27129_15_gram7_rightRows.map Grid.ofRows
private theorem box27129_15_gram7_right_eq : splitChild? row27129Orientation.signs box27129_15_gram6_left 0 0 0 6 (97309804089540) true = box27129_15_gram7_right := by decide +kernel

private theorem box27129_15_gram8_run : box27129_15_gram7_left.bind (run row27129Orientation.signs 0 0x0) = box27129_15_gram7_left :=
  run_from_zero row27129Orientation.signs 0 box27129_15_gram7_left

private def box27129_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram7_left 0 0 4 6 (-190828345813943) false).map Grid.toRows)
private def box27129_15_gram8_left : Option (Grid 12) := box27129_15_gram8_leftRows.map Grid.ofRows
private theorem box27129_15_gram8_left_eq : splitChild? row27129Orientation.signs box27129_15_gram7_left 0 0 4 6 (-190828345813943) false = box27129_15_gram8_left := by decide +kernel

private def box27129_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram7_left 0 0 4 6 (-190828345813943) true).map Grid.toRows)
private def box27129_15_gram8_right : Option (Grid 12) := box27129_15_gram8_rightRows.map Grid.ofRows
private theorem box27129_15_gram8_right_eq : splitChild? row27129Orientation.signs box27129_15_gram7_left 0 0 4 6 (-190828345813943) true = box27129_15_gram8_right := by decide +kernel

private def box27129_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram8_left.bind (run row27129Orientation.signs 4 0xa094a964a0649064))).map Grid.toRows)
private def box27129_15_gram9_run0 : Option (Grid 12) := box27129_15_gram9_run0Rows.map Grid.ofRows
private theorem box27129_15_gram9_run0_eq : (box27129_15_gram8_left.bind (run row27129Orientation.signs 4 0xa094a964a0649064)) = box27129_15_gram9_run0 := by decide +kernel

private theorem box27129_15_gram9_run : box27129_15_gram8_left.bind (run row27129Orientation.signs 4 0xa094a964a0649064) = box27129_15_gram9_run0 :=
  box27129_15_gram9_run0_eq

def box27129_15_gram9 : Tree 12 := .close 4 0xa094a964a0649064
private theorem box27129_15_gram9_checked : box27129_15_gram9.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box27129_15_gram9_run (by decide +kernel)

private def box27129_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram8_right.bind (run row27129Orientation.signs 4 0xa094a964a0649064))).map Grid.toRows)
private def box27129_15_gram10_run0 : Option (Grid 12) := box27129_15_gram10_run0Rows.map Grid.ofRows
private theorem box27129_15_gram10_run0_eq : (box27129_15_gram8_right.bind (run row27129Orientation.signs 4 0xa094a964a0649064)) = box27129_15_gram10_run0 := by decide +kernel

private theorem box27129_15_gram10_run : box27129_15_gram8_right.bind (run row27129Orientation.signs 4 0xa094a964a0649064) = box27129_15_gram10_run0 :=
  box27129_15_gram10_run0_eq

def box27129_15_gram10 : Tree 12 := .close 4 0xa094a964a0649064
private theorem box27129_15_gram10_checked : box27129_15_gram10.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box27129_15_gram10_run (by decide +kernel)

def box27129_15_gram8 : Tree 12 := .split 0 0x0 4 6 (-190828345813943) box27129_15_gram9 box27129_15_gram10
private theorem box27129_15_gram8_checked : box27129_15_gram8.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box27129_15_gram8_run box27129_15_gram8_left_eq box27129_15_gram8_right_eq box27129_15_gram9_checked box27129_15_gram10_checked

private def box27129_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram7_right.bind (run row27129Orientation.signs 2 0x61406120))).map Grid.toRows)
private def box27129_15_gram11_run0 : Option (Grid 12) := box27129_15_gram11_run0Rows.map Grid.ofRows
private theorem box27129_15_gram11_run0_eq : (box27129_15_gram7_right.bind (run row27129Orientation.signs 2 0x61406120)) = box27129_15_gram11_run0 := by decide +kernel

private theorem box27129_15_gram11_run : box27129_15_gram7_right.bind (run row27129Orientation.signs 2 0x61406120) = box27129_15_gram11_run0 :=
  box27129_15_gram11_run0_eq

private def box27129_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram11_run0 0 0 4 6 (-190828345813943) false).map Grid.toRows)
private def box27129_15_gram11_left : Option (Grid 12) := box27129_15_gram11_leftRows.map Grid.ofRows
private theorem box27129_15_gram11_left_eq : splitChild? row27129Orientation.signs box27129_15_gram11_run0 0 0 4 6 (-190828345813943) false = box27129_15_gram11_left := by decide +kernel

private def box27129_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram11_run0 0 0 4 6 (-190828345813943) true).map Grid.toRows)
private def box27129_15_gram11_right : Option (Grid 12) := box27129_15_gram11_rightRows.map Grid.ofRows
private theorem box27129_15_gram11_right_eq : splitChild? row27129Orientation.signs box27129_15_gram11_run0 0 0 4 6 (-190828345813943) true = box27129_15_gram11_right := by decide +kernel

private def box27129_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram11_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_15_gram12_run0 : Option (Grid 12) := box27129_15_gram12_run0Rows.map Grid.ofRows
private theorem box27129_15_gram12_run0_eq : (box27129_15_gram11_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_15_gram12_run0 := by decide +kernel

private theorem box27129_15_gram12_run : box27129_15_gram11_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_15_gram12_run0 :=
  box27129_15_gram12_run0_eq

private def box27129_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram12_run0 0 0 0 6 (108548709445530) false).map Grid.toRows)
private def box27129_15_gram12_left : Option (Grid 12) := box27129_15_gram12_leftRows.map Grid.ofRows
private theorem box27129_15_gram12_left_eq : splitChild? row27129Orientation.signs box27129_15_gram12_run0 0 0 0 6 (108548709445530) false = box27129_15_gram12_left := by decide +kernel

private def box27129_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram12_run0 0 0 0 6 (108548709445530) true).map Grid.toRows)
private def box27129_15_gram12_right : Option (Grid 12) := box27129_15_gram12_rightRows.map Grid.ofRows
private theorem box27129_15_gram12_right_eq : splitChild? row27129Orientation.signs box27129_15_gram12_run0 0 0 0 6 (108548709445530) true = box27129_15_gram12_right := by decide +kernel

private def box27129_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram12_left.bind (run row27129Orientation.signs 4 0x6094906490616140))).map Grid.toRows)
private def box27129_15_gram13_run0 : Option (Grid 12) := box27129_15_gram13_run0Rows.map Grid.ofRows
private theorem box27129_15_gram13_run0_eq : (box27129_15_gram12_left.bind (run row27129Orientation.signs 4 0x6094906490616140)) = box27129_15_gram13_run0 := by decide +kernel

private theorem box27129_15_gram13_run : box27129_15_gram12_left.bind (run row27129Orientation.signs 4 0x6094906490616140) = box27129_15_gram13_run0 :=
  box27129_15_gram13_run0_eq

def box27129_15_gram13 : Tree 12 := .close 4 0x6094906490616140
private theorem box27129_15_gram13_checked : box27129_15_gram13.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box27129_15_gram13_run (by decide +kernel)

private def box27129_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram12_right.bind (run row27129Orientation.signs 17 0x32103240214042a632414231a290321042a6a296a062a29192619061216061406120))).map Grid.toRows)
private def box27129_15_gram14_run0 : Option (Grid 12) := box27129_15_gram14_run0Rows.map Grid.ofRows
private theorem box27129_15_gram14_run0_eq : (box27129_15_gram12_right.bind (run row27129Orientation.signs 17 0x32103240214042a632414231a290321042a6a296a062a29192619061216061406120)) = box27129_15_gram14_run0 := by decide +kernel

private theorem box27129_15_gram14_run : box27129_15_gram12_right.bind (run row27129Orientation.signs 17 0x32103240214042a632414231a290321042a6a296a062a29192619061216061406120) = box27129_15_gram14_run0 :=
  box27129_15_gram14_run0_eq

def box27129_15_gram14 : Tree 12 := .close 17 0x32103240214042a632414231a290321042a6a296a062a29192619061216061406120
private theorem box27129_15_gram14_checked : box27129_15_gram14.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box27129_15_gram14_run (by decide +kernel)

def box27129_15_gram12 : Tree 12 := .split 1 0xa964 0 6 (108548709445530) box27129_15_gram13 box27129_15_gram14
private theorem box27129_15_gram12_checked : box27129_15_gram12.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box27129_15_gram12_run box27129_15_gram12_left_eq box27129_15_gram12_right_eq box27129_15_gram13_checked box27129_15_gram14_checked

private def box27129_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram11_right.bind (run row27129Orientation.signs 3 0x639493a4a964))).map Grid.toRows)
private def box27129_15_gram15_run0 : Option (Grid 12) := box27129_15_gram15_run0Rows.map Grid.ofRows
private theorem box27129_15_gram15_run0_eq : (box27129_15_gram11_right.bind (run row27129Orientation.signs 3 0x639493a4a964)) = box27129_15_gram15_run0 := by decide +kernel

private theorem box27129_15_gram15_run : box27129_15_gram11_right.bind (run row27129Orientation.signs 3 0x639493a4a964) = box27129_15_gram15_run0 :=
  box27129_15_gram15_run0_eq

private def box27129_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram15_run0 0 0 0 6 (108548709445530) false).map Grid.toRows)
private def box27129_15_gram15_left : Option (Grid 12) := box27129_15_gram15_leftRows.map Grid.ofRows
private theorem box27129_15_gram15_left_eq : splitChild? row27129Orientation.signs box27129_15_gram15_run0 0 0 0 6 (108548709445530) false = box27129_15_gram15_left := by decide +kernel

private def box27129_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram15_run0 0 0 0 6 (108548709445530) true).map Grid.toRows)
private def box27129_15_gram15_right : Option (Grid 12) := box27129_15_gram15_rightRows.map Grid.ofRows
private theorem box27129_15_gram15_right_eq : splitChild? row27129Orientation.signs box27129_15_gram15_run0 0 0 0 6 (108548709445530) true = box27129_15_gram15_right := by decide +kernel

private def box27129_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram15_left.bind (run row27129Orientation.signs 4 0x3160634061406310))).map Grid.toRows)
private def box27129_15_gram16_run0 : Option (Grid 12) := box27129_15_gram16_run0Rows.map Grid.ofRows
private theorem box27129_15_gram16_run0_eq : (box27129_15_gram15_left.bind (run row27129Orientation.signs 4 0x3160634061406310)) = box27129_15_gram16_run0 := by decide +kernel

private theorem box27129_15_gram16_run : box27129_15_gram15_left.bind (run row27129Orientation.signs 4 0x3160634061406310) = box27129_15_gram16_run0 :=
  box27129_15_gram16_run0_eq

def box27129_15_gram16 : Tree 12 := .close 4 0x3160634061406310
private theorem box27129_15_gram16_checked : box27129_15_gram16.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box27129_15_gram16_run (by decide +kernel)

private def box27129_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram15_right.bind (run row27129Orientation.signs 6 0x906490619041916061406120))).map Grid.toRows)
private def box27129_15_gram17_run0 : Option (Grid 12) := box27129_15_gram17_run0Rows.map Grid.ofRows
private theorem box27129_15_gram17_run0_eq : (box27129_15_gram15_right.bind (run row27129Orientation.signs 6 0x906490619041916061406120)) = box27129_15_gram17_run0 := by decide +kernel

private theorem box27129_15_gram17_run : box27129_15_gram15_right.bind (run row27129Orientation.signs 6 0x906490619041916061406120) = box27129_15_gram17_run0 :=
  box27129_15_gram17_run0_eq

def box27129_15_gram17 : Tree 12 := .close 6 0x906490619041916061406120
private theorem box27129_15_gram17_checked : box27129_15_gram17.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27129_15_gram17_run (by decide +kernel)

def box27129_15_gram15 : Tree 12 := .split 3 0x639493a4a964 0 6 (108548709445530) box27129_15_gram16 box27129_15_gram17
private theorem box27129_15_gram15_checked : box27129_15_gram15.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box27129_15_gram15_run box27129_15_gram15_left_eq box27129_15_gram15_right_eq box27129_15_gram16_checked box27129_15_gram17_checked

def box27129_15_gram11 : Tree 12 := .split 2 0x61406120 4 6 (-190828345813943) box27129_15_gram12 box27129_15_gram15
private theorem box27129_15_gram11_checked : box27129_15_gram11.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27129_15_gram11_run box27129_15_gram11_left_eq box27129_15_gram11_right_eq box27129_15_gram12_checked box27129_15_gram15_checked

def box27129_15_gram7 : Tree 12 := .split 0 0x0 0 6 (97309804089540) box27129_15_gram8 box27129_15_gram11
private theorem box27129_15_gram7_checked : box27129_15_gram7.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box27129_15_gram7_run box27129_15_gram7_left_eq box27129_15_gram7_right_eq box27129_15_gram8_checked box27129_15_gram11_checked

private def box27129_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram6_right.bind (run row27129Orientation.signs 2 0xa096a964))).map Grid.toRows)
private def box27129_15_gram18_run0 : Option (Grid 12) := box27129_15_gram18_run0Rows.map Grid.ofRows
private theorem box27129_15_gram18_run0_eq : (box27129_15_gram6_right.bind (run row27129Orientation.signs 2 0xa096a964)) = box27129_15_gram18_run0 := by decide +kernel

private theorem box27129_15_gram18_run : box27129_15_gram6_right.bind (run row27129Orientation.signs 2 0xa096a964) = box27129_15_gram18_run0 :=
  box27129_15_gram18_run0_eq

private def box27129_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram18_run0 0 0 0 6 (97354676308816) false).map Grid.toRows)
private def box27129_15_gram18_left : Option (Grid 12) := box27129_15_gram18_leftRows.map Grid.ofRows
private theorem box27129_15_gram18_left_eq : splitChild? row27129Orientation.signs box27129_15_gram18_run0 0 0 0 6 (97354676308816) false = box27129_15_gram18_left := by decide +kernel

private def box27129_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram18_run0 0 0 0 6 (97354676308816) true).map Grid.toRows)
private def box27129_15_gram18_right : Option (Grid 12) := box27129_15_gram18_rightRows.map Grid.ofRows
private theorem box27129_15_gram18_right_eq : splitChild? row27129Orientation.signs box27129_15_gram18_run0 0 0 0 6 (97354676308816) true = box27129_15_gram18_right := by decide +kernel

private def box27129_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram18_left.bind (run row27129Orientation.signs 5 0xa094a964a064906464a0))).map Grid.toRows)
private def box27129_15_gram19_run0 : Option (Grid 12) := box27129_15_gram19_run0Rows.map Grid.ofRows
private theorem box27129_15_gram19_run0_eq : (box27129_15_gram18_left.bind (run row27129Orientation.signs 5 0xa094a964a064906464a0)) = box27129_15_gram19_run0 := by decide +kernel

private theorem box27129_15_gram19_run : box27129_15_gram18_left.bind (run row27129Orientation.signs 5 0xa094a964a064906464a0) = box27129_15_gram19_run0 :=
  box27129_15_gram19_run0_eq

def box27129_15_gram19 : Tree 12 := .close 5 0xa094a964a064906464a0
private theorem box27129_15_gram19_checked : box27129_15_gram19.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box27129_15_gram19_run (by decide +kernel)

private def box27129_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram18_right.bind (run row27129Orientation.signs 10 0x60a4a064a0535041546050616190906161406120))).map Grid.toRows)
private def box27129_15_gram20_run0 : Option (Grid 12) := box27129_15_gram20_run0Rows.map Grid.ofRows
private theorem box27129_15_gram20_run0_eq : (box27129_15_gram18_right.bind (run row27129Orientation.signs 10 0x60a4a064a0535041546050616190906161406120)) = box27129_15_gram20_run0 := by decide +kernel

private theorem box27129_15_gram20_run : box27129_15_gram18_right.bind (run row27129Orientation.signs 10 0x60a4a064a0535041546050616190906161406120) = box27129_15_gram20_run0 :=
  box27129_15_gram20_run0_eq

def box27129_15_gram20 : Tree 12 := .close 10 0x60a4a064a0535041546050616190906161406120
private theorem box27129_15_gram20_checked : box27129_15_gram20.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27129_15_gram20_run (by decide +kernel)

def box27129_15_gram18 : Tree 12 := .split 2 0xa096a964 0 6 (97354676308816) box27129_15_gram19 box27129_15_gram20
private theorem box27129_15_gram18_checked : box27129_15_gram18.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box27129_15_gram18_run box27129_15_gram18_left_eq box27129_15_gram18_right_eq box27129_15_gram19_checked box27129_15_gram20_checked

def box27129_15_gram6 : Tree 12 := .split 0 0x0 4 6 (-171957833978447) box27129_15_gram7 box27129_15_gram18
private theorem box27129_15_gram6_checked : box27129_15_gram6.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27129_15_gram6_run box27129_15_gram6_left_eq box27129_15_gram6_right_eq box27129_15_gram7_checked box27129_15_gram18_checked

def box27129_15_gram2 : Tree 12 := .split 0 0x0 0 6 (74831993377561) box27129_15_gram3 box27129_15_gram6
private theorem box27129_15_gram2_checked : box27129_15_gram2.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27129_15_gram2_run box27129_15_gram2_left_eq box27129_15_gram2_right_eq box27129_15_gram3_checked box27129_15_gram6_checked

private def box27129_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram1_right.bind (run row27129Orientation.signs 11 0x6540541054a65064504164a054105496a096a9645064))).map Grid.toRows)
private def box27129_15_gram21_run0 : Option (Grid 12) := box27129_15_gram21_run0Rows.map Grid.ofRows
private theorem box27129_15_gram21_run0_eq : (box27129_15_gram1_right.bind (run row27129Orientation.signs 11 0x6540541054a65064504164a054105496a096a9645064)) = box27129_15_gram21_run0 := by decide +kernel

private theorem box27129_15_gram21_run : box27129_15_gram1_right.bind (run row27129Orientation.signs 11 0x6540541054a65064504164a054105496a096a9645064) = box27129_15_gram21_run0 :=
  box27129_15_gram21_run0_eq

def box27129_15_gram21 : Tree 12 := .close 11 0x6540541054a65064504164a054105496a096a9645064
private theorem box27129_15_gram21_checked : box27129_15_gram21.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box27129_15_gram21_run (by decide +kernel)

def box27129_15_gram1 : Tree 12 := .split 0 0x0 4 6 (-134216810307455) box27129_15_gram2 box27129_15_gram21
private theorem box27129_15_gram1_checked : box27129_15_gram1.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27129_15_gram1_run box27129_15_gram1_left_eq box27129_15_gram1_right_eq box27129_15_gram2_checked box27129_15_gram21_checked

private def box27129_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram0_right.bind (run row27129Orientation.signs 8 0x61959561506161959561619590626120))).map Grid.toRows)
private def box27129_15_gram22_run0 : Option (Grid 12) := box27129_15_gram22_run0Rows.map Grid.ofRows
private theorem box27129_15_gram22_run0_eq : (box27129_15_gram0_right.bind (run row27129Orientation.signs 8 0x61959561506161959561619590626120)) = box27129_15_gram22_run0 := by decide +kernel

private theorem box27129_15_gram22_run : box27129_15_gram0_right.bind (run row27129Orientation.signs 8 0x61959561506161959561619590626120) = box27129_15_gram22_run0 :=
  box27129_15_gram22_run0_eq

private def box27129_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram22_run0 0 0 4 6 (-134216810307455) false).map Grid.toRows)
private def box27129_15_gram22_left : Option (Grid 12) := box27129_15_gram22_leftRows.map Grid.ofRows
private theorem box27129_15_gram22_left_eq : splitChild? row27129Orientation.signs box27129_15_gram22_run0 0 0 4 6 (-134216810307455) false = box27129_15_gram22_left := by decide +kernel

private def box27129_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram22_run0 0 0 4 6 (-134216810307455) true).map Grid.toRows)
private def box27129_15_gram22_right : Option (Grid 12) := box27129_15_gram22_rightRows.map Grid.ofRows
private theorem box27129_15_gram22_right_eq : splitChild? row27129Orientation.signs box27129_15_gram22_run0 0 0 4 6 (-134216810307455) true = box27129_15_gram22_right := by decide +kernel

private theorem box27129_15_gram23_run : box27129_15_gram22_left.bind (run row27129Orientation.signs 0 0x0) = box27129_15_gram22_left :=
  run_from_zero row27129Orientation.signs 0 box27129_15_gram22_left

private def box27129_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram22_left 0 0 0 6 (164743236225479) false).map Grid.toRows)
private def box27129_15_gram23_left : Option (Grid 12) := box27129_15_gram23_leftRows.map Grid.ofRows
private theorem box27129_15_gram23_left_eq : splitChild? row27129Orientation.signs box27129_15_gram22_left 0 0 0 6 (164743236225479) false = box27129_15_gram23_left := by decide +kernel

private def box27129_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram22_left 0 0 0 6 (164743236225479) true).map Grid.toRows)
private def box27129_15_gram23_right : Option (Grid 12) := box27129_15_gram23_rightRows.map Grid.ofRows
private theorem box27129_15_gram23_right_eq : splitChild? row27129Orientation.signs box27129_15_gram22_left 0 0 0 6 (164743236225479) true = box27129_15_gram23_right := by decide +kernel

private def box27129_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram23_left.bind (run row27129Orientation.signs 3 0x321070622160))).map Grid.toRows)
private def box27129_15_gram24_run0 : Option (Grid 12) := box27129_15_gram24_run0Rows.map Grid.ofRows
private theorem box27129_15_gram24_run0_eq : (box27129_15_gram23_left.bind (run row27129Orientation.signs 3 0x321070622160)) = box27129_15_gram24_run0 := by decide +kernel

private theorem box27129_15_gram24_run : box27129_15_gram23_left.bind (run row27129Orientation.signs 3 0x321070622160) = box27129_15_gram24_run0 :=
  box27129_15_gram24_run0_eq

private def box27129_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram24_run0 0 0 4 6 (-171957833978447) false).map Grid.toRows)
private def box27129_15_gram24_left : Option (Grid 12) := box27129_15_gram24_leftRows.map Grid.ofRows
private theorem box27129_15_gram24_left_eq : splitChild? row27129Orientation.signs box27129_15_gram24_run0 0 0 4 6 (-171957833978447) false = box27129_15_gram24_left := by decide +kernel

private def box27129_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram24_run0 0 0 4 6 (-171957833978447) true).map Grid.toRows)
private def box27129_15_gram24_right : Option (Grid 12) := box27129_15_gram24_rightRows.map Grid.ofRows
private theorem box27129_15_gram24_right_eq : splitChild? row27129Orientation.signs box27129_15_gram24_run0 0 0 4 6 (-171957833978447) true = box27129_15_gram24_right := by decide +kernel

private def box27129_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram24_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_15_gram25_run0 : Option (Grid 12) := box27129_15_gram25_run0Rows.map Grid.ofRows
private theorem box27129_15_gram25_run0_eq : (box27129_15_gram24_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_15_gram25_run0 := by decide +kernel

private theorem box27129_15_gram25_run : box27129_15_gram24_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_15_gram25_run0 :=
  box27129_15_gram25_run0_eq

private def box27129_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram25_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27129_15_gram25_left : Option (Grid 12) := box27129_15_gram25_leftRows.map Grid.ofRows
private theorem box27129_15_gram25_left_eq : splitChild? row27129Orientation.signs box27129_15_gram25_run0 0 0 0 6 (142265425513499) false = box27129_15_gram25_left := by decide +kernel

private def box27129_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram25_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27129_15_gram25_right : Option (Grid 12) := box27129_15_gram25_rightRows.map Grid.ofRows
private theorem box27129_15_gram25_right_eq : splitChild? row27129Orientation.signs box27129_15_gram25_run0 0 0 0 6 (142265425513499) true = box27129_15_gram25_right := by decide +kernel

private def box27129_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram25_left.bind (run row27129Orientation.signs 32 0x321021877165765261527542829192615261982176216521324021404230321082a752a742a671a53294a253754292615261423193212140321052a742a661a4a253526153413241423154a07540a1402140a130521042a6a0627042504154a0a290a94042a6a062a290a06242313210a2964296a053546192619061506121606140))).map Grid.toRows)
private def box27129_15_gram26_run0 : Option (Grid 12) := box27129_15_gram26_run0Rows.map Grid.ofRows
private theorem box27129_15_gram26_run0_eq : (box27129_15_gram25_left.bind (run row27129Orientation.signs 32 0x321021877165765261527542829192615261982176216521324021404230321082a752a742a671a53294a253754292615261423193212140321052a742a661a4a253526153413241423154a07540a1402140a130521042a6a0627042504154a0a290a94042a6a062a290a06242313210a2964296a053546192619061506121606140)) = box27129_15_gram26_run0 := by decide +kernel

private def box27129_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram26_run0.bind (run row27129Orientation.signs 32 0x321021877165765261527542829192615261982176216521324021404230321082a752a742a671a53294a253754292615261423193212140321052a742a661a4a253))).map Grid.toRows)
private def box27129_15_gram26_run32 : Option (Grid 12) := box27129_15_gram26_run32Rows.map Grid.ofRows
private theorem box27129_15_gram26_run32_eq : (box27129_15_gram26_run0.bind (run row27129Orientation.signs 32 0x321021877165765261527542829192615261982176216521324021404230321082a752a742a671a53294a253754292615261423193212140321052a742a661a4a253)) = box27129_15_gram26_run32 := by decide +kernel

private def box27129_15_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram26_run32.bind (run row27129Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27129_15_gram26_run64 : Option (Grid 12) := box27129_15_gram26_run64Rows.map Grid.ofRows
private theorem box27129_15_gram26_run64_eq : (box27129_15_gram26_run32.bind (run row27129Orientation.signs 1 0x3210)) = box27129_15_gram26_run64 := by decide +kernel

private theorem box27129_15_gram26_run : box27129_15_gram25_left.bind (run row27129Orientation.signs 65 0x321021877165765261527542829192615261982176216521324021404230321082a752a742a671a53294a253754292615261423193212140321052a742a661a4a253526153413241423154a07540a1402140a130521042a6a0627042504154a0a290a94042a6a062a290a06242313210a2964296a053546192619061506121606140) = box27129_15_gram26_run64 :=
  run_from_eq row27129Orientation.signs 32 33 0x321021877165765261527542829192615261982176216521324021404230321082a752a742a671a53294a253754292615261423193212140321052a742a661a4a253526153413241423154a07540a1402140a130521042a6a0627042504154a0a290a94042a6a062a290a06242313210a2964296a053546192619061506121606140 box27129_15_gram26_run0_eq (run_from_eq row27129Orientation.signs 32 1 0x321021877165765261527542829192615261982176216521324021404230321082a752a742a671a53294a253754292615261423193212140321052a742a661a4a253 box27129_15_gram26_run32_eq (box27129_15_gram26_run64_eq))

def box27129_15_gram26 : Tree 12 := .close 65 0x321021877165765261527542829192615261982176216521324021404230321082a752a742a671a53294a253754292615261423193212140321052a742a661a4a253526153413241423154a07540a1402140a130521042a6a0627042504154a0a290a94042a6a062a290a06242313210a2964296a053546192619061506121606140
private theorem box27129_15_gram26_checked : box27129_15_gram26.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box27129_15_gram26_run (by decide +kernel)

private def box27129_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram25_right.bind (run row27129Orientation.signs 32 0xa643a36263525261645163516541a341534154a061503240a14021404230321052a742a650a43294a053a162a0625491504142315490a29021907540934091209310321042a6a296a094a164a053906270625461926190615061216061406120))).map Grid.toRows)
private def box27129_15_gram27_run0 : Option (Grid 12) := box27129_15_gram27_run0Rows.map Grid.ofRows
private theorem box27129_15_gram27_run0_eq : (box27129_15_gram25_right.bind (run row27129Orientation.signs 32 0xa643a36263525261645163516541a341534154a061503240a14021404230321052a742a650a43294a053a162a0625491504142315490a29021907540934091209310321042a6a296a094a164a053906270625461926190615061216061406120)) = box27129_15_gram27_run0 := by decide +kernel

private def box27129_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram27_run0.bind (run row27129Orientation.signs 16 0xa643a36263525261645163516541a341534154a061503240a140214042303210))).map Grid.toRows)
private def box27129_15_gram27_run32 : Option (Grid 12) := box27129_15_gram27_run32Rows.map Grid.ofRows
private theorem box27129_15_gram27_run32_eq : (box27129_15_gram27_run0.bind (run row27129Orientation.signs 16 0xa643a36263525261645163516541a341534154a061503240a140214042303210)) = box27129_15_gram27_run32 := by decide +kernel

private theorem box27129_15_gram27_run : box27129_15_gram25_right.bind (run row27129Orientation.signs 48 0xa643a36263525261645163516541a341534154a061503240a14021404230321052a742a650a43294a053a162a0625491504142315490a29021907540934091209310321042a6a296a094a164a053906270625461926190615061216061406120) = box27129_15_gram27_run32 :=
  run_from_eq row27129Orientation.signs 32 16 0xa643a36263525261645163516541a341534154a061503240a14021404230321052a742a650a43294a053a162a0625491504142315490a29021907540934091209310321042a6a296a094a164a053906270625461926190615061216061406120 box27129_15_gram27_run0_eq (box27129_15_gram27_run32_eq)

def box27129_15_gram27 : Tree 12 := .close 48 0xa643a36263525261645163516541a341534154a061503240a14021404230321052a742a650a43294a053a162a0625491504142315490a29021907540934091209310321042a6a296a094a164a053906270625461926190615061216061406120
private theorem box27129_15_gram27_checked : box27129_15_gram27.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box27129_15_gram27_run (by decide +kernel)

def box27129_15_gram25 : Tree 12 := .split 1 0xa964 0 6 (142265425513499) box27129_15_gram26 box27129_15_gram27
private theorem box27129_15_gram25_checked : box27129_15_gram25.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box27129_15_gram25_run box27129_15_gram25_left_eq box27129_15_gram25_right_eq box27129_15_gram26_checked box27129_15_gram27_checked

private def box27129_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram24_right.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_15_gram28_run0 : Option (Grid 12) := box27129_15_gram28_run0Rows.map Grid.ofRows
private theorem box27129_15_gram28_run0_eq : (box27129_15_gram24_right.bind (run row27129Orientation.signs 1 0xa964)) = box27129_15_gram28_run0 := by decide +kernel

private theorem box27129_15_gram28_run : box27129_15_gram24_right.bind (run row27129Orientation.signs 1 0xa964) = box27129_15_gram28_run0 :=
  box27129_15_gram28_run0_eq

private def box27129_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram28_run0 0 0 0 6 (142265425513499) false).map Grid.toRows)
private def box27129_15_gram28_left : Option (Grid 12) := box27129_15_gram28_leftRows.map Grid.ofRows
private theorem box27129_15_gram28_left_eq : splitChild? row27129Orientation.signs box27129_15_gram28_run0 0 0 0 6 (142265425513499) false = box27129_15_gram28_left := by decide +kernel

private def box27129_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram28_run0 0 0 0 6 (142265425513499) true).map Grid.toRows)
private def box27129_15_gram28_right : Option (Grid 12) := box27129_15_gram28_rightRows.map Grid.ofRows
private theorem box27129_15_gram28_right_eq : splitChild? row27129Orientation.signs box27129_15_gram28_run0 0 0 0 6 (142265425513499) true = box27129_15_gram28_right := by decide +kernel

private theorem box27129_15_gram29_run : box27129_15_gram28_left.bind (run row27129Orientation.signs 0 0x0) = box27129_15_gram28_left :=
  run_from_zero row27129Orientation.signs 0 box27129_15_gram28_left

private def box27129_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram28_left 0 0 4 6 (-153087322142951) false).map Grid.toRows)
private def box27129_15_gram29_left : Option (Grid 12) := box27129_15_gram29_leftRows.map Grid.ofRows
private theorem box27129_15_gram29_left_eq : splitChild? row27129Orientation.signs box27129_15_gram28_left 0 0 4 6 (-153087322142951) false = box27129_15_gram29_left := by decide +kernel

private def box27129_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram28_left 0 0 4 6 (-153087322142951) true).map Grid.toRows)
private def box27129_15_gram29_right : Option (Grid 12) := box27129_15_gram29_rightRows.map Grid.ofRows
private theorem box27129_15_gram29_right_eq : splitChild? row27129Orientation.signs box27129_15_gram28_left 0 0 4 6 (-153087322142951) true = box27129_15_gram29_right := by decide +kernel

private def box27129_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram29_left.bind (run row27129Orientation.signs 4 0x6094906490616140))).map Grid.toRows)
private def box27129_15_gram30_run0 : Option (Grid 12) := box27129_15_gram30_run0Rows.map Grid.ofRows
private theorem box27129_15_gram30_run0_eq : (box27129_15_gram29_left.bind (run row27129Orientation.signs 4 0x6094906490616140)) = box27129_15_gram30_run0 := by decide +kernel

private theorem box27129_15_gram30_run : box27129_15_gram29_left.bind (run row27129Orientation.signs 4 0x6094906490616140) = box27129_15_gram30_run0 :=
  box27129_15_gram30_run0_eq

def box27129_15_gram30 : Tree 12 := .close 4 0x6094906490616140
private theorem box27129_15_gram30_checked : box27129_15_gram30.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box27129_15_gram30_run (by decide +kernel)

private def box27129_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram29_right.bind (run row27129Orientation.signs 4 0x9061904191606140))).map Grid.toRows)
private def box27129_15_gram31_run0 : Option (Grid 12) := box27129_15_gram31_run0Rows.map Grid.ofRows
private theorem box27129_15_gram31_run0_eq : (box27129_15_gram29_right.bind (run row27129Orientation.signs 4 0x9061904191606140)) = box27129_15_gram31_run0 := by decide +kernel

private theorem box27129_15_gram31_run : box27129_15_gram29_right.bind (run row27129Orientation.signs 4 0x9061904191606140) = box27129_15_gram31_run0 :=
  box27129_15_gram31_run0_eq

def box27129_15_gram31 : Tree 12 := .close 4 0x9061904191606140
private theorem box27129_15_gram31_checked : box27129_15_gram31.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box27129_15_gram31_run (by decide +kernel)

def box27129_15_gram29 : Tree 12 := .split 0 0x0 4 6 (-153087322142951) box27129_15_gram30 box27129_15_gram31
private theorem box27129_15_gram29_checked : box27129_15_gram29.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box27129_15_gram29_run box27129_15_gram29_left_eq box27129_15_gram29_right_eq box27129_15_gram30_checked box27129_15_gram31_checked

private def box27129_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram28_right.bind (run row27129Orientation.signs 23 0x3240423042a632a66394a29492614231932193402140631032104296619590629561926190614231426021606120))).map Grid.toRows)
private def box27129_15_gram32_run0 : Option (Grid 12) := box27129_15_gram32_run0Rows.map Grid.ofRows
private theorem box27129_15_gram32_run0_eq : (box27129_15_gram28_right.bind (run row27129Orientation.signs 23 0x3240423042a632a66394a29492614231932193402140631032104296619590629561926190614231426021606120)) = box27129_15_gram32_run0 := by decide +kernel

private theorem box27129_15_gram32_run : box27129_15_gram28_right.bind (run row27129Orientation.signs 23 0x3240423042a632a66394a29492614231932193402140631032104296619590629561926190614231426021606120) = box27129_15_gram32_run0 :=
  box27129_15_gram32_run0_eq

def box27129_15_gram32 : Tree 12 := .close 23 0x3240423042a632a66394a29492614231932193402140631032104296619590629561926190614231426021606120
private theorem box27129_15_gram32_checked : box27129_15_gram32.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box27129_15_gram32_run (by decide +kernel)

def box27129_15_gram28 : Tree 12 := .split 1 0xa964 0 6 (142265425513499) box27129_15_gram29 box27129_15_gram32
private theorem box27129_15_gram28_checked : box27129_15_gram28.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box27129_15_gram28_run box27129_15_gram28_left_eq box27129_15_gram28_right_eq box27129_15_gram29_checked box27129_15_gram32_checked

def box27129_15_gram24 : Tree 12 := .split 3 0x321070622160 4 6 (-171957833978447) box27129_15_gram25 box27129_15_gram28
private theorem box27129_15_gram24_checked : box27129_15_gram24.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box27129_15_gram24_run box27129_15_gram24_left_eq box27129_15_gram24_right_eq box27129_15_gram25_checked box27129_15_gram28_checked

private def box27129_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram23_right.bind (run row27129Orientation.signs 5 0x61202196926121606120))).map Grid.toRows)
private def box27129_15_gram33_run0 : Option (Grid 12) := box27129_15_gram33_run0Rows.map Grid.ofRows
private theorem box27129_15_gram33_run0_eq : (box27129_15_gram23_right.bind (run row27129Orientation.signs 5 0x61202196926121606120)) = box27129_15_gram33_run0 := by decide +kernel

private theorem box27129_15_gram33_run : box27129_15_gram23_right.bind (run row27129Orientation.signs 5 0x61202196926121606120) = box27129_15_gram33_run0 :=
  box27129_15_gram33_run0_eq

def box27129_15_gram33 : Tree 12 := .close 5 0x61202196926121606120
private theorem box27129_15_gram33_checked : box27129_15_gram33.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box27129_15_gram33_run (by decide +kernel)

def box27129_15_gram23 : Tree 12 := .split 0 0x0 0 6 (164743236225479) box27129_15_gram24 box27129_15_gram33
private theorem box27129_15_gram23_checked : box27129_15_gram23.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box27129_15_gram23_run box27129_15_gram23_left_eq box27129_15_gram23_right_eq box27129_15_gram24_checked box27129_15_gram33_checked

private def box27129_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram22_right.bind (run row27129Orientation.signs 4 0x5210765450415496))).map Grid.toRows)
private def box27129_15_gram34_run0 : Option (Grid 12) := box27129_15_gram34_run0Rows.map Grid.ofRows
private theorem box27129_15_gram34_run0_eq : (box27129_15_gram22_right.bind (run row27129Orientation.signs 4 0x5210765450415496)) = box27129_15_gram34_run0 := by decide +kernel

private theorem box27129_15_gram34_run : box27129_15_gram22_right.bind (run row27129Orientation.signs 4 0x5210765450415496) = box27129_15_gram34_run0 :=
  box27129_15_gram34_run0_eq

private def box27129_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram34_run0 0 0 0 6 (164743236225479) false).map Grid.toRows)
private def box27129_15_gram34_left : Option (Grid 12) := box27129_15_gram34_leftRows.map Grid.ofRows
private theorem box27129_15_gram34_left_eq : splitChild? row27129Orientation.signs box27129_15_gram34_run0 0 0 0 6 (164743236225479) false = box27129_15_gram34_left := by decide +kernel

private def box27129_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram34_run0 0 0 0 6 (164743236225479) true).map Grid.toRows)
private def box27129_15_gram34_right : Option (Grid 12) := box27129_15_gram34_rightRows.map Grid.ofRows
private theorem box27129_15_gram34_right_eq : splitChild? row27129Orientation.signs box27129_15_gram34_run0 0 0 0 6 (164743236225479) true = box27129_15_gram34_right := by decide +kernel

private def box27129_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram34_left.bind (run row27129Orientation.signs 4 0x3210706221606310))).map Grid.toRows)
private def box27129_15_gram35_run0 : Option (Grid 12) := box27129_15_gram35_run0Rows.map Grid.ofRows
private theorem box27129_15_gram35_run0_eq : (box27129_15_gram34_left.bind (run row27129Orientation.signs 4 0x3210706221606310)) = box27129_15_gram35_run0 := by decide +kernel

private theorem box27129_15_gram35_run : box27129_15_gram34_left.bind (run row27129Orientation.signs 4 0x3210706221606310) = box27129_15_gram35_run0 :=
  box27129_15_gram35_run0_eq

private def box27129_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram35_run0 0 0 4 6 (-96475786636463) false).map Grid.toRows)
private def box27129_15_gram35_left : Option (Grid 12) := box27129_15_gram35_leftRows.map Grid.ofRows
private theorem box27129_15_gram35_left_eq : splitChild? row27129Orientation.signs box27129_15_gram35_run0 0 0 4 6 (-96475786636463) false = box27129_15_gram35_left := by decide +kernel

private def box27129_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_15_gram35_run0 0 0 4 6 (-96475786636463) true).map Grid.toRows)
private def box27129_15_gram35_right : Option (Grid 12) := box27129_15_gram35_rightRows.map Grid.ofRows
private theorem box27129_15_gram35_right_eq : splitChild? row27129Orientation.signs box27129_15_gram35_run0 0 0 4 6 (-96475786636463) true = box27129_15_gram35_right := by decide +kernel

private def box27129_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram35_left.bind (run row27129Orientation.signs 15 0x506460545463645365436372607232707640734070627640765463546340))).map Grid.toRows)
private def box27129_15_gram36_run0 : Option (Grid 12) := box27129_15_gram36_run0Rows.map Grid.ofRows
private theorem box27129_15_gram36_run0_eq : (box27129_15_gram35_left.bind (run row27129Orientation.signs 15 0x506460545463645365436372607232707640734070627640765463546340)) = box27129_15_gram36_run0 := by decide +kernel

private theorem box27129_15_gram36_run : box27129_15_gram35_left.bind (run row27129Orientation.signs 15 0x506460545463645365436372607232707640734070627640765463546340) = box27129_15_gram36_run0 :=
  box27129_15_gram36_run0_eq

def box27129_15_gram36 : Tree 12 := .close 15 0x506460545463645365436372607232707640734070627640765463546340
private theorem box27129_15_gram36_checked : box27129_15_gram36.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box27129_15_gram36_run (by decide +kernel)

private def box27129_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram35_right.bind (run row27129Orientation.signs 6 0x307273627062634176406140))).map Grid.toRows)
private def box27129_15_gram37_run0 : Option (Grid 12) := box27129_15_gram37_run0Rows.map Grid.ofRows
private theorem box27129_15_gram37_run0_eq : (box27129_15_gram35_right.bind (run row27129Orientation.signs 6 0x307273627062634176406140)) = box27129_15_gram37_run0 := by decide +kernel

private theorem box27129_15_gram37_run : box27129_15_gram35_right.bind (run row27129Orientation.signs 6 0x307273627062634176406140) = box27129_15_gram37_run0 :=
  box27129_15_gram37_run0_eq

def box27129_15_gram37 : Tree 12 := .close 6 0x307273627062634176406140
private theorem box27129_15_gram37_checked : box27129_15_gram37.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box27129_15_gram37_run (by decide +kernel)

def box27129_15_gram35 : Tree 12 := .split 4 0x3210706221606310 4 6 (-96475786636463) box27129_15_gram36 box27129_15_gram37
private theorem box27129_15_gram35_checked : box27129_15_gram35.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box27129_15_gram35_run box27129_15_gram35_left_eq box27129_15_gram35_right_eq box27129_15_gram36_checked box27129_15_gram37_checked

private def box27129_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_15_gram34_right.bind (run row27129Orientation.signs 10 0x3120219632656354659192615261216061206310))).map Grid.toRows)
private def box27129_15_gram38_run0 : Option (Grid 12) := box27129_15_gram38_run0Rows.map Grid.ofRows
private theorem box27129_15_gram38_run0_eq : (box27129_15_gram34_right.bind (run row27129Orientation.signs 10 0x3120219632656354659192615261216061206310)) = box27129_15_gram38_run0 := by decide +kernel

private theorem box27129_15_gram38_run : box27129_15_gram34_right.bind (run row27129Orientation.signs 10 0x3120219632656354659192615261216061206310) = box27129_15_gram38_run0 :=
  box27129_15_gram38_run0_eq

def box27129_15_gram38 : Tree 12 := .close 10 0x3120219632656354659192615261216061206310
private theorem box27129_15_gram38_checked : box27129_15_gram38.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box27129_15_gram38_run (by decide +kernel)

def box27129_15_gram34 : Tree 12 := .split 4 0x5210765450415496 0 6 (164743236225479) box27129_15_gram35 box27129_15_gram38
private theorem box27129_15_gram34_checked : box27129_15_gram34.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box27129_15_gram34_run box27129_15_gram34_left_eq box27129_15_gram34_right_eq box27129_15_gram35_checked box27129_15_gram38_checked

def box27129_15_gram22 : Tree 12 := .split 8 0x61959561506161959561619590626120 4 6 (-134216810307455) box27129_15_gram23 box27129_15_gram34
private theorem box27129_15_gram22_checked : box27129_15_gram22.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27129_15_gram22_run box27129_15_gram22_left_eq box27129_15_gram22_right_eq box27129_15_gram23_checked box27129_15_gram34_checked

def box27129_15_gram0 : Tree 12 := .split 7 0x649554a350a3a043549190419031 0 6 (119787614801520) box27129_15_gram1 box27129_15_gram22
private theorem box27129_15_gram0_checked : box27129_15_gram0.checkToFrom row27129Orientation.signs (fun _ => false) box27129_15_start = true :=
  Tree.checkToFrom_split_eq box27129_15_gram0_run box27129_15_gram0_left_eq box27129_15_gram0_right_eq box27129_15_gram1_checked box27129_15_gram22_checked

def box27129_15 : CoherenceTree 12 := .box box27129_15_gram0

theorem box27129_15_checked : box27129_15.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27129Pattern) (s := row27129Orientation.signs) (cuts := row27129Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27129_15_gram0)
    box27129_15_start_eq box27129_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
