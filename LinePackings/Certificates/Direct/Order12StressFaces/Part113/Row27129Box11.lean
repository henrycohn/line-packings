module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27129 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27129_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27129Pattern row27129Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27129_11_start : Option (Grid 12) := box27129_11_startRows.map Grid.ofRows
private theorem box27129_11_start_eq : (some (angleStart row27129Pattern row27129Cuts (207851678114774, 208221114021707))) = box27129_11_start := by decide +kernel

private def box27129_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_start.bind (run row27129Orientation.signs 13 0x32102130321021303210649554a350a3a0435491904190312130))).map Grid.toRows)
private def box27129_11_gram0_run0 : Option (Grid 12) := box27129_11_gram0_run0Rows.map Grid.ofRows
private theorem box27129_11_gram0_run0_eq : (box27129_11_start.bind (run row27129Orientation.signs 13 0x32102130321021303210649554a350a3a0435491904190312130)) = box27129_11_gram0_run0 := by decide +kernel

private theorem box27129_11_gram0_run : box27129_11_start.bind (run row27129Orientation.signs 13 0x32102130321021303210649554a350a3a0435491904190312130) = box27129_11_gram0_run0 :=
  box27129_11_gram0_run0_eq

private def box27129_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram0_run0 0 0 0 6 (116858542213402) false).map Grid.toRows)
private def box27129_11_gram0_left : Option (Grid 12) := box27129_11_gram0_leftRows.map Grid.ofRows
private theorem box27129_11_gram0_left_eq : splitChild? row27129Orientation.signs box27129_11_gram0_run0 0 0 0 6 (116858542213402) false = box27129_11_gram0_left := by decide +kernel

private def box27129_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram0_run0 0 0 0 6 (116858542213402) true).map Grid.toRows)
private def box27129_11_gram0_right : Option (Grid 12) := box27129_11_gram0_rightRows.map Grid.ofRows
private theorem box27129_11_gram0_right_eq : splitChild? row27129Orientation.signs box27129_11_gram0_run0 0 0 0 6 (116858542213402) true = box27129_11_gram0_right := by decide +kernel

private theorem box27129_11_gram1_run : box27129_11_gram0_left.bind (run row27129Orientation.signs 0 0x0) = box27129_11_gram0_left :=
  run_from_zero row27129Orientation.signs 0 box27129_11_gram0_left

private def box27129_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram0_left 0 0 4 6 (-128184864344514) false).map Grid.toRows)
private def box27129_11_gram1_left : Option (Grid 12) := box27129_11_gram1_leftRows.map Grid.ofRows
private theorem box27129_11_gram1_left_eq : splitChild? row27129Orientation.signs box27129_11_gram0_left 0 0 4 6 (-128184864344514) false = box27129_11_gram1_left := by decide +kernel

private def box27129_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram0_left 0 0 4 6 (-128184864344514) true).map Grid.toRows)
private def box27129_11_gram1_right : Option (Grid 12) := box27129_11_gram1_rightRows.map Grid.ofRows
private theorem box27129_11_gram1_right_eq : splitChild? row27129Orientation.signs box27129_11_gram0_left 0 0 4 6 (-128184864344514) true = box27129_11_gram1_right := by decide +kernel

private theorem box27129_11_gram2_run : box27129_11_gram1_left.bind (run row27129Orientation.signs 0 0x0) = box27129_11_gram1_left :=
  run_from_zero row27129Orientation.signs 0 box27129_11_gram1_left

private def box27129_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram1_left 0 0 0 6 (71177256309250) false).map Grid.toRows)
private def box27129_11_gram2_left : Option (Grid 12) := box27129_11_gram2_leftRows.map Grid.ofRows
private theorem box27129_11_gram2_left_eq : splitChild? row27129Orientation.signs box27129_11_gram1_left 0 0 0 6 (71177256309250) false = box27129_11_gram2_left := by decide +kernel

private def box27129_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram1_left 0 0 0 6 (71177256309250) true).map Grid.toRows)
private def box27129_11_gram2_right : Option (Grid 12) := box27129_11_gram2_rightRows.map Grid.ofRows
private theorem box27129_11_gram2_right_eq : splitChild? row27129Orientation.signs box27129_11_gram1_left 0 0 0 6 (71177256309250) true = box27129_11_gram2_right := by decide +kernel

private theorem box27129_11_gram3_run : box27129_11_gram2_left.bind (run row27129Orientation.signs 0 0x0) = box27129_11_gram2_left :=
  run_from_zero row27129Orientation.signs 0 box27129_11_gram2_left

private def box27129_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram2_left 0 0 4 6 (-168202989183111) false).map Grid.toRows)
private def box27129_11_gram3_left : Option (Grid 12) := box27129_11_gram3_leftRows.map Grid.ofRows
private theorem box27129_11_gram3_left_eq : splitChild? row27129Orientation.signs box27129_11_gram2_left 0 0 4 6 (-168202989183111) false = box27129_11_gram3_left := by decide +kernel

private def box27129_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram2_left 0 0 4 6 (-168202989183111) true).map Grid.toRows)
private def box27129_11_gram3_right : Option (Grid 12) := box27129_11_gram3_rightRows.map Grid.ofRows
private theorem box27129_11_gram3_right_eq : splitChild? row27129Orientation.signs box27129_11_gram2_left 0 0 4 6 (-168202989183111) true = box27129_11_gram3_right := by decide +kernel

private def box27129_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram3_left.bind (run row27129Orientation.signs 5 0x60a4a094a964a0649064))).map Grid.toRows)
private def box27129_11_gram4_run0 : Option (Grid 12) := box27129_11_gram4_run0Rows.map Grid.ofRows
private theorem box27129_11_gram4_run0_eq : (box27129_11_gram3_left.bind (run row27129Orientation.signs 5 0x60a4a094a964a0649064)) = box27129_11_gram4_run0 := by decide +kernel

private theorem box27129_11_gram4_run : box27129_11_gram3_left.bind (run row27129Orientation.signs 5 0x60a4a094a964a0649064) = box27129_11_gram4_run0 :=
  box27129_11_gram4_run0_eq

def box27129_11_gram4 : Tree 12 := .close 5 0x60a4a094a964a0649064
private theorem box27129_11_gram4_checked : box27129_11_gram4.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box27129_11_gram4_run (by decide +kernel)

private def box27129_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram3_right.bind (run row27129Orientation.signs 3 0x506450415460))).map Grid.toRows)
private def box27129_11_gram5_run0 : Option (Grid 12) := box27129_11_gram5_run0Rows.map Grid.ofRows
private theorem box27129_11_gram5_run0_eq : (box27129_11_gram3_right.bind (run row27129Orientation.signs 3 0x506450415460)) = box27129_11_gram5_run0 := by decide +kernel

private theorem box27129_11_gram5_run : box27129_11_gram3_right.bind (run row27129Orientation.signs 3 0x506450415460) = box27129_11_gram5_run0 :=
  box27129_11_gram5_run0_eq

def box27129_11_gram5 : Tree 12 := .close 3 0x506450415460
private theorem box27129_11_gram5_checked : box27129_11_gram5.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box27129_11_gram5_run (by decide +kernel)

def box27129_11_gram3 : Tree 12 := .split 0 0x0 4 6 (-168202989183111) box27129_11_gram4 box27129_11_gram5
private theorem box27129_11_gram3_checked : box27129_11_gram3.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27129_11_gram3_run box27129_11_gram3_left_eq box27129_11_gram3_right_eq box27129_11_gram4_checked box27129_11_gram5_checked

private theorem box27129_11_gram6_run : box27129_11_gram2_right.bind (run row27129Orientation.signs 0 0x0) = box27129_11_gram2_right :=
  run_from_zero row27129Orientation.signs 0 box27129_11_gram2_right

private def box27129_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram2_right 0 0 4 6 (-168202989183111) false).map Grid.toRows)
private def box27129_11_gram6_left : Option (Grid 12) := box27129_11_gram6_leftRows.map Grid.ofRows
private theorem box27129_11_gram6_left_eq : splitChild? row27129Orientation.signs box27129_11_gram2_right 0 0 4 6 (-168202989183111) false = box27129_11_gram6_left := by decide +kernel

private def box27129_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram2_right 0 0 4 6 (-168202989183111) true).map Grid.toRows)
private def box27129_11_gram6_right : Option (Grid 12) := box27129_11_gram6_rightRows.map Grid.ofRows
private theorem box27129_11_gram6_right_eq : splitChild? row27129Orientation.signs box27129_11_gram2_right 0 0 4 6 (-168202989183111) true = box27129_11_gram6_right := by decide +kernel

private def box27129_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram6_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_11_gram7_run0 : Option (Grid 12) := box27129_11_gram7_run0Rows.map Grid.ofRows
private theorem box27129_11_gram7_run0_eq : (box27129_11_gram6_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_11_gram7_run0 := by decide +kernel

private theorem box27129_11_gram7_run : box27129_11_gram6_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_11_gram7_run0 :=
  box27129_11_gram7_run0_eq

private def box27129_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram7_run0 0 0 0 6 (94017899261326) false).map Grid.toRows)
private def box27129_11_gram7_left : Option (Grid 12) := box27129_11_gram7_leftRows.map Grid.ofRows
private theorem box27129_11_gram7_left_eq : splitChild? row27129Orientation.signs box27129_11_gram7_run0 0 0 0 6 (94017899261326) false = box27129_11_gram7_left := by decide +kernel

private def box27129_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram7_run0 0 0 0 6 (94017899261326) true).map Grid.toRows)
private def box27129_11_gram7_right : Option (Grid 12) := box27129_11_gram7_rightRows.map Grid.ofRows
private theorem box27129_11_gram7_right_eq : splitChild? row27129Orientation.signs box27129_11_gram7_run0 0 0 0 6 (94017899261326) true = box27129_11_gram7_right := by decide +kernel

private def box27129_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram7_left.bind (run row27129Orientation.signs 4 0x40a6a096a0649064))).map Grid.toRows)
private def box27129_11_gram8_run0 : Option (Grid 12) := box27129_11_gram8_run0Rows.map Grid.ofRows
private theorem box27129_11_gram8_run0_eq : (box27129_11_gram7_left.bind (run row27129Orientation.signs 4 0x40a6a096a0649064)) = box27129_11_gram8_run0 := by decide +kernel

private theorem box27129_11_gram8_run : box27129_11_gram7_left.bind (run row27129Orientation.signs 4 0x40a6a096a0649064) = box27129_11_gram8_run0 :=
  box27129_11_gram8_run0_eq

def box27129_11_gram8 : Tree 12 := .close 4 0x40a6a096a0649064
private theorem box27129_11_gram8_checked : box27129_11_gram8.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box27129_11_gram8_run (by decide +kernel)

private def box27129_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120))).map Grid.toRows)
private def box27129_11_gram9_run0 : Option (Grid 12) := box27129_11_gram9_run0Rows.map Grid.ofRows
private theorem box27129_11_gram9_run0_eq : (box27129_11_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120)) = box27129_11_gram9_run0 := by decide +kernel

private theorem box27129_11_gram9_run : box27129_11_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120) = box27129_11_gram9_run0 :=
  box27129_11_gram9_run0_eq

private def box27129_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram9_run0 0 0 4 6 (-188212051602409) false).map Grid.toRows)
private def box27129_11_gram9_left : Option (Grid 12) := box27129_11_gram9_leftRows.map Grid.ofRows
private theorem box27129_11_gram9_left_eq : splitChild? row27129Orientation.signs box27129_11_gram9_run0 0 0 4 6 (-188212051602409) false = box27129_11_gram9_left := by decide +kernel

private def box27129_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram9_run0 0 0 4 6 (-188212051602409) true).map Grid.toRows)
private def box27129_11_gram9_right : Option (Grid 12) := box27129_11_gram9_rightRows.map Grid.ofRows
private theorem box27129_11_gram9_right_eq : splitChild? row27129Orientation.signs box27129_11_gram9_run0 0 0 4 6 (-188212051602409) true = box27129_11_gram9_right := by decide +kernel

private def box27129_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram9_left.bind (run row27129Orientation.signs 3 0x639493a4a964))).map Grid.toRows)
private def box27129_11_gram10_run0 : Option (Grid 12) := box27129_11_gram10_run0Rows.map Grid.ofRows
private theorem box27129_11_gram10_run0_eq : (box27129_11_gram9_left.bind (run row27129Orientation.signs 3 0x639493a4a964)) = box27129_11_gram10_run0 := by decide +kernel

private theorem box27129_11_gram10_run : box27129_11_gram9_left.bind (run row27129Orientation.signs 3 0x639493a4a964) = box27129_11_gram10_run0 :=
  box27129_11_gram10_run0_eq

private def box27129_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram10_run0 0 0 0 6 (105438220737364) false).map Grid.toRows)
private def box27129_11_gram10_left : Option (Grid 12) := box27129_11_gram10_leftRows.map Grid.ofRows
private theorem box27129_11_gram10_left_eq : splitChild? row27129Orientation.signs box27129_11_gram10_run0 0 0 0 6 (105438220737364) false = box27129_11_gram10_left := by decide +kernel

private def box27129_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram10_run0 0 0 0 6 (105438220737364) true).map Grid.toRows)
private def box27129_11_gram10_right : Option (Grid 12) := box27129_11_gram10_rightRows.map Grid.ofRows
private theorem box27129_11_gram10_right_eq : splitChild? row27129Orientation.signs box27129_11_gram10_run0 0 0 0 6 (105438220737364) true = box27129_11_gram10_right := by decide +kernel

private def box27129_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram10_left.bind (run row27129Orientation.signs 4 0x3160614061306310))).map Grid.toRows)
private def box27129_11_gram11_run0 : Option (Grid 12) := box27129_11_gram11_run0Rows.map Grid.ofRows
private theorem box27129_11_gram11_run0_eq : (box27129_11_gram10_left.bind (run row27129Orientation.signs 4 0x3160614061306310)) = box27129_11_gram11_run0 := by decide +kernel

private theorem box27129_11_gram11_run : box27129_11_gram10_left.bind (run row27129Orientation.signs 4 0x3160614061306310) = box27129_11_gram11_run0 :=
  box27129_11_gram11_run0_eq

def box27129_11_gram11 : Tree 12 := .close 4 0x3160614061306310
private theorem box27129_11_gram11_checked : box27129_11_gram11.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box27129_11_gram11_run (by decide +kernel)

private def box27129_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram10_right.bind (run row27129Orientation.signs 9 0xa064a053a062a29192615061216061406120))).map Grid.toRows)
private def box27129_11_gram12_run0 : Option (Grid 12) := box27129_11_gram12_run0Rows.map Grid.ofRows
private theorem box27129_11_gram12_run0_eq : (box27129_11_gram10_right.bind (run row27129Orientation.signs 9 0xa064a053a062a29192615061216061406120)) = box27129_11_gram12_run0 := by decide +kernel

private theorem box27129_11_gram12_run : box27129_11_gram10_right.bind (run row27129Orientation.signs 9 0xa064a053a062a29192615061216061406120) = box27129_11_gram12_run0 :=
  box27129_11_gram12_run0_eq

def box27129_11_gram12 : Tree 12 := .close 9 0xa064a053a062a29192615061216061406120
private theorem box27129_11_gram12_checked : box27129_11_gram12.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box27129_11_gram12_run (by decide +kernel)

def box27129_11_gram10 : Tree 12 := .split 3 0x639493a4a964 0 6 (105438220737364) box27129_11_gram11 box27129_11_gram12
private theorem box27129_11_gram10_checked : box27129_11_gram10.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box27129_11_gram10_run box27129_11_gram10_left_eq box27129_11_gram10_right_eq box27129_11_gram11_checked box27129_11_gram12_checked

private def box27129_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram9_right.bind (run row27129Orientation.signs 2 0x60949064))).map Grid.toRows)
private def box27129_11_gram13_run0 : Option (Grid 12) := box27129_11_gram13_run0Rows.map Grid.ofRows
private theorem box27129_11_gram13_run0_eq : (box27129_11_gram9_right.bind (run row27129Orientation.signs 2 0x60949064)) = box27129_11_gram13_run0 := by decide +kernel

private theorem box27129_11_gram13_run : box27129_11_gram9_right.bind (run row27129Orientation.signs 2 0x60949064) = box27129_11_gram13_run0 :=
  box27129_11_gram13_run0_eq

def box27129_11_gram13 : Tree 12 := .close 2 0x60949064
private theorem box27129_11_gram13_checked : box27129_11_gram13.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box27129_11_gram13_run (by decide +kernel)

def box27129_11_gram9 : Tree 12 := .split 3 0x906161406120 4 6 (-188212051602409) box27129_11_gram10 box27129_11_gram13
private theorem box27129_11_gram9_checked : box27129_11_gram9.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box27129_11_gram9_run box27129_11_gram9_left_eq box27129_11_gram9_right_eq box27129_11_gram10_checked box27129_11_gram13_checked

def box27129_11_gram7 : Tree 12 := .split 1 0xa964 0 6 (94017899261326) box27129_11_gram8 box27129_11_gram9
private theorem box27129_11_gram7_checked : box27129_11_gram7.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box27129_11_gram7_run box27129_11_gram7_left_eq box27129_11_gram7_right_eq box27129_11_gram8_checked box27129_11_gram9_checked

private def box27129_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram6_right.bind (run row27129Orientation.signs 4 0xa096a964a0649064))).map Grid.toRows)
private def box27129_11_gram14_run0 : Option (Grid 12) := box27129_11_gram14_run0Rows.map Grid.ofRows
private theorem box27129_11_gram14_run0_eq : (box27129_11_gram6_right.bind (run row27129Orientation.signs 4 0xa096a964a0649064)) = box27129_11_gram14_run0 := by decide +kernel

private theorem box27129_11_gram14_run : box27129_11_gram6_right.bind (run row27129Orientation.signs 4 0xa096a964a0649064) = box27129_11_gram14_run0 :=
  box27129_11_gram14_run0_eq

def box27129_11_gram14 : Tree 12 := .close 4 0xa096a964a0649064
private theorem box27129_11_gram14_checked : box27129_11_gram14.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27129_11_gram14_run (by decide +kernel)

def box27129_11_gram6 : Tree 12 := .split 0 0x0 4 6 (-168202989183111) box27129_11_gram7 box27129_11_gram14
private theorem box27129_11_gram6_checked : box27129_11_gram6.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27129_11_gram6_run box27129_11_gram6_left_eq box27129_11_gram6_right_eq box27129_11_gram7_checked box27129_11_gram14_checked

def box27129_11_gram2 : Tree 12 := .split 0 0x0 0 6 (71177256309250) box27129_11_gram3 box27129_11_gram6
private theorem box27129_11_gram2_checked : box27129_11_gram2.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27129_11_gram2_run box27129_11_gram2_left_eq box27129_11_gram2_right_eq box27129_11_gram3_checked box27129_11_gram6_checked

private def box27129_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram1_right.bind (run row27129Orientation.signs 13 0x912092a690a690a4a9646054504164a054105496a096a9645064))).map Grid.toRows)
private def box27129_11_gram15_run0 : Option (Grid 12) := box27129_11_gram15_run0Rows.map Grid.ofRows
private theorem box27129_11_gram15_run0_eq : (box27129_11_gram1_right.bind (run row27129Orientation.signs 13 0x912092a690a690a4a9646054504164a054105496a096a9645064)) = box27129_11_gram15_run0 := by decide +kernel

private theorem box27129_11_gram15_run : box27129_11_gram1_right.bind (run row27129Orientation.signs 13 0x912092a690a690a4a9646054504164a054105496a096a9645064) = box27129_11_gram15_run0 :=
  box27129_11_gram15_run0_eq

def box27129_11_gram15 : Tree 12 := .close 13 0x912092a690a690a4a9646054504164a054105496a096a9645064
private theorem box27129_11_gram15_checked : box27129_11_gram15.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27129_11_gram15_run (by decide +kernel)

def box27129_11_gram1 : Tree 12 := .split 0 0x0 4 6 (-128184864344514) box27129_11_gram2 box27129_11_gram15
private theorem box27129_11_gram1_checked : box27129_11_gram1.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27129_11_gram1_run box27129_11_gram1_left_eq box27129_11_gram1_right_eq box27129_11_gram2_checked box27129_11_gram15_checked

private def box27129_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram0_right.bind (run row27129Orientation.signs 8 0x61959561619595616195956161956120))).map Grid.toRows)
private def box27129_11_gram16_run0 : Option (Grid 12) := box27129_11_gram16_run0Rows.map Grid.ofRows
private theorem box27129_11_gram16_run0_eq : (box27129_11_gram0_right.bind (run row27129Orientation.signs 8 0x61959561619595616195956161956120)) = box27129_11_gram16_run0 := by decide +kernel

private theorem box27129_11_gram16_run : box27129_11_gram0_right.bind (run row27129Orientation.signs 8 0x61959561619595616195956161956120) = box27129_11_gram16_run0 :=
  box27129_11_gram16_run0_eq

private def box27129_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram16_run0 0 0 4 6 (-128184864344514) false).map Grid.toRows)
private def box27129_11_gram16_left : Option (Grid 12) := box27129_11_gram16_leftRows.map Grid.ofRows
private theorem box27129_11_gram16_left_eq : splitChild? row27129Orientation.signs box27129_11_gram16_run0 0 0 4 6 (-128184864344514) false = box27129_11_gram16_left := by decide +kernel

private def box27129_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram16_run0 0 0 4 6 (-128184864344514) true).map Grid.toRows)
private def box27129_11_gram16_right : Option (Grid 12) := box27129_11_gram16_rightRows.map Grid.ofRows
private theorem box27129_11_gram16_right_eq : splitChild? row27129Orientation.signs box27129_11_gram16_run0 0 0 4 6 (-128184864344514) true = box27129_11_gram16_right := by decide +kernel

private theorem box27129_11_gram17_run : box27129_11_gram16_left.bind (run row27129Orientation.signs 0 0x0) = box27129_11_gram16_left :=
  run_from_zero row27129Orientation.signs 0 box27129_11_gram16_left

private def box27129_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram16_left 0 0 0 6 (162539828117554) false).map Grid.toRows)
private def box27129_11_gram17_left : Option (Grid 12) := box27129_11_gram17_leftRows.map Grid.ofRows
private theorem box27129_11_gram17_left_eq : splitChild? row27129Orientation.signs box27129_11_gram16_left 0 0 0 6 (162539828117554) false = box27129_11_gram17_left := by decide +kernel

private def box27129_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram16_left 0 0 0 6 (162539828117554) true).map Grid.toRows)
private def box27129_11_gram17_right : Option (Grid 12) := box27129_11_gram17_rightRows.map Grid.ofRows
private theorem box27129_11_gram17_right_eq : splitChild? row27129Orientation.signs box27129_11_gram16_left 0 0 0 6 (162539828117554) true = box27129_11_gram17_right := by decide +kernel

private theorem box27129_11_gram18_run : box27129_11_gram17_left.bind (run row27129Orientation.signs 0 0x0) = box27129_11_gram17_left :=
  run_from_zero row27129Orientation.signs 0 box27129_11_gram17_left

private def box27129_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram17_left 0 0 4 6 (-168202989183111) false).map Grid.toRows)
private def box27129_11_gram18_left : Option (Grid 12) := box27129_11_gram18_leftRows.map Grid.ofRows
private theorem box27129_11_gram18_left_eq : splitChild? row27129Orientation.signs box27129_11_gram17_left 0 0 4 6 (-168202989183111) false = box27129_11_gram18_left := by decide +kernel

private def box27129_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram17_left 0 0 4 6 (-168202989183111) true).map Grid.toRows)
private def box27129_11_gram18_right : Option (Grid 12) := box27129_11_gram18_rightRows.map Grid.ofRows
private theorem box27129_11_gram18_right_eq : splitChild? row27129Orientation.signs box27129_11_gram17_left 0 0 4 6 (-168202989183111) true = box27129_11_gram18_right := by decide +kernel

private def box27129_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram18_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_11_gram19_run0 : Option (Grid 12) := box27129_11_gram19_run0Rows.map Grid.ofRows
private theorem box27129_11_gram19_run0_eq : (box27129_11_gram18_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_11_gram19_run0 := by decide +kernel

private theorem box27129_11_gram19_run : box27129_11_gram18_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_11_gram19_run0 :=
  box27129_11_gram19_run0_eq

private def box27129_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram19_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27129_11_gram19_left : Option (Grid 12) := box27129_11_gram19_leftRows.map Grid.ofRows
private theorem box27129_11_gram19_left_eq : splitChild? row27129Orientation.signs box27129_11_gram19_run0 0 0 0 6 (139699185165478) false = box27129_11_gram19_left := by decide +kernel

private def box27129_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram19_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27129_11_gram19_right : Option (Grid 12) := box27129_11_gram19_rightRows.map Grid.ofRows
private theorem box27129_11_gram19_right_eq : splitChild? row27129Orientation.signs box27129_11_gram19_run0 0 0 0 6 (139699185165478) true = box27129_11_gram19_right := by decide +kernel

private def box27129_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram19_left.bind (run row27129Orientation.signs 29 0x3240321042a6a24021404230321042a63294926142319321a290a940214042a6a062a290a06242313210a2964296a05392619061506121606140))).map Grid.toRows)
private def box27129_11_gram20_run0 : Option (Grid 12) := box27129_11_gram20_run0Rows.map Grid.ofRows
private theorem box27129_11_gram20_run0_eq : (box27129_11_gram19_left.bind (run row27129Orientation.signs 29 0x3240321042a6a24021404230321042a63294926142319321a290a940214042a6a062a290a06242313210a2964296a05392619061506121606140)) = box27129_11_gram20_run0 := by decide +kernel

private theorem box27129_11_gram20_run : box27129_11_gram19_left.bind (run row27129Orientation.signs 29 0x3240321042a6a24021404230321042a63294926142319321a290a940214042a6a062a290a06242313210a2964296a05392619061506121606140) = box27129_11_gram20_run0 :=
  box27129_11_gram20_run0_eq

def box27129_11_gram20 : Tree 12 := .close 29 0x3240321042a6a24021404230321042a63294926142319321a290a940214042a6a062a290a06242313210a2964296a05392619061506121606140
private theorem box27129_11_gram20_checked : box27129_11_gram20.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27129_11_gram20_run (by decide +kernel)

private def box27129_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram19_right.bind (run row27129Orientation.signs 32 0x72838273735282919261526153419821652154a07340324021404230321052a742a632a670a550a46394a062a290429021907540934093106310a053a06290627062a29154619261906150614260216061406120))).map Grid.toRows)
private def box27129_11_gram21_run0 : Option (Grid 12) := box27129_11_gram21_run0Rows.map Grid.ofRows
private theorem box27129_11_gram21_run0_eq : (box27129_11_gram19_right.bind (run row27129Orientation.signs 32 0x72838273735282919261526153419821652154a07340324021404230321052a742a632a670a550a46394a062a290429021907540934093106310a053a06290627062a29154619261906150614260216061406120)) = box27129_11_gram21_run0 := by decide +kernel

private def box27129_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram21_run0.bind (run row27129Orientation.signs 10 0x72838273735282919261526153419821652154a0))).map Grid.toRows)
private def box27129_11_gram21_run32 : Option (Grid 12) := box27129_11_gram21_run32Rows.map Grid.ofRows
private theorem box27129_11_gram21_run32_eq : (box27129_11_gram21_run0.bind (run row27129Orientation.signs 10 0x72838273735282919261526153419821652154a0)) = box27129_11_gram21_run32 := by decide +kernel

private theorem box27129_11_gram21_run : box27129_11_gram19_right.bind (run row27129Orientation.signs 42 0x72838273735282919261526153419821652154a07340324021404230321052a742a632a670a550a46394a062a290429021907540934093106310a053a06290627062a29154619261906150614260216061406120) = box27129_11_gram21_run32 :=
  run_from_eq row27129Orientation.signs 32 10 0x72838273735282919261526153419821652154a07340324021404230321052a742a632a670a550a46394a062a290429021907540934093106310a053a06290627062a29154619261906150614260216061406120 box27129_11_gram21_run0_eq (box27129_11_gram21_run32_eq)

def box27129_11_gram21 : Tree 12 := .close 42 0x72838273735282919261526153419821652154a07340324021404230321052a742a632a670a550a46394a062a290429021907540934093106310a053a06290627062a29154619261906150614260216061406120
private theorem box27129_11_gram21_checked : box27129_11_gram21.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27129_11_gram21_run (by decide +kernel)

def box27129_11_gram19 : Tree 12 := .split 1 0xa964 0 6 (139699185165478) box27129_11_gram20 box27129_11_gram21
private theorem box27129_11_gram19_checked : box27129_11_gram19.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box27129_11_gram19_run box27129_11_gram19_left_eq box27129_11_gram19_right_eq box27129_11_gram20_checked box27129_11_gram21_checked

private def box27129_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram18_right.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_11_gram22_run0 : Option (Grid 12) := box27129_11_gram22_run0Rows.map Grid.ofRows
private theorem box27129_11_gram22_run0_eq : (box27129_11_gram18_right.bind (run row27129Orientation.signs 1 0xa964)) = box27129_11_gram22_run0 := by decide +kernel

private theorem box27129_11_gram22_run : box27129_11_gram18_right.bind (run row27129Orientation.signs 1 0xa964) = box27129_11_gram22_run0 :=
  box27129_11_gram22_run0_eq

private def box27129_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram22_run0 0 0 0 6 (139699185165478) false).map Grid.toRows)
private def box27129_11_gram22_left : Option (Grid 12) := box27129_11_gram22_leftRows.map Grid.ofRows
private theorem box27129_11_gram22_left_eq : splitChild? row27129Orientation.signs box27129_11_gram22_run0 0 0 0 6 (139699185165478) false = box27129_11_gram22_left := by decide +kernel

private def box27129_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram22_run0 0 0 0 6 (139699185165478) true).map Grid.toRows)
private def box27129_11_gram22_right : Option (Grid 12) := box27129_11_gram22_rightRows.map Grid.ofRows
private theorem box27129_11_gram22_right_eq : splitChild? row27129Orientation.signs box27129_11_gram22_run0 0 0 0 6 (139699185165478) true = box27129_11_gram22_right := by decide +kernel

private theorem box27129_11_gram23_run : box27129_11_gram22_left.bind (run row27129Orientation.signs 0 0x0) = box27129_11_gram22_left :=
  run_from_zero row27129Orientation.signs 0 box27129_11_gram22_left

private def box27129_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram22_left 0 0 4 6 (-148193926763813) false).map Grid.toRows)
private def box27129_11_gram23_left : Option (Grid 12) := box27129_11_gram23_leftRows.map Grid.ofRows
private theorem box27129_11_gram23_left_eq : splitChild? row27129Orientation.signs box27129_11_gram22_left 0 0 4 6 (-148193926763813) false = box27129_11_gram23_left := by decide +kernel

private def box27129_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram22_left 0 0 4 6 (-148193926763813) true).map Grid.toRows)
private def box27129_11_gram23_right : Option (Grid 12) := box27129_11_gram23_rightRows.map Grid.ofRows
private theorem box27129_11_gram23_right_eq : splitChild? row27129Orientation.signs box27129_11_gram22_left 0 0 4 6 (-148193926763813) true = box27129_11_gram23_right := by decide +kernel

private def box27129_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram23_left.bind (run row27129Orientation.signs 5 0x90649061904191606140))).map Grid.toRows)
private def box27129_11_gram24_run0 : Option (Grid 12) := box27129_11_gram24_run0Rows.map Grid.ofRows
private theorem box27129_11_gram24_run0_eq : (box27129_11_gram23_left.bind (run row27129Orientation.signs 5 0x90649061904191606140)) = box27129_11_gram24_run0 := by decide +kernel

private theorem box27129_11_gram24_run : box27129_11_gram23_left.bind (run row27129Orientation.signs 5 0x90649061904191606140) = box27129_11_gram24_run0 :=
  box27129_11_gram24_run0_eq

def box27129_11_gram24 : Tree 12 := .close 5 0x90649061904191606140
private theorem box27129_11_gram24_checked : box27129_11_gram24.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box27129_11_gram24_run (by decide +kernel)

private def box27129_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram23_right.bind (run row27129Orientation.signs 4 0x9061904191606140))).map Grid.toRows)
private def box27129_11_gram25_run0 : Option (Grid 12) := box27129_11_gram25_run0Rows.map Grid.ofRows
private theorem box27129_11_gram25_run0_eq : (box27129_11_gram23_right.bind (run row27129Orientation.signs 4 0x9061904191606140)) = box27129_11_gram25_run0 := by decide +kernel

private theorem box27129_11_gram25_run : box27129_11_gram23_right.bind (run row27129Orientation.signs 4 0x9061904191606140) = box27129_11_gram25_run0 :=
  box27129_11_gram25_run0_eq

def box27129_11_gram25 : Tree 12 := .close 4 0x9061904191606140
private theorem box27129_11_gram25_checked : box27129_11_gram25.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box27129_11_gram25_run (by decide +kernel)

def box27129_11_gram23 : Tree 12 := .split 0 0x0 4 6 (-148193926763813) box27129_11_gram24 box27129_11_gram25
private theorem box27129_11_gram23_checked : box27129_11_gram23.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box27129_11_gram23_run box27129_11_gram23_left_eq box27129_11_gram23_right_eq box27129_11_gram24_checked box27129_11_gram25_checked

private def box27129_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram22_right.bind (run row27129Orientation.signs 21 0x4230321042a6a29432414231214042a6a294926142312160321042966195956192614260216061406120))).map Grid.toRows)
private def box27129_11_gram26_run0 : Option (Grid 12) := box27129_11_gram26_run0Rows.map Grid.ofRows
private theorem box27129_11_gram26_run0_eq : (box27129_11_gram22_right.bind (run row27129Orientation.signs 21 0x4230321042a6a29432414231214042a6a294926142312160321042966195956192614260216061406120)) = box27129_11_gram26_run0 := by decide +kernel

private theorem box27129_11_gram26_run : box27129_11_gram22_right.bind (run row27129Orientation.signs 21 0x4230321042a6a29432414231214042a6a294926142312160321042966195956192614260216061406120) = box27129_11_gram26_run0 :=
  box27129_11_gram26_run0_eq

def box27129_11_gram26 : Tree 12 := .close 21 0x4230321042a6a29432414231214042a6a294926142312160321042966195956192614260216061406120
private theorem box27129_11_gram26_checked : box27129_11_gram26.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box27129_11_gram26_run (by decide +kernel)

def box27129_11_gram22 : Tree 12 := .split 1 0xa964 0 6 (139699185165478) box27129_11_gram23 box27129_11_gram26
private theorem box27129_11_gram22_checked : box27129_11_gram22.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box27129_11_gram22_run box27129_11_gram22_left_eq box27129_11_gram22_right_eq box27129_11_gram23_checked box27129_11_gram26_checked

def box27129_11_gram18 : Tree 12 := .split 0 0x0 4 6 (-168202989183111) box27129_11_gram19 box27129_11_gram22
private theorem box27129_11_gram18_checked : box27129_11_gram18.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box27129_11_gram18_run box27129_11_gram18_left_eq box27129_11_gram18_right_eq box27129_11_gram19_checked box27129_11_gram22_checked

private def box27129_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram17_right.bind (run row27129Orientation.signs 7 0x6120219661959561926121606120))).map Grid.toRows)
private def box27129_11_gram27_run0 : Option (Grid 12) := box27129_11_gram27_run0Rows.map Grid.ofRows
private theorem box27129_11_gram27_run0_eq : (box27129_11_gram17_right.bind (run row27129Orientation.signs 7 0x6120219661959561926121606120)) = box27129_11_gram27_run0 := by decide +kernel

private theorem box27129_11_gram27_run : box27129_11_gram17_right.bind (run row27129Orientation.signs 7 0x6120219661959561926121606120) = box27129_11_gram27_run0 :=
  box27129_11_gram27_run0_eq

def box27129_11_gram27 : Tree 12 := .close 7 0x6120219661959561926121606120
private theorem box27129_11_gram27_checked : box27129_11_gram27.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box27129_11_gram27_run (by decide +kernel)

def box27129_11_gram17 : Tree 12 := .split 0 0x0 0 6 (162539828117554) box27129_11_gram18 box27129_11_gram27
private theorem box27129_11_gram17_checked : box27129_11_gram17.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box27129_11_gram17_run box27129_11_gram17_left_eq box27129_11_gram17_right_eq box27129_11_gram18_checked box27129_11_gram27_checked

private def box27129_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram16_right.bind (run row27129Orientation.signs 3 0x7062549676a4))).map Grid.toRows)
private def box27129_11_gram28_run0 : Option (Grid 12) := box27129_11_gram28_run0Rows.map Grid.ofRows
private theorem box27129_11_gram28_run0_eq : (box27129_11_gram16_right.bind (run row27129Orientation.signs 3 0x7062549676a4)) = box27129_11_gram28_run0 := by decide +kernel

private theorem box27129_11_gram28_run : box27129_11_gram16_right.bind (run row27129Orientation.signs 3 0x7062549676a4) = box27129_11_gram28_run0 :=
  box27129_11_gram28_run0_eq

private def box27129_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram28_run0 0 0 0 6 (162539828117554) false).map Grid.toRows)
private def box27129_11_gram28_left : Option (Grid 12) := box27129_11_gram28_leftRows.map Grid.ofRows
private theorem box27129_11_gram28_left_eq : splitChild? row27129Orientation.signs box27129_11_gram28_run0 0 0 0 6 (162539828117554) false = box27129_11_gram28_left := by decide +kernel

private def box27129_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_11_gram28_run0 0 0 0 6 (162539828117554) true).map Grid.toRows)
private def box27129_11_gram28_right : Option (Grid 12) := box27129_11_gram28_rightRows.map Grid.ofRows
private theorem box27129_11_gram28_right_eq : splitChild? row27129Orientation.signs box27129_11_gram28_run0 0 0 0 6 (162539828117554) true = box27129_11_gram28_right := by decide +kernel

private def box27129_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram28_left.bind (run row27129Orientation.signs 16 0x6054546364536543637260726370327076407340732054105064706250617640))).map Grid.toRows)
private def box27129_11_gram29_run0 : Option (Grid 12) := box27129_11_gram29_run0Rows.map Grid.ofRows
private theorem box27129_11_gram29_run0_eq : (box27129_11_gram28_left.bind (run row27129Orientation.signs 16 0x6054546364536543637260726370327076407340732054105064706250617640)) = box27129_11_gram29_run0 := by decide +kernel

private theorem box27129_11_gram29_run : box27129_11_gram28_left.bind (run row27129Orientation.signs 16 0x6054546364536543637260726370327076407340732054105064706250617640) = box27129_11_gram29_run0 :=
  box27129_11_gram29_run0_eq

def box27129_11_gram29 : Tree 12 := .close 16 0x6054546364536543637260726370327076407340732054105064706250617640
private theorem box27129_11_gram29_checked : box27129_11_gram29.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box27129_11_gram29_run (by decide +kernel)

private def box27129_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_11_gram28_right.bind (run row27129Orientation.signs 7 0x6120219661959561926121606120))).map Grid.toRows)
private def box27129_11_gram30_run0 : Option (Grid 12) := box27129_11_gram30_run0Rows.map Grid.ofRows
private theorem box27129_11_gram30_run0_eq : (box27129_11_gram28_right.bind (run row27129Orientation.signs 7 0x6120219661959561926121606120)) = box27129_11_gram30_run0 := by decide +kernel

private theorem box27129_11_gram30_run : box27129_11_gram28_right.bind (run row27129Orientation.signs 7 0x6120219661959561926121606120) = box27129_11_gram30_run0 :=
  box27129_11_gram30_run0_eq

def box27129_11_gram30 : Tree 12 := .close 7 0x6120219661959561926121606120
private theorem box27129_11_gram30_checked : box27129_11_gram30.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box27129_11_gram30_run (by decide +kernel)

def box27129_11_gram28 : Tree 12 := .split 3 0x7062549676a4 0 6 (162539828117554) box27129_11_gram29 box27129_11_gram30
private theorem box27129_11_gram28_checked : box27129_11_gram28.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box27129_11_gram28_run box27129_11_gram28_left_eq box27129_11_gram28_right_eq box27129_11_gram29_checked box27129_11_gram30_checked

def box27129_11_gram16 : Tree 12 := .split 8 0x61959561619595616195956161956120 4 6 (-128184864344514) box27129_11_gram17 box27129_11_gram28
private theorem box27129_11_gram16_checked : box27129_11_gram16.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27129_11_gram16_run box27129_11_gram16_left_eq box27129_11_gram16_right_eq box27129_11_gram17_checked box27129_11_gram28_checked

def box27129_11_gram0 : Tree 12 := .split 13 0x32102130321021303210649554a350a3a0435491904190312130 0 6 (116858542213402) box27129_11_gram1 box27129_11_gram16
private theorem box27129_11_gram0_checked : box27129_11_gram0.checkToFrom row27129Orientation.signs (fun _ => false) box27129_11_start = true :=
  Tree.checkToFrom_split_eq box27129_11_gram0_run box27129_11_gram0_left_eq box27129_11_gram0_right_eq box27129_11_gram1_checked box27129_11_gram16_checked

def box27129_11 : CoherenceTree 12 := .box box27129_11_gram0

theorem box27129_11_checked : box27129_11.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27129Pattern) (s := row27129Orientation.signs) (cuts := row27129Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27129_11_gram0)
    box27129_11_start_eq box27129_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
