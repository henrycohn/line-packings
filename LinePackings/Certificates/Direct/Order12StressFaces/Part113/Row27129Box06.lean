module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27129 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27129_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27129Pattern row27129Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27129_6_start : Option (Grid 12) := box27129_6_startRows.map Grid.ofRows
private theorem box27129_6_start_eq : (some (angleStart row27129Pattern row27129Cuts (206004498580110, 206373934487043))) = box27129_6_start := by decide +kernel

private def box27129_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_start.bind (run row27129Orientation.signs 5 0x54a350a3a153a0439041))).map Grid.toRows)
private def box27129_6_gram0_run0 : Option (Grid 12) := box27129_6_gram0_run0Rows.map Grid.ofRows
private theorem box27129_6_gram0_run0_eq : (box27129_6_start.bind (run row27129Orientation.signs 5 0x54a350a3a153a0439041)) = box27129_6_gram0_run0 := by decide +kernel

private theorem box27129_6_gram0_run : box27129_6_start.bind (run row27129Orientation.signs 5 0x54a350a3a153a0439041) = box27129_6_gram0_run0 :=
  box27129_6_gram0_run0_eq

private def box27129_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram0_run0 0 0 0 6 (113219021286510) false).map Grid.toRows)
private def box27129_6_gram0_left : Option (Grid 12) := box27129_6_gram0_leftRows.map Grid.ofRows
private theorem box27129_6_gram0_left_eq : splitChild? row27129Orientation.signs box27129_6_gram0_run0 0 0 0 6 (113219021286510) false = box27129_6_gram0_left := by decide +kernel

private def box27129_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram0_run0 0 0 0 6 (113219021286510) true).map Grid.toRows)
private def box27129_6_gram0_right : Option (Grid 12) := box27129_6_gram0_rightRows.map Grid.ofRows
private theorem box27129_6_gram0_right_eq : splitChild? row27129Orientation.signs box27129_6_gram0_run0 0 0 0 6 (113219021286510) true = box27129_6_gram0_right := by decide +kernel

private theorem box27129_6_gram1_run : box27129_6_gram0_left.bind (run row27129Orientation.signs 0 0x0) = box27129_6_gram0_left :=
  run_from_zero row27129Orientation.signs 0 box27129_6_gram0_left

private def box27129_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram0_left 0 0 4 6 (-121260457671213) false).map Grid.toRows)
private def box27129_6_gram1_left : Option (Grid 12) := box27129_6_gram1_leftRows.map Grid.ofRows
private theorem box27129_6_gram1_left_eq : splitChild? row27129Orientation.signs box27129_6_gram0_left 0 0 4 6 (-121260457671213) false = box27129_6_gram1_left := by decide +kernel

private def box27129_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram0_left 0 0 4 6 (-121260457671213) true).map Grid.toRows)
private def box27129_6_gram1_right : Option (Grid 12) := box27129_6_gram1_rightRows.map Grid.ofRows
private theorem box27129_6_gram1_right_eq : splitChild? row27129Orientation.signs box27129_6_gram0_left 0 0 4 6 (-121260457671213) true = box27129_6_gram1_right := by decide +kernel

private def box27129_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram1_left.bind (run row27129Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box27129_6_gram2_run0 : Option (Grid 12) := box27129_6_gram2_run0Rows.map Grid.ofRows
private theorem box27129_6_gram2_run0_eq : (box27129_6_gram1_left.bind (run row27129Orientation.signs 1 0x61a4)) = box27129_6_gram2_run0 := by decide +kernel

private theorem box27129_6_gram2_run : box27129_6_gram1_left.bind (run row27129Orientation.signs 1 0x61a4) = box27129_6_gram2_run0 :=
  box27129_6_gram2_run0_eq

private def box27129_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram2_run0 0 0 0 6 (66641564686244) false).map Grid.toRows)
private def box27129_6_gram2_left : Option (Grid 12) := box27129_6_gram2_leftRows.map Grid.ofRows
private theorem box27129_6_gram2_left_eq : splitChild? row27129Orientation.signs box27129_6_gram2_run0 0 0 0 6 (66641564686244) false = box27129_6_gram2_left := by decide +kernel

private def box27129_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram2_run0 0 0 0 6 (66641564686244) true).map Grid.toRows)
private def box27129_6_gram2_right : Option (Grid 12) := box27129_6_gram2_rightRows.map Grid.ofRows
private theorem box27129_6_gram2_right_eq : splitChild? row27129Orientation.signs box27129_6_gram2_run0 0 0 0 6 (66641564686244) true = box27129_6_gram2_right := by decide +kernel

private def box27129_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram2_left.bind (run row27129Orientation.signs 8 0x60949064906164a06190a09690616190))).map Grid.toRows)
private def box27129_6_gram3_run0 : Option (Grid 12) := box27129_6_gram3_run0Rows.map Grid.ofRows
private theorem box27129_6_gram3_run0_eq : (box27129_6_gram2_left.bind (run row27129Orientation.signs 8 0x60949064906164a06190a09690616190)) = box27129_6_gram3_run0 := by decide +kernel

private theorem box27129_6_gram3_run : box27129_6_gram2_left.bind (run row27129Orientation.signs 8 0x60949064906164a06190a09690616190) = box27129_6_gram3_run0 :=
  box27129_6_gram3_run0_eq

def box27129_6_gram3 : Tree 12 := .close 8 0x60949064906164a06190a09690616190
private theorem box27129_6_gram3_checked : box27129_6_gram3.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27129_6_gram3_run (by decide +kernel)

private theorem box27129_6_gram4_run : box27129_6_gram2_right.bind (run row27129Orientation.signs 0 0x0) = box27129_6_gram2_right :=
  run_from_zero row27129Orientation.signs 0 box27129_6_gram2_right

private def box27129_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram2_right 0 0 4 6 (-163817196079128) false).map Grid.toRows)
private def box27129_6_gram4_left : Option (Grid 12) := box27129_6_gram4_leftRows.map Grid.ofRows
private theorem box27129_6_gram4_left_eq : splitChild? row27129Orientation.signs box27129_6_gram2_right 0 0 4 6 (-163817196079128) false = box27129_6_gram4_left := by decide +kernel

private def box27129_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram2_right 0 0 4 6 (-163817196079128) true).map Grid.toRows)
private def box27129_6_gram4_right : Option (Grid 12) := box27129_6_gram4_rightRows.map Grid.ofRows
private theorem box27129_6_gram4_right_eq : splitChild? row27129Orientation.signs box27129_6_gram2_right 0 0 4 6 (-163817196079128) true = box27129_6_gram4_right := by decide +kernel

private theorem box27129_6_gram5_run : box27129_6_gram4_left.bind (run row27129Orientation.signs 0 0x0) = box27129_6_gram4_left :=
  run_from_zero row27129Orientation.signs 0 box27129_6_gram4_left

private def box27129_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram4_left 0 0 0 6 (89930292986377) false).map Grid.toRows)
private def box27129_6_gram5_left : Option (Grid 12) := box27129_6_gram5_leftRows.map Grid.ofRows
private theorem box27129_6_gram5_left_eq : splitChild? row27129Orientation.signs box27129_6_gram4_left 0 0 0 6 (89930292986377) false = box27129_6_gram5_left := by decide +kernel

private def box27129_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram4_left 0 0 0 6 (89930292986377) true).map Grid.toRows)
private def box27129_6_gram5_right : Option (Grid 12) := box27129_6_gram5_rightRows.map Grid.ofRows
private theorem box27129_6_gram5_right_eq : splitChild? row27129Orientation.signs box27129_6_gram4_left 0 0 0 6 (89930292986377) true = box27129_6_gram5_right := by decide +kernel

private def box27129_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram5_left.bind (run row27129Orientation.signs 6 0x40a6a096a064906490616140))).map Grid.toRows)
private def box27129_6_gram6_run0 : Option (Grid 12) := box27129_6_gram6_run0Rows.map Grid.ofRows
private theorem box27129_6_gram6_run0_eq : (box27129_6_gram5_left.bind (run row27129Orientation.signs 6 0x40a6a096a064906490616140)) = box27129_6_gram6_run0 := by decide +kernel

private theorem box27129_6_gram6_run : box27129_6_gram5_left.bind (run row27129Orientation.signs 6 0x40a6a096a064906490616140) = box27129_6_gram6_run0 :=
  box27129_6_gram6_run0_eq

def box27129_6_gram6 : Tree 12 := .close 6 0x40a6a096a064906490616140
private theorem box27129_6_gram6_checked : box27129_6_gram6.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27129_6_gram6_run (by decide +kernel)

private def box27129_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram5_right.bind (run row27129Orientation.signs 5 0x90616190906161406120))).map Grid.toRows)
private def box27129_6_gram7_run0 : Option (Grid 12) := box27129_6_gram7_run0Rows.map Grid.ofRows
private theorem box27129_6_gram7_run0_eq : (box27129_6_gram5_right.bind (run row27129Orientation.signs 5 0x90616190906161406120)) = box27129_6_gram7_run0 := by decide +kernel

private theorem box27129_6_gram7_run : box27129_6_gram5_right.bind (run row27129Orientation.signs 5 0x90616190906161406120) = box27129_6_gram7_run0 :=
  box27129_6_gram7_run0_eq

private def box27129_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram7_run0 0 0 4 6 (-185095565283086) false).map Grid.toRows)
private def box27129_6_gram7_left : Option (Grid 12) := box27129_6_gram7_leftRows.map Grid.ofRows
private theorem box27129_6_gram7_left_eq : splitChild? row27129Orientation.signs box27129_6_gram7_run0 0 0 4 6 (-185095565283086) false = box27129_6_gram7_left := by decide +kernel

private def box27129_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram7_run0 0 0 4 6 (-185095565283086) true).map Grid.toRows)
private def box27129_6_gram7_right : Option (Grid 12) := box27129_6_gram7_rightRows.map Grid.ofRows
private theorem box27129_6_gram7_right_eq : splitChild? row27129Orientation.signs box27129_6_gram7_run0 0 0 4 6 (-185095565283086) true = box27129_6_gram7_right := by decide +kernel

private def box27129_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram7_left.bind (run row27129Orientation.signs 2 0x60949064))).map Grid.toRows)
private def box27129_6_gram8_run0 : Option (Grid 12) := box27129_6_gram8_run0Rows.map Grid.ofRows
private theorem box27129_6_gram8_run0_eq : (box27129_6_gram7_left.bind (run row27129Orientation.signs 2 0x60949064)) = box27129_6_gram8_run0 := by decide +kernel

private theorem box27129_6_gram8_run : box27129_6_gram7_left.bind (run row27129Orientation.signs 2 0x60949064) = box27129_6_gram8_run0 :=
  box27129_6_gram8_run0_eq

def box27129_6_gram8 : Tree 12 := .close 2 0x60949064
private theorem box27129_6_gram8_checked : box27129_6_gram8.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27129_6_gram8_run (by decide +kernel)

private def box27129_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram7_right.bind (run row27129Orientation.signs 1 0x9064))).map Grid.toRows)
private def box27129_6_gram9_run0 : Option (Grid 12) := box27129_6_gram9_run0Rows.map Grid.ofRows
private theorem box27129_6_gram9_run0_eq : (box27129_6_gram7_right.bind (run row27129Orientation.signs 1 0x9064)) = box27129_6_gram9_run0 := by decide +kernel

private theorem box27129_6_gram9_run : box27129_6_gram7_right.bind (run row27129Orientation.signs 1 0x9064) = box27129_6_gram9_run0 :=
  box27129_6_gram9_run0_eq

def box27129_6_gram9 : Tree 12 := .close 1 0x9064
private theorem box27129_6_gram9_checked : box27129_6_gram9.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box27129_6_gram9_run (by decide +kernel)

def box27129_6_gram7 : Tree 12 := .split 5 0x90616190906161406120 4 6 (-185095565283086) box27129_6_gram8 box27129_6_gram9
private theorem box27129_6_gram7_checked : box27129_6_gram7.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box27129_6_gram7_run box27129_6_gram7_left_eq box27129_6_gram7_right_eq box27129_6_gram8_checked box27129_6_gram9_checked

def box27129_6_gram5 : Tree 12 := .split 0 0x0 0 6 (89930292986377) box27129_6_gram6 box27129_6_gram7
private theorem box27129_6_gram5_checked : box27129_6_gram5.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27129_6_gram5_run box27129_6_gram5_left_eq box27129_6_gram5_right_eq box27129_6_gram6_checked box27129_6_gram7_checked

private def box27129_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064))).map Grid.toRows)
private def box27129_6_gram10_run0 : Option (Grid 12) := box27129_6_gram10_run0Rows.map Grid.ofRows
private theorem box27129_6_gram10_run0_eq : (box27129_6_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064)) = box27129_6_gram10_run0 := by decide +kernel

private theorem box27129_6_gram10_run : box27129_6_gram4_right.bind (run row27129Orientation.signs 4 0xa09690a4a964a064) = box27129_6_gram10_run0 :=
  box27129_6_gram10_run0_eq

def box27129_6_gram10 : Tree 12 := .close 4 0xa09690a4a964a064
private theorem box27129_6_gram10_checked : box27129_6_gram10.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27129_6_gram10_run (by decide +kernel)

def box27129_6_gram4 : Tree 12 := .split 0 0x0 4 6 (-163817196079128) box27129_6_gram5 box27129_6_gram10
private theorem box27129_6_gram4_checked : box27129_6_gram4.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27129_6_gram4_run box27129_6_gram4_left_eq box27129_6_gram4_right_eq box27129_6_gram5_checked box27129_6_gram10_checked

def box27129_6_gram2 : Tree 12 := .split 1 0x61a4 0 6 (66641564686244) box27129_6_gram3 box27129_6_gram4
private theorem box27129_6_gram2_checked : box27129_6_gram2.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27129_6_gram2_run box27129_6_gram2_left_eq box27129_6_gram2_right_eq box27129_6_gram3_checked box27129_6_gram4_checked

private def box27129_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram1_right.bind (run row27129Orientation.signs 9 0x60546072706276405410549676a470645064))).map Grid.toRows)
private def box27129_6_gram11_run0 : Option (Grid 12) := box27129_6_gram11_run0Rows.map Grid.ofRows
private theorem box27129_6_gram11_run0_eq : (box27129_6_gram1_right.bind (run row27129Orientation.signs 9 0x60546072706276405410549676a470645064)) = box27129_6_gram11_run0 := by decide +kernel

private theorem box27129_6_gram11_run : box27129_6_gram1_right.bind (run row27129Orientation.signs 9 0x60546072706276405410549676a470645064) = box27129_6_gram11_run0 :=
  box27129_6_gram11_run0_eq

def box27129_6_gram11 : Tree 12 := .close 9 0x60546072706276405410549676a470645064
private theorem box27129_6_gram11_checked : box27129_6_gram11.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27129_6_gram11_run (by decide +kernel)

def box27129_6_gram1 : Tree 12 := .split 0 0x0 4 6 (-121260457671213) box27129_6_gram2 box27129_6_gram11
private theorem box27129_6_gram1_checked : box27129_6_gram1.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27129_6_gram1_run box27129_6_gram1_left_eq box27129_6_gram1_right_eq box27129_6_gram2_checked box27129_6_gram11_checked

private def box27129_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram0_right.bind (run row27129Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27129_6_gram12_run0 : Option (Grid 12) := box27129_6_gram12_run0Rows.map Grid.ofRows
private theorem box27129_6_gram12_run0_eq : (box27129_6_gram0_right.bind (run row27129Orientation.signs 1 0x6120)) = box27129_6_gram12_run0 := by decide +kernel

private theorem box27129_6_gram12_run : box27129_6_gram0_right.bind (run row27129Orientation.signs 1 0x6120) = box27129_6_gram12_run0 :=
  box27129_6_gram12_run0_eq

private def box27129_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram12_run0 0 0 4 6 (-121260457671213) false).map Grid.toRows)
private def box27129_6_gram12_left : Option (Grid 12) := box27129_6_gram12_leftRows.map Grid.ofRows
private theorem box27129_6_gram12_left_eq : splitChild? row27129Orientation.signs box27129_6_gram12_run0 0 0 4 6 (-121260457671213) false = box27129_6_gram12_left := by decide +kernel

private def box27129_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram12_run0 0 0 4 6 (-121260457671213) true).map Grid.toRows)
private def box27129_6_gram12_right : Option (Grid 12) := box27129_6_gram12_rightRows.map Grid.ofRows
private theorem box27129_6_gram12_right_eq : splitChild? row27129Orientation.signs box27129_6_gram12_run0 0 0 4 6 (-121260457671213) true = box27129_6_gram12_right := by decide +kernel

private theorem box27129_6_gram13_run : box27129_6_gram12_left.bind (run row27129Orientation.signs 0 0x0) = box27129_6_gram12_left :=
  run_from_zero row27129Orientation.signs 0 box27129_6_gram12_left

private def box27129_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram12_left 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box27129_6_gram13_left : Option (Grid 12) := box27129_6_gram13_leftRows.map Grid.ofRows
private theorem box27129_6_gram13_left_eq : splitChild? row27129Orientation.signs box27129_6_gram12_left 0 0 0 6 (159796477886776) false = box27129_6_gram13_left := by decide +kernel

private def box27129_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram12_left 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box27129_6_gram13_right : Option (Grid 12) := box27129_6_gram13_rightRows.map Grid.ofRows
private theorem box27129_6_gram13_right_eq : splitChild? row27129Orientation.signs box27129_6_gram12_left 0 0 0 6 (159796477886776) true = box27129_6_gram13_right := by decide +kernel

private theorem box27129_6_gram14_run : box27129_6_gram13_left.bind (run row27129Orientation.signs 0 0x0) = box27129_6_gram13_left :=
  run_from_zero row27129Orientation.signs 0 box27129_6_gram13_left

private def box27129_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram13_left 0 0 4 6 (-163817196079128) false).map Grid.toRows)
private def box27129_6_gram14_left : Option (Grid 12) := box27129_6_gram14_leftRows.map Grid.ofRows
private theorem box27129_6_gram14_left_eq : splitChild? row27129Orientation.signs box27129_6_gram13_left 0 0 4 6 (-163817196079128) false = box27129_6_gram14_left := by decide +kernel

private def box27129_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram13_left 0 0 4 6 (-163817196079128) true).map Grid.toRows)
private def box27129_6_gram14_right : Option (Grid 12) := box27129_6_gram14_rightRows.map Grid.ofRows
private theorem box27129_6_gram14_right_eq : splitChild? row27129Orientation.signs box27129_6_gram13_left 0 0 4 6 (-163817196079128) true = box27129_6_gram14_right := by decide +kernel

private def box27129_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram14_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_6_gram15_run0 : Option (Grid 12) := box27129_6_gram15_run0Rows.map Grid.ofRows
private theorem box27129_6_gram15_run0_eq : (box27129_6_gram14_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_6_gram15_run0 := by decide +kernel

private theorem box27129_6_gram15_run : box27129_6_gram14_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_6_gram15_run0 :=
  box27129_6_gram15_run0_eq

private def box27129_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram15_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27129_6_gram15_left : Option (Grid 12) := box27129_6_gram15_leftRows.map Grid.ofRows
private theorem box27129_6_gram15_left_eq : splitChild? row27129Orientation.signs box27129_6_gram15_run0 0 0 0 6 (136507749586643) false = box27129_6_gram15_left := by decide +kernel

private def box27129_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram15_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27129_6_gram15_right : Option (Grid 12) := box27129_6_gram15_rightRows.map Grid.ofRows
private theorem box27129_6_gram15_right_eq : splitChild? row27129Orientation.signs box27129_6_gram15_run0 0 0 0 6 (136507749586643) true = box27129_6_gram15_right := by decide +kernel

private def box27129_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram15_left.bind (run row27129Orientation.signs 22 0x321032402140423042a632a6639442319321a2903210a06221906310a2964296a05392619061506121606140))).map Grid.toRows)
private def box27129_6_gram16_run0 : Option (Grid 12) := box27129_6_gram16_run0Rows.map Grid.ofRows
private theorem box27129_6_gram16_run0_eq : (box27129_6_gram15_left.bind (run row27129Orientation.signs 22 0x321032402140423042a632a6639442319321a2903210a06221906310a2964296a05392619061506121606140)) = box27129_6_gram16_run0 := by decide +kernel

private theorem box27129_6_gram16_run : box27129_6_gram15_left.bind (run row27129Orientation.signs 22 0x321032402140423042a632a6639442319321a2903210a06221906310a2964296a05392619061506121606140) = box27129_6_gram16_run0 :=
  box27129_6_gram16_run0_eq

def box27129_6_gram16 : Tree 12 := .close 22 0x321032402140423042a632a6639442319321a2903210a06221906310a2964296a05392619061506121606140
private theorem box27129_6_gram16_checked : box27129_6_gram16.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box27129_6_gram16_run (by decide +kernel)

private def box27129_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram15_right.bind (run row27129Orientation.signs 22 0x32404230321042a632a66394a29042902190934093104296a053a0629062a291926190615061216061406120))).map Grid.toRows)
private def box27129_6_gram17_run0 : Option (Grid 12) := box27129_6_gram17_run0Rows.map Grid.ofRows
private theorem box27129_6_gram17_run0_eq : (box27129_6_gram15_right.bind (run row27129Orientation.signs 22 0x32404230321042a632a66394a29042902190934093104296a053a0629062a291926190615061216061406120)) = box27129_6_gram17_run0 := by decide +kernel

private theorem box27129_6_gram17_run : box27129_6_gram15_right.bind (run row27129Orientation.signs 22 0x32404230321042a632a66394a29042902190934093104296a053a0629062a291926190615061216061406120) = box27129_6_gram17_run0 :=
  box27129_6_gram17_run0_eq

def box27129_6_gram17 : Tree 12 := .close 22 0x32404230321042a632a66394a29042902190934093104296a053a0629062a291926190615061216061406120
private theorem box27129_6_gram17_checked : box27129_6_gram17.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box27129_6_gram17_run (by decide +kernel)

def box27129_6_gram15 : Tree 12 := .split 1 0xa964 0 6 (136507749586643) box27129_6_gram16 box27129_6_gram17
private theorem box27129_6_gram15_checked : box27129_6_gram15.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box27129_6_gram15_run box27129_6_gram15_left_eq box27129_6_gram15_right_eq box27129_6_gram16_checked box27129_6_gram17_checked

private def box27129_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram14_right.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_6_gram18_run0 : Option (Grid 12) := box27129_6_gram18_run0Rows.map Grid.ofRows
private theorem box27129_6_gram18_run0_eq : (box27129_6_gram14_right.bind (run row27129Orientation.signs 1 0xa964)) = box27129_6_gram18_run0 := by decide +kernel

private theorem box27129_6_gram18_run : box27129_6_gram14_right.bind (run row27129Orientation.signs 1 0xa964) = box27129_6_gram18_run0 :=
  box27129_6_gram18_run0_eq

private def box27129_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram18_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27129_6_gram18_left : Option (Grid 12) := box27129_6_gram18_leftRows.map Grid.ofRows
private theorem box27129_6_gram18_left_eq : splitChild? row27129Orientation.signs box27129_6_gram18_run0 0 0 0 6 (136507749586643) false = box27129_6_gram18_left := by decide +kernel

private def box27129_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram18_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27129_6_gram18_right : Option (Grid 12) := box27129_6_gram18_rightRows.map Grid.ofRows
private theorem box27129_6_gram18_right_eq : splitChild? row27129Orientation.signs box27129_6_gram18_run0 0 0 0 6 (136507749586643) true = box27129_6_gram18_right := by decide +kernel

private def box27129_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram18_left.bind (run row27129Orientation.signs 8 0x60a4a064a05350415460a09650616140))).map Grid.toRows)
private def box27129_6_gram19_run0 : Option (Grid 12) := box27129_6_gram19_run0Rows.map Grid.ofRows
private theorem box27129_6_gram19_run0_eq : (box27129_6_gram18_left.bind (run row27129Orientation.signs 8 0x60a4a064a05350415460a09650616140)) = box27129_6_gram19_run0 := by decide +kernel

private theorem box27129_6_gram19_run : box27129_6_gram18_left.bind (run row27129Orientation.signs 8 0x60a4a064a05350415460a09650616140) = box27129_6_gram19_run0 :=
  box27129_6_gram19_run0_eq

def box27129_6_gram19 : Tree 12 := .close 8 0x60a4a064a05350415460a09650616140
private theorem box27129_6_gram19_checked : box27129_6_gram19.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box27129_6_gram19_run (by decide +kernel)

private def box27129_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram18_right.bind (run row27129Orientation.signs 20 0x321032a621966394a294926142319321619091606310321042969062926190614260216061406120))).map Grid.toRows)
private def box27129_6_gram20_run0 : Option (Grid 12) := box27129_6_gram20_run0Rows.map Grid.ofRows
private theorem box27129_6_gram20_run0_eq : (box27129_6_gram18_right.bind (run row27129Orientation.signs 20 0x321032a621966394a294926142319321619091606310321042969062926190614260216061406120)) = box27129_6_gram20_run0 := by decide +kernel

private theorem box27129_6_gram20_run : box27129_6_gram18_right.bind (run row27129Orientation.signs 20 0x321032a621966394a294926142319321619091606310321042969062926190614260216061406120) = box27129_6_gram20_run0 :=
  box27129_6_gram20_run0_eq

def box27129_6_gram20 : Tree 12 := .close 20 0x321032a621966394a294926142319321619091606310321042969062926190614260216061406120
private theorem box27129_6_gram20_checked : box27129_6_gram20.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box27129_6_gram20_run (by decide +kernel)

def box27129_6_gram18 : Tree 12 := .split 1 0xa964 0 6 (136507749586643) box27129_6_gram19 box27129_6_gram20
private theorem box27129_6_gram18_checked : box27129_6_gram18.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box27129_6_gram18_run box27129_6_gram18_left_eq box27129_6_gram18_right_eq box27129_6_gram19_checked box27129_6_gram20_checked

def box27129_6_gram14 : Tree 12 := .split 0 0x0 4 6 (-163817196079128) box27129_6_gram15 box27129_6_gram18
private theorem box27129_6_gram14_checked : box27129_6_gram14.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box27129_6_gram14_run box27129_6_gram14_left_eq box27129_6_gram14_right_eq box27129_6_gram15_checked box27129_6_gram18_checked

private def box27129_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram13_right.bind (run row27129Orientation.signs 10 0x9162216061202196926121606195956161406120))).map Grid.toRows)
private def box27129_6_gram21_run0 : Option (Grid 12) := box27129_6_gram21_run0Rows.map Grid.ofRows
private theorem box27129_6_gram21_run0_eq : (box27129_6_gram13_right.bind (run row27129Orientation.signs 10 0x9162216061202196926121606195956161406120)) = box27129_6_gram21_run0 := by decide +kernel

private theorem box27129_6_gram21_run : box27129_6_gram13_right.bind (run row27129Orientation.signs 10 0x9162216061202196926121606195956161406120) = box27129_6_gram21_run0 :=
  box27129_6_gram21_run0_eq

def box27129_6_gram21 : Tree 12 := .close 10 0x9162216061202196926121606195956161406120
private theorem box27129_6_gram21_checked : box27129_6_gram21.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box27129_6_gram21_run (by decide +kernel)

def box27129_6_gram13 : Tree 12 := .split 0 0x0 0 6 (159796477886776) box27129_6_gram14 box27129_6_gram21
private theorem box27129_6_gram13_checked : box27129_6_gram13.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box27129_6_gram13_run box27129_6_gram13_left_eq box27129_6_gram13_right_eq box27129_6_gram14_checked box27129_6_gram21_checked

private def box27129_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram12_right.bind (run row27129Orientation.signs 6 0x619595a3706297a676a4a964))).map Grid.toRows)
private def box27129_6_gram22_run0 : Option (Grid 12) := box27129_6_gram22_run0Rows.map Grid.ofRows
private theorem box27129_6_gram22_run0_eq : (box27129_6_gram12_right.bind (run row27129Orientation.signs 6 0x619595a3706297a676a4a964)) = box27129_6_gram22_run0 := by decide +kernel

private theorem box27129_6_gram22_run : box27129_6_gram12_right.bind (run row27129Orientation.signs 6 0x619595a3706297a676a4a964) = box27129_6_gram22_run0 :=
  box27129_6_gram22_run0_eq

private def box27129_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram22_run0 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box27129_6_gram22_left : Option (Grid 12) := box27129_6_gram22_leftRows.map Grid.ofRows
private theorem box27129_6_gram22_left_eq : splitChild? row27129Orientation.signs box27129_6_gram22_run0 0 0 0 6 (159796477886776) false = box27129_6_gram22_left := by decide +kernel

private def box27129_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_6_gram22_run0 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box27129_6_gram22_right : Option (Grid 12) := box27129_6_gram22_rightRows.map Grid.ofRows
private theorem box27129_6_gram22_right_eq : splitChild? row27129Orientation.signs box27129_6_gram22_run0 0 0 0 6 (159796477886776) true = box27129_6_gram22_right := by decide +kernel

private def box27129_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram22_left.bind (run row27129Orientation.signs 10 0x762060a770a6a096907460749764607270627640))).map Grid.toRows)
private def box27129_6_gram23_run0 : Option (Grid 12) := box27129_6_gram23_run0Rows.map Grid.ofRows
private theorem box27129_6_gram23_run0_eq : (box27129_6_gram22_left.bind (run row27129Orientation.signs 10 0x762060a770a6a096907460749764607270627640)) = box27129_6_gram23_run0 := by decide +kernel

private theorem box27129_6_gram23_run : box27129_6_gram22_left.bind (run row27129Orientation.signs 10 0x762060a770a6a096907460749764607270627640) = box27129_6_gram23_run0 :=
  box27129_6_gram23_run0_eq

def box27129_6_gram23 : Tree 12 := .close 10 0x762060a770a6a096907460749764607270627640
private theorem box27129_6_gram23_checked : box27129_6_gram23.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box27129_6_gram23_run (by decide +kernel)

private def box27129_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_6_gram22_right.bind (run row27129Orientation.signs 14 0x31423241423121604230612032104296219692612160619595616120))).map Grid.toRows)
private def box27129_6_gram24_run0 : Option (Grid 12) := box27129_6_gram24_run0Rows.map Grid.ofRows
private theorem box27129_6_gram24_run0_eq : (box27129_6_gram22_right.bind (run row27129Orientation.signs 14 0x31423241423121604230612032104296219692612160619595616120)) = box27129_6_gram24_run0 := by decide +kernel

private theorem box27129_6_gram24_run : box27129_6_gram22_right.bind (run row27129Orientation.signs 14 0x31423241423121604230612032104296219692612160619595616120) = box27129_6_gram24_run0 :=
  box27129_6_gram24_run0_eq

def box27129_6_gram24 : Tree 12 := .close 14 0x31423241423121604230612032104296219692612160619595616120
private theorem box27129_6_gram24_checked : box27129_6_gram24.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box27129_6_gram24_run (by decide +kernel)

def box27129_6_gram22 : Tree 12 := .split 6 0x619595a3706297a676a4a964 0 6 (159796477886776) box27129_6_gram23 box27129_6_gram24
private theorem box27129_6_gram22_checked : box27129_6_gram22.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box27129_6_gram22_run box27129_6_gram22_left_eq box27129_6_gram22_right_eq box27129_6_gram23_checked box27129_6_gram24_checked

def box27129_6_gram12 : Tree 12 := .split 1 0x6120 4 6 (-121260457671213) box27129_6_gram13 box27129_6_gram22
private theorem box27129_6_gram12_checked : box27129_6_gram12.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27129_6_gram12_run box27129_6_gram12_left_eq box27129_6_gram12_right_eq box27129_6_gram13_checked box27129_6_gram22_checked

def box27129_6_gram0 : Tree 12 := .split 5 0x54a350a3a153a0439041 0 6 (113219021286510) box27129_6_gram1 box27129_6_gram12
private theorem box27129_6_gram0_checked : box27129_6_gram0.checkToFrom row27129Orientation.signs (fun _ => false) box27129_6_start = true :=
  Tree.checkToFrom_split_eq box27129_6_gram0_run box27129_6_gram0_left_eq box27129_6_gram0_right_eq box27129_6_gram1_checked box27129_6_gram12_checked

def box27129_6 : CoherenceTree 12 := .box box27129_6_gram0

theorem box27129_6_checked : box27129_6.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27129Pattern) (s := row27129Orientation.signs) (cuts := row27129Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27129_6_gram0)
    box27129_6_start_eq box27129_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
