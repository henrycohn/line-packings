module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11135_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11135_1_start : Option (Grid 12) := box11135_1_startRows.map Grid.ofRows
private theorem box11135_1_start_eq : (some (angleStart row11135Pattern row11135Cuts (204157319045446, 204526754952379))) = box11135_1_start := by decide +kernel

private def box11135_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_start.bind (run row11135Orientation.signs 4 0x3210b26565b22140))).map Grid.toRows)
private def box11135_1_gram0_run0 : Option (Grid 12) := box11135_1_gram0_run0Rows.map Grid.ofRows
private theorem box11135_1_gram0_run0_eq : (box11135_1_start.bind (run row11135Orientation.signs 4 0x3210b26565b22140)) = box11135_1_gram0_run0 := by decide +kernel

private theorem box11135_1_gram0_run : box11135_1_start.bind (run row11135Orientation.signs 4 0x3210b26565b22140) = box11135_1_gram0_run0 :=
  box11135_1_gram0_run0_eq

private def box11135_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram0_run0 0 0 3 6 (112005162850217) false).map Grid.toRows)
private def box11135_1_gram0_left : Option (Grid 12) := box11135_1_gram0_leftRows.map Grid.ofRows
private theorem box11135_1_gram0_left_eq : splitChild? row11135Orientation.signs box11135_1_gram0_run0 0 0 3 6 (112005162850217) false = box11135_1_gram0_left := by decide +kernel

private def box11135_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram0_run0 0 0 3 6 (112005162850217) true).map Grid.toRows)
private def box11135_1_gram0_right : Option (Grid 12) := box11135_1_gram0_rightRows.map Grid.ofRows
private theorem box11135_1_gram0_right_eq : splitChild? row11135Orientation.signs box11135_1_gram0_run0 0 0 3 6 (112005162850217) true = box11135_1_gram0_right := by decide +kernel

private theorem box11135_1_gram1_run : box11135_1_gram0_left.bind (run row11135Orientation.signs 0 0x0) = box11135_1_gram0_left :=
  run_from_zero row11135Orientation.signs 0 box11135_1_gram0_left

private def box11135_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram0_left 0 0 3 4 (99146760894470) false).map Grid.toRows)
private def box11135_1_gram1_left : Option (Grid 12) := box11135_1_gram1_leftRows.map Grid.ofRows
private theorem box11135_1_gram1_left_eq : splitChild? row11135Orientation.signs box11135_1_gram0_left 0 0 3 4 (99146760894470) false = box11135_1_gram1_left := by decide +kernel

private def box11135_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram0_left 0 0 3 4 (99146760894470) true).map Grid.toRows)
private def box11135_1_gram1_right : Option (Grid 12) := box11135_1_gram1_rightRows.map Grid.ofRows
private theorem box11135_1_gram1_right_eq : splitChild? row11135Orientation.signs box11135_1_gram0_left 0 0 3 4 (99146760894470) true = box11135_1_gram1_right := by decide +kernel

private theorem box11135_1_gram2_run : box11135_1_gram1_left.bind (run row11135Orientation.signs 0 0x0) = box11135_1_gram1_left :=
  run_from_zero row11135Orientation.signs 0 box11135_1_gram1_left

private def box11135_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram1_left 0 0 3 6 (65744366799136) false).map Grid.toRows)
private def box11135_1_gram2_left : Option (Grid 12) := box11135_1_gram2_leftRows.map Grid.ofRows
private theorem box11135_1_gram2_left_eq : splitChild? row11135Orientation.signs box11135_1_gram1_left 0 0 3 6 (65744366799136) false = box11135_1_gram2_left := by decide +kernel

private def box11135_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram1_left 0 0 3 6 (65744366799136) true).map Grid.toRows)
private def box11135_1_gram2_right : Option (Grid 12) := box11135_1_gram2_rightRows.map Grid.ofRows
private theorem box11135_1_gram2_right_eq : splitChild? row11135Orientation.signs box11135_1_gram1_left 0 0 3 6 (65744366799136) true = box11135_1_gram2_right := by decide +kernel

private def box11135_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram2_left.bind (run row11135Orientation.signs 5 0xb398b9a7b3769364ba63))).map Grid.toRows)
private def box11135_1_gram3_run0 : Option (Grid 12) := box11135_1_gram3_run0Rows.map Grid.ofRows
private theorem box11135_1_gram3_run0_eq : (box11135_1_gram2_left.bind (run row11135Orientation.signs 5 0xb398b9a7b3769364ba63)) = box11135_1_gram3_run0 := by decide +kernel

private theorem box11135_1_gram3_run : box11135_1_gram2_left.bind (run row11135Orientation.signs 5 0xb398b9a7b3769364ba63) = box11135_1_gram3_run0 :=
  box11135_1_gram3_run0_eq

def box11135_1_gram3 : Tree 12 := .close 5 0xb398b9a7b3769364ba63
private theorem box11135_1_gram3_checked : box11135_1_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_1_gram3_run (by decide +kernel)

private def box11135_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram2_right.bind (run row11135Orientation.signs 8 0x849686b993b8b9a7b496b376ba637263))).map Grid.toRows)
private def box11135_1_gram4_run0 : Option (Grid 12) := box11135_1_gram4_run0Rows.map Grid.ofRows
private theorem box11135_1_gram4_run0_eq : (box11135_1_gram2_right.bind (run row11135Orientation.signs 8 0x849686b993b8b9a7b496b376ba637263)) = box11135_1_gram4_run0 := by decide +kernel

private theorem box11135_1_gram4_run : box11135_1_gram2_right.bind (run row11135Orientation.signs 8 0x849686b993b8b9a7b496b376ba637263) = box11135_1_gram4_run0 :=
  box11135_1_gram4_run0_eq

private def box11135_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram4_run0 0 0 3 4 (56913747562055) false).map Grid.toRows)
private def box11135_1_gram4_left : Option (Grid 12) := box11135_1_gram4_leftRows.map Grid.ofRows
private theorem box11135_1_gram4_left_eq : splitChild? row11135Orientation.signs box11135_1_gram4_run0 0 0 3 4 (56913747562055) false = box11135_1_gram4_left := by decide +kernel

private def box11135_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram4_run0 0 0 3 4 (56913747562055) true).map Grid.toRows)
private def box11135_1_gram4_right : Option (Grid 12) := box11135_1_gram4_rightRows.map Grid.ofRows
private theorem box11135_1_gram4_right_eq : splitChild? row11135Orientation.signs box11135_1_gram4_run0 0 0 3 4 (56913747562055) true = box11135_1_gram4_right := by decide +kernel

private def box11135_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram4_left.bind (run row11135Orientation.signs 7 0x946393b8b9a7b3a69364ba63a643))).map Grid.toRows)
private def box11135_1_gram5_run0 : Option (Grid 12) := box11135_1_gram5_run0Rows.map Grid.ofRows
private theorem box11135_1_gram5_run0_eq : (box11135_1_gram4_left.bind (run row11135Orientation.signs 7 0x946393b8b9a7b3a69364ba63a643)) = box11135_1_gram5_run0 := by decide +kernel

private theorem box11135_1_gram5_run : box11135_1_gram4_left.bind (run row11135Orientation.signs 7 0x946393b8b9a7b3a69364ba63a643) = box11135_1_gram5_run0 :=
  box11135_1_gram5_run0_eq

def box11135_1_gram5 : Tree 12 := .close 7 0x946393b8b9a7b3a69364ba63a643
private theorem box11135_1_gram5_checked : box11135_1_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box11135_1_gram5_run (by decide +kernel)

private def box11135_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram4_right.bind (run row11135Orientation.signs 32 0xb098b9a7b07380439062b342b0427042ba32b4328490b398b9a7b4a7b2659264ba63426365b29362b06290626342a632743260327261324074309264a273b26372634263a2439243214370327261324021404031))).map Grid.toRows)
private def box11135_1_gram6_run0 : Option (Grid 12) := box11135_1_gram6_run0Rows.map Grid.ofRows
private theorem box11135_1_gram6_run0_eq : (box11135_1_gram4_right.bind (run row11135Orientation.signs 32 0xb098b9a7b07380439062b342b0427042ba32b4328490b398b9a7b4a7b2659264ba63426365b29362b06290626342a632743260327261324074309264a273b26372634263a2439243214370327261324021404031)) = box11135_1_gram6_run0 := by decide +kernel

private def box11135_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram6_run0.bind (run row11135Orientation.signs 10 0xb098b9a7b07380439062b342b0427042ba32b432))).map Grid.toRows)
private def box11135_1_gram6_run32 : Option (Grid 12) := box11135_1_gram6_run32Rows.map Grid.ofRows
private theorem box11135_1_gram6_run32_eq : (box11135_1_gram6_run0.bind (run row11135Orientation.signs 10 0xb098b9a7b07380439062b342b0427042ba32b432)) = box11135_1_gram6_run32 := by decide +kernel

private theorem box11135_1_gram6_run : box11135_1_gram4_right.bind (run row11135Orientation.signs 42 0xb098b9a7b07380439062b342b0427042ba32b4328490b398b9a7b4a7b2659264ba63426365b29362b06290626342a632743260327261324074309264a273b26372634263a2439243214370327261324021404031) = box11135_1_gram6_run32 :=
  run_from_eq row11135Orientation.signs 32 10 0xb098b9a7b07380439062b342b0427042ba32b4328490b398b9a7b4a7b2659264ba63426365b29362b06290626342a632743260327261324074309264a273b26372634263a2439243214370327261324021404031 box11135_1_gram6_run0_eq (box11135_1_gram6_run32_eq)

def box11135_1_gram6 : Tree 12 := .close 42 0xb098b9a7b07380439062b342b0427042ba32b4328490b398b9a7b4a7b2659264ba63426365b29362b06290626342a632743260327261324074309264a273b26372634263a2439243214370327261324021404031
private theorem box11135_1_gram6_checked : box11135_1_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box11135_1_gram6_run (by decide +kernel)

def box11135_1_gram4 : Tree 12 := .split 8 0x849686b993b8b9a7b496b376ba637263 3 4 (56913747562055) box11135_1_gram5 box11135_1_gram6
private theorem box11135_1_gram4_checked : box11135_1_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_1_gram4_run box11135_1_gram4_left_eq box11135_1_gram4_right_eq box11135_1_gram5_checked box11135_1_gram6_checked

def box11135_1_gram2 : Tree 12 := .split 0 0x0 3 6 (65744366799136) box11135_1_gram3 box11135_1_gram4
private theorem box11135_1_gram2_checked : box11135_1_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_1_gram2_run box11135_1_gram2_left_eq box11135_1_gram2_right_eq box11135_1_gram3_checked box11135_1_gram4_checked

private def box11135_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_1_gram7_run0 : Option (Grid 12) := box11135_1_gram7_run0Rows.map Grid.ofRows
private theorem box11135_1_gram7_run0_eq : (box11135_1_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_1_gram7_run0 := by decide +kernel

private theorem box11135_1_gram7_run : box11135_1_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_1_gram7_run0 :=
  box11135_1_gram7_run0_eq

def box11135_1_gram7 : Tree 12 := .close 1 0x3041
private theorem box11135_1_gram7_checked : box11135_1_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_1_gram7_run (by decide +kernel)

def box11135_1_gram1 : Tree 12 := .split 0 0x0 3 4 (99146760894470) box11135_1_gram2 box11135_1_gram7
private theorem box11135_1_gram1_checked : box11135_1_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_1_gram1_run box11135_1_gram1_left_eq box11135_1_gram1_right_eq box11135_1_gram2_checked box11135_1_gram7_checked

private def box11135_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram0_right.bind (run row11135Orientation.signs 2 0xb3864362))).map Grid.toRows)
private def box11135_1_gram8_run0 : Option (Grid 12) := box11135_1_gram8_run0Rows.map Grid.ofRows
private theorem box11135_1_gram8_run0_eq : (box11135_1_gram0_right.bind (run row11135Orientation.signs 2 0xb3864362)) = box11135_1_gram8_run0 := by decide +kernel

private theorem box11135_1_gram8_run : box11135_1_gram0_right.bind (run row11135Orientation.signs 2 0xb3864362) = box11135_1_gram8_run0 :=
  box11135_1_gram8_run0_eq

private def box11135_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram8_run0 0 0 3 4 (71615362307258) false).map Grid.toRows)
private def box11135_1_gram8_left : Option (Grid 12) := box11135_1_gram8_leftRows.map Grid.ofRows
private theorem box11135_1_gram8_left_eq : splitChild? row11135Orientation.signs box11135_1_gram8_run0 0 0 3 4 (71615362307258) false = box11135_1_gram8_left := by decide +kernel

private def box11135_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram8_run0 0 0 3 4 (71615362307258) true).map Grid.toRows)
private def box11135_1_gram8_right : Option (Grid 12) := box11135_1_gram8_rightRows.map Grid.ofRows
private theorem box11135_1_gram8_right_eq : splitChild? row11135Orientation.signs box11135_1_gram8_run0 0 0 3 4 (71615362307258) true = box11135_1_gram8_right := by decide +kernel

private def box11135_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram8_left.bind (run row11135Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11135_1_gram9_run0 : Option (Grid 12) := box11135_1_gram9_run0Rows.map Grid.ofRows
private theorem box11135_1_gram9_run0_eq : (box11135_1_gram8_left.bind (run row11135Orientation.signs 2 0x32404031)) = box11135_1_gram9_run0 := by decide +kernel

private theorem box11135_1_gram9_run : box11135_1_gram8_left.bind (run row11135Orientation.signs 2 0x32404031) = box11135_1_gram9_run0 :=
  box11135_1_gram9_run0_eq

private def box11135_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram9_run0 0 0 3 6 (146938270318966) false).map Grid.toRows)
private def box11135_1_gram9_left : Option (Grid 12) := box11135_1_gram9_leftRows.map Grid.ofRows
private theorem box11135_1_gram9_left_eq : splitChild? row11135Orientation.signs box11135_1_gram9_run0 0 0 3 6 (146938270318966) false = box11135_1_gram9_left := by decide +kernel

private def box11135_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram9_run0 0 0 3 6 (146938270318966) true).map Grid.toRows)
private def box11135_1_gram9_right : Option (Grid 12) := box11135_1_gram9_rightRows.map Grid.ofRows
private theorem box11135_1_gram9_right_eq : splitChild? row11135Orientation.signs box11135_1_gram9_run0 0 0 3 6 (146938270318966) true = box11135_1_gram9_right := by decide +kernel

private theorem box11135_1_gram10_run : box11135_1_gram9_left.bind (run row11135Orientation.signs 0 0x0) = box11135_1_gram9_left :=
  run_from_zero row11135Orientation.signs 0 box11135_1_gram9_left

private def box11135_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram9_left 0 0 3 4 (43148048268449) false).map Grid.toRows)
private def box11135_1_gram10_left : Option (Grid 12) := box11135_1_gram10_leftRows.map Grid.ofRows
private theorem box11135_1_gram10_left_eq : splitChild? row11135Orientation.signs box11135_1_gram9_left 0 0 3 4 (43148048268449) false = box11135_1_gram10_left := by decide +kernel

private def box11135_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram9_left 0 0 3 4 (43148048268449) true).map Grid.toRows)
private def box11135_1_gram10_right : Option (Grid 12) := box11135_1_gram10_rightRows.map Grid.ofRows
private theorem box11135_1_gram10_right_eq : splitChild? row11135Orientation.signs box11135_1_gram9_left 0 0 3 4 (43148048268449) true = box11135_1_gram10_right := by decide +kernel

private def box11135_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram10_left.bind (run row11135Orientation.signs 5 0x74327263a24332404031))).map Grid.toRows)
private def box11135_1_gram11_run0 : Option (Grid 12) := box11135_1_gram11_run0Rows.map Grid.ofRows
private theorem box11135_1_gram11_run0_eq : (box11135_1_gram10_left.bind (run row11135Orientation.signs 5 0x74327263a24332404031)) = box11135_1_gram11_run0 := by decide +kernel

private theorem box11135_1_gram11_run : box11135_1_gram10_left.bind (run row11135Orientation.signs 5 0x74327263a24332404031) = box11135_1_gram11_run0 :=
  box11135_1_gram11_run0_eq

private def box11135_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram11_run0 0 0 3 6 (129471716584591) false).map Grid.toRows)
private def box11135_1_gram11_left : Option (Grid 12) := box11135_1_gram11_leftRows.map Grid.ofRows
private theorem box11135_1_gram11_left_eq : splitChild? row11135Orientation.signs box11135_1_gram11_run0 0 0 3 6 (129471716584591) false = box11135_1_gram11_left := by decide +kernel

private def box11135_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram11_run0 0 0 3 6 (129471716584591) true).map Grid.toRows)
private def box11135_1_gram11_right : Option (Grid 12) := box11135_1_gram11_rightRows.map Grid.ofRows
private theorem box11135_1_gram11_right_eq : splitChild? row11135Orientation.signs box11135_1_gram11_run0 0 0 3 6 (129471716584591) true = box11135_1_gram11_right := by decide +kernel

private def box11135_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram11_left.bind (run row11135Orientation.signs 9 0xb342b398b9a7b4a7b2a59364ba637463a643))).map Grid.toRows)
private def box11135_1_gram12_run0 : Option (Grid 12) := box11135_1_gram12_run0Rows.map Grid.ofRows
private theorem box11135_1_gram12_run0_eq : (box11135_1_gram11_left.bind (run row11135Orientation.signs 9 0xb342b398b9a7b4a7b2a59364ba637463a643)) = box11135_1_gram12_run0 := by decide +kernel

private theorem box11135_1_gram12_run : box11135_1_gram11_left.bind (run row11135Orientation.signs 9 0xb342b398b9a7b4a7b2a59364ba637463a643) = box11135_1_gram12_run0 :=
  box11135_1_gram12_run0_eq

def box11135_1_gram12 : Tree 12 := .close 9 0xb342b398b9a7b4a7b2a59364ba637463a643
private theorem box11135_1_gram12_checked : box11135_1_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box11135_1_gram12_run (by decide +kernel)

private def box11135_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram11_right.bind (run row11135Orientation.signs 19 0x72633210b4a7b26565b2ba72b261742121303210b18372638163213032102130b38693643264))).map Grid.toRows)
private def box11135_1_gram13_run0 : Option (Grid 12) := box11135_1_gram13_run0Rows.map Grid.ofRows
private theorem box11135_1_gram13_run0_eq : (box11135_1_gram11_right.bind (run row11135Orientation.signs 19 0x72633210b4a7b26565b2ba72b261742121303210b18372638163213032102130b38693643264)) = box11135_1_gram13_run0 := by decide +kernel

private theorem box11135_1_gram13_run : box11135_1_gram11_right.bind (run row11135Orientation.signs 19 0x72633210b4a7b26565b2ba72b261742121303210b18372638163213032102130b38693643264) = box11135_1_gram13_run0 :=
  box11135_1_gram13_run0_eq

private def box11135_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram13_run0 0 0 3 4 (28914391249044) false).map Grid.toRows)
private def box11135_1_gram13_left : Option (Grid 12) := box11135_1_gram13_leftRows.map Grid.ofRows
private theorem box11135_1_gram13_left_eq : splitChild? row11135Orientation.signs box11135_1_gram13_run0 0 0 3 4 (28914391249044) false = box11135_1_gram13_left := by decide +kernel

private def box11135_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_1_gram13_run0 0 0 3 4 (28914391249044) true).map Grid.toRows)
private def box11135_1_gram13_right : Option (Grid 12) := box11135_1_gram13_rightRows.map Grid.ofRows
private theorem box11135_1_gram13_right_eq : splitChild? row11135Orientation.signs box11135_1_gram13_run0 0 0 3 4 (28914391249044) true = box11135_1_gram13_right := by decide +kernel

private def box11135_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram13_left.bind (run row11135Orientation.signs 19 0xb172b162b1327132b26132402130b398b9a7b2a593643264b183ba63a943a643a243b3424031))).map Grid.toRows)
private def box11135_1_gram14_run0 : Option (Grid 12) := box11135_1_gram14_run0Rows.map Grid.ofRows
private theorem box11135_1_gram14_run0_eq : (box11135_1_gram13_left.bind (run row11135Orientation.signs 19 0xb172b162b1327132b26132402130b398b9a7b2a593643264b183ba63a943a643a243b3424031)) = box11135_1_gram14_run0 := by decide +kernel

private theorem box11135_1_gram14_run : box11135_1_gram13_left.bind (run row11135Orientation.signs 19 0xb172b162b1327132b26132402130b398b9a7b2a593643264b183ba63a943a643a243b3424031) = box11135_1_gram14_run0 :=
  box11135_1_gram14_run0_eq

def box11135_1_gram14 : Tree 12 := .close 19 0xb172b162b1327132b26132402130b398b9a7b2a593643264b183ba63a943a643a243b3424031
private theorem box11135_1_gram14_checked : box11135_1_gram14.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box11135_1_gram14_run (by decide +kernel)

private def box11135_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram13_right.bind (run row11135Orientation.signs 1 0x3241))).map Grid.toRows)
private def box11135_1_gram15_run0 : Option (Grid 12) := box11135_1_gram15_run0Rows.map Grid.ofRows
private theorem box11135_1_gram15_run0_eq : (box11135_1_gram13_right.bind (run row11135Orientation.signs 1 0x3241)) = box11135_1_gram15_run0 := by decide +kernel

private theorem box11135_1_gram15_run : box11135_1_gram13_right.bind (run row11135Orientation.signs 1 0x3241) = box11135_1_gram15_run0 :=
  box11135_1_gram15_run0_eq

def box11135_1_gram15 : Tree 12 := .close 1 0x3241
private theorem box11135_1_gram15_checked : box11135_1_gram15.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box11135_1_gram15_run (by decide +kernel)

def box11135_1_gram13 : Tree 12 := .split 19 0x72633210b4a7b26565b2ba72b261742121303210b18372638163213032102130b38693643264 3 4 (28914391249044) box11135_1_gram14 box11135_1_gram15
private theorem box11135_1_gram13_checked : box11135_1_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box11135_1_gram13_run box11135_1_gram13_left_eq box11135_1_gram13_right_eq box11135_1_gram14_checked box11135_1_gram15_checked

def box11135_1_gram11 : Tree 12 := .split 5 0x74327263a24332404031 3 6 (129471716584591) box11135_1_gram12 box11135_1_gram13
private theorem box11135_1_gram11_checked : box11135_1_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box11135_1_gram11_run box11135_1_gram11_left_eq box11135_1_gram11_right_eq box11135_1_gram12_checked box11135_1_gram13_checked

private def box11135_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_1_gram16_run0 : Option (Grid 12) := box11135_1_gram16_run0Rows.map Grid.ofRows
private theorem box11135_1_gram16_run0_eq : (box11135_1_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_1_gram16_run0 := by decide +kernel

private theorem box11135_1_gram16_run : box11135_1_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_1_gram16_run0 :=
  box11135_1_gram16_run0_eq

def box11135_1_gram16 : Tree 12 := .close 3 0x432032644031
private theorem box11135_1_gram16_checked : box11135_1_gram16.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box11135_1_gram16_run (by decide +kernel)

def box11135_1_gram10 : Tree 12 := .split 0 0x0 3 4 (43148048268449) box11135_1_gram11 box11135_1_gram16
private theorem box11135_1_gram10_checked : box11135_1_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box11135_1_gram10_run box11135_1_gram10_left_eq box11135_1_gram10_right_eq box11135_1_gram11_checked box11135_1_gram16_checked

private def box11135_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram9_right.bind (run row11135Orientation.signs 32 0xba83a843a8b24362ba52a852b26132418231849042302130321085b6b186a2b58694a8643264ba93a943a243904365b243629062a8326032b26192418241324140314321423021308496b986b386b186639493643264b1836083846391638163a643436232618631))).map Grid.toRows)
private def box11135_1_gram17_run0 : Option (Grid 12) := box11135_1_gram17_run0Rows.map Grid.ofRows
private theorem box11135_1_gram17_run0_eq : (box11135_1_gram9_right.bind (run row11135Orientation.signs 32 0xba83a843a8b24362ba52a852b26132418231849042302130321085b6b186a2b58694a8643264ba93a943a243904365b243629062a8326032b26192418241324140314321423021308496b986b386b186639493643264b1836083846391638163a643436232618631)) = box11135_1_gram17_run0 := by decide +kernel

private def box11135_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram17_run0.bind (run row11135Orientation.signs 20 0xba83a843a8b24362ba52a852b26132418231849042302130321085b6b186a2b58694a8643264ba93))).map Grid.toRows)
private def box11135_1_gram17_run32 : Option (Grid 12) := box11135_1_gram17_run32Rows.map Grid.ofRows
private theorem box11135_1_gram17_run32_eq : (box11135_1_gram17_run0.bind (run row11135Orientation.signs 20 0xba83a843a8b24362ba52a852b26132418231849042302130321085b6b186a2b58694a8643264ba93)) = box11135_1_gram17_run32 := by decide +kernel

private theorem box11135_1_gram17_run : box11135_1_gram9_right.bind (run row11135Orientation.signs 52 0xba83a843a8b24362ba52a852b26132418231849042302130321085b6b186a2b58694a8643264ba93a943a243904365b243629062a8326032b26192418241324140314321423021308496b986b386b186639493643264b1836083846391638163a643436232618631) = box11135_1_gram17_run32 :=
  run_from_eq row11135Orientation.signs 32 20 0xba83a843a8b24362ba52a852b26132418231849042302130321085b6b186a2b58694a8643264ba93a943a243904365b243629062a8326032b26192418241324140314321423021308496b986b386b186639493643264b1836083846391638163a643436232618631 box11135_1_gram17_run0_eq (box11135_1_gram17_run32_eq)

def box11135_1_gram17 : Tree 12 := .close 52 0xba83a843a8b24362ba52a852b26132418231849042302130321085b6b186a2b58694a8643264ba93a943a243904365b243629062a8326032b26192418241324140314321423021308496b986b386b186639493643264b1836083846391638163a643436232618631
private theorem box11135_1_gram17_checked : box11135_1_gram17.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box11135_1_gram17_run (by decide +kernel)

def box11135_1_gram9 : Tree 12 := .split 2 0x32404031 3 6 (146938270318966) box11135_1_gram10 box11135_1_gram17
private theorem box11135_1_gram9_checked : box11135_1_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box11135_1_gram9_run box11135_1_gram9_left_eq box11135_1_gram9_right_eq box11135_1_gram10_checked box11135_1_gram17_checked

private def box11135_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_1_gram8_right.bind (run row11135Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11135_1_gram18_run0 : Option (Grid 12) := box11135_1_gram18_run0Rows.map Grid.ofRows
private theorem box11135_1_gram18_run0_eq : (box11135_1_gram8_right.bind (run row11135Orientation.signs 2 0x31203264)) = box11135_1_gram18_run0 := by decide +kernel

private theorem box11135_1_gram18_run : box11135_1_gram8_right.bind (run row11135Orientation.signs 2 0x31203264) = box11135_1_gram18_run0 :=
  box11135_1_gram18_run0_eq

def box11135_1_gram18 : Tree 12 := .close 2 0x31203264
private theorem box11135_1_gram18_checked : box11135_1_gram18.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box11135_1_gram18_run (by decide +kernel)

def box11135_1_gram8 : Tree 12 := .split 2 0xb3864362 3 4 (71615362307258) box11135_1_gram9 box11135_1_gram18
private theorem box11135_1_gram8_checked : box11135_1_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11135_1_gram8_run box11135_1_gram8_left_eq box11135_1_gram8_right_eq box11135_1_gram9_checked box11135_1_gram18_checked

def box11135_1_gram0 : Tree 12 := .split 4 0x3210b26565b22140 3 6 (112005162850217) box11135_1_gram1 box11135_1_gram8
private theorem box11135_1_gram0_checked : box11135_1_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_1_start = true :=
  Tree.checkToFrom_split_eq box11135_1_gram0_run box11135_1_gram0_left_eq box11135_1_gram0_right_eq box11135_1_gram1_checked box11135_1_gram8_checked

def box11135_1 : CoherenceTree 12 := .box box11135_1_gram0

theorem box11135_1_checked : box11135_1.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11135_1_gram0)
    box11135_1_start_eq box11135_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
