module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11135_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11135_3_start : Option (Grid 12) := box11135_3_startRows.map Grid.ofRows
private theorem box11135_3_start_eq : (some (angleStart row11135Pattern row11135Cuts (204896190859312, 205265626766245))) = box11135_3_start := by decide +kernel

private def box11135_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_start.bind (run row11135Orientation.signs 3 0x3210b2652140))).map Grid.toRows)
private def box11135_3_gram0_run0 : Option (Grid 12) := box11135_3_gram0_run0Rows.map Grid.ofRows
private theorem box11135_3_gram0_run0_eq : (box11135_3_start.bind (run row11135Orientation.signs 3 0x3210b2652140)) = box11135_3_gram0_run0 := by decide +kernel

private theorem box11135_3_gram0_run : box11135_3_start.bind (run row11135Orientation.signs 3 0x3210b2652140) = box11135_3_gram0_run0 :=
  box11135_3_gram0_run0_eq

private def box11135_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram0_run0 0 0 3 6 (113378073571005) false).map Grid.toRows)
private def box11135_3_gram0_left : Option (Grid 12) := box11135_3_gram0_leftRows.map Grid.ofRows
private theorem box11135_3_gram0_left_eq : splitChild? row11135Orientation.signs box11135_3_gram0_run0 0 0 3 6 (113378073571005) false = box11135_3_gram0_left := by decide +kernel

private def box11135_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram0_run0 0 0 3 6 (113378073571005) true).map Grid.toRows)
private def box11135_3_gram0_right : Option (Grid 12) := box11135_3_gram0_rightRows.map Grid.ofRows
private theorem box11135_3_gram0_right_eq : splitChild? row11135Orientation.signs box11135_3_gram0_run0 0 0 3 6 (113378073571005) true = box11135_3_gram0_right := by decide +kernel

private theorem box11135_3_gram1_run : box11135_3_gram0_left.bind (run row11135Orientation.signs 0 0x0) = box11135_3_gram0_left :=
  run_from_zero row11135Orientation.signs 0 box11135_3_gram0_left

private def box11135_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram0_left 0 0 3 4 (100172743658291) false).map Grid.toRows)
private def box11135_3_gram1_left : Option (Grid 12) := box11135_3_gram1_leftRows.map Grid.ofRows
private theorem box11135_3_gram1_left_eq : splitChild? row11135Orientation.signs box11135_3_gram0_left 0 0 3 4 (100172743658291) false = box11135_3_gram1_left := by decide +kernel

private def box11135_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram0_left 0 0 3 4 (100172743658291) true).map Grid.toRows)
private def box11135_3_gram1_right : Option (Grid 12) := box11135_3_gram1_rightRows.map Grid.ofRows
private theorem box11135_3_gram1_right_eq : splitChild? row11135Orientation.signs box11135_3_gram0_left 0 0 3 4 (100172743658291) true = box11135_3_gram1_right := by decide +kernel

private theorem box11135_3_gram2_run : box11135_3_gram1_left.bind (run row11135Orientation.signs 0 0x0) = box11135_3_gram1_left :=
  run_from_zero row11135Orientation.signs 0 box11135_3_gram1_left

private def box11135_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram1_left 0 0 3 6 (67434296973385) false).map Grid.toRows)
private def box11135_3_gram2_left : Option (Grid 12) := box11135_3_gram2_leftRows.map Grid.ofRows
private theorem box11135_3_gram2_left_eq : splitChild? row11135Orientation.signs box11135_3_gram1_left 0 0 3 6 (67434296973385) false = box11135_3_gram2_left := by decide +kernel

private def box11135_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram1_left 0 0 3 6 (67434296973385) true).map Grid.toRows)
private def box11135_3_gram2_right : Option (Grid 12) := box11135_3_gram2_rightRows.map Grid.ofRows
private theorem box11135_3_gram2_right_eq : splitChild? row11135Orientation.signs box11135_3_gram1_left 0 0 3 6 (67434296973385) true = box11135_3_gram2_right := by decide +kernel

private def box11135_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram2_left.bind (run row11135Orientation.signs 5 0x946393b8b9a7b376ba63))).map Grid.toRows)
private def box11135_3_gram3_run0 : Option (Grid 12) := box11135_3_gram3_run0Rows.map Grid.ofRows
private theorem box11135_3_gram3_run0_eq : (box11135_3_gram2_left.bind (run row11135Orientation.signs 5 0x946393b8b9a7b376ba63)) = box11135_3_gram3_run0 := by decide +kernel

private theorem box11135_3_gram3_run : box11135_3_gram2_left.bind (run row11135Orientation.signs 5 0x946393b8b9a7b376ba63) = box11135_3_gram3_run0 :=
  box11135_3_gram3_run0_eq

def box11135_3_gram3 : Tree 12 := .close 5 0x946393b8b9a7b376ba63
private theorem box11135_3_gram3_checked : box11135_3_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_3_gram3_run (by decide +kernel)

private def box11135_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram2_right.bind (run row11135Orientation.signs 5 0xb49693b8b9a7b376ba63))).map Grid.toRows)
private def box11135_3_gram4_run0 : Option (Grid 12) := box11135_3_gram4_run0Rows.map Grid.ofRows
private theorem box11135_3_gram4_run0_eq : (box11135_3_gram2_right.bind (run row11135Orientation.signs 5 0xb49693b8b9a7b376ba63)) = box11135_3_gram4_run0 := by decide +kernel

private theorem box11135_3_gram4_run : box11135_3_gram2_right.bind (run row11135Orientation.signs 5 0xb49693b8b9a7b376ba63) = box11135_3_gram4_run0 :=
  box11135_3_gram4_run0_eq

private def box11135_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram4_run0 0 0 3 4 (58500504407466) false).map Grid.toRows)
private def box11135_3_gram4_left : Option (Grid 12) := box11135_3_gram4_leftRows.map Grid.ofRows
private theorem box11135_3_gram4_left_eq : splitChild? row11135Orientation.signs box11135_3_gram4_run0 0 0 3 4 (58500504407466) false = box11135_3_gram4_left := by decide +kernel

private def box11135_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram4_run0 0 0 3 4 (58500504407466) true).map Grid.toRows)
private def box11135_3_gram4_right : Option (Grid 12) := box11135_3_gram4_rightRows.map Grid.ofRows
private theorem box11135_3_gram4_right_eq : splitChild? row11135Orientation.signs box11135_3_gram4_run0 0 0 3 4 (58500504407466) true = box11135_3_gram4_right := by decide +kernel

private def box11135_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram4_left.bind (run row11135Orientation.signs 25 0x3241213043b632b6b2a56394a264a6b3b6a3b4a3b493b983ba63a243324093b8b398b9a7b4a774a6b3a69364ba63a6434031))).map Grid.toRows)
private def box11135_3_gram5_run0 : Option (Grid 12) := box11135_3_gram5_run0Rows.map Grid.ofRows
private theorem box11135_3_gram5_run0_eq : (box11135_3_gram4_left.bind (run row11135Orientation.signs 25 0x3241213043b632b6b2a56394a264a6b3b6a3b4a3b493b983ba63a243324093b8b398b9a7b4a774a6b3a69364ba63a6434031)) = box11135_3_gram5_run0 := by decide +kernel

private theorem box11135_3_gram5_run : box11135_3_gram4_left.bind (run row11135Orientation.signs 25 0x3241213043b632b6b2a56394a264a6b3b6a3b4a3b493b983ba63a243324093b8b398b9a7b4a774a6b3a69364ba63a6434031) = box11135_3_gram5_run0 :=
  box11135_3_gram5_run0_eq

def box11135_3_gram5 : Tree 12 := .close 25 0x3241213043b632b6b2a56394a264a6b3b6a3b4a3b493b983ba63a243324093b8b398b9a7b4a774a6b3a69364ba63a6434031
private theorem box11135_3_gram5_checked : box11135_3_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box11135_3_gram5_run (by decide +kernel)

private def box11135_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram4_right.bind (run row11135Orientation.signs 32 0x32a993b8a3b7b9a7a2b5b263b342ba323240b398b9a7b4a7a2b5b265ba63b26365b29362b34263427432b398b9a7b4a7b2659264ba63b26372634263a24365b29362634274327261324074309264726342639243703232404031))).map Grid.toRows)
private def box11135_3_gram6_run0 : Option (Grid 12) := box11135_3_gram6_run0Rows.map Grid.ofRows
private theorem box11135_3_gram6_run0_eq : (box11135_3_gram4_right.bind (run row11135Orientation.signs 32 0x32a993b8a3b7b9a7a2b5b263b342ba323240b398b9a7b4a7a2b5b265ba63b26365b29362b34263427432b398b9a7b4a7b2659264ba63b26372634263a24365b29362634274327261324074309264726342639243703232404031)) = box11135_3_gram6_run0 := by decide +kernel

private def box11135_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram6_run0.bind (run row11135Orientation.signs 13 0x32a993b8a3b7b9a7a2b5b263b342ba323240b398b9a7b4a7a2b5))).map Grid.toRows)
private def box11135_3_gram6_run32 : Option (Grid 12) := box11135_3_gram6_run32Rows.map Grid.ofRows
private theorem box11135_3_gram6_run32_eq : (box11135_3_gram6_run0.bind (run row11135Orientation.signs 13 0x32a993b8a3b7b9a7a2b5b263b342ba323240b398b9a7b4a7a2b5)) = box11135_3_gram6_run32 := by decide +kernel

private theorem box11135_3_gram6_run : box11135_3_gram4_right.bind (run row11135Orientation.signs 45 0x32a993b8a3b7b9a7a2b5b263b342ba323240b398b9a7b4a7a2b5b265ba63b26365b29362b34263427432b398b9a7b4a7b2659264ba63b26372634263a24365b29362634274327261324074309264726342639243703232404031) = box11135_3_gram6_run32 :=
  run_from_eq row11135Orientation.signs 32 13 0x32a993b8a3b7b9a7a2b5b263b342ba323240b398b9a7b4a7a2b5b265ba63b26365b29362b34263427432b398b9a7b4a7b2659264ba63b26372634263a24365b29362634274327261324074309264726342639243703232404031 box11135_3_gram6_run0_eq (box11135_3_gram6_run32_eq)

def box11135_3_gram6 : Tree 12 := .close 45 0x32a993b8a3b7b9a7a2b5b263b342ba323240b398b9a7b4a7a2b5b265ba63b26365b29362b34263427432b398b9a7b4a7b2659264ba63b26372634263a24365b29362634274327261324074309264726342639243703232404031
private theorem box11135_3_gram6_checked : box11135_3_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box11135_3_gram6_run (by decide +kernel)

def box11135_3_gram4 : Tree 12 := .split 5 0xb49693b8b9a7b376ba63 3 4 (58500504407466) box11135_3_gram5 box11135_3_gram6
private theorem box11135_3_gram4_checked : box11135_3_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_3_gram4_run box11135_3_gram4_left_eq box11135_3_gram4_right_eq box11135_3_gram5_checked box11135_3_gram6_checked

def box11135_3_gram2 : Tree 12 := .split 0 0x0 3 6 (67434296973385) box11135_3_gram3 box11135_3_gram4
private theorem box11135_3_gram2_checked : box11135_3_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_3_gram2_run box11135_3_gram2_left_eq box11135_3_gram2_right_eq box11135_3_gram3_checked box11135_3_gram4_checked

private def box11135_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_3_gram7_run0 : Option (Grid 12) := box11135_3_gram7_run0Rows.map Grid.ofRows
private theorem box11135_3_gram7_run0_eq : (box11135_3_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_3_gram7_run0 := by decide +kernel

private theorem box11135_3_gram7_run : box11135_3_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_3_gram7_run0 :=
  box11135_3_gram7_run0_eq

def box11135_3_gram7 : Tree 12 := .close 1 0x3041
private theorem box11135_3_gram7_checked : box11135_3_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_3_gram7_run (by decide +kernel)

def box11135_3_gram1 : Tree 12 := .split 0 0x0 3 4 (100172743658291) box11135_3_gram2 box11135_3_gram7
private theorem box11135_3_gram1_checked : box11135_3_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_3_gram1_run box11135_3_gram1_left_eq box11135_3_gram1_right_eq box11135_3_gram2_checked box11135_3_gram7_checked

private def box11135_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram0_right.bind (run row11135Orientation.signs 2 0xb3864362))).map Grid.toRows)
private def box11135_3_gram8_run0 : Option (Grid 12) := box11135_3_gram8_run0Rows.map Grid.ofRows
private theorem box11135_3_gram8_run0_eq : (box11135_3_gram0_right.bind (run row11135Orientation.signs 2 0xb3864362)) = box11135_3_gram8_run0 := by decide +kernel

private theorem box11135_3_gram8_run : box11135_3_gram0_right.bind (run row11135Orientation.signs 2 0xb3864362) = box11135_3_gram8_run0 :=
  box11135_3_gram8_run0_eq

private def box11135_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram8_run0 0 0 3 4 (71848899864986) false).map Grid.toRows)
private def box11135_3_gram8_left : Option (Grid 12) := box11135_3_gram8_leftRows.map Grid.ofRows
private theorem box11135_3_gram8_left_eq : splitChild? row11135Orientation.signs box11135_3_gram8_run0 0 0 3 4 (71848899864986) false = box11135_3_gram8_left := by decide +kernel

private def box11135_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram8_run0 0 0 3 4 (71848899864986) true).map Grid.toRows)
private def box11135_3_gram8_right : Option (Grid 12) := box11135_3_gram8_rightRows.map Grid.ofRows
private theorem box11135_3_gram8_right_eq : splitChild? row11135Orientation.signs box11135_3_gram8_run0 0 0 3 4 (71848899864986) true = box11135_3_gram8_right := by decide +kernel

private def box11135_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram8_left.bind (run row11135Orientation.signs 3 0x324063944031))).map Grid.toRows)
private def box11135_3_gram9_run0 : Option (Grid 12) := box11135_3_gram9_run0Rows.map Grid.ofRows
private theorem box11135_3_gram9_run0_eq : (box11135_3_gram8_left.bind (run row11135Orientation.signs 3 0x324063944031)) = box11135_3_gram9_run0 := by decide +kernel

private theorem box11135_3_gram9_run : box11135_3_gram8_left.bind (run row11135Orientation.signs 3 0x324063944031) = box11135_3_gram9_run0 :=
  box11135_3_gram9_run0_eq

private def box11135_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram9_run0 0 0 3 6 (146033562092812) false).map Grid.toRows)
private def box11135_3_gram9_left : Option (Grid 12) := box11135_3_gram9_leftRows.map Grid.ofRows
private theorem box11135_3_gram9_left_eq : splitChild? row11135Orientation.signs box11135_3_gram9_run0 0 0 3 6 (146033562092812) false = box11135_3_gram9_left := by decide +kernel

private def box11135_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram9_run0 0 0 3 6 (146033562092812) true).map Grid.toRows)
private def box11135_3_gram9_right : Option (Grid 12) := box11135_3_gram9_rightRows.map Grid.ofRows
private theorem box11135_3_gram9_right_eq : splitChild? row11135Orientation.signs box11135_3_gram9_run0 0 0 3 6 (146033562092812) true = box11135_3_gram9_right := by decide +kernel

private theorem box11135_3_gram10_run : box11135_3_gram9_left.bind (run row11135Orientation.signs 0 0x0) = box11135_3_gram9_left :=
  run_from_zero row11135Orientation.signs 0 box11135_3_gram9_left

private def box11135_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram9_left 0 0 3 4 (44338582510814) false).map Grid.toRows)
private def box11135_3_gram10_left : Option (Grid 12) := box11135_3_gram10_leftRows.map Grid.ofRows
private theorem box11135_3_gram10_left_eq : splitChild? row11135Orientation.signs box11135_3_gram9_left 0 0 3 4 (44338582510814) false = box11135_3_gram10_left := by decide +kernel

private def box11135_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram9_left 0 0 3 4 (44338582510814) true).map Grid.toRows)
private def box11135_3_gram10_right : Option (Grid 12) := box11135_3_gram10_rightRows.map Grid.ofRows
private theorem box11135_3_gram10_right_eq : splitChild? row11135Orientation.signs box11135_3_gram9_left 0 0 3 4 (44338582510814) true = box11135_3_gram10_right := by decide +kernel

private def box11135_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram10_left.bind (run row11135Orientation.signs 7 0x743290837263a243324093644031))).map Grid.toRows)
private def box11135_3_gram11_run0 : Option (Grid 12) := box11135_3_gram11_run0Rows.map Grid.ofRows
private theorem box11135_3_gram11_run0_eq : (box11135_3_gram10_left.bind (run row11135Orientation.signs 7 0x743290837263a243324093644031)) = box11135_3_gram11_run0 := by decide +kernel

private theorem box11135_3_gram11_run : box11135_3_gram10_left.bind (run row11135Orientation.signs 7 0x743290837263a243324093644031) = box11135_3_gram11_run0 :=
  box11135_3_gram11_run0_eq

private def box11135_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram11_run0 0 0 3 6 (129705817831908) false).map Grid.toRows)
private def box11135_3_gram11_left : Option (Grid 12) := box11135_3_gram11_leftRows.map Grid.ofRows
private theorem box11135_3_gram11_left_eq : splitChild? row11135Orientation.signs box11135_3_gram11_run0 0 0 3 6 (129705817831908) false = box11135_3_gram11_left := by decide +kernel

private def box11135_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram11_run0 0 0 3 6 (129705817831908) true).map Grid.toRows)
private def box11135_3_gram11_right : Option (Grid 12) := box11135_3_gram11_rightRows.map Grid.ofRows
private theorem box11135_3_gram11_right_eq : splitChild? row11135Orientation.signs box11135_3_gram11_run0 0 0 3 6 (129705817831908) true = box11135_3_gram11_right := by decide +kernel

private def box11135_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram11_left.bind (run row11135Orientation.signs 13 0xb2a5ba43b243b432b398b9a7b4a7b2a5a9649364ba637463a643))).map Grid.toRows)
private def box11135_3_gram12_run0 : Option (Grid 12) := box11135_3_gram12_run0Rows.map Grid.ofRows
private theorem box11135_3_gram12_run0_eq : (box11135_3_gram11_left.bind (run row11135Orientation.signs 13 0xb2a5ba43b243b432b398b9a7b4a7b2a5a9649364ba637463a643)) = box11135_3_gram12_run0 := by decide +kernel

private theorem box11135_3_gram12_run : box11135_3_gram11_left.bind (run row11135Orientation.signs 13 0xb2a5ba43b243b432b398b9a7b4a7b2a5a9649364ba637463a643) = box11135_3_gram12_run0 :=
  box11135_3_gram12_run0_eq

def box11135_3_gram12 : Tree 12 := .close 13 0xb2a5ba43b243b432b398b9a7b4a7b2a5a9649364ba637463a643
private theorem box11135_3_gram12_checked : box11135_3_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box11135_3_gram12_run (by decide +kernel)

private def box11135_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram11_right.bind (run row11135Orientation.signs 32 0xb4a7ba729072b261726132108496b2656194b18386737263426381637063a243924365b291627432603272612130321021303210924390432130b3869364326487637463))).map Grid.toRows)
private def box11135_3_gram13_run0 : Option (Grid 12) := box11135_3_gram13_run0Rows.map Grid.ofRows
private theorem box11135_3_gram13_run0_eq : (box11135_3_gram11_right.bind (run row11135Orientation.signs 32 0xb4a7ba729072b261726132108496b2656194b18386737263426381637063a243924365b291627432603272612130321021303210924390432130b3869364326487637463)) = box11135_3_gram13_run0 := by decide +kernel

private def box11135_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram13_run0.bind (run row11135Orientation.signs 2 0xb4a7ba72))).map Grid.toRows)
private def box11135_3_gram13_run32 : Option (Grid 12) := box11135_3_gram13_run32Rows.map Grid.ofRows
private theorem box11135_3_gram13_run32_eq : (box11135_3_gram13_run0.bind (run row11135Orientation.signs 2 0xb4a7ba72)) = box11135_3_gram13_run32 := by decide +kernel

private theorem box11135_3_gram13_run : box11135_3_gram11_right.bind (run row11135Orientation.signs 34 0xb4a7ba729072b261726132108496b2656194b18386737263426381637063a243924365b291627432603272612130321021303210924390432130b3869364326487637463) = box11135_3_gram13_run32 :=
  run_from_eq row11135Orientation.signs 32 2 0xb4a7ba729072b261726132108496b2656194b18386737263426381637063a243924365b291627432603272612130321021303210924390432130b3869364326487637463 box11135_3_gram13_run0_eq (box11135_3_gram13_run32_eq)

private def box11135_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram13_run32 0 0 3 4 (30583423833728) false).map Grid.toRows)
private def box11135_3_gram13_left : Option (Grid 12) := box11135_3_gram13_leftRows.map Grid.ofRows
private theorem box11135_3_gram13_left_eq : splitChild? row11135Orientation.signs box11135_3_gram13_run32 0 0 3 4 (30583423833728) false = box11135_3_gram13_left := by decide +kernel

private def box11135_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_3_gram13_run32 0 0 3 4 (30583423833728) true).map Grid.toRows)
private def box11135_3_gram13_right : Option (Grid 12) := box11135_3_gram13_rightRows.map Grid.ofRows
private theorem box11135_3_gram13_right_eq : splitChild? row11135Orientation.signs box11135_3_gram13_run32 0 0 3 4 (30583423833728) true = box11135_3_gram13_right := by decide +kernel

private def box11135_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram13_left.bind (run row11135Orientation.signs 32 0x21b6b2a56194ba83b183b673a843a2439143ba52b342b261a89084903240a8302130b398b198a8b7b9a7b4a7a097b986a2b5b2a5936432648673ba6374634263a943a643a243a0439043b34240318790))).map Grid.toRows)
private def box11135_3_gram14_run0 : Option (Grid 12) := box11135_3_gram14_run0Rows.map Grid.ofRows
private theorem box11135_3_gram14_run0_eq : (box11135_3_gram13_left.bind (run row11135Orientation.signs 32 0x21b6b2a56194ba83b183b673a843a2439143ba52b342b261a89084903240a8302130b398b198a8b7b9a7b4a7a097b986a2b5b2a5936432648673ba6374634263a943a643a243a0439043b34240318790)) = box11135_3_gram14_run0 := by decide +kernel

private def box11135_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram14_run0.bind (run row11135Orientation.signs 8 0x21b6b2a56194ba83b183b673a843a243))).map Grid.toRows)
private def box11135_3_gram14_run32 : Option (Grid 12) := box11135_3_gram14_run32Rows.map Grid.ofRows
private theorem box11135_3_gram14_run32_eq : (box11135_3_gram14_run0.bind (run row11135Orientation.signs 8 0x21b6b2a56194ba83b183b673a843a243)) = box11135_3_gram14_run32 := by decide +kernel

private theorem box11135_3_gram14_run : box11135_3_gram13_left.bind (run row11135Orientation.signs 40 0x21b6b2a56194ba83b183b673a843a2439143ba52b342b261a89084903240a8302130b398b198a8b7b9a7b4a7a097b986a2b5b2a5936432648673ba6374634263a943a643a243a0439043b34240318790) = box11135_3_gram14_run32 :=
  run_from_eq row11135Orientation.signs 32 8 0x21b6b2a56194ba83b183b673a843a2439143ba52b342b261a89084903240a8302130b398b198a8b7b9a7b4a7a097b986a2b5b2a5936432648673ba6374634263a943a643a243a0439043b34240318790 box11135_3_gram14_run0_eq (box11135_3_gram14_run32_eq)

def box11135_3_gram14 : Tree 12 := .close 40 0x21b6b2a56194ba83b183b673a843a2439143ba52b342b261a89084903240a8302130b398b198a8b7b9a7b4a7a097b986a2b5b2a5936432648673ba6374634263a943a643a243a0439043b34240318790
private theorem box11135_3_gram14_checked : box11135_3_gram14.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box11135_3_gram14_run (by decide +kernel)

private def box11135_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram13_right.bind (run row11135Orientation.signs 1 0x3241))).map Grid.toRows)
private def box11135_3_gram15_run0 : Option (Grid 12) := box11135_3_gram15_run0Rows.map Grid.ofRows
private theorem box11135_3_gram15_run0_eq : (box11135_3_gram13_right.bind (run row11135Orientation.signs 1 0x3241)) = box11135_3_gram15_run0 := by decide +kernel

private theorem box11135_3_gram15_run : box11135_3_gram13_right.bind (run row11135Orientation.signs 1 0x3241) = box11135_3_gram15_run0 :=
  box11135_3_gram15_run0_eq

def box11135_3_gram15 : Tree 12 := .close 1 0x3241
private theorem box11135_3_gram15_checked : box11135_3_gram15.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box11135_3_gram15_run (by decide +kernel)

def box11135_3_gram13 : Tree 12 := .split 34 0xb4a7ba729072b261726132108496b2656194b18386737263426381637063a243924365b291627432603272612130321021303210924390432130b3869364326487637463 3 4 (30583423833728) box11135_3_gram14 box11135_3_gram15
private theorem box11135_3_gram13_checked : box11135_3_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box11135_3_gram13_run box11135_3_gram13_left_eq box11135_3_gram13_right_eq box11135_3_gram14_checked box11135_3_gram15_checked

def box11135_3_gram11 : Tree 12 := .split 7 0x743290837263a243324093644031 3 6 (129705817831908) box11135_3_gram12 box11135_3_gram13
private theorem box11135_3_gram11_checked : box11135_3_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box11135_3_gram11_run box11135_3_gram11_left_eq box11135_3_gram11_right_eq box11135_3_gram12_checked box11135_3_gram13_checked

private def box11135_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_3_gram16_run0 : Option (Grid 12) := box11135_3_gram16_run0Rows.map Grid.ofRows
private theorem box11135_3_gram16_run0_eq : (box11135_3_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_3_gram16_run0 := by decide +kernel

private theorem box11135_3_gram16_run : box11135_3_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_3_gram16_run0 :=
  box11135_3_gram16_run0_eq

def box11135_3_gram16 : Tree 12 := .close 3 0x432032644031
private theorem box11135_3_gram16_checked : box11135_3_gram16.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box11135_3_gram16_run (by decide +kernel)

def box11135_3_gram10 : Tree 12 := .split 0 0x0 3 4 (44338582510814) box11135_3_gram11 box11135_3_gram16
private theorem box11135_3_gram10_checked : box11135_3_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box11135_3_gram10_run box11135_3_gram10_left_eq box11135_3_gram10_right_eq box11135_3_gram11_checked box11135_3_gram16_checked

private def box11135_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram9_right.bind (run row11135Orientation.signs 32 0xa25454a34263a24354b25362436263425342b26132416521b4214230213051203210b4a7b186b26586943264ba93b483a94365b2436250625142b2613241403174214321423021308496b986b386b18693643264b1836083846372638163436232618631))).map Grid.toRows)
private def box11135_3_gram17_run0 : Option (Grid 12) := box11135_3_gram17_run0Rows.map Grid.ofRows
private theorem box11135_3_gram17_run0_eq : (box11135_3_gram9_right.bind (run row11135Orientation.signs 32 0xa25454a34263a24354b25362436263425342b26132416521b4214230213051203210b4a7b186b26586943264ba93b483a94365b2436250625142b2613241403174214321423021308496b986b386b18693643264b1836083846372638163436232618631)) = box11135_3_gram17_run0 := by decide +kernel

private def box11135_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram17_run0.bind (run row11135Orientation.signs 18 0xa25454a34263a24354b25362436263425342b26132416521b4214230213051203210b4a7))).map Grid.toRows)
private def box11135_3_gram17_run32 : Option (Grid 12) := box11135_3_gram17_run32Rows.map Grid.ofRows
private theorem box11135_3_gram17_run32_eq : (box11135_3_gram17_run0.bind (run row11135Orientation.signs 18 0xa25454a34263a24354b25362436263425342b26132416521b4214230213051203210b4a7)) = box11135_3_gram17_run32 := by decide +kernel

private theorem box11135_3_gram17_run : box11135_3_gram9_right.bind (run row11135Orientation.signs 50 0xa25454a34263a24354b25362436263425342b26132416521b4214230213051203210b4a7b186b26586943264ba93b483a94365b2436250625142b2613241403174214321423021308496b986b386b18693643264b1836083846372638163436232618631) = box11135_3_gram17_run32 :=
  run_from_eq row11135Orientation.signs 32 18 0xa25454a34263a24354b25362436263425342b26132416521b4214230213051203210b4a7b186b26586943264ba93b483a94365b2436250625142b2613241403174214321423021308496b986b386b18693643264b1836083846372638163436232618631 box11135_3_gram17_run0_eq (box11135_3_gram17_run32_eq)

def box11135_3_gram17 : Tree 12 := .close 50 0xa25454a34263a24354b25362436263425342b26132416521b4214230213051203210b4a7b186b26586943264ba93b483a94365b2436250625142b2613241403174214321423021308496b986b386b18693643264b1836083846372638163436232618631
private theorem box11135_3_gram17_checked : box11135_3_gram17.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box11135_3_gram17_run (by decide +kernel)

def box11135_3_gram9 : Tree 12 := .split 3 0x324063944031 3 6 (146033562092812) box11135_3_gram10 box11135_3_gram17
private theorem box11135_3_gram9_checked : box11135_3_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box11135_3_gram9_run box11135_3_gram9_left_eq box11135_3_gram9_right_eq box11135_3_gram10_checked box11135_3_gram17_checked

private def box11135_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_3_gram8_right.bind (run row11135Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11135_3_gram18_run0 : Option (Grid 12) := box11135_3_gram18_run0Rows.map Grid.ofRows
private theorem box11135_3_gram18_run0_eq : (box11135_3_gram8_right.bind (run row11135Orientation.signs 2 0x31203264)) = box11135_3_gram18_run0 := by decide +kernel

private theorem box11135_3_gram18_run : box11135_3_gram8_right.bind (run row11135Orientation.signs 2 0x31203264) = box11135_3_gram18_run0 :=
  box11135_3_gram18_run0_eq

def box11135_3_gram18 : Tree 12 := .close 2 0x31203264
private theorem box11135_3_gram18_checked : box11135_3_gram18.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box11135_3_gram18_run (by decide +kernel)

def box11135_3_gram8 : Tree 12 := .split 2 0xb3864362 3 4 (71848899864986) box11135_3_gram9 box11135_3_gram18
private theorem box11135_3_gram8_checked : box11135_3_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11135_3_gram8_run box11135_3_gram8_left_eq box11135_3_gram8_right_eq box11135_3_gram9_checked box11135_3_gram18_checked

def box11135_3_gram0 : Tree 12 := .split 3 0x3210b2652140 3 6 (113378073571005) box11135_3_gram1 box11135_3_gram8
private theorem box11135_3_gram0_checked : box11135_3_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_3_start = true :=
  Tree.checkToFrom_split_eq box11135_3_gram0_run box11135_3_gram0_left_eq box11135_3_gram0_right_eq box11135_3_gram1_checked box11135_3_gram8_checked

def box11135_3 : CoherenceTree 12 := .box box11135_3_gram0

theorem box11135_3_checked : box11135_3.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11135_3_gram0)
    box11135_3_start_eq box11135_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
