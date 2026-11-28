module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11135_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11135_7_start : Option (Grid 12) := box11135_7_startRows.map Grid.ofRows
private theorem box11135_7_start_eq : (some (angleStart row11135Pattern row11135Cuts (206373934487043, 206743370393976))) = box11135_7_start := by decide +kernel

private def box11135_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_start.bind (run row11135Orientation.signs 4 0x85b6b26565b2a042))).map Grid.toRows)
private def box11135_7_gram0_run0 : Option (Grid 12) := box11135_7_gram0_run0Rows.map Grid.ofRows
private theorem box11135_7_gram0_run0_eq : (box11135_7_start.bind (run row11135Orientation.signs 4 0x85b6b26565b2a042)) = box11135_7_gram0_run0 := by decide +kernel

private theorem box11135_7_gram0_run : box11135_7_start.bind (run row11135Orientation.signs 4 0x85b6b26565b2a042) = box11135_7_gram0_run0 :=
  box11135_7_gram0_run0_eq

private def box11135_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram0_run0 0 0 3 6 (116139792878994) false).map Grid.toRows)
private def box11135_7_gram0_left : Option (Grid 12) := box11135_7_gram0_leftRows.map Grid.ofRows
private theorem box11135_7_gram0_left_eq : splitChild? row11135Orientation.signs box11135_7_gram0_run0 0 0 3 6 (116139792878994) false = box11135_7_gram0_left := by decide +kernel

private def box11135_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram0_run0 0 0 3 6 (116139792878994) true).map Grid.toRows)
private def box11135_7_gram0_right : Option (Grid 12) := box11135_7_gram0_rightRows.map Grid.ofRows
private theorem box11135_7_gram0_right_eq : splitChild? row11135Orientation.signs box11135_7_gram0_run0 0 0 3 6 (116139792878994) true = box11135_7_gram0_right := by decide +kernel

private theorem box11135_7_gram1_run : box11135_7_gram0_left.bind (run row11135Orientation.signs 0 0x0) = box11135_7_gram0_left :=
  run_from_zero row11135Orientation.signs 0 box11135_7_gram0_left

private def box11135_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram0_left 0 0 3 4 (102186561241324) false).map Grid.toRows)
private def box11135_7_gram1_left : Option (Grid 12) := box11135_7_gram1_leftRows.map Grid.ofRows
private theorem box11135_7_gram1_left_eq : splitChild? row11135Orientation.signs box11135_7_gram0_left 0 0 3 4 (102186561241324) false = box11135_7_gram1_left := by decide +kernel

private def box11135_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram0_left 0 0 3 4 (102186561241324) true).map Grid.toRows)
private def box11135_7_gram1_right : Option (Grid 12) := box11135_7_gram1_rightRows.map Grid.ofRows
private theorem box11135_7_gram1_right_eq : splitChild? row11135Orientation.signs box11135_7_gram0_left 0 0 3 4 (102186561241324) true = box11135_7_gram1_right := by decide +kernel

private theorem box11135_7_gram2_run : box11135_7_gram1_left.bind (run row11135Orientation.signs 0 0x0) = box11135_7_gram1_left :=
  run_from_zero row11135Orientation.signs 0 box11135_7_gram1_left

private def box11135_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram1_left 0 0 3 6 (70838004121503) false).map Grid.toRows)
private def box11135_7_gram2_left : Option (Grid 12) := box11135_7_gram2_leftRows.map Grid.ofRows
private theorem box11135_7_gram2_left_eq : splitChild? row11135Orientation.signs box11135_7_gram1_left 0 0 3 6 (70838004121503) false = box11135_7_gram2_left := by decide +kernel

private def box11135_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram1_left 0 0 3 6 (70838004121503) true).map Grid.toRows)
private def box11135_7_gram2_right : Option (Grid 12) := box11135_7_gram2_rightRows.map Grid.ofRows
private theorem box11135_7_gram2_right_eq : splitChild? row11135Orientation.signs box11135_7_gram1_left 0 0 3 6 (70838004121503) true = box11135_7_gram2_right := by decide +kernel

private def box11135_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram2_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3769364ba63))).map Grid.toRows)
private def box11135_7_gram3_run0 : Option (Grid 12) := box11135_7_gram3_run0Rows.map Grid.ofRows
private theorem box11135_7_gram3_run0_eq : (box11135_7_gram2_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3769364ba63)) = box11135_7_gram3_run0 := by decide +kernel

private theorem box11135_7_gram3_run : box11135_7_gram2_left.bind (run row11135Orientation.signs 6 0x946393b8b9a7b3769364ba63) = box11135_7_gram3_run0 :=
  box11135_7_gram3_run0_eq

def box11135_7_gram3 : Tree 12 := .close 6 0x946393b8b9a7b3769364ba63
private theorem box11135_7_gram3_checked : box11135_7_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_7_gram3_run (by decide +kernel)

private theorem box11135_7_gram4_run : box11135_7_gram2_right.bind (run row11135Orientation.signs 0 0x0) = box11135_7_gram2_right :=
  run_from_zero row11135Orientation.signs 0 box11135_7_gram2_right

private def box11135_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram2_right 0 0 3 4 (61666581357052) false).map Grid.toRows)
private def box11135_7_gram4_left : Option (Grid 12) := box11135_7_gram4_leftRows.map Grid.ofRows
private theorem box11135_7_gram4_left_eq : splitChild? row11135Orientation.signs box11135_7_gram2_right 0 0 3 4 (61666581357052) false = box11135_7_gram4_left := by decide +kernel

private def box11135_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram2_right 0 0 3 4 (61666581357052) true).map Grid.toRows)
private def box11135_7_gram4_right : Option (Grid 12) := box11135_7_gram4_rightRows.map Grid.ofRows
private theorem box11135_7_gram4_right_eq : splitChild? row11135Orientation.signs box11135_7_gram2_right 0 0 3 4 (61666581357052) true = box11135_7_gram4_right := by decide +kernel

private def box11135_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram4_left.bind (run row11135Orientation.signs 5 0xb398b9a79364ba63a643))).map Grid.toRows)
private def box11135_7_gram5_run0 : Option (Grid 12) := box11135_7_gram5_run0Rows.map Grid.ofRows
private theorem box11135_7_gram5_run0_eq : (box11135_7_gram4_left.bind (run row11135Orientation.signs 5 0xb398b9a79364ba63a643)) = box11135_7_gram5_run0 := by decide +kernel

private theorem box11135_7_gram5_run : box11135_7_gram4_left.bind (run row11135Orientation.signs 5 0xb398b9a79364ba63a643) = box11135_7_gram5_run0 :=
  box11135_7_gram5_run0_eq

private def box11135_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram5_run0 0 0 3 6 (93488898500248) false).map Grid.toRows)
private def box11135_7_gram5_left : Option (Grid 12) := box11135_7_gram5_leftRows.map Grid.ofRows
private theorem box11135_7_gram5_left_eq : splitChild? row11135Orientation.signs box11135_7_gram5_run0 0 0 3 6 (93488898500248) false = box11135_7_gram5_left := by decide +kernel

private def box11135_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram5_run0 0 0 3 6 (93488898500248) true).map Grid.toRows)
private def box11135_7_gram5_right : Option (Grid 12) := box11135_7_gram5_rightRows.map Grid.ofRows
private theorem box11135_7_gram5_right_eq : splitChild? row11135Orientation.signs box11135_7_gram5_run0 0 0 3 6 (93488898500248) true = box11135_7_gram5_right := by decide +kernel

private def box11135_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram5_left.bind (run row11135Orientation.signs 7 0xb398b9a7b3a6a9649364a673a643))).map Grid.toRows)
private def box11135_7_gram6_run0 : Option (Grid 12) := box11135_7_gram6_run0Rows.map Grid.ofRows
private theorem box11135_7_gram6_run0_eq : (box11135_7_gram5_left.bind (run row11135Orientation.signs 7 0xb398b9a7b3a6a9649364a673a643)) = box11135_7_gram6_run0 := by decide +kernel

private theorem box11135_7_gram6_run : box11135_7_gram5_left.bind (run row11135Orientation.signs 7 0xb398b9a7b3a6a9649364a673a643) = box11135_7_gram6_run0 :=
  box11135_7_gram6_run0_eq

def box11135_7_gram6 : Tree 12 := .close 7 0xb398b9a7b3a6a9649364a673a643
private theorem box11135_7_gram6_checked : box11135_7_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box11135_7_gram6_run (by decide +kernel)

private def box11135_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram5_right.bind (run row11135Orientation.signs 3 0xb496b9a7ba63))).map Grid.toRows)
private def box11135_7_gram7_run0 : Option (Grid 12) := box11135_7_gram7_run0Rows.map Grid.ofRows
private theorem box11135_7_gram7_run0_eq : (box11135_7_gram5_right.bind (run row11135Orientation.signs 3 0xb496b9a7ba63)) = box11135_7_gram7_run0 := by decide +kernel

private theorem box11135_7_gram7_run : box11135_7_gram5_right.bind (run row11135Orientation.signs 3 0xb496b9a7ba63) = box11135_7_gram7_run0 :=
  box11135_7_gram7_run0_eq

private def box11135_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram7_run0 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11135_7_gram7_left : Option (Grid 12) := box11135_7_gram7_leftRows.map Grid.ofRows
private theorem box11135_7_gram7_left_eq : splitChild? row11135Orientation.signs box11135_7_gram7_run0 0 0 3 4 (41406591414916) false = box11135_7_gram7_left := by decide +kernel

private def box11135_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram7_run0 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11135_7_gram7_right : Option (Grid 12) := box11135_7_gram7_rightRows.map Grid.ofRows
private theorem box11135_7_gram7_right_eq : splitChild? row11135Orientation.signs box11135_7_gram7_run0 0 0 3 4 (41406591414916) true = box11135_7_gram7_right := by decide +kernel

private def box11135_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram7_left.bind (run row11135Orientation.signs 4 0x946393b8b3a6a643))).map Grid.toRows)
private def box11135_7_gram8_run0 : Option (Grid 12) := box11135_7_gram8_run0Rows.map Grid.ofRows
private theorem box11135_7_gram8_run0_eq : (box11135_7_gram7_left.bind (run row11135Orientation.signs 4 0x946393b8b3a6a643)) = box11135_7_gram8_run0 := by decide +kernel

private theorem box11135_7_gram8_run : box11135_7_gram7_left.bind (run row11135Orientation.signs 4 0x946393b8b3a6a643) = box11135_7_gram8_run0 :=
  box11135_7_gram8_run0_eq

def box11135_7_gram8 : Tree 12 := .close 4 0x946393b8b3a6a643
private theorem box11135_7_gram8_checked : box11135_7_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box11135_7_gram8_run (by decide +kernel)

private def box11135_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram7_right.bind (run row11135Orientation.signs 16 0xa2b3b2a3a253ba43a2435362b432324053b8b398b9a7b397a9649364a6434031))).map Grid.toRows)
private def box11135_7_gram9_run0 : Option (Grid 12) := box11135_7_gram9_run0Rows.map Grid.ofRows
private theorem box11135_7_gram9_run0_eq : (box11135_7_gram7_right.bind (run row11135Orientation.signs 16 0xa2b3b2a3a253ba43a2435362b432324053b8b398b9a7b397a9649364a6434031)) = box11135_7_gram9_run0 := by decide +kernel

private theorem box11135_7_gram9_run : box11135_7_gram7_right.bind (run row11135Orientation.signs 16 0xa2b3b2a3a253ba43a2435362b432324053b8b398b9a7b397a9649364a6434031) = box11135_7_gram9_run0 :=
  box11135_7_gram9_run0_eq

def box11135_7_gram9 : Tree 12 := .close 16 0xa2b3b2a3a253ba43a2435362b432324053b8b398b9a7b397a9649364a6434031
private theorem box11135_7_gram9_checked : box11135_7_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box11135_7_gram9_run (by decide +kernel)

def box11135_7_gram7 : Tree 12 := .split 3 0xb496b9a7ba63 3 4 (41406591414916) box11135_7_gram8 box11135_7_gram9
private theorem box11135_7_gram7_checked : box11135_7_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box11135_7_gram7_run box11135_7_gram7_left_eq box11135_7_gram7_right_eq box11135_7_gram8_checked box11135_7_gram9_checked

def box11135_7_gram5 : Tree 12 := .split 5 0xb398b9a79364ba63a643 3 6 (93488898500248) box11135_7_gram6 box11135_7_gram7
private theorem box11135_7_gram5_checked : box11135_7_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box11135_7_gram5_run box11135_7_gram5_left_eq box11135_7_gram5_right_eq box11135_7_gram6_checked box11135_7_gram7_checked

private def box11135_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram4_right.bind (run row11135Orientation.signs 32 0xa2b3a243a3b2b3a2ba323240b398b9a7a2b5b265b263426365b2b3426342ba329340b398b9a7b4a7ba63b2639062b398b9a79264b483a273ba6384909340324074304263904393629062634260427432703260327261b37692647263426321436342324042639243324093644031))).map Grid.toRows)
private def box11135_7_gram10_run0 : Option (Grid 12) := box11135_7_gram10_run0Rows.map Grid.ofRows
private theorem box11135_7_gram10_run0_eq : (box11135_7_gram4_right.bind (run row11135Orientation.signs 32 0xa2b3a243a3b2b3a2ba323240b398b9a7a2b5b265b263426365b2b3426342ba329340b398b9a7b4a7ba63b2639062b398b9a79264b483a273ba6384909340324074304263904393629062634260427432703260327261b37692647263426321436342324042639243324093644031)) = box11135_7_gram10_run0 := by decide +kernel

private def box11135_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram10_run0.bind (run row11135Orientation.signs 23 0xa2b3a243a3b2b3a2ba323240b398b9a7a2b5b265b263426365b2b3426342ba329340b398b9a7b4a7ba63b2639062))).map Grid.toRows)
private def box11135_7_gram10_run32 : Option (Grid 12) := box11135_7_gram10_run32Rows.map Grid.ofRows
private theorem box11135_7_gram10_run32_eq : (box11135_7_gram10_run0.bind (run row11135Orientation.signs 23 0xa2b3a243a3b2b3a2ba323240b398b9a7a2b5b265b263426365b2b3426342ba329340b398b9a7b4a7ba63b2639062)) = box11135_7_gram10_run32 := by decide +kernel

private theorem box11135_7_gram10_run : box11135_7_gram4_right.bind (run row11135Orientation.signs 55 0xa2b3a243a3b2b3a2ba323240b398b9a7a2b5b265b263426365b2b3426342ba329340b398b9a7b4a7ba63b2639062b398b9a79264b483a273ba6384909340324074304263904393629062634260427432703260327261b37692647263426321436342324042639243324093644031) = box11135_7_gram10_run32 :=
  run_from_eq row11135Orientation.signs 32 23 0xa2b3a243a3b2b3a2ba323240b398b9a7a2b5b265b263426365b2b3426342ba329340b398b9a7b4a7ba63b2639062b398b9a79264b483a273ba6384909340324074304263904393629062634260427432703260327261b37692647263426321436342324042639243324093644031 box11135_7_gram10_run0_eq (box11135_7_gram10_run32_eq)

def box11135_7_gram10 : Tree 12 := .close 55 0xa2b3a243a3b2b3a2ba323240b398b9a7a2b5b265b263426365b2b3426342ba329340b398b9a7b4a7ba63b2639062b398b9a79264b483a273ba6384909340324074304263904393629062634260427432703260327261b37692647263426321436342324042639243324093644031
private theorem box11135_7_gram10_checked : box11135_7_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box11135_7_gram10_run (by decide +kernel)

def box11135_7_gram4 : Tree 12 := .split 0 0x0 3 4 (61666581357052) box11135_7_gram5 box11135_7_gram10
private theorem box11135_7_gram4_checked : box11135_7_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_7_gram4_run box11135_7_gram4_left_eq box11135_7_gram4_right_eq box11135_7_gram5_checked box11135_7_gram10_checked

def box11135_7_gram2 : Tree 12 := .split 0 0x0 3 6 (70838004121503) box11135_7_gram3 box11135_7_gram4
private theorem box11135_7_gram2_checked : box11135_7_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_7_gram2_run box11135_7_gram2_left_eq box11135_7_gram2_right_eq box11135_7_gram3_checked box11135_7_gram4_checked

private def box11135_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_7_gram11_run0 : Option (Grid 12) := box11135_7_gram11_run0Rows.map Grid.ofRows
private theorem box11135_7_gram11_run0_eq : (box11135_7_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_7_gram11_run0 := by decide +kernel

private theorem box11135_7_gram11_run : box11135_7_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_7_gram11_run0 :=
  box11135_7_gram11_run0_eq

def box11135_7_gram11 : Tree 12 := .close 1 0x3041
private theorem box11135_7_gram11_checked : box11135_7_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_7_gram11_run (by decide +kernel)

def box11135_7_gram1 : Tree 12 := .split 0 0x0 3 4 (102186561241324) box11135_7_gram2 box11135_7_gram11
private theorem box11135_7_gram1_checked : box11135_7_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_7_gram1_run box11135_7_gram1_left_eq box11135_7_gram1_right_eq box11135_7_gram2_checked box11135_7_gram11_checked

private def box11135_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram0_right.bind (run row11135Orientation.signs 2 0xb3864362))).map Grid.toRows)
private def box11135_7_gram12_run0 : Option (Grid 12) := box11135_7_gram12_run0Rows.map Grid.ofRows
private theorem box11135_7_gram12_run0_eq : (box11135_7_gram0_right.bind (run row11135Orientation.signs 2 0xb3864362)) = box11135_7_gram12_run0 := by decide +kernel

private theorem box11135_7_gram12_run : box11135_7_gram0_right.bind (run row11135Orientation.signs 2 0xb3864362) = box11135_7_gram12_run0 :=
  box11135_7_gram12_run0_eq

private def box11135_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram12_run0 0 0 3 4 (72231479465669) false).map Grid.toRows)
private def box11135_7_gram12_left : Option (Grid 12) := box11135_7_gram12_leftRows.map Grid.ofRows
private theorem box11135_7_gram12_left_eq : splitChild? row11135Orientation.signs box11135_7_gram12_run0 0 0 3 4 (72231479465669) false = box11135_7_gram12_left := by decide +kernel

private def box11135_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram12_run0 0 0 3 4 (72231479465669) true).map Grid.toRows)
private def box11135_7_gram12_right : Option (Grid 12) := box11135_7_gram12_rightRows.map Grid.ofRows
private theorem box11135_7_gram12_right_eq : splitChild? row11135Orientation.signs box11135_7_gram12_run0 0 0 3 4 (72231479465669) true = box11135_7_gram12_right := by decide +kernel

private def box11135_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram12_left.bind (run row11135Orientation.signs 8 0x32102130321021303210213063943264))).map Grid.toRows)
private def box11135_7_gram13_run0 : Option (Grid 12) := box11135_7_gram13_run0Rows.map Grid.ofRows
private theorem box11135_7_gram13_run0_eq : (box11135_7_gram12_left.bind (run row11135Orientation.signs 8 0x32102130321021303210213063943264)) = box11135_7_gram13_run0 := by decide +kernel

private theorem box11135_7_gram13_run : box11135_7_gram12_left.bind (run row11135Orientation.signs 8 0x32102130321021303210213063943264) = box11135_7_gram13_run0 :=
  box11135_7_gram13_run0_eq

private def box11135_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram13_run0 0 0 3 6 (144162246538562) false).map Grid.toRows)
private def box11135_7_gram13_left : Option (Grid 12) := box11135_7_gram13_leftRows.map Grid.ofRows
private theorem box11135_7_gram13_left_eq : splitChild? row11135Orientation.signs box11135_7_gram13_run0 0 0 3 6 (144162246538562) false = box11135_7_gram13_left := by decide +kernel

private def box11135_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram13_run0 0 0 3 6 (144162246538562) true).map Grid.toRows)
private def box11135_7_gram13_right : Option (Grid 12) := box11135_7_gram13_rightRows.map Grid.ofRows
private theorem box11135_7_gram13_right_eq : splitChild? row11135Orientation.signs box11135_7_gram13_run0 0 0 3 6 (144162246538562) true = box11135_7_gram13_right := by decide +kernel

private theorem box11135_7_gram14_run : box11135_7_gram13_left.bind (run row11135Orientation.signs 0 0x0) = box11135_7_gram13_left :=
  run_from_zero row11135Orientation.signs 0 box11135_7_gram13_left

private def box11135_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram13_left 0 0 3 4 (46689040469224) false).map Grid.toRows)
private def box11135_7_gram14_left : Option (Grid 12) := box11135_7_gram14_leftRows.map Grid.ofRows
private theorem box11135_7_gram14_left_eq : splitChild? row11135Orientation.signs box11135_7_gram13_left 0 0 3 4 (46689040469224) false = box11135_7_gram14_left := by decide +kernel

private def box11135_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram13_left 0 0 3 4 (46689040469224) true).map Grid.toRows)
private def box11135_7_gram14_right : Option (Grid 12) := box11135_7_gram14_rightRows.map Grid.ofRows
private theorem box11135_7_gram14_right_eq : splitChild? row11135Orientation.signs box11135_7_gram13_left 0 0 3 4 (46689040469224) true = box11135_7_gram14_right := by decide +kernel

private def box11135_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram14_left.bind (run row11135Orientation.signs 11 0xa2437432321072632130321021303210213032644031))).map Grid.toRows)
private def box11135_7_gram15_run0 : Option (Grid 12) := box11135_7_gram15_run0Rows.map Grid.ofRows
private theorem box11135_7_gram15_run0_eq : (box11135_7_gram14_left.bind (run row11135Orientation.signs 11 0xa2437432321072632130321021303210213032644031)) = box11135_7_gram15_run0 := by decide +kernel

private theorem box11135_7_gram15_run : box11135_7_gram14_left.bind (run row11135Orientation.signs 11 0xa2437432321072632130321021303210213032644031) = box11135_7_gram15_run0 :=
  box11135_7_gram15_run0_eq

private def box11135_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram15_run0 0 0 3 6 (130151019708778) false).map Grid.toRows)
private def box11135_7_gram15_left : Option (Grid 12) := box11135_7_gram15_leftRows.map Grid.ofRows
private theorem box11135_7_gram15_left_eq : splitChild? row11135Orientation.signs box11135_7_gram15_run0 0 0 3 6 (130151019708778) false = box11135_7_gram15_left := by decide +kernel

private def box11135_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_7_gram15_run0 0 0 3 6 (130151019708778) true).map Grid.toRows)
private def box11135_7_gram15_right : Option (Grid 12) := box11135_7_gram15_rightRows.map Grid.ofRows
private theorem box11135_7_gram15_right_eq : splitChild? row11135Orientation.signs box11135_7_gram15_run0 0 0 3 6 (130151019708778) true = box11135_7_gram15_right := by decide +kernel

private def box11135_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram15_left.bind (run row11135Orientation.signs 32 0xb183b1a2b362ba52ba42a142b261b621b42121303210b698b398b9a732b64296a2b5b2a5b183ba63a943a643b243a2439243b342213093b8b398a3b7b9a7b2a532b4ba63a943a643a243b34293b8b398a3b7b9a7b2a5ba63a943a643a243b34293b8a3b7b4a7b2a5ba63b342b2a5ba63b342b398b9a7b4a7ba63b398b9a7a9649364ba6374638163a643))).map Grid.toRows)
private def box11135_7_gram16_run0 : Option (Grid 12) := box11135_7_gram16_run0Rows.map Grid.ofRows
private theorem box11135_7_gram16_run0_eq : (box11135_7_gram15_left.bind (run row11135Orientation.signs 32 0xb183b1a2b362ba52ba42a142b261b621b42121303210b698b398b9a732b64296a2b5b2a5b183ba63a943a643b243a2439243b342213093b8b398a3b7b9a7b2a532b4ba63a943a643a243b34293b8b398a3b7b9a7b2a5ba63a943a643a243b34293b8a3b7b4a7b2a5ba63b342b2a5ba63b342b398b9a7b4a7ba63b398b9a7a9649364ba6374638163a643)) = box11135_7_gram16_run0 := by decide +kernel

private def box11135_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram16_run0.bind (run row11135Orientation.signs 32 0xb183b1a2b362ba52ba42a142b261b621b42121303210b698b398b9a732b64296a2b5b2a5b183ba63a943a643b243a2439243b342213093b8b398a3b7b9a7b2a532b4ba63a943a643a243))).map Grid.toRows)
private def box11135_7_gram16_run32 : Option (Grid 12) := box11135_7_gram16_run32Rows.map Grid.ofRows
private theorem box11135_7_gram16_run32_eq : (box11135_7_gram16_run0.bind (run row11135Orientation.signs 32 0xb183b1a2b362ba52ba42a142b261b621b42121303210b698b398b9a732b64296a2b5b2a5b183ba63a943a643b243a2439243b342213093b8b398a3b7b9a7b2a532b4ba63a943a643a243)) = box11135_7_gram16_run32 := by decide +kernel

private def box11135_7_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram16_run32.bind (run row11135Orientation.signs 5 0xb183b1a2b362ba52ba42))).map Grid.toRows)
private def box11135_7_gram16_run64 : Option (Grid 12) := box11135_7_gram16_run64Rows.map Grid.ofRows
private theorem box11135_7_gram16_run64_eq : (box11135_7_gram16_run32.bind (run row11135Orientation.signs 5 0xb183b1a2b362ba52ba42)) = box11135_7_gram16_run64 := by decide +kernel

private theorem box11135_7_gram16_run : box11135_7_gram15_left.bind (run row11135Orientation.signs 69 0xb183b1a2b362ba52ba42a142b261b621b42121303210b698b398b9a732b64296a2b5b2a5b183ba63a943a643b243a2439243b342213093b8b398a3b7b9a7b2a532b4ba63a943a643a243b34293b8b398a3b7b9a7b2a5ba63a943a643a243b34293b8a3b7b4a7b2a5ba63b342b2a5ba63b342b398b9a7b4a7ba63b398b9a7a9649364ba6374638163a643) = box11135_7_gram16_run64 :=
  run_from_eq row11135Orientation.signs 32 37 0xb183b1a2b362ba52ba42a142b261b621b42121303210b698b398b9a732b64296a2b5b2a5b183ba63a943a643b243a2439243b342213093b8b398a3b7b9a7b2a532b4ba63a943a643a243b34293b8b398a3b7b9a7b2a5ba63a943a643a243b34293b8a3b7b4a7b2a5ba63b342b2a5ba63b342b398b9a7b4a7ba63b398b9a7a9649364ba6374638163a643 box11135_7_gram16_run0_eq (run_from_eq row11135Orientation.signs 32 5 0xb183b1a2b362ba52ba42a142b261b621b42121303210b698b398b9a732b64296a2b5b2a5b183ba63a943a643b243a2439243b342213093b8b398a3b7b9a7b2a532b4ba63a943a643a243 box11135_7_gram16_run32_eq (box11135_7_gram16_run64_eq))

def box11135_7_gram16 : Tree 12 := .close 69 0xb183b1a2b362ba52ba42a142b261b621b42121303210b698b398b9a732b64296a2b5b2a5b183ba63a943a643b243a2439243b342213093b8b398a3b7b9a7b2a532b4ba63a943a643a243b34293b8b398a3b7b9a7b2a5ba63a943a643a243b34293b8a3b7b4a7b2a5ba63b342b2a5ba63b342b398b9a7b4a7ba63b398b9a7a9649364ba6374638163a643
private theorem box11135_7_gram16_checked : box11135_7_gram16.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box11135_7_gram16_run (by decide +kernel)

private def box11135_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram15_right.bind (run row11135Orientation.signs 32 0x20b5b0a5a0b450b4ba64b254b05454a354b240b2ba52b452b0525342a0425042b271b421b198b09853b7b9a7a097b986a2b58694ba64b354b25454a37263816390729162b452b15253425142b27172617521b421213032108496b2658694619454a372634263b0637063a243924391629062b1525342514271326032b2717261652121303210b4968496b986869454a37263426353425142213032108496869454a35463426353622130321084968694b183a9439243914365b2b2612130b386936453643264b183b073846381637063a643))).map Grid.toRows)
private def box11135_7_gram17_run0 : Option (Grid 12) := box11135_7_gram17_run0Rows.map Grid.ofRows
private theorem box11135_7_gram17_run0_eq : (box11135_7_gram15_right.bind (run row11135Orientation.signs 32 0x20b5b0a5a0b450b4ba64b254b05454a354b240b2ba52b452b0525342a0425042b271b421b198b09853b7b9a7a097b986a2b58694ba64b354b25454a37263816390729162b452b15253425142b27172617521b421213032108496b2658694619454a372634263b0637063a243924391629062b1525342514271326032b2717261652121303210b4968496b986869454a37263426353425142213032108496869454a35463426353622130321084968694b183a9439243914365b2b2612130b386936453643264b183b073846381637063a643)) = box11135_7_gram17_run0 := by decide +kernel

private def box11135_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram17_run0.bind (run row11135Orientation.signs 32 0x20b5b0a5a0b450b4ba64b254b05454a354b240b2ba52b452b0525342a0425042b271b421b198b09853b7b9a7a097b986a2b58694ba64b354b25454a37263816390729162b452b15253425142b27172617521b421213032108496b2658694619454a372634263b0637063a243924391629062b1525342514271326032b2717261652121303210b4968496b986869454a37263))).map Grid.toRows)
private def box11135_7_gram17_run32 : Option (Grid 12) := box11135_7_gram17_run32Rows.map Grid.ofRows
private theorem box11135_7_gram17_run32_eq : (box11135_7_gram17_run0.bind (run row11135Orientation.signs 32 0x20b5b0a5a0b450b4ba64b254b05454a354b240b2ba52b452b0525342a0425042b271b421b198b09853b7b9a7a097b986a2b58694ba64b354b25454a37263816390729162b452b15253425142b27172617521b421213032108496b2658694619454a372634263b0637063a243924391629062b1525342514271326032b2717261652121303210b4968496b986869454a37263)) = box11135_7_gram17_run32 := by decide +kernel

private def box11135_7_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram17_run32.bind (run row11135Orientation.signs 32 0x20b5b0a5a0b450b4ba64b254b05454a354b240b2ba52b452b0525342a0425042b271b421b198b09853b7b9a7a097b986a2b58694ba64b354b25454a37263816390729162b452b15253425142b27172617521))).map Grid.toRows)
private def box11135_7_gram17_run64 : Option (Grid 12) := box11135_7_gram17_run64Rows.map Grid.ofRows
private theorem box11135_7_gram17_run64_eq : (box11135_7_gram17_run32.bind (run row11135Orientation.signs 32 0x20b5b0a5a0b450b4ba64b254b05454a354b240b2ba52b452b0525342a0425042b271b421b198b09853b7b9a7a097b986a2b58694ba64b354b25454a37263816390729162b452b15253425142b27172617521)) = box11135_7_gram17_run64 := by decide +kernel

private def box11135_7_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram17_run64.bind (run row11135Orientation.signs 9 0x20b5b0a5a0b450b4ba64b254b05454a354b2))).map Grid.toRows)
private def box11135_7_gram17_run96 : Option (Grid 12) := box11135_7_gram17_run96Rows.map Grid.ofRows
private theorem box11135_7_gram17_run96_eq : (box11135_7_gram17_run64.bind (run row11135Orientation.signs 9 0x20b5b0a5a0b450b4ba64b254b05454a354b2)) = box11135_7_gram17_run96 := by decide +kernel

private theorem box11135_7_gram17_run : box11135_7_gram15_right.bind (run row11135Orientation.signs 105 0x20b5b0a5a0b450b4ba64b254b05454a354b240b2ba52b452b0525342a0425042b271b421b198b09853b7b9a7a097b986a2b58694ba64b354b25454a37263816390729162b452b15253425142b27172617521b421213032108496b2658694619454a372634263b0637063a243924391629062b1525342514271326032b2717261652121303210b4968496b986869454a37263426353425142213032108496869454a35463426353622130321084968694b183a9439243914365b2b2612130b386936453643264b183b073846381637063a643) = box11135_7_gram17_run96 :=
  run_from_eq row11135Orientation.signs 32 73 0x20b5b0a5a0b450b4ba64b254b05454a354b240b2ba52b452b0525342a0425042b271b421b198b09853b7b9a7a097b986a2b58694ba64b354b25454a37263816390729162b452b15253425142b27172617521b421213032108496b2658694619454a372634263b0637063a243924391629062b1525342514271326032b2717261652121303210b4968496b986869454a37263426353425142213032108496869454a35463426353622130321084968694b183a9439243914365b2b2612130b386936453643264b183b073846381637063a643 box11135_7_gram17_run0_eq (run_from_eq row11135Orientation.signs 32 41 0x20b5b0a5a0b450b4ba64b254b05454a354b240b2ba52b452b0525342a0425042b271b421b198b09853b7b9a7a097b986a2b58694ba64b354b25454a37263816390729162b452b15253425142b27172617521b421213032108496b2658694619454a372634263b0637063a243924391629062b1525342514271326032b2717261652121303210b4968496b986869454a37263 box11135_7_gram17_run32_eq (run_from_eq row11135Orientation.signs 32 9 0x20b5b0a5a0b450b4ba64b254b05454a354b240b2ba52b452b0525342a0425042b271b421b198b09853b7b9a7a097b986a2b58694ba64b354b25454a37263816390729162b452b15253425142b27172617521 box11135_7_gram17_run64_eq (box11135_7_gram17_run96_eq)))

def box11135_7_gram17 : Tree 12 := .close 105 0x20b5b0a5a0b450b4ba64b254b05454a354b240b2ba52b452b0525342a0425042b271b421b198b09853b7b9a7a097b986a2b58694ba64b354b25454a37263816390729162b452b15253425142b27172617521b421213032108496b2658694619454a372634263b0637063a243924391629062b1525342514271326032b2717261652121303210b4968496b986869454a37263426353425142213032108496869454a35463426353622130321084968694b183a9439243914365b2b2612130b386936453643264b183b073846381637063a643
private theorem box11135_7_gram17_checked : box11135_7_gram17.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box11135_7_gram17_run (by decide +kernel)

def box11135_7_gram15 : Tree 12 := .split 11 0xa2437432321072632130321021303210213032644031 3 6 (130151019708778) box11135_7_gram16 box11135_7_gram17
private theorem box11135_7_gram15_checked : box11135_7_gram15.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box11135_7_gram15_run box11135_7_gram15_left_eq box11135_7_gram15_right_eq box11135_7_gram16_checked box11135_7_gram17_checked

private def box11135_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram14_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_7_gram18_run0 : Option (Grid 12) := box11135_7_gram18_run0Rows.map Grid.ofRows
private theorem box11135_7_gram18_run0_eq : (box11135_7_gram14_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_7_gram18_run0 := by decide +kernel

private theorem box11135_7_gram18_run : box11135_7_gram14_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_7_gram18_run0 :=
  box11135_7_gram18_run0_eq

def box11135_7_gram18 : Tree 12 := .close 3 0x432032644031
private theorem box11135_7_gram18_checked : box11135_7_gram18.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box11135_7_gram18_run (by decide +kernel)

def box11135_7_gram14 : Tree 12 := .split 0 0x0 3 4 (46689040469224) box11135_7_gram15 box11135_7_gram18
private theorem box11135_7_gram14_checked : box11135_7_gram14.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box11135_7_gram14_run box11135_7_gram14_left_eq box11135_7_gram14_right_eq box11135_7_gram15_checked box11135_7_gram18_checked

private def box11135_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram13_right.bind (run row11135Orientation.signs 32 0xb25454a3b2737263426354b25362436263425342b26172616521b421423061302130b32051203210b198b098b9a7b4a7b2656194ba643264b4637463a943914365b291629062506251426032b261924132414031b4217421432161302130b496b986b386b186639493643264b1836083b07372634263916381637063a6434362326186316031))).map Grid.toRows)
private def box11135_7_gram19_run0 : Option (Grid 12) := box11135_7_gram19_run0Rows.map Grid.ofRows
private theorem box11135_7_gram19_run0_eq : (box11135_7_gram13_right.bind (run row11135Orientation.signs 32 0xb25454a3b2737263426354b25362436263425342b26172616521b421423061302130b32051203210b198b098b9a7b4a7b2656194ba643264b4637463a943914365b291629062506251426032b261924132414031b4217421432161302130b496b986b386b186639493643264b1836083b07372634263916381637063a6434362326186316031)) = box11135_7_gram19_run0 := by decide +kernel

private def box11135_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram19_run0.bind (run row11135Orientation.signs 32 0xb25454a3b2737263426354b25362436263425342b26172616521b421423061302130b32051203210b198b098b9a7b4a7b2656194ba643264b4637463a943914365b291629062))).map Grid.toRows)
private def box11135_7_gram19_run32 : Option (Grid 12) := box11135_7_gram19_run32Rows.map Grid.ofRows
private theorem box11135_7_gram19_run32_eq : (box11135_7_gram19_run0.bind (run row11135Orientation.signs 32 0xb25454a3b2737263426354b25362436263425342b26172616521b421423061302130b32051203210b198b098b9a7b4a7b2656194ba643264b4637463a943914365b291629062)) = box11135_7_gram19_run32 := by decide +kernel

private def box11135_7_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram19_run32.bind (run row11135Orientation.signs 3 0xb25454a3b273))).map Grid.toRows)
private def box11135_7_gram19_run64 : Option (Grid 12) := box11135_7_gram19_run64Rows.map Grid.ofRows
private theorem box11135_7_gram19_run64_eq : (box11135_7_gram19_run32.bind (run row11135Orientation.signs 3 0xb25454a3b273)) = box11135_7_gram19_run64 := by decide +kernel

private theorem box11135_7_gram19_run : box11135_7_gram13_right.bind (run row11135Orientation.signs 67 0xb25454a3b2737263426354b25362436263425342b26172616521b421423061302130b32051203210b198b098b9a7b4a7b2656194ba643264b4637463a943914365b291629062506251426032b261924132414031b4217421432161302130b496b986b386b186639493643264b1836083b07372634263916381637063a6434362326186316031) = box11135_7_gram19_run64 :=
  run_from_eq row11135Orientation.signs 32 35 0xb25454a3b2737263426354b25362436263425342b26172616521b421423061302130b32051203210b198b098b9a7b4a7b2656194ba643264b4637463a943914365b291629062506251426032b261924132414031b4217421432161302130b496b986b386b186639493643264b1836083b07372634263916381637063a6434362326186316031 box11135_7_gram19_run0_eq (run_from_eq row11135Orientation.signs 32 3 0xb25454a3b2737263426354b25362436263425342b26172616521b421423061302130b32051203210b198b098b9a7b4a7b2656194ba643264b4637463a943914365b291629062 box11135_7_gram19_run32_eq (box11135_7_gram19_run64_eq))

def box11135_7_gram19 : Tree 12 := .close 67 0xb25454a3b2737263426354b25362436263425342b26172616521b421423061302130b32051203210b198b098b9a7b4a7b2656194ba643264b4637463a943914365b291629062506251426032b261924132414031b4217421432161302130b496b986b386b186639493643264b1836083b07372634263916381637063a6434362326186316031
private theorem box11135_7_gram19_checked : box11135_7_gram19.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box11135_7_gram19_run (by decide +kernel)

def box11135_7_gram13 : Tree 12 := .split 8 0x32102130321021303210213063943264 3 6 (144162246538562) box11135_7_gram14 box11135_7_gram19
private theorem box11135_7_gram13_checked : box11135_7_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box11135_7_gram13_run box11135_7_gram13_left_eq box11135_7_gram13_right_eq box11135_7_gram14_checked box11135_7_gram19_checked

private def box11135_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_7_gram12_right.bind (run row11135Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11135_7_gram20_run0 : Option (Grid 12) := box11135_7_gram20_run0Rows.map Grid.ofRows
private theorem box11135_7_gram20_run0_eq : (box11135_7_gram12_right.bind (run row11135Orientation.signs 2 0x31203264)) = box11135_7_gram20_run0 := by decide +kernel

private theorem box11135_7_gram20_run : box11135_7_gram12_right.bind (run row11135Orientation.signs 2 0x31203264) = box11135_7_gram20_run0 :=
  box11135_7_gram20_run0_eq

def box11135_7_gram20 : Tree 12 := .close 2 0x31203264
private theorem box11135_7_gram20_checked : box11135_7_gram20.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box11135_7_gram20_run (by decide +kernel)

def box11135_7_gram12 : Tree 12 := .split 2 0xb3864362 3 4 (72231479465669) box11135_7_gram13 box11135_7_gram20
private theorem box11135_7_gram12_checked : box11135_7_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11135_7_gram12_run box11135_7_gram12_left_eq box11135_7_gram12_right_eq box11135_7_gram13_checked box11135_7_gram20_checked

def box11135_7_gram0 : Tree 12 := .split 4 0x85b6b26565b2a042 3 6 (116139792878994) box11135_7_gram1 box11135_7_gram12
private theorem box11135_7_gram0_checked : box11135_7_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_7_start = true :=
  Tree.checkToFrom_split_eq box11135_7_gram0_run box11135_7_gram0_left_eq box11135_7_gram0_right_eq box11135_7_gram1_checked box11135_7_gram12_checked

def box11135_7 : CoherenceTree 12 := .box box11135_7_gram0

theorem box11135_7_checked : box11135_7.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11135_7_gram0)
    box11135_7_start_eq box11135_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
