module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11135 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11135_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11135Pattern row11135Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11135_5_start : Option (Grid 12) := box11135_5_startRows.map Grid.ofRows
private theorem box11135_5_start_eq : (some (angleStart row11135Pattern row11135Cuts (205635062673177, 206004498580110))) = box11135_5_start := by decide +kernel

private def box11135_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_start.bind (run row11135Orientation.signs 1 0xb265))).map Grid.toRows)
private def box11135_5_gram0_run0 : Option (Grid 12) := box11135_5_gram0_run0Rows.map Grid.ofRows
private theorem box11135_5_gram0_run0_eq : (box11135_5_start.bind (run row11135Orientation.signs 1 0xb265)) = box11135_5_gram0_run0 := by decide +kernel

private theorem box11135_5_gram0_run : box11135_5_start.bind (run row11135Orientation.signs 1 0xb265) = box11135_5_gram0_run0 :=
  box11135_5_gram0_run0_eq

private def box11135_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram0_run0 0 0 3 6 (114756288986714) false).map Grid.toRows)
private def box11135_5_gram0_left : Option (Grid 12) := box11135_5_gram0_leftRows.map Grid.ofRows
private theorem box11135_5_gram0_left_eq : splitChild? row11135Orientation.signs box11135_5_gram0_run0 0 0 3 6 (114756288986714) false = box11135_5_gram0_left := by decide +kernel

private def box11135_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram0_run0 0 0 3 6 (114756288986714) true).map Grid.toRows)
private def box11135_5_gram0_right : Option (Grid 12) := box11135_5_gram0_rightRows.map Grid.ofRows
private theorem box11135_5_gram0_right_eq : splitChild? row11135Orientation.signs box11135_5_gram0_run0 0 0 3 6 (114756288986714) true = box11135_5_gram0_right := by decide +kernel

private theorem box11135_5_gram1_run : box11135_5_gram0_left.bind (run row11135Orientation.signs 0 0x0) = box11135_5_gram0_left :=
  run_from_zero row11135Orientation.signs 0 box11135_5_gram0_left

private def box11135_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram0_left 0 0 3 4 (101186307127954) false).map Grid.toRows)
private def box11135_5_gram1_left : Option (Grid 12) := box11135_5_gram1_leftRows.map Grid.ofRows
private theorem box11135_5_gram1_left_eq : splitChild? row11135Orientation.signs box11135_5_gram0_left 0 0 3 4 (101186307127954) false = box11135_5_gram1_left := by decide +kernel

private def box11135_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram0_left 0 0 3 4 (101186307127954) true).map Grid.toRows)
private def box11135_5_gram1_right : Option (Grid 12) := box11135_5_gram1_rightRows.map Grid.ofRows
private theorem box11135_5_gram1_right_eq : splitChild? row11135Orientation.signs box11135_5_gram0_left 0 0 3 4 (101186307127954) true = box11135_5_gram1_right := by decide +kernel

private def box11135_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram1_left.bind (run row11135Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11135_5_gram2_run0 : Option (Grid 12) := box11135_5_gram2_run0Rows.map Grid.ofRows
private theorem box11135_5_gram2_run0_eq : (box11135_5_gram1_left.bind (run row11135Orientation.signs 1 0x3210)) = box11135_5_gram2_run0 := by decide +kernel

private theorem box11135_5_gram2_run : box11135_5_gram1_left.bind (run row11135Orientation.signs 1 0x3210) = box11135_5_gram2_run0 :=
  box11135_5_gram2_run0_eq

private def box11135_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram2_run0 0 0 3 6 (69132184190016) false).map Grid.toRows)
private def box11135_5_gram2_left : Option (Grid 12) := box11135_5_gram2_leftRows.map Grid.ofRows
private theorem box11135_5_gram2_left_eq : splitChild? row11135Orientation.signs box11135_5_gram2_run0 0 0 3 6 (69132184190016) false = box11135_5_gram2_left := by decide +kernel

private def box11135_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram2_run0 0 0 3 6 (69132184190016) true).map Grid.toRows)
private def box11135_5_gram2_right : Option (Grid 12) := box11135_5_gram2_rightRows.map Grid.ofRows
private theorem box11135_5_gram2_right_eq : splitChild? row11135Orientation.signs box11135_5_gram2_run0 0 0 3 6 (69132184190016) true = box11135_5_gram2_right := by decide +kernel

private def box11135_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram2_left.bind (run row11135Orientation.signs 5 0x946393b8b9a7b376ba63))).map Grid.toRows)
private def box11135_5_gram3_run0 : Option (Grid 12) := box11135_5_gram3_run0Rows.map Grid.ofRows
private theorem box11135_5_gram3_run0_eq : (box11135_5_gram2_left.bind (run row11135Orientation.signs 5 0x946393b8b9a7b376ba63)) = box11135_5_gram3_run0 := by decide +kernel

private theorem box11135_5_gram3_run : box11135_5_gram2_left.bind (run row11135Orientation.signs 5 0x946393b8b9a7b376ba63) = box11135_5_gram3_run0 :=
  box11135_5_gram3_run0_eq

def box11135_5_gram3 : Tree 12 := .close 5 0x946393b8b9a7b376ba63
private theorem box11135_5_gram3_checked : box11135_5_gram3.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box11135_5_gram3_run (by decide +kernel)

private def box11135_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram2_right.bind (run row11135Orientation.signs 2 0xb376a673))).map Grid.toRows)
private def box11135_5_gram4_run0 : Option (Grid 12) := box11135_5_gram4_run0Rows.map Grid.ofRows
private theorem box11135_5_gram4_run0_eq : (box11135_5_gram2_right.bind (run row11135Orientation.signs 2 0xb376a673)) = box11135_5_gram4_run0 := by decide +kernel

private theorem box11135_5_gram4_run : box11135_5_gram2_right.bind (run row11135Orientation.signs 2 0xb376a673) = box11135_5_gram4_run0 :=
  box11135_5_gram4_run0_eq

private def box11135_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram4_run0 0 0 3 4 (60084930682820) false).map Grid.toRows)
private def box11135_5_gram4_left : Option (Grid 12) := box11135_5_gram4_leftRows.map Grid.ofRows
private theorem box11135_5_gram4_left_eq : splitChild? row11135Orientation.signs box11135_5_gram4_run0 0 0 3 4 (60084930682820) false = box11135_5_gram4_left := by decide +kernel

private def box11135_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram4_run0 0 0 3 4 (60084930682820) true).map Grid.toRows)
private def box11135_5_gram4_right : Option (Grid 12) := box11135_5_gram4_rightRows.map Grid.ofRows
private theorem box11135_5_gram4_right_eq : splitChild? row11135Orientation.signs box11135_5_gram4_run0 0 0 3 4 (60084930682820) true = box11135_5_gram4_right := by decide +kernel

private def box11135_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram4_left.bind (run row11135Orientation.signs 32 0xa1b2b1a2ba52a142b2612130b6a732b6b176a2b5b2a56394a6b3b2a3ba63b163a643a24393b8b398a3b7b9a7b6a7b3a6a2b56394a964a6b3b183ba63b26393b8b398b9a7b6a7b3a6a964a6b3ba633240b398b9a7b3a69364ba63a64381434031))).map Grid.toRows)
private def box11135_5_gram5_run0 : Option (Grid 12) := box11135_5_gram5_run0Rows.map Grid.ofRows
private theorem box11135_5_gram5_run0_eq : (box11135_5_gram4_left.bind (run row11135Orientation.signs 32 0xa1b2b1a2ba52a142b2612130b6a732b6b176a2b5b2a56394a6b3b2a3ba63b163a643a24393b8b398a3b7b9a7b6a7b3a6a2b56394a964a6b3b183ba63b26393b8b398b9a7b6a7b3a6a964a6b3ba633240b398b9a7b3a69364ba63a64381434031)) = box11135_5_gram5_run0 := by decide +kernel

private def box11135_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram5_run0.bind (run row11135Orientation.signs 16 0xa1b2b1a2ba52a142b2612130b6a732b6b176a2b5b2a56394a6b3b2a3ba63b163))).map Grid.toRows)
private def box11135_5_gram5_run32 : Option (Grid 12) := box11135_5_gram5_run32Rows.map Grid.ofRows
private theorem box11135_5_gram5_run32_eq : (box11135_5_gram5_run0.bind (run row11135Orientation.signs 16 0xa1b2b1a2ba52a142b2612130b6a732b6b176a2b5b2a56394a6b3b2a3ba63b163)) = box11135_5_gram5_run32 := by decide +kernel

private theorem box11135_5_gram5_run : box11135_5_gram4_left.bind (run row11135Orientation.signs 48 0xa1b2b1a2ba52a142b2612130b6a732b6b176a2b5b2a56394a6b3b2a3ba63b163a643a24393b8b398a3b7b9a7b6a7b3a6a2b56394a964a6b3b183ba63b26393b8b398b9a7b6a7b3a6a964a6b3ba633240b398b9a7b3a69364ba63a64381434031) = box11135_5_gram5_run32 :=
  run_from_eq row11135Orientation.signs 32 16 0xa1b2b1a2ba52a142b2612130b6a732b6b176a2b5b2a56394a6b3b2a3ba63b163a643a24393b8b398a3b7b9a7b6a7b3a6a2b56394a964a6b3b183ba63b26393b8b398b9a7b6a7b3a6a964a6b3ba633240b398b9a7b3a69364ba63a64381434031 box11135_5_gram5_run0_eq (box11135_5_gram5_run32_eq)

def box11135_5_gram5 : Tree 12 := .close 48 0xa1b2b1a2ba52a142b2612130b6a732b6b176a2b5b2a56394a6b3b2a3ba63b163a643a24393b8b398a3b7b9a7b6a7b3a6a2b56394a964a6b3b183ba63b26393b8b398b9a7b6a7b3a6a964a6b3ba633240b398b9a7b3a69364ba63a64381434031
private theorem box11135_5_gram5_checked : box11135_5_gram5.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box11135_5_gram5_run (by decide +kernel)

private def box11135_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram4_right.bind (run row11135Orientation.signs 32 0xa273a243a3b2ba32b398b9a7a2b5b265b26365b2ba3272619340b398b9a7ba63b2632143904390626042934093b8b398b9a7b2659264a273ba63426365b2936290626342604260323240b376926442636342324042639243324093644031))).map Grid.toRows)
private def box11135_5_gram6_run0 : Option (Grid 12) := box11135_5_gram6_run0Rows.map Grid.ofRows
private theorem box11135_5_gram6_run0_eq : (box11135_5_gram4_right.bind (run row11135Orientation.signs 32 0xa273a243a3b2ba32b398b9a7a2b5b265b26365b2ba3272619340b398b9a7ba63b2632143904390626042934093b8b398b9a7b2659264a273ba63426365b2936290626342604260323240b376926442636342324042639243324093644031)) = box11135_5_gram6_run0 := by decide +kernel

private def box11135_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram6_run0.bind (run row11135Orientation.signs 15 0xa273a243a3b2ba32b398b9a7a2b5b265b26365b2ba3272619340b398b9a7))).map Grid.toRows)
private def box11135_5_gram6_run32 : Option (Grid 12) := box11135_5_gram6_run32Rows.map Grid.ofRows
private theorem box11135_5_gram6_run32_eq : (box11135_5_gram6_run0.bind (run row11135Orientation.signs 15 0xa273a243a3b2ba32b398b9a7a2b5b265b26365b2ba3272619340b398b9a7)) = box11135_5_gram6_run32 := by decide +kernel

private theorem box11135_5_gram6_run : box11135_5_gram4_right.bind (run row11135Orientation.signs 47 0xa273a243a3b2ba32b398b9a7a2b5b265b26365b2ba3272619340b398b9a7ba63b2632143904390626042934093b8b398b9a7b2659264a273ba63426365b2936290626342604260323240b376926442636342324042639243324093644031) = box11135_5_gram6_run32 :=
  run_from_eq row11135Orientation.signs 32 15 0xa273a243a3b2ba32b398b9a7a2b5b265b26365b2ba3272619340b398b9a7ba63b2632143904390626042934093b8b398b9a7b2659264a273ba63426365b2936290626342604260323240b376926442636342324042639243324093644031 box11135_5_gram6_run0_eq (box11135_5_gram6_run32_eq)

def box11135_5_gram6 : Tree 12 := .close 47 0xa273a243a3b2ba32b398b9a7a2b5b265b26365b2ba3272619340b398b9a7ba63b2632143904390626042934093b8b398b9a7b2659264a273ba63426365b2936290626342604260323240b376926442636342324042639243324093644031
private theorem box11135_5_gram6_checked : box11135_5_gram6.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box11135_5_gram6_run (by decide +kernel)

def box11135_5_gram4 : Tree 12 := .split 2 0xb376a673 3 4 (60084930682820) box11135_5_gram5 box11135_5_gram6
private theorem box11135_5_gram4_checked : box11135_5_gram4.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11135_5_gram4_run box11135_5_gram4_left_eq box11135_5_gram4_right_eq box11135_5_gram5_checked box11135_5_gram6_checked

def box11135_5_gram2 : Tree 12 := .split 1 0x3210 3 6 (69132184190016) box11135_5_gram3 box11135_5_gram4
private theorem box11135_5_gram2_checked : box11135_5_gram2.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11135_5_gram2_run box11135_5_gram2_left_eq box11135_5_gram2_right_eq box11135_5_gram3_checked box11135_5_gram4_checked

private def box11135_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram1_right.bind (run row11135Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11135_5_gram7_run0 : Option (Grid 12) := box11135_5_gram7_run0Rows.map Grid.ofRows
private theorem box11135_5_gram7_run0_eq : (box11135_5_gram1_right.bind (run row11135Orientation.signs 1 0x3041)) = box11135_5_gram7_run0 := by decide +kernel

private theorem box11135_5_gram7_run : box11135_5_gram1_right.bind (run row11135Orientation.signs 1 0x3041) = box11135_5_gram7_run0 :=
  box11135_5_gram7_run0_eq

def box11135_5_gram7 : Tree 12 := .close 1 0x3041
private theorem box11135_5_gram7_checked : box11135_5_gram7.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box11135_5_gram7_run (by decide +kernel)

def box11135_5_gram1 : Tree 12 := .split 0 0x0 3 4 (101186307127954) box11135_5_gram2 box11135_5_gram7
private theorem box11135_5_gram1_checked : box11135_5_gram1.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11135_5_gram1_run box11135_5_gram1_left_eq box11135_5_gram1_right_eq box11135_5_gram2_checked box11135_5_gram7_checked

private def box11135_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram0_right.bind (run row11135Orientation.signs 2 0xb3864361))).map Grid.toRows)
private def box11135_5_gram8_run0 : Option (Grid 12) := box11135_5_gram8_run0Rows.map Grid.ofRows
private theorem box11135_5_gram8_run0_eq : (box11135_5_gram0_right.bind (run row11135Orientation.signs 2 0xb3864361)) = box11135_5_gram8_run0 := by decide +kernel

private theorem box11135_5_gram8_run : box11135_5_gram0_right.bind (run row11135Orientation.signs 2 0xb3864361) = box11135_5_gram8_run0 :=
  box11135_5_gram8_run0_eq

private def box11135_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram8_run0 0 0 3 4 (72054506833049) false).map Grid.toRows)
private def box11135_5_gram8_left : Option (Grid 12) := box11135_5_gram8_leftRows.map Grid.ofRows
private theorem box11135_5_gram8_left_eq : splitChild? row11135Orientation.signs box11135_5_gram8_run0 0 0 3 4 (72054506833049) false = box11135_5_gram8_left := by decide +kernel

private def box11135_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram8_run0 0 0 3 4 (72054506833049) true).map Grid.toRows)
private def box11135_5_gram8_right : Option (Grid 12) := box11135_5_gram8_rightRows.map Grid.ofRows
private theorem box11135_5_gram8_right_eq : splitChild? row11135Orientation.signs box11135_5_gram8_run0 0 0 3 4 (72054506833049) true = box11135_5_gram8_right := by decide +kernel

private def box11135_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram8_left.bind (run row11135Orientation.signs 6 0x321021303210213063943264))).map Grid.toRows)
private def box11135_5_gram9_run0 : Option (Grid 12) := box11135_5_gram9_run0Rows.map Grid.ofRows
private theorem box11135_5_gram9_run0_eq : (box11135_5_gram8_left.bind (run row11135Orientation.signs 6 0x321021303210213063943264)) = box11135_5_gram9_run0 := by decide +kernel

private theorem box11135_5_gram9_run : box11135_5_gram8_left.bind (run row11135Orientation.signs 6 0x321021303210213063943264) = box11135_5_gram9_run0 :=
  box11135_5_gram9_run0_eq

private def box11135_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram9_run0 0 0 3 6 (145108302683306) false).map Grid.toRows)
private def box11135_5_gram9_left : Option (Grid 12) := box11135_5_gram9_leftRows.map Grid.ofRows
private theorem box11135_5_gram9_left_eq : splitChild? row11135Orientation.signs box11135_5_gram9_run0 0 0 3 6 (145108302683306) false = box11135_5_gram9_left := by decide +kernel

private def box11135_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram9_run0 0 0 3 6 (145108302683306) true).map Grid.toRows)
private def box11135_5_gram9_right : Option (Grid 12) := box11135_5_gram9_rightRows.map Grid.ofRows
private theorem box11135_5_gram9_right_eq : splitChild? row11135Orientation.signs box11135_5_gram9_run0 0 0 3 6 (145108302683306) true = box11135_5_gram9_right := by decide +kernel

private theorem box11135_5_gram10_run : box11135_5_gram9_left.bind (run row11135Orientation.signs 0 0x0) = box11135_5_gram9_left :=
  run_from_zero row11135Orientation.signs 0 box11135_5_gram9_left

private def box11135_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram9_left 0 0 3 4 (45519030535367) false).map Grid.toRows)
private def box11135_5_gram10_left : Option (Grid 12) := box11135_5_gram10_leftRows.map Grid.ofRows
private theorem box11135_5_gram10_left_eq : splitChild? row11135Orientation.signs box11135_5_gram9_left 0 0 3 4 (45519030535367) false = box11135_5_gram10_left := by decide +kernel

private def box11135_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram9_left 0 0 3 4 (45519030535367) true).map Grid.toRows)
private def box11135_5_gram10_right : Option (Grid 12) := box11135_5_gram10_rightRows.map Grid.ofRows
private theorem box11135_5_gram10_right_eq : splitChild? row11135Orientation.signs box11135_5_gram9_left 0 0 3 4 (45519030535367) true = box11135_5_gram10_right := by decide +kernel

private def box11135_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram10_left.bind (run row11135Orientation.signs 5 0x74327263a24332404031))).map Grid.toRows)
private def box11135_5_gram11_run0 : Option (Grid 12) := box11135_5_gram11_run0Rows.map Grid.ofRows
private theorem box11135_5_gram11_run0_eq : (box11135_5_gram10_left.bind (run row11135Orientation.signs 5 0x74327263a24332404031)) = box11135_5_gram11_run0 := by decide +kernel

private theorem box11135_5_gram11_run : box11135_5_gram10_left.bind (run row11135Orientation.signs 5 0x74327263a24332404031) = box11135_5_gram11_run0 :=
  box11135_5_gram11_run0_eq

private def box11135_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram11_run0 0 0 3 6 (129932295835010) false).map Grid.toRows)
private def box11135_5_gram11_left : Option (Grid 12) := box11135_5_gram11_leftRows.map Grid.ofRows
private theorem box11135_5_gram11_left_eq : splitChild? row11135Orientation.signs box11135_5_gram11_run0 0 0 3 6 (129932295835010) false = box11135_5_gram11_left := by decide +kernel

private def box11135_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram11_run0 0 0 3 6 (129932295835010) true).map Grid.toRows)
private def box11135_5_gram11_right : Option (Grid 12) := box11135_5_gram11_rightRows.map Grid.ofRows
private theorem box11135_5_gram11_right_eq : splitChild? row11135Orientation.signs box11135_5_gram11_run0 0 0 3 6 (129932295835010) true = box11135_5_gram11_right := by decide +kernel

private def box11135_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram11_left.bind (run row11135Orientation.signs 26 0xb1a2ba52a142b132b2612130b398b9a7b6a732b6a2b5b2a5b183ba63b243b143b342b398b9a7b4a7a9649364ba6374638163a643))).map Grid.toRows)
private def box11135_5_gram12_run0 : Option (Grid 12) := box11135_5_gram12_run0Rows.map Grid.ofRows
private theorem box11135_5_gram12_run0_eq : (box11135_5_gram11_left.bind (run row11135Orientation.signs 26 0xb1a2ba52a142b132b2612130b398b9a7b6a732b6a2b5b2a5b183ba63b243b143b342b398b9a7b4a7a9649364ba6374638163a643)) = box11135_5_gram12_run0 := by decide +kernel

private theorem box11135_5_gram12_run : box11135_5_gram11_left.bind (run row11135Orientation.signs 26 0xb1a2ba52a142b132b2612130b398b9a7b6a732b6a2b5b2a5b183ba63b243b143b342b398b9a7b4a7a9649364ba6374638163a643) = box11135_5_gram12_run0 :=
  box11135_5_gram12_run0_eq

def box11135_5_gram12 : Tree 12 := .close 26 0xb1a2ba52a142b132b2612130b398b9a7b6a732b6a2b5b2a5b183ba63b243b143b342b398b9a7b4a7a9649364ba6374638163a643
private theorem box11135_5_gram12_checked : box11135_5_gram12.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box11135_5_gram12_run (by decide +kernel)

private def box11135_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram11_right.bind (run row11135Orientation.signs 17 0x3210619453629162b26121303210b183924365b22130b38693645364326484638163))).map Grid.toRows)
private def box11135_5_gram13_run0 : Option (Grid 12) := box11135_5_gram13_run0Rows.map Grid.ofRows
private theorem box11135_5_gram13_run0_eq : (box11135_5_gram11_right.bind (run row11135Orientation.signs 17 0x3210619453629162b26121303210b183924365b22130b38693645364326484638163)) = box11135_5_gram13_run0 := by decide +kernel

private theorem box11135_5_gram13_run : box11135_5_gram11_right.bind (run row11135Orientation.signs 17 0x3210619453629162b26121303210b183924365b22130b38693645364326484638163) = box11135_5_gram13_run0 :=
  box11135_5_gram13_run0_eq

private def box11135_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram13_run0 0 0 3 4 (32251292386526) false).map Grid.toRows)
private def box11135_5_gram13_left : Option (Grid 12) := box11135_5_gram13_leftRows.map Grid.ofRows
private theorem box11135_5_gram13_left_eq : splitChild? row11135Orientation.signs box11135_5_gram13_run0 0 0 3 4 (32251292386526) false = box11135_5_gram13_left := by decide +kernel

private def box11135_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11135Orientation.signs box11135_5_gram13_run0 0 0 3 4 (32251292386526) true).map Grid.toRows)
private def box11135_5_gram13_right : Option (Grid 12) := box11135_5_gram13_rightRows.map Grid.ofRows
private theorem box11135_5_gram13_right_eq : splitChild? row11135Orientation.signs box11135_5_gram13_run0 0 0 3 4 (32251292386526) true = box11135_5_gram13_right := by decide +kernel

private def box11135_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram13_left.bind (run row11135Orientation.signs 32 0x321021b7b25454a3b1837263b3425342b142b4212130b498b198b9a7b4a7b1a6b986b2a53264a16454a3b183ba637463546342638163a943a6438643a243a1438431))).map Grid.toRows)
private def box11135_5_gram14_run0 : Option (Grid 12) := box11135_5_gram14_run0Rows.map Grid.ofRows
private theorem box11135_5_gram14_run0_eq : (box11135_5_gram13_left.bind (run row11135Orientation.signs 32 0x321021b7b25454a3b1837263b3425342b142b4212130b498b198b9a7b4a7b1a6b986b2a53264a16454a3b183ba637463546342638163a943a6438643a243a1438431)) = box11135_5_gram14_run0 := by decide +kernel

private def box11135_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram14_run0.bind (run row11135Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11135_5_gram14_run32 : Option (Grid 12) := box11135_5_gram14_run32Rows.map Grid.ofRows
private theorem box11135_5_gram14_run32_eq : (box11135_5_gram14_run0.bind (run row11135Orientation.signs 1 0x3210)) = box11135_5_gram14_run32 := by decide +kernel

private theorem box11135_5_gram14_run : box11135_5_gram13_left.bind (run row11135Orientation.signs 33 0x321021b7b25454a3b1837263b3425342b142b4212130b498b198b9a7b4a7b1a6b986b2a53264a16454a3b183ba637463546342638163a943a6438643a243a1438431) = box11135_5_gram14_run32 :=
  run_from_eq row11135Orientation.signs 32 1 0x321021b7b25454a3b1837263b3425342b142b4212130b498b198b9a7b4a7b1a6b986b2a53264a16454a3b183ba637463546342638163a943a6438643a243a1438431 box11135_5_gram14_run0_eq (box11135_5_gram14_run32_eq)

def box11135_5_gram14 : Tree 12 := .close 33 0x321021b7b25454a3b1837263b3425342b142b4212130b498b198b9a7b4a7b1a6b986b2a53264a16454a3b183ba637463546342638163a943a6438643a243a1438431
private theorem box11135_5_gram14_checked : box11135_5_gram14.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box11135_5_gram14_run (by decide +kernel)

private def box11135_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram13_right.bind (run row11135Orientation.signs 1 0x3241))).map Grid.toRows)
private def box11135_5_gram15_run0 : Option (Grid 12) := box11135_5_gram15_run0Rows.map Grid.ofRows
private theorem box11135_5_gram15_run0_eq : (box11135_5_gram13_right.bind (run row11135Orientation.signs 1 0x3241)) = box11135_5_gram15_run0 := by decide +kernel

private theorem box11135_5_gram15_run : box11135_5_gram13_right.bind (run row11135Orientation.signs 1 0x3241) = box11135_5_gram15_run0 :=
  box11135_5_gram15_run0_eq

def box11135_5_gram15 : Tree 12 := .close 1 0x3241
private theorem box11135_5_gram15_checked : box11135_5_gram15.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box11135_5_gram15_run (by decide +kernel)

def box11135_5_gram13 : Tree 12 := .split 17 0x3210619453629162b26121303210b183924365b22130b38693645364326484638163 3 4 (32251292386526) box11135_5_gram14 box11135_5_gram15
private theorem box11135_5_gram13_checked : box11135_5_gram13.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box11135_5_gram13_run box11135_5_gram13_left_eq box11135_5_gram13_right_eq box11135_5_gram14_checked box11135_5_gram15_checked

def box11135_5_gram11 : Tree 12 := .split 5 0x74327263a24332404031 3 6 (129932295835010) box11135_5_gram12 box11135_5_gram13
private theorem box11135_5_gram11_checked : box11135_5_gram11.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box11135_5_gram11_run box11135_5_gram11_left_eq box11135_5_gram11_right_eq box11135_5_gram12_checked box11135_5_gram13_checked

private def box11135_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11135_5_gram16_run0 : Option (Grid 12) := box11135_5_gram16_run0Rows.map Grid.ofRows
private theorem box11135_5_gram16_run0_eq : (box11135_5_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031)) = box11135_5_gram16_run0 := by decide +kernel

private theorem box11135_5_gram16_run : box11135_5_gram10_right.bind (run row11135Orientation.signs 3 0x432032644031) = box11135_5_gram16_run0 :=
  box11135_5_gram16_run0_eq

def box11135_5_gram16 : Tree 12 := .close 3 0x432032644031
private theorem box11135_5_gram16_checked : box11135_5_gram16.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box11135_5_gram16_run (by decide +kernel)

def box11135_5_gram10 : Tree 12 := .split 0 0x0 3 4 (45519030535367) box11135_5_gram11 box11135_5_gram16
private theorem box11135_5_gram10_checked : box11135_5_gram10.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box11135_5_gram10_run box11135_5_gram10_left_eq box11135_5_gram10_right_eq box11135_5_gram11_checked box11135_5_gram16_checked

private def box11135_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram9_right.bind (run row11135Orientation.signs 32 0xb25454a3426354b25362436263425342b2616521b42142306130213051203210b4a7b186b26586946194ba643264b48365b2ba729162506251426032b261924132414031b421742143212130b4968496b986b386b18663943264b18360838463726391638163a643436232618631))).map Grid.toRows)
private def box11135_5_gram17_run0 : Option (Grid 12) := box11135_5_gram17_run0Rows.map Grid.ofRows
private theorem box11135_5_gram17_run0_eq : (box11135_5_gram9_right.bind (run row11135Orientation.signs 32 0xb25454a3426354b25362436263425342b2616521b42142306130213051203210b4a7b186b26586946194ba643264b48365b2ba729162506251426032b261924132414031b421742143212130b4968496b986b386b18663943264b18360838463726391638163a643436232618631)) = box11135_5_gram17_run0 := by decide +kernel

private def box11135_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram17_run0.bind (run row11135Orientation.signs 23 0xb25454a3426354b25362436263425342b2616521b42142306130213051203210b4a7b186b26586946194ba643264))).map Grid.toRows)
private def box11135_5_gram17_run32 : Option (Grid 12) := box11135_5_gram17_run32Rows.map Grid.ofRows
private theorem box11135_5_gram17_run32_eq : (box11135_5_gram17_run0.bind (run row11135Orientation.signs 23 0xb25454a3426354b25362436263425342b2616521b42142306130213051203210b4a7b186b26586946194ba643264)) = box11135_5_gram17_run32 := by decide +kernel

private theorem box11135_5_gram17_run : box11135_5_gram9_right.bind (run row11135Orientation.signs 55 0xb25454a3426354b25362436263425342b2616521b42142306130213051203210b4a7b186b26586946194ba643264b48365b2ba729162506251426032b261924132414031b421742143212130b4968496b986b386b18663943264b18360838463726391638163a643436232618631) = box11135_5_gram17_run32 :=
  run_from_eq row11135Orientation.signs 32 23 0xb25454a3426354b25362436263425342b2616521b42142306130213051203210b4a7b186b26586946194ba643264b48365b2ba729162506251426032b261924132414031b421742143212130b4968496b986b386b18663943264b18360838463726391638163a643436232618631 box11135_5_gram17_run0_eq (box11135_5_gram17_run32_eq)

def box11135_5_gram17 : Tree 12 := .close 55 0xb25454a3426354b25362436263425342b2616521b42142306130213051203210b4a7b186b26586946194ba643264b48365b2ba729162506251426032b261924132414031b421742143212130b4968496b986b386b18663943264b18360838463726391638163a643436232618631
private theorem box11135_5_gram17_checked : box11135_5_gram17.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box11135_5_gram17_run (by decide +kernel)

def box11135_5_gram9 : Tree 12 := .split 6 0x321021303210213063943264 3 6 (145108302683306) box11135_5_gram10 box11135_5_gram17
private theorem box11135_5_gram9_checked : box11135_5_gram9.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box11135_5_gram9_run box11135_5_gram9_left_eq box11135_5_gram9_right_eq box11135_5_gram10_checked box11135_5_gram17_checked

private def box11135_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11135_5_gram8_right.bind (run row11135Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11135_5_gram18_run0 : Option (Grid 12) := box11135_5_gram18_run0Rows.map Grid.ofRows
private theorem box11135_5_gram18_run0_eq : (box11135_5_gram8_right.bind (run row11135Orientation.signs 2 0x31203264)) = box11135_5_gram18_run0 := by decide +kernel

private theorem box11135_5_gram18_run : box11135_5_gram8_right.bind (run row11135Orientation.signs 2 0x31203264) = box11135_5_gram18_run0 :=
  box11135_5_gram18_run0_eq

def box11135_5_gram18 : Tree 12 := .close 2 0x31203264
private theorem box11135_5_gram18_checked : box11135_5_gram18.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box11135_5_gram18_run (by decide +kernel)

def box11135_5_gram8 : Tree 12 := .split 2 0xb3864361 3 4 (72054506833049) box11135_5_gram9 box11135_5_gram18
private theorem box11135_5_gram8_checked : box11135_5_gram8.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11135_5_gram8_run box11135_5_gram8_left_eq box11135_5_gram8_right_eq box11135_5_gram9_checked box11135_5_gram18_checked

def box11135_5_gram0 : Tree 12 := .split 1 0xb265 3 6 (114756288986714) box11135_5_gram1 box11135_5_gram8
private theorem box11135_5_gram0_checked : box11135_5_gram0.checkToFrom row11135Orientation.signs (fun _ => false) box11135_5_start = true :=
  Tree.checkToFrom_split_eq box11135_5_gram0_run box11135_5_gram0_left_eq box11135_5_gram0_right_eq box11135_5_gram1_checked box11135_5_gram8_checked

def box11135_5 : CoherenceTree 12 := .box box11135_5_gram0

theorem box11135_5_checked : box11135_5.withAngles row11135Pattern row11135Orientation.signs row11135Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11135Pattern) (s := row11135Orientation.signs) (cuts := row11135Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11135_5_gram0)
    box11135_5_start_eq box11135_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
