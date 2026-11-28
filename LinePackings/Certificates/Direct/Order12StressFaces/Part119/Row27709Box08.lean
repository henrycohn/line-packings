module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27709Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27709 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27709_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27709Pattern row27709Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27709_8_start : Option (Grid 12) := box27709_8_startRows.map Grid.ofRows
private theorem box27709_8_start_eq : (some (angleStart row27709Pattern row27709Cuts (208221114021707, 208590549928640))) = box27709_8_start := by decide +kernel

private def box27709_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_start.bind (run row27709Orientation.signs 20 0xb296b1a5321092b6b296a1b5b1a52130321092b6b2962130321092b6b29621303210918398535481))).map Grid.toRows)
private def box27709_8_gram0_run0 : Option (Grid 12) := box27709_8_gram0_run0Rows.map Grid.ofRows
private theorem box27709_8_gram0_run0_eq : (box27709_8_start.bind (run row27709Orientation.signs 20 0xb296b1a5321092b6b296a1b5b1a52130321092b6b2962130321092b6b29621303210918398535481)) = box27709_8_gram0_run0 := by decide +kernel

private theorem box27709_8_gram0_run : box27709_8_start.bind (run row27709Orientation.signs 20 0xb296b1a5321092b6b296a1b5b1a52130321092b6b2962130321092b6b29621303210918398535481) = box27709_8_gram0_run0 :=
  box27709_8_gram0_run0_eq

private def box27709_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram0_run0 0 0 1 9 (129444576057582) false).map Grid.toRows)
private def box27709_8_gram0_left : Option (Grid 12) := box27709_8_gram0_leftRows.map Grid.ofRows
private theorem box27709_8_gram0_left_eq : splitChild? row27709Orientation.signs box27709_8_gram0_run0 0 0 1 9 (129444576057582) false = box27709_8_gram0_left := by decide +kernel

private def box27709_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram0_run0 0 0 1 9 (129444576057582) true).map Grid.toRows)
private def box27709_8_gram0_right : Option (Grid 12) := box27709_8_gram0_rightRows.map Grid.ofRows
private theorem box27709_8_gram0_right_eq : splitChild? row27709Orientation.signs box27709_8_gram0_run0 0 0 1 9 (129444576057582) true = box27709_8_gram0_right := by decide +kernel

private def box27709_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram0_left.bind (run row27709Orientation.signs 2 0x43818193))).map Grid.toRows)
private def box27709_8_gram1_run0 : Option (Grid 12) := box27709_8_gram1_run0Rows.map Grid.ofRows
private theorem box27709_8_gram1_run0_eq : (box27709_8_gram0_left.bind (run row27709Orientation.signs 2 0x43818193)) = box27709_8_gram1_run0 := by decide +kernel

private theorem box27709_8_gram1_run : box27709_8_gram0_left.bind (run row27709Orientation.signs 2 0x43818193) = box27709_8_gram1_run0 :=
  box27709_8_gram1_run0_eq

private def box27709_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram1_run0 0 0 1 11 (90789704669464) false).map Grid.toRows)
private def box27709_8_gram1_left : Option (Grid 12) := box27709_8_gram1_leftRows.map Grid.ofRows
private theorem box27709_8_gram1_left_eq : splitChild? row27709Orientation.signs box27709_8_gram1_run0 0 0 1 11 (90789704669464) false = box27709_8_gram1_left := by decide +kernel

private def box27709_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram1_run0 0 0 1 11 (90789704669464) true).map Grid.toRows)
private def box27709_8_gram1_right : Option (Grid 12) := box27709_8_gram1_rightRows.map Grid.ofRows
private theorem box27709_8_gram1_right_eq : splitChild? row27709Orientation.signs box27709_8_gram1_run0 0 0 1 11 (90789704669464) true = box27709_8_gram1_right := by decide +kernel

private theorem box27709_8_gram2_run : box27709_8_gram1_left.bind (run row27709Orientation.signs 0 0x0) = box27709_8_gram1_left :=
  run_from_zero row27709Orientation.signs 0 box27709_8_gram1_left

private def box27709_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram1_left 0 0 1 9 (92326705675926) false).map Grid.toRows)
private def box27709_8_gram2_left : Option (Grid 12) := box27709_8_gram2_leftRows.map Grid.ofRows
private theorem box27709_8_gram2_left_eq : splitChild? row27709Orientation.signs box27709_8_gram1_left 0 0 1 9 (92326705675926) false = box27709_8_gram2_left := by decide +kernel

private def box27709_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram1_left 0 0 1 9 (92326705675926) true).map Grid.toRows)
private def box27709_8_gram2_right : Option (Grid 12) := box27709_8_gram2_rightRows.map Grid.ofRows
private theorem box27709_8_gram2_right_eq : splitChild? row27709Orientation.signs box27709_8_gram1_left 0 0 1 9 (92326705675926) true = box27709_8_gram2_right := by decide +kernel

private def box27709_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831))).map Grid.toRows)
private def box27709_8_gram3_run0 : Option (Grid 12) := box27709_8_gram3_run0Rows.map Grid.ofRows
private theorem box27709_8_gram3_run0_eq : (box27709_8_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831)) = box27709_8_gram3_run0 := by decide +kernel

private theorem box27709_8_gram3_run : box27709_8_gram2_left.bind (run row27709Orientation.signs 3 0x985198419831) = box27709_8_gram3_run0 :=
  box27709_8_gram3_run0_eq

def box27709_8_gram3 : Tree 12 := .close 3 0x985198419831
private theorem box27709_8_gram3_checked : box27709_8_gram3.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27709_8_gram3_run (by decide +kernel)

private def box27709_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram2_right.bind (run row27709Orientation.signs 10 0x2130321021303210213032a6a387738443919031))).map Grid.toRows)
private def box27709_8_gram4_run0 : Option (Grid 12) := box27709_8_gram4_run0Rows.map Grid.ofRows
private theorem box27709_8_gram4_run0_eq : (box27709_8_gram2_right.bind (run row27709Orientation.signs 10 0x2130321021303210213032a6a387738443919031)) = box27709_8_gram4_run0 := by decide +kernel

private theorem box27709_8_gram4_run : box27709_8_gram2_right.bind (run row27709Orientation.signs 10 0x2130321021303210213032a6a387738443919031) = box27709_8_gram4_run0 :=
  box27709_8_gram4_run0_eq

private def box27709_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram4_run0 0 0 1 11 (58688933076961) false).map Grid.toRows)
private def box27709_8_gram4_left : Option (Grid 12) := box27709_8_gram4_leftRows.map Grid.ofRows
private theorem box27709_8_gram4_left_eq : splitChild? row27709Orientation.signs box27709_8_gram4_run0 0 0 1 11 (58688933076961) false = box27709_8_gram4_left := by decide +kernel

private def box27709_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram4_run0 0 0 1 11 (58688933076961) true).map Grid.toRows)
private def box27709_8_gram4_right : Option (Grid 12) := box27709_8_gram4_rightRows.map Grid.ofRows
private theorem box27709_8_gram4_right_eq : splitChild? row27709Orientation.signs box27709_8_gram4_run0 0 0 1 11 (58688933076961) true = box27709_8_gram4_right := by decide +kernel

private def box27709_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram4_left.bind (run row27709Orientation.signs 24 0xb1a5b192a192a972913292b1b2912190321092b6b296b2a1219092b6b296b2a1219092b6b296b2a1219092b6b2a1a1b5))).map Grid.toRows)
private def box27709_8_gram5_run0 : Option (Grid 12) := box27709_8_gram5_run0Rows.map Grid.ofRows
private theorem box27709_8_gram5_run0_eq : (box27709_8_gram4_left.bind (run row27709Orientation.signs 24 0xb1a5b192a192a972913292b1b2912190321092b6b296b2a1219092b6b296b2a1219092b6b296b2a1219092b6b2a1a1b5)) = box27709_8_gram5_run0 := by decide +kernel

private theorem box27709_8_gram5_run : box27709_8_gram4_left.bind (run row27709Orientation.signs 24 0xb1a5b192a192a972913292b1b2912190321092b6b296b2a1219092b6b296b2a1219092b6b296b2a1219092b6b2a1a1b5) = box27709_8_gram5_run0 :=
  box27709_8_gram5_run0_eq

def box27709_8_gram5 : Tree 12 := .close 24 0xb1a5b192a192a972913292b1b2912190321092b6b296b2a1219092b6b296b2a1219092b6b296b2a1219092b6b2a1a1b5
private theorem box27709_8_gram5_checked : box27709_8_gram5.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27709_8_gram5_run (by decide +kernel)

private def box27709_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram4_right.bind (run row27709Orientation.signs 11 0xb962b2a192a1a281a94121a792b6b2a182a171a8a1b5))).map Grid.toRows)
private def box27709_8_gram6_run0 : Option (Grid 12) := box27709_8_gram6_run0Rows.map Grid.ofRows
private theorem box27709_8_gram6_run0_eq : (box27709_8_gram4_right.bind (run row27709Orientation.signs 11 0xb962b2a192a1a281a94121a792b6b2a182a171a8a1b5)) = box27709_8_gram6_run0 := by decide +kernel

private theorem box27709_8_gram6_run : box27709_8_gram4_right.bind (run row27709Orientation.signs 11 0xb962b2a192a1a281a94121a792b6b2a182a171a8a1b5) = box27709_8_gram6_run0 :=
  box27709_8_gram6_run0_eq

def box27709_8_gram6 : Tree 12 := .close 11 0xb962b2a192a1a281a94121a792b6b2a182a171a8a1b5
private theorem box27709_8_gram6_checked : box27709_8_gram6.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box27709_8_gram6_run (by decide +kernel)

def box27709_8_gram4 : Tree 12 := .split 10 0x2130321021303210213032a6a387738443919031 1 11 (58688933076961) box27709_8_gram5 box27709_8_gram6
private theorem box27709_8_gram4_checked : box27709_8_gram4.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27709_8_gram4_run box27709_8_gram4_left_eq box27709_8_gram4_right_eq box27709_8_gram5_checked box27709_8_gram6_checked

def box27709_8_gram2 : Tree 12 := .split 0 0x0 1 9 (92326705675926) box27709_8_gram3 box27709_8_gram4
private theorem box27709_8_gram2_checked : box27709_8_gram2.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27709_8_gram2_run box27709_8_gram2_left_eq box27709_8_gram2_right_eq box27709_8_gram3_checked box27709_8_gram4_checked

private def box27709_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram1_right.bind (run row27709Orientation.signs 5 0x81baa1b5b184b851b841))).map Grid.toRows)
private def box27709_8_gram7_run0 : Option (Grid 12) := box27709_8_gram7_run0Rows.map Grid.ofRows
private theorem box27709_8_gram7_run0_eq : (box27709_8_gram1_right.bind (run row27709Orientation.signs 5 0x81baa1b5b184b851b841)) = box27709_8_gram7_run0 := by decide +kernel

private theorem box27709_8_gram7_run : box27709_8_gram1_right.bind (run row27709Orientation.signs 5 0x81baa1b5b184b851b841) = box27709_8_gram7_run0 :=
  box27709_8_gram7_run0_eq

def box27709_8_gram7 : Tree 12 := .close 5 0x81baa1b5b184b851b841
private theorem box27709_8_gram7_checked : box27709_8_gram7.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27709_8_gram7_run (by decide +kernel)

def box27709_8_gram1 : Tree 12 := .split 2 0x43818193 1 11 (90789704669464) box27709_8_gram2 box27709_8_gram7
private theorem box27709_8_gram1_checked : box27709_8_gram1.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27709_8_gram1_run box27709_8_gram1_left_eq box27709_8_gram1_right_eq box27709_8_gram2_checked box27709_8_gram7_checked

private def box27709_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram0_right.bind (run row27709Orientation.signs 1 0xb194))).map Grid.toRows)
private def box27709_8_gram8_run0 : Option (Grid 12) := box27709_8_gram8_run0Rows.map Grid.ofRows
private theorem box27709_8_gram8_run0_eq : (box27709_8_gram0_right.bind (run row27709Orientation.signs 1 0xb194)) = box27709_8_gram8_run0 := by decide +kernel

private theorem box27709_8_gram8_run : box27709_8_gram0_right.bind (run row27709Orientation.signs 1 0xb194) = box27709_8_gram8_run0 :=
  box27709_8_gram8_run0_eq

private def box27709_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram8_run0 0 0 1 11 (71835779199544) false).map Grid.toRows)
private def box27709_8_gram8_left : Option (Grid 12) := box27709_8_gram8_leftRows.map Grid.ofRows
private theorem box27709_8_gram8_left_eq : splitChild? row27709Orientation.signs box27709_8_gram8_run0 0 0 1 11 (71835779199544) false = box27709_8_gram8_left := by decide +kernel

private def box27709_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram8_run0 0 0 1 11 (71835779199544) true).map Grid.toRows)
private def box27709_8_gram8_right : Option (Grid 12) := box27709_8_gram8_rightRows.map Grid.ofRows
private theorem box27709_8_gram8_right_eq : splitChild? row27709Orientation.signs box27709_8_gram8_run0 0 0 1 11 (71835779199544) true = box27709_8_gram8_right := by decide +kernel

private theorem box27709_8_gram9_run : box27709_8_gram8_left.bind (run row27709Orientation.signs 0 0x0) = box27709_8_gram8_left :=
  run_from_zero row27709Orientation.signs 0 box27709_8_gram8_left

private def box27709_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram8_left 0 0 1 9 (166562446439238) false).map Grid.toRows)
private def box27709_8_gram9_left : Option (Grid 12) := box27709_8_gram9_leftRows.map Grid.ofRows
private theorem box27709_8_gram9_left_eq : splitChild? row27709Orientation.signs box27709_8_gram8_left 0 0 1 9 (166562446439238) false = box27709_8_gram9_left := by decide +kernel

private def box27709_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram8_left 0 0 1 9 (166562446439238) true).map Grid.toRows)
private def box27709_8_gram9_right : Option (Grid 12) := box27709_8_gram9_rightRows.map Grid.ofRows
private theorem box27709_8_gram9_right_eq : splitChild? row27709Orientation.signs box27709_8_gram8_left 0 0 1 9 (166562446439238) true = box27709_8_gram9_right := by decide +kernel

private theorem box27709_8_gram10_run : box27709_8_gram9_left.bind (run row27709Orientation.signs 0 0x0) = box27709_8_gram9_left :=
  run_from_zero row27709Orientation.signs 0 box27709_8_gram9_left

private def box27709_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram9_left 0 0 1 11 (49211970342001) false).map Grid.toRows)
private def box27709_8_gram10_left : Option (Grid 12) := box27709_8_gram10_leftRows.map Grid.ofRows
private theorem box27709_8_gram10_left_eq : splitChild? row27709Orientation.signs box27709_8_gram9_left 0 0 1 11 (49211970342001) false = box27709_8_gram10_left := by decide +kernel

private def box27709_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram9_left 0 0 1 11 (49211970342001) true).map Grid.toRows)
private def box27709_8_gram10_right : Option (Grid 12) := box27709_8_gram10_rightRows.map Grid.ofRows
private theorem box27709_8_gram10_right_eq : splitChild? row27709Orientation.signs box27709_8_gram9_left 0 0 1 11 (49211970342001) true = box27709_8_gram10_right := by decide +kernel

private def box27709_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram10_left.bind (run row27709Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27709_8_gram11_run0 : Option (Grid 12) := box27709_8_gram11_run0Rows.map Grid.ofRows
private theorem box27709_8_gram11_run0_eq : (box27709_8_gram10_left.bind (run row27709Orientation.signs 1 0xa1b5)) = box27709_8_gram11_run0 := by decide +kernel

private theorem box27709_8_gram11_run : box27709_8_gram10_left.bind (run row27709Orientation.signs 1 0xa1b5) = box27709_8_gram11_run0 :=
  box27709_8_gram11_run0_eq

private def box27709_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram11_run0 0 0 1 9 (148003511248410) false).map Grid.toRows)
private def box27709_8_gram11_left : Option (Grid 12) := box27709_8_gram11_leftRows.map Grid.ofRows
private theorem box27709_8_gram11_left_eq : splitChild? row27709Orientation.signs box27709_8_gram11_run0 0 0 1 9 (148003511248410) false = box27709_8_gram11_left := by decide +kernel

private def box27709_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram11_run0 0 0 1 9 (148003511248410) true).map Grid.toRows)
private def box27709_8_gram11_right : Option (Grid 12) := box27709_8_gram11_rightRows.map Grid.ofRows
private theorem box27709_8_gram11_right_eq : splitChild? row27709Orientation.signs box27709_8_gram11_run0 0 0 1 9 (148003511248410) true = box27709_8_gram11_right := by decide +kernel

private def box27709_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram11_left.bind (run row27709Orientation.signs 32 0xa2b1b2a1b2612130321061b921b66194b2a132916431219092b6b29661a2b2a1219092b6b296b2a12130321092b6b2a121303210213032a6619464b3b34161b9a387738443919031))).map Grid.toRows)
private def box27709_8_gram12_run0 : Option (Grid 12) := box27709_8_gram12_run0Rows.map Grid.ofRows
private theorem box27709_8_gram12_run0_eq : (box27709_8_gram11_left.bind (run row27709Orientation.signs 32 0xa2b1b2a1b2612130321061b921b66194b2a132916431219092b6b29661a2b2a1219092b6b296b2a12130321092b6b2a121303210213032a6619464b3b34161b9a387738443919031)) = box27709_8_gram12_run0 := by decide +kernel

private def box27709_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram12_run0.bind (run row27709Orientation.signs 4 0xa2b1b2a1b2612130))).map Grid.toRows)
private def box27709_8_gram12_run32 : Option (Grid 12) := box27709_8_gram12_run32Rows.map Grid.ofRows
private theorem box27709_8_gram12_run32_eq : (box27709_8_gram12_run0.bind (run row27709Orientation.signs 4 0xa2b1b2a1b2612130)) = box27709_8_gram12_run32 := by decide +kernel

private theorem box27709_8_gram12_run : box27709_8_gram11_left.bind (run row27709Orientation.signs 36 0xa2b1b2a1b2612130321061b921b66194b2a132916431219092b6b29661a2b2a1219092b6b296b2a12130321092b6b2a121303210213032a6619464b3b34161b9a387738443919031) = box27709_8_gram12_run32 :=
  run_from_eq row27709Orientation.signs 32 4 0xa2b1b2a1b2612130321061b921b66194b2a132916431219092b6b29661a2b2a1219092b6b296b2a12130321092b6b2a121303210213032a6619464b3b34161b9a387738443919031 box27709_8_gram12_run0_eq (box27709_8_gram12_run32_eq)

def box27709_8_gram12 : Tree 12 := .close 36 0xa2b1b2a1b2612130321061b921b66194b2a132916431219092b6b29661a2b2a1219092b6b296b2a12130321092b6b2a121303210213032a6619464b3b34161b9a387738443919031
private theorem box27709_8_gram12_checked : box27709_8_gram12.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box27709_8_gram12_run (by decide +kernel)

private def box27709_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram11_right.bind (run row27709Orientation.signs 6 0x619464b3b34161b943919031))).map Grid.toRows)
private def box27709_8_gram13_run0 : Option (Grid 12) := box27709_8_gram13_run0Rows.map Grid.ofRows
private theorem box27709_8_gram13_run0_eq : (box27709_8_gram11_right.bind (run row27709Orientation.signs 6 0x619464b3b34161b943919031)) = box27709_8_gram13_run0 := by decide +kernel

private theorem box27709_8_gram13_run : box27709_8_gram11_right.bind (run row27709Orientation.signs 6 0x619464b3b34161b943919031) = box27709_8_gram13_run0 :=
  box27709_8_gram13_run0_eq

private def box27709_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram13_run0 0 0 1 11 (37900065913229) false).map Grid.toRows)
private def box27709_8_gram13_left : Option (Grid 12) := box27709_8_gram13_leftRows.map Grid.ofRows
private theorem box27709_8_gram13_left_eq : splitChild? row27709Orientation.signs box27709_8_gram13_run0 0 0 1 11 (37900065913229) false = box27709_8_gram13_left := by decide +kernel

private def box27709_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram13_run0 0 0 1 11 (37900065913229) true).map Grid.toRows)
private def box27709_8_gram13_right : Option (Grid 12) := box27709_8_gram13_rightRows.map Grid.ofRows
private theorem box27709_8_gram13_right_eq : splitChild? row27709Orientation.signs box27709_8_gram13_run0 0 0 1 11 (37900065913229) true = box27709_8_gram13_right := by decide +kernel

private def box27709_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram13_left.bind (run row27709Orientation.signs 28 0x9132329192312130321032b992b6b2a1b261219092b6619464b1b2a1b2612130321032a6619464b1a361216061b9a1b56194609464b1b341))).map Grid.toRows)
private def box27709_8_gram14_run0 : Option (Grid 12) := box27709_8_gram14_run0Rows.map Grid.ofRows
private theorem box27709_8_gram14_run0_eq : (box27709_8_gram13_left.bind (run row27709Orientation.signs 28 0x9132329192312130321032b992b6b2a1b261219092b6619464b1b2a1b2612130321032a6619464b1a361216061b9a1b56194609464b1b341)) = box27709_8_gram14_run0 := by decide +kernel

private theorem box27709_8_gram14_run : box27709_8_gram13_left.bind (run row27709Orientation.signs 28 0x9132329192312130321032b992b6b2a1b261219092b6619464b1b2a1b2612130321032a6619464b1a361216061b9a1b56194609464b1b341) = box27709_8_gram14_run0 :=
  box27709_8_gram14_run0_eq

def box27709_8_gram14 : Tree 12 := .close 28 0x9132329192312130321032b992b6b2a1b261219092b6619464b1b2a1b2612130321032a6619464b1a361216061b9a1b56194609464b1b341
private theorem box27709_8_gram14_checked : box27709_8_gram14.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box27709_8_gram14_run (by decide +kernel)

private def box27709_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram13_right.bind (run row27709Orientation.signs 17 0x921021a792b621a66194a6b164a1b2a1a481a47161b971a8a1b571b4619464b3b341))).map Grid.toRows)
private def box27709_8_gram15_run0 : Option (Grid 12) := box27709_8_gram15_run0Rows.map Grid.ofRows
private theorem box27709_8_gram15_run0_eq : (box27709_8_gram13_right.bind (run row27709Orientation.signs 17 0x921021a792b621a66194a6b164a1b2a1a481a47161b971a8a1b571b4619464b3b341)) = box27709_8_gram15_run0 := by decide +kernel

private theorem box27709_8_gram15_run : box27709_8_gram13_right.bind (run row27709Orientation.signs 17 0x921021a792b621a66194a6b164a1b2a1a481a47161b971a8a1b571b4619464b3b341) = box27709_8_gram15_run0 :=
  box27709_8_gram15_run0_eq

def box27709_8_gram15 : Tree 12 := .close 17 0x921021a792b621a66194a6b164a1b2a1a481a47161b971a8a1b571b4619464b3b341
private theorem box27709_8_gram15_checked : box27709_8_gram15.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box27709_8_gram15_run (by decide +kernel)

def box27709_8_gram13 : Tree 12 := .split 6 0x619464b3b34161b943919031 1 11 (37900065913229) box27709_8_gram14 box27709_8_gram15
private theorem box27709_8_gram13_checked : box27709_8_gram13.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box27709_8_gram13_run box27709_8_gram13_left_eq box27709_8_gram13_right_eq box27709_8_gram14_checked box27709_8_gram15_checked

def box27709_8_gram11 : Tree 12 := .split 1 0xa1b5 1 9 (148003511248410) box27709_8_gram12 box27709_8_gram13
private theorem box27709_8_gram11_checked : box27709_8_gram11.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box27709_8_gram11_run box27709_8_gram11_left_eq box27709_8_gram11_right_eq box27709_8_gram12_checked box27709_8_gram13_checked

private def box27709_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram10_right.bind (run row27709Orientation.signs 9 0xb962b2a19231321021a792b6b2a171a8a1b5))).map Grid.toRows)
private def box27709_8_gram16_run0 : Option (Grid 12) := box27709_8_gram16_run0Rows.map Grid.ofRows
private theorem box27709_8_gram16_run0_eq : (box27709_8_gram10_right.bind (run row27709Orientation.signs 9 0xb962b2a19231321021a792b6b2a171a8a1b5)) = box27709_8_gram16_run0 := by decide +kernel

private theorem box27709_8_gram16_run : box27709_8_gram10_right.bind (run row27709Orientation.signs 9 0xb962b2a19231321021a792b6b2a171a8a1b5) = box27709_8_gram16_run0 :=
  box27709_8_gram16_run0_eq

def box27709_8_gram16 : Tree 12 := .close 9 0xb962b2a19231321021a792b6b2a171a8a1b5
private theorem box27709_8_gram16_checked : box27709_8_gram16.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27709_8_gram16_run (by decide +kernel)

def box27709_8_gram10 : Tree 12 := .split 0 0x0 1 11 (49211970342001) box27709_8_gram11 box27709_8_gram16
private theorem box27709_8_gram10_checked : box27709_8_gram10.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box27709_8_gram10_run box27709_8_gram10_left_eq box27709_8_gram10_right_eq box27709_8_gram11_checked box27709_8_gram16_checked

private def box27709_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram9_right.bind (run row27709Orientation.signs 7 0xb29692b6b29692b6b26161b99531))).map Grid.toRows)
private def box27709_8_gram17_run0 : Option (Grid 12) := box27709_8_gram17_run0Rows.map Grid.ofRows
private theorem box27709_8_gram17_run0_eq : (box27709_8_gram9_right.bind (run row27709Orientation.signs 7 0xb29692b6b29692b6b26161b99531)) = box27709_8_gram17_run0 := by decide +kernel

private theorem box27709_8_gram17_run : box27709_8_gram9_right.bind (run row27709Orientation.signs 7 0xb29692b6b29692b6b26161b99531) = box27709_8_gram17_run0 :=
  box27709_8_gram17_run0_eq

private def box27709_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram17_run0 0 0 1 9 (182663822249823) false).map Grid.toRows)
private def box27709_8_gram17_left : Option (Grid 12) := box27709_8_gram17_leftRows.map Grid.ofRows
private theorem box27709_8_gram17_left_eq : splitChild? row27709Orientation.signs box27709_8_gram17_run0 0 0 1 9 (182663822249823) false = box27709_8_gram17_left := by decide +kernel

private def box27709_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27709Orientation.signs box27709_8_gram17_run0 0 0 1 9 (182663822249823) true).map Grid.toRows)
private def box27709_8_gram17_right : Option (Grid 12) := box27709_8_gram17_rightRows.map Grid.ofRows
private theorem box27709_8_gram17_right_eq : splitChild? row27709Orientation.signs box27709_8_gram17_run0 0 0 1 9 (182663822249823) true = box27709_8_gram17_right := by decide +kernel

private def box27709_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram17_left.bind (run row27709Orientation.signs 27 0x9132329192312130321092b6b2963295b2a152902190213092b632b6a1b5b195b39495315310b2105210b195b3914391b09150919031))).map Grid.toRows)
private def box27709_8_gram18_run0 : Option (Grid 12) := box27709_8_gram18_run0Rows.map Grid.ofRows
private theorem box27709_8_gram18_run0_eq : (box27709_8_gram17_left.bind (run row27709Orientation.signs 27 0x9132329192312130321092b6b2963295b2a152902190213092b632b6a1b5b195b39495315310b2105210b195b3914391b09150919031)) = box27709_8_gram18_run0 := by decide +kernel

private theorem box27709_8_gram18_run : box27709_8_gram17_left.bind (run row27709Orientation.signs 27 0x9132329192312130321092b6b2963295b2a152902190213092b632b6a1b5b195b39495315310b2105210b195b3914391b09150919031) = box27709_8_gram18_run0 :=
  box27709_8_gram18_run0_eq

def box27709_8_gram18 : Tree 12 := .close 27 0x9132329192312130321092b6b2963295b2a152902190213092b632b6a1b5b195b39495315310b2105210b195b3914391b09150919031
private theorem box27709_8_gram18_checked : box27709_8_gram18.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box27709_8_gram18_run (by decide +kernel)

private def box27709_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram17_right.bind (run row27709Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27709_8_gram19_run0 : Option (Grid 12) := box27709_8_gram19_run0Rows.map Grid.ofRows
private theorem box27709_8_gram19_run0_eq : (box27709_8_gram17_right.bind (run row27709Orientation.signs 1 0x9051)) = box27709_8_gram19_run0 := by decide +kernel

private theorem box27709_8_gram19_run : box27709_8_gram17_right.bind (run row27709Orientation.signs 1 0x9051) = box27709_8_gram19_run0 :=
  box27709_8_gram19_run0_eq

def box27709_8_gram19 : Tree 12 := .close 1 0x9051
private theorem box27709_8_gram19_checked : box27709_8_gram19.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box27709_8_gram19_run (by decide +kernel)

def box27709_8_gram17 : Tree 12 := .split 7 0xb29692b6b29692b6b26161b99531 1 9 (182663822249823) box27709_8_gram18 box27709_8_gram19
private theorem box27709_8_gram17_checked : box27709_8_gram17.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box27709_8_gram17_run box27709_8_gram17_left_eq box27709_8_gram17_right_eq box27709_8_gram18_checked box27709_8_gram19_checked

def box27709_8_gram9 : Tree 12 := .split 0 0x0 1 9 (166562446439238) box27709_8_gram10 box27709_8_gram17
private theorem box27709_8_gram9_checked : box27709_8_gram9.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box27709_8_gram9_run box27709_8_gram9_left_eq box27709_8_gram9_right_eq box27709_8_gram10_checked box27709_8_gram17_checked

private def box27709_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27709_8_gram8_right.bind (run row27709Orientation.signs 14 0x21a721a6a1b5b185b8a4619464a1a481a45191ba61b971a8a1b5b841))).map Grid.toRows)
private def box27709_8_gram20_run0 : Option (Grid 12) := box27709_8_gram20_run0Rows.map Grid.ofRows
private theorem box27709_8_gram20_run0_eq : (box27709_8_gram8_right.bind (run row27709Orientation.signs 14 0x21a721a6a1b5b185b8a4619464a1a481a45191ba61b971a8a1b5b841)) = box27709_8_gram20_run0 := by decide +kernel

private theorem box27709_8_gram20_run : box27709_8_gram8_right.bind (run row27709Orientation.signs 14 0x21a721a6a1b5b185b8a4619464a1a481a45191ba61b971a8a1b5b841) = box27709_8_gram20_run0 :=
  box27709_8_gram20_run0_eq

def box27709_8_gram20 : Tree 12 := .close 14 0x21a721a6a1b5b185b8a4619464a1a481a45191ba61b971a8a1b5b841
private theorem box27709_8_gram20_checked : box27709_8_gram20.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box27709_8_gram20_run (by decide +kernel)

def box27709_8_gram8 : Tree 12 := .split 1 0xb194 1 11 (71835779199544) box27709_8_gram9 box27709_8_gram20
private theorem box27709_8_gram8_checked : box27709_8_gram8.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27709_8_gram8_run box27709_8_gram8_left_eq box27709_8_gram8_right_eq box27709_8_gram9_checked box27709_8_gram20_checked

def box27709_8_gram0 : Tree 12 := .split 20 0xb296b1a5321092b6b296a1b5b1a52130321092b6b2962130321092b6b29621303210918398535481 1 9 (129444576057582) box27709_8_gram1 box27709_8_gram8
private theorem box27709_8_gram0_checked : box27709_8_gram0.checkToFrom row27709Orientation.signs (fun _ => false) box27709_8_start = true :=
  Tree.checkToFrom_split_eq box27709_8_gram0_run box27709_8_gram0_left_eq box27709_8_gram0_right_eq box27709_8_gram1_checked box27709_8_gram8_checked

def box27709_8 : CoherenceTree 12 := .box box27709_8_gram0

theorem box27709_8_checked : box27709_8.withAngles row27709Pattern row27709Orientation.signs row27709Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27709Pattern) (s := row27709Orientation.signs) (cuts := row27709Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27709_8_gram0)
    box27709_8_start_eq box27709_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
