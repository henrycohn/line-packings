module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11132_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11132_14_start : Option (Grid 12) := box11132_14_startRows.map Grid.ofRows
private theorem box11132_14_start_eq : (some (angleStart row11132Pattern row11132Cuts (208959985835573, 209329421742506))) = box11132_14_start := by decide +kernel

private def box11132_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_start.bind (run row11132Orientation.signs 2 0xb384a342))).map Grid.toRows)
private def box11132_14_gram0_run0 : Option (Grid 12) := box11132_14_gram0_run0Rows.map Grid.ofRows
private theorem box11132_14_gram0_run0_eq : (box11132_14_start.bind (run row11132Orientation.signs 2 0xb384a342)) = box11132_14_gram0_run0 := by decide +kernel

private theorem box11132_14_gram0_run : box11132_14_start.bind (run row11132Orientation.signs 2 0xb384a342) = box11132_14_gram0_run0 :=
  box11132_14_gram0_run0_eq

private def box11132_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram0_run0 0 0 4 7 (-131655901257777) false).map Grid.toRows)
private def box11132_14_gram0_left : Option (Grid 12) := box11132_14_gram0_leftRows.map Grid.ofRows
private theorem box11132_14_gram0_left_eq : splitChild? row11132Orientation.signs box11132_14_gram0_run0 0 0 4 7 (-131655901257777) false = box11132_14_gram0_left := by decide +kernel

private def box11132_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram0_run0 0 0 4 7 (-131655901257777) true).map Grid.toRows)
private def box11132_14_gram0_right : Option (Grid 12) := box11132_14_gram0_rightRows.map Grid.ofRows
private theorem box11132_14_gram0_right_eq : splitChild? row11132Orientation.signs box11132_14_gram0_run0 0 0 4 7 (-131655901257777) true = box11132_14_gram0_right := by decide +kernel

private theorem box11132_14_gram1_run : box11132_14_gram0_left.bind (run row11132Orientation.signs 0 0x0) = box11132_14_gram0_left :=
  run_from_zero row11132Orientation.signs 0 box11132_14_gram0_left

private def box11132_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram0_left 0 0 3 4 (71507846811433) false).map Grid.toRows)
private def box11132_14_gram1_left : Option (Grid 12) := box11132_14_gram1_leftRows.map Grid.ofRows
private theorem box11132_14_gram1_left_eq : splitChild? row11132Orientation.signs box11132_14_gram0_left 0 0 3 4 (71507846811433) false = box11132_14_gram1_left := by decide +kernel

private def box11132_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram0_left 0 0 3 4 (71507846811433) true).map Grid.toRows)
private def box11132_14_gram1_right : Option (Grid 12) := box11132_14_gram1_rightRows.map Grid.ofRows
private theorem box11132_14_gram1_right_eq : splitChild? row11132Orientation.signs box11132_14_gram0_left 0 0 3 4 (71507846811433) true = box11132_14_gram1_right := by decide +kernel

private theorem box11132_14_gram2_run : box11132_14_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_14_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_14_gram1_left

private def box11132_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram1_left 0 0 4 7 (-170492661500142) false).map Grid.toRows)
private def box11132_14_gram2_left : Option (Grid 12) := box11132_14_gram2_leftRows.map Grid.ofRows
private theorem box11132_14_gram2_left_eq : splitChild? row11132Orientation.signs box11132_14_gram1_left 0 0 4 7 (-170492661500142) false = box11132_14_gram2_left := by decide +kernel

private def box11132_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram1_left 0 0 4 7 (-170492661500142) true).map Grid.toRows)
private def box11132_14_gram2_right : Option (Grid 12) := box11132_14_gram2_rightRows.map Grid.ofRows
private theorem box11132_14_gram2_right_eq : splitChild? row11132Orientation.signs box11132_14_gram1_left 0 0 4 7 (-170492661500142) true = box11132_14_gram2_right := by decide +kernel

private def box11132_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram2_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_14_gram3_run0 : Option (Grid 12) := box11132_14_gram3_run0Rows.map Grid.ofRows
private theorem box11132_14_gram3_run0_eq : (box11132_14_gram2_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_14_gram3_run0 := by decide +kernel

private theorem box11132_14_gram3_run : box11132_14_gram2_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_14_gram3_run0 :=
  box11132_14_gram3_run0_eq

def box11132_14_gram3 : Tree 12 := .close 1 0x7041
private theorem box11132_14_gram3_checked : box11132_14_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box11132_14_gram3_run (by decide +kernel)

private theorem box11132_14_gram4_run : box11132_14_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_14_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_14_gram2_right

private def box11132_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram2_right 0 0 3 4 (50143104535071) false).map Grid.toRows)
private def box11132_14_gram4_left : Option (Grid 12) := box11132_14_gram4_leftRows.map Grid.ofRows
private theorem box11132_14_gram4_left_eq : splitChild? row11132Orientation.signs box11132_14_gram2_right 0 0 3 4 (50143104535071) false = box11132_14_gram4_left := by decide +kernel

private def box11132_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram2_right 0 0 3 4 (50143104535071) true).map Grid.toRows)
private def box11132_14_gram4_right : Option (Grid 12) := box11132_14_gram4_rightRows.map Grid.ofRows
private theorem box11132_14_gram4_right_eq : splitChild? row11132Orientation.signs box11132_14_gram2_right 0 0 3 4 (50143104535071) true = box11132_14_gram4_right := by decide +kernel

private def box11132_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram4_left.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_14_gram5_run0 : Option (Grid 12) := box11132_14_gram5_run0Rows.map Grid.ofRows
private theorem box11132_14_gram5_run0_eq : (box11132_14_gram4_left.bind (run row11132Orientation.signs 1 0x8743)) = box11132_14_gram5_run0 := by decide +kernel

private theorem box11132_14_gram5_run : box11132_14_gram4_left.bind (run row11132Orientation.signs 1 0x8743) = box11132_14_gram5_run0 :=
  box11132_14_gram5_run0_eq

private def box11132_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram5_run0 0 0 4 7 (-151074281378960) false).map Grid.toRows)
private def box11132_14_gram5_left : Option (Grid 12) := box11132_14_gram5_leftRows.map Grid.ofRows
private theorem box11132_14_gram5_left_eq : splitChild? row11132Orientation.signs box11132_14_gram5_run0 0 0 4 7 (-151074281378960) false = box11132_14_gram5_left := by decide +kernel

private def box11132_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram5_run0 0 0 4 7 (-151074281378960) true).map Grid.toRows)
private def box11132_14_gram5_right : Option (Grid 12) := box11132_14_gram5_rightRows.map Grid.ofRows
private theorem box11132_14_gram5_right_eq : splitChild? row11132Orientation.signs box11132_14_gram5_run0 0 0 4 7 (-151074281378960) true = box11132_14_gram5_right := by decide +kernel

private theorem box11132_14_gram6_run : box11132_14_gram5_left.bind (run row11132Orientation.signs 0 0x0) = box11132_14_gram5_left :=
  run_from_zero row11132Orientation.signs 0 box11132_14_gram5_left

private def box11132_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram5_left 0 0 3 4 (39460733396890) false).map Grid.toRows)
private def box11132_14_gram6_left : Option (Grid 12) := box11132_14_gram6_leftRows.map Grid.ofRows
private theorem box11132_14_gram6_left_eq : splitChild? row11132Orientation.signs box11132_14_gram5_left 0 0 3 4 (39460733396890) false = box11132_14_gram6_left := by decide +kernel

private def box11132_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram5_left 0 0 3 4 (39460733396890) true).map Grid.toRows)
private def box11132_14_gram6_right : Option (Grid 12) := box11132_14_gram6_rightRows.map Grid.ofRows
private theorem box11132_14_gram6_right_eq : splitChild? row11132Orientation.signs box11132_14_gram5_left 0 0 3 4 (39460733396890) true = box11132_14_gram6_right := by decide +kernel

private def box11132_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram6_left.bind (run row11132Orientation.signs 4 0x8743864393416341))).map Grid.toRows)
private def box11132_14_gram7_run0 : Option (Grid 12) := box11132_14_gram7_run0Rows.map Grid.ofRows
private theorem box11132_14_gram7_run0_eq : (box11132_14_gram6_left.bind (run row11132Orientation.signs 4 0x8743864393416341)) = box11132_14_gram7_run0 := by decide +kernel

private theorem box11132_14_gram7_run : box11132_14_gram6_left.bind (run row11132Orientation.signs 4 0x8743864393416341) = box11132_14_gram7_run0 :=
  box11132_14_gram7_run0_eq

private def box11132_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram7_run0 0 0 4 7 (-160783471439551) false).map Grid.toRows)
private def box11132_14_gram7_left : Option (Grid 12) := box11132_14_gram7_leftRows.map Grid.ofRows
private theorem box11132_14_gram7_left_eq : splitChild? row11132Orientation.signs box11132_14_gram7_run0 0 0 4 7 (-160783471439551) false = box11132_14_gram7_left := by decide +kernel

private def box11132_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram7_run0 0 0 4 7 (-160783471439551) true).map Grid.toRows)
private def box11132_14_gram7_right : Option (Grid 12) := box11132_14_gram7_rightRows.map Grid.ofRows
private theorem box11132_14_gram7_right_eq : splitChild? row11132Orientation.signs box11132_14_gram7_run0 0 0 4 7 (-160783471439551) true = box11132_14_gram7_right := by decide +kernel

private def box11132_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram7_left.bind (run row11132Orientation.signs 15 0x43b9b39898a793a7a38787a484b998a787a484b998a7a964a67497648743))).map Grid.toRows)
private def box11132_14_gram8_run0 : Option (Grid 12) := box11132_14_gram8_run0Rows.map Grid.ofRows
private theorem box11132_14_gram8_run0_eq : (box11132_14_gram7_left.bind (run row11132Orientation.signs 15 0x43b9b39898a793a7a38787a484b998a787a484b998a7a964a67497648743)) = box11132_14_gram8_run0 := by decide +kernel

private theorem box11132_14_gram8_run : box11132_14_gram7_left.bind (run row11132Orientation.signs 15 0x43b9b39898a793a7a38787a484b998a787a484b998a7a964a67497648743) = box11132_14_gram8_run0 :=
  box11132_14_gram8_run0_eq

def box11132_14_gram8 : Tree 12 := .close 15 0x43b9b39898a793a7a38787a484b998a787a484b998a7a964a67497648743
private theorem box11132_14_gram8_checked : box11132_14_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box11132_14_gram8_run (by decide +kernel)

private def box11132_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram7_right.bind (run row11132Orientation.signs 17 0x43b993a7b384a384b49384b993a7a384986484b9b39898a7a96486a7a67493749764))).map Grid.toRows)
private def box11132_14_gram9_run0 : Option (Grid 12) := box11132_14_gram9_run0Rows.map Grid.ofRows
private theorem box11132_14_gram9_run0_eq : (box11132_14_gram7_right.bind (run row11132Orientation.signs 17 0x43b993a7b384a384b49384b993a7a384986484b9b39898a7a96486a7a67493749764)) = box11132_14_gram9_run0 := by decide +kernel

private theorem box11132_14_gram9_run : box11132_14_gram7_right.bind (run row11132Orientation.signs 17 0x43b993a7b384a384b49384b993a7a384986484b9b39898a7a96486a7a67493749764) = box11132_14_gram9_run0 :=
  box11132_14_gram9_run0_eq

def box11132_14_gram9 : Tree 12 := .close 17 0x43b993a7b384a384b49384b993a7a384986484b9b39898a7a96486a7a67493749764
private theorem box11132_14_gram9_checked : box11132_14_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box11132_14_gram9_run (by decide +kernel)

def box11132_14_gram7 : Tree 12 := .split 4 0x8743864393416341 4 7 (-160783471439551) box11132_14_gram8 box11132_14_gram9
private theorem box11132_14_gram7_checked : box11132_14_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box11132_14_gram7_run box11132_14_gram7_left_eq box11132_14_gram7_right_eq box11132_14_gram8_checked box11132_14_gram9_checked

private def box11132_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram6_right.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_14_gram10_run0 : Option (Grid 12) := box11132_14_gram10_run0Rows.map Grid.ofRows
private theorem box11132_14_gram10_run0_eq : (box11132_14_gram6_right.bind (run row11132Orientation.signs 1 0x8743)) = box11132_14_gram10_run0 := by decide +kernel

private theorem box11132_14_gram10_run : box11132_14_gram6_right.bind (run row11132Orientation.signs 1 0x8743) = box11132_14_gram10_run0 :=
  box11132_14_gram10_run0_eq

private def box11132_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram10_run0 0 0 4 7 (-160783471439551) false).map Grid.toRows)
private def box11132_14_gram10_left : Option (Grid 12) := box11132_14_gram10_leftRows.map Grid.ofRows
private theorem box11132_14_gram10_left_eq : splitChild? row11132Orientation.signs box11132_14_gram10_run0 0 0 4 7 (-160783471439551) false = box11132_14_gram10_left := by decide +kernel

private def box11132_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram10_run0 0 0 4 7 (-160783471439551) true).map Grid.toRows)
private def box11132_14_gram10_right : Option (Grid 12) := box11132_14_gram10_rightRows.map Grid.ofRows
private theorem box11132_14_gram10_right_eq : splitChild? row11132Orientation.signs box11132_14_gram10_run0 0 0 4 7 (-160783471439551) true = box11132_14_gram10_right := by decide +kernel

private def box11132_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram10_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_14_gram11_run0 : Option (Grid 12) := box11132_14_gram11_run0Rows.map Grid.ofRows
private theorem box11132_14_gram11_run0_eq : (box11132_14_gram10_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_14_gram11_run0 := by decide +kernel

private theorem box11132_14_gram11_run : box11132_14_gram10_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_14_gram11_run0 :=
  box11132_14_gram11_run0_eq

def box11132_14_gram11 : Tree 12 := .close 1 0x7043
private theorem box11132_14_gram11_checked : box11132_14_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box11132_14_gram11_run (by decide +kernel)

private def box11132_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram10_right.bind (run row11132Orientation.signs 7 0x84b998a484b998a7a964a6749764))).map Grid.toRows)
private def box11132_14_gram12_run0 : Option (Grid 12) := box11132_14_gram12_run0Rows.map Grid.ofRows
private theorem box11132_14_gram12_run0_eq : (box11132_14_gram10_right.bind (run row11132Orientation.signs 7 0x84b998a484b998a7a964a6749764)) = box11132_14_gram12_run0 := by decide +kernel

private theorem box11132_14_gram12_run : box11132_14_gram10_right.bind (run row11132Orientation.signs 7 0x84b998a484b998a7a964a6749764) = box11132_14_gram12_run0 :=
  box11132_14_gram12_run0_eq

def box11132_14_gram12 : Tree 12 := .close 7 0x84b998a484b998a7a964a6749764
private theorem box11132_14_gram12_checked : box11132_14_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box11132_14_gram12_run (by decide +kernel)

def box11132_14_gram10 : Tree 12 := .split 1 0x8743 4 7 (-160783471439551) box11132_14_gram11 box11132_14_gram12
private theorem box11132_14_gram10_checked : box11132_14_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box11132_14_gram10_run box11132_14_gram10_left_eq box11132_14_gram10_right_eq box11132_14_gram11_checked box11132_14_gram12_checked

def box11132_14_gram6 : Tree 12 := .split 0 0x0 3 4 (39460733396890) box11132_14_gram7 box11132_14_gram10
private theorem box11132_14_gram6_checked : box11132_14_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box11132_14_gram6_run box11132_14_gram6_left_eq box11132_14_gram6_right_eq box11132_14_gram7_checked box11132_14_gram10_checked

private def box11132_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram5_right.bind (run row11132Orientation.signs 6 0x84b993b898a7a964a6749764))).map Grid.toRows)
private def box11132_14_gram13_run0 : Option (Grid 12) := box11132_14_gram13_run0Rows.map Grid.ofRows
private theorem box11132_14_gram13_run0_eq : (box11132_14_gram5_right.bind (run row11132Orientation.signs 6 0x84b993b898a7a964a6749764)) = box11132_14_gram13_run0 := by decide +kernel

private theorem box11132_14_gram13_run : box11132_14_gram5_right.bind (run row11132Orientation.signs 6 0x84b993b898a7a964a6749764) = box11132_14_gram13_run0 :=
  box11132_14_gram13_run0_eq

private def box11132_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram13_run0 0 0 3 4 (39460733396890) false).map Grid.toRows)
private def box11132_14_gram13_left : Option (Grid 12) := box11132_14_gram13_leftRows.map Grid.ofRows
private theorem box11132_14_gram13_left_eq : splitChild? row11132Orientation.signs box11132_14_gram13_run0 0 0 3 4 (39460733396890) false = box11132_14_gram13_left := by decide +kernel

private def box11132_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram13_run0 0 0 3 4 (39460733396890) true).map Grid.toRows)
private def box11132_14_gram13_right : Option (Grid 12) := box11132_14_gram13_rightRows.map Grid.ofRows
private theorem box11132_14_gram13_right_eq : splitChild? row11132Orientation.signs box11132_14_gram13_run0 0 0 3 4 (39460733396890) true = box11132_14_gram13_right := by decide +kernel

private def box11132_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram13_left.bind (run row11132Orientation.signs 13 0x84b9986484b9986484b998a786a7874384b998a7874386436341))).map Grid.toRows)
private def box11132_14_gram14_run0 : Option (Grid 12) := box11132_14_gram14_run0Rows.map Grid.ofRows
private theorem box11132_14_gram14_run0_eq : (box11132_14_gram13_left.bind (run row11132Orientation.signs 13 0x84b9986484b9986484b998a786a7874384b998a7874386436341)) = box11132_14_gram14_run0 := by decide +kernel

private theorem box11132_14_gram14_run : box11132_14_gram13_left.bind (run row11132Orientation.signs 13 0x84b9986484b9986484b998a786a7874384b998a7874386436341) = box11132_14_gram14_run0 :=
  box11132_14_gram14_run0_eq

def box11132_14_gram14 : Tree 12 := .close 13 0x84b9986484b9986484b998a786a7874384b998a7874386436341
private theorem box11132_14_gram14_checked : box11132_14_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box11132_14_gram14_run (by decide +kernel)

private def box11132_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram13_right.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031))).map Grid.toRows)
private def box11132_14_gram15_run0 : Option (Grid 12) := box11132_14_gram15_run0Rows.map Grid.ofRows
private theorem box11132_14_gram15_run0_eq : (box11132_14_gram13_right.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031)) = box11132_14_gram15_run0 := by decide +kernel

private theorem box11132_14_gram15_run : box11132_14_gram13_right.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031) = box11132_14_gram15_run0 :=
  box11132_14_gram15_run0_eq

private def box11132_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram15_run0 0 0 4 7 (-141365091318369) false).map Grid.toRows)
private def box11132_14_gram15_left : Option (Grid 12) := box11132_14_gram15_leftRows.map Grid.ofRows
private theorem box11132_14_gram15_left_eq : splitChild? row11132Orientation.signs box11132_14_gram15_run0 0 0 4 7 (-141365091318369) false = box11132_14_gram15_left := by decide +kernel

private def box11132_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram15_run0 0 0 4 7 (-141365091318369) true).map Grid.toRows)
private def box11132_14_gram15_right : Option (Grid 12) := box11132_14_gram15_rightRows.map Grid.ofRows
private theorem box11132_14_gram15_right_eq : splitChild? row11132Orientation.signs box11132_14_gram15_run0 0 0 4 7 (-141365091318369) true = box11132_14_gram15_right := by decide +kernel

private def box11132_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram15_left.bind (run row11132Orientation.signs 32 0x31b993b891b8b398b18698b498a486a4b694b394b1949143b482428084b9b49893a782b5a384b18498648643b24382438143804384b985a9b498b39898a793a763a782b5a384a964a364b24384b985a9b498b39898a786a7a67497648743))).map Grid.toRows)
private def box11132_14_gram16_run0 : Option (Grid 12) := box11132_14_gram16_run0Rows.map Grid.ofRows
private theorem box11132_14_gram16_run0_eq : (box11132_14_gram15_left.bind (run row11132Orientation.signs 32 0x31b993b891b8b398b18698b498a486a4b694b394b1949143b482428084b9b49893a782b5a384b18498648643b24382438143804384b985a9b498b39898a793a763a782b5a384a964a364b24384b985a9b498b39898a786a7a67497648743)) = box11132_14_gram16_run0 := by decide +kernel

private def box11132_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram16_run0.bind (run row11132Orientation.signs 15 0x31b993b891b8b398b18698b498a486a4b694b394b1949143b482428084b9))).map Grid.toRows)
private def box11132_14_gram16_run32 : Option (Grid 12) := box11132_14_gram16_run32Rows.map Grid.ofRows
private theorem box11132_14_gram16_run32_eq : (box11132_14_gram16_run0.bind (run row11132Orientation.signs 15 0x31b993b891b8b398b18698b498a486a4b694b394b1949143b482428084b9)) = box11132_14_gram16_run32 := by decide +kernel

private theorem box11132_14_gram16_run : box11132_14_gram15_left.bind (run row11132Orientation.signs 47 0x31b993b891b8b398b18698b498a486a4b694b394b1949143b482428084b9b49893a782b5a384b18498648643b24382438143804384b985a9b498b39898a793a763a782b5a384a964a364b24384b985a9b498b39898a786a7a67497648743) = box11132_14_gram16_run32 :=
  run_from_eq row11132Orientation.signs 32 15 0x31b993b891b8b398b18698b498a486a4b694b394b1949143b482428084b9b49893a782b5a384b18498648643b24382438143804384b985a9b498b39898a793a763a782b5a384a964a364b24384b985a9b498b39898a786a7a67497648743 box11132_14_gram16_run0_eq (box11132_14_gram16_run32_eq)

def box11132_14_gram16 : Tree 12 := .close 47 0x31b993b891b8b398b18698b498a486a4b694b394b1949143b482428084b9b49893a782b5a384b18498648643b24382438143804384b985a9b498b39898a793a763a782b5a384a964a364b24384b985a9b498b39898a786a7a67497648743
private theorem box11132_14_gram16_checked : box11132_14_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box11132_14_gram16_run (by decide +kernel)

private def box11132_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram15_right.bind (run row11132Orientation.signs 13 0x43b9b39898a793a787a4a384a964874384b998a7a67497648743))).map Grid.toRows)
private def box11132_14_gram17_run0 : Option (Grid 12) := box11132_14_gram17_run0Rows.map Grid.ofRows
private theorem box11132_14_gram17_run0_eq : (box11132_14_gram15_right.bind (run row11132Orientation.signs 13 0x43b9b39898a793a787a4a384a964874384b998a7a67497648743)) = box11132_14_gram17_run0 := by decide +kernel

private theorem box11132_14_gram17_run : box11132_14_gram15_right.bind (run row11132Orientation.signs 13 0x43b9b39898a793a787a4a384a964874384b998a7a67497648743) = box11132_14_gram17_run0 :=
  box11132_14_gram17_run0_eq

def box11132_14_gram17 : Tree 12 := .close 13 0x43b9b39898a793a787a4a384a964874384b998a7a67497648743
private theorem box11132_14_gram17_checked : box11132_14_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box11132_14_gram17_run (by decide +kernel)

def box11132_14_gram15 : Tree 12 := .split 6 0x324084b998a7936487434031 4 7 (-141365091318369) box11132_14_gram16 box11132_14_gram17
private theorem box11132_14_gram15_checked : box11132_14_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box11132_14_gram15_run box11132_14_gram15_left_eq box11132_14_gram15_right_eq box11132_14_gram16_checked box11132_14_gram17_checked

def box11132_14_gram13 : Tree 12 := .split 6 0x84b993b898a7a964a6749764 3 4 (39460733396890) box11132_14_gram14 box11132_14_gram15
private theorem box11132_14_gram13_checked : box11132_14_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box11132_14_gram13_run box11132_14_gram13_left_eq box11132_14_gram13_right_eq box11132_14_gram14_checked box11132_14_gram15_checked

def box11132_14_gram5 : Tree 12 := .split 1 0x8743 4 7 (-151074281378960) box11132_14_gram6 box11132_14_gram13
private theorem box11132_14_gram5_checked : box11132_14_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box11132_14_gram5_run box11132_14_gram5_left_eq box11132_14_gram5_right_eq box11132_14_gram6_checked box11132_14_gram13_checked

private def box11132_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram4_right.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_14_gram18_run0 : Option (Grid 12) := box11132_14_gram18_run0Rows.map Grid.ofRows
private theorem box11132_14_gram18_run0_eq : (box11132_14_gram4_right.bind (run row11132Orientation.signs 1 0x8743)) = box11132_14_gram18_run0 := by decide +kernel

private theorem box11132_14_gram18_run : box11132_14_gram4_right.bind (run row11132Orientation.signs 1 0x8743) = box11132_14_gram18_run0 :=
  box11132_14_gram18_run0_eq

private def box11132_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram18_run0 0 0 4 7 (-151074281378960) false).map Grid.toRows)
private def box11132_14_gram18_left : Option (Grid 12) := box11132_14_gram18_leftRows.map Grid.ofRows
private theorem box11132_14_gram18_left_eq : splitChild? row11132Orientation.signs box11132_14_gram18_run0 0 0 4 7 (-151074281378960) false = box11132_14_gram18_left := by decide +kernel

private def box11132_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram18_run0 0 0 4 7 (-151074281378960) true).map Grid.toRows)
private def box11132_14_gram18_right : Option (Grid 12) := box11132_14_gram18_rightRows.map Grid.ofRows
private theorem box11132_14_gram18_right_eq : splitChild? row11132Orientation.signs box11132_14_gram18_run0 0 0 4 7 (-151074281378960) true = box11132_14_gram18_right := by decide +kernel

private def box11132_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram18_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_14_gram19_run0 : Option (Grid 12) := box11132_14_gram19_run0Rows.map Grid.ofRows
private theorem box11132_14_gram19_run0_eq : (box11132_14_gram18_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_14_gram19_run0 := by decide +kernel

private theorem box11132_14_gram19_run : box11132_14_gram18_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_14_gram19_run0 :=
  box11132_14_gram19_run0_eq

def box11132_14_gram19 : Tree 12 := .close 1 0x7043
private theorem box11132_14_gram19_checked : box11132_14_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box11132_14_gram19_run (by decide +kernel)

private def box11132_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram18_right.bind (run row11132Orientation.signs 8 0x84b998a7a96486a75476a67493749764))).map Grid.toRows)
private def box11132_14_gram20_run0 : Option (Grid 12) := box11132_14_gram20_run0Rows.map Grid.ofRows
private theorem box11132_14_gram20_run0_eq : (box11132_14_gram18_right.bind (run row11132Orientation.signs 8 0x84b998a7a96486a75476a67493749764)) = box11132_14_gram20_run0 := by decide +kernel

private theorem box11132_14_gram20_run : box11132_14_gram18_right.bind (run row11132Orientation.signs 8 0x84b998a7a96486a75476a67493749764) = box11132_14_gram20_run0 :=
  box11132_14_gram20_run0_eq

private def box11132_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram20_run0 0 0 3 4 (60825475673252) false).map Grid.toRows)
private def box11132_14_gram20_left : Option (Grid 12) := box11132_14_gram20_leftRows.map Grid.ofRows
private theorem box11132_14_gram20_left_eq : splitChild? row11132Orientation.signs box11132_14_gram20_run0 0 0 3 4 (60825475673252) false = box11132_14_gram20_left := by decide +kernel

private def box11132_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram20_run0 0 0 3 4 (60825475673252) true).map Grid.toRows)
private def box11132_14_gram20_right : Option (Grid 12) := box11132_14_gram20_rightRows.map Grid.ofRows
private theorem box11132_14_gram20_right_eq : splitChild? row11132Orientation.signs box11132_14_gram20_run0 0 0 3 4 (60825475673252) true = box11132_14_gram20_right := by decide +kernel

private def box11132_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram20_left.bind (run row11132Orientation.signs 3 0x936432404031))).map Grid.toRows)
private def box11132_14_gram21_run0 : Option (Grid 12) := box11132_14_gram21_run0Rows.map Grid.ofRows
private theorem box11132_14_gram21_run0_eq : (box11132_14_gram20_left.bind (run row11132Orientation.signs 3 0x936432404031)) = box11132_14_gram21_run0 := by decide +kernel

private theorem box11132_14_gram21_run : box11132_14_gram20_left.bind (run row11132Orientation.signs 3 0x936432404031) = box11132_14_gram21_run0 :=
  box11132_14_gram21_run0_eq

private def box11132_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram21_run0 0 0 4 7 (-141365091318369) false).map Grid.toRows)
private def box11132_14_gram21_left : Option (Grid 12) := box11132_14_gram21_leftRows.map Grid.ofRows
private theorem box11132_14_gram21_left_eq : splitChild? row11132Orientation.signs box11132_14_gram21_run0 0 0 4 7 (-141365091318369) false = box11132_14_gram21_left := by decide +kernel

private def box11132_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram21_run0 0 0 4 7 (-141365091318369) true).map Grid.toRows)
private def box11132_14_gram21_right : Option (Grid 12) := box11132_14_gram21_rightRows.map Grid.ofRows
private theorem box11132_14_gram21_right_eq : splitChild? row11132Orientation.signs box11132_14_gram21_run0 0 0 4 7 (-141365091318369) true = box11132_14_gram21_right := by decide +kernel

private def box11132_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram21_left.bind (run row11132Orientation.signs 26 0xb18686a4b694b194b184b4824280824084b9b49898a782b5a9648643b2438143804384b985a9b498b39898a7a674917497648743))).map Grid.toRows)
private def box11132_14_gram22_run0 : Option (Grid 12) := box11132_14_gram22_run0Rows.map Grid.ofRows
private theorem box11132_14_gram22_run0_eq : (box11132_14_gram21_left.bind (run row11132Orientation.signs 26 0xb18686a4b694b194b184b4824280824084b9b49898a782b5a9648643b2438143804384b985a9b498b39898a7a674917497648743)) = box11132_14_gram22_run0 := by decide +kernel

private theorem box11132_14_gram22_run : box11132_14_gram21_left.bind (run row11132Orientation.signs 26 0xb18686a4b694b194b184b4824280824084b9b49898a782b5a9648643b2438143804384b985a9b498b39898a7a674917497648743) = box11132_14_gram22_run0 :=
  box11132_14_gram22_run0_eq

def box11132_14_gram22 : Tree 12 := .close 26 0xb18686a4b694b194b184b4824280824084b9b49898a782b5a9648643b2438143804384b985a9b498b39898a7a674917497648743
private theorem box11132_14_gram22_checked : box11132_14_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box11132_14_gram22_run (by decide +kernel)

private def box11132_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram21_right.bind (run row11132Orientation.signs 27 0x43b993b8b398b394986493648643b482824084b9b49898a763a782b56384a964a364b243804384b985a9b498b39898a786a7a6749764))).map Grid.toRows)
private def box11132_14_gram23_run0 : Option (Grid 12) := box11132_14_gram23_run0Rows.map Grid.ofRows
private theorem box11132_14_gram23_run0_eq : (box11132_14_gram21_right.bind (run row11132Orientation.signs 27 0x43b993b8b398b394986493648643b482824084b9b49898a763a782b56384a964a364b243804384b985a9b498b39898a786a7a6749764)) = box11132_14_gram23_run0 := by decide +kernel

private theorem box11132_14_gram23_run : box11132_14_gram21_right.bind (run row11132Orientation.signs 27 0x43b993b8b398b394986493648643b482824084b9b49898a763a782b56384a964a364b243804384b985a9b498b39898a786a7a6749764) = box11132_14_gram23_run0 :=
  box11132_14_gram23_run0_eq

def box11132_14_gram23 : Tree 12 := .close 27 0x43b993b8b398b394986493648643b482824084b9b49898a763a782b56384a964a364b243804384b985a9b498b39898a786a7a6749764
private theorem box11132_14_gram23_checked : box11132_14_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box11132_14_gram23_run (by decide +kernel)

def box11132_14_gram21 : Tree 12 := .split 3 0x936432404031 4 7 (-141365091318369) box11132_14_gram22 box11132_14_gram23
private theorem box11132_14_gram21_checked : box11132_14_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box11132_14_gram21_run box11132_14_gram21_left_eq box11132_14_gram21_right_eq box11132_14_gram22_checked box11132_14_gram23_checked

private def box11132_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram20_right.bind (run row11132Orientation.signs 32 0xb186b694b194b1849184618498648143b482b681b490824084b982b5b18461849864b243814390438043b4829062b052b342b490824084b985a9b398b09882b560845084986493648643b24392439043804390625062b05284b985a9b498b39863a7608450849864a36493648643b2439243b043b062506284b9b498b39863a7b69460849864a36493648643b2438043324084b985a993b8b498b39898a763a7b384a364936487434031))).map Grid.toRows)
private def box11132_14_gram24_run0 : Option (Grid 12) := box11132_14_gram24_run0Rows.map Grid.ofRows
private theorem box11132_14_gram24_run0_eq : (box11132_14_gram20_right.bind (run row11132Orientation.signs 32 0xb186b694b194b1849184618498648143b482b681b490824084b982b5b18461849864b243814390438043b4829062b052b342b490824084b985a9b398b09882b560845084986493648643b24392439043804390625062b05284b985a9b498b39863a7608450849864a36493648643b2439243b043b062506284b9b498b39863a7b69460849864a36493648643b2438043324084b985a993b8b498b39898a763a7b384a364936487434031)) = box11132_14_gram24_run0 := by decide +kernel

private def box11132_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram24_run0.bind (run row11132Orientation.signs 32 0xb186b694b194b1849184618498648143b482b681b490824084b982b5b18461849864b243814390438043b4829062b052b342b490824084b985a9b398b09882b560845084986493648643b24392439043804390625062b05284b985a9b498b39863a7608450849864a364))).map Grid.toRows)
private def box11132_14_gram24_run32 : Option (Grid 12) := box11132_14_gram24_run32Rows.map Grid.ofRows
private theorem box11132_14_gram24_run32_eq : (box11132_14_gram24_run0.bind (run row11132Orientation.signs 32 0xb186b694b194b1849184618498648143b482b681b490824084b982b5b18461849864b243814390438043b4829062b052b342b490824084b985a9b398b09882b560845084986493648643b24392439043804390625062b05284b985a9b498b39863a7608450849864a364)) = box11132_14_gram24_run32 := by decide +kernel

private def box11132_14_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram24_run32.bind (run row11132Orientation.signs 21 0xb186b694b194b1849184618498648143b482b681b490824084b982b5b18461849864b243814390438043))).map Grid.toRows)
private def box11132_14_gram24_run64 : Option (Grid 12) := box11132_14_gram24_run64Rows.map Grid.ofRows
private theorem box11132_14_gram24_run64_eq : (box11132_14_gram24_run32.bind (run row11132Orientation.signs 21 0xb186b694b194b1849184618498648143b482b681b490824084b982b5b18461849864b243814390438043)) = box11132_14_gram24_run64 := by decide +kernel

private theorem box11132_14_gram24_run : box11132_14_gram20_right.bind (run row11132Orientation.signs 85 0xb186b694b194b1849184618498648143b482b681b490824084b982b5b18461849864b243814390438043b4829062b052b342b490824084b985a9b398b09882b560845084986493648643b24392439043804390625062b05284b985a9b498b39863a7608450849864a36493648643b2439243b043b062506284b9b498b39863a7b69460849864a36493648643b2438043324084b985a993b8b498b39898a763a7b384a364936487434031) = box11132_14_gram24_run64 :=
  run_from_eq row11132Orientation.signs 32 53 0xb186b694b194b1849184618498648143b482b681b490824084b982b5b18461849864b243814390438043b4829062b052b342b490824084b985a9b398b09882b560845084986493648643b24392439043804390625062b05284b985a9b498b39863a7608450849864a36493648643b2439243b043b062506284b9b498b39863a7b69460849864a36493648643b2438043324084b985a993b8b498b39898a763a7b384a364936487434031 box11132_14_gram24_run0_eq (run_from_eq row11132Orientation.signs 32 21 0xb186b694b194b1849184618498648143b482b681b490824084b982b5b18461849864b243814390438043b4829062b052b342b490824084b985a9b398b09882b560845084986493648643b24392439043804390625062b05284b985a9b498b39863a7608450849864a364 box11132_14_gram24_run32_eq (box11132_14_gram24_run64_eq))

def box11132_14_gram24 : Tree 12 := .close 85 0xb186b694b194b1849184618498648143b482b681b490824084b982b5b18461849864b243814390438043b4829062b052b342b490824084b985a9b398b09882b560845084986493648643b24392439043804390625062b05284b985a9b498b39863a7608450849864a36493648643b2439243b043b062506284b9b498b39863a7b69460849864a36493648643b2438043324084b985a993b8b498b39898a763a7b384a364936487434031
private theorem box11132_14_gram24_checked : box11132_14_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box11132_14_gram24_run (by decide +kernel)

def box11132_14_gram20 : Tree 12 := .split 8 0x84b998a7a96486a75476a67493749764 3 4 (60825475673252) box11132_14_gram21 box11132_14_gram24
private theorem box11132_14_gram20_checked : box11132_14_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box11132_14_gram20_run box11132_14_gram20_left_eq box11132_14_gram20_right_eq box11132_14_gram21_checked box11132_14_gram24_checked

def box11132_14_gram18 : Tree 12 := .split 1 0x8743 4 7 (-151074281378960) box11132_14_gram19 box11132_14_gram20
private theorem box11132_14_gram18_checked : box11132_14_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box11132_14_gram18_run box11132_14_gram18_left_eq box11132_14_gram18_right_eq box11132_14_gram19_checked box11132_14_gram20_checked

def box11132_14_gram4 : Tree 12 := .split 0 0x0 3 4 (50143104535071) box11132_14_gram5 box11132_14_gram18
private theorem box11132_14_gram4_checked : box11132_14_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_14_gram4_run box11132_14_gram4_left_eq box11132_14_gram4_right_eq box11132_14_gram5_checked box11132_14_gram18_checked

def box11132_14_gram2 : Tree 12 := .split 0 0x0 4 7 (-170492661500142) box11132_14_gram3 box11132_14_gram4
private theorem box11132_14_gram2_checked : box11132_14_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_14_gram2_run box11132_14_gram2_left_eq box11132_14_gram2_right_eq box11132_14_gram3_checked box11132_14_gram4_checked

private def box11132_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram1_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_14_gram25_run0 : Option (Grid 12) := box11132_14_gram25_run0Rows.map Grid.ofRows
private theorem box11132_14_gram25_run0_eq : (box11132_14_gram1_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_14_gram25_run0 := by decide +kernel

private theorem box11132_14_gram25_run : box11132_14_gram1_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_14_gram25_run0 :=
  box11132_14_gram25_run0_eq

def box11132_14_gram25 : Tree 12 := .close 1 0x7043
private theorem box11132_14_gram25_checked : box11132_14_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box11132_14_gram25_run (by decide +kernel)

def box11132_14_gram1 : Tree 12 := .split 0 0x0 3 4 (71507846811433) box11132_14_gram2 box11132_14_gram25
private theorem box11132_14_gram1_checked : box11132_14_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_14_gram1_run box11132_14_gram1_left_eq box11132_14_gram1_right_eq box11132_14_gram2_checked box11132_14_gram25_checked

private def box11132_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram0_right.bind (run row11132Orientation.signs 1 0x5476))).map Grid.toRows)
private def box11132_14_gram26_run0 : Option (Grid 12) := box11132_14_gram26_run0Rows.map Grid.ofRows
private theorem box11132_14_gram26_run0_eq : (box11132_14_gram0_right.bind (run row11132Orientation.signs 1 0x5476)) = box11132_14_gram26_run0 := by decide +kernel

private theorem box11132_14_gram26_run : box11132_14_gram0_right.bind (run row11132Orientation.signs 1 0x5476) = box11132_14_gram26_run0 :=
  box11132_14_gram26_run0_eq

private def box11132_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram26_run0 0 0 3 4 (81934433263382) false).map Grid.toRows)
private def box11132_14_gram26_left : Option (Grid 12) := box11132_14_gram26_leftRows.map Grid.ofRows
private theorem box11132_14_gram26_left_eq : splitChild? row11132Orientation.signs box11132_14_gram26_run0 0 0 3 4 (81934433263382) false = box11132_14_gram26_left := by decide +kernel

private def box11132_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram26_run0 0 0 3 4 (81934433263382) true).map Grid.toRows)
private def box11132_14_gram26_right : Option (Grid 12) := box11132_14_gram26_rightRows.map Grid.ofRows
private theorem box11132_14_gram26_right_eq : splitChild? row11132Orientation.signs box11132_14_gram26_run0 0 0 3 4 (81934433263382) true = box11132_14_gram26_right := by decide +kernel

private theorem box11132_14_gram27_run : box11132_14_gram26_left.bind (run row11132Orientation.signs 0 0x0) = box11132_14_gram26_left :=
  run_from_zero row11132Orientation.signs 0 box11132_14_gram26_left

private def box11132_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram26_left 0 0 4 7 (-92819141015413) false).map Grid.toRows)
private def box11132_14_gram27_left : Option (Grid 12) := box11132_14_gram27_leftRows.map Grid.ofRows
private theorem box11132_14_gram27_left_eq : splitChild? row11132Orientation.signs box11132_14_gram26_left 0 0 4 7 (-92819141015413) false = box11132_14_gram27_left := by decide +kernel

private def box11132_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram26_left 0 0 4 7 (-92819141015413) true).map Grid.toRows)
private def box11132_14_gram27_right : Option (Grid 12) := box11132_14_gram27_rightRows.map Grid.ofRows
private theorem box11132_14_gram27_right_eq : splitChild? row11132Orientation.signs box11132_14_gram26_left 0 0 4 7 (-92819141015413) true = box11132_14_gram27_right := by decide +kernel

private theorem box11132_14_gram28_run : box11132_14_gram27_left.bind (run row11132Orientation.signs 0 0x0) = box11132_14_gram27_left :=
  run_from_zero row11132Orientation.signs 0 box11132_14_gram27_left

private def box11132_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram27_left 0 0 3 4 (55356397761046) false).map Grid.toRows)
private def box11132_14_gram28_left : Option (Grid 12) := box11132_14_gram28_leftRows.map Grid.ofRows
private theorem box11132_14_gram28_left_eq : splitChild? row11132Orientation.signs box11132_14_gram27_left 0 0 3 4 (55356397761046) false = box11132_14_gram28_left := by decide +kernel

private def box11132_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram27_left 0 0 3 4 (55356397761046) true).map Grid.toRows)
private def box11132_14_gram28_right : Option (Grid 12) := box11132_14_gram28_rightRows.map Grid.ofRows
private theorem box11132_14_gram28_right_eq : splitChild? row11132Orientation.signs box11132_14_gram27_left 0 0 3 4 (55356397761046) true = box11132_14_gram28_right := by decide +kernel

private def box11132_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram28_left.bind (run row11132Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11132_14_gram29_run0 : Option (Grid 12) := box11132_14_gram29_run0Rows.map Grid.ofRows
private theorem box11132_14_gram29_run0_eq : (box11132_14_gram28_left.bind (run row11132Orientation.signs 1 0x4031)) = box11132_14_gram29_run0 := by decide +kernel

private theorem box11132_14_gram29_run : box11132_14_gram28_left.bind (run row11132Orientation.signs 1 0x4031) = box11132_14_gram29_run0 :=
  box11132_14_gram29_run0_eq

private def box11132_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram29_run0 0 0 4 7 (-112237521136595) false).map Grid.toRows)
private def box11132_14_gram29_left : Option (Grid 12) := box11132_14_gram29_leftRows.map Grid.ofRows
private theorem box11132_14_gram29_left_eq : splitChild? row11132Orientation.signs box11132_14_gram29_run0 0 0 4 7 (-112237521136595) false = box11132_14_gram29_left := by decide +kernel

private def box11132_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram29_run0 0 0 4 7 (-112237521136595) true).map Grid.toRows)
private def box11132_14_gram29_right : Option (Grid 12) := box11132_14_gram29_rightRows.map Grid.ofRows
private theorem box11132_14_gram29_right_eq : splitChild? row11132Orientation.signs box11132_14_gram29_run0 0 0 4 7 (-112237521136595) true = box11132_14_gram29_right := by decide +kernel

private def box11132_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram29_left.bind (run row11132Orientation.signs 9 0xa96465a782a5a6748574a274976472648743))).map Grid.toRows)
private def box11132_14_gram30_run0 : Option (Grid 12) := box11132_14_gram30_run0Rows.map Grid.ofRows
private theorem box11132_14_gram30_run0_eq : (box11132_14_gram29_left.bind (run row11132Orientation.signs 9 0xa96465a782a5a6748574a274976472648743)) = box11132_14_gram30_run0 := by decide +kernel

private theorem box11132_14_gram30_run : box11132_14_gram29_left.bind (run row11132Orientation.signs 9 0xa96465a782a5a6748574a274976472648743) = box11132_14_gram30_run0 :=
  box11132_14_gram30_run0_eq

private def box11132_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram30_run0 0 0 3 4 (42067380009878) false).map Grid.toRows)
private def box11132_14_gram30_left : Option (Grid 12) := box11132_14_gram30_leftRows.map Grid.ofRows
private theorem box11132_14_gram30_left_eq : splitChild? row11132Orientation.signs box11132_14_gram30_run0 0 0 3 4 (42067380009878) false = box11132_14_gram30_left := by decide +kernel

private def box11132_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram30_run0 0 0 3 4 (42067380009878) true).map Grid.toRows)
private def box11132_14_gram30_right : Option (Grid 12) := box11132_14_gram30_rightRows.map Grid.ofRows
private theorem box11132_14_gram30_right_eq : splitChild? row11132Orientation.signs box11132_14_gram30_run0 0 0 3 4 (42067380009878) true = box11132_14_gram30_right := by decide +kernel

private def box11132_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram30_left.bind (run row11132Orientation.signs 9 0x6473746363a7a374a36463a7a38787436341))).map Grid.toRows)
private def box11132_14_gram31_run0 : Option (Grid 12) := box11132_14_gram31_run0Rows.map Grid.ofRows
private theorem box11132_14_gram31_run0_eq : (box11132_14_gram30_left.bind (run row11132Orientation.signs 9 0x6473746363a7a374a36463a7a38787436341)) = box11132_14_gram31_run0 := by decide +kernel

private theorem box11132_14_gram31_run : box11132_14_gram30_left.bind (run row11132Orientation.signs 9 0x6473746363a7a374a36463a7a38787436341) = box11132_14_gram31_run0 :=
  box11132_14_gram31_run0_eq

def box11132_14_gram31 : Tree 12 := .close 9 0x6473746363a7a374a36463a7a38787436341
private theorem box11132_14_gram31_checked : box11132_14_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box11132_14_gram31_run (by decide +kernel)

private def box11132_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram30_right.bind (run row11132Orientation.signs 32 0x93b8b38686b5b694b394857487436532b480534084b9b498b075b05250a898a786a7a09763945384857493749364b7838743b2439043804354a250a2a042324084b9b498b39898a793a7a0975487a387a27642766384936487437243704384b953a898a786a7a387728470848743324084b993b898a7b384874390414031))).map Grid.toRows)
private def box11132_14_gram32_run0 : Option (Grid 12) := box11132_14_gram32_run0Rows.map Grid.ofRows
private theorem box11132_14_gram32_run0_eq : (box11132_14_gram30_right.bind (run row11132Orientation.signs 32 0x93b8b38686b5b694b394857487436532b480534084b9b498b075b05250a898a786a7a09763945384857493749364b7838743b2439043804354a250a2a042324084b9b498b39898a793a7a0975487a387a27642766384936487437243704384b953a898a786a7a387728470848743324084b993b898a7b384874390414031)) = box11132_14_gram32_run0 := by decide +kernel

private def box11132_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram32_run0.bind (run row11132Orientation.signs 31 0x93b8b38686b5b694b394857487436532b480534084b9b498b075b05250a898a786a7a09763945384857493749364b7838743b2439043804354a250a2a042))).map Grid.toRows)
private def box11132_14_gram32_run32 : Option (Grid 12) := box11132_14_gram32_run32Rows.map Grid.ofRows
private theorem box11132_14_gram32_run32_eq : (box11132_14_gram32_run0.bind (run row11132Orientation.signs 31 0x93b8b38686b5b694b394857487436532b480534084b9b498b075b05250a898a786a7a09763945384857493749364b7838743b2439043804354a250a2a042)) = box11132_14_gram32_run32 := by decide +kernel

private theorem box11132_14_gram32_run : box11132_14_gram30_right.bind (run row11132Orientation.signs 63 0x93b8b38686b5b694b394857487436532b480534084b9b498b075b05250a898a786a7a09763945384857493749364b7838743b2439043804354a250a2a042324084b9b498b39898a793a7a0975487a387a27642766384936487437243704384b953a898a786a7a387728470848743324084b993b898a7b384874390414031) = box11132_14_gram32_run32 :=
  run_from_eq row11132Orientation.signs 32 31 0x93b8b38686b5b694b394857487436532b480534084b9b498b075b05250a898a786a7a09763945384857493749364b7838743b2439043804354a250a2a042324084b9b498b39898a793a7a0975487a387a27642766384936487437243704384b953a898a786a7a387728470848743324084b993b898a7b384874390414031 box11132_14_gram32_run0_eq (box11132_14_gram32_run32_eq)

def box11132_14_gram32 : Tree 12 := .close 63 0x93b8b38686b5b694b394857487436532b480534084b9b498b075b05250a898a786a7a09763945384857493749364b7838743b2439043804354a250a2a042324084b9b498b39898a793a7a0975487a387a27642766384936487437243704384b953a898a786a7a387728470848743324084b993b898a7b384874390414031
private theorem box11132_14_gram32_checked : box11132_14_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box11132_14_gram32_run (by decide +kernel)

def box11132_14_gram30 : Tree 12 := .split 9 0xa96465a782a5a6748574a274976472648743 3 4 (42067380009878) box11132_14_gram31 box11132_14_gram32
private theorem box11132_14_gram30_checked : box11132_14_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box11132_14_gram30_run box11132_14_gram30_left_eq box11132_14_gram30_right_eq box11132_14_gram31_checked box11132_14_gram32_checked

private def box11132_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram29_right.bind (run row11132Orientation.signs 23 0x723032a882b572a48574a3748274a364a264b254704363a75487a3875476427682b572a47084a674857487548743))).map Grid.toRows)
private def box11132_14_gram33_run0 : Option (Grid 12) := box11132_14_gram33_run0Rows.map Grid.ofRows
private theorem box11132_14_gram33_run0_eq : (box11132_14_gram29_right.bind (run row11132Orientation.signs 23 0x723032a882b572a48574a3748274a364a264b254704363a75487a3875476427682b572a47084a674857487548743)) = box11132_14_gram33_run0 := by decide +kernel

private theorem box11132_14_gram33_run : box11132_14_gram29_right.bind (run row11132Orientation.signs 23 0x723032a882b572a48574a3748274a364a264b254704363a75487a3875476427682b572a47084a674857487548743) = box11132_14_gram33_run0 :=
  box11132_14_gram33_run0_eq

def box11132_14_gram33 : Tree 12 := .close 23 0x723032a882b572a48574a3748274a364a264b254704363a75487a3875476427682b572a47084a674857487548743
private theorem box11132_14_gram33_checked : box11132_14_gram33.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box11132_14_gram33_run (by decide +kernel)

def box11132_14_gram29 : Tree 12 := .split 1 0x4031 4 7 (-112237521136595) box11132_14_gram30 box11132_14_gram33
private theorem box11132_14_gram29_checked : box11132_14_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box11132_14_gram29_run box11132_14_gram29_left_eq box11132_14_gram29_right_eq box11132_14_gram30_checked box11132_14_gram33_checked

private def box11132_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram28_right.bind (run row11132Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11132_14_gram34_run0 : Option (Grid 12) := box11132_14_gram34_run0Rows.map Grid.ofRows
private theorem box11132_14_gram34_run0_eq : (box11132_14_gram28_right.bind (run row11132Orientation.signs 1 0x4031)) = box11132_14_gram34_run0 := by decide +kernel

private theorem box11132_14_gram34_run : box11132_14_gram28_right.bind (run row11132Orientation.signs 1 0x4031) = box11132_14_gram34_run0 :=
  box11132_14_gram34_run0_eq

private def box11132_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram34_run0 0 0 4 7 (-112237521136595) false).map Grid.toRows)
private def box11132_14_gram34_left : Option (Grid 12) := box11132_14_gram34_leftRows.map Grid.ofRows
private theorem box11132_14_gram34_left_eq : splitChild? row11132Orientation.signs box11132_14_gram34_run0 0 0 4 7 (-112237521136595) false = box11132_14_gram34_left := by decide +kernel

private def box11132_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram34_run0 0 0 4 7 (-112237521136595) true).map Grid.toRows)
private def box11132_14_gram34_right : Option (Grid 12) := box11132_14_gram34_rightRows.map Grid.ofRows
private theorem box11132_14_gram34_right_eq : splitChild? row11132Orientation.signs box11132_14_gram34_run0 0 0 4 7 (-112237521136595) true = box11132_14_gram34_right := by decide +kernel

private def box11132_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram34_left.bind (run row11132Orientation.signs 9 0x708484b998a7a296a964a674976472648743))).map Grid.toRows)
private def box11132_14_gram35_run0 : Option (Grid 12) := box11132_14_gram35_run0Rows.map Grid.ofRows
private theorem box11132_14_gram35_run0_eq : (box11132_14_gram34_left.bind (run row11132Orientation.signs 9 0x708484b998a7a296a964a674976472648743)) = box11132_14_gram35_run0 := by decide +kernel

private theorem box11132_14_gram35_run : box11132_14_gram34_left.bind (run row11132Orientation.signs 9 0x708484b998a7a296a964a674976472648743) = box11132_14_gram35_run0 :=
  box11132_14_gram35_run0_eq

private def box11132_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram35_run0 0 0 3 4 (68645415512214) false).map Grid.toRows)
private def box11132_14_gram35_left : Option (Grid 12) := box11132_14_gram35_leftRows.map Grid.ofRows
private theorem box11132_14_gram35_left_eq : splitChild? row11132Orientation.signs box11132_14_gram35_run0 0 0 3 4 (68645415512214) false = box11132_14_gram35_left := by decide +kernel

private def box11132_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram35_run0 0 0 3 4 (68645415512214) true).map Grid.toRows)
private def box11132_14_gram35_right : Option (Grid 12) := box11132_14_gram35_rightRows.map Grid.ofRows
private theorem box11132_14_gram35_right_eq : splitChild? row11132Orientation.signs box11132_14_gram35_run0 0 0 3 4 (68645415512214) true = box11132_14_gram35_right := by decide +kernel

private def box11132_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram35_left.bind (run row11132Orientation.signs 4 0x9384324093644031))).map Grid.toRows)
private def box11132_14_gram36_run0 : Option (Grid 12) := box11132_14_gram36_run0Rows.map Grid.ofRows
private theorem box11132_14_gram36_run0_eq : (box11132_14_gram35_left.bind (run row11132Orientation.signs 4 0x9384324093644031)) = box11132_14_gram36_run0 := by decide +kernel

private theorem box11132_14_gram36_run : box11132_14_gram35_left.bind (run row11132Orientation.signs 4 0x9384324093644031) = box11132_14_gram36_run0 :=
  box11132_14_gram36_run0_eq

private def box11132_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram36_run0 0 0 4 7 (-121946711197186) false).map Grid.toRows)
private def box11132_14_gram36_left : Option (Grid 12) := box11132_14_gram36_leftRows.map Grid.ofRows
private theorem box11132_14_gram36_left_eq : splitChild? row11132Orientation.signs box11132_14_gram36_run0 0 0 4 7 (-121946711197186) false = box11132_14_gram36_left := by decide +kernel

private def box11132_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram36_run0 0 0 4 7 (-121946711197186) true).map Grid.toRows)
private def box11132_14_gram36_right : Option (Grid 12) := box11132_14_gram36_rightRows.map Grid.ofRows
private theorem box11132_14_gram36_right_eq : splitChild? row11132Orientation.signs box11132_14_gram36_run0 0 0 4 7 (-121946711197186) true = box11132_14_gram36_right := by decide +kernel

private def box11132_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram36_left.bind (run row11132Orientation.signs 17 0x84b9b482824084b998a782b58574a964b243804384b9b498b39898a7a67497648743))).map Grid.toRows)
private def box11132_14_gram37_run0 : Option (Grid 12) := box11132_14_gram37_run0Rows.map Grid.ofRows
private theorem box11132_14_gram37_run0_eq : (box11132_14_gram36_left.bind (run row11132Orientation.signs 17 0x84b9b482824084b998a782b58574a964b243804384b9b498b39898a7a67497648743)) = box11132_14_gram37_run0 := by decide +kernel

private theorem box11132_14_gram37_run : box11132_14_gram36_left.bind (run row11132Orientation.signs 17 0x84b9b482824084b998a782b58574a964b243804384b9b498b39898a7a67497648743) = box11132_14_gram37_run0 :=
  box11132_14_gram37_run0_eq

def box11132_14_gram37 : Tree 12 := .close 17 0x84b9b482824084b998a782b58574a964b243804384b9b498b39898a7a67497648743
private theorem box11132_14_gram37_checked : box11132_14_gram37.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box11132_14_gram37_run (by decide +kernel)

private def box11132_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram36_right.bind (run row11132Orientation.signs 28 0x20a8a09782b585749074a96480738743b243704354a29042824084b9b498b39898a754a792a6a276427682a57084a6748574976487437243))).map Grid.toRows)
private def box11132_14_gram38_run0 : Option (Grid 12) := box11132_14_gram38_run0Rows.map Grid.ofRows
private theorem box11132_14_gram38_run0_eq : (box11132_14_gram36_right.bind (run row11132Orientation.signs 28 0x20a8a09782b585749074a96480738743b243704354a29042824084b9b498b39898a754a792a6a276427682a57084a6748574976487437243)) = box11132_14_gram38_run0 := by decide +kernel

private theorem box11132_14_gram38_run : box11132_14_gram36_right.bind (run row11132Orientation.signs 28 0x20a8a09782b585749074a96480738743b243704354a29042824084b9b498b39898a754a792a6a276427682a57084a6748574976487437243) = box11132_14_gram38_run0 :=
  box11132_14_gram38_run0_eq

def box11132_14_gram38 : Tree 12 := .close 28 0x20a8a09782b585749074a96480738743b243704354a29042824084b9b498b39898a754a792a6a276427682a57084a6748574976487437243
private theorem box11132_14_gram38_checked : box11132_14_gram38.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box11132_14_gram38_run (by decide +kernel)

def box11132_14_gram36 : Tree 12 := .split 4 0x9384324093644031 4 7 (-121946711197186) box11132_14_gram37 box11132_14_gram38
private theorem box11132_14_gram36_checked : box11132_14_gram36.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box11132_14_gram36_run box11132_14_gram36_left_eq box11132_14_gram36_right_eq box11132_14_gram37_checked box11132_14_gram38_checked

private def box11132_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram35_right.bind (run row11132Orientation.signs 24 0xa097b24350a29062b498b398a0976084986492439043324084b993b898a786a7b3849364708387438643804390414031))).map Grid.toRows)
private def box11132_14_gram39_run0 : Option (Grid 12) := box11132_14_gram39_run0Rows.map Grid.ofRows
private theorem box11132_14_gram39_run0_eq : (box11132_14_gram35_right.bind (run row11132Orientation.signs 24 0xa097b24350a29062b498b398a0976084986492439043324084b993b898a786a7b3849364708387438643804390414031)) = box11132_14_gram39_run0 := by decide +kernel

private theorem box11132_14_gram39_run : box11132_14_gram35_right.bind (run row11132Orientation.signs 24 0xa097b24350a29062b498b398a0976084986492439043324084b993b898a786a7b3849364708387438643804390414031) = box11132_14_gram39_run0 :=
  box11132_14_gram39_run0_eq

private def box11132_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram39_run0 0 0 4 7 (-121946711197186) false).map Grid.toRows)
private def box11132_14_gram39_left : Option (Grid 12) := box11132_14_gram39_leftRows.map Grid.ofRows
private theorem box11132_14_gram39_left_eq : splitChild? row11132Orientation.signs box11132_14_gram39_run0 0 0 4 7 (-121946711197186) false = box11132_14_gram39_left := by decide +kernel

private def box11132_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram39_run0 0 0 4 7 (-121946711197186) true).map Grid.toRows)
private def box11132_14_gram39_right : Option (Grid 12) := box11132_14_gram39_rightRows.map Grid.ofRows
private theorem box11132_14_gram39_right_eq : splitChild? row11132Orientation.signs box11132_14_gram39_run0 0 0 4 7 (-121946711197186) true = box11132_14_gram39_right := by decide +kernel

private def box11132_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram39_left.bind (run row11132Orientation.signs 8 0x84b9986484b998a786a7a67497648743))).map Grid.toRows)
private def box11132_14_gram40_run0 : Option (Grid 12) := box11132_14_gram40_run0Rows.map Grid.ofRows
private theorem box11132_14_gram40_run0_eq : (box11132_14_gram39_left.bind (run row11132Orientation.signs 8 0x84b9986484b998a786a7a67497648743)) = box11132_14_gram40_run0 := by decide +kernel

private theorem box11132_14_gram40_run : box11132_14_gram39_left.bind (run row11132Orientation.signs 8 0x84b9986484b998a786a7a67497648743) = box11132_14_gram40_run0 :=
  box11132_14_gram40_run0_eq

def box11132_14_gram40 : Tree 12 := .close 8 0x84b9986484b998a786a7a67497648743
private theorem box11132_14_gram40_checked : box11132_14_gram40.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box11132_14_gram40_run (by decide +kernel)

private def box11132_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram39_right.bind (run row11132Orientation.signs 32 0x76b4b794b694b784b482b742b490b240824084b9b498b09898a7427682b58574a964b783b243b0438043b0629062b05284b9b498b39898a754a792a672a6547660a45084a674857490749764))).map Grid.toRows)
private def box11132_14_gram41_run0 : Option (Grid 12) := box11132_14_gram41_run0Rows.map Grid.ofRows
private theorem box11132_14_gram41_run0_eq : (box11132_14_gram39_right.bind (run row11132Orientation.signs 32 0x76b4b794b694b784b482b742b490b240824084b9b498b09898a7427682b58574a964b783b243b0438043b0629062b05284b9b498b39898a754a792a672a6547660a45084a674857490749764)) = box11132_14_gram41_run0 := by decide +kernel

private def box11132_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram41_run0.bind (run row11132Orientation.signs 6 0x76b4b794b694b784b482b742))).map Grid.toRows)
private def box11132_14_gram41_run32 : Option (Grid 12) := box11132_14_gram41_run32Rows.map Grid.ofRows
private theorem box11132_14_gram41_run32_eq : (box11132_14_gram41_run0.bind (run row11132Orientation.signs 6 0x76b4b794b694b784b482b742)) = box11132_14_gram41_run32 := by decide +kernel

private theorem box11132_14_gram41_run : box11132_14_gram39_right.bind (run row11132Orientation.signs 38 0x76b4b794b694b784b482b742b490b240824084b9b498b09898a7427682b58574a964b783b243b0438043b0629062b05284b9b498b39898a754a792a672a6547660a45084a674857490749764) = box11132_14_gram41_run32 :=
  run_from_eq row11132Orientation.signs 32 6 0x76b4b794b694b784b482b742b490b240824084b9b498b09898a7427682b58574a964b783b243b0438043b0629062b05284b9b498b39898a754a792a672a6547660a45084a674857490749764 box11132_14_gram41_run0_eq (box11132_14_gram41_run32_eq)

def box11132_14_gram41 : Tree 12 := .close 38 0x76b4b794b694b784b482b742b490b240824084b9b498b09898a7427682b58574a964b783b243b0438043b0629062b05284b9b498b39898a754a792a672a6547660a45084a674857490749764
private theorem box11132_14_gram41_checked : box11132_14_gram41.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box11132_14_gram41_run (by decide +kernel)

def box11132_14_gram39 : Tree 12 := .split 24 0xa097b24350a29062b498b398a0976084986492439043324084b993b898a786a7b3849364708387438643804390414031 4 7 (-121946711197186) box11132_14_gram40 box11132_14_gram41
private theorem box11132_14_gram39_checked : box11132_14_gram39.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box11132_14_gram39_run box11132_14_gram39_left_eq box11132_14_gram39_right_eq box11132_14_gram40_checked box11132_14_gram41_checked

def box11132_14_gram35 : Tree 12 := .split 9 0x708484b998a7a296a964a674976472648743 3 4 (68645415512214) box11132_14_gram36 box11132_14_gram39
private theorem box11132_14_gram35_checked : box11132_14_gram35.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box11132_14_gram35_run box11132_14_gram35_left_eq box11132_14_gram35_right_eq box11132_14_gram36_checked box11132_14_gram39_checked

private def box11132_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram34_right.bind (run row11132Orientation.signs 22 0x7243427672a4427672a43240427672a460849264427672a4a96486a754a792a6427672a4a674976472648740))).map Grid.toRows)
private def box11132_14_gram42_run0 : Option (Grid 12) := box11132_14_gram42_run0Rows.map Grid.ofRows
private theorem box11132_14_gram42_run0_eq : (box11132_14_gram34_right.bind (run row11132Orientation.signs 22 0x7243427672a4427672a43240427672a460849264427672a4a96486a754a792a6427672a4a674976472648740)) = box11132_14_gram42_run0 := by decide +kernel

private theorem box11132_14_gram42_run : box11132_14_gram34_right.bind (run row11132Orientation.signs 22 0x7243427672a4427672a43240427672a460849264427672a4a96486a754a792a6427672a4a674976472648740) = box11132_14_gram42_run0 :=
  box11132_14_gram42_run0_eq

private def box11132_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram42_run0 0 0 3 4 (68645415512214) false).map Grid.toRows)
private def box11132_14_gram42_left : Option (Grid 12) := box11132_14_gram42_leftRows.map Grid.ofRows
private theorem box11132_14_gram42_left_eq : splitChild? row11132Orientation.signs box11132_14_gram42_run0 0 0 3 4 (68645415512214) false = box11132_14_gram42_left := by decide +kernel

private def box11132_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram42_run0 0 0 3 4 (68645415512214) true).map Grid.toRows)
private def box11132_14_gram42_right : Option (Grid 12) := box11132_14_gram42_rightRows.map Grid.ofRows
private theorem box11132_14_gram42_right_eq : splitChild? row11132Orientation.signs box11132_14_gram42_run0 0 0 3 4 (68645415512214) true = box11132_14_gram42_right := by decide +kernel

private def box11132_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram42_left.bind (run row11132Orientation.signs 4 0x3074704370424031))).map Grid.toRows)
private def box11132_14_gram43_run0 : Option (Grid 12) := box11132_14_gram43_run0Rows.map Grid.ofRows
private theorem box11132_14_gram43_run0_eq : (box11132_14_gram42_left.bind (run row11132Orientation.signs 4 0x3074704370424031)) = box11132_14_gram43_run0 := by decide +kernel

private theorem box11132_14_gram43_run : box11132_14_gram42_left.bind (run row11132Orientation.signs 4 0x3074704370424031) = box11132_14_gram43_run0 :=
  box11132_14_gram43_run0_eq

def box11132_14_gram43 : Tree 12 := .close 4 0x3074704370424031
private theorem box11132_14_gram43_checked : box11132_14_gram43.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box11132_14_gram43_run (by decide +kernel)

private def box11132_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram42_right.bind (run row11132Orientation.signs 32 0x845085b995b898a798b550849574a96454a28732854085b950a898a795a7a276427682b572a4a674957485749764b254724354a250a284a082a098408740824032407430a097a276427682b572a4857490747243804370439062a04270424031))).map Grid.toRows)
private def box11132_14_gram44_run0 : Option (Grid 12) := box11132_14_gram44_run0Rows.map Grid.ofRows
private theorem box11132_14_gram44_run0_eq : (box11132_14_gram42_right.bind (run row11132Orientation.signs 32 0x845085b995b898a798b550849574a96454a28732854085b950a898a795a7a276427682b572a4a674957485749764b254724354a250a284a082a098408740824032407430a097a276427682b572a4857490747243804370439062a04270424031)) = box11132_14_gram44_run0 := by decide +kernel

private def box11132_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram44_run0.bind (run row11132Orientation.signs 16 0x845085b995b898a798b550849574a96454a28732854085b950a898a795a7a276))).map Grid.toRows)
private def box11132_14_gram44_run32 : Option (Grid 12) := box11132_14_gram44_run32Rows.map Grid.ofRows
private theorem box11132_14_gram44_run32_eq : (box11132_14_gram44_run0.bind (run row11132Orientation.signs 16 0x845085b995b898a798b550849574a96454a28732854085b950a898a795a7a276)) = box11132_14_gram44_run32 := by decide +kernel

private theorem box11132_14_gram44_run : box11132_14_gram42_right.bind (run row11132Orientation.signs 48 0x845085b995b898a798b550849574a96454a28732854085b950a898a795a7a276427682b572a4a674957485749764b254724354a250a284a082a098408740824032407430a097a276427682b572a4857490747243804370439062a04270424031) = box11132_14_gram44_run32 :=
  run_from_eq row11132Orientation.signs 32 16 0x845085b995b898a798b550849574a96454a28732854085b950a898a795a7a276427682b572a4a674957485749764b254724354a250a284a082a098408740824032407430a097a276427682b572a4857490747243804370439062a04270424031 box11132_14_gram44_run0_eq (box11132_14_gram44_run32_eq)

def box11132_14_gram44 : Tree 12 := .close 48 0x845085b995b898a798b550849574a96454a28732854085b950a898a795a7a276427682b572a4a674957485749764b254724354a250a284a082a098408740824032407430a097a276427682b572a4857490747243804370439062a04270424031
private theorem box11132_14_gram44_checked : box11132_14_gram44.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box11132_14_gram44_run (by decide +kernel)

def box11132_14_gram42 : Tree 12 := .split 22 0x7243427672a4427672a43240427672a460849264427672a4a96486a754a792a6427672a4a674976472648740 3 4 (68645415512214) box11132_14_gram43 box11132_14_gram44
private theorem box11132_14_gram42_checked : box11132_14_gram42.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box11132_14_gram42_run box11132_14_gram42_left_eq box11132_14_gram42_right_eq box11132_14_gram43_checked box11132_14_gram44_checked

def box11132_14_gram34 : Tree 12 := .split 1 0x4031 4 7 (-112237521136595) box11132_14_gram35 box11132_14_gram42
private theorem box11132_14_gram34_checked : box11132_14_gram34.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box11132_14_gram34_run box11132_14_gram34_left_eq box11132_14_gram34_right_eq box11132_14_gram35_checked box11132_14_gram42_checked

def box11132_14_gram28 : Tree 12 := .split 0 0x0 3 4 (55356397761046) box11132_14_gram29 box11132_14_gram34
private theorem box11132_14_gram28_checked : box11132_14_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box11132_14_gram28_run box11132_14_gram28_left_eq box11132_14_gram28_right_eq box11132_14_gram29_checked box11132_14_gram34_checked

private def box11132_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram27_right.bind (run row11132Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11132_14_gram45_run0 : Option (Grid 12) := box11132_14_gram45_run0Rows.map Grid.ofRows
private theorem box11132_14_gram45_run0_eq : (box11132_14_gram27_right.bind (run row11132Orientation.signs 2 0xa065a674)) = box11132_14_gram45_run0 := by decide +kernel

private theorem box11132_14_gram45_run : box11132_14_gram27_right.bind (run row11132Orientation.signs 2 0xa065a674) = box11132_14_gram45_run0 :=
  box11132_14_gram45_run0_eq

def box11132_14_gram45 : Tree 12 := .close 2 0xa065a674
private theorem box11132_14_gram45_checked : box11132_14_gram45.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box11132_14_gram45_run (by decide +kernel)

def box11132_14_gram27 : Tree 12 := .split 0 0x0 4 7 (-92819141015413) box11132_14_gram28 box11132_14_gram45
private theorem box11132_14_gram27_checked : box11132_14_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box11132_14_gram27_run box11132_14_gram27_left_eq box11132_14_gram27_right_eq box11132_14_gram28_checked box11132_14_gram45_checked

private def box11132_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram26_right.bind (run row11132Orientation.signs 7 0x70844031431087a3a34284314031))).map Grid.toRows)
private def box11132_14_gram46_run0 : Option (Grid 12) := box11132_14_gram46_run0Rows.map Grid.ofRows
private theorem box11132_14_gram46_run0_eq : (box11132_14_gram26_right.bind (run row11132Orientation.signs 7 0x70844031431087a3a34284314031)) = box11132_14_gram46_run0 := by decide +kernel

private theorem box11132_14_gram46_run : box11132_14_gram26_right.bind (run row11132Orientation.signs 7 0x70844031431087a3a34284314031) = box11132_14_gram46_run0 :=
  box11132_14_gram46_run0_eq

private def box11132_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram46_run0 0 0 4 7 (-93626208136579) false).map Grid.toRows)
private def box11132_14_gram46_left : Option (Grid 12) := box11132_14_gram46_leftRows.map Grid.ofRows
private theorem box11132_14_gram46_left_eq : splitChild? row11132Orientation.signs box11132_14_gram46_run0 0 0 4 7 (-93626208136579) false = box11132_14_gram46_left := by decide +kernel

private def box11132_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram46_run0 0 0 4 7 (-93626208136579) true).map Grid.toRows)
private def box11132_14_gram46_right : Option (Grid 12) := box11132_14_gram46_rightRows.map Grid.ofRows
private theorem box11132_14_gram46_right_eq : splitChild? row11132Orientation.signs box11132_14_gram46_run0 0 0 4 7 (-93626208136579) true = box11132_14_gram46_right := by decide +kernel

private def box11132_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram46_left.bind (run row11132Orientation.signs 3 0x431040314310))).map Grid.toRows)
private def box11132_14_gram47_run0 : Option (Grid 12) := box11132_14_gram47_run0Rows.map Grid.ofRows
private theorem box11132_14_gram47_run0_eq : (box11132_14_gram46_left.bind (run row11132Orientation.signs 3 0x431040314310)) = box11132_14_gram47_run0 := by decide +kernel

private theorem box11132_14_gram47_run : box11132_14_gram46_left.bind (run row11132Orientation.signs 3 0x431040314310) = box11132_14_gram47_run0 :=
  box11132_14_gram47_run0_eq

private def box11132_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram47_run0 0 0 4 7 (-112641054697178) false).map Grid.toRows)
private def box11132_14_gram47_left : Option (Grid 12) := box11132_14_gram47_leftRows.map Grid.ofRows
private theorem box11132_14_gram47_left_eq : splitChild? row11132Orientation.signs box11132_14_gram47_run0 0 0 4 7 (-112641054697178) false = box11132_14_gram47_left := by decide +kernel

private def box11132_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram47_run0 0 0 4 7 (-112641054697178) true).map Grid.toRows)
private def box11132_14_gram47_right : Option (Grid 12) := box11132_14_gram47_rightRows.map Grid.ofRows
private theorem box11132_14_gram47_right_eq : splitChild? row11132Orientation.signs box11132_14_gram47_run0 0 0 4 7 (-112641054697178) true = box11132_14_gram47_right := by decide +kernel

private def box11132_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram47_left.bind (run row11132Orientation.signs 11 0x84b9986484b9986484b998a7a96486a7a67497648743))).map Grid.toRows)
private def box11132_14_gram48_run0 : Option (Grid 12) := box11132_14_gram48_run0Rows.map Grid.ofRows
private theorem box11132_14_gram48_run0_eq : (box11132_14_gram47_left.bind (run row11132Orientation.signs 11 0x84b9986484b9986484b998a7a96486a7a67497648743)) = box11132_14_gram48_run0 := by decide +kernel

private theorem box11132_14_gram48_run : box11132_14_gram47_left.bind (run row11132Orientation.signs 11 0x84b9986484b9986484b998a7a96486a7a67497648743) = box11132_14_gram48_run0 :=
  box11132_14_gram48_run0_eq

def box11132_14_gram48 : Tree 12 := .close 11 0x84b9986484b9986484b998a7a96486a7a67497648743
private theorem box11132_14_gram48_checked : box11132_14_gram48.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box11132_14_gram48_run (by decide +kernel)

private def box11132_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram47_right.bind (run row11132Orientation.signs 29 0x508485749274a2647264b25450a286a7427672a4427672a487a354a2a342a042427672a4427672a4427672a4a964a26454a7427672a4a6749764))).map Grid.toRows)
private def box11132_14_gram49_run0 : Option (Grid 12) := box11132_14_gram49_run0Rows.map Grid.ofRows
private theorem box11132_14_gram49_run0_eq : (box11132_14_gram47_right.bind (run row11132Orientation.signs 29 0x508485749274a2647264b25450a286a7427672a4427672a487a354a2a342a042427672a4427672a4427672a4a964a26454a7427672a4a6749764)) = box11132_14_gram49_run0 := by decide +kernel

private theorem box11132_14_gram49_run : box11132_14_gram47_right.bind (run row11132Orientation.signs 29 0x508485749274a2647264b25450a286a7427672a4427672a487a354a2a342a042427672a4427672a4427672a4a964a26454a7427672a4a6749764) = box11132_14_gram49_run0 :=
  box11132_14_gram49_run0_eq

private def box11132_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram49_run0 0 0 3 4 (99249672762387) false).map Grid.toRows)
private def box11132_14_gram49_left : Option (Grid 12) := box11132_14_gram49_leftRows.map Grid.ofRows
private theorem box11132_14_gram49_left_eq : splitChild? row11132Orientation.signs box11132_14_gram49_run0 0 0 3 4 (99249672762387) false = box11132_14_gram49_left := by decide +kernel

private def box11132_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_14_gram49_run0 0 0 3 4 (99249672762387) true).map Grid.toRows)
private def box11132_14_gram49_right : Option (Grid 12) := box11132_14_gram49_rightRows.map Grid.ofRows
private theorem box11132_14_gram49_right_eq : splitChild? row11132Orientation.signs box11132_14_gram49_run0 0 0 3 4 (99249672762387) true = box11132_14_gram49_right := by decide +kernel

private def box11132_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram49_left.bind (run row11132Orientation.signs 15 0x84b9b48084b9b48098a7b05250a2a097508490747083804354a290624031))).map Grid.toRows)
private def box11132_14_gram50_run0 : Option (Grid 12) := box11132_14_gram50_run0Rows.map Grid.ofRows
private theorem box11132_14_gram50_run0_eq : (box11132_14_gram49_left.bind (run row11132Orientation.signs 15 0x84b9b48084b9b48098a7b05250a2a097508490747083804354a290624031)) = box11132_14_gram50_run0 := by decide +kernel

private theorem box11132_14_gram50_run : box11132_14_gram49_left.bind (run row11132Orientation.signs 15 0x84b9b48084b9b48098a7b05250a2a097508490747083804354a290624031) = box11132_14_gram50_run0 :=
  box11132_14_gram50_run0_eq

def box11132_14_gram50 : Tree 12 := .close 15 0x84b9b48084b9b48098a7b05250a2a097508490747083804354a290624031
private theorem box11132_14_gram50_checked : box11132_14_gram50.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box11132_14_gram50_run (by decide +kernel)

private def box11132_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram49_right.bind (run row11132Orientation.signs 23 0xb094b0849074b4829062b042403182404310b498427682b572a460848674857498648643804354a2b05284314031))).map Grid.toRows)
private def box11132_14_gram51_run0 : Option (Grid 12) := box11132_14_gram51_run0Rows.map Grid.ofRows
private theorem box11132_14_gram51_run0_eq : (box11132_14_gram49_right.bind (run row11132Orientation.signs 23 0xb094b0849074b4829062b042403182404310b498427682b572a460848674857498648643804354a2b05284314031)) = box11132_14_gram51_run0 := by decide +kernel

private theorem box11132_14_gram51_run : box11132_14_gram49_right.bind (run row11132Orientation.signs 23 0xb094b0849074b4829062b042403182404310b498427682b572a460848674857498648643804354a2b05284314031) = box11132_14_gram51_run0 :=
  box11132_14_gram51_run0_eq

def box11132_14_gram51 : Tree 12 := .close 23 0xb094b0849074b4829062b042403182404310b498427682b572a460848674857498648643804354a2b05284314031
private theorem box11132_14_gram51_checked : box11132_14_gram51.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box11132_14_gram51_run (by decide +kernel)

def box11132_14_gram49 : Tree 12 := .split 29 0x508485749274a2647264b25450a286a7427672a4427672a487a354a2a342a042427672a4427672a4427672a4a964a26454a7427672a4a6749764 3 4 (99249672762387) box11132_14_gram50 box11132_14_gram51
private theorem box11132_14_gram49_checked : box11132_14_gram49.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box11132_14_gram49_run box11132_14_gram49_left_eq box11132_14_gram49_right_eq box11132_14_gram50_checked box11132_14_gram51_checked

def box11132_14_gram47 : Tree 12 := .split 3 0x431040314310 4 7 (-112641054697178) box11132_14_gram48 box11132_14_gram49
private theorem box11132_14_gram47_checked : box11132_14_gram47.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box11132_14_gram47_run box11132_14_gram47_left_eq box11132_14_gram47_right_eq box11132_14_gram48_checked box11132_14_gram49_checked

private def box11132_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_14_gram46_right.bind (run row11132Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11132_14_gram52_run0 : Option (Grid 12) := box11132_14_gram52_run0Rows.map Grid.ofRows
private theorem box11132_14_gram52_run0_eq : (box11132_14_gram46_right.bind (run row11132Orientation.signs 2 0xa065a674)) = box11132_14_gram52_run0 := by decide +kernel

private theorem box11132_14_gram52_run : box11132_14_gram46_right.bind (run row11132Orientation.signs 2 0xa065a674) = box11132_14_gram52_run0 :=
  box11132_14_gram52_run0_eq

def box11132_14_gram52 : Tree 12 := .close 2 0xa065a674
private theorem box11132_14_gram52_checked : box11132_14_gram52.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box11132_14_gram52_run (by decide +kernel)

def box11132_14_gram46 : Tree 12 := .split 7 0x70844031431087a3a34284314031 4 7 (-93626208136579) box11132_14_gram47 box11132_14_gram52
private theorem box11132_14_gram46_checked : box11132_14_gram46.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box11132_14_gram46_run box11132_14_gram46_left_eq box11132_14_gram46_right_eq box11132_14_gram47_checked box11132_14_gram52_checked

def box11132_14_gram26 : Tree 12 := .split 1 0x5476 3 4 (81934433263382) box11132_14_gram27 box11132_14_gram46
private theorem box11132_14_gram26_checked : box11132_14_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_14_gram26_run box11132_14_gram26_left_eq box11132_14_gram26_right_eq box11132_14_gram27_checked box11132_14_gram46_checked

def box11132_14_gram0 : Tree 12 := .split 2 0xb384a342 4 7 (-131655901257777) box11132_14_gram1 box11132_14_gram26
private theorem box11132_14_gram0_checked : box11132_14_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_14_start = true :=
  Tree.checkToFrom_split_eq box11132_14_gram0_run box11132_14_gram0_left_eq box11132_14_gram0_right_eq box11132_14_gram1_checked box11132_14_gram26_checked

def box11132_14 : CoherenceTree 12 := .box box11132_14_gram0

theorem box11132_14_checked : box11132_14.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11132_14_gram0)
    box11132_14_start_eq box11132_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
