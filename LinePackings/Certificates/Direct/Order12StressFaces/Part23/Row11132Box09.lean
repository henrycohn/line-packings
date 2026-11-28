module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11132_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11132_9_start : Option (Grid 12) := box11132_9_startRows.map Grid.ofRows
private theorem box11132_9_start_eq : (some (angleStart row11132Pattern row11132Cuts (207112806300908, 207482242207841))) = box11132_9_start := by decide +kernel

private def box11132_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_start.bind (run row11132Orientation.signs 3 0x82a474a27261))).map Grid.toRows)
private def box11132_9_gram0_run0 : Option (Grid 12) := box11132_9_gram0_run0Rows.map Grid.ofRows
private theorem box11132_9_gram0_run0_eq : (box11132_9_start.bind (run row11132Orientation.signs 3 0x82a474a27261)) = box11132_9_gram0_run0 := by decide +kernel

private theorem box11132_9_gram0_run : box11132_9_start.bind (run row11132Orientation.signs 3 0x82a474a27261) = box11132_9_gram0_run0 :=
  box11132_9_gram0_run0_eq

private def box11132_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram0_run0 0 0 4 7 (-127510025313596) false).map Grid.toRows)
private def box11132_9_gram0_left : Option (Grid 12) := box11132_9_gram0_leftRows.map Grid.ofRows
private theorem box11132_9_gram0_left_eq : splitChild? row11132Orientation.signs box11132_9_gram0_run0 0 0 4 7 (-127510025313596) false = box11132_9_gram0_left := by decide +kernel

private def box11132_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram0_run0 0 0 4 7 (-127510025313596) true).map Grid.toRows)
private def box11132_9_gram0_right : Option (Grid 12) := box11132_9_gram0_rightRows.map Grid.ofRows
private theorem box11132_9_gram0_right_eq : splitChild? row11132Orientation.signs box11132_9_gram0_run0 0 0 4 7 (-127510025313596) true = box11132_9_gram0_right := by decide +kernel

private theorem box11132_9_gram1_run : box11132_9_gram0_left.bind (run row11132Orientation.signs 0 0x0) = box11132_9_gram0_left :=
  run_from_zero row11132Orientation.signs 0 box11132_9_gram0_left

private def box11132_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram0_left 0 0 3 4 (72198795311850) false).map Grid.toRows)
private def box11132_9_gram1_left : Option (Grid 12) := box11132_9_gram1_leftRows.map Grid.ofRows
private theorem box11132_9_gram1_left_eq : splitChild? row11132Orientation.signs box11132_9_gram0_left 0 0 3 4 (72198795311850) false = box11132_9_gram1_left := by decide +kernel

private def box11132_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram0_left 0 0 3 4 (72198795311850) true).map Grid.toRows)
private def box11132_9_gram1_right : Option (Grid 12) := box11132_9_gram1_rightRows.map Grid.ofRows
private theorem box11132_9_gram1_right_eq : splitChild? row11132Orientation.signs box11132_9_gram0_left 0 0 3 4 (72198795311850) true = box11132_9_gram1_right := by decide +kernel

private theorem box11132_9_gram2_run : box11132_9_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_9_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_9_gram1_left

private def box11132_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram1_left 0 0 4 7 (-167496133760719) false).map Grid.toRows)
private def box11132_9_gram2_left : Option (Grid 12) := box11132_9_gram2_leftRows.map Grid.ofRows
private theorem box11132_9_gram2_left_eq : splitChild? row11132Orientation.signs box11132_9_gram1_left 0 0 4 7 (-167496133760719) false = box11132_9_gram2_left := by decide +kernel

private def box11132_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram1_left 0 0 4 7 (-167496133760719) true).map Grid.toRows)
private def box11132_9_gram2_right : Option (Grid 12) := box11132_9_gram2_rightRows.map Grid.ofRows
private theorem box11132_9_gram2_right_eq : splitChild? row11132Orientation.signs box11132_9_gram1_left 0 0 4 7 (-167496133760719) true = box11132_9_gram2_right := by decide +kernel

private theorem box11132_9_gram3_run : box11132_9_gram2_left.bind (run row11132Orientation.signs 0 0x0) = box11132_9_gram2_left :=
  run_from_zero row11132Orientation.signs 0 box11132_9_gram2_left

private def box11132_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram2_left 0 0 4 7 (-187489187984280) false).map Grid.toRows)
private def box11132_9_gram3_left : Option (Grid 12) := box11132_9_gram3_leftRows.map Grid.ofRows
private theorem box11132_9_gram3_left_eq : splitChild? row11132Orientation.signs box11132_9_gram2_left 0 0 4 7 (-187489187984280) false = box11132_9_gram3_left := by decide +kernel

private def box11132_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram2_left 0 0 4 7 (-187489187984280) true).map Grid.toRows)
private def box11132_9_gram3_right : Option (Grid 12) := box11132_9_gram3_rightRows.map Grid.ofRows
private theorem box11132_9_gram3_right_eq : splitChild? row11132Orientation.signs box11132_9_gram2_left 0 0 4 7 (-187489187984280) true = box11132_9_gram3_right := by decide +kernel

private def box11132_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram3_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_9_gram4_run0 : Option (Grid 12) := box11132_9_gram4_run0Rows.map Grid.ofRows
private theorem box11132_9_gram4_run0_eq : (box11132_9_gram3_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_9_gram4_run0 := by decide +kernel

private theorem box11132_9_gram4_run : box11132_9_gram3_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_9_gram4_run0 :=
  box11132_9_gram4_run0_eq

def box11132_9_gram4 : Tree 12 := .close 1 0x7041
private theorem box11132_9_gram4_checked : box11132_9_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box11132_9_gram4_run (by decide +kernel)

private theorem box11132_9_gram5_run : box11132_9_gram3_right.bind (run row11132Orientation.signs 0 0x0) = box11132_9_gram3_right :=
  run_from_zero row11132Orientation.signs 0 box11132_9_gram3_right

private def box11132_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram3_right 0 0 3 4 (38521784714806) false).map Grid.toRows)
private def box11132_9_gram5_left : Option (Grid 12) := box11132_9_gram5_leftRows.map Grid.ofRows
private theorem box11132_9_gram5_left_eq : splitChild? row11132Orientation.signs box11132_9_gram3_right 0 0 3 4 (38521784714806) false = box11132_9_gram5_left := by decide +kernel

private def box11132_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram3_right 0 0 3 4 (38521784714806) true).map Grid.toRows)
private def box11132_9_gram5_right : Option (Grid 12) := box11132_9_gram5_rightRows.map Grid.ofRows
private theorem box11132_9_gram5_right_eq : splitChild? row11132Orientation.signs box11132_9_gram3_right 0 0 3 4 (38521784714806) true = box11132_9_gram5_right := by decide +kernel

private def box11132_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram5_left.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_9_gram6_run0 : Option (Grid 12) := box11132_9_gram6_run0Rows.map Grid.ofRows
private theorem box11132_9_gram6_run0_eq : (box11132_9_gram5_left.bind (run row11132Orientation.signs 1 0x8743)) = box11132_9_gram6_run0 := by decide +kernel

private theorem box11132_9_gram6_run : box11132_9_gram5_left.bind (run row11132Orientation.signs 1 0x8743) = box11132_9_gram6_run0 :=
  box11132_9_gram6_run0_eq

private def box11132_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram6_run0 0 0 4 7 (-177492660872500) false).map Grid.toRows)
private def box11132_9_gram6_left : Option (Grid 12) := box11132_9_gram6_leftRows.map Grid.ofRows
private theorem box11132_9_gram6_left_eq : splitChild? row11132Orientation.signs box11132_9_gram6_run0 0 0 4 7 (-177492660872500) false = box11132_9_gram6_left := by decide +kernel

private def box11132_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram6_run0 0 0 4 7 (-177492660872500) true).map Grid.toRows)
private def box11132_9_gram6_right : Option (Grid 12) := box11132_9_gram6_rightRows.map Grid.ofRows
private theorem box11132_9_gram6_right_eq : splitChild? row11132Orientation.signs box11132_9_gram6_run0 0 0 4 7 (-177492660872500) true = box11132_9_gram6_right := by decide +kernel

private def box11132_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram6_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_9_gram7_run0 : Option (Grid 12) := box11132_9_gram7_run0Rows.map Grid.ofRows
private theorem box11132_9_gram7_run0_eq : (box11132_9_gram6_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_9_gram7_run0 := by decide +kernel

private theorem box11132_9_gram7_run : box11132_9_gram6_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_9_gram7_run0 :=
  box11132_9_gram7_run0_eq

def box11132_9_gram7 : Tree 12 := .close 1 0x7041
private theorem box11132_9_gram7_checked : box11132_9_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box11132_9_gram7_run (by decide +kernel)

private def box11132_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram6_right.bind (run row11132Orientation.signs 8 0x84b998a787a484b998a7a964a6749764))).map Grid.toRows)
private def box11132_9_gram8_run0 : Option (Grid 12) := box11132_9_gram8_run0Rows.map Grid.ofRows
private theorem box11132_9_gram8_run0_eq : (box11132_9_gram6_right.bind (run row11132Orientation.signs 8 0x84b998a787a484b998a7a964a6749764)) = box11132_9_gram8_run0 := by decide +kernel

private theorem box11132_9_gram8_run : box11132_9_gram6_right.bind (run row11132Orientation.signs 8 0x84b998a787a484b998a7a964a6749764) = box11132_9_gram8_run0 :=
  box11132_9_gram8_run0_eq

def box11132_9_gram8 : Tree 12 := .close 8 0x84b998a787a484b998a7a964a6749764
private theorem box11132_9_gram8_checked : box11132_9_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram8_run (by decide +kernel)

def box11132_9_gram6 : Tree 12 := .split 1 0x8743 4 7 (-177492660872500) box11132_9_gram7 box11132_9_gram8
private theorem box11132_9_gram6_checked : box11132_9_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram6_run box11132_9_gram6_left_eq box11132_9_gram6_right_eq box11132_9_gram7_checked box11132_9_gram8_checked

private def box11132_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram5_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_9_gram9_run0 : Option (Grid 12) := box11132_9_gram9_run0Rows.map Grid.ofRows
private theorem box11132_9_gram9_run0_eq : (box11132_9_gram5_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_9_gram9_run0 := by decide +kernel

private theorem box11132_9_gram9_run : box11132_9_gram5_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_9_gram9_run0 :=
  box11132_9_gram9_run0_eq

def box11132_9_gram9 : Tree 12 := .close 1 0x7043
private theorem box11132_9_gram9_checked : box11132_9_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram9_run (by decide +kernel)

def box11132_9_gram5 : Tree 12 := .split 0 0x0 3 4 (38521784714806) box11132_9_gram6 box11132_9_gram9
private theorem box11132_9_gram5_checked : box11132_9_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box11132_9_gram5_run box11132_9_gram5_left_eq box11132_9_gram5_right_eq box11132_9_gram6_checked box11132_9_gram9_checked

def box11132_9_gram3 : Tree 12 := .split 0 0x0 4 7 (-187489187984280) box11132_9_gram4 box11132_9_gram5
private theorem box11132_9_gram3_checked : box11132_9_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram3_run box11132_9_gram3_left_eq box11132_9_gram3_right_eq box11132_9_gram4_checked box11132_9_gram5_checked

private theorem box11132_9_gram10_run : box11132_9_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_9_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_9_gram2_right

private def box11132_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram2_right 0 0 3 4 (47758101086882) false).map Grid.toRows)
private def box11132_9_gram10_left : Option (Grid 12) := box11132_9_gram10_leftRows.map Grid.ofRows
private theorem box11132_9_gram10_left_eq : splitChild? row11132Orientation.signs box11132_9_gram2_right 0 0 3 4 (47758101086882) false = box11132_9_gram10_left := by decide +kernel

private def box11132_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram2_right 0 0 3 4 (47758101086882) true).map Grid.toRows)
private def box11132_9_gram10_right : Option (Grid 12) := box11132_9_gram10_rightRows.map Grid.ofRows
private theorem box11132_9_gram10_right_eq : splitChild? row11132Orientation.signs box11132_9_gram2_right 0 0 3 4 (47758101086882) true = box11132_9_gram10_right := by decide +kernel

private def box11132_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram10_left.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_9_gram11_run0 : Option (Grid 12) := box11132_9_gram11_run0Rows.map Grid.ofRows
private theorem box11132_9_gram11_run0_eq : (box11132_9_gram10_left.bind (run row11132Orientation.signs 1 0x8743)) = box11132_9_gram11_run0 := by decide +kernel

private theorem box11132_9_gram11_run : box11132_9_gram10_left.bind (run row11132Orientation.signs 1 0x8743) = box11132_9_gram11_run0 :=
  box11132_9_gram11_run0_eq

private def box11132_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram11_run0 0 0 4 7 (-147503079537158) false).map Grid.toRows)
private def box11132_9_gram11_left : Option (Grid 12) := box11132_9_gram11_leftRows.map Grid.ofRows
private theorem box11132_9_gram11_left_eq : splitChild? row11132Orientation.signs box11132_9_gram11_run0 0 0 4 7 (-147503079537158) false = box11132_9_gram11_left := by decide +kernel

private def box11132_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram11_run0 0 0 4 7 (-147503079537158) true).map Grid.toRows)
private def box11132_9_gram11_right : Option (Grid 12) := box11132_9_gram11_rightRows.map Grid.ofRows
private theorem box11132_9_gram11_right_eq : splitChild? row11132Orientation.signs box11132_9_gram11_run0 0 0 4 7 (-147503079537158) true = box11132_9_gram11_right := by decide +kernel

private def box11132_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram11_left.bind (run row11132Orientation.signs 3 0xa964a6749764))).map Grid.toRows)
private def box11132_9_gram12_run0 : Option (Grid 12) := box11132_9_gram12_run0Rows.map Grid.ofRows
private theorem box11132_9_gram12_run0_eq : (box11132_9_gram11_left.bind (run row11132Orientation.signs 3 0xa964a6749764)) = box11132_9_gram12_run0 := by decide +kernel

private theorem box11132_9_gram12_run : box11132_9_gram11_left.bind (run row11132Orientation.signs 3 0xa964a6749764) = box11132_9_gram12_run0 :=
  box11132_9_gram12_run0_eq

private def box11132_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram12_run0 0 0 3 4 (35537753974398) false).map Grid.toRows)
private def box11132_9_gram12_left : Option (Grid 12) := box11132_9_gram12_leftRows.map Grid.ofRows
private theorem box11132_9_gram12_left_eq : splitChild? row11132Orientation.signs box11132_9_gram12_run0 0 0 3 4 (35537753974398) false = box11132_9_gram12_left := by decide +kernel

private def box11132_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram12_run0 0 0 3 4 (35537753974398) true).map Grid.toRows)
private def box11132_9_gram12_right : Option (Grid 12) := box11132_9_gram12_rightRows.map Grid.ofRows
private theorem box11132_9_gram12_right_eq : splitChild? row11132Orientation.signs box11132_9_gram12_run0 0 0 3 4 (35537753974398) true = box11132_9_gram12_right := by decide +kernel

private def box11132_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram12_left.bind (run row11132Orientation.signs 2 0x87439341))).map Grid.toRows)
private def box11132_9_gram13_run0 : Option (Grid 12) := box11132_9_gram13_run0Rows.map Grid.ofRows
private theorem box11132_9_gram13_run0_eq : (box11132_9_gram12_left.bind (run row11132Orientation.signs 2 0x87439341)) = box11132_9_gram13_run0 := by decide +kernel

private theorem box11132_9_gram13_run : box11132_9_gram12_left.bind (run row11132Orientation.signs 2 0x87439341) = box11132_9_gram13_run0 :=
  box11132_9_gram13_run0_eq

private def box11132_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram13_run0 0 0 4 7 (-157499606648939) false).map Grid.toRows)
private def box11132_9_gram13_left : Option (Grid 12) := box11132_9_gram13_leftRows.map Grid.ofRows
private theorem box11132_9_gram13_left_eq : splitChild? row11132Orientation.signs box11132_9_gram13_run0 0 0 4 7 (-157499606648939) false = box11132_9_gram13_left := by decide +kernel

private def box11132_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram13_run0 0 0 4 7 (-157499606648939) true).map Grid.toRows)
private def box11132_9_gram13_right : Option (Grid 12) := box11132_9_gram13_rightRows.map Grid.ofRows
private theorem box11132_9_gram13_right_eq : splitChild? row11132Orientation.signs box11132_9_gram13_run0 0 0 4 7 (-157499606648939) true = box11132_9_gram13_right := by decide +kernel

private def box11132_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram13_left.bind (run row11132Orientation.signs 17 0x43b993a7b384a384b49384b9b39898a793a7a384a96484b998a7a974a67493749764))).map Grid.toRows)
private def box11132_9_gram14_run0 : Option (Grid 12) := box11132_9_gram14_run0Rows.map Grid.ofRows
private theorem box11132_9_gram14_run0_eq : (box11132_9_gram13_left.bind (run row11132Orientation.signs 17 0x43b993a7b384a384b49384b9b39898a793a7a384a96484b998a7a974a67493749764)) = box11132_9_gram14_run0 := by decide +kernel

private theorem box11132_9_gram14_run : box11132_9_gram13_left.bind (run row11132Orientation.signs 17 0x43b993a7b384a384b49384b9b39898a793a7a384a96484b998a7a974a67493749764) = box11132_9_gram14_run0 :=
  box11132_9_gram14_run0_eq

def box11132_9_gram14 : Tree 12 := .close 17 0x43b993a7b384a384b49384b9b39898a793a7a384a96484b998a7a974a67493749764
private theorem box11132_9_gram14_checked : box11132_9_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box11132_9_gram14_run (by decide +kernel)

private def box11132_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram13_right.bind (run row11132Orientation.signs 12 0x43b993a7b384a38484b9b49898a7a96484b998a7a6749764))).map Grid.toRows)
private def box11132_9_gram15_run0 : Option (Grid 12) := box11132_9_gram15_run0Rows.map Grid.ofRows
private theorem box11132_9_gram15_run0_eq : (box11132_9_gram13_right.bind (run row11132Orientation.signs 12 0x43b993a7b384a38484b9b49898a7a96484b998a7a6749764)) = box11132_9_gram15_run0 := by decide +kernel

private theorem box11132_9_gram15_run : box11132_9_gram13_right.bind (run row11132Orientation.signs 12 0x43b993a7b384a38484b9b49898a7a96484b998a7a6749764) = box11132_9_gram15_run0 :=
  box11132_9_gram15_run0_eq

def box11132_9_gram15 : Tree 12 := .close 12 0x43b993a7b384a38484b9b49898a7a96484b998a7a6749764
private theorem box11132_9_gram15_checked : box11132_9_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram15_run (by decide +kernel)

def box11132_9_gram13 : Tree 12 := .split 2 0x87439341 4 7 (-157499606648939) box11132_9_gram14 box11132_9_gram15
private theorem box11132_9_gram13_checked : box11132_9_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram13_run box11132_9_gram13_left_eq box11132_9_gram13_right_eq box11132_9_gram14_checked box11132_9_gram15_checked

private def box11132_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram12_right.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031))).map Grid.toRows)
private def box11132_9_gram16_run0 : Option (Grid 12) := box11132_9_gram16_run0Rows.map Grid.ofRows
private theorem box11132_9_gram16_run0_eq : (box11132_9_gram12_right.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031)) = box11132_9_gram16_run0 := by decide +kernel

private theorem box11132_9_gram16_run : box11132_9_gram12_right.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031) = box11132_9_gram16_run0 :=
  box11132_9_gram16_run0_eq

private def box11132_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram16_run0 0 0 4 7 (-157499606648939) false).map Grid.toRows)
private def box11132_9_gram16_left : Option (Grid 12) := box11132_9_gram16_leftRows.map Grid.ofRows
private theorem box11132_9_gram16_left_eq : splitChild? row11132Orientation.signs box11132_9_gram16_run0 0 0 4 7 (-157499606648939) false = box11132_9_gram16_left := by decide +kernel

private def box11132_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram16_run0 0 0 4 7 (-157499606648939) true).map Grid.toRows)
private def box11132_9_gram16_right : Option (Grid 12) := box11132_9_gram16_rightRows.map Grid.ofRows
private theorem box11132_9_gram16_right_eq : splitChild? row11132Orientation.signs box11132_9_gram16_run0 0 0 4 7 (-157499606648939) true = box11132_9_gram16_right := by decide +kernel

private def box11132_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram16_left.bind (run row11132Orientation.signs 21 0xa68486424280824084b998a782b5a9648643b243804384b985a9b498b39898a7a974a674937497648743))).map Grid.toRows)
private def box11132_9_gram17_run0 : Option (Grid 12) := box11132_9_gram17_run0Rows.map Grid.ofRows
private theorem box11132_9_gram17_run0_eq : (box11132_9_gram16_left.bind (run row11132Orientation.signs 21 0xa68486424280824084b998a782b5a9648643b243804384b985a9b498b39898a7a974a674937497648743)) = box11132_9_gram17_run0 := by decide +kernel

private theorem box11132_9_gram17_run : box11132_9_gram16_left.bind (run row11132Orientation.signs 21 0xa68486424280824084b998a782b5a9648643b243804384b985a9b498b39898a7a974a674937497648743) = box11132_9_gram17_run0 :=
  box11132_9_gram17_run0_eq

def box11132_9_gram17 : Tree 12 := .close 21 0xa68486424280824084b998a782b5a9648643b243804384b985a9b498b39898a7a974a674937497648743
private theorem box11132_9_gram17_checked : box11132_9_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box11132_9_gram17_run (by decide +kernel)

private def box11132_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram16_right.bind (run row11132Orientation.signs 21 0xa784876486424280824084b998a782b5a964b243804384b985a9b498b39898a786a7a974a67493749764))).map Grid.toRows)
private def box11132_9_gram18_run0 : Option (Grid 12) := box11132_9_gram18_run0Rows.map Grid.ofRows
private theorem box11132_9_gram18_run0_eq : (box11132_9_gram16_right.bind (run row11132Orientation.signs 21 0xa784876486424280824084b998a782b5a964b243804384b985a9b498b39898a786a7a974a67493749764)) = box11132_9_gram18_run0 := by decide +kernel

private theorem box11132_9_gram18_run : box11132_9_gram16_right.bind (run row11132Orientation.signs 21 0xa784876486424280824084b998a782b5a964b243804384b985a9b498b39898a786a7a974a67493749764) = box11132_9_gram18_run0 :=
  box11132_9_gram18_run0_eq

def box11132_9_gram18 : Tree 12 := .close 21 0xa784876486424280824084b998a782b5a964b243804384b985a9b498b39898a786a7a974a67493749764
private theorem box11132_9_gram18_checked : box11132_9_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram18_run (by decide +kernel)

def box11132_9_gram16 : Tree 12 := .split 6 0x324084b998a7936487434031 4 7 (-157499606648939) box11132_9_gram17 box11132_9_gram18
private theorem box11132_9_gram16_checked : box11132_9_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box11132_9_gram16_run box11132_9_gram16_left_eq box11132_9_gram16_right_eq box11132_9_gram17_checked box11132_9_gram18_checked

def box11132_9_gram12 : Tree 12 := .split 3 0xa964a6749764 3 4 (35537753974398) box11132_9_gram13 box11132_9_gram16
private theorem box11132_9_gram12_checked : box11132_9_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram12_run box11132_9_gram12_left_eq box11132_9_gram12_right_eq box11132_9_gram13_checked box11132_9_gram16_checked

private def box11132_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram11_right.bind (run row11132Orientation.signs 6 0x84b998a7a964a67491749764))).map Grid.toRows)
private def box11132_9_gram19_run0 : Option (Grid 12) := box11132_9_gram19_run0Rows.map Grid.ofRows
private theorem box11132_9_gram19_run0_eq : (box11132_9_gram11_right.bind (run row11132Orientation.signs 6 0x84b998a7a964a67491749764)) = box11132_9_gram19_run0 := by decide +kernel

private theorem box11132_9_gram19_run : box11132_9_gram11_right.bind (run row11132Orientation.signs 6 0x84b998a7a964a67491749764) = box11132_9_gram19_run0 :=
  box11132_9_gram19_run0_eq

private def box11132_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram19_run0 0 0 3 4 (35537753974398) false).map Grid.toRows)
private def box11132_9_gram19_left : Option (Grid 12) := box11132_9_gram19_leftRows.map Grid.ofRows
private theorem box11132_9_gram19_left_eq : splitChild? row11132Orientation.signs box11132_9_gram19_run0 0 0 3 4 (35537753974398) false = box11132_9_gram19_left := by decide +kernel

private def box11132_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram19_run0 0 0 3 4 (35537753974398) true).map Grid.toRows)
private def box11132_9_gram19_right : Option (Grid 12) := box11132_9_gram19_rightRows.map Grid.ofRows
private theorem box11132_9_gram19_right_eq : splitChild? row11132Orientation.signs box11132_9_gram19_run0 0 0 3 4 (35537753974398) true = box11132_9_gram19_right := by decide +kernel

private def box11132_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram19_left.bind (run row11132Orientation.signs 20 0x43b993a7a376b384a374b493a387b39463949374b493874384b9b39898a793a7a387874393416341))).map Grid.toRows)
private def box11132_9_gram20_run0 : Option (Grid 12) := box11132_9_gram20_run0Rows.map Grid.ofRows
private theorem box11132_9_gram20_run0_eq : (box11132_9_gram19_left.bind (run row11132Orientation.signs 20 0x43b993a7a376b384a374b493a387b39463949374b493874384b9b39898a793a7a387874393416341)) = box11132_9_gram20_run0 := by decide +kernel

private theorem box11132_9_gram20_run : box11132_9_gram19_left.bind (run row11132Orientation.signs 20 0x43b993a7a376b384a374b493a387b39463949374b493874384b9b39898a793a7a387874393416341) = box11132_9_gram20_run0 :=
  box11132_9_gram20_run0_eq

def box11132_9_gram20 : Tree 12 := .close 20 0x43b993a7a376b384a374b493a387b39463949374b493874384b9b39898a793a7a387874393416341
private theorem box11132_9_gram20_checked : box11132_9_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box11132_9_gram20_run (by decide +kernel)

private def box11132_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram19_right.bind (run row11132Orientation.signs 8 0x324084b993b898a79364874380434031))).map Grid.toRows)
private def box11132_9_gram21_run0 : Option (Grid 12) := box11132_9_gram21_run0Rows.map Grid.ofRows
private theorem box11132_9_gram21_run0_eq : (box11132_9_gram19_right.bind (run row11132Orientation.signs 8 0x324084b993b898a79364874380434031)) = box11132_9_gram21_run0 := by decide +kernel

private theorem box11132_9_gram21_run : box11132_9_gram19_right.bind (run row11132Orientation.signs 8 0x324084b993b898a79364874380434031) = box11132_9_gram21_run0 :=
  box11132_9_gram21_run0_eq

private def box11132_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram21_run0 0 0 4 7 (-137506552425377) false).map Grid.toRows)
private def box11132_9_gram21_left : Option (Grid 12) := box11132_9_gram21_leftRows.map Grid.ofRows
private theorem box11132_9_gram21_left_eq : splitChild? row11132Orientation.signs box11132_9_gram21_run0 0 0 4 7 (-137506552425377) false = box11132_9_gram21_left := by decide +kernel

private def box11132_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram21_run0 0 0 4 7 (-137506552425377) true).map Grid.toRows)
private def box11132_9_gram21_right : Option (Grid 12) := box11132_9_gram21_rightRows.map Grid.ofRows
private theorem box11132_9_gram21_right_eq : splitChild? row11132Orientation.signs box11132_9_gram21_run0 0 0 4 7 (-137506552425377) true = box11132_9_gram21_right := by decide +kernel

private def box11132_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram21_left.bind (run row11132Orientation.signs 7 0x84b998a7874384b998a797648743))).map Grid.toRows)
private def box11132_9_gram22_run0 : Option (Grid 12) := box11132_9_gram22_run0Rows.map Grid.ofRows
private theorem box11132_9_gram22_run0_eq : (box11132_9_gram21_left.bind (run row11132Orientation.signs 7 0x84b998a7874384b998a797648743)) = box11132_9_gram22_run0 := by decide +kernel

private theorem box11132_9_gram22_run : box11132_9_gram21_left.bind (run row11132Orientation.signs 7 0x84b998a7874384b998a797648743) = box11132_9_gram22_run0 :=
  box11132_9_gram22_run0_eq

def box11132_9_gram22 : Tree 12 := .close 7 0x84b998a7874384b998a797648743
private theorem box11132_9_gram22_checked : box11132_9_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box11132_9_gram22_run (by decide +kernel)

private def box11132_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram21_right.bind (run row11132Orientation.signs 16 0xb394b3849374b482824084b9b49898a793a7a387427682a5a274976487437243))).map Grid.toRows)
private def box11132_9_gram23_run0 : Option (Grid 12) := box11132_9_gram23_run0Rows.map Grid.ofRows
private theorem box11132_9_gram23_run0_eq : (box11132_9_gram21_right.bind (run row11132Orientation.signs 16 0xb394b3849374b482824084b9b49898a793a7a387427682a5a274976487437243)) = box11132_9_gram23_run0 := by decide +kernel

private theorem box11132_9_gram23_run : box11132_9_gram21_right.bind (run row11132Orientation.signs 16 0xb394b3849374b482824084b9b49898a793a7a387427682a5a274976487437243) = box11132_9_gram23_run0 :=
  box11132_9_gram23_run0_eq

def box11132_9_gram23 : Tree 12 := .close 16 0xb394b3849374b482824084b9b49898a793a7a387427682a5a274976487437243
private theorem box11132_9_gram23_checked : box11132_9_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram23_run (by decide +kernel)

def box11132_9_gram21 : Tree 12 := .split 8 0x324084b993b898a79364874380434031 4 7 (-137506552425377) box11132_9_gram22 box11132_9_gram23
private theorem box11132_9_gram21_checked : box11132_9_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box11132_9_gram21_run box11132_9_gram21_left_eq box11132_9_gram21_right_eq box11132_9_gram22_checked box11132_9_gram23_checked

def box11132_9_gram19 : Tree 12 := .split 6 0x84b998a7a964a67491749764 3 4 (35537753974398) box11132_9_gram20 box11132_9_gram21
private theorem box11132_9_gram19_checked : box11132_9_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box11132_9_gram19_run box11132_9_gram19_left_eq box11132_9_gram19_right_eq box11132_9_gram20_checked box11132_9_gram21_checked

def box11132_9_gram11 : Tree 12 := .split 1 0x8743 4 7 (-147503079537158) box11132_9_gram12 box11132_9_gram19
private theorem box11132_9_gram11_checked : box11132_9_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram11_run box11132_9_gram11_left_eq box11132_9_gram11_right_eq box11132_9_gram12_checked box11132_9_gram19_checked

private def box11132_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram10_right.bind (run row11132Orientation.signs 2 0xb3848743))).map Grid.toRows)
private def box11132_9_gram24_run0 : Option (Grid 12) := box11132_9_gram24_run0Rows.map Grid.ofRows
private theorem box11132_9_gram24_run0_eq : (box11132_9_gram10_right.bind (run row11132Orientation.signs 2 0xb3848743)) = box11132_9_gram24_run0 := by decide +kernel

private theorem box11132_9_gram24_run : box11132_9_gram10_right.bind (run row11132Orientation.signs 2 0xb3848743) = box11132_9_gram24_run0 :=
  box11132_9_gram24_run0_eq

private def box11132_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram24_run0 0 0 4 7 (-147503079537158) false).map Grid.toRows)
private def box11132_9_gram24_left : Option (Grid 12) := box11132_9_gram24_leftRows.map Grid.ofRows
private theorem box11132_9_gram24_left_eq : splitChild? row11132Orientation.signs box11132_9_gram24_run0 0 0 4 7 (-147503079537158) false = box11132_9_gram24_left := by decide +kernel

private def box11132_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram24_run0 0 0 4 7 (-147503079537158) true).map Grid.toRows)
private def box11132_9_gram24_right : Option (Grid 12) := box11132_9_gram24_rightRows.map Grid.ofRows
private theorem box11132_9_gram24_right_eq : splitChild? row11132Orientation.signs box11132_9_gram24_run0 0 0 4 7 (-147503079537158) true = box11132_9_gram24_right := by decide +kernel

private def box11132_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram24_left.bind (run row11132Orientation.signs 11 0xb49863a784b985a998a7a964a364a674937497648743))).map Grid.toRows)
private def box11132_9_gram25_run0 : Option (Grid 12) := box11132_9_gram25_run0Rows.map Grid.ofRows
private theorem box11132_9_gram25_run0_eq : (box11132_9_gram24_left.bind (run row11132Orientation.signs 11 0xb49863a784b985a998a7a964a364a674937497648743)) = box11132_9_gram25_run0 := by decide +kernel

private theorem box11132_9_gram25_run : box11132_9_gram24_left.bind (run row11132Orientation.signs 11 0xb49863a784b985a998a7a964a364a674937497648743) = box11132_9_gram25_run0 :=
  box11132_9_gram25_run0_eq

private def box11132_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram25_run0 0 0 3 4 (59978448199366) false).map Grid.toRows)
private def box11132_9_gram25_left : Option (Grid 12) := box11132_9_gram25_leftRows.map Grid.ofRows
private theorem box11132_9_gram25_left_eq : splitChild? row11132Orientation.signs box11132_9_gram25_run0 0 0 3 4 (59978448199366) false = box11132_9_gram25_left := by decide +kernel

private def box11132_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram25_run0 0 0 3 4 (59978448199366) true).map Grid.toRows)
private def box11132_9_gram25_right : Option (Grid 12) := box11132_9_gram25_rightRows.map Grid.ofRows
private theorem box11132_9_gram25_right_eq : splitChild? row11132Orientation.signs box11132_9_gram25_run0 0 0 3 4 (59978448199366) true = box11132_9_gram25_right := by decide +kernel

private def box11132_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram25_left.bind (run row11132Orientation.signs 10 0x84b9b48282b5b24382403240b398936480434031))).map Grid.toRows)
private def box11132_9_gram26_run0 : Option (Grid 12) := box11132_9_gram26_run0Rows.map Grid.ofRows
private theorem box11132_9_gram26_run0_eq : (box11132_9_gram25_left.bind (run row11132Orientation.signs 10 0x84b9b48282b5b24382403240b398936480434031)) = box11132_9_gram26_run0 := by decide +kernel

private theorem box11132_9_gram26_run : box11132_9_gram25_left.bind (run row11132Orientation.signs 10 0x84b9b48282b5b24382403240b398936480434031) = box11132_9_gram26_run0 :=
  box11132_9_gram26_run0_eq

def box11132_9_gram26 : Tree 12 := .close 10 0x84b9b48282b5b24382403240b398936480434031
private theorem box11132_9_gram26_checked : box11132_9_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box11132_9_gram26_run (by decide +kernel)

private def box11132_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram25_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_9_gram27_run0 : Option (Grid 12) := box11132_9_gram27_run0Rows.map Grid.ofRows
private theorem box11132_9_gram27_run0_eq : (box11132_9_gram25_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_9_gram27_run0 := by decide +kernel

private theorem box11132_9_gram27_run : box11132_9_gram25_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_9_gram27_run0 :=
  box11132_9_gram27_run0_eq

def box11132_9_gram27 : Tree 12 := .close 1 0x7043
private theorem box11132_9_gram27_checked : box11132_9_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram27_run (by decide +kernel)

def box11132_9_gram25 : Tree 12 := .split 11 0xb49863a784b985a998a7a964a364a674937497648743 3 4 (59978448199366) box11132_9_gram26 box11132_9_gram27
private theorem box11132_9_gram25_checked : box11132_9_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram25_run box11132_9_gram25_left_eq box11132_9_gram25_right_eq box11132_9_gram26_checked box11132_9_gram27_checked

private def box11132_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram24_right.bind (run row11132Orientation.signs 7 0x84b993b898a7a96486a7a6749764))).map Grid.toRows)
private def box11132_9_gram28_run0 : Option (Grid 12) := box11132_9_gram28_run0Rows.map Grid.ofRows
private theorem box11132_9_gram28_run0_eq : (box11132_9_gram24_right.bind (run row11132Orientation.signs 7 0x84b993b898a7a96486a7a6749764)) = box11132_9_gram28_run0 := by decide +kernel

private theorem box11132_9_gram28_run : box11132_9_gram24_right.bind (run row11132Orientation.signs 7 0x84b993b898a7a96486a7a6749764) = box11132_9_gram28_run0 :=
  box11132_9_gram28_run0_eq

private def box11132_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram28_run0 0 0 3 4 (59978448199366) false).map Grid.toRows)
private def box11132_9_gram28_left : Option (Grid 12) := box11132_9_gram28_leftRows.map Grid.ofRows
private theorem box11132_9_gram28_left_eq : splitChild? row11132Orientation.signs box11132_9_gram28_run0 0 0 3 4 (59978448199366) false = box11132_9_gram28_left := by decide +kernel

private def box11132_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram28_run0 0 0 3 4 (59978448199366) true).map Grid.toRows)
private def box11132_9_gram28_right : Option (Grid 12) := box11132_9_gram28_rightRows.map Grid.ofRows
private theorem box11132_9_gram28_right_eq : splitChild? row11132Orientation.signs box11132_9_gram28_run0 0 0 3 4 (59978448199366) true = box11132_9_gram28_right := by decide +kernel

private def box11132_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram28_left.bind (run row11132Orientation.signs 15 0x82b5b243b498b398984090439364324085a998a763848743804390414031))).map Grid.toRows)
private def box11132_9_gram29_run0 : Option (Grid 12) := box11132_9_gram29_run0Rows.map Grid.ofRows
private theorem box11132_9_gram29_run0_eq : (box11132_9_gram28_left.bind (run row11132Orientation.signs 15 0x82b5b243b498b398984090439364324085a998a763848743804390414031)) = box11132_9_gram29_run0 := by decide +kernel

private theorem box11132_9_gram29_run : box11132_9_gram28_left.bind (run row11132Orientation.signs 15 0x82b5b243b498b398984090439364324085a998a763848743804390414031) = box11132_9_gram29_run0 :=
  box11132_9_gram29_run0_eq

private def box11132_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram29_run0 0 0 4 7 (-137506552425377) false).map Grid.toRows)
private def box11132_9_gram29_left : Option (Grid 12) := box11132_9_gram29_leftRows.map Grid.ofRows
private theorem box11132_9_gram29_left_eq : splitChild? row11132Orientation.signs box11132_9_gram29_run0 0 0 4 7 (-137506552425377) false = box11132_9_gram29_left := by decide +kernel

private def box11132_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram29_run0 0 0 4 7 (-137506552425377) true).map Grid.toRows)
private def box11132_9_gram29_right : Option (Grid 12) := box11132_9_gram29_rightRows.map Grid.ofRows
private theorem box11132_9_gram29_right_eq : splitChild? row11132Orientation.signs box11132_9_gram29_run0 0 0 4 7 (-137506552425377) true = box11132_9_gram29_right := by decide +kernel

private def box11132_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram29_left.bind (run row11132Orientation.signs 17 0x43b993b8b39898a7b394a9649364b482824084b9b49898a763a7a674a37497648743))).map Grid.toRows)
private def box11132_9_gram30_run0 : Option (Grid 12) := box11132_9_gram30_run0Rows.map Grid.ofRows
private theorem box11132_9_gram30_run0_eq : (box11132_9_gram29_left.bind (run row11132Orientation.signs 17 0x43b993b8b39898a7b394a9649364b482824084b9b49898a763a7a674a37497648743)) = box11132_9_gram30_run0 := by decide +kernel

private theorem box11132_9_gram30_run : box11132_9_gram29_left.bind (run row11132Orientation.signs 17 0x43b993b8b39898a7b394a9649364b482824084b9b49898a763a7a674a37497648743) = box11132_9_gram30_run0 :=
  box11132_9_gram30_run0_eq

def box11132_9_gram30 : Tree 12 := .close 17 0x43b993b8b39898a7b394a9649364b482824084b9b49898a763a7a674a37497648743
private theorem box11132_9_gram30_checked : box11132_9_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box11132_9_gram30_run (by decide +kernel)

private def box11132_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram29_right.bind (run row11132Orientation.signs 4 0x84b998a797648743))).map Grid.toRows)
private def box11132_9_gram31_run0 : Option (Grid 12) := box11132_9_gram31_run0Rows.map Grid.ofRows
private theorem box11132_9_gram31_run0_eq : (box11132_9_gram29_right.bind (run row11132Orientation.signs 4 0x84b998a797648743)) = box11132_9_gram31_run0 := by decide +kernel

private theorem box11132_9_gram31_run : box11132_9_gram29_right.bind (run row11132Orientation.signs 4 0x84b998a797648743) = box11132_9_gram31_run0 :=
  box11132_9_gram31_run0_eq

def box11132_9_gram31 : Tree 12 := .close 4 0x84b998a797648743
private theorem box11132_9_gram31_checked : box11132_9_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram31_run (by decide +kernel)

def box11132_9_gram29 : Tree 12 := .split 15 0x82b5b243b498b398984090439364324085a998a763848743804390414031 4 7 (-137506552425377) box11132_9_gram30 box11132_9_gram31
private theorem box11132_9_gram29_checked : box11132_9_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram29_run box11132_9_gram29_left_eq box11132_9_gram29_right_eq box11132_9_gram30_checked box11132_9_gram31_checked

private def box11132_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram28_right.bind (run row11132Orientation.signs 27 0x81b991b8b186b694b19491849864b1838143b4828240b49882b58643b2438043324084b985a9b498b39898a763a7a364936487434031))).map Grid.toRows)
private def box11132_9_gram32_run0 : Option (Grid 12) := box11132_9_gram32_run0Rows.map Grid.ofRows
private theorem box11132_9_gram32_run0_eq : (box11132_9_gram28_right.bind (run row11132Orientation.signs 27 0x81b991b8b186b694b19491849864b1838143b4828240b49882b58643b2438043324084b985a9b498b39898a763a7a364936487434031)) = box11132_9_gram32_run0 := by decide +kernel

private theorem box11132_9_gram32_run : box11132_9_gram28_right.bind (run row11132Orientation.signs 27 0x81b991b8b186b694b19491849864b1838143b4828240b49882b58643b2438043324084b985a9b498b39898a763a7a364936487434031) = box11132_9_gram32_run0 :=
  box11132_9_gram32_run0_eq

def box11132_9_gram32 : Tree 12 := .close 27 0x81b991b8b186b694b19491849864b1838143b4828240b49882b58643b2438043324084b985a9b498b39898a763a7a364936487434031
private theorem box11132_9_gram32_checked : box11132_9_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram32_run (by decide +kernel)

def box11132_9_gram28 : Tree 12 := .split 7 0x84b993b898a7a96486a7a6749764 3 4 (59978448199366) box11132_9_gram29 box11132_9_gram32
private theorem box11132_9_gram28_checked : box11132_9_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box11132_9_gram28_run box11132_9_gram28_left_eq box11132_9_gram28_right_eq box11132_9_gram29_checked box11132_9_gram32_checked

def box11132_9_gram24 : Tree 12 := .split 2 0xb3848743 4 7 (-147503079537158) box11132_9_gram25 box11132_9_gram28
private theorem box11132_9_gram24_checked : box11132_9_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box11132_9_gram24_run box11132_9_gram24_left_eq box11132_9_gram24_right_eq box11132_9_gram25_checked box11132_9_gram28_checked

def box11132_9_gram10 : Tree 12 := .split 0 0x0 3 4 (47758101086882) box11132_9_gram11 box11132_9_gram24
private theorem box11132_9_gram10_checked : box11132_9_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_9_gram10_run box11132_9_gram10_left_eq box11132_9_gram10_right_eq box11132_9_gram11_checked box11132_9_gram24_checked

def box11132_9_gram2 : Tree 12 := .split 0 0x0 4 7 (-167496133760719) box11132_9_gram3 box11132_9_gram10
private theorem box11132_9_gram2_checked : box11132_9_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram2_run box11132_9_gram2_left_eq box11132_9_gram2_right_eq box11132_9_gram3_checked box11132_9_gram10_checked

private def box11132_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram1_right.bind (run row11132Orientation.signs 12 0x65a7a674743070434031431040314310a387b38487434031))).map Grid.toRows)
private def box11132_9_gram33_run0 : Option (Grid 12) := box11132_9_gram33_run0Rows.map Grid.ofRows
private theorem box11132_9_gram33_run0_eq : (box11132_9_gram1_right.bind (run row11132Orientation.signs 12 0x65a7a674743070434031431040314310a387b38487434031)) = box11132_9_gram33_run0 := by decide +kernel

private theorem box11132_9_gram33_run : box11132_9_gram1_right.bind (run row11132Orientation.signs 12 0x65a7a674743070434031431040314310a387b38487434031) = box11132_9_gram33_run0 :=
  box11132_9_gram33_run0_eq

private def box11132_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram33_run0 0 0 3 4 (94619608242841) false).map Grid.toRows)
private def box11132_9_gram33_left : Option (Grid 12) := box11132_9_gram33_leftRows.map Grid.ofRows
private theorem box11132_9_gram33_left_eq : splitChild? row11132Orientation.signs box11132_9_gram33_run0 0 0 3 4 (94619608242841) false = box11132_9_gram33_left := by decide +kernel

private def box11132_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram33_run0 0 0 3 4 (94619608242841) true).map Grid.toRows)
private def box11132_9_gram33_right : Option (Grid 12) := box11132_9_gram33_rightRows.map Grid.ofRows
private theorem box11132_9_gram33_right_eq : splitChild? row11132Orientation.signs box11132_9_gram33_run0 0 0 3 4 (94619608242841) true = box11132_9_gram33_right := by decide +kernel

private def box11132_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram33_left.bind (run row11132Orientation.signs 32 0x84b9b482824084b982b598648573b24384b9b498986484b9b39898a7a96493645362653253a886a763a76384a6749374976453623240743084b985a998a786a7a9649764708380434031))).map Grid.toRows)
private def box11132_9_gram34_run0 : Option (Grid 12) := box11132_9_gram34_run0Rows.map Grid.ofRows
private theorem box11132_9_gram34_run0_eq : (box11132_9_gram33_left.bind (run row11132Orientation.signs 32 0x84b9b482824084b982b598648573b24384b9b498986484b9b39898a7a96493645362653253a886a763a76384a6749374976453623240743084b985a998a786a7a9649764708380434031)) = box11132_9_gram34_run0 := by decide +kernel

private def box11132_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram34_run0.bind (run row11132Orientation.signs 5 0x84b9b482824084b982b5))).map Grid.toRows)
private def box11132_9_gram34_run32 : Option (Grid 12) := box11132_9_gram34_run32Rows.map Grid.ofRows
private theorem box11132_9_gram34_run32_eq : (box11132_9_gram34_run0.bind (run row11132Orientation.signs 5 0x84b9b482824084b982b5)) = box11132_9_gram34_run32 := by decide +kernel

private theorem box11132_9_gram34_run : box11132_9_gram33_left.bind (run row11132Orientation.signs 37 0x84b9b482824084b982b598648573b24384b9b498986484b9b39898a7a96493645362653253a886a763a76384a6749374976453623240743084b985a998a786a7a9649764708380434031) = box11132_9_gram34_run32 :=
  run_from_eq row11132Orientation.signs 32 5 0x84b9b482824084b982b598648573b24384b9b498986484b9b39898a7a96493645362653253a886a763a76384a6749374976453623240743084b985a998a786a7a9649764708380434031 box11132_9_gram34_run0_eq (box11132_9_gram34_run32_eq)

def box11132_9_gram34 : Tree 12 := .close 37 0x84b9b482824084b982b598648573b24384b9b498986484b9b39898a7a96493645362653253a886a763a76384a6749374976453623240743084b985a998a786a7a9649764708380434031
private theorem box11132_9_gram34_checked : box11132_9_gram34.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box11132_9_gram34_run (by decide +kernel)

private def box11132_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram33_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_9_gram35_run0 : Option (Grid 12) := box11132_9_gram35_run0Rows.map Grid.ofRows
private theorem box11132_9_gram35_run0_eq : (box11132_9_gram33_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_9_gram35_run0 := by decide +kernel

private theorem box11132_9_gram35_run : box11132_9_gram33_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_9_gram35_run0 :=
  box11132_9_gram35_run0_eq

def box11132_9_gram35 : Tree 12 := .close 1 0x7043
private theorem box11132_9_gram35_checked : box11132_9_gram35.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram35_run (by decide +kernel)

def box11132_9_gram33 : Tree 12 := .split 12 0x65a7a674743070434031431040314310a387b38487434031 3 4 (94619608242841) box11132_9_gram34 box11132_9_gram35
private theorem box11132_9_gram33_checked : box11132_9_gram33.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box11132_9_gram33_run box11132_9_gram33_left_eq box11132_9_gram33_right_eq box11132_9_gram34_checked box11132_9_gram35_checked

def box11132_9_gram1 : Tree 12 := .split 0 0x0 3 4 (72198795311850) box11132_9_gram2 box11132_9_gram33
private theorem box11132_9_gram1_checked : box11132_9_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram1_run box11132_9_gram1_left_eq box11132_9_gram1_right_eq box11132_9_gram2_checked box11132_9_gram33_checked

private def box11132_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4))).map Grid.toRows)
private def box11132_9_gram36_run0 : Option (Grid 12) := box11132_9_gram36_run0Rows.map Grid.ofRows
private theorem box11132_9_gram36_run0_eq : (box11132_9_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4)) = box11132_9_gram36_run0 := by decide +kernel

private theorem box11132_9_gram36_run : box11132_9_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4) = box11132_9_gram36_run0 :=
  box11132_9_gram36_run0_eq

private def box11132_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram36_run0 0 0 3 4 (79857820611425) false).map Grid.toRows)
private def box11132_9_gram36_left : Option (Grid 12) := box11132_9_gram36_leftRows.map Grid.ofRows
private theorem box11132_9_gram36_left_eq : splitChild? row11132Orientation.signs box11132_9_gram36_run0 0 0 3 4 (79857820611425) false = box11132_9_gram36_left := by decide +kernel

private def box11132_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram36_run0 0 0 3 4 (79857820611425) true).map Grid.toRows)
private def box11132_9_gram36_right : Option (Grid 12) := box11132_9_gram36_rightRows.map Grid.ofRows
private theorem box11132_9_gram36_right_eq : splitChild? row11132Orientation.signs box11132_9_gram36_run0 0 0 3 4 (79857820611425) true = box11132_9_gram36_right := by decide +kernel

private def box11132_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram36_left.bind (run row11132Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11132_9_gram37_run0 : Option (Grid 12) := box11132_9_gram37_run0Rows.map Grid.ofRows
private theorem box11132_9_gram37_run0_eq : (box11132_9_gram36_left.bind (run row11132Orientation.signs 3 0x321021404031)) = box11132_9_gram37_run0 := by decide +kernel

private theorem box11132_9_gram37_run : box11132_9_gram36_left.bind (run row11132Orientation.signs 3 0x321021404031) = box11132_9_gram37_run0 :=
  box11132_9_gram37_run0_eq

private def box11132_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram37_run0 0 0 4 7 (-87523916866473) false).map Grid.toRows)
private def box11132_9_gram37_left : Option (Grid 12) := box11132_9_gram37_leftRows.map Grid.ofRows
private theorem box11132_9_gram37_left_eq : splitChild? row11132Orientation.signs box11132_9_gram37_run0 0 0 4 7 (-87523916866473) false = box11132_9_gram37_left := by decide +kernel

private def box11132_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram37_run0 0 0 4 7 (-87523916866473) true).map Grid.toRows)
private def box11132_9_gram37_right : Option (Grid 12) := box11132_9_gram37_rightRows.map Grid.ofRows
private theorem box11132_9_gram37_right_eq : splitChild? row11132Orientation.signs box11132_9_gram37_run0 0 0 4 7 (-87523916866473) true = box11132_9_gram37_right := by decide +kernel

private theorem box11132_9_gram38_run : box11132_9_gram37_left.bind (run row11132Orientation.signs 0 0x0) = box11132_9_gram37_left :=
  run_from_zero row11132Orientation.signs 0 box11132_9_gram37_left

private def box11132_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram37_left 0 0 3 4 (51587613736669) false).map Grid.toRows)
private def box11132_9_gram38_left : Option (Grid 12) := box11132_9_gram38_leftRows.map Grid.ofRows
private theorem box11132_9_gram38_left_eq : splitChild? row11132Orientation.signs box11132_9_gram37_left 0 0 3 4 (51587613736669) false = box11132_9_gram38_left := by decide +kernel

private def box11132_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram37_left 0 0 3 4 (51587613736669) true).map Grid.toRows)
private def box11132_9_gram38_right : Option (Grid 12) := box11132_9_gram38_rightRows.map Grid.ofRows
private theorem box11132_9_gram38_right_eq : splitChild? row11132Orientation.signs box11132_9_gram37_left 0 0 3 4 (51587613736669) true = box11132_9_gram38_right := by decide +kernel

private def box11132_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram38_left.bind (run row11132Orientation.signs 9 0x728482b570848574b2545487324087434031))).map Grid.toRows)
private def box11132_9_gram39_run0 : Option (Grid 12) := box11132_9_gram39_run0Rows.map Grid.ofRows
private theorem box11132_9_gram39_run0_eq : (box11132_9_gram38_left.bind (run row11132Orientation.signs 9 0x728482b570848574b2545487324087434031)) = box11132_9_gram39_run0 := by decide +kernel

private theorem box11132_9_gram39_run : box11132_9_gram38_left.bind (run row11132Orientation.signs 9 0x728482b570848574b2545487324087434031) = box11132_9_gram39_run0 :=
  box11132_9_gram39_run0_eq

private def box11132_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram39_run0 0 0 4 7 (-107516971090035) false).map Grid.toRows)
private def box11132_9_gram39_left : Option (Grid 12) := box11132_9_gram39_leftRows.map Grid.ofRows
private theorem box11132_9_gram39_left_eq : splitChild? row11132Orientation.signs box11132_9_gram39_run0 0 0 4 7 (-107516971090035) false = box11132_9_gram39_left := by decide +kernel

private def box11132_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram39_run0 0 0 4 7 (-107516971090035) true).map Grid.toRows)
private def box11132_9_gram39_right : Option (Grid 12) := box11132_9_gram39_rightRows.map Grid.ofRows
private theorem box11132_9_gram39_right_eq : splitChild? row11132Orientation.signs box11132_9_gram39_run0 0 0 4 7 (-107516971090035) true = box11132_9_gram39_right := by decide +kernel

private def box11132_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram39_left.bind (run row11132Orientation.signs 6 0xa96463a7a387a67497648743))).map Grid.toRows)
private def box11132_9_gram40_run0 : Option (Grid 12) := box11132_9_gram40_run0Rows.map Grid.ofRows
private theorem box11132_9_gram40_run0_eq : (box11132_9_gram39_left.bind (run row11132Orientation.signs 6 0xa96463a7a387a67497648743)) = box11132_9_gram40_run0 := by decide +kernel

private theorem box11132_9_gram40_run : box11132_9_gram39_left.bind (run row11132Orientation.signs 6 0xa96463a7a387a67497648743) = box11132_9_gram40_run0 :=
  box11132_9_gram40_run0_eq

private def box11132_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram40_run0 0 0 3 4 (37452510299291) false).map Grid.toRows)
private def box11132_9_gram40_left : Option (Grid 12) := box11132_9_gram40_leftRows.map Grid.ofRows
private theorem box11132_9_gram40_left_eq : splitChild? row11132Orientation.signs box11132_9_gram40_run0 0 0 3 4 (37452510299291) false = box11132_9_gram40_left := by decide +kernel

private def box11132_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram40_run0 0 0 3 4 (37452510299291) true).map Grid.toRows)
private def box11132_9_gram40_right : Option (Grid 12) := box11132_9_gram40_rightRows.map Grid.ofRows
private theorem box11132_9_gram40_right_eq : splitChild? row11132Orientation.signs box11132_9_gram40_run0 0 0 3 4 (37452510299291) true = box11132_9_gram40_right := by decide +kernel

private def box11132_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram40_left.bind (run row11132Orientation.signs 3 0x437663746341))).map Grid.toRows)
private def box11132_9_gram41_run0 : Option (Grid 12) := box11132_9_gram41_run0Rows.map Grid.ofRows
private theorem box11132_9_gram41_run0_eq : (box11132_9_gram40_left.bind (run row11132Orientation.signs 3 0x437663746341)) = box11132_9_gram41_run0 := by decide +kernel

private theorem box11132_9_gram41_run : box11132_9_gram40_left.bind (run row11132Orientation.signs 3 0x437663746341) = box11132_9_gram41_run0 :=
  box11132_9_gram41_run0_eq

def box11132_9_gram41 : Tree 12 := .close 3 0x437663746341
private theorem box11132_9_gram41_checked : box11132_9_gram41.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box11132_9_gram41_run (by decide +kernel)

private def box11132_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram40_right.bind (run row11132Orientation.signs 32 0xb765b794b694b783b683b75387438643754354a2b482b452b35287328632653254327261534082403240213084b953a832a8b39898a786a793a763a7a276427682a5a3749374a27497649364b254874382437243804350a28740a3403240743084b998a7a09754874073874380437043a342a04290414031))).map Grid.toRows)
private def box11132_9_gram42_run0 : Option (Grid 12) := box11132_9_gram42_run0Rows.map Grid.ofRows
private theorem box11132_9_gram42_run0_eq : (box11132_9_gram40_right.bind (run row11132Orientation.signs 32 0xb765b794b694b783b683b75387438643754354a2b482b452b35287328632653254327261534082403240213084b953a832a8b39898a786a793a763a7a276427682a5a3749374a27497649364b254874382437243804350a28740a3403240743084b998a7a09754874073874380437043a342a04290414031)) = box11132_9_gram42_run0 := by decide +kernel

private def box11132_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram42_run0.bind (run row11132Orientation.signs 28 0xb765b794b694b783b683b75387438643754354a2b482b452b35287328632653254327261534082403240213084b953a832a8b39898a786a7))).map Grid.toRows)
private def box11132_9_gram42_run32 : Option (Grid 12) := box11132_9_gram42_run32Rows.map Grid.ofRows
private theorem box11132_9_gram42_run32_eq : (box11132_9_gram42_run0.bind (run row11132Orientation.signs 28 0xb765b794b694b783b683b75387438643754354a2b482b452b35287328632653254327261534082403240213084b953a832a8b39898a786a7)) = box11132_9_gram42_run32 := by decide +kernel

private theorem box11132_9_gram42_run : box11132_9_gram40_right.bind (run row11132Orientation.signs 60 0xb765b794b694b783b683b75387438643754354a2b482b452b35287328632653254327261534082403240213084b953a832a8b39898a786a793a763a7a276427682a5a3749374a27497649364b254874382437243804350a28740a3403240743084b998a7a09754874073874380437043a342a04290414031) = box11132_9_gram42_run32 :=
  run_from_eq row11132Orientation.signs 32 28 0xb765b794b694b783b683b75387438643754354a2b482b452b35287328632653254327261534082403240213084b953a832a8b39898a786a793a763a7a276427682a5a3749374a27497649364b254874382437243804350a28740a3403240743084b998a7a09754874073874380437043a342a04290414031 box11132_9_gram42_run0_eq (box11132_9_gram42_run32_eq)

def box11132_9_gram42 : Tree 12 := .close 60 0xb765b794b694b783b683b75387438643754354a2b482b452b35287328632653254327261534082403240213084b953a832a8b39898a786a793a763a7a276427682a5a3749374a27497649364b254874382437243804350a28740a3403240743084b998a7a09754874073874380437043a342a04290414031
private theorem box11132_9_gram42_checked : box11132_9_gram42.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram42_run (by decide +kernel)

def box11132_9_gram40 : Tree 12 := .split 6 0xa96463a7a387a67497648743 3 4 (37452510299291) box11132_9_gram41 box11132_9_gram42
private theorem box11132_9_gram40_checked : box11132_9_gram40.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram39_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram40_run box11132_9_gram40_left_eq box11132_9_gram40_right_eq box11132_9_gram41_checked box11132_9_gram42_checked

private def box11132_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram39_right.bind (run row11132Orientation.signs 9 0x421021766194918498749174817340737243))).map Grid.toRows)
private def box11132_9_gram43_run0 : Option (Grid 12) := box11132_9_gram43_run0Rows.map Grid.ofRows
private theorem box11132_9_gram43_run0_eq : (box11132_9_gram39_right.bind (run row11132Orientation.signs 9 0x421021766194918498749174817340737243)) = box11132_9_gram43_run0 := by decide +kernel

private theorem box11132_9_gram43_run : box11132_9_gram39_right.bind (run row11132Orientation.signs 9 0x421021766194918498749174817340737243) = box11132_9_gram43_run0 :=
  box11132_9_gram43_run0_eq

def box11132_9_gram43 : Tree 12 := .close 9 0x421021766194918498749174817340737243
private theorem box11132_9_gram43_checked : box11132_9_gram43.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram43_run (by decide +kernel)

def box11132_9_gram39 : Tree 12 := .split 9 0x728482b570848574b2545487324087434031 4 7 (-107516971090035) box11132_9_gram40 box11132_9_gram43
private theorem box11132_9_gram39_checked : box11132_9_gram39.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram39_run box11132_9_gram39_left_eq box11132_9_gram39_right_eq box11132_9_gram40_checked box11132_9_gram43_checked

private def box11132_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram38_right.bind (run row11132Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11132_9_gram44_run0 : Option (Grid 12) := box11132_9_gram44_run0Rows.map Grid.ofRows
private theorem box11132_9_gram44_run0_eq : (box11132_9_gram38_right.bind (run row11132Orientation.signs 1 0x4031)) = box11132_9_gram44_run0 := by decide +kernel

private theorem box11132_9_gram44_run : box11132_9_gram38_right.bind (run row11132Orientation.signs 1 0x4031) = box11132_9_gram44_run0 :=
  box11132_9_gram44_run0_eq

private def box11132_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram44_run0 0 0 4 7 (-107516971090035) false).map Grid.toRows)
private def box11132_9_gram44_left : Option (Grid 12) := box11132_9_gram44_leftRows.map Grid.ofRows
private theorem box11132_9_gram44_left_eq : splitChild? row11132Orientation.signs box11132_9_gram44_run0 0 0 4 7 (-107516971090035) false = box11132_9_gram44_left := by decide +kernel

private def box11132_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram44_run0 0 0 4 7 (-107516971090035) true).map Grid.toRows)
private def box11132_9_gram44_right : Option (Grid 12) := box11132_9_gram44_rightRows.map Grid.ofRows
private theorem box11132_9_gram44_right_eq : splitChild? row11132Orientation.signs box11132_9_gram44_run0 0 0 4 7 (-107516971090035) true = box11132_9_gram44_right := by decide +kernel

private def box11132_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram44_left.bind (run row11132Orientation.signs 9 0x84b998a7a2968574a964b254a67497648743))).map Grid.toRows)
private def box11132_9_gram45_run0 : Option (Grid 12) := box11132_9_gram45_run0Rows.map Grid.ofRows
private theorem box11132_9_gram45_run0_eq : (box11132_9_gram44_left.bind (run row11132Orientation.signs 9 0x84b998a7a2968574a964b254a67497648743)) = box11132_9_gram45_run0 := by decide +kernel

private theorem box11132_9_gram45_run : box11132_9_gram44_left.bind (run row11132Orientation.signs 9 0x84b998a7a2968574a964b254a67497648743) = box11132_9_gram45_run0 :=
  box11132_9_gram45_run0_eq

private def box11132_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram45_run0 0 0 3 4 (65722717174047) false).map Grid.toRows)
private def box11132_9_gram45_left : Option (Grid 12) := box11132_9_gram45_leftRows.map Grid.ofRows
private theorem box11132_9_gram45_left_eq : splitChild? row11132Orientation.signs box11132_9_gram45_run0 0 0 3 4 (65722717174047) false = box11132_9_gram45_left := by decide +kernel

private def box11132_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram45_run0 0 0 3 4 (65722717174047) true).map Grid.toRows)
private def box11132_9_gram45_right : Option (Grid 12) := box11132_9_gram45_rightRows.map Grid.ofRows
private theorem box11132_9_gram45_right_eq : splitChild? row11132Orientation.signs box11132_9_gram45_run0 0 0 3 4 (65722717174047) true = box11132_9_gram45_right := by decide +kernel

private def box11132_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram45_left.bind (run row11132Orientation.signs 9 0x84b9b482824084b998a782a5874380434031))).map Grid.toRows)
private def box11132_9_gram46_run0 : Option (Grid 12) := box11132_9_gram46_run0Rows.map Grid.ofRows
private theorem box11132_9_gram46_run0_eq : (box11132_9_gram45_left.bind (run row11132Orientation.signs 9 0x84b9b482824084b998a782a5874380434031)) = box11132_9_gram46_run0 := by decide +kernel

private theorem box11132_9_gram46_run : box11132_9_gram45_left.bind (run row11132Orientation.signs 9 0x84b9b482824084b998a782a5874380434031) = box11132_9_gram46_run0 :=
  box11132_9_gram46_run0_eq

def box11132_9_gram46 : Tree 12 := .close 9 0x84b9b482824084b998a782a5874380434031
private theorem box11132_9_gram46_checked : box11132_9_gram46.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box11132_9_gram46_run (by decide +kernel)

private def box11132_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram45_right.bind (run row11132Orientation.signs 16 0x84b9b482824082b5b2438043324084b9b498b39898a7b3849384936487434031))).map Grid.toRows)
private def box11132_9_gram47_run0 : Option (Grid 12) := box11132_9_gram47_run0Rows.map Grid.ofRows
private theorem box11132_9_gram47_run0_eq : (box11132_9_gram45_right.bind (run row11132Orientation.signs 16 0x84b9b482824082b5b2438043324084b9b498b39898a7b3849384936487434031)) = box11132_9_gram47_run0 := by decide +kernel

private theorem box11132_9_gram47_run : box11132_9_gram45_right.bind (run row11132Orientation.signs 16 0x84b9b482824082b5b2438043324084b9b498b39898a7b3849384936487434031) = box11132_9_gram47_run0 :=
  box11132_9_gram47_run0_eq

def box11132_9_gram47 : Tree 12 := .close 16 0x84b9b482824082b5b2438043324084b9b498b39898a7b3849384936487434031
private theorem box11132_9_gram47_checked : box11132_9_gram47.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram47_run (by decide +kernel)

def box11132_9_gram45 : Tree 12 := .split 9 0x84b998a7a2968574a964b254a67497648743 3 4 (65722717174047) box11132_9_gram46 box11132_9_gram47
private theorem box11132_9_gram45_checked : box11132_9_gram45.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram45_run box11132_9_gram45_left_eq box11132_9_gram45_right_eq box11132_9_gram46_checked box11132_9_gram47_checked

private def box11132_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram44_right.bind (run row11132Orientation.signs 4 0x3074704370848743))).map Grid.toRows)
private def box11132_9_gram48_run0 : Option (Grid 12) := box11132_9_gram48_run0Rows.map Grid.ofRows
private theorem box11132_9_gram48_run0_eq : (box11132_9_gram44_right.bind (run row11132Orientation.signs 4 0x3074704370848743)) = box11132_9_gram48_run0 := by decide +kernel

private theorem box11132_9_gram48_run : box11132_9_gram44_right.bind (run row11132Orientation.signs 4 0x3074704370848743) = box11132_9_gram48_run0 :=
  box11132_9_gram48_run0_eq

def box11132_9_gram48 : Tree 12 := .close 4 0x3074704370848743
private theorem box11132_9_gram48_checked : box11132_9_gram48.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram48_run (by decide +kernel)

def box11132_9_gram44 : Tree 12 := .split 1 0x4031 4 7 (-107516971090035) box11132_9_gram45 box11132_9_gram48
private theorem box11132_9_gram44_checked : box11132_9_gram44.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box11132_9_gram44_run box11132_9_gram44_left_eq box11132_9_gram44_right_eq box11132_9_gram45_checked box11132_9_gram48_checked

def box11132_9_gram38 : Tree 12 := .split 0 0x0 3 4 (51587613736669) box11132_9_gram39 box11132_9_gram44
private theorem box11132_9_gram38_checked : box11132_9_gram38.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram38_run box11132_9_gram38_left_eq box11132_9_gram38_right_eq box11132_9_gram39_checked box11132_9_gram44_checked

private def box11132_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram37_right.bind (run row11132Orientation.signs 19 0x7432724174212130321072a62196427672a4619491849874a674927491748174726487548743))).map Grid.toRows)
private def box11132_9_gram49_run0 : Option (Grid 12) := box11132_9_gram49_run0Rows.map Grid.ofRows
private theorem box11132_9_gram49_run0_eq : (box11132_9_gram37_right.bind (run row11132Orientation.signs 19 0x7432724174212130321072a62196427672a4619491849874a674927491748174726487548743)) = box11132_9_gram49_run0 := by decide +kernel

private theorem box11132_9_gram49_run : box11132_9_gram37_right.bind (run row11132Orientation.signs 19 0x7432724174212130321072a62196427672a4619491849874a674927491748174726487548743) = box11132_9_gram49_run0 :=
  box11132_9_gram49_run0_eq

def box11132_9_gram49 : Tree 12 := .close 19 0x7432724174212130321072a62196427672a4619491849874a674927491748174726487548743
private theorem box11132_9_gram49_checked : box11132_9_gram49.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram49_run (by decide +kernel)

def box11132_9_gram37 : Tree 12 := .split 3 0x321021404031 4 7 (-87523916866473) box11132_9_gram38 box11132_9_gram49
private theorem box11132_9_gram37_checked : box11132_9_gram37.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram37_run box11132_9_gram37_left_eq box11132_9_gram37_right_eq box11132_9_gram38_checked box11132_9_gram49_checked

private def box11132_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram36_right.bind (run row11132Orientation.signs 17 0x81438043748140318740431070848143403187404310403143104031431084314031))).map Grid.toRows)
private def box11132_9_gram50_run0 : Option (Grid 12) := box11132_9_gram50_run0Rows.map Grid.ofRows
private theorem box11132_9_gram50_run0_eq : (box11132_9_gram36_right.bind (run row11132Orientation.signs 17 0x81438043748140318740431070848143403187404310403143104031431084314031)) = box11132_9_gram50_run0 := by decide +kernel

private theorem box11132_9_gram50_run : box11132_9_gram36_right.bind (run row11132Orientation.signs 17 0x81438043748140318740431070848143403187404310403143104031431084314031) = box11132_9_gram50_run0 :=
  box11132_9_gram50_run0_eq

private def box11132_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram50_run0 0 0 4 7 (-87570722771054) false).map Grid.toRows)
private def box11132_9_gram50_left : Option (Grid 12) := box11132_9_gram50_leftRows.map Grid.ofRows
private theorem box11132_9_gram50_left_eq : splitChild? row11132Orientation.signs box11132_9_gram50_run0 0 0 4 7 (-87570722771054) false = box11132_9_gram50_left := by decide +kernel

private def box11132_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram50_run0 0 0 4 7 (-87570722771054) true).map Grid.toRows)
private def box11132_9_gram50_right : Option (Grid 12) := box11132_9_gram50_rightRows.map Grid.ofRows
private theorem box11132_9_gram50_right_eq : splitChild? row11132Orientation.signs box11132_9_gram50_run0 0 0 4 7 (-87570722771054) true = box11132_9_gram50_right := by decide +kernel

private def box11132_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram50_left.bind (run row11132Orientation.signs 3 0x708487438643))).map Grid.toRows)
private def box11132_9_gram51_run0 : Option (Grid 12) := box11132_9_gram51_run0Rows.map Grid.ofRows
private theorem box11132_9_gram51_run0_eq : (box11132_9_gram50_left.bind (run row11132Orientation.signs 3 0x708487438643)) = box11132_9_gram51_run0 := by decide +kernel

private theorem box11132_9_gram51_run : box11132_9_gram50_left.bind (run row11132Orientation.signs 3 0x708487438643) = box11132_9_gram51_run0 :=
  box11132_9_gram51_run0_eq

private def box11132_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram51_run0 0 0 4 7 (-107540374042325) false).map Grid.toRows)
private def box11132_9_gram51_left : Option (Grid 12) := box11132_9_gram51_leftRows.map Grid.ofRows
private theorem box11132_9_gram51_left_eq : splitChild? row11132Orientation.signs box11132_9_gram51_run0 0 0 4 7 (-107540374042325) false = box11132_9_gram51_left := by decide +kernel

private def box11132_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_9_gram51_run0 0 0 4 7 (-107540374042325) true).map Grid.toRows)
private def box11132_9_gram51_right : Option (Grid 12) := box11132_9_gram51_rightRows.map Grid.ofRows
private theorem box11132_9_gram51_right_eq : splitChild? row11132Orientation.signs box11132_9_gram51_run0 0 0 4 7 (-107540374042325) true = box11132_9_gram51_right := by decide +kernel

private def box11132_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram51_left.bind (run row11132Orientation.signs 11 0x84b9986484b9986484b998a7a96486a7a67497648743))).map Grid.toRows)
private def box11132_9_gram52_run0 : Option (Grid 12) := box11132_9_gram52_run0Rows.map Grid.ofRows
private theorem box11132_9_gram52_run0_eq : (box11132_9_gram51_left.bind (run row11132Orientation.signs 11 0x84b9986484b9986484b998a7a96486a7a67497648743)) = box11132_9_gram52_run0 := by decide +kernel

private theorem box11132_9_gram52_run : box11132_9_gram51_left.bind (run row11132Orientation.signs 11 0x84b9986484b9986484b998a7a96486a7a67497648743) = box11132_9_gram52_run0 :=
  box11132_9_gram52_run0_eq

def box11132_9_gram52 : Tree 12 := .close 11 0x84b9986484b9986484b998a7a96486a7a67497648743
private theorem box11132_9_gram52_checked : box11132_9_gram52.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box11132_9_gram52_run (by decide +kernel)

private def box11132_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram51_right.bind (run row11132Orientation.signs 32 0x84b998a7b4828732824084b998a782b58732824085b984b995b898a782b59574857454a287329840824082b58574a964a264b25454a29041324054a7a2764276a6749174976472647240))).map Grid.toRows)
private def box11132_9_gram53_run0 : Option (Grid 12) := box11132_9_gram53_run0Rows.map Grid.ofRows
private theorem box11132_9_gram53_run0_eq : (box11132_9_gram51_right.bind (run row11132Orientation.signs 32 0x84b998a7b4828732824084b998a782b58732824085b984b995b898a782b59574857454a287329840824082b58574a964a264b25454a29041324054a7a2764276a6749174976472647240)) = box11132_9_gram53_run0 := by decide +kernel

private def box11132_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram53_run0.bind (run row11132Orientation.signs 5 0x84b998a7b48287328240))).map Grid.toRows)
private def box11132_9_gram53_run32 : Option (Grid 12) := box11132_9_gram53_run32Rows.map Grid.ofRows
private theorem box11132_9_gram53_run32_eq : (box11132_9_gram53_run0.bind (run row11132Orientation.signs 5 0x84b998a7b48287328240)) = box11132_9_gram53_run32 := by decide +kernel

private theorem box11132_9_gram53_run : box11132_9_gram51_right.bind (run row11132Orientation.signs 37 0x84b998a7b4828732824084b998a782b58732824085b984b995b898a782b59574857454a287329840824082b58574a964a264b25454a29041324054a7a2764276a6749174976472647240) = box11132_9_gram53_run32 :=
  run_from_eq row11132Orientation.signs 32 5 0x84b998a7b4828732824084b998a782b58732824085b984b995b898a782b59574857454a287329840824082b58574a964a264b25454a29041324054a7a2764276a6749174976472647240 box11132_9_gram53_run0_eq (box11132_9_gram53_run32_eq)

def box11132_9_gram53 : Tree 12 := .close 37 0x84b998a7b4828732824084b998a782b58732824085b984b995b898a782b59574857454a287329840824082b58574a964a264b25454a29041324054a7a2764276a6749174976472647240
private theorem box11132_9_gram53_checked : box11132_9_gram53.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram53_run (by decide +kernel)

def box11132_9_gram51 : Tree 12 := .split 3 0x708487438643 4 7 (-107540374042325) box11132_9_gram52 box11132_9_gram53
private theorem box11132_9_gram51_checked : box11132_9_gram51.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box11132_9_gram51_run box11132_9_gram51_left_eq box11132_9_gram51_right_eq box11132_9_gram52_checked box11132_9_gram53_checked

private def box11132_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_9_gram50_right.bind (run row11132Orientation.signs 6 0x817481437481847187404310))).map Grid.toRows)
private def box11132_9_gram54_run0 : Option (Grid 12) := box11132_9_gram54_run0Rows.map Grid.ofRows
private theorem box11132_9_gram54_run0_eq : (box11132_9_gram50_right.bind (run row11132Orientation.signs 6 0x817481437481847187404310)) = box11132_9_gram54_run0 := by decide +kernel

private theorem box11132_9_gram54_run : box11132_9_gram50_right.bind (run row11132Orientation.signs 6 0x817481437481847187404310) = box11132_9_gram54_run0 :=
  box11132_9_gram54_run0_eq

def box11132_9_gram54 : Tree 12 := .close 6 0x817481437481847187404310
private theorem box11132_9_gram54_checked : box11132_9_gram54.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box11132_9_gram54_run (by decide +kernel)

def box11132_9_gram50 : Tree 12 := .split 17 0x81438043748140318740431070848143403187404310403143104031431084314031 4 7 (-87570722771054) box11132_9_gram51 box11132_9_gram54
private theorem box11132_9_gram50_checked : box11132_9_gram50.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box11132_9_gram50_run box11132_9_gram50_left_eq box11132_9_gram50_right_eq box11132_9_gram51_checked box11132_9_gram54_checked

def box11132_9_gram36 : Tree 12 := .split 2 0x547672a4 3 4 (79857820611425) box11132_9_gram37 box11132_9_gram50
private theorem box11132_9_gram36_checked : box11132_9_gram36.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_9_gram36_run box11132_9_gram36_left_eq box11132_9_gram36_right_eq box11132_9_gram37_checked box11132_9_gram50_checked

def box11132_9_gram0 : Tree 12 := .split 3 0x82a474a27261 4 7 (-127510025313596) box11132_9_gram1 box11132_9_gram36
private theorem box11132_9_gram0_checked : box11132_9_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_9_start = true :=
  Tree.checkToFrom_split_eq box11132_9_gram0_run box11132_9_gram0_left_eq box11132_9_gram0_right_eq box11132_9_gram1_checked box11132_9_gram36_checked

def box11132_9 : CoherenceTree 12 := .box box11132_9_gram0

theorem box11132_9_checked : box11132_9.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11132_9_gram0)
    box11132_9_start_eq box11132_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
