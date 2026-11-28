module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11132 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11132_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11132Pattern row11132Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11132_5_start : Option (Grid 12) := box11132_5_startRows.map Grid.ofRows
private theorem box11132_5_start_eq : (some (angleStart row11132Pattern row11132Cuts (205635062673177, 206004498580110))) = box11132_5_start := by decide +kernel

private def box11132_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_start.bind (run row11132Orientation.signs 3 0x82a4b3843210))).map Grid.toRows)
private def box11132_5_gram0_run0 : Option (Grid 12) := box11132_5_gram0_run0Rows.map Grid.ofRows
private theorem box11132_5_gram0_run0_eq : (box11132_5_start.bind (run row11132Orientation.signs 3 0x82a4b3843210)) = box11132_5_gram0_run0 := by decide +kernel

private theorem box11132_5_gram0_run : box11132_5_start.bind (run row11132Orientation.signs 3 0x82a4b3843210) = box11132_5_gram0_run0 :=
  box11132_5_gram0_run0_eq

private def box11132_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram0_run0 0 0 4 7 (-125253412774623) false).map Grid.toRows)
private def box11132_5_gram0_left : Option (Grid 12) := box11132_5_gram0_leftRows.map Grid.ofRows
private theorem box11132_5_gram0_left_eq : splitChild? row11132Orientation.signs box11132_5_gram0_run0 0 0 4 7 (-125253412774623) false = box11132_5_gram0_left := by decide +kernel

private def box11132_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram0_run0 0 0 4 7 (-125253412774623) true).map Grid.toRows)
private def box11132_5_gram0_right : Option (Grid 12) := box11132_5_gram0_rightRows.map Grid.ofRows
private theorem box11132_5_gram0_right_eq : splitChild? row11132Orientation.signs box11132_5_gram0_run0 0 0 4 7 (-125253412774623) true = box11132_5_gram0_right := by decide +kernel

private theorem box11132_5_gram1_run : box11132_5_gram0_left.bind (run row11132Orientation.signs 0 0x0) = box11132_5_gram0_left :=
  run_from_zero row11132Orientation.signs 0 box11132_5_gram0_left

private def box11132_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram0_left 0 0 3 4 (71959989098365) false).map Grid.toRows)
private def box11132_5_gram1_left : Option (Grid 12) := box11132_5_gram1_leftRows.map Grid.ofRows
private theorem box11132_5_gram1_left_eq : splitChild? row11132Orientation.signs box11132_5_gram0_left 0 0 3 4 (71959989098365) false = box11132_5_gram1_left := by decide +kernel

private def box11132_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram0_left 0 0 3 4 (71959989098365) true).map Grid.toRows)
private def box11132_5_gram1_right : Option (Grid 12) := box11132_5_gram1_rightRows.map Grid.ofRows
private theorem box11132_5_gram1_right_eq : splitChild? row11132Orientation.signs box11132_5_gram0_left 0 0 3 4 (71959989098365) true = box11132_5_gram1_right := by decide +kernel

private theorem box11132_5_gram2_run : box11132_5_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_5_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_5_gram1_left

private def box11132_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram1_left 0 0 4 7 (-165628955677367) false).map Grid.toRows)
private def box11132_5_gram2_left : Option (Grid 12) := box11132_5_gram2_leftRows.map Grid.ofRows
private theorem box11132_5_gram2_left_eq : splitChild? row11132Orientation.signs box11132_5_gram1_left 0 0 4 7 (-165628955677367) false = box11132_5_gram2_left := by decide +kernel

private def box11132_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram1_left 0 0 4 7 (-165628955677367) true).map Grid.toRows)
private def box11132_5_gram2_right : Option (Grid 12) := box11132_5_gram2_rightRows.map Grid.ofRows
private theorem box11132_5_gram2_right_eq : splitChild? row11132Orientation.signs box11132_5_gram1_left 0 0 4 7 (-165628955677367) true = box11132_5_gram2_right := by decide +kernel

private theorem box11132_5_gram3_run : box11132_5_gram2_left.bind (run row11132Orientation.signs 0 0x0) = box11132_5_gram2_left :=
  run_from_zero row11132Orientation.signs 0 box11132_5_gram2_left

private def box11132_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram2_left 0 0 3 4 (45471771668025) false).map Grid.toRows)
private def box11132_5_gram3_left : Option (Grid 12) := box11132_5_gram3_leftRows.map Grid.ofRows
private theorem box11132_5_gram3_left_eq : splitChild? row11132Orientation.signs box11132_5_gram2_left 0 0 3 4 (45471771668025) false = box11132_5_gram3_left := by decide +kernel

private def box11132_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram2_left 0 0 3 4 (45471771668025) true).map Grid.toRows)
private def box11132_5_gram3_right : Option (Grid 12) := box11132_5_gram3_rightRows.map Grid.ofRows
private theorem box11132_5_gram3_right_eq : splitChild? row11132Orientation.signs box11132_5_gram2_left 0 0 3 4 (45471771668025) true = box11132_5_gram3_right := by decide +kernel

private def box11132_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram3_left.bind (run row11132Orientation.signs 2 0x87434031))).map Grid.toRows)
private def box11132_5_gram4_run0 : Option (Grid 12) := box11132_5_gram4_run0Rows.map Grid.ofRows
private theorem box11132_5_gram4_run0_eq : (box11132_5_gram3_left.bind (run row11132Orientation.signs 2 0x87434031)) = box11132_5_gram4_run0 := by decide +kernel

private theorem box11132_5_gram4_run : box11132_5_gram3_left.bind (run row11132Orientation.signs 2 0x87434031) = box11132_5_gram4_run0 :=
  box11132_5_gram4_run0_eq

private def box11132_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram4_run0 0 0 4 7 (-185816727128739) false).map Grid.toRows)
private def box11132_5_gram4_left : Option (Grid 12) := box11132_5_gram4_leftRows.map Grid.ofRows
private theorem box11132_5_gram4_left_eq : splitChild? row11132Orientation.signs box11132_5_gram4_run0 0 0 4 7 (-185816727128739) false = box11132_5_gram4_left := by decide +kernel

private def box11132_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram4_run0 0 0 4 7 (-185816727128739) true).map Grid.toRows)
private def box11132_5_gram4_right : Option (Grid 12) := box11132_5_gram4_rightRows.map Grid.ofRows
private theorem box11132_5_gram4_right_eq : splitChild? row11132Orientation.signs box11132_5_gram4_run0 0 0 4 7 (-185816727128739) true = box11132_5_gram4_right := by decide +kernel

private def box11132_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram4_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_5_gram5_run0 : Option (Grid 12) := box11132_5_gram5_run0Rows.map Grid.ofRows
private theorem box11132_5_gram5_run0_eq : (box11132_5_gram4_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_5_gram5_run0 := by decide +kernel

private theorem box11132_5_gram5_run : box11132_5_gram4_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_5_gram5_run0 :=
  box11132_5_gram5_run0_eq

def box11132_5_gram5 : Tree 12 := .close 1 0x7041
private theorem box11132_5_gram5_checked : box11132_5_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box11132_5_gram5_run (by decide +kernel)

private def box11132_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram4_right.bind (run row11132Orientation.signs 6 0x85a998a7a964a164a6749764))).map Grid.toRows)
private def box11132_5_gram6_run0 : Option (Grid 12) := box11132_5_gram6_run0Rows.map Grid.ofRows
private theorem box11132_5_gram6_run0_eq : (box11132_5_gram4_right.bind (run row11132Orientation.signs 6 0x85a998a7a964a164a6749764)) = box11132_5_gram6_run0 := by decide +kernel

private theorem box11132_5_gram6_run : box11132_5_gram4_right.bind (run row11132Orientation.signs 6 0x85a998a7a964a164a6749764) = box11132_5_gram6_run0 :=
  box11132_5_gram6_run0_eq

private def box11132_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram6_run0 0 0 3 4 (32227662952855) false).map Grid.toRows)
private def box11132_5_gram6_left : Option (Grid 12) := box11132_5_gram6_leftRows.map Grid.ofRows
private theorem box11132_5_gram6_left_eq : splitChild? row11132Orientation.signs box11132_5_gram6_run0 0 0 3 4 (32227662952855) false = box11132_5_gram6_left := by decide +kernel

private def box11132_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram6_run0 0 0 3 4 (32227662952855) true).map Grid.toRows)
private def box11132_5_gram6_right : Option (Grid 12) := box11132_5_gram6_rightRows.map Grid.ofRows
private theorem box11132_5_gram6_right_eq : splitChild? row11132Orientation.signs box11132_5_gram6_run0 0 0 3 4 (32227662952855) true = box11132_5_gram6_right := by decide +kernel

private def box11132_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram6_left.bind (run row11132Orientation.signs 1 0x9341))).map Grid.toRows)
private def box11132_5_gram7_run0 : Option (Grid 12) := box11132_5_gram7_run0Rows.map Grid.ofRows
private theorem box11132_5_gram7_run0_eq : (box11132_5_gram6_left.bind (run row11132Orientation.signs 1 0x9341)) = box11132_5_gram7_run0 := by decide +kernel

private theorem box11132_5_gram7_run : box11132_5_gram6_left.bind (run row11132Orientation.signs 1 0x9341) = box11132_5_gram7_run0 :=
  box11132_5_gram7_run0_eq

private def box11132_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram7_run0 0 0 4 7 (-175722841403053) false).map Grid.toRows)
private def box11132_5_gram7_left : Option (Grid 12) := box11132_5_gram7_leftRows.map Grid.ofRows
private theorem box11132_5_gram7_left_eq : splitChild? row11132Orientation.signs box11132_5_gram7_run0 0 0 4 7 (-175722841403053) false = box11132_5_gram7_left := by decide +kernel

private def box11132_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram7_run0 0 0 4 7 (-175722841403053) true).map Grid.toRows)
private def box11132_5_gram7_right : Option (Grid 12) := box11132_5_gram7_rightRows.map Grid.ofRows
private theorem box11132_5_gram7_right_eq : splitChild? row11132Orientation.signs box11132_5_gram7_run0 0 0 4 7 (-175722841403053) true = box11132_5_gram7_right := by decide +kernel

private def box11132_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram7_left.bind (run row11132Orientation.signs 21 0xb194b184b493b48384b998a7b394b384a964b4938143934184b9b39898a7a974a6749374917497648743))).map Grid.toRows)
private def box11132_5_gram8_run0 : Option (Grid 12) := box11132_5_gram8_run0Rows.map Grid.ofRows
private theorem box11132_5_gram8_run0_eq : (box11132_5_gram7_left.bind (run row11132Orientation.signs 21 0xb194b184b493b48384b998a7b394b384a964b4938143934184b9b39898a7a974a6749374917497648743)) = box11132_5_gram8_run0 := by decide +kernel

private theorem box11132_5_gram8_run : box11132_5_gram7_left.bind (run row11132Orientation.signs 21 0xb194b184b493b48384b998a7b394b384a964b4938143934184b9b39898a7a974a6749374917497648743) = box11132_5_gram8_run0 :=
  box11132_5_gram8_run0_eq

def box11132_5_gram8 : Tree 12 := .close 21 0xb194b184b493b48384b998a7b394b384a964b4938143934184b9b39898a7a974a6749374917497648743
private theorem box11132_5_gram8_checked : box11132_5_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box11132_5_gram8_run (by decide +kernel)

private def box11132_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram7_right.bind (run row11132Orientation.signs 12 0x43b993a7b384a384b49384b9b39898a7a964a67493749764))).map Grid.toRows)
private def box11132_5_gram9_run0 : Option (Grid 12) := box11132_5_gram9_run0Rows.map Grid.ofRows
private theorem box11132_5_gram9_run0_eq : (box11132_5_gram7_right.bind (run row11132Orientation.signs 12 0x43b993a7b384a384b49384b9b39898a7a964a67493749764)) = box11132_5_gram9_run0 := by decide +kernel

private theorem box11132_5_gram9_run : box11132_5_gram7_right.bind (run row11132Orientation.signs 12 0x43b993a7b384a384b49384b9b39898a7a964a67493749764) = box11132_5_gram9_run0 :=
  box11132_5_gram9_run0_eq

def box11132_5_gram9 : Tree 12 := .close 12 0x43b993a7b384a384b49384b9b39898a7a964a67493749764
private theorem box11132_5_gram9_checked : box11132_5_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box11132_5_gram9_run (by decide +kernel)

def box11132_5_gram7 : Tree 12 := .split 1 0x9341 4 7 (-175722841403053) box11132_5_gram8 box11132_5_gram9
private theorem box11132_5_gram7_checked : box11132_5_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box11132_5_gram7_run box11132_5_gram7_left_eq box11132_5_gram7_right_eq box11132_5_gram8_checked box11132_5_gram9_checked

private def box11132_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram6_right.bind (run row11132Orientation.signs 29 0x84b9b48282b5b25485735362653254325374654353625432657151a4537454325374824354323240532084b953a898a7a3746374874340313240))).map Grid.toRows)
private def box11132_5_gram10_run0 : Option (Grid 12) := box11132_5_gram10_run0Rows.map Grid.ofRows
private theorem box11132_5_gram10_run0_eq : (box11132_5_gram6_right.bind (run row11132Orientation.signs 29 0x84b9b48282b5b25485735362653254325374654353625432657151a4537454325374824354323240532084b953a898a7a3746374874340313240)) = box11132_5_gram10_run0 := by decide +kernel

private theorem box11132_5_gram10_run : box11132_5_gram6_right.bind (run row11132Orientation.signs 29 0x84b9b48282b5b25485735362653254325374654353625432657151a4537454325374824354323240532084b953a898a7a3746374874340313240) = box11132_5_gram10_run0 :=
  box11132_5_gram10_run0_eq

def box11132_5_gram10 : Tree 12 := .close 29 0x84b9b48282b5b25485735362653254325374654353625432657151a4537454325374824354323240532084b953a898a7a3746374874340313240
private theorem box11132_5_gram10_checked : box11132_5_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box11132_5_gram10_run (by decide +kernel)

def box11132_5_gram6 : Tree 12 := .split 6 0x85a998a7a964a164a6749764 3 4 (32227662952855) box11132_5_gram7 box11132_5_gram10
private theorem box11132_5_gram6_checked : box11132_5_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box11132_5_gram6_run box11132_5_gram6_left_eq box11132_5_gram6_right_eq box11132_5_gram7_checked box11132_5_gram10_checked

def box11132_5_gram4 : Tree 12 := .split 2 0x87434031 4 7 (-185816727128739) box11132_5_gram5 box11132_5_gram6
private theorem box11132_5_gram4_checked : box11132_5_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box11132_5_gram4_run box11132_5_gram4_left_eq box11132_5_gram4_right_eq box11132_5_gram5_checked box11132_5_gram6_checked

private def box11132_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram3_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_5_gram11_run0 : Option (Grid 12) := box11132_5_gram11_run0Rows.map Grid.ofRows
private theorem box11132_5_gram11_run0_eq : (box11132_5_gram3_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_5_gram11_run0 := by decide +kernel

private theorem box11132_5_gram11_run : box11132_5_gram3_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_5_gram11_run0 :=
  box11132_5_gram11_run0_eq

def box11132_5_gram11 : Tree 12 := .close 1 0x7043
private theorem box11132_5_gram11_checked : box11132_5_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box11132_5_gram11_run (by decide +kernel)

def box11132_5_gram3 : Tree 12 := .split 0 0x0 3 4 (45471771668025) box11132_5_gram4 box11132_5_gram11
private theorem box11132_5_gram3_checked : box11132_5_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box11132_5_gram3_run box11132_5_gram3_left_eq box11132_5_gram3_right_eq box11132_5_gram4_checked box11132_5_gram11_checked

private theorem box11132_5_gram12_run : box11132_5_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_5_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_5_gram2_right

private def box11132_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram2_right 0 0 3 4 (45471771668025) false).map Grid.toRows)
private def box11132_5_gram12_left : Option (Grid 12) := box11132_5_gram12_leftRows.map Grid.ofRows
private theorem box11132_5_gram12_left_eq : splitChild? row11132Orientation.signs box11132_5_gram2_right 0 0 3 4 (45471771668025) false = box11132_5_gram12_left := by decide +kernel

private def box11132_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram2_right 0 0 3 4 (45471771668025) true).map Grid.toRows)
private def box11132_5_gram12_right : Option (Grid 12) := box11132_5_gram12_rightRows.map Grid.ofRows
private theorem box11132_5_gram12_right_eq : splitChild? row11132Orientation.signs box11132_5_gram2_right 0 0 3 4 (45471771668025) true = box11132_5_gram12_right := by decide +kernel

private theorem box11132_5_gram13_run : box11132_5_gram12_left.bind (run row11132Orientation.signs 0 0x0) = box11132_5_gram12_left :=
  run_from_zero row11132Orientation.signs 0 box11132_5_gram12_left

private def box11132_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram12_left 0 0 4 7 (-145441184225995) false).map Grid.toRows)
private def box11132_5_gram13_left : Option (Grid 12) := box11132_5_gram13_leftRows.map Grid.ofRows
private theorem box11132_5_gram13_left_eq : splitChild? row11132Orientation.signs box11132_5_gram12_left 0 0 4 7 (-145441184225995) false = box11132_5_gram13_left := by decide +kernel

private def box11132_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram12_left 0 0 4 7 (-145441184225995) true).map Grid.toRows)
private def box11132_5_gram13_right : Option (Grid 12) := box11132_5_gram13_rightRows.map Grid.ofRows
private theorem box11132_5_gram13_right_eq : splitChild? row11132Orientation.signs box11132_5_gram12_left 0 0 4 7 (-145441184225995) true = box11132_5_gram13_right := by decide +kernel

private def box11132_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram13_left.bind (run row11132Orientation.signs 4 0xa964a67493749764))).map Grid.toRows)
private def box11132_5_gram14_run0 : Option (Grid 12) := box11132_5_gram14_run0Rows.map Grid.ofRows
private theorem box11132_5_gram14_run0_eq : (box11132_5_gram13_left.bind (run row11132Orientation.signs 4 0xa964a67493749764)) = box11132_5_gram14_run0 := by decide +kernel

private theorem box11132_5_gram14_run : box11132_5_gram13_left.bind (run row11132Orientation.signs 4 0xa964a67493749764) = box11132_5_gram14_run0 :=
  box11132_5_gram14_run0_eq

private def box11132_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram14_run0 0 0 3 4 (32227662952855) false).map Grid.toRows)
private def box11132_5_gram14_left : Option (Grid 12) := box11132_5_gram14_leftRows.map Grid.ofRows
private theorem box11132_5_gram14_left_eq : splitChild? row11132Orientation.signs box11132_5_gram14_run0 0 0 3 4 (32227662952855) false = box11132_5_gram14_left := by decide +kernel

private def box11132_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram14_run0 0 0 3 4 (32227662952855) true).map Grid.toRows)
private def box11132_5_gram14_right : Option (Grid 12) := box11132_5_gram14_rightRows.map Grid.ofRows
private theorem box11132_5_gram14_right_eq : splitChild? row11132Orientation.signs box11132_5_gram14_run0 0 0 3 4 (32227662952855) true = box11132_5_gram14_right := by decide +kernel

private def box11132_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram14_left.bind (run row11132Orientation.signs 8 0x324084b998a787438643934163414031))).map Grid.toRows)
private def box11132_5_gram15_run0 : Option (Grid 12) := box11132_5_gram15_run0Rows.map Grid.ofRows
private theorem box11132_5_gram15_run0_eq : (box11132_5_gram14_left.bind (run row11132Orientation.signs 8 0x324084b998a787438643934163414031)) = box11132_5_gram15_run0 := by decide +kernel

private theorem box11132_5_gram15_run : box11132_5_gram14_left.bind (run row11132Orientation.signs 8 0x324084b998a787438643934163414031) = box11132_5_gram15_run0 :=
  box11132_5_gram15_run0_eq

private def box11132_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram15_run0 0 0 4 7 (-155535069951681) false).map Grid.toRows)
private def box11132_5_gram15_left : Option (Grid 12) := box11132_5_gram15_leftRows.map Grid.ofRows
private theorem box11132_5_gram15_left_eq : splitChild? row11132Orientation.signs box11132_5_gram15_run0 0 0 4 7 (-155535069951681) false = box11132_5_gram15_left := by decide +kernel

private def box11132_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram15_run0 0 0 4 7 (-155535069951681) true).map Grid.toRows)
private def box11132_5_gram15_right : Option (Grid 12) := box11132_5_gram15_rightRows.map Grid.ofRows
private theorem box11132_5_gram15_right_eq : splitChild? row11132Orientation.signs box11132_5_gram15_run0 0 0 4 7 (-155535069951681) true = box11132_5_gram15_right := by decide +kernel

private def box11132_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram15_left.bind (run row11132Orientation.signs 23 0x42b8b49882b598b498a4b493b243824384b985a9b39898a793a7a384a964876484b998a786a7a974a67497648743))).map Grid.toRows)
private def box11132_5_gram16_run0 : Option (Grid 12) := box11132_5_gram16_run0Rows.map Grid.ofRows
private theorem box11132_5_gram16_run0_eq : (box11132_5_gram15_left.bind (run row11132Orientation.signs 23 0x42b8b49882b598b498a4b493b243824384b985a9b39898a793a7a384a964876484b998a786a7a974a67497648743)) = box11132_5_gram16_run0 := by decide +kernel

private theorem box11132_5_gram16_run : box11132_5_gram15_left.bind (run row11132Orientation.signs 23 0x42b8b49882b598b498a4b493b243824384b985a9b39898a793a7a384a964876484b998a786a7a974a67497648743) = box11132_5_gram16_run0 :=
  box11132_5_gram16_run0_eq

def box11132_5_gram16 : Tree 12 := .close 23 0x42b8b49882b598b498a4b493b243824384b985a9b39898a793a7a384a964876484b998a786a7a974a67497648743
private theorem box11132_5_gram16_checked : box11132_5_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box11132_5_gram16_run (by decide +kernel)

private def box11132_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram15_right.bind (run row11132Orientation.signs 23 0xb186b694b194b184618486748164b493867387439143814384b9b39898a793a763a7a387a376a974a67497648743))).map Grid.toRows)
private def box11132_5_gram17_run0 : Option (Grid 12) := box11132_5_gram17_run0Rows.map Grid.ofRows
private theorem box11132_5_gram17_run0_eq : (box11132_5_gram15_right.bind (run row11132Orientation.signs 23 0xb186b694b194b184618486748164b493867387439143814384b9b39898a793a763a7a387a376a974a67497648743)) = box11132_5_gram17_run0 := by decide +kernel

private theorem box11132_5_gram17_run : box11132_5_gram15_right.bind (run row11132Orientation.signs 23 0xb186b694b194b184618486748164b493867387439143814384b9b39898a793a763a7a387a376a974a67497648743) = box11132_5_gram17_run0 :=
  box11132_5_gram17_run0_eq

def box11132_5_gram17 : Tree 12 := .close 23 0xb186b694b194b184618486748164b493867387439143814384b9b39898a793a763a7a387a376a974a67497648743
private theorem box11132_5_gram17_checked : box11132_5_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box11132_5_gram17_run (by decide +kernel)

def box11132_5_gram15 : Tree 12 := .split 8 0x324084b998a787438643934163414031 4 7 (-155535069951681) box11132_5_gram16 box11132_5_gram17
private theorem box11132_5_gram15_checked : box11132_5_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box11132_5_gram15_run box11132_5_gram15_left_eq box11132_5_gram15_right_eq box11132_5_gram16_checked box11132_5_gram17_checked

private def box11132_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram14_right.bind (run row11132Orientation.signs 8 0xa3849243324084b998a7936487434031))).map Grid.toRows)
private def box11132_5_gram18_run0 : Option (Grid 12) := box11132_5_gram18_run0Rows.map Grid.ofRows
private theorem box11132_5_gram18_run0_eq : (box11132_5_gram14_right.bind (run row11132Orientation.signs 8 0xa3849243324084b998a7936487434031)) = box11132_5_gram18_run0 := by decide +kernel

private theorem box11132_5_gram18_run : box11132_5_gram14_right.bind (run row11132Orientation.signs 8 0xa3849243324084b998a7936487434031) = box11132_5_gram18_run0 :=
  box11132_5_gram18_run0_eq

private def box11132_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram18_run0 0 0 4 7 (-155535069951681) false).map Grid.toRows)
private def box11132_5_gram18_left : Option (Grid 12) := box11132_5_gram18_leftRows.map Grid.ofRows
private theorem box11132_5_gram18_left_eq : splitChild? row11132Orientation.signs box11132_5_gram18_run0 0 0 4 7 (-155535069951681) false = box11132_5_gram18_left := by decide +kernel

private def box11132_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram18_run0 0 0 4 7 (-155535069951681) true).map Grid.toRows)
private def box11132_5_gram18_right : Option (Grid 12) := box11132_5_gram18_rightRows.map Grid.ofRows
private theorem box11132_5_gram18_right_eq : splitChild? row11132Orientation.signs box11132_5_gram18_run0 0 0 4 7 (-155535069951681) true = box11132_5_gram18_right := by decide +kernel

private def box11132_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram18_left.bind (run row11132Orientation.signs 14 0x82b992b882b5b243824384b985a9b498b39898a7a974937497648743))).map Grid.toRows)
private def box11132_5_gram19_run0 : Option (Grid 12) := box11132_5_gram19_run0Rows.map Grid.ofRows
private theorem box11132_5_gram19_run0_eq : (box11132_5_gram18_left.bind (run row11132Orientation.signs 14 0x82b992b882b5b243824384b985a9b498b39898a7a974937497648743)) = box11132_5_gram19_run0 := by decide +kernel

private theorem box11132_5_gram19_run : box11132_5_gram18_left.bind (run row11132Orientation.signs 14 0x82b992b882b5b243824384b985a9b498b39898a7a974937497648743) = box11132_5_gram19_run0 :=
  box11132_5_gram19_run0_eq

def box11132_5_gram19 : Tree 12 := .close 14 0x82b992b882b5b243824384b985a9b498b39898a7a974937497648743
private theorem box11132_5_gram19_checked : box11132_5_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box11132_5_gram19_run (by decide +kernel)

private def box11132_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram18_right.bind (run row11132Orientation.signs 16 0x82b992b898a782b5a964b243824384b985a9b498b39898a793a7a974a6749764))).map Grid.toRows)
private def box11132_5_gram20_run0 : Option (Grid 12) := box11132_5_gram20_run0Rows.map Grid.ofRows
private theorem box11132_5_gram20_run0_eq : (box11132_5_gram18_right.bind (run row11132Orientation.signs 16 0x82b992b898a782b5a964b243824384b985a9b498b39898a793a7a974a6749764)) = box11132_5_gram20_run0 := by decide +kernel

private theorem box11132_5_gram20_run : box11132_5_gram18_right.bind (run row11132Orientation.signs 16 0x82b992b898a782b5a964b243824384b985a9b498b39898a793a7a974a6749764) = box11132_5_gram20_run0 :=
  box11132_5_gram20_run0_eq

def box11132_5_gram20 : Tree 12 := .close 16 0x82b992b898a782b5a964b243824384b985a9b498b39898a793a7a974a6749764
private theorem box11132_5_gram20_checked : box11132_5_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box11132_5_gram20_run (by decide +kernel)

def box11132_5_gram18 : Tree 12 := .split 8 0xa3849243324084b998a7936487434031 4 7 (-155535069951681) box11132_5_gram19 box11132_5_gram20
private theorem box11132_5_gram18_checked : box11132_5_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box11132_5_gram18_run box11132_5_gram18_left_eq box11132_5_gram18_right_eq box11132_5_gram19_checked box11132_5_gram20_checked

def box11132_5_gram14 : Tree 12 := .split 4 0xa964a67493749764 3 4 (32227662952855) box11132_5_gram15 box11132_5_gram18
private theorem box11132_5_gram14_checked : box11132_5_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box11132_5_gram14_run box11132_5_gram14_left_eq box11132_5_gram14_right_eq box11132_5_gram15_checked box11132_5_gram18_checked

private def box11132_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram13_right.bind (run row11132Orientation.signs 6 0x82a5a296a964b254a6749764))).map Grid.toRows)
private def box11132_5_gram21_run0 : Option (Grid 12) := box11132_5_gram21_run0Rows.map Grid.ofRows
private theorem box11132_5_gram21_run0_eq : (box11132_5_gram13_right.bind (run row11132Orientation.signs 6 0x82a5a296a964b254a6749764)) = box11132_5_gram21_run0 := by decide +kernel

private theorem box11132_5_gram21_run : box11132_5_gram13_right.bind (run row11132Orientation.signs 6 0x82a5a296a964b254a6749764) = box11132_5_gram21_run0 :=
  box11132_5_gram21_run0_eq

private def box11132_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram21_run0 0 0 3 4 (32227662952855) false).map Grid.toRows)
private def box11132_5_gram21_left : Option (Grid 12) := box11132_5_gram21_leftRows.map Grid.ofRows
private theorem box11132_5_gram21_left_eq : splitChild? row11132Orientation.signs box11132_5_gram21_run0 0 0 3 4 (32227662952855) false = box11132_5_gram21_left := by decide +kernel

private def box11132_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram21_run0 0 0 3 4 (32227662952855) true).map Grid.toRows)
private def box11132_5_gram21_right : Option (Grid 12) := box11132_5_gram21_rightRows.map Grid.ofRows
private theorem box11132_5_gram21_right_eq : splitChild? row11132Orientation.signs box11132_5_gram21_run0 0 0 3 4 (32227662952855) true = box11132_5_gram21_right := by decide +kernel

private def box11132_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram21_left.bind (run row11132Orientation.signs 6 0x4376637463a7a38787436341))).map Grid.toRows)
private def box11132_5_gram22_run0 : Option (Grid 12) := box11132_5_gram22_run0Rows.map Grid.ofRows
private theorem box11132_5_gram22_run0_eq : (box11132_5_gram21_left.bind (run row11132Orientation.signs 6 0x4376637463a7a38787436341)) = box11132_5_gram22_run0 := by decide +kernel

private theorem box11132_5_gram22_run : box11132_5_gram21_left.bind (run row11132Orientation.signs 6 0x4376637463a7a38787436341) = box11132_5_gram22_run0 :=
  box11132_5_gram22_run0_eq

def box11132_5_gram22 : Tree 12 := .close 6 0x4376637463a7a38787436341
private theorem box11132_5_gram22_checked : box11132_5_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box11132_5_gram22_run (by decide +kernel)

private def box11132_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram21_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031))).map Grid.toRows)
private def box11132_5_gram23_run0 : Option (Grid 12) := box11132_5_gram23_run0Rows.map Grid.ofRows
private theorem box11132_5_gram23_run0_eq : (box11132_5_gram21_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031)) = box11132_5_gram23_run0 := by decide +kernel

private theorem box11132_5_gram23_run : box11132_5_gram21_right.bind (run row11132Orientation.signs 8 0x84b9b482824084b998a7874380434031) = box11132_5_gram23_run0 :=
  box11132_5_gram23_run0_eq

def box11132_5_gram23 : Tree 12 := .close 8 0x84b9b482824084b998a7874380434031
private theorem box11132_5_gram23_checked : box11132_5_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box11132_5_gram23_run (by decide +kernel)

def box11132_5_gram21 : Tree 12 := .split 6 0x82a5a296a964b254a6749764 3 4 (32227662952855) box11132_5_gram22 box11132_5_gram23
private theorem box11132_5_gram21_checked : box11132_5_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box11132_5_gram21_run box11132_5_gram21_left_eq box11132_5_gram21_right_eq box11132_5_gram22_checked box11132_5_gram23_checked

def box11132_5_gram13 : Tree 12 := .split 0 0x0 4 7 (-145441184225995) box11132_5_gram14 box11132_5_gram21
private theorem box11132_5_gram13_checked : box11132_5_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box11132_5_gram13_run box11132_5_gram13_left_eq box11132_5_gram13_right_eq box11132_5_gram14_checked box11132_5_gram21_checked

private def box11132_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram12_right.bind (run row11132Orientation.signs 2 0x87434031))).map Grid.toRows)
private def box11132_5_gram24_run0 : Option (Grid 12) := box11132_5_gram24_run0Rows.map Grid.ofRows
private theorem box11132_5_gram24_run0_eq : (box11132_5_gram12_right.bind (run row11132Orientation.signs 2 0x87434031)) = box11132_5_gram24_run0 := by decide +kernel

private theorem box11132_5_gram24_run : box11132_5_gram12_right.bind (run row11132Orientation.signs 2 0x87434031) = box11132_5_gram24_run0 :=
  box11132_5_gram24_run0_eq

private def box11132_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram24_run0 0 0 4 7 (-145441184225995) false).map Grid.toRows)
private def box11132_5_gram24_left : Option (Grid 12) := box11132_5_gram24_leftRows.map Grid.ofRows
private theorem box11132_5_gram24_left_eq : splitChild? row11132Orientation.signs box11132_5_gram24_run0 0 0 4 7 (-145441184225995) false = box11132_5_gram24_left := by decide +kernel

private def box11132_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram24_run0 0 0 4 7 (-145441184225995) true).map Grid.toRows)
private def box11132_5_gram24_right : Option (Grid 12) := box11132_5_gram24_rightRows.map Grid.ofRows
private theorem box11132_5_gram24_right_eq : splitChild? row11132Orientation.signs box11132_5_gram24_run0 0 0 4 7 (-145441184225995) true = box11132_5_gram24_right := by decide +kernel

private def box11132_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram24_left.bind (run row11132Orientation.signs 8 0x84b998a763a7a964a364a67493749764))).map Grid.toRows)
private def box11132_5_gram25_run0 : Option (Grid 12) := box11132_5_gram25_run0Rows.map Grid.ofRows
private theorem box11132_5_gram25_run0_eq : (box11132_5_gram24_left.bind (run row11132Orientation.signs 8 0x84b998a763a7a964a364a67493749764)) = box11132_5_gram25_run0 := by decide +kernel

private theorem box11132_5_gram25_run : box11132_5_gram24_left.bind (run row11132Orientation.signs 8 0x84b998a763a7a964a364a67493749764) = box11132_5_gram25_run0 :=
  box11132_5_gram25_run0_eq

private def box11132_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram25_run0 0 0 3 4 (58715880383195) false).map Grid.toRows)
private def box11132_5_gram25_left : Option (Grid 12) := box11132_5_gram25_leftRows.map Grid.ofRows
private theorem box11132_5_gram25_left_eq : splitChild? row11132Orientation.signs box11132_5_gram25_run0 0 0 3 4 (58715880383195) false = box11132_5_gram25_left := by decide +kernel

private def box11132_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram25_run0 0 0 3 4 (58715880383195) true).map Grid.toRows)
private def box11132_5_gram25_right : Option (Grid 12) := box11132_5_gram25_rightRows.map Grid.ofRows
private theorem box11132_5_gram25_right_eq : splitChild? row11132Orientation.signs box11132_5_gram25_run0 0 0 3 4 (58715880383195) true = box11132_5_gram25_right := by decide +kernel

private def box11132_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram25_left.bind (run row11132Orientation.signs 15 0x84b9b482824082b5b2438043324084b985a9b498b39898a7936487434031))).map Grid.toRows)
private def box11132_5_gram26_run0 : Option (Grid 12) := box11132_5_gram26_run0Rows.map Grid.ofRows
private theorem box11132_5_gram26_run0_eq : (box11132_5_gram25_left.bind (run row11132Orientation.signs 15 0x84b9b482824082b5b2438043324084b985a9b498b39898a7936487434031)) = box11132_5_gram26_run0 := by decide +kernel

private theorem box11132_5_gram26_run : box11132_5_gram25_left.bind (run row11132Orientation.signs 15 0x84b9b482824082b5b2438043324084b985a9b498b39898a7936487434031) = box11132_5_gram26_run0 :=
  box11132_5_gram26_run0_eq

def box11132_5_gram26 : Tree 12 := .close 15 0x84b9b482824082b5b2438043324084b985a9b498b39898a7936487434031
private theorem box11132_5_gram26_checked : box11132_5_gram26.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box11132_5_gram26_run (by decide +kernel)

private def box11132_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram25_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_5_gram27_run0 : Option (Grid 12) := box11132_5_gram27_run0Rows.map Grid.ofRows
private theorem box11132_5_gram27_run0_eq : (box11132_5_gram25_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_5_gram27_run0 := by decide +kernel

private theorem box11132_5_gram27_run : box11132_5_gram25_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_5_gram27_run0 :=
  box11132_5_gram27_run0_eq

def box11132_5_gram27 : Tree 12 := .close 1 0x7043
private theorem box11132_5_gram27_checked : box11132_5_gram27.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box11132_5_gram27_run (by decide +kernel)

def box11132_5_gram25 : Tree 12 := .split 8 0x84b998a763a7a964a364a67493749764 3 4 (58715880383195) box11132_5_gram26 box11132_5_gram27
private theorem box11132_5_gram25_checked : box11132_5_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box11132_5_gram25_run box11132_5_gram25_left_eq box11132_5_gram25_right_eq box11132_5_gram26_checked box11132_5_gram27_checked

private def box11132_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram24_right.bind (run row11132Orientation.signs 12 0x84b9b482824082a5804384b998a7a296a964b254a6749764))).map Grid.toRows)
private def box11132_5_gram28_run0 : Option (Grid 12) := box11132_5_gram28_run0Rows.map Grid.ofRows
private theorem box11132_5_gram28_run0_eq : (box11132_5_gram24_right.bind (run row11132Orientation.signs 12 0x84b9b482824082a5804384b998a7a296a964b254a6749764)) = box11132_5_gram28_run0 := by decide +kernel

private theorem box11132_5_gram28_run : box11132_5_gram24_right.bind (run row11132Orientation.signs 12 0x84b9b482824082a5804384b998a7a296a964b254a6749764) = box11132_5_gram28_run0 :=
  box11132_5_gram28_run0_eq

def box11132_5_gram28 : Tree 12 := .close 12 0x84b9b482824082a5804384b998a7a296a964b254a6749764
private theorem box11132_5_gram28_checked : box11132_5_gram28.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box11132_5_gram28_run (by decide +kernel)

def box11132_5_gram24 : Tree 12 := .split 2 0x87434031 4 7 (-145441184225995) box11132_5_gram25 box11132_5_gram28
private theorem box11132_5_gram24_checked : box11132_5_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box11132_5_gram24_run box11132_5_gram24_left_eq box11132_5_gram24_right_eq box11132_5_gram25_checked box11132_5_gram28_checked

def box11132_5_gram12 : Tree 12 := .split 0 0x0 3 4 (45471771668025) box11132_5_gram13 box11132_5_gram24
private theorem box11132_5_gram12_checked : box11132_5_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_5_gram12_run box11132_5_gram12_left_eq box11132_5_gram12_right_eq box11132_5_gram13_checked box11132_5_gram24_checked

def box11132_5_gram2 : Tree 12 := .split 0 0x0 4 7 (-165628955677367) box11132_5_gram3 box11132_5_gram12
private theorem box11132_5_gram2_checked : box11132_5_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_5_gram2_run box11132_5_gram2_left_eq box11132_5_gram2_right_eq box11132_5_gram3_checked box11132_5_gram12_checked

private def box11132_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram1_right.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_5_gram29_run0 : Option (Grid 12) := box11132_5_gram29_run0Rows.map Grid.ofRows
private theorem box11132_5_gram29_run0_eq : (box11132_5_gram1_right.bind (run row11132Orientation.signs 1 0x8743)) = box11132_5_gram29_run0 := by decide +kernel

private theorem box11132_5_gram29_run : box11132_5_gram1_right.bind (run row11132Orientation.signs 1 0x8743) = box11132_5_gram29_run0 :=
  box11132_5_gram29_run0_eq

private def box11132_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram29_run0 0 0 3 4 (91910391881484) false).map Grid.toRows)
private def box11132_5_gram29_left : Option (Grid 12) := box11132_5_gram29_leftRows.map Grid.ofRows
private theorem box11132_5_gram29_left_eq : splitChild? row11132Orientation.signs box11132_5_gram29_run0 0 0 3 4 (91910391881484) false = box11132_5_gram29_left := by decide +kernel

private def box11132_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram29_run0 0 0 3 4 (91910391881484) true).map Grid.toRows)
private def box11132_5_gram29_right : Option (Grid 12) := box11132_5_gram29_rightRows.map Grid.ofRows
private theorem box11132_5_gram29_right_eq : splitChild? row11132Orientation.signs box11132_5_gram29_run0 0 0 3 4 (91910391881484) true = box11132_5_gram29_right := by decide +kernel

private def box11132_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram29_left.bind (run row11132Orientation.signs 13 0x214332404231213084b998a7a964a67497643240743070434031))).map Grid.toRows)
private def box11132_5_gram30_run0 : Option (Grid 12) := box11132_5_gram30_run0Rows.map Grid.ofRows
private theorem box11132_5_gram30_run0_eq : (box11132_5_gram29_left.bind (run row11132Orientation.signs 13 0x214332404231213084b998a7a964a67497643240743070434031)) = box11132_5_gram30_run0 := by decide +kernel

private theorem box11132_5_gram30_run : box11132_5_gram29_left.bind (run row11132Orientation.signs 13 0x214332404231213084b998a7a964a67497643240743070434031) = box11132_5_gram30_run0 :=
  box11132_5_gram30_run0_eq

private def box11132_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram30_run0 0 0 4 7 (-140407186994337) false).map Grid.toRows)
private def box11132_5_gram30_left : Option (Grid 12) := box11132_5_gram30_leftRows.map Grid.ofRows
private theorem box11132_5_gram30_left_eq : splitChild? row11132Orientation.signs box11132_5_gram30_run0 0 0 4 7 (-140407186994337) false = box11132_5_gram30_left := by decide +kernel

private def box11132_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram30_run0 0 0 4 7 (-140407186994337) true).map Grid.toRows)
private def box11132_5_gram30_right : Option (Grid 12) := box11132_5_gram30_rightRows.map Grid.ofRows
private theorem box11132_5_gram30_right_eq : splitChild? row11132Orientation.signs box11132_5_gram30_run0 0 0 4 7 (-140407186994337) true = box11132_5_gram30_right := by decide +kernel

private def box11132_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram30_left.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_5_gram31_run0 : Option (Grid 12) := box11132_5_gram31_run0Rows.map Grid.ofRows
private theorem box11132_5_gram31_run0_eq : (box11132_5_gram30_left.bind (run row11132Orientation.signs 1 0x7043)) = box11132_5_gram31_run0 := by decide +kernel

private theorem box11132_5_gram31_run : box11132_5_gram30_left.bind (run row11132Orientation.signs 1 0x7043) = box11132_5_gram31_run0 :=
  box11132_5_gram31_run0_eq

def box11132_5_gram31 : Tree 12 := .close 1 0x7043
private theorem box11132_5_gram31_checked : box11132_5_gram31.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box11132_5_gram31_run (by decide +kernel)

private def box11132_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram30_right.bind (run row11132Orientation.signs 25 0x43b993b8b398b3949384986493648643b482824084b9b49898a786a763a782a5a974a674a374a2749764b254726142312130))).map Grid.toRows)
private def box11132_5_gram32_run0 : Option (Grid 12) := box11132_5_gram32_run0Rows.map Grid.ofRows
private theorem box11132_5_gram32_run0_eq : (box11132_5_gram30_right.bind (run row11132Orientation.signs 25 0x43b993b8b398b3949384986493648643b482824084b9b49898a786a763a782a5a974a674a374a2749764b254726142312130)) = box11132_5_gram32_run0 := by decide +kernel

private theorem box11132_5_gram32_run : box11132_5_gram30_right.bind (run row11132Orientation.signs 25 0x43b993b8b398b3949384986493648643b482824084b9b49898a786a763a782a5a974a674a374a2749764b254726142312130) = box11132_5_gram32_run0 :=
  box11132_5_gram32_run0_eq

def box11132_5_gram32 : Tree 12 := .close 25 0x43b993b8b398b3949384986493648643b482824084b9b49898a786a763a782a5a974a674a374a2749764b254726142312130
private theorem box11132_5_gram32_checked : box11132_5_gram32.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box11132_5_gram32_run (by decide +kernel)

def box11132_5_gram30 : Tree 12 := .split 13 0x214332404231213084b998a7a964a67497643240743070434031 4 7 (-140407186994337) box11132_5_gram31 box11132_5_gram32
private theorem box11132_5_gram30_checked : box11132_5_gram30.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box11132_5_gram30_run box11132_5_gram30_left_eq box11132_5_gram30_right_eq box11132_5_gram31_checked box11132_5_gram32_checked

private def box11132_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram29_right.bind (run row11132Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11132_5_gram33_run0 : Option (Grid 12) := box11132_5_gram33_run0Rows.map Grid.ofRows
private theorem box11132_5_gram33_run0_eq : (box11132_5_gram29_right.bind (run row11132Orientation.signs 1 0x7043)) = box11132_5_gram33_run0 := by decide +kernel

private theorem box11132_5_gram33_run : box11132_5_gram29_right.bind (run row11132Orientation.signs 1 0x7043) = box11132_5_gram33_run0 :=
  box11132_5_gram33_run0_eq

def box11132_5_gram33 : Tree 12 := .close 1 0x7043
private theorem box11132_5_gram33_checked : box11132_5_gram33.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box11132_5_gram33_run (by decide +kernel)

def box11132_5_gram29 : Tree 12 := .split 1 0x8743 3 4 (91910391881484) box11132_5_gram30 box11132_5_gram33
private theorem box11132_5_gram29_checked : box11132_5_gram29.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11132_5_gram29_run box11132_5_gram29_left_eq box11132_5_gram29_right_eq box11132_5_gram30_checked box11132_5_gram33_checked

def box11132_5_gram1 : Tree 12 := .split 0 0x0 3 4 (71959989098365) box11132_5_gram2 box11132_5_gram29
private theorem box11132_5_gram1_checked : box11132_5_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_5_gram1_run box11132_5_gram1_left_eq box11132_5_gram1_right_eq box11132_5_gram2_checked box11132_5_gram29_checked

private def box11132_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4))).map Grid.toRows)
private def box11132_5_gram34_run0 : Option (Grid 12) := box11132_5_gram34_run0Rows.map Grid.ofRows
private theorem box11132_5_gram34_run0_eq : (box11132_5_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4)) = box11132_5_gram34_run0 := by decide +kernel

private theorem box11132_5_gram34_run : box11132_5_gram0_right.bind (run row11132Orientation.signs 2 0x547672a4) = box11132_5_gram34_run0 :=
  box11132_5_gram34_run0_eq

private def box11132_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram34_run0 0 0 3 4 (78129442358866) false).map Grid.toRows)
private def box11132_5_gram34_left : Option (Grid 12) := box11132_5_gram34_leftRows.map Grid.ofRows
private theorem box11132_5_gram34_left_eq : splitChild? row11132Orientation.signs box11132_5_gram34_run0 0 0 3 4 (78129442358866) false = box11132_5_gram34_left := by decide +kernel

private def box11132_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram34_run0 0 0 3 4 (78129442358866) true).map Grid.toRows)
private def box11132_5_gram34_right : Option (Grid 12) := box11132_5_gram34_rightRows.map Grid.ofRows
private theorem box11132_5_gram34_right_eq : splitChild? row11132Orientation.signs box11132_5_gram34_run0 0 0 3 4 (78129442358866) true = box11132_5_gram34_right := by decide +kernel

private theorem box11132_5_gram35_run : box11132_5_gram34_left.bind (run row11132Orientation.signs 0 0x0) = box11132_5_gram34_left :=
  run_from_zero row11132Orientation.signs 0 box11132_5_gram34_left

private def box11132_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram34_left 0 0 4 7 (-84877869871879) false).map Grid.toRows)
private def box11132_5_gram35_left : Option (Grid 12) := box11132_5_gram35_leftRows.map Grid.ofRows
private theorem box11132_5_gram35_left_eq : splitChild? row11132Orientation.signs box11132_5_gram34_left 0 0 4 7 (-84877869871879) false = box11132_5_gram35_left := by decide +kernel

private def box11132_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram34_left 0 0 4 7 (-84877869871879) true).map Grid.toRows)
private def box11132_5_gram35_right : Option (Grid 12) := box11132_5_gram35_rightRows.map Grid.ofRows
private theorem box11132_5_gram35_right_eq : splitChild? row11132Orientation.signs box11132_5_gram34_left 0 0 4 7 (-84877869871879) true = box11132_5_gram35_right := by decide +kernel

private def box11132_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram35_left.bind (run row11132Orientation.signs 4 0x82a5a674a2747264))).map Grid.toRows)
private def box11132_5_gram36_run0 : Option (Grid 12) := box11132_5_gram36_run0Rows.map Grid.ofRows
private theorem box11132_5_gram36_run0_eq : (box11132_5_gram35_left.bind (run row11132Orientation.signs 4 0x82a5a674a2747264)) = box11132_5_gram36_run0 := by decide +kernel

private theorem box11132_5_gram36_run : box11132_5_gram35_left.bind (run row11132Orientation.signs 4 0x82a5a674a2747264) = box11132_5_gram36_run0 :=
  box11132_5_gram36_run0_eq

private def box11132_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram36_run0 0 0 3 4 (48556498298276) false).map Grid.toRows)
private def box11132_5_gram36_left : Option (Grid 12) := box11132_5_gram36_leftRows.map Grid.ofRows
private theorem box11132_5_gram36_left_eq : splitChild? row11132Orientation.signs box11132_5_gram36_run0 0 0 3 4 (48556498298276) false = box11132_5_gram36_left := by decide +kernel

private def box11132_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram36_run0 0 0 3 4 (48556498298276) true).map Grid.toRows)
private def box11132_5_gram36_right : Option (Grid 12) := box11132_5_gram36_rightRows.map Grid.ofRows
private theorem box11132_5_gram36_right_eq : splitChild? row11132Orientation.signs box11132_5_gram36_run0 0 0 3 4 (48556498298276) true = box11132_5_gram36_right := by decide +kernel

private def box11132_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram36_left.bind (run row11132Orientation.signs 32 0xa8738743a3828472a34287327261218082103210217682b585748073724354a287427261218021303210a276217682b585748274b254724370433240214054877284708481738743814380434031))).map Grid.toRows)
private def box11132_5_gram37_run0 : Option (Grid 12) := box11132_5_gram37_run0Rows.map Grid.ofRows
private theorem box11132_5_gram37_run0_eq : (box11132_5_gram36_left.bind (run row11132Orientation.signs 32 0xa8738743a3828472a34287327261218082103210217682b585748073724354a287427261218021303210a276217682b585748274b254724370433240214054877284708481738743814380434031)) = box11132_5_gram37_run0 := by decide +kernel

private def box11132_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram37_run0.bind (run row11132Orientation.signs 7 0xa8738743a3828472a34287327261))).map Grid.toRows)
private def box11132_5_gram37_run32 : Option (Grid 12) := box11132_5_gram37_run32Rows.map Grid.ofRows
private theorem box11132_5_gram37_run32_eq : (box11132_5_gram37_run0.bind (run row11132Orientation.signs 7 0xa8738743a3828472a34287327261)) = box11132_5_gram37_run32 := by decide +kernel

private theorem box11132_5_gram37_run : box11132_5_gram36_left.bind (run row11132Orientation.signs 39 0xa8738743a3828472a34287327261218082103210217682b585748073724354a287427261218021303210a276217682b585748274b254724370433240214054877284708481738743814380434031) = box11132_5_gram37_run32 :=
  run_from_eq row11132Orientation.signs 32 7 0xa8738743a3828472a34287327261218082103210217682b585748073724354a287427261218021303210a276217682b585748274b254724370433240214054877284708481738743814380434031 box11132_5_gram37_run0_eq (box11132_5_gram37_run32_eq)

def box11132_5_gram37 : Tree 12 := .close 39 0xa8738743a3828472a34287327261218082103210217682b585748073724354a287427261218021303210a276217682b585748274b254724370433240214054877284708481738743814380434031
private theorem box11132_5_gram37_checked : box11132_5_gram37.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box11132_5_gram37_run (by decide +kernel)

private def box11132_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram36_right.bind (run row11132Orientation.signs 3 0x708487404031))).map Grid.toRows)
private def box11132_5_gram38_run0 : Option (Grid 12) := box11132_5_gram38_run0Rows.map Grid.ofRows
private theorem box11132_5_gram38_run0_eq : (box11132_5_gram36_right.bind (run row11132Orientation.signs 3 0x708487404031)) = box11132_5_gram38_run0 := by decide +kernel

private theorem box11132_5_gram38_run : box11132_5_gram36_right.bind (run row11132Orientation.signs 3 0x708487404031) = box11132_5_gram38_run0 :=
  box11132_5_gram38_run0_eq

private def box11132_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram38_run0 0 0 4 7 (-105065641323251) false).map Grid.toRows)
private def box11132_5_gram38_left : Option (Grid 12) := box11132_5_gram38_leftRows.map Grid.ofRows
private theorem box11132_5_gram38_left_eq : splitChild? row11132Orientation.signs box11132_5_gram38_run0 0 0 4 7 (-105065641323251) false = box11132_5_gram38_left := by decide +kernel

private def box11132_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram38_run0 0 0 4 7 (-105065641323251) true).map Grid.toRows)
private def box11132_5_gram38_right : Option (Grid 12) := box11132_5_gram38_rightRows.map Grid.ofRows
private theorem box11132_5_gram38_right_eq : splitChild? row11132Orientation.signs box11132_5_gram38_run0 0 0 4 7 (-105065641323251) true = box11132_5_gram38_right := by decide +kernel

private def box11132_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram38_left.bind (run row11132Orientation.signs 13 0x84b9b482824082a5b254804384b998a7a964a296a974a6749764))).map Grid.toRows)
private def box11132_5_gram39_run0 : Option (Grid 12) := box11132_5_gram39_run0Rows.map Grid.ofRows
private theorem box11132_5_gram39_run0_eq : (box11132_5_gram38_left.bind (run row11132Orientation.signs 13 0x84b9b482824082a5b254804384b998a7a964a296a974a6749764)) = box11132_5_gram39_run0 := by decide +kernel

private theorem box11132_5_gram39_run : box11132_5_gram38_left.bind (run row11132Orientation.signs 13 0x84b9b482824082a5b254804384b998a7a964a296a974a6749764) = box11132_5_gram39_run0 :=
  box11132_5_gram39_run0_eq

def box11132_5_gram39 : Tree 12 := .close 13 0x84b9b482824082a5b254804384b998a7a964a296a974a6749764
private theorem box11132_5_gram39_checked : box11132_5_gram39.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box11132_5_gram39_run (by decide +kernel)

private def box11132_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram38_right.bind (run row11132Orientation.signs 2 0x30747043))).map Grid.toRows)
private def box11132_5_gram40_run0 : Option (Grid 12) := box11132_5_gram40_run0Rows.map Grid.ofRows
private theorem box11132_5_gram40_run0_eq : (box11132_5_gram38_right.bind (run row11132Orientation.signs 2 0x30747043)) = box11132_5_gram40_run0 := by decide +kernel

private theorem box11132_5_gram40_run : box11132_5_gram38_right.bind (run row11132Orientation.signs 2 0x30747043) = box11132_5_gram40_run0 :=
  box11132_5_gram40_run0_eq

def box11132_5_gram40 : Tree 12 := .close 2 0x30747043
private theorem box11132_5_gram40_checked : box11132_5_gram40.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box11132_5_gram40_run (by decide +kernel)

def box11132_5_gram38 : Tree 12 := .split 3 0x708487404031 4 7 (-105065641323251) box11132_5_gram39 box11132_5_gram40
private theorem box11132_5_gram38_checked : box11132_5_gram38.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram36_right = true :=
  Tree.checkToFrom_split_eq box11132_5_gram38_run box11132_5_gram38_left_eq box11132_5_gram38_right_eq box11132_5_gram39_checked box11132_5_gram40_checked

def box11132_5_gram36 : Tree 12 := .split 4 0x82a5a674a2747264 3 4 (48556498298276) box11132_5_gram37 box11132_5_gram38
private theorem box11132_5_gram36_checked : box11132_5_gram36.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box11132_5_gram36_run box11132_5_gram36_left_eq box11132_5_gram36_right_eq box11132_5_gram37_checked box11132_5_gram38_checked

private def box11132_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram35_right.bind (run row11132Orientation.signs 10 0x421040872196427687a472a47084927491748743))).map Grid.toRows)
private def box11132_5_gram41_run0 : Option (Grid 12) := box11132_5_gram41_run0Rows.map Grid.ofRows
private theorem box11132_5_gram41_run0_eq : (box11132_5_gram35_right.bind (run row11132Orientation.signs 10 0x421040872196427687a472a47084927491748743)) = box11132_5_gram41_run0 := by decide +kernel

private theorem box11132_5_gram41_run : box11132_5_gram35_right.bind (run row11132Orientation.signs 10 0x421040872196427687a472a47084927491748743) = box11132_5_gram41_run0 :=
  box11132_5_gram41_run0_eq

def box11132_5_gram41 : Tree 12 := .close 10 0x421040872196427687a472a47084927491748743
private theorem box11132_5_gram41_checked : box11132_5_gram41.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box11132_5_gram41_run (by decide +kernel)

def box11132_5_gram35 : Tree 12 := .split 0 0x0 4 7 (-84877869871879) box11132_5_gram36 box11132_5_gram41
private theorem box11132_5_gram35_checked : box11132_5_gram35.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box11132_5_gram35_run box11132_5_gram35_left_eq box11132_5_gram35_right_eq box11132_5_gram36_checked box11132_5_gram41_checked

private def box11132_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram34_right.bind (run row11132Orientation.signs 20 0x32404310708472647481423140312130431040318740324043108143403143104031431084314031))).map Grid.toRows)
private def box11132_5_gram42_run0 : Option (Grid 12) := box11132_5_gram42_run0Rows.map Grid.ofRows
private theorem box11132_5_gram42_run0_eq : (box11132_5_gram34_right.bind (run row11132Orientation.signs 20 0x32404310708472647481423140312130431040318740324043108143403143104031431084314031)) = box11132_5_gram42_run0 := by decide +kernel

private theorem box11132_5_gram42_run : box11132_5_gram34_right.bind (run row11132Orientation.signs 20 0x32404310708472647481423140312130431040318740324043108143403143104031431084314031) = box11132_5_gram42_run0 :=
  box11132_5_gram42_run0_eq

private def box11132_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram42_run0 0 0 4 7 (-90393206536876) false).map Grid.toRows)
private def box11132_5_gram42_left : Option (Grid 12) := box11132_5_gram42_leftRows.map Grid.ofRows
private theorem box11132_5_gram42_left_eq : splitChild? row11132Orientation.signs box11132_5_gram42_run0 0 0 4 7 (-90393206536876) false = box11132_5_gram42_left := by decide +kernel

private def box11132_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram42_run0 0 0 4 7 (-90393206536876) true).map Grid.toRows)
private def box11132_5_gram42_right : Option (Grid 12) := box11132_5_gram42_rightRows.map Grid.ofRows
private theorem box11132_5_gram42_right_eq : splitChild? row11132Orientation.signs box11132_5_gram42_run0 0 0 4 7 (-90393206536876) true = box11132_5_gram42_right := by decide +kernel

private def box11132_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram42_left.bind (run row11132Orientation.signs 14 0x42312130a964b2548143804340313240431054a7a674423140312130))).map Grid.toRows)
private def box11132_5_gram43_run0 : Option (Grid 12) := box11132_5_gram43_run0Rows.map Grid.ofRows
private theorem box11132_5_gram43_run0_eq : (box11132_5_gram42_left.bind (run row11132Orientation.signs 14 0x42312130a964b2548143804340313240431054a7a674423140312130)) = box11132_5_gram43_run0 := by decide +kernel

private theorem box11132_5_gram43_run : box11132_5_gram42_left.bind (run row11132Orientation.signs 14 0x42312130a964b2548143804340313240431054a7a674423140312130) = box11132_5_gram43_run0 :=
  box11132_5_gram43_run0_eq

private def box11132_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram43_run0 0 0 4 7 (-107823309655750) false).map Grid.toRows)
private def box11132_5_gram43_left : Option (Grid 12) := box11132_5_gram43_leftRows.map Grid.ofRows
private theorem box11132_5_gram43_left_eq : splitChild? row11132Orientation.signs box11132_5_gram43_run0 0 0 4 7 (-107823309655750) false = box11132_5_gram43_left := by decide +kernel

private def box11132_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_5_gram43_run0 0 0 4 7 (-107823309655750) true).map Grid.toRows)
private def box11132_5_gram43_right : Option (Grid 12) := box11132_5_gram43_rightRows.map Grid.ofRows
private theorem box11132_5_gram43_right_eq : splitChild? row11132Orientation.signs box11132_5_gram43_run0 0 0 4 7 (-107823309655750) true = box11132_5_gram43_right := by decide +kernel

private def box11132_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram43_left.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a974a27497648743))).map Grid.toRows)
private def box11132_5_gram44_run0 : Option (Grid 12) := box11132_5_gram44_run0Rows.map Grid.ofRows
private theorem box11132_5_gram44_run0_eq : (box11132_5_gram43_left.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a974a27497648743)) = box11132_5_gram44_run0 := by decide +kernel

private theorem box11132_5_gram44_run : box11132_5_gram43_left.bind (run row11132Orientation.signs 10 0x84b9b482824084b998a782a5a974a27497648743) = box11132_5_gram44_run0 :=
  box11132_5_gram44_run0_eq

def box11132_5_gram44 : Tree 12 := .close 10 0x84b9b482824084b998a782a5a974a27497648743
private theorem box11132_5_gram44_checked : box11132_5_gram44.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box11132_5_gram44_run (by decide +kernel)

private def box11132_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram43_right.bind (run row11132Orientation.signs 22 0x81b9b194b184918481749864b48284718740824084b9b49898a786a782a57084a674a2749174976472648740))).map Grid.toRows)
private def box11132_5_gram45_run0 : Option (Grid 12) := box11132_5_gram45_run0Rows.map Grid.ofRows
private theorem box11132_5_gram45_run0_eq : (box11132_5_gram43_right.bind (run row11132Orientation.signs 22 0x81b9b194b184918481749864b48284718740824084b9b49898a786a782a57084a674a2749174976472648740)) = box11132_5_gram45_run0 := by decide +kernel

private theorem box11132_5_gram45_run : box11132_5_gram43_right.bind (run row11132Orientation.signs 22 0x81b9b194b184918481749864b48284718740824084b9b49898a786a782a57084a674a2749174976472648740) = box11132_5_gram45_run0 :=
  box11132_5_gram45_run0_eq

def box11132_5_gram45 : Tree 12 := .close 22 0x81b9b194b184918481749864b48284718740824084b9b49898a786a782a57084a674a2749174976472648740
private theorem box11132_5_gram45_checked : box11132_5_gram45.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box11132_5_gram45_run (by decide +kernel)

def box11132_5_gram43 : Tree 12 := .split 14 0x42312130a964b2548143804340313240431054a7a674423140312130 4 7 (-107823309655750) box11132_5_gram44 box11132_5_gram45
private theorem box11132_5_gram43_checked : box11132_5_gram43.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram42_left = true :=
  Tree.checkToFrom_split_eq box11132_5_gram43_run box11132_5_gram43_left_eq box11132_5_gram43_right_eq box11132_5_gram44_checked box11132_5_gram45_checked

private def box11132_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_5_gram42_right.bind (run row11132Orientation.signs 5 0x74624271724172402130))).map Grid.toRows)
private def box11132_5_gram46_run0 : Option (Grid 12) := box11132_5_gram46_run0Rows.map Grid.ofRows
private theorem box11132_5_gram46_run0_eq : (box11132_5_gram42_right.bind (run row11132Orientation.signs 5 0x74624271724172402130)) = box11132_5_gram46_run0 := by decide +kernel

private theorem box11132_5_gram46_run : box11132_5_gram42_right.bind (run row11132Orientation.signs 5 0x74624271724172402130) = box11132_5_gram46_run0 :=
  box11132_5_gram46_run0_eq

def box11132_5_gram46 : Tree 12 := .close 5 0x74624271724172402130
private theorem box11132_5_gram46_checked : box11132_5_gram46.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box11132_5_gram46_run (by decide +kernel)

def box11132_5_gram42 : Tree 12 := .split 20 0x32404310708472647481423140312130431040318740324043108143403143104031431084314031 4 7 (-90393206536876) box11132_5_gram43 box11132_5_gram46
private theorem box11132_5_gram42_checked : box11132_5_gram42.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box11132_5_gram42_run box11132_5_gram42_left_eq box11132_5_gram42_right_eq box11132_5_gram43_checked box11132_5_gram46_checked

def box11132_5_gram34 : Tree 12 := .split 2 0x547672a4 3 4 (78129442358866) box11132_5_gram35 box11132_5_gram42
private theorem box11132_5_gram34_checked : box11132_5_gram34.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11132_5_gram34_run box11132_5_gram34_left_eq box11132_5_gram34_right_eq box11132_5_gram35_checked box11132_5_gram42_checked

def box11132_5_gram0 : Tree 12 := .split 3 0x82a4b3843210 4 7 (-125253412774623) box11132_5_gram1 box11132_5_gram34
private theorem box11132_5_gram0_checked : box11132_5_gram0.checkToFrom row11132Orientation.signs (fun _ => false) box11132_5_start = true :=
  Tree.checkToFrom_split_eq box11132_5_gram0_run box11132_5_gram0_left_eq box11132_5_gram0_right_eq box11132_5_gram1_checked box11132_5_gram34_checked

def box11132_5 : CoherenceTree 12 := .box box11132_5_gram0

theorem box11132_5_checked : box11132_5.withAngles row11132Pattern row11132Orientation.signs row11132Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11132Pattern) (s := row11132Orientation.signs) (cuts := row11132Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11132_5_gram0)
    box11132_5_start_eq box11132_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
