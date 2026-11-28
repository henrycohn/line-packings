module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26369 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26369_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26369Pattern row26369Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box26369_10_start : Option (Grid 12) := box26369_10_startRows.map Grid.ofRows
private theorem box26369_10_start_eq : (some (angleStart row26369Pattern row26369Cuts (207482242207841, 207851678114774))) = box26369_10_start := by decide +kernel

private def box26369_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_start.bind (run row26369Orientation.signs 6 0x549391539043a8b242312160))).map Grid.toRows)
private def box26369_10_gram0_run0 : Option (Grid 12) := box26369_10_gram0_run0Rows.map Grid.ofRows
private theorem box26369_10_gram0_run0_eq : (box26369_10_start.bind (run row26369Orientation.signs 6 0x549391539043a8b242312160)) = box26369_10_gram0_run0 := by decide +kernel

private theorem box26369_10_gram0_run : box26369_10_start.bind (run row26369Orientation.signs 6 0x549391539043a8b242312160) = box26369_10_gram0_run0 :=
  box26369_10_gram0_run0_eq

private def box26369_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram0_run0 0 0 0 7 (116128698489512) false).map Grid.toRows)
private def box26369_10_gram0_left : Option (Grid 12) := box26369_10_gram0_leftRows.map Grid.ofRows
private theorem box26369_10_gram0_left_eq : splitChild? row26369Orientation.signs box26369_10_gram0_run0 0 0 0 7 (116128698489512) false = box26369_10_gram0_left := by decide +kernel

private def box26369_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram0_run0 0 0 0 7 (116128698489512) true).map Grid.toRows)
private def box26369_10_gram0_right : Option (Grid 12) := box26369_10_gram0_rightRows.map Grid.ofRows
private theorem box26369_10_gram0_right_eq : splitChild? row26369Orientation.signs box26369_10_gram0_run0 0 0 0 7 (116128698489512) true = box26369_10_gram0_right := by decide +kernel

private def box26369_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram0_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_10_gram1_run0 : Option (Grid 12) := box26369_10_gram1_run0Rows.map Grid.ofRows
private theorem box26369_10_gram1_run0_eq : (box26369_10_gram0_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_10_gram1_run0 := by decide +kernel

private theorem box26369_10_gram1_run : box26369_10_gram0_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_10_gram1_run0 :=
  box26369_10_gram1_run0_eq

private def box26369_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram1_run0 0 0 4 7 (-116128698489512) false).map Grid.toRows)
private def box26369_10_gram1_left : Option (Grid 12) := box26369_10_gram1_leftRows.map Grid.ofRows
private theorem box26369_10_gram1_left_eq : splitChild? row26369Orientation.signs box26369_10_gram1_run0 0 0 4 7 (-116128698489512) false = box26369_10_gram1_left := by decide +kernel

private def box26369_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram1_run0 0 0 4 7 (-116128698489512) true).map Grid.toRows)
private def box26369_10_gram1_right : Option (Grid 12) := box26369_10_gram1_rightRows.map Grid.ofRows
private theorem box26369_10_gram1_right_eq : splitChild? row26369Orientation.signs box26369_10_gram1_run0 0 0 4 7 (-116128698489512) true = box26369_10_gram1_right := by decide +kernel

private def box26369_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram1_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_10_gram2_run0 : Option (Grid 12) := box26369_10_gram2_run0Rows.map Grid.ofRows
private theorem box26369_10_gram2_run0_eq : (box26369_10_gram1_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_10_gram2_run0 := by decide +kernel

private theorem box26369_10_gram2_run : box26369_10_gram1_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_10_gram2_run0 :=
  box26369_10_gram2_run0_eq

private def box26369_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram2_run0 0 0 0 7 (70267208676881) false).map Grid.toRows)
private def box26369_10_gram2_left : Option (Grid 12) := box26369_10_gram2_leftRows.map Grid.ofRows
private theorem box26369_10_gram2_left_eq : splitChild? row26369Orientation.signs box26369_10_gram2_run0 0 0 0 7 (70267208676881) false = box26369_10_gram2_left := by decide +kernel

private def box26369_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram2_run0 0 0 0 7 (70267208676881) true).map Grid.toRows)
private def box26369_10_gram2_right : Option (Grid 12) := box26369_10_gram2_rightRows.map Grid.ofRows
private theorem box26369_10_gram2_right_eq : splitChild? row26369Orientation.signs box26369_10_gram2_run0 0 0 0 7 (70267208676881) true = box26369_10_gram2_right := by decide +kernel

private def box26369_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram2_left.bind (run row26369Orientation.signs 6 0x71a5a195a975759373407130))).map Grid.toRows)
private def box26369_10_gram3_run0 : Option (Grid 12) := box26369_10_gram3_run0Rows.map Grid.ofRows
private theorem box26369_10_gram3_run0_eq : (box26369_10_gram2_left.bind (run row26369Orientation.signs 6 0x71a5a195a975759373407130)) = box26369_10_gram3_run0 := by decide +kernel

private theorem box26369_10_gram3_run : box26369_10_gram2_left.bind (run row26369Orientation.signs 6 0x71a5a195a975759373407130) = box26369_10_gram3_run0 :=
  box26369_10_gram3_run0_eq

def box26369_10_gram3 : Tree 12 := .close 6 0x71a5a195a975759373407130
private theorem box26369_10_gram3_checked : box26369_10_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram3_run (by decide +kernel)

private def box26369_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram2_right.bind (run row26369Orientation.signs 2 0x71309072))).map Grid.toRows)
private def box26369_10_gram4_run0 : Option (Grid 12) := box26369_10_gram4_run0Rows.map Grid.ofRows
private theorem box26369_10_gram4_run0_eq : (box26369_10_gram2_right.bind (run row26369Orientation.signs 2 0x71309072)) = box26369_10_gram4_run0 := by decide +kernel

private theorem box26369_10_gram4_run : box26369_10_gram2_right.bind (run row26369Orientation.signs 2 0x71309072) = box26369_10_gram4_run0 :=
  box26369_10_gram4_run0_eq

private def box26369_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram4_run0 0 0 4 7 (-158224522212429) false).map Grid.toRows)
private def box26369_10_gram4_left : Option (Grid 12) := box26369_10_gram4_leftRows.map Grid.ofRows
private theorem box26369_10_gram4_left_eq : splitChild? row26369Orientation.signs box26369_10_gram4_run0 0 0 4 7 (-158224522212429) false = box26369_10_gram4_left := by decide +kernel

private def box26369_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram4_run0 0 0 4 7 (-158224522212429) true).map Grid.toRows)
private def box26369_10_gram4_right : Option (Grid 12) := box26369_10_gram4_rightRows.map Grid.ofRows
private theorem box26369_10_gram4_right_eq : splitChild? row26369Orientation.signs box26369_10_gram4_run0 0 0 4 7 (-158224522212429) true = box26369_10_gram4_right := by decide +kernel

private def box26369_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340))).map Grid.toRows)
private def box26369_10_gram5_run0 : Option (Grid 12) := box26369_10_gram5_run0Rows.map Grid.ofRows
private theorem box26369_10_gram5_run0_eq : (box26369_10_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340)) = box26369_10_gram5_run0 := by decide +kernel

private theorem box26369_10_gram5_run : box26369_10_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340) = box26369_10_gram5_run0 :=
  box26369_10_gram5_run0_eq

def box26369_10_gram5 : Tree 12 := .close 5 0x71959184759384737340
private theorem box26369_10_gram5_checked : box26369_10_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram5_run (by decide +kernel)

private def box26369_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram4_right.bind (run row26369Orientation.signs 9 0x907470939072734092407094927490744270))).map Grid.toRows)
private def box26369_10_gram6_run0 : Option (Grid 12) := box26369_10_gram6_run0Rows.map Grid.ofRows
private theorem box26369_10_gram6_run0_eq : (box26369_10_gram4_right.bind (run row26369Orientation.signs 9 0x907470939072734092407094927490744270)) = box26369_10_gram6_run0 := by decide +kernel

private theorem box26369_10_gram6_run : box26369_10_gram4_right.bind (run row26369Orientation.signs 9 0x907470939072734092407094927490744270) = box26369_10_gram6_run0 :=
  box26369_10_gram6_run0_eq

def box26369_10_gram6 : Tree 12 := .close 9 0x907470939072734092407094927490744270
private theorem box26369_10_gram6_checked : box26369_10_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box26369_10_gram6_run (by decide +kernel)

def box26369_10_gram4 : Tree 12 := .split 2 0x71309072 4 7 (-158224522212429) box26369_10_gram5 box26369_10_gram6
private theorem box26369_10_gram4_checked : box26369_10_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram4_run box26369_10_gram4_left_eq box26369_10_gram4_right_eq box26369_10_gram5_checked box26369_10_gram6_checked

def box26369_10_gram2 : Tree 12 := .split 1 0x7340 0 7 (70267208676881) box26369_10_gram3 box26369_10_gram4
private theorem box26369_10_gram2_checked : box26369_10_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_10_gram2_run box26369_10_gram2_left_eq box26369_10_gram2_right_eq box26369_10_gram3_checked box26369_10_gram4_checked

private theorem box26369_10_gram7_run : box26369_10_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_10_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_10_gram1_right

private def box26369_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram1_right 0 0 0 7 (70267208676881) false).map Grid.toRows)
private def box26369_10_gram7_left : Option (Grid 12) := box26369_10_gram7_leftRows.map Grid.ofRows
private theorem box26369_10_gram7_left_eq : splitChild? row26369Orientation.signs box26369_10_gram1_right 0 0 0 7 (70267208676881) false = box26369_10_gram7_left := by decide +kernel

private def box26369_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram1_right 0 0 0 7 (70267208676881) true).map Grid.toRows)
private def box26369_10_gram7_right : Option (Grid 12) := box26369_10_gram7_rightRows.map Grid.ofRows
private theorem box26369_10_gram7_right_eq : splitChild? row26369Orientation.signs box26369_10_gram1_right 0 0 0 7 (70267208676881) true = box26369_10_gram7_right := by decide +kernel

private def box26369_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram7_left.bind (run row26369Orientation.signs 11 0x82714231713021307320321021303210213090723270))).map Grid.toRows)
private def box26369_10_gram8_run0 : Option (Grid 12) := box26369_10_gram8_run0Rows.map Grid.ofRows
private theorem box26369_10_gram8_run0_eq : (box26369_10_gram7_left.bind (run row26369Orientation.signs 11 0x82714231713021307320321021303210213090723270)) = box26369_10_gram8_run0 := by decide +kernel

private theorem box26369_10_gram8_run : box26369_10_gram7_left.bind (run row26369Orientation.signs 11 0x82714231713021307320321021303210213090723270) = box26369_10_gram8_run0 :=
  box26369_10_gram8_run0_eq

private def box26369_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram8_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box26369_10_gram8_left : Option (Grid 12) := box26369_10_gram8_leftRows.map Grid.ofRows
private theorem box26369_10_gram8_left_eq : splitChild? row26369Orientation.signs box26369_10_gram8_run0 0 0 4 7 (-70267208676881) false = box26369_10_gram8_left := by decide +kernel

private def box26369_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram8_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box26369_10_gram8_right : Option (Grid 12) := box26369_10_gram8_rightRows.map Grid.ofRows
private theorem box26369_10_gram8_right_eq : splitChild? row26369Orientation.signs box26369_10_gram8_run0 0 0 4 7 (-70267208676881) true = box26369_10_gram8_right := by decide +kernel

private def box26369_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram8_left.bind (run row26369Orientation.signs 10 0x9072928182717041914071407410719492749074))).map Grid.toRows)
private def box26369_10_gram9_run0 : Option (Grid 12) := box26369_10_gram9_run0Rows.map Grid.ofRows
private theorem box26369_10_gram9_run0_eq : (box26369_10_gram8_left.bind (run row26369Orientation.signs 10 0x9072928182717041914071407410719492749074)) = box26369_10_gram9_run0 := by decide +kernel

private theorem box26369_10_gram9_run : box26369_10_gram8_left.bind (run row26369Orientation.signs 10 0x9072928182717041914071407410719492749074) = box26369_10_gram9_run0 :=
  box26369_10_gram9_run0_eq

def box26369_10_gram9 : Tree 12 := .close 10 0x9072928182717041914071407410719492749074
private theorem box26369_10_gram9_checked : box26369_10_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram9_run (by decide +kernel)

private def box26369_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram8_right.bind (run row26369Orientation.signs 21 0x729392739372924142703270734021307320321091747062764242316021213092838273427032707340))).map Grid.toRows)
private def box26369_10_gram10_run0 : Option (Grid 12) := box26369_10_gram10_run0Rows.map Grid.ofRows
private theorem box26369_10_gram10_run0_eq : (box26369_10_gram8_right.bind (run row26369Orientation.signs 21 0x729392739372924142703270734021307320321091747062764242316021213092838273427032707340)) = box26369_10_gram10_run0 := by decide +kernel

private theorem box26369_10_gram10_run : box26369_10_gram8_right.bind (run row26369Orientation.signs 21 0x729392739372924142703270734021307320321091747062764242316021213092838273427032707340) = box26369_10_gram10_run0 :=
  box26369_10_gram10_run0_eq

def box26369_10_gram10 : Tree 12 := .close 21 0x729392739372924142703270734021307320321091747062764242316021213092838273427032707340
private theorem box26369_10_gram10_checked : box26369_10_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box26369_10_gram10_run (by decide +kernel)

def box26369_10_gram8 : Tree 12 := .split 11 0x82714231713021307320321021303210213090723270 4 7 (-70267208676881) box26369_10_gram9 box26369_10_gram10
private theorem box26369_10_gram8_checked : box26369_10_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box26369_10_gram8_run box26369_10_gram8_left_eq box26369_10_gram8_right_eq box26369_10_gram9_checked box26369_10_gram10_checked

private def box26369_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram7_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_10_gram11_run0 : Option (Grid 12) := box26369_10_gram11_run0Rows.map Grid.ofRows
private theorem box26369_10_gram11_run0_eq : (box26369_10_gram7_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_10_gram11_run0 := by decide +kernel

private theorem box26369_10_gram11_run : box26369_10_gram7_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_10_gram11_run0 :=
  box26369_10_gram11_run0_eq

private def box26369_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram11_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box26369_10_gram11_left : Option (Grid 12) := box26369_10_gram11_leftRows.map Grid.ofRows
private theorem box26369_10_gram11_left_eq : splitChild? row26369Orientation.signs box26369_10_gram11_run0 0 0 4 7 (-70267208676881) false = box26369_10_gram11_left := by decide +kernel

private def box26369_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram11_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box26369_10_gram11_right : Option (Grid 12) := box26369_10_gram11_rightRows.map Grid.ofRows
private theorem box26369_10_gram11_right_eq : splitChild? row26369Orientation.signs box26369_10_gram11_run0 0 0 4 7 (-70267208676881) true = box26369_10_gram11_right := by decide +kernel

private theorem box26369_10_gram12_run : box26369_10_gram11_left.bind (run row26369Orientation.signs 0 0x0) = box26369_10_gram11_left :=
  run_from_zero row26369Orientation.signs 0 box26369_10_gram11_left

private def box26369_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram11_left 0 0 0 7 (93197953583196) false).map Grid.toRows)
private def box26369_10_gram12_left : Option (Grid 12) := box26369_10_gram12_leftRows.map Grid.ofRows
private theorem box26369_10_gram12_left_eq : splitChild? row26369Orientation.signs box26369_10_gram11_left 0 0 0 7 (93197953583196) false = box26369_10_gram12_left := by decide +kernel

private def box26369_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram11_left 0 0 0 7 (93197953583196) true).map Grid.toRows)
private def box26369_10_gram12_right : Option (Grid 12) := box26369_10_gram12_rightRows.map Grid.ofRows
private theorem box26369_10_gram12_right_eq : splitChild? row26369Orientation.signs box26369_10_gram11_left 0 0 0 7 (93197953583196) true = box26369_10_gram12_right := by decide +kernel

private def box26369_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram12_left.bind (run row26369Orientation.signs 11 0x90729281827191402130927490744270327073407140))).map Grid.toRows)
private def box26369_10_gram13_run0 : Option (Grid 12) := box26369_10_gram13_run0Rows.map Grid.ofRows
private theorem box26369_10_gram13_run0_eq : (box26369_10_gram12_left.bind (run row26369Orientation.signs 11 0x90729281827191402130927490744270327073407140)) = box26369_10_gram13_run0 := by decide +kernel

private theorem box26369_10_gram13_run : box26369_10_gram12_left.bind (run row26369Orientation.signs 11 0x90729281827191402130927490744270327073407140) = box26369_10_gram13_run0 :=
  box26369_10_gram13_run0_eq

def box26369_10_gram13 : Tree 12 := .close 11 0x90729281827191402130927490744270327073407140
private theorem box26369_10_gram13_checked : box26369_10_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram13_run (by decide +kernel)

private def box26369_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram12_right.bind (run row26369Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26369_10_gram14_run0 : Option (Grid 12) := box26369_10_gram14_run0Rows.map Grid.ofRows
private theorem box26369_10_gram14_run0_eq : (box26369_10_gram12_right.bind (run row26369Orientation.signs 1 0x9072)) = box26369_10_gram14_run0 := by decide +kernel

private theorem box26369_10_gram14_run : box26369_10_gram12_right.bind (run row26369Orientation.signs 1 0x9072) = box26369_10_gram14_run0 :=
  box26369_10_gram14_run0_eq

private def box26369_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram14_run0 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box26369_10_gram14_left : Option (Grid 12) := box26369_10_gram14_leftRows.map Grid.ofRows
private theorem box26369_10_gram14_left_eq : splitChild? row26369Orientation.signs box26369_10_gram14_run0 0 0 4 7 (-93197953583197) false = box26369_10_gram14_left := by decide +kernel

private def box26369_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram14_run0 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box26369_10_gram14_right : Option (Grid 12) := box26369_10_gram14_rightRows.map Grid.ofRows
private theorem box26369_10_gram14_right_eq : splitChild? row26369Orientation.signs box26369_10_gram14_run0 0 0 4 7 (-93197953583197) true = box26369_10_gram14_right := by decide +kernel

private def box26369_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram14_left.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_10_gram15_run0 : Option (Grid 12) := box26369_10_gram15_run0Rows.map Grid.ofRows
private theorem box26369_10_gram15_run0_eq : (box26369_10_gram14_left.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_10_gram15_run0 := by decide +kernel

private theorem box26369_10_gram15_run : box26369_10_gram14_left.bind (run row26369Orientation.signs 2 0x70949074) = box26369_10_gram15_run0 :=
  box26369_10_gram15_run0_eq

def box26369_10_gram15 : Tree 12 := .close 2 0x70949074
private theorem box26369_10_gram15_checked : box26369_10_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram15_run (by decide +kernel)

private def box26369_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram14_right.bind (run row26369Orientation.signs 8 0x90766094967490747642762142707140))).map Grid.toRows)
private def box26369_10_gram16_run0 : Option (Grid 12) := box26369_10_gram16_run0Rows.map Grid.ofRows
private theorem box26369_10_gram16_run0_eq : (box26369_10_gram14_right.bind (run row26369Orientation.signs 8 0x90766094967490747642762142707140)) = box26369_10_gram16_run0 := by decide +kernel

private theorem box26369_10_gram16_run : box26369_10_gram14_right.bind (run row26369Orientation.signs 8 0x90766094967490747642762142707140) = box26369_10_gram16_run0 :=
  box26369_10_gram16_run0_eq

def box26369_10_gram16 : Tree 12 := .close 8 0x90766094967490747642762142707140
private theorem box26369_10_gram16_checked : box26369_10_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box26369_10_gram16_run (by decide +kernel)

def box26369_10_gram14 : Tree 12 := .split 1 0x9072 4 7 (-93197953583197) box26369_10_gram15 box26369_10_gram16
private theorem box26369_10_gram14_checked : box26369_10_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram14_run box26369_10_gram14_left_eq box26369_10_gram14_right_eq box26369_10_gram15_checked box26369_10_gram16_checked

def box26369_10_gram12 : Tree 12 := .split 0 0x0 0 7 (93197953583196) box26369_10_gram13 box26369_10_gram14
private theorem box26369_10_gram12_checked : box26369_10_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box26369_10_gram12_run box26369_10_gram12_left_eq box26369_10_gram12_right_eq box26369_10_gram13_checked box26369_10_gram14_checked

private def box26369_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram11_right.bind (run row26369Orientation.signs 4 0x3210213032707340))).map Grid.toRows)
private def box26369_10_gram17_run0 : Option (Grid 12) := box26369_10_gram17_run0Rows.map Grid.ofRows
private theorem box26369_10_gram17_run0_eq : (box26369_10_gram11_right.bind (run row26369Orientation.signs 4 0x3210213032707340)) = box26369_10_gram17_run0 := by decide +kernel

private theorem box26369_10_gram17_run : box26369_10_gram11_right.bind (run row26369Orientation.signs 4 0x3210213032707340) = box26369_10_gram17_run0 :=
  box26369_10_gram17_run0_eq

private def box26369_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram17_run0 0 0 0 7 (93197953583196) false).map Grid.toRows)
private def box26369_10_gram17_left : Option (Grid 12) := box26369_10_gram17_leftRows.map Grid.ofRows
private theorem box26369_10_gram17_left_eq : splitChild? row26369Orientation.signs box26369_10_gram17_run0 0 0 0 7 (93197953583196) false = box26369_10_gram17_left := by decide +kernel

private def box26369_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram17_run0 0 0 0 7 (93197953583196) true).map Grid.toRows)
private def box26369_10_gram17_right : Option (Grid 12) := box26369_10_gram17_rightRows.map Grid.ofRows
private theorem box26369_10_gram17_right_eq : splitChild? row26369Orientation.signs box26369_10_gram17_run0 0 0 0 7 (93197953583196) true = box26369_10_gram17_right := by decide +kernel

private def box26369_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram17_left.bind (run row26369Orientation.signs 32 0x71a5a195a932a132a9517541a32191409230a1203210a387a087a376a19580439172907276424231a821762163218470827092302130321080439072847021309274807382714270327073407140))).map Grid.toRows)
private def box26369_10_gram18_run0 : Option (Grid 12) := box26369_10_gram18_run0Rows.map Grid.ofRows
private theorem box26369_10_gram18_run0_eq : (box26369_10_gram17_left.bind (run row26369Orientation.signs 32 0x71a5a195a932a132a9517541a32191409230a1203210a387a087a376a19580439172907276424231a821762163218470827092302130321080439072847021309274807382714270327073407140)) = box26369_10_gram18_run0 := by decide +kernel

private def box26369_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram18_run0.bind (run row26369Orientation.signs 7 0x71a5a195a932a132a9517541a321))).map Grid.toRows)
private def box26369_10_gram18_run32 : Option (Grid 12) := box26369_10_gram18_run32Rows.map Grid.ofRows
private theorem box26369_10_gram18_run32_eq : (box26369_10_gram18_run0.bind (run row26369Orientation.signs 7 0x71a5a195a932a132a9517541a321)) = box26369_10_gram18_run32 := by decide +kernel

private theorem box26369_10_gram18_run : box26369_10_gram17_left.bind (run row26369Orientation.signs 39 0x71a5a195a932a132a9517541a32191409230a1203210a387a087a376a19580439172907276424231a821762163218470827092302130321080439072847021309274807382714270327073407140) = box26369_10_gram18_run32 :=
  run_from_eq row26369Orientation.signs 32 7 0x71a5a195a932a132a9517541a32191409230a1203210a387a087a376a19580439172907276424231a821762163218470827092302130321080439072847021309274807382714270327073407140 box26369_10_gram18_run0_eq (box26369_10_gram18_run32_eq)

def box26369_10_gram18 : Tree 12 := .close 39 0x71a5a195a932a132a9517541a32191409230a1203210a387a087a376a19580439172907276424231a821762163218470827092302130321080439072847021309274807382714270327073407140
private theorem box26369_10_gram18_checked : box26369_10_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram18_run (by decide +kernel)

private def box26369_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram17_right.bind (run row26369Orientation.signs 32 0x10838143804380728470843082a980a981a790a7a09771a5a19592a3a953a132a951a821a321a97091409130a310a387a187a087a1959072a82182709230913021303210a195809390729230913021303210907221309274827175414270327073407140))).map Grid.toRows)
private def box26369_10_gram19_run0 : Option (Grid 12) := box26369_10_gram19_run0Rows.map Grid.ofRows
private theorem box26369_10_gram19_run0_eq : (box26369_10_gram17_right.bind (run row26369Orientation.signs 32 0x10838143804380728470843082a980a981a790a7a09771a5a19592a3a953a132a951a821a321a97091409130a310a387a187a087a1959072a82182709230913021303210a195809390729230913021303210907221309274827175414270327073407140)) = box26369_10_gram19_run0 := by decide +kernel

private def box26369_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram19_run0.bind (run row26369Orientation.signs 18 0x10838143804380728470843082a980a981a790a7a09771a5a19592a3a953a132a951a821))).map Grid.toRows)
private def box26369_10_gram19_run32 : Option (Grid 12) := box26369_10_gram19_run32Rows.map Grid.ofRows
private theorem box26369_10_gram19_run32_eq : (box26369_10_gram19_run0.bind (run row26369Orientation.signs 18 0x10838143804380728470843082a980a981a790a7a09771a5a19592a3a953a132a951a821)) = box26369_10_gram19_run32 := by decide +kernel

private theorem box26369_10_gram19_run : box26369_10_gram17_right.bind (run row26369Orientation.signs 50 0x10838143804380728470843082a980a981a790a7a09771a5a19592a3a953a132a951a821a321a97091409130a310a387a187a087a1959072a82182709230913021303210a195809390729230913021303210907221309274827175414270327073407140) = box26369_10_gram19_run32 :=
  run_from_eq row26369Orientation.signs 32 18 0x10838143804380728470843082a980a981a790a7a09771a5a19592a3a953a132a951a821a321a97091409130a310a387a187a087a1959072a82182709230913021303210a195809390729230913021303210907221309274827175414270327073407140 box26369_10_gram19_run0_eq (box26369_10_gram19_run32_eq)

def box26369_10_gram19 : Tree 12 := .close 50 0x10838143804380728470843082a980a981a790a7a09771a5a19592a3a953a132a951a821a321a97091409130a310a387a187a087a1959072a82182709230913021303210a195809390729230913021303210907221309274827175414270327073407140
private theorem box26369_10_gram19_checked : box26369_10_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box26369_10_gram19_run (by decide +kernel)

def box26369_10_gram17 : Tree 12 := .split 4 0x3210213032707340 0 7 (93197953583196) box26369_10_gram18 box26369_10_gram19
private theorem box26369_10_gram17_checked : box26369_10_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram17_run box26369_10_gram17_left_eq box26369_10_gram17_right_eq box26369_10_gram18_checked box26369_10_gram19_checked

def box26369_10_gram11 : Tree 12 := .split 1 0x7130 4 7 (-70267208676881) box26369_10_gram12 box26369_10_gram17
private theorem box26369_10_gram11_checked : box26369_10_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram11_run box26369_10_gram11_left_eq box26369_10_gram11_right_eq box26369_10_gram12_checked box26369_10_gram17_checked

def box26369_10_gram7 : Tree 12 := .split 0 0x0 0 7 (70267208676881) box26369_10_gram8 box26369_10_gram11
private theorem box26369_10_gram7_checked : box26369_10_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram7_run box26369_10_gram7_left_eq box26369_10_gram7_right_eq box26369_10_gram8_checked box26369_10_gram11_checked

def box26369_10_gram1 : Tree 12 := .split 1 0x7340 4 7 (-116128698489512) box26369_10_gram2 box26369_10_gram7
private theorem box26369_10_gram1_checked : box26369_10_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_10_gram1_run box26369_10_gram1_left_eq box26369_10_gram1_right_eq box26369_10_gram2_checked box26369_10_gram7_checked

private theorem box26369_10_gram20_run : box26369_10_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_10_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_10_gram0_right

private def box26369_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram0_right 0 0 4 7 (-116128698489512) false).map Grid.toRows)
private def box26369_10_gram20_left : Option (Grid 12) := box26369_10_gram20_leftRows.map Grid.ofRows
private theorem box26369_10_gram20_left_eq : splitChild? row26369Orientation.signs box26369_10_gram0_right 0 0 4 7 (-116128698489512) false = box26369_10_gram20_left := by decide +kernel

private def box26369_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram0_right 0 0 4 7 (-116128698489512) true).map Grid.toRows)
private def box26369_10_gram20_right : Option (Grid 12) := box26369_10_gram20_rightRows.map Grid.ofRows
private theorem box26369_10_gram20_right_eq : splitChild? row26369Orientation.signs box26369_10_gram0_right 0 0 4 7 (-116128698489512) true = box26369_10_gram20_right := by decide +kernel

private theorem box26369_10_gram21_run : box26369_10_gram20_left.bind (run row26369Orientation.signs 0 0x0) = box26369_10_gram20_left :=
  run_from_zero row26369Orientation.signs 0 box26369_10_gram20_left

private def box26369_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram20_left 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box26369_10_gram21_left : Option (Grid 12) := box26369_10_gram21_leftRows.map Grid.ofRows
private theorem box26369_10_gram21_left_eq : splitChild? row26369Orientation.signs box26369_10_gram20_left 0 0 0 7 (161990188302143) false = box26369_10_gram21_left := by decide +kernel

private def box26369_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram20_left 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box26369_10_gram21_right : Option (Grid 12) := box26369_10_gram21_rightRows.map Grid.ofRows
private theorem box26369_10_gram21_right_eq : splitChild? row26369Orientation.signs box26369_10_gram20_left 0 0 0 7 (161990188302143) true = box26369_10_gram21_right := by decide +kernel

private theorem box26369_10_gram22_run : box26369_10_gram21_left.bind (run row26369Orientation.signs 0 0x0) = box26369_10_gram21_left :=
  run_from_zero row26369Orientation.signs 0 box26369_10_gram21_left

private def box26369_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram21_left 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box26369_10_gram22_left : Option (Grid 12) := box26369_10_gram22_leftRows.map Grid.ofRows
private theorem box26369_10_gram22_left_eq : splitChild? row26369Orientation.signs box26369_10_gram21_left 0 0 4 7 (-161990188302143) false = box26369_10_gram22_left := by decide +kernel

private def box26369_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram21_left 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box26369_10_gram22_right : Option (Grid 12) := box26369_10_gram22_rightRows.map Grid.ofRows
private theorem box26369_10_gram22_right_eq : splitChild? row26369Orientation.signs box26369_10_gram21_left 0 0 4 7 (-161990188302143) true = box26369_10_gram22_right := by decide +kernel

private def box26369_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram22_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340))).map Grid.toRows)
private def box26369_10_gram23_run0 : Option (Grid 12) := box26369_10_gram23_run0Rows.map Grid.ofRows
private theorem box26369_10_gram23_run0_eq : (box26369_10_gram22_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340)) = box26369_10_gram23_run0 := by decide +kernel

private theorem box26369_10_gram23_run : box26369_10_gram22_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340) = box26369_10_gram23_run0 :=
  box26369_10_gram23_run0_eq

def box26369_10_gram23 : Tree 12 := .close 6 0x719591847184759384737340
private theorem box26369_10_gram23_checked : box26369_10_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram23_run (by decide +kernel)

private theorem box26369_10_gram24_run : box26369_10_gram22_right.bind (run row26369Orientation.signs 0 0x0) = box26369_10_gram22_right :=
  run_from_zero row26369Orientation.signs 0 box26369_10_gram22_right

private def box26369_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram22_right 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box26369_10_gram24_left : Option (Grid 12) := box26369_10_gram24_leftRows.map Grid.ofRows
private theorem box26369_10_gram24_left_eq : splitChild? row26369Orientation.signs box26369_10_gram22_right 0 0 0 7 (139059443395827) false = box26369_10_gram24_left := by decide +kernel

private def box26369_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram22_right 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box26369_10_gram24_right : Option (Grid 12) := box26369_10_gram24_rightRows.map Grid.ofRows
private theorem box26369_10_gram24_right_eq : splitChild? row26369Orientation.signs box26369_10_gram22_right 0 0 0 7 (139059443395827) true = box26369_10_gram24_right := by decide +kernel

private def box26369_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram24_left.bind (run row26369Orientation.signs 3 0x907292744270))).map Grid.toRows)
private def box26369_10_gram25_run0 : Option (Grid 12) := box26369_10_gram25_run0Rows.map Grid.ofRows
private theorem box26369_10_gram25_run0_eq : (box26369_10_gram24_left.bind (run row26369Orientation.signs 3 0x907292744270)) = box26369_10_gram25_run0 := by decide +kernel

private theorem box26369_10_gram25_run : box26369_10_gram24_left.bind (run row26369Orientation.signs 3 0x907292744270) = box26369_10_gram25_run0 :=
  box26369_10_gram25_run0_eq

private def box26369_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram25_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box26369_10_gram25_left : Option (Grid 12) := box26369_10_gram25_leftRows.map Grid.ofRows
private theorem box26369_10_gram25_left_eq : splitChild? row26369Orientation.signs box26369_10_gram25_run0 0 0 4 7 (-139059443395828) false = box26369_10_gram25_left := by decide +kernel

private def box26369_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram25_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box26369_10_gram25_right : Option (Grid 12) := box26369_10_gram25_rightRows.map Grid.ofRows
private theorem box26369_10_gram25_right_eq : splitChild? row26369Orientation.signs box26369_10_gram25_run0 0 0 4 7 (-139059443395828) true = box26369_10_gram25_right := by decide +kernel

private def box26369_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram25_left.bind (run row26369Orientation.signs 8 0x20949074908392738073427032707340))).map Grid.toRows)
private def box26369_10_gram26_run0 : Option (Grid 12) := box26369_10_gram26_run0Rows.map Grid.ofRows
private theorem box26369_10_gram26_run0_eq : (box26369_10_gram25_left.bind (run row26369Orientation.signs 8 0x20949074908392738073427032707340)) = box26369_10_gram26_run0 := by decide +kernel

private theorem box26369_10_gram26_run : box26369_10_gram25_left.bind (run row26369Orientation.signs 8 0x20949074908392738073427032707340) = box26369_10_gram26_run0 :=
  box26369_10_gram26_run0_eq

def box26369_10_gram26 : Tree 12 := .close 8 0x20949074908392738073427032707340
private theorem box26369_10_gram26_checked : box26369_10_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram26_run (by decide +kernel)

private def box26369_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram25_right.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_10_gram27_run0 : Option (Grid 12) := box26369_10_gram27_run0Rows.map Grid.ofRows
private theorem box26369_10_gram27_run0_eq : (box26369_10_gram25_right.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_10_gram27_run0 := by decide +kernel

private theorem box26369_10_gram27_run : box26369_10_gram25_right.bind (run row26369Orientation.signs 2 0x70949074) = box26369_10_gram27_run0 :=
  box26369_10_gram27_run0_eq

def box26369_10_gram27 : Tree 12 := .close 2 0x70949074
private theorem box26369_10_gram27_checked : box26369_10_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box26369_10_gram27_run (by decide +kernel)

def box26369_10_gram25 : Tree 12 := .split 3 0x907292744270 4 7 (-139059443395828) box26369_10_gram26 box26369_10_gram27
private theorem box26369_10_gram25_checked : box26369_10_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box26369_10_gram25_run box26369_10_gram25_left_eq box26369_10_gram25_right_eq box26369_10_gram26_checked box26369_10_gram27_checked

private def box26369_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram24_right.bind (run row26369Orientation.signs 12 0x907296749274426076206072769496409083807342707340))).map Grid.toRows)
private def box26369_10_gram28_run0 : Option (Grid 12) := box26369_10_gram28_run0Rows.map Grid.ofRows
private theorem box26369_10_gram28_run0_eq : (box26369_10_gram24_right.bind (run row26369Orientation.signs 12 0x907296749274426076206072769496409083807342707340)) = box26369_10_gram28_run0 := by decide +kernel

private theorem box26369_10_gram28_run : box26369_10_gram24_right.bind (run row26369Orientation.signs 12 0x907296749274426076206072769496409083807342707340) = box26369_10_gram28_run0 :=
  box26369_10_gram28_run0_eq

private def box26369_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram28_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box26369_10_gram28_left : Option (Grid 12) := box26369_10_gram28_leftRows.map Grid.ofRows
private theorem box26369_10_gram28_left_eq : splitChild? row26369Orientation.signs box26369_10_gram28_run0 0 0 4 7 (-139059443395828) false = box26369_10_gram28_left := by decide +kernel

private def box26369_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram28_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box26369_10_gram28_right : Option (Grid 12) := box26369_10_gram28_rightRows.map Grid.ofRows
private theorem box26369_10_gram28_right_eq : splitChild? row26369Orientation.signs box26369_10_gram28_run0 0 0 4 7 (-139059443395828) true = box26369_10_gram28_right := by decide +kernel

private def box26369_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram28_left.bind (run row26369Orientation.signs 7 0x9076967490749083807376407340))).map Grid.toRows)
private def box26369_10_gram29_run0 : Option (Grid 12) := box26369_10_gram29_run0Rows.map Grid.ofRows
private theorem box26369_10_gram29_run0_eq : (box26369_10_gram28_left.bind (run row26369Orientation.signs 7 0x9076967490749083807376407340)) = box26369_10_gram29_run0 := by decide +kernel

private theorem box26369_10_gram29_run : box26369_10_gram28_left.bind (run row26369Orientation.signs 7 0x9076967490749083807376407340) = box26369_10_gram29_run0 :=
  box26369_10_gram29_run0_eq

def box26369_10_gram29 : Tree 12 := .close 7 0x9076967490749083807376407340
private theorem box26369_10_gram29_checked : box26369_10_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram29_run (by decide +kernel)

private def box26369_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram28_right.bind (run row26369Orientation.signs 7 0x9264927396704270327076407340))).map Grid.toRows)
private def box26369_10_gram30_run0 : Option (Grid 12) := box26369_10_gram30_run0Rows.map Grid.ofRows
private theorem box26369_10_gram30_run0_eq : (box26369_10_gram28_right.bind (run row26369Orientation.signs 7 0x9264927396704270327076407340)) = box26369_10_gram30_run0 := by decide +kernel

private theorem box26369_10_gram30_run : box26369_10_gram28_right.bind (run row26369Orientation.signs 7 0x9264927396704270327076407340) = box26369_10_gram30_run0 :=
  box26369_10_gram30_run0_eq

def box26369_10_gram30 : Tree 12 := .close 7 0x9264927396704270327076407340
private theorem box26369_10_gram30_checked : box26369_10_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box26369_10_gram30_run (by decide +kernel)

def box26369_10_gram28 : Tree 12 := .split 12 0x907296749274426076206072769496409083807342707340 4 7 (-139059443395828) box26369_10_gram29 box26369_10_gram30
private theorem box26369_10_gram28_checked : box26369_10_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram28_run box26369_10_gram28_left_eq box26369_10_gram28_right_eq box26369_10_gram29_checked box26369_10_gram30_checked

def box26369_10_gram24 : Tree 12 := .split 0 0x0 0 7 (139059443395827) box26369_10_gram25 box26369_10_gram28
private theorem box26369_10_gram24_checked : box26369_10_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram24_run box26369_10_gram24_left_eq box26369_10_gram24_right_eq box26369_10_gram25_checked box26369_10_gram28_checked

def box26369_10_gram22 : Tree 12 := .split 0 0x0 4 7 (-161990188302143) box26369_10_gram23 box26369_10_gram24
private theorem box26369_10_gram22_checked : box26369_10_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box26369_10_gram22_run box26369_10_gram22_left_eq box26369_10_gram22_right_eq box26369_10_gram23_checked box26369_10_gram24_checked

private def box26369_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram21_right.bind (run row26369Orientation.signs 6 0x631060727694964090838074))).map Grid.toRows)
private def box26369_10_gram31_run0 : Option (Grid 12) := box26369_10_gram31_run0Rows.map Grid.ofRows
private theorem box26369_10_gram31_run0_eq : (box26369_10_gram21_right.bind (run row26369Orientation.signs 6 0x631060727694964090838074)) = box26369_10_gram31_run0 := by decide +kernel

private theorem box26369_10_gram31_run : box26369_10_gram21_right.bind (run row26369Orientation.signs 6 0x631060727694964090838074) = box26369_10_gram31_run0 :=
  box26369_10_gram31_run0_eq

private def box26369_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram31_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box26369_10_gram31_left : Option (Grid 12) := box26369_10_gram31_leftRows.map Grid.ofRows
private theorem box26369_10_gram31_left_eq : splitChild? row26369Orientation.signs box26369_10_gram31_run0 0 0 4 7 (-161990188302143) false = box26369_10_gram31_left := by decide +kernel

private def box26369_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram31_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box26369_10_gram31_right : Option (Grid 12) := box26369_10_gram31_rightRows.map Grid.ofRows
private theorem box26369_10_gram31_right_eq : splitChild? row26369Orientation.signs box26369_10_gram31_run0 0 0 4 7 (-161990188302143) true = box26369_10_gram31_right := by decide +kernel

private def box26369_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram31_left.bind (run row26369Orientation.signs 1 0x8074))).map Grid.toRows)
private def box26369_10_gram32_run0 : Option (Grid 12) := box26369_10_gram32_run0Rows.map Grid.ofRows
private theorem box26369_10_gram32_run0_eq : (box26369_10_gram31_left.bind (run row26369Orientation.signs 1 0x8074)) = box26369_10_gram32_run0 := by decide +kernel

private theorem box26369_10_gram32_run : box26369_10_gram31_left.bind (run row26369Orientation.signs 1 0x8074) = box26369_10_gram32_run0 :=
  box26369_10_gram32_run0_eq

def box26369_10_gram32 : Tree 12 := .close 1 0x8074
private theorem box26369_10_gram32_checked : box26369_10_gram32.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram32_run (by decide +kernel)

private def box26369_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram31_right.bind (run row26369Orientation.signs 8 0x96746072762060727620769460727620))).map Grid.toRows)
private def box26369_10_gram33_run0 : Option (Grid 12) := box26369_10_gram33_run0Rows.map Grid.ofRows
private theorem box26369_10_gram33_run0_eq : (box26369_10_gram31_right.bind (run row26369Orientation.signs 8 0x96746072762060727620769460727620)) = box26369_10_gram33_run0 := by decide +kernel

private theorem box26369_10_gram33_run : box26369_10_gram31_right.bind (run row26369Orientation.signs 8 0x96746072762060727620769460727620) = box26369_10_gram33_run0 :=
  box26369_10_gram33_run0_eq

private def box26369_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram33_run0 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box26369_10_gram33_left : Option (Grid 12) := box26369_10_gram33_leftRows.map Grid.ofRows
private theorem box26369_10_gram33_left_eq : splitChild? row26369Orientation.signs box26369_10_gram33_run0 0 0 0 7 (184920933208458) false = box26369_10_gram33_left := by decide +kernel

private def box26369_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram33_run0 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box26369_10_gram33_right : Option (Grid 12) := box26369_10_gram33_rightRows.map Grid.ofRows
private theorem box26369_10_gram33_right_eq : splitChild? row26369Orientation.signs box26369_10_gram33_run0 0 0 0 7 (184920933208458) true = box26369_10_gram33_right := by decide +kernel

private def box26369_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram33_left.bind (run row26369Orientation.signs 15 0x807686939683867186906340614071309674906490838073607273407620))).map Grid.toRows)
private def box26369_10_gram34_run0 : Option (Grid 12) := box26369_10_gram34_run0Rows.map Grid.ofRows
private theorem box26369_10_gram34_run0_eq : (box26369_10_gram33_left.bind (run row26369Orientation.signs 15 0x807686939683867186906340614071309674906490838073607273407620)) = box26369_10_gram34_run0 := by decide +kernel

private theorem box26369_10_gram34_run : box26369_10_gram33_left.bind (run row26369Orientation.signs 15 0x807686939683867186906340614071309674906490838073607273407620) = box26369_10_gram34_run0 :=
  box26369_10_gram34_run0_eq

def box26369_10_gram34 : Tree 12 := .close 15 0x807686939683867186906340614071309674906490838073607273407620
private theorem box26369_10_gram34_checked : box26369_10_gram34.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram34_run (by decide +kernel)

private def box26369_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram33_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320))).map Grid.toRows)
private def box26369_10_gram35_run0 : Option (Grid 12) := box26369_10_gram35_run0Rows.map Grid.ofRows
private theorem box26369_10_gram35_run0_eq : (box26369_10_gram33_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320)) = box26369_10_gram35_run0 := by decide +kernel

private theorem box26369_10_gram35_run : box26369_10_gram33_right.bind (run row26369Orientation.signs 7 0x4120429792838273327073407320) = box26369_10_gram35_run0 :=
  box26369_10_gram35_run0_eq

def box26369_10_gram35 : Tree 12 := .close 7 0x4120429792838273327073407320
private theorem box26369_10_gram35_checked : box26369_10_gram35.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box26369_10_gram35_run (by decide +kernel)

def box26369_10_gram33 : Tree 12 := .split 8 0x96746072762060727620769460727620 0 7 (184920933208458) box26369_10_gram34 box26369_10_gram35
private theorem box26369_10_gram33_checked : box26369_10_gram33.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram33_run box26369_10_gram33_left_eq box26369_10_gram33_right_eq box26369_10_gram34_checked box26369_10_gram35_checked

def box26369_10_gram31 : Tree 12 := .split 6 0x631060727694964090838074 4 7 (-161990188302143) box26369_10_gram32 box26369_10_gram33
private theorem box26369_10_gram31_checked : box26369_10_gram31.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram31_run box26369_10_gram31_left_eq box26369_10_gram31_right_eq box26369_10_gram32_checked box26369_10_gram33_checked

def box26369_10_gram21 : Tree 12 := .split 0 0x0 0 7 (161990188302143) box26369_10_gram22 box26369_10_gram31
private theorem box26369_10_gram21_checked : box26369_10_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box26369_10_gram21_run box26369_10_gram21_left_eq box26369_10_gram21_right_eq box26369_10_gram22_checked box26369_10_gram31_checked

private theorem box26369_10_gram36_run : box26369_10_gram20_right.bind (run row26369Orientation.signs 0 0x0) = box26369_10_gram20_right :=
  run_from_zero row26369Orientation.signs 0 box26369_10_gram20_right

private def box26369_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram20_right 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box26369_10_gram36_left : Option (Grid 12) := box26369_10_gram36_leftRows.map Grid.ofRows
private theorem box26369_10_gram36_left_eq : splitChild? row26369Orientation.signs box26369_10_gram20_right 0 0 0 7 (161990188302143) false = box26369_10_gram36_left := by decide +kernel

private def box26369_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram20_right 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box26369_10_gram36_right : Option (Grid 12) := box26369_10_gram36_rightRows.map Grid.ofRows
private theorem box26369_10_gram36_right_eq : splitChild? row26369Orientation.signs box26369_10_gram20_right 0 0 0 7 (161990188302143) true = box26369_10_gram36_right := by decide +kernel

private def box26369_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram36_left.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_10_gram37_run0 : Option (Grid 12) := box26369_10_gram37_run0Rows.map Grid.ofRows
private theorem box26369_10_gram37_run0_eq : (box26369_10_gram36_left.bind (run row26369Orientation.signs 1 0x7130)) = box26369_10_gram37_run0 := by decide +kernel

private theorem box26369_10_gram37_run : box26369_10_gram36_left.bind (run row26369Orientation.signs 1 0x7130) = box26369_10_gram37_run0 :=
  box26369_10_gram37_run0_eq

private def box26369_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram37_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box26369_10_gram37_left : Option (Grid 12) := box26369_10_gram37_leftRows.map Grid.ofRows
private theorem box26369_10_gram37_left_eq : splitChild? row26369Orientation.signs box26369_10_gram37_run0 0 0 4 7 (-70267208676881) false = box26369_10_gram37_left := by decide +kernel

private def box26369_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram37_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box26369_10_gram37_right : Option (Grid 12) := box26369_10_gram37_rightRows.map Grid.ofRows
private theorem box26369_10_gram37_right_eq : splitChild? row26369Orientation.signs box26369_10_gram37_run0 0 0 4 7 (-70267208676881) true = box26369_10_gram37_right := by decide +kernel

private theorem box26369_10_gram38_run : box26369_10_gram37_left.bind (run row26369Orientation.signs 0 0x0) = box26369_10_gram37_left :=
  run_from_zero row26369Orientation.signs 0 box26369_10_gram37_left

private def box26369_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram37_left 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box26369_10_gram38_left : Option (Grid 12) := box26369_10_gram38_leftRows.map Grid.ofRows
private theorem box26369_10_gram38_left_eq : splitChild? row26369Orientation.signs box26369_10_gram37_left 0 0 0 7 (139059443395827) false = box26369_10_gram38_left := by decide +kernel

private def box26369_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram37_left 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box26369_10_gram38_right : Option (Grid 12) := box26369_10_gram38_rightRows.map Grid.ofRows
private theorem box26369_10_gram38_right_eq : splitChild? row26369Orientation.signs box26369_10_gram37_left 0 0 0 7 (139059443395827) true = box26369_10_gram38_right := by decide +kernel

private theorem box26369_10_gram39_run : box26369_10_gram38_left.bind (run row26369Orientation.signs 0 0x0) = box26369_10_gram38_left :=
  run_from_zero row26369Orientation.signs 0 box26369_10_gram38_left

private def box26369_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram38_left 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box26369_10_gram39_left : Option (Grid 12) := box26369_10_gram39_leftRows.map Grid.ofRows
private theorem box26369_10_gram39_left_eq : splitChild? row26369Orientation.signs box26369_10_gram38_left 0 0 4 7 (-93197953583197) false = box26369_10_gram39_left := by decide +kernel

private def box26369_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram38_left 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box26369_10_gram39_right : Option (Grid 12) := box26369_10_gram39_rightRows.map Grid.ofRows
private theorem box26369_10_gram39_right_eq : splitChild? row26369Orientation.signs box26369_10_gram38_left 0 0 4 7 (-93197953583197) true = box26369_10_gram39_right := by decide +kernel

private def box26369_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram39_left.bind (run row26369Orientation.signs 5 0x70949074907292744270))).map Grid.toRows)
private def box26369_10_gram40_run0 : Option (Grid 12) := box26369_10_gram40_run0Rows.map Grid.ofRows
private theorem box26369_10_gram40_run0_eq : (box26369_10_gram39_left.bind (run row26369Orientation.signs 5 0x70949074907292744270)) = box26369_10_gram40_run0 := by decide +kernel

private theorem box26369_10_gram40_run : box26369_10_gram39_left.bind (run row26369Orientation.signs 5 0x70949074907292744270) = box26369_10_gram40_run0 :=
  box26369_10_gram40_run0_eq

def box26369_10_gram40 : Tree 12 := .close 5 0x70949074907292744270
private theorem box26369_10_gram40_checked : box26369_10_gram40.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram40_run (by decide +kernel)

private def box26369_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram39_right.bind (run row26369Orientation.signs 5 0x40979074907292744270))).map Grid.toRows)
private def box26369_10_gram41_run0 : Option (Grid 12) := box26369_10_gram41_run0Rows.map Grid.ofRows
private theorem box26369_10_gram41_run0_eq : (box26369_10_gram39_right.bind (run row26369Orientation.signs 5 0x40979074907292744270)) = box26369_10_gram41_run0 := by decide +kernel

private theorem box26369_10_gram41_run : box26369_10_gram39_right.bind (run row26369Orientation.signs 5 0x40979074907292744270) = box26369_10_gram41_run0 :=
  box26369_10_gram41_run0_eq

def box26369_10_gram41 : Tree 12 := .close 5 0x40979074907292744270
private theorem box26369_10_gram41_checked : box26369_10_gram41.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box26369_10_gram41_run (by decide +kernel)

def box26369_10_gram39 : Tree 12 := .split 0 0x0 4 7 (-93197953583197) box26369_10_gram40 box26369_10_gram41
private theorem box26369_10_gram39_checked : box26369_10_gram39.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box26369_10_gram39_run box26369_10_gram39_left_eq box26369_10_gram39_right_eq box26369_10_gram40_checked box26369_10_gram41_checked

private theorem box26369_10_gram42_run : box26369_10_gram38_right.bind (run row26369Orientation.signs 0 0x0) = box26369_10_gram38_right :=
  run_from_zero row26369Orientation.signs 0 box26369_10_gram38_right

private def box26369_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram38_right 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box26369_10_gram42_left : Option (Grid 12) := box26369_10_gram42_leftRows.map Grid.ofRows
private theorem box26369_10_gram42_left_eq : splitChild? row26369Orientation.signs box26369_10_gram38_right 0 0 4 7 (-93197953583197) false = box26369_10_gram42_left := by decide +kernel

private def box26369_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram38_right 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box26369_10_gram42_right : Option (Grid 12) := box26369_10_gram42_rightRows.map Grid.ofRows
private theorem box26369_10_gram42_right_eq : splitChild? row26369Orientation.signs box26369_10_gram38_right 0 0 4 7 (-93197953583197) true = box26369_10_gram42_right := by decide +kernel

private def box26369_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram42_left.bind (run row26369Orientation.signs 13 0x8490847070949074809390729274928382738073427032707340))).map Grid.toRows)
private def box26369_10_gram43_run0 : Option (Grid 12) := box26369_10_gram43_run0Rows.map Grid.ofRows
private theorem box26369_10_gram43_run0_eq : (box26369_10_gram42_left.bind (run row26369Orientation.signs 13 0x8490847070949074809390729274928382738073427032707340)) = box26369_10_gram43_run0 := by decide +kernel

private theorem box26369_10_gram43_run : box26369_10_gram42_left.bind (run row26369Orientation.signs 13 0x8490847070949074809390729274928382738073427032707340) = box26369_10_gram43_run0 :=
  box26369_10_gram43_run0_eq

def box26369_10_gram43 : Tree 12 := .close 13 0x8490847070949074809390729274928382738073427032707340
private theorem box26369_10_gram43_checked : box26369_10_gram43.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram43_run (by decide +kernel)

private def box26369_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram42_right.bind (run row26369Orientation.signs 15 0x91a5a982a182218082709140913090748093907292838273807332707340))).map Grid.toRows)
private def box26369_10_gram44_run0 : Option (Grid 12) := box26369_10_gram44_run0Rows.map Grid.ofRows
private theorem box26369_10_gram44_run0_eq : (box26369_10_gram42_right.bind (run row26369Orientation.signs 15 0x91a5a982a182218082709140913090748093907292838273807332707340)) = box26369_10_gram44_run0 := by decide +kernel

private theorem box26369_10_gram44_run : box26369_10_gram42_right.bind (run row26369Orientation.signs 15 0x91a5a982a182218082709140913090748093907292838273807332707340) = box26369_10_gram44_run0 :=
  box26369_10_gram44_run0_eq

def box26369_10_gram44 : Tree 12 := .close 15 0x91a5a982a182218082709140913090748093907292838273807332707340
private theorem box26369_10_gram44_checked : box26369_10_gram44.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box26369_10_gram44_run (by decide +kernel)

def box26369_10_gram42 : Tree 12 := .split 0 0x0 4 7 (-93197953583197) box26369_10_gram43 box26369_10_gram44
private theorem box26369_10_gram42_checked : box26369_10_gram42.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram42_run box26369_10_gram42_left_eq box26369_10_gram42_right_eq box26369_10_gram43_checked box26369_10_gram44_checked

def box26369_10_gram38 : Tree 12 := .split 0 0x0 0 7 (139059443395827) box26369_10_gram39 box26369_10_gram42
private theorem box26369_10_gram38_checked : box26369_10_gram38.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box26369_10_gram38_run box26369_10_gram38_left_eq box26369_10_gram38_right_eq box26369_10_gram39_checked box26369_10_gram42_checked

private theorem box26369_10_gram45_run : box26369_10_gram37_right.bind (run row26369Orientation.signs 0 0x0) = box26369_10_gram37_right :=
  run_from_zero row26369Orientation.signs 0 box26369_10_gram37_right

private def box26369_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram37_right 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box26369_10_gram45_left : Option (Grid 12) := box26369_10_gram45_leftRows.map Grid.ofRows
private theorem box26369_10_gram45_left_eq : splitChild? row26369Orientation.signs box26369_10_gram37_right 0 0 0 7 (139059443395827) false = box26369_10_gram45_left := by decide +kernel

private def box26369_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram37_right 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box26369_10_gram45_right : Option (Grid 12) := box26369_10_gram45_rightRows.map Grid.ofRows
private theorem box26369_10_gram45_right_eq : splitChild? row26369Orientation.signs box26369_10_gram37_right 0 0 0 7 (139059443395827) true = box26369_10_gram45_right := by decide +kernel

private def box26369_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram45_left.bind (run row26369Orientation.signs 26 0xa940a430a410a310a097a093a953a951a321a310a387a187a087a821a195a9828270913080939072213092744270327073407140))).map Grid.toRows)
private def box26369_10_gram46_run0 : Option (Grid 12) := box26369_10_gram46_run0Rows.map Grid.ofRows
private theorem box26369_10_gram46_run0_eq : (box26369_10_gram45_left.bind (run row26369Orientation.signs 26 0xa940a430a410a310a097a093a953a951a321a310a387a187a087a821a195a9828270913080939072213092744270327073407140)) = box26369_10_gram46_run0 := by decide +kernel

private theorem box26369_10_gram46_run : box26369_10_gram45_left.bind (run row26369Orientation.signs 26 0xa940a430a410a310a097a093a953a951a321a310a387a187a087a821a195a9828270913080939072213092744270327073407140) = box26369_10_gram46_run0 :=
  box26369_10_gram46_run0_eq

def box26369_10_gram46 : Tree 12 := .close 26 0xa940a430a410a310a097a093a953a951a321a310a387a187a087a821a195a9828270913080939072213092744270327073407140
private theorem box26369_10_gram46_checked : box26369_10_gram46.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram46_run (by decide +kernel)

private def box26369_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram45_right.bind (run row26369Orientation.signs 7 0x2180827091308093907292744270))).map Grid.toRows)
private def box26369_10_gram47_run0 : Option (Grid 12) := box26369_10_gram47_run0Rows.map Grid.ofRows
private theorem box26369_10_gram47_run0_eq : (box26369_10_gram45_right.bind (run row26369Orientation.signs 7 0x2180827091308093907292744270)) = box26369_10_gram47_run0 := by decide +kernel

private theorem box26369_10_gram47_run : box26369_10_gram45_right.bind (run row26369Orientation.signs 7 0x2180827091308093907292744270) = box26369_10_gram47_run0 :=
  box26369_10_gram47_run0_eq

private def box26369_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram47_run0 0 0 4 7 (-47336463770566) false).map Grid.toRows)
private def box26369_10_gram47_left : Option (Grid 12) := box26369_10_gram47_leftRows.map Grid.ofRows
private theorem box26369_10_gram47_left_eq : splitChild? row26369Orientation.signs box26369_10_gram47_run0 0 0 4 7 (-47336463770566) false = box26369_10_gram47_left := by decide +kernel

private def box26369_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram47_run0 0 0 4 7 (-47336463770566) true).map Grid.toRows)
private def box26369_10_gram47_right : Option (Grid 12) := box26369_10_gram47_rightRows.map Grid.ofRows
private theorem box26369_10_gram47_right_eq : splitChild? row26369Orientation.signs box26369_10_gram47_run0 0 0 4 7 (-47336463770566) true = box26369_10_gram47_right := by decide +kernel

private def box26369_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram47_left.bind (run row26369Orientation.signs 27 0x98a2a98282a1a281a871a951a82192802180827091409087a19580938143a982a1828490218082709130809792749074847042707140))).map Grid.toRows)
private def box26369_10_gram48_run0 : Option (Grid 12) := box26369_10_gram48_run0Rows.map Grid.ofRows
private theorem box26369_10_gram48_run0_eq : (box26369_10_gram47_left.bind (run row26369Orientation.signs 27 0x98a2a98282a1a281a871a951a82192802180827091409087a19580938143a982a1828490218082709130809792749074847042707140)) = box26369_10_gram48_run0 := by decide +kernel

private theorem box26369_10_gram48_run : box26369_10_gram47_left.bind (run row26369Orientation.signs 27 0x98a2a98282a1a281a871a951a82192802180827091409087a19580938143a982a1828490218082709130809792749074847042707140) = box26369_10_gram48_run0 :=
  box26369_10_gram48_run0_eq

def box26369_10_gram48 : Tree 12 := .close 27 0x98a2a98282a1a281a871a951a82192802180827091409087a19580938143a982a1828490218082709130809792749074847042707140
private theorem box26369_10_gram48_checked : box26369_10_gram48.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram48_run (by decide +kernel)

private def box26369_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram47_right.bind (run row26369Orientation.signs 32 0x904393a29271a9519041218091409130a387a18791a5a395a195a982a18290728271a821218082709130a195927490748043a982a3728471827142714270327073407140))).map Grid.toRows)
private def box26369_10_gram49_run0 : Option (Grid 12) := box26369_10_gram49_run0Rows.map Grid.ofRows
private theorem box26369_10_gram49_run0_eq : (box26369_10_gram47_right.bind (run row26369Orientation.signs 32 0x904393a29271a9519041218091409130a387a18791a5a395a195a982a18290728271a821218082709130a195927490748043a982a3728471827142714270327073407140)) = box26369_10_gram49_run0 := by decide +kernel

private def box26369_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram49_run0.bind (run row26369Orientation.signs 2 0x904393a2))).map Grid.toRows)
private def box26369_10_gram49_run32 : Option (Grid 12) := box26369_10_gram49_run32Rows.map Grid.ofRows
private theorem box26369_10_gram49_run32_eq : (box26369_10_gram49_run0.bind (run row26369Orientation.signs 2 0x904393a2)) = box26369_10_gram49_run32 := by decide +kernel

private theorem box26369_10_gram49_run : box26369_10_gram47_right.bind (run row26369Orientation.signs 34 0x904393a29271a9519041218091409130a387a18791a5a395a195a982a18290728271a821218082709130a195927490748043a982a3728471827142714270327073407140) = box26369_10_gram49_run32 :=
  run_from_eq row26369Orientation.signs 32 2 0x904393a29271a9519041218091409130a387a18791a5a395a195a982a18290728271a821218082709130a195927490748043a982a3728471827142714270327073407140 box26369_10_gram49_run0_eq (box26369_10_gram49_run32_eq)

def box26369_10_gram49 : Tree 12 := .close 34 0x904393a29271a9519041218091409130a387a18791a5a395a195a982a18290728271a821218082709130a195927490748043a982a3728471827142714270327073407140
private theorem box26369_10_gram49_checked : box26369_10_gram49.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box26369_10_gram49_run (by decide +kernel)

def box26369_10_gram47 : Tree 12 := .split 7 0x2180827091308093907292744270 4 7 (-47336463770566) box26369_10_gram48 box26369_10_gram49
private theorem box26369_10_gram47_checked : box26369_10_gram47.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram47_run box26369_10_gram47_left_eq box26369_10_gram47_right_eq box26369_10_gram48_checked box26369_10_gram49_checked

def box26369_10_gram45 : Tree 12 := .split 0 0x0 0 7 (139059443395827) box26369_10_gram46 box26369_10_gram47
private theorem box26369_10_gram45_checked : box26369_10_gram45.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram45_run box26369_10_gram45_left_eq box26369_10_gram45_right_eq box26369_10_gram46_checked box26369_10_gram47_checked

def box26369_10_gram37 : Tree 12 := .split 1 0x7130 4 7 (-70267208676881) box26369_10_gram38 box26369_10_gram45
private theorem box26369_10_gram37_checked : box26369_10_gram37.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box26369_10_gram37_run box26369_10_gram37_left_eq box26369_10_gram37_right_eq box26369_10_gram38_checked box26369_10_gram45_checked

private theorem box26369_10_gram50_run : box26369_10_gram36_right.bind (run row26369Orientation.signs 0 0x0) = box26369_10_gram36_right :=
  run_from_zero row26369Orientation.signs 0 box26369_10_gram36_right

private def box26369_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram36_right 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box26369_10_gram50_left : Option (Grid 12) := box26369_10_gram50_leftRows.map Grid.ofRows
private theorem box26369_10_gram50_left_eq : splitChild? row26369Orientation.signs box26369_10_gram36_right 0 0 4 7 (-70267208676881) false = box26369_10_gram50_left := by decide +kernel

private def box26369_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram36_right 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box26369_10_gram50_right : Option (Grid 12) := box26369_10_gram50_rightRows.map Grid.ofRows
private theorem box26369_10_gram50_right_eq : splitChild? row26369Orientation.signs box26369_10_gram36_right 0 0 4 7 (-70267208676881) true = box26369_10_gram50_right := by decide +kernel

private def box26369_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram50_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_10_gram51_run0 : Option (Grid 12) := box26369_10_gram51_run0Rows.map Grid.ofRows
private theorem box26369_10_gram51_run0_eq : (box26369_10_gram50_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_10_gram51_run0 := by decide +kernel

private theorem box26369_10_gram51_run : box26369_10_gram50_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_10_gram51_run0 :=
  box26369_10_gram51_run0_eq

private def box26369_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram51_run0 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box26369_10_gram51_left : Option (Grid 12) := box26369_10_gram51_leftRows.map Grid.ofRows
private theorem box26369_10_gram51_left_eq : splitChild? row26369Orientation.signs box26369_10_gram51_run0 0 0 0 7 (184920933208458) false = box26369_10_gram51_left := by decide +kernel

private def box26369_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram51_run0 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box26369_10_gram51_right : Option (Grid 12) := box26369_10_gram51_rightRows.map Grid.ofRows
private theorem box26369_10_gram51_right_eq : splitChild? row26369Orientation.signs box26369_10_gram51_run0 0 0 0 7 (184920933208458) true = box26369_10_gram51_right := by decide +kernel

private def box26369_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram51_left.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_10_gram52_run0 : Option (Grid 12) := box26369_10_gram52_run0Rows.map Grid.ofRows
private theorem box26369_10_gram52_run0_eq : (box26369_10_gram51_left.bind (run row26369Orientation.signs 1 0x7130)) = box26369_10_gram52_run0 := by decide +kernel

private theorem box26369_10_gram52_run : box26369_10_gram51_left.bind (run row26369Orientation.signs 1 0x7130) = box26369_10_gram52_run0 :=
  box26369_10_gram52_run0_eq

private def box26369_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram52_run0 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box26369_10_gram52_left : Option (Grid 12) := box26369_10_gram52_leftRows.map Grid.ofRows
private theorem box26369_10_gram52_left_eq : splitChild? row26369Orientation.signs box26369_10_gram52_run0 0 0 4 7 (-93197953583197) false = box26369_10_gram52_left := by decide +kernel

private def box26369_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram52_run0 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box26369_10_gram52_right : Option (Grid 12) := box26369_10_gram52_rightRows.map Grid.ofRows
private theorem box26369_10_gram52_right_eq : splitChild? row26369Orientation.signs box26369_10_gram52_run0 0 0 4 7 (-93197953583197) true = box26369_10_gram52_right := by decide +kernel

private def box26369_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram52_left.bind (run row26369Orientation.signs 27 0xa083a0438043a382a83284908270a4978097a087a395a074907480939072a932a387a3749274928382738073a4714270327073407140))).map Grid.toRows)
private def box26369_10_gram53_run0 : Option (Grid 12) := box26369_10_gram53_run0Rows.map Grid.ofRows
private theorem box26369_10_gram53_run0_eq : (box26369_10_gram52_left.bind (run row26369Orientation.signs 27 0xa083a0438043a382a83284908270a4978097a087a395a074907480939072a932a387a3749274928382738073a4714270327073407140)) = box26369_10_gram53_run0 := by decide +kernel

private theorem box26369_10_gram53_run : box26369_10_gram52_left.bind (run row26369Orientation.signs 27 0xa083a0438043a382a83284908270a4978097a087a395a074907480939072a932a387a3749274928382738073a4714270327073407140) = box26369_10_gram53_run0 :=
  box26369_10_gram53_run0_eq

def box26369_10_gram53 : Tree 12 := .close 27 0xa083a0438043a382a83284908270a4978097a087a395a074907480939072a932a387a3749274928382738073a4714270327073407140
private theorem box26369_10_gram53_checked : box26369_10_gram53.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram52_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram53_run (by decide +kernel)

private def box26369_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram52_right.bind (run row26369Orientation.signs 22 0x91a5a982a182a83221808270914091308097a395a374907480939072a932a497a387a3749283827332707340))).map Grid.toRows)
private def box26369_10_gram54_run0 : Option (Grid 12) := box26369_10_gram54_run0Rows.map Grid.ofRows
private theorem box26369_10_gram54_run0_eq : (box26369_10_gram52_right.bind (run row26369Orientation.signs 22 0x91a5a982a182a83221808270914091308097a395a374907480939072a932a497a387a3749283827332707340)) = box26369_10_gram54_run0 := by decide +kernel

private theorem box26369_10_gram54_run : box26369_10_gram52_right.bind (run row26369Orientation.signs 22 0x91a5a982a182a83221808270914091308097a395a374907480939072a932a497a387a3749283827332707340) = box26369_10_gram54_run0 :=
  box26369_10_gram54_run0_eq

def box26369_10_gram54 : Tree 12 := .close 22 0x91a5a982a182a83221808270914091308097a395a374907480939072a932a497a387a3749283827332707340
private theorem box26369_10_gram54_checked : box26369_10_gram54.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box26369_10_gram54_run (by decide +kernel)

def box26369_10_gram52 : Tree 12 := .split 1 0x7130 4 7 (-93197953583197) box26369_10_gram53 box26369_10_gram54
private theorem box26369_10_gram52_checked : box26369_10_gram52.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box26369_10_gram52_run box26369_10_gram52_left_eq box26369_10_gram52_right_eq box26369_10_gram53_checked box26369_10_gram54_checked

private def box26369_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram51_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320))).map Grid.toRows)
private def box26369_10_gram55_run0 : Option (Grid 12) := box26369_10_gram55_run0Rows.map Grid.ofRows
private theorem box26369_10_gram55_run0_eq : (box26369_10_gram51_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320)) = box26369_10_gram55_run0 := by decide +kernel

private theorem box26369_10_gram55_run : box26369_10_gram51_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320) = box26369_10_gram55_run0 :=
  box26369_10_gram55_run0_eq

private def box26369_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram55_run0 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box26369_10_gram55_left : Option (Grid 12) := box26369_10_gram55_leftRows.map Grid.ofRows
private theorem box26369_10_gram55_left_eq : splitChild? row26369Orientation.signs box26369_10_gram55_run0 0 0 4 7 (-93197953583197) false = box26369_10_gram55_left := by decide +kernel

private def box26369_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram55_run0 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box26369_10_gram55_right : Option (Grid 12) := box26369_10_gram55_rightRows.map Grid.ofRows
private theorem box26369_10_gram55_right_eq : splitChild? row26369Orientation.signs box26369_10_gram55_run0 0 0 4 7 (-93197953583197) true = box26369_10_gram55_right := by decide +kernel

private def box26369_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram55_left.bind (run row26369Orientation.signs 26 0xa953a982a382a8328271324021404297a395a3749283a932827121407130a4974297a387a3749274928382714270327073407140))).map Grid.toRows)
private def box26369_10_gram56_run0 : Option (Grid 12) := box26369_10_gram56_run0Rows.map Grid.ofRows
private theorem box26369_10_gram56_run0_eq : (box26369_10_gram55_left.bind (run row26369Orientation.signs 26 0xa953a982a382a8328271324021404297a395a3749283a932827121407130a4974297a387a3749274928382714270327073407140)) = box26369_10_gram56_run0 := by decide +kernel

private theorem box26369_10_gram56_run : box26369_10_gram55_left.bind (run row26369Orientation.signs 26 0xa953a982a382a8328271324021404297a395a3749283a932827121407130a4974297a387a3749274928382714270327073407140) = box26369_10_gram56_run0 :=
  box26369_10_gram56_run0_eq

def box26369_10_gram56 : Tree 12 := .close 26 0xa953a982a382a8328271324021404297a395a3749283a932827121407130a4974297a387a3749274928382714270327073407140
private theorem box26369_10_gram56_checked : box26369_10_gram56.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram56_run (by decide +kernel)

private def box26369_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram55_right.bind (run row26369Orientation.signs 27 0x714373a8a387a395a932a832827121404297a395a37492749283a982a382a8728271423121404297a3879283a8728271327073407140))).map Grid.toRows)
private def box26369_10_gram57_run0 : Option (Grid 12) := box26369_10_gram57_run0Rows.map Grid.ofRows
private theorem box26369_10_gram57_run0_eq : (box26369_10_gram55_right.bind (run row26369Orientation.signs 27 0x714373a8a387a395a932a832827121404297a395a37492749283a982a382a8728271423121404297a3879283a8728271327073407140)) = box26369_10_gram57_run0 := by decide +kernel

private theorem box26369_10_gram57_run : box26369_10_gram55_right.bind (run row26369Orientation.signs 27 0x714373a8a387a395a932a832827121404297a395a37492749283a982a382a8728271423121404297a3879283a8728271327073407140) = box26369_10_gram57_run0 :=
  box26369_10_gram57_run0_eq

def box26369_10_gram57 : Tree 12 := .close 27 0x714373a8a387a395a932a832827121404297a395a37492749283a982a382a8728271423121404297a3879283a8728271327073407140
private theorem box26369_10_gram57_checked : box26369_10_gram57.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box26369_10_gram57_run (by decide +kernel)

def box26369_10_gram55 : Tree 12 := .split 8 0x42318270713021308074327073407320 4 7 (-93197953583197) box26369_10_gram56 box26369_10_gram57
private theorem box26369_10_gram55_checked : box26369_10_gram55.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram55_run box26369_10_gram55_left_eq box26369_10_gram55_right_eq box26369_10_gram56_checked box26369_10_gram57_checked

def box26369_10_gram51 : Tree 12 := .split 1 0xa497 0 7 (184920933208458) box26369_10_gram52 box26369_10_gram55
private theorem box26369_10_gram51_checked : box26369_10_gram51.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box26369_10_gram51_run box26369_10_gram51_left_eq box26369_10_gram51_right_eq box26369_10_gram52_checked box26369_10_gram55_checked

private theorem box26369_10_gram58_run : box26369_10_gram50_right.bind (run row26369Orientation.signs 0 0x0) = box26369_10_gram50_right :=
  run_from_zero row26369Orientation.signs 0 box26369_10_gram50_right

private def box26369_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram50_right 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box26369_10_gram58_left : Option (Grid 12) := box26369_10_gram58_leftRows.map Grid.ofRows
private theorem box26369_10_gram58_left_eq : splitChild? row26369Orientation.signs box26369_10_gram50_right 0 0 0 7 (184920933208458) false = box26369_10_gram58_left := by decide +kernel

private def box26369_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram50_right 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box26369_10_gram58_right : Option (Grid 12) := box26369_10_gram58_rightRows.map Grid.ofRows
private theorem box26369_10_gram58_right_eq : splitChild? row26369Orientation.signs box26369_10_gram50_right 0 0 0 7 (184920933208458) true = box26369_10_gram58_right := by decide +kernel

private def box26369_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram58_left.bind (run row26369Orientation.signs 29 0x8093907292838270809390729283807282708093907292838270809390728072a38792838073a372827132707340214073418270427071407130))).map Grid.toRows)
private def box26369_10_gram59_run0 : Option (Grid 12) := box26369_10_gram59_run0Rows.map Grid.ofRows
private theorem box26369_10_gram59_run0_eq : (box26369_10_gram58_left.bind (run row26369Orientation.signs 29 0x8093907292838270809390729283807282708093907292838270809390728072a38792838073a372827132707340214073418270427071407130)) = box26369_10_gram59_run0 := by decide +kernel

private theorem box26369_10_gram59_run : box26369_10_gram58_left.bind (run row26369Orientation.signs 29 0x8093907292838270809390729283807282708093907292838270809390728072a38792838073a372827132707340214073418270427071407130) = box26369_10_gram59_run0 :=
  box26369_10_gram59_run0_eq

private def box26369_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram59_run0 0 0 4 7 (-47336463770566) false).map Grid.toRows)
private def box26369_10_gram59_left : Option (Grid 12) := box26369_10_gram59_leftRows.map Grid.ofRows
private theorem box26369_10_gram59_left_eq : splitChild? row26369Orientation.signs box26369_10_gram59_run0 0 0 4 7 (-47336463770566) false = box26369_10_gram59_left := by decide +kernel

private def box26369_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram59_run0 0 0 4 7 (-47336463770566) true).map Grid.toRows)
private def box26369_10_gram59_right : Option (Grid 12) := box26369_10_gram59_rightRows.map Grid.ofRows
private theorem box26369_10_gram59_right_eq : splitChild? row26369Orientation.signs box26369_10_gram59_run0 0 0 4 7 (-47336463770566) true = box26369_10_gram59_right := by decide +kernel

private def box26369_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram59_left.bind (run row26369Orientation.signs 32 0xa281a871827121808270a82081a7a19580938143a982a182a832827184902180914091308097a387a374a0749074809392839072a832a47182712140a497a387a0879283a182a372a932847182704270327073407140))).map Grid.toRows)
private def box26369_10_gram60_run0 : Option (Grid 12) := box26369_10_gram60_run0Rows.map Grid.ofRows
private theorem box26369_10_gram60_run0_eq : (box26369_10_gram59_left.bind (run row26369Orientation.signs 32 0xa281a871827121808270a82081a7a19580938143a982a182a832827184902180914091308097a387a374a0749074809392839072a832a47182712140a497a387a0879283a182a372a932847182704270327073407140)) = box26369_10_gram60_run0 := by decide +kernel

private def box26369_10_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram60_run0.bind (run row26369Orientation.signs 11 0xa281a871827121808270a82081a7a19580938143a982))).map Grid.toRows)
private def box26369_10_gram60_run32 : Option (Grid 12) := box26369_10_gram60_run32Rows.map Grid.ofRows
private theorem box26369_10_gram60_run32_eq : (box26369_10_gram60_run0.bind (run row26369Orientation.signs 11 0xa281a871827121808270a82081a7a19580938143a982)) = box26369_10_gram60_run32 := by decide +kernel

private theorem box26369_10_gram60_run : box26369_10_gram59_left.bind (run row26369Orientation.signs 43 0xa281a871827121808270a82081a7a19580938143a982a182a832827184902180914091308097a387a374a0749074809392839072a832a47182712140a497a387a0879283a182a372a932847182704270327073407140) = box26369_10_gram60_run32 :=
  run_from_eq row26369Orientation.signs 32 11 0xa281a871827121808270a82081a7a19580938143a982a182a832827184902180914091308097a387a374a0749074809392839072a832a47182712140a497a387a0879283a182a372a932847182704270327073407140 box26369_10_gram60_run0_eq (box26369_10_gram60_run32_eq)

def box26369_10_gram60 : Tree 12 := .close 43 0xa281a871827121808270a82081a7a19580938143a982a182a832827184902180914091308097a387a374a0749074809392839072a832a47182712140a497a387a0879283a182a372a932847182704270327073407140
private theorem box26369_10_gram60_checked : box26369_10_gram60.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram59_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram60_run (by decide +kernel)

private def box26369_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram59_right.bind (run row26369Orientation.signs 15 0x312032a8219791a5a395a982a182a8728271218082709274804384717140))).map Grid.toRows)
private def box26369_10_gram61_run0 : Option (Grid 12) := box26369_10_gram61_run0Rows.map Grid.ofRows
private theorem box26369_10_gram61_run0_eq : (box26369_10_gram59_right.bind (run row26369Orientation.signs 15 0x312032a8219791a5a395a982a182a8728271218082709274804384717140)) = box26369_10_gram61_run0 := by decide +kernel

private theorem box26369_10_gram61_run : box26369_10_gram59_right.bind (run row26369Orientation.signs 15 0x312032a8219791a5a395a982a182a8728271218082709274804384717140) = box26369_10_gram61_run0 :=
  box26369_10_gram61_run0_eq

def box26369_10_gram61 : Tree 12 := .close 15 0x312032a8219791a5a395a982a182a8728271218082709274804384717140
private theorem box26369_10_gram61_checked : box26369_10_gram61.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box26369_10_gram61_run (by decide +kernel)

def box26369_10_gram59 : Tree 12 := .split 29 0x8093907292838270809390729283807282708093907292838270809390728072a38792838073a372827132707340214073418270427071407130 4 7 (-47336463770566) box26369_10_gram60 box26369_10_gram61
private theorem box26369_10_gram59_checked : box26369_10_gram59.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box26369_10_gram59_run box26369_10_gram59_left_eq box26369_10_gram59_right_eq box26369_10_gram60_checked box26369_10_gram61_checked

private def box26369_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram58_right.bind (run row26369Orientation.signs 5 0x21303270734071307320))).map Grid.toRows)
private def box26369_10_gram62_run0 : Option (Grid 12) := box26369_10_gram62_run0Rows.map Grid.ofRows
private theorem box26369_10_gram62_run0_eq : (box26369_10_gram58_right.bind (run row26369Orientation.signs 5 0x21303270734071307320)) = box26369_10_gram62_run0 := by decide +kernel

private theorem box26369_10_gram62_run : box26369_10_gram58_right.bind (run row26369Orientation.signs 5 0x21303270734071307320) = box26369_10_gram62_run0 :=
  box26369_10_gram62_run0_eq

private def box26369_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram62_run0 0 0 4 7 (-47336463770566) false).map Grid.toRows)
private def box26369_10_gram62_left : Option (Grid 12) := box26369_10_gram62_leftRows.map Grid.ofRows
private theorem box26369_10_gram62_left_eq : splitChild? row26369Orientation.signs box26369_10_gram62_run0 0 0 4 7 (-47336463770566) false = box26369_10_gram62_left := by decide +kernel

private def box26369_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_10_gram62_run0 0 0 4 7 (-47336463770566) true).map Grid.toRows)
private def box26369_10_gram62_right : Option (Grid 12) := box26369_10_gram62_rightRows.map Grid.ofRows
private theorem box26369_10_gram62_right_eq : splitChild? row26369Orientation.signs box26369_10_gram62_run0 0 0 4 7 (-47336463770566) true = box26369_10_gram62_right := by decide +kernel

private def box26369_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram62_left.bind (run row26369Orientation.signs 21 0xa953a940a430a387a087a0749072a832a471a497a387a39592838073a982a37280728271327073407140))).map Grid.toRows)
private def box26369_10_gram63_run0 : Option (Grid 12) := box26369_10_gram63_run0Rows.map Grid.ofRows
private theorem box26369_10_gram63_run0_eq : (box26369_10_gram62_left.bind (run row26369Orientation.signs 21 0xa953a940a430a387a087a0749072a832a471a497a387a39592838073a982a37280728271327073407140)) = box26369_10_gram63_run0 := by decide +kernel

private theorem box26369_10_gram63_run : box26369_10_gram62_left.bind (run row26369Orientation.signs 21 0xa953a940a430a387a087a0749072a832a471a497a387a39592838073a982a37280728271327073407140) = box26369_10_gram63_run0 :=
  box26369_10_gram63_run0_eq

def box26369_10_gram63 : Tree 12 := .close 21 0xa953a940a430a387a087a0749072a832a471a497a387a39592838073a982a37280728271327073407140
private theorem box26369_10_gram63_checked : box26369_10_gram63.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box26369_10_gram63_run (by decide +kernel)

private def box26369_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_10_gram62_right.bind (run row26369Orientation.signs 21 0xa983a953a98282712180a387a3958043a982a832a387a39592838073a982a37280728471827173407140))).map Grid.toRows)
private def box26369_10_gram64_run0 : Option (Grid 12) := box26369_10_gram64_run0Rows.map Grid.ofRows
private theorem box26369_10_gram64_run0_eq : (box26369_10_gram62_right.bind (run row26369Orientation.signs 21 0xa983a953a98282712180a387a3958043a982a832a387a39592838073a982a37280728471827173407140)) = box26369_10_gram64_run0 := by decide +kernel

private theorem box26369_10_gram64_run : box26369_10_gram62_right.bind (run row26369Orientation.signs 21 0xa983a953a98282712180a387a3958043a982a832a387a39592838073a982a37280728471827173407140) = box26369_10_gram64_run0 :=
  box26369_10_gram64_run0_eq

def box26369_10_gram64 : Tree 12 := .close 21 0xa983a953a98282712180a387a3958043a982a832a387a39592838073a982a37280728471827173407140
private theorem box26369_10_gram64_checked : box26369_10_gram64.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box26369_10_gram64_run (by decide +kernel)

def box26369_10_gram62 : Tree 12 := .split 5 0x21303270734071307320 4 7 (-47336463770566) box26369_10_gram63 box26369_10_gram64
private theorem box26369_10_gram62_checked : box26369_10_gram62.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram58_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram62_run box26369_10_gram62_left_eq box26369_10_gram62_right_eq box26369_10_gram63_checked box26369_10_gram64_checked

def box26369_10_gram58 : Tree 12 := .split 0 0x0 0 7 (184920933208458) box26369_10_gram59 box26369_10_gram62
private theorem box26369_10_gram58_checked : box26369_10_gram58.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram58_run box26369_10_gram58_left_eq box26369_10_gram58_right_eq box26369_10_gram59_checked box26369_10_gram62_checked

def box26369_10_gram50 : Tree 12 := .split 0 0x0 4 7 (-70267208676881) box26369_10_gram51 box26369_10_gram58
private theorem box26369_10_gram50_checked : box26369_10_gram50.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram50_run box26369_10_gram50_left_eq box26369_10_gram50_right_eq box26369_10_gram51_checked box26369_10_gram58_checked

def box26369_10_gram36 : Tree 12 := .split 0 0x0 0 7 (161990188302143) box26369_10_gram37 box26369_10_gram50
private theorem box26369_10_gram36_checked : box26369_10_gram36.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram36_run box26369_10_gram36_left_eq box26369_10_gram36_right_eq box26369_10_gram37_checked box26369_10_gram50_checked

def box26369_10_gram20 : Tree 12 := .split 0 0x0 4 7 (-116128698489512) box26369_10_gram21 box26369_10_gram36
private theorem box26369_10_gram20_checked : box26369_10_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_10_gram20_run box26369_10_gram20_left_eq box26369_10_gram20_right_eq box26369_10_gram21_checked box26369_10_gram36_checked

def box26369_10_gram0 : Tree 12 := .split 6 0x549391539043a8b242312160 0 7 (116128698489512) box26369_10_gram1 box26369_10_gram20
private theorem box26369_10_gram0_checked : box26369_10_gram0.checkToFrom row26369Orientation.signs (fun _ => false) box26369_10_start = true :=
  Tree.checkToFrom_split_eq box26369_10_gram0_run box26369_10_gram0_left_eq box26369_10_gram0_right_eq box26369_10_gram1_checked box26369_10_gram20_checked

def box26369_10 : CoherenceTree 12 := .box box26369_10_gram0

theorem box26369_10_checked : box26369_10.withAngles row26369Pattern row26369Orientation.signs row26369Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26369Pattern) (s := row26369Orientation.signs) (cuts := row26369Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box26369_10_gram0)
    box26369_10_start_eq box26369_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
