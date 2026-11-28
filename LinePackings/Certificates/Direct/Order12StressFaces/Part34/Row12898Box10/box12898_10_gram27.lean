module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box10.Bounds

/-! # Gram checks for row 12898 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12898_10_gram27_run : box12898_10_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_10_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_10_gram1_right

private def box12898_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram1_right 0 0 6 7 (70267208676881) false).map Grid.toRows)
private def box12898_10_gram27_left : Option (Grid 12) := box12898_10_gram27_leftRows.map Grid.ofRows
private theorem box12898_10_gram27_left_eq : splitChild? row12898Orientation.signs box12898_10_gram1_right 0 0 6 7 (70267208676881) false = box12898_10_gram27_left := by decide +kernel

private def box12898_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram1_right 0 0 6 7 (70267208676881) true).map Grid.toRows)
private def box12898_10_gram27_right : Option (Grid 12) := box12898_10_gram27_rightRows.map Grid.ofRows
private theorem box12898_10_gram27_right_eq : splitChild? row12898Orientation.signs box12898_10_gram1_right 0 0 6 7 (70267208676881) true = box12898_10_gram27_right := by decide +kernel

private theorem box12898_10_gram28_run : box12898_10_gram27_left.bind (run row12898Orientation.signs 0 0x0) = box12898_10_gram27_left :=
  run_from_zero row12898Orientation.signs 0 box12898_10_gram27_left

private def box12898_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram27_left 0 0 7 8 (161293030364916) false).map Grid.toRows)
private def box12898_10_gram28_left : Option (Grid 12) := box12898_10_gram28_leftRows.map Grid.ofRows
private theorem box12898_10_gram28_left_eq : splitChild? row12898Orientation.signs box12898_10_gram27_left 0 0 7 8 (161293030364916) false = box12898_10_gram28_left := by decide +kernel

private def box12898_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram27_left 0 0 7 8 (161293030364916) true).map Grid.toRows)
private def box12898_10_gram28_right : Option (Grid 12) := box12898_10_gram28_rightRows.map Grid.ofRows
private theorem box12898_10_gram28_right_eq : splitChild? row12898Orientation.signs box12898_10_gram27_left 0 0 7 8 (161293030364916) true = box12898_10_gram28_right := by decide +kernel

private def box12898_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram28_left.bind (run row12898Orientation.signs 1 0x8173))).map Grid.toRows)
private def box12898_10_gram29_run0 : Option (Grid 12) := box12898_10_gram29_run0Rows.map Grid.ofRows
private theorem box12898_10_gram29_run0_eq : (box12898_10_gram28_left.bind (run row12898Orientation.signs 1 0x8173)) = box12898_10_gram29_run0 := by decide +kernel

private theorem box12898_10_gram29_run : box12898_10_gram28_left.bind (run row12898Orientation.signs 1 0x8173) = box12898_10_gram29_run0 :=
  box12898_10_gram29_run0_eq

private def box12898_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram29_run0 0 0 6 7 (47336463770565) false).map Grid.toRows)
private def box12898_10_gram29_left : Option (Grid 12) := box12898_10_gram29_leftRows.map Grid.ofRows
private theorem box12898_10_gram29_left_eq : splitChild? row12898Orientation.signs box12898_10_gram29_run0 0 0 6 7 (47336463770565) false = box12898_10_gram29_left := by decide +kernel

private def box12898_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram29_run0 0 0 6 7 (47336463770565) true).map Grid.toRows)
private def box12898_10_gram29_right : Option (Grid 12) := box12898_10_gram29_rightRows.map Grid.ofRows
private theorem box12898_10_gram29_right_eq : splitChild? row12898Orientation.signs box12898_10_gram29_run0 0 0 6 7 (47336463770565) true = box12898_10_gram29_right := by decide +kernel

private theorem box12898_10_gram30_run : box12898_10_gram29_left.bind (run row12898Orientation.signs 0 0x0) = box12898_10_gram29_left :=
  run_from_zero row12898Orientation.signs 0 box12898_10_gram29_left

private def box12898_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram29_left 0 0 7 8 (139177222037487) false).map Grid.toRows)
private def box12898_10_gram30_left : Option (Grid 12) := box12898_10_gram30_leftRows.map Grid.ofRows
private theorem box12898_10_gram30_left_eq : splitChild? row12898Orientation.signs box12898_10_gram29_left 0 0 7 8 (139177222037487) false = box12898_10_gram30_left := by decide +kernel

private def box12898_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram29_left 0 0 7 8 (139177222037487) true).map Grid.toRows)
private def box12898_10_gram30_right : Option (Grid 12) := box12898_10_gram30_rightRows.map Grid.ofRows
private theorem box12898_10_gram30_right_eq : splitChild? row12898Orientation.signs box12898_10_gram29_left 0 0 7 8 (139177222037487) true = box12898_10_gram30_right := by decide +kernel

private def box12898_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram30_left.bind (run row12898Orientation.signs 4 0x978393b8b3877083))).map Grid.toRows)
private def box12898_10_gram31_run0 : Option (Grid 12) := box12898_10_gram31_run0Rows.map Grid.ofRows
private theorem box12898_10_gram31_run0_eq : (box12898_10_gram30_left.bind (run row12898Orientation.signs 4 0x978393b8b3877083)) = box12898_10_gram31_run0 := by decide +kernel

private theorem box12898_10_gram31_run : box12898_10_gram30_left.bind (run row12898Orientation.signs 4 0x978393b8b3877083) = box12898_10_gram31_run0 :=
  box12898_10_gram31_run0_eq

private def box12898_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram31_run0 0 0 6 7 (35871091317407) false).map Grid.toRows)
private def box12898_10_gram31_left : Option (Grid 12) := box12898_10_gram31_leftRows.map Grid.ofRows
private theorem box12898_10_gram31_left_eq : splitChild? row12898Orientation.signs box12898_10_gram31_run0 0 0 6 7 (35871091317407) false = box12898_10_gram31_left := by decide +kernel

private def box12898_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram31_run0 0 0 6 7 (35871091317407) true).map Grid.toRows)
private def box12898_10_gram31_right : Option (Grid 12) := box12898_10_gram31_rightRows.map Grid.ofRows
private theorem box12898_10_gram31_right_eq : splitChild? row12898Orientation.signs box12898_10_gram31_run0 0 0 6 7 (35871091317407) true = box12898_10_gram31_right := by decide +kernel

private def box12898_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram31_left.bind (run row12898Orientation.signs 32 0x95323291932121305320321050b99276327691762176b07372637163903121303210619791762176619464a3726370633260213053b960b864988496a37693769176619464a391726172b0626032326072b963b8649853b760878496a37664a3b673b07372637063613075b963b8b6879786a376b673))).map Grid.toRows)
private def box12898_10_gram32_run0 : Option (Grid 12) := box12898_10_gram32_run0Rows.map Grid.ofRows
private theorem box12898_10_gram32_run0_eq : (box12898_10_gram31_left.bind (run row12898Orientation.signs 32 0x95323291932121305320321050b99276327691762176b07372637163903121303210619791762176619464a3726370633260213053b960b864988496a37693769176619464a391726172b0626032326072b963b8649853b760878496a37664a3b673b07372637063613075b963b8b6879786a376b673)) = box12898_10_gram32_run0 := by decide +kernel

private def box12898_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram32_run0.bind (run row12898Orientation.signs 27 0x95323291932121305320321050b99276327691762176b07372637163903121303210619791762176619464a3726370633260213053b9))).map Grid.toRows)
private def box12898_10_gram32_run32 : Option (Grid 12) := box12898_10_gram32_run32Rows.map Grid.ofRows
private theorem box12898_10_gram32_run32_eq : (box12898_10_gram32_run0.bind (run row12898Orientation.signs 27 0x95323291932121305320321050b99276327691762176b07372637163903121303210619791762176619464a3726370633260213053b9)) = box12898_10_gram32_run32 := by decide +kernel

private theorem box12898_10_gram32_run : box12898_10_gram31_left.bind (run row12898Orientation.signs 59 0x95323291932121305320321050b99276327691762176b07372637163903121303210619791762176619464a3726370633260213053b960b864988496a37693769176619464a391726172b0626032326072b963b8649853b760878496a37664a3b673b07372637063613075b963b8b6879786a376b673) = box12898_10_gram32_run32 :=
  run_from_eq row12898Orientation.signs 32 27 0x95323291932121305320321050b99276327691762176b07372637163903121303210619791762176619464a3726370633260213053b960b864988496a37693769176619464a391726172b0626032326072b963b8649853b760878496a37664a3b673b07372637063613075b963b8b6879786a376b673 box12898_10_gram32_run0_eq (box12898_10_gram32_run32_eq)

def box12898_10_gram32 : Tree 12 := .close 59 0x95323291932121305320321050b99276327691762176b07372637163903121303210619791762176619464a3726370633260213053b960b864988496a37693769176619464a391726172b0626032326072b963b8649853b760878496a37664a3b673b07372637063613075b963b8b6879786a376b673
private theorem box12898_10_gram32_checked : box12898_10_gram32.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram32_run (by decide +kernel)

private def box12898_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram31_right.bind (run row12898Orientation.signs 1 0xb673))).map Grid.toRows)
private def box12898_10_gram33_run0 : Option (Grid 12) := box12898_10_gram33_run0Rows.map Grid.ofRows
private theorem box12898_10_gram33_run0_eq : (box12898_10_gram31_right.bind (run row12898Orientation.signs 1 0xb673)) = box12898_10_gram33_run0 := by decide +kernel

private theorem box12898_10_gram33_run : box12898_10_gram31_right.bind (run row12898Orientation.signs 1 0xb673) = box12898_10_gram33_run0 :=
  box12898_10_gram33_run0_eq

private def box12898_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram33_run0 0 0 7 8 (128119317873772) false).map Grid.toRows)
private def box12898_10_gram33_left : Option (Grid 12) := box12898_10_gram33_leftRows.map Grid.ofRows
private theorem box12898_10_gram33_left_eq : splitChild? row12898Orientation.signs box12898_10_gram33_run0 0 0 7 8 (128119317873772) false = box12898_10_gram33_left := by decide +kernel

private def box12898_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram33_run0 0 0 7 8 (128119317873772) true).map Grid.toRows)
private def box12898_10_gram33_right : Option (Grid 12) := box12898_10_gram33_rightRows.map Grid.ofRows
private theorem box12898_10_gram33_right_eq : splitChild? row12898Orientation.signs box12898_10_gram33_run0 0 0 7 8 (128119317873772) true = box12898_10_gram33_right := by decide +kernel

private def box12898_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram33_left.bind (run row12898Orientation.signs 12 0x3120219797a6a97692763276726372b963b8b687b3879786))).map Grid.toRows)
private def box12898_10_gram34_run0 : Option (Grid 12) := box12898_10_gram34_run0Rows.map Grid.ofRows
private theorem box12898_10_gram34_run0_eq : (box12898_10_gram33_left.bind (run row12898Orientation.signs 12 0x3120219797a6a97692763276726372b963b8b687b3879786)) = box12898_10_gram34_run0 := by decide +kernel

private theorem box12898_10_gram34_run : box12898_10_gram33_left.bind (run row12898Orientation.signs 12 0x3120219797a6a97692763276726372b963b8b687b3879786) = box12898_10_gram34_run0 :=
  box12898_10_gram34_run0_eq

def box12898_10_gram34 : Tree 12 := .close 12 0x3120219797a6a97692763276726372b963b8b687b3879786
private theorem box12898_10_gram34_checked : box12898_10_gram34.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram34_run (by decide +kernel)

private def box12898_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram33_right.bind (run row12898Orientation.signs 16 0xb263b2535362321053b953b765972197726375b972b963b893b7b687b3879786))).map Grid.toRows)
private def box12898_10_gram35_run0 : Option (Grid 12) := box12898_10_gram35_run0Rows.map Grid.ofRows
private theorem box12898_10_gram35_run0_eq : (box12898_10_gram33_right.bind (run row12898Orientation.signs 16 0xb263b2535362321053b953b765972197726375b972b963b893b7b687b3879786)) = box12898_10_gram35_run0 := by decide +kernel

private theorem box12898_10_gram35_run : box12898_10_gram33_right.bind (run row12898Orientation.signs 16 0xb263b2535362321053b953b765972197726375b972b963b893b7b687b3879786) = box12898_10_gram35_run0 :=
  box12898_10_gram35_run0_eq

def box12898_10_gram35 : Tree 12 := .close 16 0xb263b2535362321053b953b765972197726375b972b963b893b7b687b3879786
private theorem box12898_10_gram35_checked : box12898_10_gram35.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram35_run (by decide +kernel)

def box12898_10_gram33 : Tree 12 := .split 1 0xb673 7 8 (128119317873772) box12898_10_gram34 box12898_10_gram35
private theorem box12898_10_gram33_checked : box12898_10_gram33.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram33_run box12898_10_gram33_left_eq box12898_10_gram33_right_eq box12898_10_gram34_checked box12898_10_gram35_checked

def box12898_10_gram31 : Tree 12 := .split 4 0x978393b8b3877083 6 7 (35871091317407) box12898_10_gram32 box12898_10_gram33
private theorem box12898_10_gram31_checked : box12898_10_gram31.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram31_run box12898_10_gram31_left_eq box12898_10_gram31_right_eq box12898_10_gram32_checked box12898_10_gram33_checked

private def box12898_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram30_right.bind (run row12898Orientation.signs 3 0x978393b8b387))).map Grid.toRows)
private def box12898_10_gram36_run0 : Option (Grid 12) := box12898_10_gram36_run0Rows.map Grid.ofRows
private theorem box12898_10_gram36_run0_eq : (box12898_10_gram30_right.bind (run row12898Orientation.signs 3 0x978393b8b387)) = box12898_10_gram36_run0 := by decide +kernel

private theorem box12898_10_gram36_run : box12898_10_gram30_right.bind (run row12898Orientation.signs 3 0x978393b8b387) = box12898_10_gram36_run0 :=
  box12898_10_gram36_run0_eq

private def box12898_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram36_run0 0 0 6 7 (35871091317407) false).map Grid.toRows)
private def box12898_10_gram36_left : Option (Grid 12) := box12898_10_gram36_leftRows.map Grid.ofRows
private theorem box12898_10_gram36_left_eq : splitChild? row12898Orientation.signs box12898_10_gram36_run0 0 0 6 7 (35871091317407) false = box12898_10_gram36_left := by decide +kernel

private def box12898_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram36_run0 0 0 6 7 (35871091317407) true).map Grid.toRows)
private def box12898_10_gram36_right : Option (Grid 12) := box12898_10_gram36_rightRows.map Grid.ofRows
private theorem box12898_10_gram36_right_eq : splitChild? row12898Orientation.signs box12898_10_gram36_run0 0 0 6 7 (35871091317407) true = box12898_10_gram36_right := by decide +kernel

private def box12898_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram36_left.bind (run row12898Orientation.signs 23 0x72b964988496937691766194978364988496937691766194978364988496937664a3917272b961a772a69786a376))).map Grid.toRows)
private def box12898_10_gram37_run0 : Option (Grid 12) := box12898_10_gram37_run0Rows.map Grid.ofRows
private theorem box12898_10_gram37_run0_eq : (box12898_10_gram36_left.bind (run row12898Orientation.signs 23 0x72b964988496937691766194978364988496937691766194978364988496937664a3917272b961a772a69786a376)) = box12898_10_gram37_run0 := by decide +kernel

private theorem box12898_10_gram37_run : box12898_10_gram36_left.bind (run row12898Orientation.signs 23 0x72b964988496937691766194978364988496937691766194978364988496937664a3917272b961a772a69786a376) = box12898_10_gram37_run0 :=
  box12898_10_gram37_run0_eq

private def box12898_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram37_run0 0 0 7 8 (150235126201201) false).map Grid.toRows)
private def box12898_10_gram37_left : Option (Grid 12) := box12898_10_gram37_leftRows.map Grid.ofRows
private theorem box12898_10_gram37_left_eq : splitChild? row12898Orientation.signs box12898_10_gram37_run0 0 0 7 8 (150235126201201) false = box12898_10_gram37_left := by decide +kernel

private def box12898_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram37_run0 0 0 7 8 (150235126201201) true).map Grid.toRows)
private def box12898_10_gram37_right : Option (Grid 12) := box12898_10_gram37_rightRows.map Grid.ofRows
private theorem box12898_10_gram37_right_eq : splitChild? row12898Orientation.signs box12898_10_gram37_run0 0 0 7 8 (150235126201201) true = box12898_10_gram37_right := by decide +kernel

private def box12898_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram37_left.bind (run row12898Orientation.signs 11 0x32b7b2877286327682737263321072b9219763879786))).map Grid.toRows)
private def box12898_10_gram38_run0 : Option (Grid 12) := box12898_10_gram38_run0Rows.map Grid.ofRows
private theorem box12898_10_gram38_run0_eq : (box12898_10_gram37_left.bind (run row12898Orientation.signs 11 0x32b7b2877286327682737263321072b9219763879786)) = box12898_10_gram38_run0 := by decide +kernel

private theorem box12898_10_gram38_run : box12898_10_gram37_left.bind (run row12898Orientation.signs 11 0x32b7b2877286327682737263321072b9219763879786) = box12898_10_gram38_run0 :=
  box12898_10_gram38_run0_eq

def box12898_10_gram38 : Tree 12 := .close 11 0x32b7b2877286327682737263321072b9219763879786
private theorem box12898_10_gram38_checked : box12898_10_gram38.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram38_run (by decide +kernel)

private def box12898_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram37_right.bind (run row12898Orientation.signs 11 0x3120327621767263321072b961972197978661949783))).map Grid.toRows)
private def box12898_10_gram39_run0 : Option (Grid 12) := box12898_10_gram39_run0Rows.map Grid.ofRows
private theorem box12898_10_gram39_run0_eq : (box12898_10_gram37_right.bind (run row12898Orientation.signs 11 0x3120327621767263321072b961972197978661949783)) = box12898_10_gram39_run0 := by decide +kernel

private theorem box12898_10_gram39_run : box12898_10_gram37_right.bind (run row12898Orientation.signs 11 0x3120327621767263321072b961972197978661949783) = box12898_10_gram39_run0 :=
  box12898_10_gram39_run0_eq

def box12898_10_gram39 : Tree 12 := .close 11 0x3120327621767263321072b961972197978661949783
private theorem box12898_10_gram39_checked : box12898_10_gram39.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram39_run (by decide +kernel)

def box12898_10_gram37 : Tree 12 := .split 23 0x72b964988496937691766194978364988496937691766194978364988496937664a3917272b961a772a69786a376 7 8 (150235126201201) box12898_10_gram38 box12898_10_gram39
private theorem box12898_10_gram37_checked : box12898_10_gram37.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram37_run box12898_10_gram37_left_eq box12898_10_gram37_right_eq box12898_10_gram38_checked box12898_10_gram39_checked

private def box12898_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram36_right.bind (run row12898Orientation.signs 2 0x72a69786))).map Grid.toRows)
private def box12898_10_gram40_run0 : Option (Grid 12) := box12898_10_gram40_run0Rows.map Grid.ofRows
private theorem box12898_10_gram40_run0_eq : (box12898_10_gram36_right.bind (run row12898Orientation.signs 2 0x72a69786)) = box12898_10_gram40_run0 := by decide +kernel

private theorem box12898_10_gram40_run : box12898_10_gram36_right.bind (run row12898Orientation.signs 2 0x72a69786) = box12898_10_gram40_run0 :=
  box12898_10_gram40_run0_eq

private def box12898_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram40_run0 0 0 7 8 (150235126201201) false).map Grid.toRows)
private def box12898_10_gram40_left : Option (Grid 12) := box12898_10_gram40_leftRows.map Grid.ofRows
private theorem box12898_10_gram40_left_eq : splitChild? row12898Orientation.signs box12898_10_gram40_run0 0 0 7 8 (150235126201201) false = box12898_10_gram40_left := by decide +kernel

private def box12898_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram40_run0 0 0 7 8 (150235126201201) true).map Grid.toRows)
private def box12898_10_gram40_right : Option (Grid 12) := box12898_10_gram40_rightRows.map Grid.ofRows
private theorem box12898_10_gram40_right_eq : splitChild? row12898Orientation.signs box12898_10_gram40_run0 0 0 7 8 (150235126201201) true = box12898_10_gram40_right := by decide +kernel

private def box12898_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram40_left.bind (run row12898Orientation.signs 15 0x3120219792767263321021977263321072b921979786978372b993769783))).map Grid.toRows)
private def box12898_10_gram41_run0 : Option (Grid 12) := box12898_10_gram41_run0Rows.map Grid.ofRows
private theorem box12898_10_gram41_run0_eq : (box12898_10_gram40_left.bind (run row12898Orientation.signs 15 0x3120219792767263321021977263321072b921979786978372b993769783)) = box12898_10_gram41_run0 := by decide +kernel

private theorem box12898_10_gram41_run : box12898_10_gram40_left.bind (run row12898Orientation.signs 15 0x3120219792767263321021977263321072b921979786978372b993769783) = box12898_10_gram41_run0 :=
  box12898_10_gram41_run0_eq

def box12898_10_gram41 : Tree 12 := .close 15 0x3120219792767263321021977263321072b921979786978372b993769783
private theorem box12898_10_gram41_checked : box12898_10_gram41.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram41_run (by decide +kernel)

private def box12898_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram40_right.bind (run row12898Orientation.signs 14 0x312021979276726332102197726332102197978372b993b7b3879786))).map Grid.toRows)
private def box12898_10_gram42_run0 : Option (Grid 12) := box12898_10_gram42_run0Rows.map Grid.ofRows
private theorem box12898_10_gram42_run0_eq : (box12898_10_gram40_right.bind (run row12898Orientation.signs 14 0x312021979276726332102197726332102197978372b993b7b3879786)) = box12898_10_gram42_run0 := by decide +kernel

private theorem box12898_10_gram42_run : box12898_10_gram40_right.bind (run row12898Orientation.signs 14 0x312021979276726332102197726332102197978372b993b7b3879786) = box12898_10_gram42_run0 :=
  box12898_10_gram42_run0_eq

def box12898_10_gram42 : Tree 12 := .close 14 0x312021979276726332102197726332102197978372b993b7b3879786
private theorem box12898_10_gram42_checked : box12898_10_gram42.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram42_run (by decide +kernel)

def box12898_10_gram40 : Tree 12 := .split 2 0x72a69786 7 8 (150235126201201) box12898_10_gram41 box12898_10_gram42
private theorem box12898_10_gram40_checked : box12898_10_gram40.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram40_run box12898_10_gram40_left_eq box12898_10_gram40_right_eq box12898_10_gram41_checked box12898_10_gram42_checked

def box12898_10_gram36 : Tree 12 := .split 3 0x978393b8b387 6 7 (35871091317407) box12898_10_gram37 box12898_10_gram40
private theorem box12898_10_gram36_checked : box12898_10_gram36.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram36_run box12898_10_gram36_left_eq box12898_10_gram36_right_eq box12898_10_gram37_checked box12898_10_gram40_checked

def box12898_10_gram30 : Tree 12 := .split 0 0x0 7 8 (139177222037487) box12898_10_gram31 box12898_10_gram36
private theorem box12898_10_gram30_checked : box12898_10_gram30.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram30_run box12898_10_gram30_left_eq box12898_10_gram30_right_eq box12898_10_gram31_checked box12898_10_gram36_checked

private theorem box12898_10_gram43_run : box12898_10_gram29_right.bind (run row12898Orientation.signs 0 0x0) = box12898_10_gram29_right :=
  run_from_zero row12898Orientation.signs 0 box12898_10_gram29_right

private def box12898_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram29_right 0 0 7 8 (139177222037487) false).map Grid.toRows)
private def box12898_10_gram43_left : Option (Grid 12) := box12898_10_gram43_leftRows.map Grid.ofRows
private theorem box12898_10_gram43_left_eq : splitChild? row12898Orientation.signs box12898_10_gram29_right 0 0 7 8 (139177222037487) false = box12898_10_gram43_left := by decide +kernel

private def box12898_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram29_right 0 0 7 8 (139177222037487) true).map Grid.toRows)
private def box12898_10_gram43_right : Option (Grid 12) := box12898_10_gram43_rightRows.map Grid.ofRows
private theorem box12898_10_gram43_right_eq : splitChild? row12898Orientation.signs box12898_10_gram29_right 0 0 7 8 (139177222037487) true = box12898_10_gram43_right := by decide +kernel

private def box12898_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram43_left.bind (run row12898Orientation.signs 3 0xb183b3878173))).map Grid.toRows)
private def box12898_10_gram44_run0 : Option (Grid 12) := box12898_10_gram44_run0Rows.map Grid.ofRows
private theorem box12898_10_gram44_run0_eq : (box12898_10_gram43_left.bind (run row12898Orientation.signs 3 0xb183b3878173)) = box12898_10_gram44_run0 := by decide +kernel

private theorem box12898_10_gram44_run : box12898_10_gram43_left.bind (run row12898Orientation.signs 3 0xb183b3878173) = box12898_10_gram44_run0 :=
  box12898_10_gram44_run0_eq

private def box12898_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram44_run0 0 0 6 7 (58801836223723) false).map Grid.toRows)
private def box12898_10_gram44_left : Option (Grid 12) := box12898_10_gram44_leftRows.map Grid.ofRows
private theorem box12898_10_gram44_left_eq : splitChild? row12898Orientation.signs box12898_10_gram44_run0 0 0 6 7 (58801836223723) false = box12898_10_gram44_left := by decide +kernel

private def box12898_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram44_run0 0 0 6 7 (58801836223723) true).map Grid.toRows)
private def box12898_10_gram44_right : Option (Grid 12) := box12898_10_gram44_rightRows.map Grid.ofRows
private theorem box12898_10_gram44_right_eq : splitChild? row12898Orientation.signs box12898_10_gram44_run0 0 0 6 7 (58801836223723) true = box12898_10_gram44_right := by decide +kernel

private theorem box12898_10_gram45_run : box12898_10_gram44_left.bind (run row12898Orientation.signs 0 0x0) = box12898_10_gram44_left :=
  run_from_zero row12898Orientation.signs 0 box12898_10_gram44_left

private def box12898_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram44_left 0 0 7 8 (128119317873772) false).map Grid.toRows)
private def box12898_10_gram45_left : Option (Grid 12) := box12898_10_gram45_leftRows.map Grid.ofRows
private theorem box12898_10_gram45_left_eq : splitChild? row12898Orientation.signs box12898_10_gram44_left 0 0 7 8 (128119317873772) false = box12898_10_gram45_left := by decide +kernel

private def box12898_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram44_left 0 0 7 8 (128119317873772) true).map Grid.toRows)
private def box12898_10_gram45_right : Option (Grid 12) := box12898_10_gram45_rightRows.map Grid.ofRows
private theorem box12898_10_gram45_right_eq : splitChild? row12898Orientation.signs box12898_10_gram44_left 0 0 7 8 (128119317873772) true = box12898_10_gram45_right := by decide +kernel

private def box12898_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram45_left.bind (run row12898Orientation.signs 24 0xb263b2535362321053b993b753b76597219797a6b986a976937692767295726375b963b8b68797869783b67393b8b387))).map Grid.toRows)
private def box12898_10_gram46_run0 : Option (Grid 12) := box12898_10_gram46_run0Rows.map Grid.ofRows
private theorem box12898_10_gram46_run0_eq : (box12898_10_gram45_left.bind (run row12898Orientation.signs 24 0xb263b2535362321053b993b753b76597219797a6b986a976937692767295726375b963b8b68797869783b67393b8b387)) = box12898_10_gram46_run0 := by decide +kernel

private theorem box12898_10_gram46_run : box12898_10_gram45_left.bind (run row12898Orientation.signs 24 0xb263b2535362321053b993b753b76597219797a6b986a976937692767295726375b963b8b68797869783b67393b8b387) = box12898_10_gram46_run0 :=
  box12898_10_gram46_run0_eq

def box12898_10_gram46 : Tree 12 := .close 24 0xb263b2535362321053b993b753b76597219797a6b986a976937692767295726375b963b8b68797869783b67393b8b387
private theorem box12898_10_gram46_checked : box12898_10_gram46.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram46_run (by decide +kernel)

private def box12898_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram45_right.bind (run row12898Orientation.signs 8 0x72b9978697839376978393b7b3879786))).map Grid.toRows)
private def box12898_10_gram47_run0 : Option (Grid 12) := box12898_10_gram47_run0Rows.map Grid.ofRows
private theorem box12898_10_gram47_run0_eq : (box12898_10_gram45_right.bind (run row12898Orientation.signs 8 0x72b9978697839376978393b7b3879786)) = box12898_10_gram47_run0 := by decide +kernel

private theorem box12898_10_gram47_run : box12898_10_gram45_right.bind (run row12898Orientation.signs 8 0x72b9978697839376978393b7b3879786) = box12898_10_gram47_run0 :=
  box12898_10_gram47_run0_eq

private def box12898_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram47_run0 0 0 6 7 (53069149997144) false).map Grid.toRows)
private def box12898_10_gram47_left : Option (Grid 12) := box12898_10_gram47_leftRows.map Grid.ofRows
private theorem box12898_10_gram47_left_eq : splitChild? row12898Orientation.signs box12898_10_gram47_run0 0 0 6 7 (53069149997144) false = box12898_10_gram47_left := by decide +kernel

private def box12898_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram47_run0 0 0 6 7 (53069149997144) true).map Grid.toRows)
private def box12898_10_gram47_right : Option (Grid 12) := box12898_10_gram47_rightRows.map Grid.ofRows
private theorem box12898_10_gram47_right_eq : splitChild? row12898Orientation.signs box12898_10_gram47_run0 0 0 6 7 (53069149997144) true = box12898_10_gram47_right := by decide +kernel

private def box12898_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram47_left.bind (run row12898Orientation.signs 13 0x3210219792763276729572632130321075b92197638772a69786))).map Grid.toRows)
private def box12898_10_gram48_run0 : Option (Grid 12) := box12898_10_gram48_run0Rows.map Grid.ofRows
private theorem box12898_10_gram48_run0_eq : (box12898_10_gram47_left.bind (run row12898Orientation.signs 13 0x3210219792763276729572632130321075b92197638772a69786)) = box12898_10_gram48_run0 := by decide +kernel

private theorem box12898_10_gram48_run : box12898_10_gram47_left.bind (run row12898Orientation.signs 13 0x3210219792763276729572632130321075b92197638772a69786) = box12898_10_gram48_run0 :=
  box12898_10_gram48_run0_eq

def box12898_10_gram48 : Tree 12 := .close 13 0x3210219792763276729572632130321075b92197638772a69786
private theorem box12898_10_gram48_checked : box12898_10_gram48.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram48_run (by decide +kernel)

private def box12898_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram47_right.bind (run row12898Orientation.signs 20 0xb653536265325320321053b9639853b765972197937692767263321075b972b993b72197b6879786))).map Grid.toRows)
private def box12898_10_gram49_run0 : Option (Grid 12) := box12898_10_gram49_run0Rows.map Grid.ofRows
private theorem box12898_10_gram49_run0_eq : (box12898_10_gram47_right.bind (run row12898Orientation.signs 20 0xb653536265325320321053b9639853b765972197937692767263321075b972b993b72197b6879786)) = box12898_10_gram49_run0 := by decide +kernel

private theorem box12898_10_gram49_run : box12898_10_gram47_right.bind (run row12898Orientation.signs 20 0xb653536265325320321053b9639853b765972197937692767263321075b972b993b72197b6879786) = box12898_10_gram49_run0 :=
  box12898_10_gram49_run0_eq

def box12898_10_gram49 : Tree 12 := .close 20 0xb653536265325320321053b9639853b765972197937692767263321075b972b993b72197b6879786
private theorem box12898_10_gram49_checked : box12898_10_gram49.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram49_run (by decide +kernel)

def box12898_10_gram47 : Tree 12 := .split 8 0x72b9978697839376978393b7b3879786 6 7 (53069149997144) box12898_10_gram48 box12898_10_gram49
private theorem box12898_10_gram47_checked : box12898_10_gram47.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram47_run box12898_10_gram47_left_eq box12898_10_gram47_right_eq box12898_10_gram48_checked box12898_10_gram49_checked

def box12898_10_gram45 : Tree 12 := .split 0 0x0 7 8 (128119317873772) box12898_10_gram46 box12898_10_gram47
private theorem box12898_10_gram45_checked : box12898_10_gram45.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram45_run box12898_10_gram45_left_eq box12898_10_gram45_right_eq box12898_10_gram46_checked box12898_10_gram47_checked

private def box12898_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram44_right.bind (run row12898Orientation.signs 6 0x619891b2b18781a3a3766173))).map Grid.toRows)
private def box12898_10_gram50_run0 : Option (Grid 12) := box12898_10_gram50_run0Rows.map Grid.ofRows
private theorem box12898_10_gram50_run0_eq : (box12898_10_gram44_right.bind (run row12898Orientation.signs 6 0x619891b2b18781a3a3766173)) = box12898_10_gram50_run0 := by decide +kernel

private theorem box12898_10_gram50_run : box12898_10_gram44_right.bind (run row12898Orientation.signs 6 0x619891b2b18781a3a3766173) = box12898_10_gram50_run0 :=
  box12898_10_gram50_run0_eq

private def box12898_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram50_run0 0 0 7 8 (128119317873772) false).map Grid.toRows)
private def box12898_10_gram50_left : Option (Grid 12) := box12898_10_gram50_leftRows.map Grid.ofRows
private theorem box12898_10_gram50_left_eq : splitChild? row12898Orientation.signs box12898_10_gram50_run0 0 0 7 8 (128119317873772) false = box12898_10_gram50_left := by decide +kernel

private def box12898_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram50_run0 0 0 7 8 (128119317873772) true).map Grid.toRows)
private def box12898_10_gram50_right : Option (Grid 12) := box12898_10_gram50_rightRows.map Grid.ofRows
private theorem box12898_10_gram50_right_eq : splitChild? row12898Orientation.signs box12898_10_gram50_run0 0 0 7 8 (128119317873772) true = box12898_10_gram50_right := by decide +kernel

private def box12898_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram50_left.bind (run row12898Orientation.signs 32 0x71637162613272a1a2312130321072b9639893b7938797a6a276927621767263a9712130321072b963982197938797a69176a98361a793767295718375b972b993b7978681a39783619893b6a376b67391b2b687b3876387b187))).map Grid.toRows)
private def box12898_10_gram51_run0 : Option (Grid 12) := box12898_10_gram51_run0Rows.map Grid.ofRows
private theorem box12898_10_gram51_run0_eq : (box12898_10_gram50_left.bind (run row12898Orientation.signs 32 0x71637162613272a1a2312130321072b9639893b7938797a6a276927621767263a9712130321072b963982197938797a69176a98361a793767295718375b972b993b7978681a39783619893b6a376b67391b2b687b3876387b187)) = box12898_10_gram51_run0 := by decide +kernel

private def box12898_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram51_run0.bind (run row12898Orientation.signs 13 0x71637162613272a1a2312130321072b9639893b7938797a6a276))).map Grid.toRows)
private def box12898_10_gram51_run32 : Option (Grid 12) := box12898_10_gram51_run32Rows.map Grid.ofRows
private theorem box12898_10_gram51_run32_eq : (box12898_10_gram51_run0.bind (run row12898Orientation.signs 13 0x71637162613272a1a2312130321072b9639893b7938797a6a276)) = box12898_10_gram51_run32 := by decide +kernel

private theorem box12898_10_gram51_run : box12898_10_gram50_left.bind (run row12898Orientation.signs 45 0x71637162613272a1a2312130321072b9639893b7938797a6a276927621767263a9712130321072b963982197938797a69176a98361a793767295718375b972b993b7978681a39783619893b6a376b67391b2b687b3876387b187) = box12898_10_gram51_run32 :=
  run_from_eq row12898Orientation.signs 32 13 0x71637162613272a1a2312130321072b9639893b7938797a6a276927621767263a9712130321072b963982197938797a69176a98361a793767295718375b972b993b7978681a39783619893b6a376b67391b2b687b3876387b187 box12898_10_gram51_run0_eq (box12898_10_gram51_run32_eq)

def box12898_10_gram51 : Tree 12 := .close 45 0x71637162613272a1a2312130321072b9639893b7938797a6a276927621767263a9712130321072b963982197938797a69176a98361a793767295718375b972b993b7978681a39783619893b6a376b67391b2b687b3876387b187
private theorem box12898_10_gram51_checked : box12898_10_gram51.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram51_run (by decide +kernel)

private def box12898_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram50_right.bind (run row12898Orientation.signs 32 0x765265327261213053203210217672636172213032102176726321303210217672b953b761a76597978375b96198937691767295978363b893b7b687b3879786))).map Grid.toRows)
private def box12898_10_gram52_run0 : Option (Grid 12) := box12898_10_gram52_run0Rows.map Grid.ofRows
private theorem box12898_10_gram52_run0_eq : (box12898_10_gram50_right.bind (run row12898Orientation.signs 32 0x765265327261213053203210217672636172213032102176726321303210217672b953b761a76597978375b96198937691767295978363b893b7b687b3879786)) = box12898_10_gram52_run0 := by decide +kernel

private theorem box12898_10_gram52_run : box12898_10_gram50_right.bind (run row12898Orientation.signs 32 0x765265327261213053203210217672636172213032102176726321303210217672b953b761a76597978375b96198937691767295978363b893b7b687b3879786) = box12898_10_gram52_run0 :=
  box12898_10_gram52_run0_eq

def box12898_10_gram52 : Tree 12 := .close 32 0x765265327261213053203210217672636172213032102176726321303210217672b953b761a76597978375b96198937691767295978363b893b7b687b3879786
private theorem box12898_10_gram52_checked : box12898_10_gram52.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram52_run (by decide +kernel)

def box12898_10_gram50 : Tree 12 := .split 6 0x619891b2b18781a3a3766173 7 8 (128119317873772) box12898_10_gram51 box12898_10_gram52
private theorem box12898_10_gram50_checked : box12898_10_gram50.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram50_run box12898_10_gram50_left_eq box12898_10_gram50_right_eq box12898_10_gram51_checked box12898_10_gram52_checked

def box12898_10_gram44 : Tree 12 := .split 3 0xb183b3878173 6 7 (58801836223723) box12898_10_gram45 box12898_10_gram50
private theorem box12898_10_gram44_checked : box12898_10_gram44.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram44_run box12898_10_gram44_left_eq box12898_10_gram44_right_eq box12898_10_gram45_checked box12898_10_gram50_checked

private def box12898_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram43_right.bind (run row12898Orientation.signs 4 0x978393b6b687b387))).map Grid.toRows)
private def box12898_10_gram53_run0 : Option (Grid 12) := box12898_10_gram53_run0Rows.map Grid.ofRows
private theorem box12898_10_gram53_run0_eq : (box12898_10_gram43_right.bind (run row12898Orientation.signs 4 0x978393b6b687b387)) = box12898_10_gram53_run0 := by decide +kernel

private theorem box12898_10_gram53_run : box12898_10_gram43_right.bind (run row12898Orientation.signs 4 0x978393b6b687b387) = box12898_10_gram53_run0 :=
  box12898_10_gram53_run0_eq

private def box12898_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram53_run0 0 0 6 7 (58801836223723) false).map Grid.toRows)
private def box12898_10_gram53_left : Option (Grid 12) := box12898_10_gram53_leftRows.map Grid.ofRows
private theorem box12898_10_gram53_left_eq : splitChild? row12898Orientation.signs box12898_10_gram53_run0 0 0 6 7 (58801836223723) false = box12898_10_gram53_left := by decide +kernel

private def box12898_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram53_run0 0 0 6 7 (58801836223723) true).map Grid.toRows)
private def box12898_10_gram53_right : Option (Grid 12) := box12898_10_gram53_rightRows.map Grid.ofRows
private theorem box12898_10_gram53_right_eq : splitChild? row12898Orientation.signs box12898_10_gram53_run0 0 0 6 7 (58801836223723) true = box12898_10_gram53_right := by decide +kernel

private def box12898_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram53_left.bind (run row12898Orientation.signs 8 0x72b99376978393767295978393b79786))).map Grid.toRows)
private def box12898_10_gram54_run0 : Option (Grid 12) := box12898_10_gram54_run0Rows.map Grid.ofRows
private theorem box12898_10_gram54_run0_eq : (box12898_10_gram53_left.bind (run row12898Orientation.signs 8 0x72b99376978393767295978393b79786)) = box12898_10_gram54_run0 := by decide +kernel

private theorem box12898_10_gram54_run : box12898_10_gram53_left.bind (run row12898Orientation.signs 8 0x72b99376978393767295978393b79786) = box12898_10_gram54_run0 :=
  box12898_10_gram54_run0_eq

private def box12898_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram54_run0 0 0 7 8 (150235126201201) false).map Grid.toRows)
private def box12898_10_gram54_left : Option (Grid 12) := box12898_10_gram54_leftRows.map Grid.ofRows
private theorem box12898_10_gram54_left_eq : splitChild? row12898Orientation.signs box12898_10_gram54_run0 0 0 7 8 (150235126201201) false = box12898_10_gram54_left := by decide +kernel

private def box12898_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram54_run0 0 0 7 8 (150235126201201) true).map Grid.toRows)
private def box12898_10_gram54_right : Option (Grid 12) := box12898_10_gram54_rightRows.map Grid.ofRows
private theorem box12898_10_gram54_right_eq : splitChild? row12898Orientation.signs box12898_10_gram54_run0 0 0 7 8 (150235126201201) true = box12898_10_gram54_right := by decide +kernel

private def box12898_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram54_left.bind (run row12898Orientation.signs 15 0x312021979276726332102197726321303210219772632130321021979783))).map Grid.toRows)
private def box12898_10_gram55_run0 : Option (Grid 12) := box12898_10_gram55_run0Rows.map Grid.ofRows
private theorem box12898_10_gram55_run0_eq : (box12898_10_gram54_left.bind (run row12898Orientation.signs 15 0x312021979276726332102197726321303210219772632130321021979783)) = box12898_10_gram55_run0 := by decide +kernel

private theorem box12898_10_gram55_run : box12898_10_gram54_left.bind (run row12898Orientation.signs 15 0x312021979276726332102197726321303210219772632130321021979783) = box12898_10_gram55_run0 :=
  box12898_10_gram55_run0_eq

def box12898_10_gram55 : Tree 12 := .close 15 0x312021979276726332102197726321303210219772632130321021979783
private theorem box12898_10_gram55_checked : box12898_10_gram55.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram54_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram55_run (by decide +kernel)

private def box12898_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram54_right.bind (run row12898Orientation.signs 23 0x76327261613021303210619721977295917561949783918372636032321075b964a82197938763879786a8769783))).map Grid.toRows)
private def box12898_10_gram56_run0 : Option (Grid 12) := box12898_10_gram56_run0Rows.map Grid.ofRows
private theorem box12898_10_gram56_run0_eq : (box12898_10_gram54_right.bind (run row12898Orientation.signs 23 0x76327261613021303210619721977295917561949783918372636032321075b964a82197938763879786a8769783)) = box12898_10_gram56_run0 := by decide +kernel

private theorem box12898_10_gram56_run : box12898_10_gram54_right.bind (run row12898Orientation.signs 23 0x76327261613021303210619721977295917561949783918372636032321075b964a82197938763879786a8769783) = box12898_10_gram56_run0 :=
  box12898_10_gram56_run0_eq

def box12898_10_gram56 : Tree 12 := .close 23 0x76327261613021303210619721977295917561949783918372636032321075b964a82197938763879786a8769783
private theorem box12898_10_gram56_checked : box12898_10_gram56.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram56_run (by decide +kernel)

def box12898_10_gram54 : Tree 12 := .split 8 0x72b99376978393767295978393b79786 7 8 (150235126201201) box12898_10_gram55 box12898_10_gram56
private theorem box12898_10_gram54_checked : box12898_10_gram54.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram54_run box12898_10_gram54_left_eq box12898_10_gram54_right_eq box12898_10_gram55_checked box12898_10_gram56_checked

private def box12898_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram53_right.bind (run row12898Orientation.signs 32 0x71a67196a176a1947192617272a1729192712130321061982197a976a276917581a3a983978372632130321075b972b92197a37693767295978372b963b893b7b6879786a876))).map Grid.toRows)
private def box12898_10_gram57_run0 : Option (Grid 12) := box12898_10_gram57_run0Rows.map Grid.ofRows
private theorem box12898_10_gram57_run0_eq : (box12898_10_gram53_right.bind (run row12898Orientation.signs 32 0x71a67196a176a1947192617272a1729192712130321061982197a976a276917581a3a983978372632130321075b972b92197a37693767295978372b963b893b7b6879786a876)) = box12898_10_gram57_run0 := by decide +kernel

private def box12898_10_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram57_run0.bind (run row12898Orientation.signs 3 0x71a67196a176))).map Grid.toRows)
private def box12898_10_gram57_run32 : Option (Grid 12) := box12898_10_gram57_run32Rows.map Grid.ofRows
private theorem box12898_10_gram57_run32_eq : (box12898_10_gram57_run0.bind (run row12898Orientation.signs 3 0x71a67196a176)) = box12898_10_gram57_run32 := by decide +kernel

private theorem box12898_10_gram57_run : box12898_10_gram53_right.bind (run row12898Orientation.signs 35 0x71a67196a176a1947192617272a1729192712130321061982197a976a276917581a3a983978372632130321075b972b92197a37693767295978372b963b893b7b6879786a876) = box12898_10_gram57_run32 :=
  run_from_eq row12898Orientation.signs 32 3 0x71a67196a176a1947192617272a1729192712130321061982197a976a276917581a3a983978372632130321075b972b92197a37693767295978372b963b893b7b6879786a876 box12898_10_gram57_run0_eq (box12898_10_gram57_run32_eq)

def box12898_10_gram57 : Tree 12 := .close 35 0x71a67196a176a1947192617272a1729192712130321061982197a976a276917581a3a983978372632130321075b972b92197a37693767295978372b963b893b7b6879786a876
private theorem box12898_10_gram57_checked : box12898_10_gram57.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram57_run (by decide +kernel)

def box12898_10_gram53 : Tree 12 := .split 4 0x978393b6b687b387 6 7 (58801836223723) box12898_10_gram54 box12898_10_gram57
private theorem box12898_10_gram53_checked : box12898_10_gram53.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram53_run box12898_10_gram53_left_eq box12898_10_gram53_right_eq box12898_10_gram54_checked box12898_10_gram57_checked

def box12898_10_gram43 : Tree 12 := .split 0 0x0 7 8 (139177222037487) box12898_10_gram44 box12898_10_gram53
private theorem box12898_10_gram43_checked : box12898_10_gram43.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram43_run box12898_10_gram43_left_eq box12898_10_gram43_right_eq box12898_10_gram44_checked box12898_10_gram53_checked

def box12898_10_gram29 : Tree 12 := .split 1 0x8173 6 7 (47336463770565) box12898_10_gram30 box12898_10_gram43
private theorem box12898_10_gram29_checked : box12898_10_gram29.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram29_run box12898_10_gram29_left_eq box12898_10_gram29_right_eq box12898_10_gram30_checked box12898_10_gram43_checked

private theorem box12898_10_gram58_run : box12898_10_gram28_right.bind (run row12898Orientation.signs 0 0x0) = box12898_10_gram28_right :=
  run_from_zero row12898Orientation.signs 0 box12898_10_gram28_right

private def box12898_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram28_right 0 0 6 7 (47336463770565) false).map Grid.toRows)
private def box12898_10_gram58_left : Option (Grid 12) := box12898_10_gram58_leftRows.map Grid.ofRows
private theorem box12898_10_gram58_left_eq : splitChild? row12898Orientation.signs box12898_10_gram28_right 0 0 6 7 (47336463770565) false = box12898_10_gram58_left := by decide +kernel

private def box12898_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram28_right 0 0 6 7 (47336463770565) true).map Grid.toRows)
private def box12898_10_gram58_right : Option (Grid 12) := box12898_10_gram58_rightRows.map Grid.ofRows
private theorem box12898_10_gram58_right_eq : splitChild? row12898Orientation.signs box12898_10_gram28_right 0 0 6 7 (47336463770565) true = box12898_10_gram58_right := by decide +kernel

private def box12898_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram58_left.bind (run row12898Orientation.signs 2 0x9786a876))).map Grid.toRows)
private def box12898_10_gram59_run0 : Option (Grid 12) := box12898_10_gram59_run0Rows.map Grid.ofRows
private theorem box12898_10_gram59_run0_eq : (box12898_10_gram58_left.bind (run row12898Orientation.signs 2 0x9786a876)) = box12898_10_gram59_run0 := by decide +kernel

private theorem box12898_10_gram59_run : box12898_10_gram58_left.bind (run row12898Orientation.signs 2 0x9786a876) = box12898_10_gram59_run0 :=
  box12898_10_gram59_run0_eq

private def box12898_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram59_run0 0 0 7 8 (183408838692345) false).map Grid.toRows)
private def box12898_10_gram59_left : Option (Grid 12) := box12898_10_gram59_leftRows.map Grid.ofRows
private theorem box12898_10_gram59_left_eq : splitChild? row12898Orientation.signs box12898_10_gram59_run0 0 0 7 8 (183408838692345) false = box12898_10_gram59_left := by decide +kernel

private def box12898_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram59_run0 0 0 7 8 (183408838692345) true).map Grid.toRows)
private def box12898_10_gram59_right : Option (Grid 12) := box12898_10_gram59_rightRows.map Grid.ofRows
private theorem box12898_10_gram59_right_eq : splitChild? row12898Orientation.signs box12898_10_gram59_run0 0 0 7 8 (183408838692345) true = box12898_10_gram59_right := by decide +kernel

private def box12898_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram59_left.bind (run row12898Orientation.signs 17 0x64a86498849664a86498849664a86498849672b964a864988496978393b864a8b387))).map Grid.toRows)
private def box12898_10_gram60_run0 : Option (Grid 12) := box12898_10_gram60_run0Rows.map Grid.ofRows
private theorem box12898_10_gram60_run0_eq : (box12898_10_gram59_left.bind (run row12898Orientation.signs 17 0x64a86498849664a86498849664a86498849672b964a864988496978393b864a8b387)) = box12898_10_gram60_run0 := by decide +kernel

private theorem box12898_10_gram60_run : box12898_10_gram59_left.bind (run row12898Orientation.signs 17 0x64a86498849664a86498849664a86498849672b964a864988496978393b864a8b387) = box12898_10_gram60_run0 :=
  box12898_10_gram60_run0_eq

private def box12898_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram60_run0 0 0 6 7 (35871091317407) false).map Grid.toRows)
private def box12898_10_gram60_left : Option (Grid 12) := box12898_10_gram60_leftRows.map Grid.ofRows
private theorem box12898_10_gram60_left_eq : splitChild? row12898Orientation.signs box12898_10_gram60_run0 0 0 6 7 (35871091317407) false = box12898_10_gram60_left := by decide +kernel

private def box12898_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram60_run0 0 0 6 7 (35871091317407) true).map Grid.toRows)
private def box12898_10_gram60_right : Option (Grid 12) := box12898_10_gram60_rightRows.map Grid.ofRows
private theorem box12898_10_gram60_right_eq : splitChild? row12898Orientation.signs box12898_10_gram60_run0 0 0 6 7 (35871091317407) true = box12898_10_gram60_right := by decide +kernel

private def box12898_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram60_left.bind (run row12898Orientation.signs 23 0x3120327621767263321072b96197219772a69176a29461949783917264a842a861a772a6a9869786a8769376a276))).map Grid.toRows)
private def box12898_10_gram61_run0 : Option (Grid 12) := box12898_10_gram61_run0Rows.map Grid.ofRows
private theorem box12898_10_gram61_run0_eq : (box12898_10_gram60_left.bind (run row12898Orientation.signs 23 0x3120327621767263321072b96197219772a69176a29461949783917264a842a861a772a6a9869786a8769376a276)) = box12898_10_gram61_run0 := by decide +kernel

private theorem box12898_10_gram61_run : box12898_10_gram60_left.bind (run row12898Orientation.signs 23 0x3120327621767263321072b96197219772a69176a29461949783917264a842a861a772a6a9869786a8769376a276) = box12898_10_gram61_run0 :=
  box12898_10_gram61_run0_eq

def box12898_10_gram61 : Tree 12 := .close 23 0x3120327621767263321072b96197219772a69176a29461949783917264a842a861a772a6a9869786a8769376a276
private theorem box12898_10_gram61_checked : box12898_10_gram61.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram61_run (by decide +kernel)

private def box12898_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram60_right.bind (run row12898Orientation.signs 32 0x32103276217661947263914343212130321072b964a843a86498219772a684969376427691a4a294978372b964a893a842a861a8649893b763878496a9869786a876a376a2768276))).map Grid.toRows)
private def box12898_10_gram62_run0 : Option (Grid 12) := box12898_10_gram62_run0Rows.map Grid.ofRows
private theorem box12898_10_gram62_run0_eq : (box12898_10_gram60_right.bind (run row12898Orientation.signs 32 0x32103276217661947263914343212130321072b964a843a86498219772a684969376427691a4a294978372b964a893a842a861a8649893b763878496a9869786a876a376a2768276)) = box12898_10_gram62_run0 := by decide +kernel

private def box12898_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram62_run0.bind (run row12898Orientation.signs 4 0x3210327621766194))).map Grid.toRows)
private def box12898_10_gram62_run32 : Option (Grid 12) := box12898_10_gram62_run32Rows.map Grid.ofRows
private theorem box12898_10_gram62_run32_eq : (box12898_10_gram62_run0.bind (run row12898Orientation.signs 4 0x3210327621766194)) = box12898_10_gram62_run32 := by decide +kernel

private theorem box12898_10_gram62_run : box12898_10_gram60_right.bind (run row12898Orientation.signs 36 0x32103276217661947263914343212130321072b964a843a86498219772a684969376427691a4a294978372b964a893a842a861a8649893b763878496a9869786a876a376a2768276) = box12898_10_gram62_run32 :=
  run_from_eq row12898Orientation.signs 32 4 0x32103276217661947263914343212130321072b964a843a86498219772a684969376427691a4a294978372b964a893a842a861a8649893b763878496a9869786a876a376a2768276 box12898_10_gram62_run0_eq (box12898_10_gram62_run32_eq)

def box12898_10_gram62 : Tree 12 := .close 36 0x32103276217661947263914343212130321072b964a843a86498219772a684969376427691a4a294978372b964a893a842a861a8649893b763878496a9869786a876a376a2768276
private theorem box12898_10_gram62_checked : box12898_10_gram62.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram62_run (by decide +kernel)

def box12898_10_gram60 : Tree 12 := .split 17 0x64a86498849664a86498849664a86498849672b964a864988496978393b864a8b387 6 7 (35871091317407) box12898_10_gram61 box12898_10_gram62
private theorem box12898_10_gram60_checked : box12898_10_gram60.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram60_run box12898_10_gram60_left_eq box12898_10_gram60_right_eq box12898_10_gram61_checked box12898_10_gram62_checked

private def box12898_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram59_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_10_gram63_run0 : Option (Grid 12) := box12898_10_gram63_run0Rows.map Grid.ofRows
private theorem box12898_10_gram63_run0_eq : (box12898_10_gram59_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_10_gram63_run0 := by decide +kernel

private theorem box12898_10_gram63_run : box12898_10_gram59_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_10_gram63_run0 :=
  box12898_10_gram63_run0_eq

def box12898_10_gram63 : Tree 12 := .close 1 0x8076
private theorem box12898_10_gram63_checked : box12898_10_gram63.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram63_run (by decide +kernel)

def box12898_10_gram59 : Tree 12 := .split 2 0x9786a876 7 8 (183408838692345) box12898_10_gram60 box12898_10_gram63
private theorem box12898_10_gram59_checked : box12898_10_gram59.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram59_run box12898_10_gram59_left_eq box12898_10_gram59_right_eq box12898_10_gram60_checked box12898_10_gram63_checked

private def box12898_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram58_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_10_gram64_run0 : Option (Grid 12) := box12898_10_gram64_run0Rows.map Grid.ofRows
private theorem box12898_10_gram64_run0_eq : (box12898_10_gram58_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_10_gram64_run0 := by decide +kernel

private theorem box12898_10_gram64_run : box12898_10_gram58_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_10_gram64_run0 :=
  box12898_10_gram64_run0_eq

def box12898_10_gram64 : Tree 12 := .close 1 0x8076
private theorem box12898_10_gram64_checked : box12898_10_gram64.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram64_run (by decide +kernel)

def box12898_10_gram58 : Tree 12 := .split 0 0x0 6 7 (47336463770565) box12898_10_gram59 box12898_10_gram64
private theorem box12898_10_gram58_checked : box12898_10_gram58.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram58_run box12898_10_gram58_left_eq box12898_10_gram58_right_eq box12898_10_gram59_checked box12898_10_gram64_checked

def box12898_10_gram28 : Tree 12 := .split 0 0x0 7 8 (161293030364916) box12898_10_gram29 box12898_10_gram58
private theorem box12898_10_gram28_checked : box12898_10_gram28.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram28_run box12898_10_gram28_left_eq box12898_10_gram28_right_eq box12898_10_gram29_checked box12898_10_gram58_checked

private theorem box12898_10_gram65_run : box12898_10_gram27_right.bind (run row12898Orientation.signs 0 0x0) = box12898_10_gram27_right :=
  run_from_zero row12898Orientation.signs 0 box12898_10_gram27_right

private def box12898_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram27_right 0 0 7 8 (144287646832525) false).map Grid.toRows)
private def box12898_10_gram65_left : Option (Grid 12) := box12898_10_gram65_leftRows.map Grid.ofRows
private theorem box12898_10_gram65_left_eq : splitChild? row12898Orientation.signs box12898_10_gram27_right 0 0 7 8 (144287646832525) false = box12898_10_gram65_left := by decide +kernel

private def box12898_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram27_right 0 0 7 8 (144287646832525) true).map Grid.toRows)
private def box12898_10_gram65_right : Option (Grid 12) := box12898_10_gram65_rightRows.map Grid.ofRows
private theorem box12898_10_gram65_right_eq : splitChild? row12898Orientation.signs box12898_10_gram27_right 0 0 7 8 (144287646832525) true = box12898_10_gram65_right := by decide +kernel

private def box12898_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram65_left.bind (run row12898Orientation.signs 1 0x8173))).map Grid.toRows)
private def box12898_10_gram66_run0 : Option (Grid 12) := box12898_10_gram66_run0Rows.map Grid.ofRows
private theorem box12898_10_gram66_run0_eq : (box12898_10_gram65_left.bind (run row12898Orientation.signs 1 0x8173)) = box12898_10_gram66_run0 := by decide +kernel

private theorem box12898_10_gram66_run : box12898_10_gram65_left.bind (run row12898Orientation.signs 1 0x8173) = box12898_10_gram66_run0 :=
  box12898_10_gram66_run0_eq

private def box12898_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram66_run0 0 0 6 7 (93197953583196) false).map Grid.toRows)
private def box12898_10_gram66_left : Option (Grid 12) := box12898_10_gram66_leftRows.map Grid.ofRows
private theorem box12898_10_gram66_left_eq : splitChild? row12898Orientation.signs box12898_10_gram66_run0 0 0 6 7 (93197953583196) false = box12898_10_gram66_left := by decide +kernel

private def box12898_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram66_run0 0 0 6 7 (93197953583196) true).map Grid.toRows)
private def box12898_10_gram66_right : Option (Grid 12) := box12898_10_gram66_rightRows.map Grid.ofRows
private theorem box12898_10_gram66_right_eq : splitChild? row12898Orientation.signs box12898_10_gram66_run0 0 0 6 7 (93197953583196) true = box12898_10_gram66_right := by decide +kernel

private def box12898_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram66_left.bind (run row12898Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12898_10_gram67_run0 : Option (Grid 12) := box12898_10_gram67_run0Rows.map Grid.ofRows
private theorem box12898_10_gram67_run0_eq : (box12898_10_gram66_left.bind (run row12898Orientation.signs 1 0xa376)) = box12898_10_gram67_run0 := by decide +kernel

private theorem box12898_10_gram67_run : box12898_10_gram66_left.bind (run row12898Orientation.signs 1 0xa376) = box12898_10_gram67_run0 :=
  box12898_10_gram67_run0_eq

private def box12898_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram67_run0 0 0 7 8 (130674530271291) false).map Grid.toRows)
private def box12898_10_gram67_left : Option (Grid 12) := box12898_10_gram67_leftRows.map Grid.ofRows
private theorem box12898_10_gram67_left_eq : splitChild? row12898Orientation.signs box12898_10_gram67_run0 0 0 7 8 (130674530271291) false = box12898_10_gram67_left := by decide +kernel

private def box12898_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram67_run0 0 0 7 8 (130674530271291) true).map Grid.toRows)
private def box12898_10_gram67_right : Option (Grid 12) := box12898_10_gram67_rightRows.map Grid.ofRows
private theorem box12898_10_gram67_right_eq : splitChild? row12898Orientation.signs box12898_10_gram67_run0 0 0 7 8 (130674530271291) true = box12898_10_gram67_right := by decide +kernel

private def box12898_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram67_left.bind (run row12898Orientation.signs 7 0x978391b293b6b183b687b3878173))).map Grid.toRows)
private def box12898_10_gram68_run0 : Option (Grid 12) := box12898_10_gram68_run0Rows.map Grid.ofRows
private theorem box12898_10_gram68_run0_eq : (box12898_10_gram67_left.bind (run row12898Orientation.signs 7 0x978391b293b6b183b687b3878173)) = box12898_10_gram68_run0 := by decide +kernel

private theorem box12898_10_gram68_run : box12898_10_gram67_left.bind (run row12898Orientation.signs 7 0x978391b293b6b183b687b3878173) = box12898_10_gram68_run0 :=
  box12898_10_gram68_run0_eq

private def box12898_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram68_run0 0 0 6 7 (81732581130038) false).map Grid.toRows)
private def box12898_10_gram68_left : Option (Grid 12) := box12898_10_gram68_leftRows.map Grid.ofRows
private theorem box12898_10_gram68_left_eq : splitChild? row12898Orientation.signs box12898_10_gram68_run0 0 0 6 7 (81732581130038) false = box12898_10_gram68_left := by decide +kernel

private def box12898_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram68_run0 0 0 6 7 (81732581130038) true).map Grid.toRows)
private def box12898_10_gram68_right : Option (Grid 12) := box12898_10_gram68_rightRows.map Grid.ofRows
private theorem box12898_10_gram68_right_eq : splitChild? row12898Orientation.signs box12898_10_gram68_run0 0 0 6 7 (81732581130038) true = box12898_10_gram68_right := by decide +kernel

private def box12898_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram68_left.bind (run row12898Orientation.signs 15 0x31202176726332102176729561a797a661a372b9619881a3a9839786a376))).map Grid.toRows)
private def box12898_10_gram69_run0 : Option (Grid 12) := box12898_10_gram69_run0Rows.map Grid.ofRows
private theorem box12898_10_gram69_run0_eq : (box12898_10_gram68_left.bind (run row12898Orientation.signs 15 0x31202176726332102176729561a797a661a372b9619881a3a9839786a376)) = box12898_10_gram69_run0 := by decide +kernel

private theorem box12898_10_gram69_run : box12898_10_gram68_left.bind (run row12898Orientation.signs 15 0x31202176726332102176729561a797a661a372b9619881a3a9839786a376) = box12898_10_gram69_run0 :=
  box12898_10_gram69_run0_eq

def box12898_10_gram69 : Tree 12 := .close 15 0x31202176726332102176729561a797a661a372b9619881a3a9839786a376
private theorem box12898_10_gram69_checked : box12898_10_gram69.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram68_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram69_run (by decide +kernel)

private def box12898_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram68_right.bind (run row12898Orientation.signs 25 0xa271a2617261a2312130321061a72197a27671837263213032106198819721979187729581a3978372b993b761879786a376))).map Grid.toRows)
private def box12898_10_gram70_run0 : Option (Grid 12) := box12898_10_gram70_run0Rows.map Grid.ofRows
private theorem box12898_10_gram70_run0_eq : (box12898_10_gram68_right.bind (run row12898Orientation.signs 25 0xa271a2617261a2312130321061a72197a27671837263213032106198819721979187729581a3978372b993b761879786a376)) = box12898_10_gram70_run0 := by decide +kernel

private theorem box12898_10_gram70_run : box12898_10_gram68_right.bind (run row12898Orientation.signs 25 0xa271a2617261a2312130321061a72197a27671837263213032106198819721979187729581a3978372b993b761879786a376) = box12898_10_gram70_run0 :=
  box12898_10_gram70_run0_eq

def box12898_10_gram70 : Tree 12 := .close 25 0xa271a2617261a2312130321061a72197a27671837263213032106198819721979187729581a3978372b993b761879786a376
private theorem box12898_10_gram70_checked : box12898_10_gram70.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram70_run (by decide +kernel)

def box12898_10_gram68 : Tree 12 := .split 7 0x978391b293b6b183b687b3878173 6 7 (81732581130038) box12898_10_gram69 box12898_10_gram70
private theorem box12898_10_gram68_checked : box12898_10_gram68.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram67_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram68_run box12898_10_gram68_left_eq box12898_10_gram68_right_eq box12898_10_gram69_checked box12898_10_gram70_checked

private def box12898_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram67_right.bind (run row12898Orientation.signs 20 0x72612130321061a721977263213032106198219791877295917581a3978375b993b7b38761879786))).map Grid.toRows)
private def box12898_10_gram71_run0 : Option (Grid 12) := box12898_10_gram71_run0Rows.map Grid.ofRows
private theorem box12898_10_gram71_run0_eq : (box12898_10_gram67_right.bind (run row12898Orientation.signs 20 0x72612130321061a721977263213032106198219791877295917581a3978375b993b7b38761879786)) = box12898_10_gram71_run0 := by decide +kernel

private theorem box12898_10_gram71_run : box12898_10_gram67_right.bind (run row12898Orientation.signs 20 0x72612130321061a721977263213032106198219791877295917581a3978375b993b7b38761879786) = box12898_10_gram71_run0 :=
  box12898_10_gram71_run0_eq

def box12898_10_gram71 : Tree 12 := .close 20 0x72612130321061a721977263213032106198219791877295917581a3978375b993b7b38761879786
private theorem box12898_10_gram71_checked : box12898_10_gram71.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram71_run (by decide +kernel)

def box12898_10_gram67 : Tree 12 := .split 1 0xa376 7 8 (130674530271291) box12898_10_gram68 box12898_10_gram71
private theorem box12898_10_gram67_checked : box12898_10_gram67.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram66_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram67_run box12898_10_gram67_left_eq box12898_10_gram67_right_eq box12898_10_gram68_checked box12898_10_gram71_checked

private def box12898_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram66_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_10_gram72_run0 : Option (Grid 12) := box12898_10_gram72_run0Rows.map Grid.ofRows
private theorem box12898_10_gram72_run0_eq : (box12898_10_gram66_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_10_gram72_run0 := by decide +kernel

private theorem box12898_10_gram72_run : box12898_10_gram66_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_10_gram72_run0 :=
  box12898_10_gram72_run0_eq

def box12898_10_gram72 : Tree 12 := .close 1 0x8076
private theorem box12898_10_gram72_checked : box12898_10_gram72.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram66_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram72_run (by decide +kernel)

def box12898_10_gram66 : Tree 12 := .split 1 0x8173 6 7 (93197953583196) box12898_10_gram67 box12898_10_gram72
private theorem box12898_10_gram66_checked : box12898_10_gram66.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram65_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram66_run box12898_10_gram66_left_eq box12898_10_gram66_right_eq box12898_10_gram67_checked box12898_10_gram72_checked

private def box12898_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram65_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_10_gram73_run0 : Option (Grid 12) := box12898_10_gram73_run0Rows.map Grid.ofRows
private theorem box12898_10_gram73_run0_eq : (box12898_10_gram65_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_10_gram73_run0 := by decide +kernel

private theorem box12898_10_gram73_run : box12898_10_gram65_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_10_gram73_run0 :=
  box12898_10_gram73_run0_eq

def box12898_10_gram73 : Tree 12 := .close 1 0x8076
private theorem box12898_10_gram73_checked : box12898_10_gram73.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram73_run (by decide +kernel)

def box12898_10_gram65 : Tree 12 := .split 0 0x0 7 8 (144287646832525) box12898_10_gram66 box12898_10_gram73
private theorem box12898_10_gram65_checked : box12898_10_gram65.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram65_run box12898_10_gram65_left_eq box12898_10_gram65_right_eq box12898_10_gram66_checked box12898_10_gram73_checked

def box12898_10_gram27 : Tree 12 := .split 0 0x0 6 7 (70267208676881) box12898_10_gram28 box12898_10_gram65
theorem box12898_10_gram27_checked : box12898_10_gram27.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram27_run box12898_10_gram27_left_eq box12898_10_gram27_right_eq box12898_10_gram28_checked box12898_10_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
