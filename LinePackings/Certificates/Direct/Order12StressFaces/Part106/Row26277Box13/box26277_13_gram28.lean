module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box13.Bounds

/-! # Gram checks for row 26277 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26277_13_gram28_run : box26277_13_gram6_right.bind (run row26277Orientation.signs 0 0x0) = box26277_13_gram6_right :=
  run_from_zero row26277Orientation.signs 0 box26277_13_gram6_right

private def box26277_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram6_right 0 0 0 7 (80526323947531) false).map Grid.toRows)
private def box26277_13_gram28_left : Option (Grid 12) := box26277_13_gram28_leftRows.map Grid.ofRows
private theorem box26277_13_gram28_left_eq : splitChild? row26277Orientation.signs box26277_13_gram6_right 0 0 0 7 (80526323947531) false = box26277_13_gram28_left := by decide +kernel

private def box26277_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram6_right 0 0 0 7 (80526323947531) true).map Grid.toRows)
private def box26277_13_gram28_right : Option (Grid 12) := box26277_13_gram28_rightRows.map Grid.ofRows
private theorem box26277_13_gram28_right_eq : splitChild? row26277Orientation.signs box26277_13_gram6_right 0 0 0 7 (80526323947531) true = box26277_13_gram28_right := by decide +kernel

private theorem box26277_13_gram29_run : box26277_13_gram28_left.bind (run row26277Orientation.signs 0 0x0) = box26277_13_gram28_left :=
  run_from_zero row26277Orientation.signs 0 box26277_13_gram28_left

private def box26277_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram28_left 0 0 0 11 (176957449321791) false).map Grid.toRows)
private def box26277_13_gram29_left : Option (Grid 12) := box26277_13_gram29_leftRows.map Grid.ofRows
private theorem box26277_13_gram29_left_eq : splitChild? row26277Orientation.signs box26277_13_gram28_left 0 0 0 11 (176957449321791) false = box26277_13_gram29_left := by decide +kernel

private def box26277_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram28_left 0 0 0 11 (176957449321791) true).map Grid.toRows)
private def box26277_13_gram29_right : Option (Grid 12) := box26277_13_gram29_rightRows.map Grid.ofRows
private theorem box26277_13_gram29_right_eq : splitChild? row26277Orientation.signs box26277_13_gram28_left 0 0 0 11 (176957449321791) true = box26277_13_gram29_right := by decide +kernel

private def box26277_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram29_left.bind (run row26277Orientation.signs 1 0xb370))).map Grid.toRows)
private def box26277_13_gram30_run0 : Option (Grid 12) := box26277_13_gram30_run0Rows.map Grid.ofRows
private theorem box26277_13_gram30_run0_eq : (box26277_13_gram29_left.bind (run row26277Orientation.signs 1 0xb370)) = box26277_13_gram30_run0 := by decide +kernel

private theorem box26277_13_gram30_run : box26277_13_gram29_left.bind (run row26277Orientation.signs 1 0xb370) = box26277_13_gram30_run0 :=
  box26277_13_gram30_run0_eq

private def box26277_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram30_run0 0 0 0 7 (54104308024929) false).map Grid.toRows)
private def box26277_13_gram30_left : Option (Grid 12) := box26277_13_gram30_leftRows.map Grid.ofRows
private theorem box26277_13_gram30_left_eq : splitChild? row26277Orientation.signs box26277_13_gram30_run0 0 0 0 7 (54104308024929) false = box26277_13_gram30_left := by decide +kernel

private def box26277_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram30_run0 0 0 0 7 (54104308024929) true).map Grid.toRows)
private def box26277_13_gram30_right : Option (Grid 12) := box26277_13_gram30_rightRows.map Grid.ofRows
private theorem box26277_13_gram30_right_eq : splitChild? row26277Orientation.signs box26277_13_gram30_run0 0 0 0 7 (54104308024929) true = box26277_13_gram30_right := by decide +kernel

private def box26277_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram30_left.bind (run row26277Orientation.signs 9 0x80b787b080b787b080b787b380b3b340b470))).map Grid.toRows)
private def box26277_13_gram31_run0 : Option (Grid 12) := box26277_13_gram31_run0Rows.map Grid.ofRows
private theorem box26277_13_gram31_run0_eq : (box26277_13_gram30_left.bind (run row26277Orientation.signs 9 0x80b787b080b787b080b787b380b3b340b470)) = box26277_13_gram31_run0 := by decide +kernel

private theorem box26277_13_gram31_run : box26277_13_gram30_left.bind (run row26277Orientation.signs 9 0x80b787b080b787b080b787b380b3b340b470) = box26277_13_gram31_run0 :=
  box26277_13_gram31_run0_eq

private def box26277_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram31_run0 0 0 0 11 (160956181064900) false).map Grid.toRows)
private def box26277_13_gram31_left : Option (Grid 12) := box26277_13_gram31_leftRows.map Grid.ofRows
private theorem box26277_13_gram31_left_eq : splitChild? row26277Orientation.signs box26277_13_gram31_run0 0 0 0 11 (160956181064900) false = box26277_13_gram31_left := by decide +kernel

private def box26277_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram31_run0 0 0 0 11 (160956181064900) true).map Grid.toRows)
private def box26277_13_gram31_right : Option (Grid 12) := box26277_13_gram31_rightRows.map Grid.ofRows
private theorem box26277_13_gram31_right_eq : splitChild? row26277Orientation.signs box26277_13_gram31_run0 0 0 0 11 (160956181064900) true = box26277_13_gram31_right := by decide +kernel

private def box26277_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram31_left.bind (run row26277Orientation.signs 17 0xb0877083804387b084b0b470873073b870b880b7804384b187b0b470b340b140b130))).map Grid.toRows)
private def box26277_13_gram32_run0 : Option (Grid 12) := box26277_13_gram32_run0Rows.map Grid.ofRows
private theorem box26277_13_gram32_run0_eq : (box26277_13_gram31_left.bind (run row26277Orientation.signs 17 0xb0877083804387b084b0b470873073b870b880b7804384b187b0b470b340b140b130)) = box26277_13_gram32_run0 := by decide +kernel

private theorem box26277_13_gram32_run : box26277_13_gram31_left.bind (run row26277Orientation.signs 17 0xb0877083804387b084b0b470873073b870b880b7804384b187b0b470b340b140b130) = box26277_13_gram32_run0 :=
  box26277_13_gram32_run0_eq

def box26277_13_gram32 : Tree 12 := .close 17 0xb0877083804387b084b0b470873073b870b880b7804384b187b0b470b340b140b130
private theorem box26277_13_gram32_checked : box26277_13_gram32.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box26277_13_gram32_run (by decide +kernel)

private def box26277_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram31_right.bind (run row26277Orientation.signs 13 0xb28782b187b021708730b130713073b870b880b780b3b270b340))).map Grid.toRows)
private def box26277_13_gram33_run0 : Option (Grid 12) := box26277_13_gram33_run0Rows.map Grid.ofRows
private theorem box26277_13_gram33_run0_eq : (box26277_13_gram31_right.bind (run row26277Orientation.signs 13 0xb28782b187b021708730b130713073b870b880b780b3b270b340)) = box26277_13_gram33_run0 := by decide +kernel

private theorem box26277_13_gram33_run : box26277_13_gram31_right.bind (run row26277Orientation.signs 13 0xb28782b187b021708730b130713073b870b880b780b3b270b340) = box26277_13_gram33_run0 :=
  box26277_13_gram33_run0_eq

def box26277_13_gram33 : Tree 12 := .close 13 0xb28782b187b021708730b130713073b870b880b780b3b270b340
private theorem box26277_13_gram33_checked : box26277_13_gram33.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box26277_13_gram33_run (by decide +kernel)

def box26277_13_gram31 : Tree 12 := .split 9 0x80b787b080b787b080b787b380b3b340b470 0 11 (160956181064900) box26277_13_gram32 box26277_13_gram33
private theorem box26277_13_gram31_checked : box26277_13_gram31.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box26277_13_gram31_run box26277_13_gram31_left_eq box26277_13_gram31_right_eq box26277_13_gram32_checked box26277_13_gram33_checked

private def box26277_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram30_right.bind (run row26277Orientation.signs 8 0x80b787b380b3b340b470734071407130))).map Grid.toRows)
private def box26277_13_gram34_run0 : Option (Grid 12) := box26277_13_gram34_run0Rows.map Grid.ofRows
private theorem box26277_13_gram34_run0_eq : (box26277_13_gram30_right.bind (run row26277Orientation.signs 8 0x80b787b380b3b340b470734071407130)) = box26277_13_gram34_run0 := by decide +kernel

private theorem box26277_13_gram34_run : box26277_13_gram30_right.bind (run row26277Orientation.signs 8 0x80b787b380b3b340b470734071407130) = box26277_13_gram34_run0 :=
  box26277_13_gram34_run0_eq

private def box26277_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram34_run0 0 0 0 11 (160956181064900) false).map Grid.toRows)
private def box26277_13_gram34_left : Option (Grid 12) := box26277_13_gram34_leftRows.map Grid.ofRows
private theorem box26277_13_gram34_left_eq : splitChild? row26277Orientation.signs box26277_13_gram34_run0 0 0 0 11 (160956181064900) false = box26277_13_gram34_left := by decide +kernel

private def box26277_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram34_run0 0 0 0 11 (160956181064900) true).map Grid.toRows)
private def box26277_13_gram34_right : Option (Grid 12) := box26277_13_gram34_rightRows.map Grid.ofRows
private theorem box26277_13_gram34_right_eq : splitChild? row26277Orientation.signs box26277_13_gram34_run0 0 0 0 11 (160956181064900) true = box26277_13_gram34_right := by decide +kernel

private def box26277_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram34_left.bind (run row26277Orientation.signs 13 0x80b7804387b084b0873073b880b780b387b187b0b340b140b130))).map Grid.toRows)
private def box26277_13_gram35_run0 : Option (Grid 12) := box26277_13_gram35_run0Rows.map Grid.ofRows
private theorem box26277_13_gram35_run0_eq : (box26277_13_gram34_left.bind (run row26277Orientation.signs 13 0x80b7804387b084b0873073b880b780b387b187b0b340b140b130)) = box26277_13_gram35_run0 := by decide +kernel

private theorem box26277_13_gram35_run : box26277_13_gram34_left.bind (run row26277Orientation.signs 13 0x80b7804387b084b0873073b880b780b387b187b0b340b140b130) = box26277_13_gram35_run0 :=
  box26277_13_gram35_run0_eq

def box26277_13_gram35 : Tree 12 := .close 13 0x80b7804387b084b0873073b880b780b387b187b0b340b140b130
private theorem box26277_13_gram35_checked : box26277_13_gram35.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box26277_13_gram35_run (by decide +kernel)

private def box26277_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram34_right.bind (run row26277Orientation.signs 13 0xb38787b0873073b880b7804387b184b187b0b470b340b140b130))).map Grid.toRows)
private def box26277_13_gram36_run0 : Option (Grid 12) := box26277_13_gram36_run0Rows.map Grid.ofRows
private theorem box26277_13_gram36_run0_eq : (box26277_13_gram34_right.bind (run row26277Orientation.signs 13 0xb38787b0873073b880b7804387b184b187b0b470b340b140b130)) = box26277_13_gram36_run0 := by decide +kernel

private theorem box26277_13_gram36_run : box26277_13_gram34_right.bind (run row26277Orientation.signs 13 0xb38787b0873073b880b7804387b184b187b0b470b340b140b130) = box26277_13_gram36_run0 :=
  box26277_13_gram36_run0_eq

def box26277_13_gram36 : Tree 12 := .close 13 0xb38787b0873073b880b7804387b184b187b0b470b340b140b130
private theorem box26277_13_gram36_checked : box26277_13_gram36.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box26277_13_gram36_run (by decide +kernel)

def box26277_13_gram34 : Tree 12 := .split 8 0x80b787b380b3b340b470734071407130 0 11 (160956181064900) box26277_13_gram35 box26277_13_gram36
private theorem box26277_13_gram34_checked : box26277_13_gram34.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box26277_13_gram34_run box26277_13_gram34_left_eq box26277_13_gram34_right_eq box26277_13_gram35_checked box26277_13_gram36_checked

def box26277_13_gram30 : Tree 12 := .split 1 0xb370 0 7 (54104308024929) box26277_13_gram31 box26277_13_gram34
private theorem box26277_13_gram30_checked : box26277_13_gram30.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box26277_13_gram30_run box26277_13_gram30_left_eq box26277_13_gram30_right_eq box26277_13_gram31_checked box26277_13_gram34_checked

private theorem box26277_13_gram37_run : box26277_13_gram29_right.bind (run row26277Orientation.signs 0 0x0) = box26277_13_gram29_right :=
  run_from_zero row26277Orientation.signs 0 box26277_13_gram29_right

private def box26277_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram29_right 0 0 0 7 (54104308024929) false).map Grid.toRows)
private def box26277_13_gram37_left : Option (Grid 12) := box26277_13_gram37_leftRows.map Grid.ofRows
private theorem box26277_13_gram37_left_eq : splitChild? row26277Orientation.signs box26277_13_gram29_right 0 0 0 7 (54104308024929) false = box26277_13_gram37_left := by decide +kernel

private def box26277_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram29_right 0 0 0 7 (54104308024929) true).map Grid.toRows)
private def box26277_13_gram37_right : Option (Grid 12) := box26277_13_gram37_rightRows.map Grid.ofRows
private theorem box26277_13_gram37_right_eq : splitChild? row26277Orientation.signs box26277_13_gram29_right 0 0 0 7 (54104308024929) true = box26277_13_gram37_right := by decide +kernel

private def box26277_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram37_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130))).map Grid.toRows)
private def box26277_13_gram38_run0 : Option (Grid 12) := box26277_13_gram38_run0Rows.map Grid.ofRows
private theorem box26277_13_gram38_run0_eq : (box26277_13_gram37_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130)) = box26277_13_gram38_run0 := by decide +kernel

private theorem box26277_13_gram38_run : box26277_13_gram37_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130) = box26277_13_gram38_run0 :=
  box26277_13_gram38_run0_eq

def box26277_13_gram38 : Tree 12 := .close 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130
private theorem box26277_13_gram38_checked : box26277_13_gram38.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box26277_13_gram38_run (by decide +kernel)

private def box26277_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram37_right.bind (run row26277Orientation.signs 2 0xb3707340))).map Grid.toRows)
private def box26277_13_gram39_run0 : Option (Grid 12) := box26277_13_gram39_run0Rows.map Grid.ofRows
private theorem box26277_13_gram39_run0_eq : (box26277_13_gram37_right.bind (run row26277Orientation.signs 2 0xb3707340)) = box26277_13_gram39_run0 := by decide +kernel

private theorem box26277_13_gram39_run : box26277_13_gram37_right.bind (run row26277Orientation.signs 2 0xb3707340) = box26277_13_gram39_run0 :=
  box26277_13_gram39_run0_eq

private def box26277_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram39_run0 0 0 0 11 (192958717578682) false).map Grid.toRows)
private def box26277_13_gram39_left : Option (Grid 12) := box26277_13_gram39_leftRows.map Grid.ofRows
private theorem box26277_13_gram39_left_eq : splitChild? row26277Orientation.signs box26277_13_gram39_run0 0 0 0 11 (192958717578682) false = box26277_13_gram39_left := by decide +kernel

private def box26277_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram39_run0 0 0 0 11 (192958717578682) true).map Grid.toRows)
private def box26277_13_gram39_right : Option (Grid 12) := box26277_13_gram39_rightRows.map Grid.ofRows
private theorem box26277_13_gram39_right_eq : splitChild? row26277Orientation.signs box26277_13_gram39_run0 0 0 0 11 (192958717578682) true = box26277_13_gram39_right := by decide +kernel

private def box26277_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram39_left.bind (run row26277Orientation.signs 10 0x70b880b780b3b340873073b880b787b3b470b340))).map Grid.toRows)
private def box26277_13_gram40_run0 : Option (Grid 12) := box26277_13_gram40_run0Rows.map Grid.ofRows
private theorem box26277_13_gram40_run0_eq : (box26277_13_gram39_left.bind (run row26277Orientation.signs 10 0x70b880b780b3b340873073b880b787b3b470b340)) = box26277_13_gram40_run0 := by decide +kernel

private theorem box26277_13_gram40_run : box26277_13_gram39_left.bind (run row26277Orientation.signs 10 0x70b880b780b3b340873073b880b787b3b470b340) = box26277_13_gram40_run0 :=
  box26277_13_gram40_run0_eq

def box26277_13_gram40 : Tree 12 := .close 10 0x70b880b780b3b340873073b880b787b3b470b340
private theorem box26277_13_gram40_checked : box26277_13_gram40.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box26277_13_gram40_run (by decide +kernel)

private def box26277_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram39_right.bind (run row26277Orientation.signs 6 0x70b8873073b880b787b3b340))).map Grid.toRows)
private def box26277_13_gram41_run0 : Option (Grid 12) := box26277_13_gram41_run0Rows.map Grid.ofRows
private theorem box26277_13_gram41_run0_eq : (box26277_13_gram39_right.bind (run row26277Orientation.signs 6 0x70b8873073b880b787b3b340)) = box26277_13_gram41_run0 := by decide +kernel

private theorem box26277_13_gram41_run : box26277_13_gram39_right.bind (run row26277Orientation.signs 6 0x70b8873073b880b787b3b340) = box26277_13_gram41_run0 :=
  box26277_13_gram41_run0_eq

def box26277_13_gram41 : Tree 12 := .close 6 0x70b8873073b880b787b3b340
private theorem box26277_13_gram41_checked : box26277_13_gram41.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box26277_13_gram41_run (by decide +kernel)

def box26277_13_gram39 : Tree 12 := .split 2 0xb3707340 0 11 (192958717578682) box26277_13_gram40 box26277_13_gram41
private theorem box26277_13_gram39_checked : box26277_13_gram39.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box26277_13_gram39_run box26277_13_gram39_left_eq box26277_13_gram39_right_eq box26277_13_gram40_checked box26277_13_gram41_checked

def box26277_13_gram37 : Tree 12 := .split 0 0x0 0 7 (54104308024929) box26277_13_gram38 box26277_13_gram39
private theorem box26277_13_gram37_checked : box26277_13_gram37.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box26277_13_gram37_run box26277_13_gram37_left_eq box26277_13_gram37_right_eq box26277_13_gram38_checked box26277_13_gram39_checked

def box26277_13_gram29 : Tree 12 := .split 0 0x0 0 11 (176957449321791) box26277_13_gram30 box26277_13_gram37
private theorem box26277_13_gram29_checked : box26277_13_gram29.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box26277_13_gram29_run box26277_13_gram29_left_eq box26277_13_gram29_right_eq box26277_13_gram30_checked box26277_13_gram37_checked

private def box26277_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram28_right.bind (run row26277Orientation.signs 4 0x7032504154703270))).map Grid.toRows)
private def box26277_13_gram42_run0 : Option (Grid 12) := box26277_13_gram42_run0Rows.map Grid.ofRows
private theorem box26277_13_gram42_run0_eq : (box26277_13_gram28_right.bind (run row26277Orientation.signs 4 0x7032504154703270)) = box26277_13_gram42_run0 := by decide +kernel

private theorem box26277_13_gram42_run : box26277_13_gram28_right.bind (run row26277Orientation.signs 4 0x7032504154703270) = box26277_13_gram42_run0 :=
  box26277_13_gram42_run0_eq

private def box26277_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram42_run0 0 0 0 11 (176957449321791) false).map Grid.toRows)
private def box26277_13_gram42_left : Option (Grid 12) := box26277_13_gram42_leftRows.map Grid.ofRows
private theorem box26277_13_gram42_left_eq : splitChild? row26277Orientation.signs box26277_13_gram42_run0 0 0 0 11 (176957449321791) false = box26277_13_gram42_left := by decide +kernel

private def box26277_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram42_run0 0 0 0 11 (176957449321791) true).map Grid.toRows)
private def box26277_13_gram42_right : Option (Grid 12) := box26277_13_gram42_rightRows.map Grid.ofRows
private theorem box26277_13_gram42_right_eq : splitChild? row26277Orientation.signs box26277_13_gram42_run0 0 0 0 11 (176957449321791) true = box26277_13_gram42_right := by decide +kernel

private def box26277_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram42_left.bind (run row26277Orientation.signs 5 0x87b3b340b341b140b130))).map Grid.toRows)
private def box26277_13_gram43_run0 : Option (Grid 12) := box26277_13_gram43_run0Rows.map Grid.ofRows
private theorem box26277_13_gram43_run0_eq : (box26277_13_gram42_left.bind (run row26277Orientation.signs 5 0x87b3b340b341b140b130)) = box26277_13_gram43_run0 := by decide +kernel

private theorem box26277_13_gram43_run : box26277_13_gram42_left.bind (run row26277Orientation.signs 5 0x87b3b340b341b140b130) = box26277_13_gram43_run0 :=
  box26277_13_gram43_run0_eq

private def box26277_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram43_run0 0 0 0 7 (106364620958415) false).map Grid.toRows)
private def box26277_13_gram43_left : Option (Grid 12) := box26277_13_gram43_leftRows.map Grid.ofRows
private theorem box26277_13_gram43_left_eq : splitChild? row26277Orientation.signs box26277_13_gram43_run0 0 0 0 7 (106364620958415) false = box26277_13_gram43_left := by decide +kernel

private def box26277_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram43_run0 0 0 0 7 (106364620958415) true).map Grid.toRows)
private def box26277_13_gram43_right : Option (Grid 12) := box26277_13_gram43_rightRows.map Grid.ofRows
private theorem box26277_13_gram43_right_eq : splitChild? row26277Orientation.signs box26277_13_gram43_run0 0 0 0 7 (106364620958415) true = box26277_13_gram43_right := by decide +kernel

private def box26277_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram43_left.bind (run row26277Orientation.signs 3 0x807373407140))).map Grid.toRows)
private def box26277_13_gram44_run0 : Option (Grid 12) := box26277_13_gram44_run0Rows.map Grid.ofRows
private theorem box26277_13_gram44_run0_eq : (box26277_13_gram43_left.bind (run row26277Orientation.signs 3 0x807373407140)) = box26277_13_gram44_run0 := by decide +kernel

private theorem box26277_13_gram44_run : box26277_13_gram43_left.bind (run row26277Orientation.signs 3 0x807373407140) = box26277_13_gram44_run0 :=
  box26277_13_gram44_run0_eq

private def box26277_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram44_run0 0 0 0 11 (160956181064900) false).map Grid.toRows)
private def box26277_13_gram44_left : Option (Grid 12) := box26277_13_gram44_leftRows.map Grid.ofRows
private theorem box26277_13_gram44_left_eq : splitChild? row26277Orientation.signs box26277_13_gram44_run0 0 0 0 11 (160956181064900) false = box26277_13_gram44_left := by decide +kernel

private def box26277_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram44_run0 0 0 0 11 (160956181064900) true).map Grid.toRows)
private def box26277_13_gram44_right : Option (Grid 12) := box26277_13_gram44_rightRows.map Grid.ofRows
private theorem box26277_13_gram44_right_eq : splitChild? row26277Orientation.signs box26277_13_gram44_run0 0 0 0 11 (160956181064900) true = box26277_13_gram44_right := by decide +kernel

private def box26277_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram44_left.bind (run row26277Orientation.signs 26 0x80b7b38787b080b780b387b080b7b38780b387b080b7b38780b387b0b38780b387b1b13080b7b38787b187b042b0b270b340b140))).map Grid.toRows)
private def box26277_13_gram45_run0 : Option (Grid 12) := box26277_13_gram45_run0Rows.map Grid.ofRows
private theorem box26277_13_gram45_run0_eq : (box26277_13_gram44_left.bind (run row26277Orientation.signs 26 0x80b7b38787b080b780b387b080b7b38780b387b080b7b38780b387b0b38780b387b1b13080b7b38787b187b042b0b270b340b140)) = box26277_13_gram45_run0 := by decide +kernel

private theorem box26277_13_gram45_run : box26277_13_gram44_left.bind (run row26277Orientation.signs 26 0x80b7b38787b080b780b387b080b7b38780b387b080b7b38780b387b0b38780b387b1b13080b7b38787b187b042b0b270b340b140) = box26277_13_gram45_run0 :=
  box26277_13_gram45_run0_eq

private def box26277_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram45_run0 0 0 0 7 (93445472452973) false).map Grid.toRows)
private def box26277_13_gram45_left : Option (Grid 12) := box26277_13_gram45_leftRows.map Grid.ofRows
private theorem box26277_13_gram45_left_eq : splitChild? row26277Orientation.signs box26277_13_gram45_run0 0 0 0 7 (93445472452973) false = box26277_13_gram45_left := by decide +kernel

private def box26277_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram45_run0 0 0 0 7 (93445472452973) true).map Grid.toRows)
private def box26277_13_gram45_right : Option (Grid 12) := box26277_13_gram45_rightRows.map Grid.ofRows
private theorem box26277_13_gram45_right_eq : splitChild? row26277Orientation.signs box26277_13_gram45_run0 0 0 0 7 (93445472452973) true = box26277_13_gram45_right := by decide +kernel

private def box26277_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram45_left.bind (run row26277Orientation.signs 13 0xb074b483b08384b0b340843080b7b387804387b084b0b4707340))).map Grid.toRows)
private def box26277_13_gram46_run0 : Option (Grid 12) := box26277_13_gram46_run0Rows.map Grid.ofRows
private theorem box26277_13_gram46_run0_eq : (box26277_13_gram45_left.bind (run row26277Orientation.signs 13 0xb074b483b08384b0b340843080b7b387804387b084b0b4707340)) = box26277_13_gram46_run0 := by decide +kernel

private theorem box26277_13_gram46_run : box26277_13_gram45_left.bind (run row26277Orientation.signs 13 0xb074b483b08384b0b340843080b7b387804387b084b0b4707340) = box26277_13_gram46_run0 :=
  box26277_13_gram46_run0_eq

def box26277_13_gram46 : Tree 12 := .close 13 0xb074b483b08384b0b340843080b7b387804387b084b0b4707340
private theorem box26277_13_gram46_checked : box26277_13_gram46.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box26277_13_gram46_run (by decide +kernel)

private def box26277_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram45_right.bind (run row26277Orientation.signs 32 0x97b39753935093b893b790b7b387908797858573807387b1987190515341504187b0b340b13085b780b7b387918797b5b17591656574b5738173807376425471b54187b0b470427073407140))).map Grid.toRows)
private def box26277_13_gram47_run0 : Option (Grid 12) := box26277_13_gram47_run0Rows.map Grid.ofRows
private theorem box26277_13_gram47_run0_eq : (box26277_13_gram45_right.bind (run row26277Orientation.signs 32 0x97b39753935093b893b790b7b387908797858573807387b1987190515341504187b0b340b13085b780b7b387918797b5b17591656574b5738173807376425471b54187b0b470427073407140)) = box26277_13_gram47_run0 := by decide +kernel

private def box26277_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram47_run0.bind (run row26277Orientation.signs 6 0x97b39753935093b893b790b7))).map Grid.toRows)
private def box26277_13_gram47_run32 : Option (Grid 12) := box26277_13_gram47_run32Rows.map Grid.ofRows
private theorem box26277_13_gram47_run32_eq : (box26277_13_gram47_run0.bind (run row26277Orientation.signs 6 0x97b39753935093b893b790b7)) = box26277_13_gram47_run32 := by decide +kernel

private theorem box26277_13_gram47_run : box26277_13_gram45_right.bind (run row26277Orientation.signs 38 0x97b39753935093b893b790b7b387908797858573807387b1987190515341504187b0b340b13085b780b7b387918797b5b17591656574b5738173807376425471b54187b0b470427073407140) = box26277_13_gram47_run32 :=
  run_from_eq row26277Orientation.signs 32 6 0x97b39753935093b893b790b7b387908797858573807387b1987190515341504187b0b340b13085b780b7b387918797b5b17591656574b5738173807376425471b54187b0b470427073407140 box26277_13_gram47_run0_eq (box26277_13_gram47_run32_eq)

def box26277_13_gram47 : Tree 12 := .close 38 0x97b39753935093b893b790b7b387908797858573807387b1987190515341504187b0b340b13085b780b7b387918797b5b17591656574b5738173807376425471b54187b0b470427073407140
private theorem box26277_13_gram47_checked : box26277_13_gram47.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box26277_13_gram47_run (by decide +kernel)

def box26277_13_gram45 : Tree 12 := .split 26 0x80b7b38787b080b780b387b080b7b38780b387b080b7b38780b387b0b38780b387b1b13080b7b38787b187b042b0b270b340b140 0 7 (93445472452973) box26277_13_gram46 box26277_13_gram47
private theorem box26277_13_gram45_checked : box26277_13_gram45.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box26277_13_gram45_run box26277_13_gram45_left_eq box26277_13_gram45_right_eq box26277_13_gram46_checked box26277_13_gram47_checked

private def box26277_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram44_right.bind (run row26277Orientation.signs 32 0x73515390935093b890b7b38790879875907597b39873975387b15341504193b885b754b793b7b38797b5b57385738073814387b1534184b09870b4308430b130813054b790b780b7b38797b59075b573807387b1b430b130813080b7b38797b5b573807387b1b530b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140))).map Grid.toRows)
private def box26277_13_gram48_run0 : Option (Grid 12) := box26277_13_gram48_run0Rows.map Grid.ofRows
private theorem box26277_13_gram48_run0_eq : (box26277_13_gram44_right.bind (run row26277Orientation.signs 32 0x73515390935093b890b7b38790879875907597b39873975387b15341504193b885b754b793b7b38797b5b57385738073814387b1534184b09870b4308430b130813054b790b780b7b38797b59075b573807387b1b430b130813080b7b38797b5b573807387b1b530b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140)) = box26277_13_gram48_run0 := by decide +kernel

private def box26277_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram48_run0.bind (run row26277Orientation.signs 32 0x73515390935093b890b7b38790879875907597b39873975387b15341504193b885b754b793b7b38797b5b57385738073814387b1534184b09870b4308430b130813054b7))).map Grid.toRows)
private def box26277_13_gram48_run32 : Option (Grid 12) := box26277_13_gram48_run32Rows.map Grid.ofRows
private theorem box26277_13_gram48_run32_eq : (box26277_13_gram48_run0.bind (run row26277Orientation.signs 32 0x73515390935093b890b7b38790879875907597b39873975387b15341504193b885b754b793b7b38797b5b57385738073814387b1534184b09870b4308430b130813054b7)) = box26277_13_gram48_run32 := by decide +kernel

private def box26277_13_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram48_run32.bind (run row26277Orientation.signs 2 0x73515390))).map Grid.toRows)
private def box26277_13_gram48_run64 : Option (Grid 12) := box26277_13_gram48_run64Rows.map Grid.ofRows
private theorem box26277_13_gram48_run64_eq : (box26277_13_gram48_run32.bind (run row26277Orientation.signs 2 0x73515390)) = box26277_13_gram48_run64 := by decide +kernel

private theorem box26277_13_gram48_run : box26277_13_gram44_right.bind (run row26277Orientation.signs 66 0x73515390935093b890b7b38790879875907597b39873975387b15341504193b885b754b793b7b38797b5b57385738073814387b1534184b09870b4308430b130813054b790b780b7b38797b59075b573807387b1b430b130813080b7b38797b5b573807387b1b530b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140) = box26277_13_gram48_run64 :=
  run_from_eq row26277Orientation.signs 32 34 0x73515390935093b890b7b38790879875907597b39873975387b15341504193b885b754b793b7b38797b5b57385738073814387b1534184b09870b4308430b130813054b790b780b7b38797b59075b573807387b1b430b130813080b7b38797b5b573807387b1b530b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140 box26277_13_gram48_run0_eq (run_from_eq row26277Orientation.signs 32 2 0x73515390935093b890b7b38790879875907597b39873975387b15341504193b885b754b793b7b38797b5b57385738073814387b1534184b09870b4308430b130813054b7 box26277_13_gram48_run32_eq (box26277_13_gram48_run64_eq))

def box26277_13_gram48 : Tree 12 := .close 66 0x73515390935093b890b7b38790879875907597b39873975387b15341504193b885b754b793b7b38797b5b57385738073814387b1534184b09870b4308430b130813054b790b780b7b38797b59075b573807387b1b430b130813080b7b38797b5b573807387b1b530b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140
private theorem box26277_13_gram48_checked : box26277_13_gram48.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box26277_13_gram48_run (by decide +kernel)

def box26277_13_gram44 : Tree 12 := .split 3 0x807373407140 0 11 (160956181064900) box26277_13_gram45 box26277_13_gram48
private theorem box26277_13_gram44_checked : box26277_13_gram44.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box26277_13_gram44_run box26277_13_gram44_left_eq box26277_13_gram44_right_eq box26277_13_gram45_checked box26277_13_gram48_checked

private def box26277_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram43_right.bind (run row26277Orientation.signs 32 0x90b790a6a09597b3975396539053935093b8b387907590b49873975387b193719450b13093b890b7b3879475907591738173975387b19871b13093b893b7b38797b5817387b198717140b530b130b38797b58173703287b13250b530b130b3878173a06287b17140b130b387a265527381737153703287b132507140b130a5b9b3879165736452738173703287b13250654063407140b530b1306310b38771536072703287b15341504154703270764071407320))).map Grid.toRows)
private def box26277_13_gram49_run0 : Option (Grid 12) := box26277_13_gram49_run0Rows.map Grid.ofRows
private theorem box26277_13_gram49_run0_eq : (box26277_13_gram43_right.bind (run row26277Orientation.signs 32 0x90b790a6a09597b3975396539053935093b8b387907590b49873975387b193719450b13093b890b7b3879475907591738173975387b19871b13093b893b7b38797b5817387b198717140b530b130b38797b58173703287b13250b530b130b3878173a06287b17140b130b387a265527381737153703287b132507140b130a5b9b3879165736452738173703287b13250654063407140b530b1306310b38771536072703287b15341504154703270764071407320)) = box26277_13_gram49_run0 := by decide +kernel

private def box26277_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram49_run0.bind (run row26277Orientation.signs 32 0x90b790a6a09597b3975396539053935093b8b387907590b49873975387b193719450b13093b890b7b3879475907591738173975387b19871b13093b893b7b38797b5817387b198717140b530b130b38797b58173703287b13250b530b130b3878173a06287b17140b130b387a265527381737153))).map Grid.toRows)
private def box26277_13_gram49_run32 : Option (Grid 12) := box26277_13_gram49_run32Rows.map Grid.ofRows
private theorem box26277_13_gram49_run32_eq : (box26277_13_gram49_run0.bind (run row26277Orientation.signs 32 0x90b790a6a09597b3975396539053935093b8b387907590b49873975387b193719450b13093b890b7b3879475907591738173975387b19871b13093b893b7b38797b5817387b198717140b530b130b38797b58173703287b13250b530b130b3878173a06287b17140b130b387a265527381737153)) = box26277_13_gram49_run32 := by decide +kernel

private def box26277_13_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram49_run32.bind (run row26277Orientation.signs 26 0x90b790a6a09597b3975396539053935093b8b387907590b49873975387b193719450b13093b890b7b38794759075917381739753))).map Grid.toRows)
private def box26277_13_gram49_run64 : Option (Grid 12) := box26277_13_gram49_run64Rows.map Grid.ofRows
private theorem box26277_13_gram49_run64_eq : (box26277_13_gram49_run32.bind (run row26277Orientation.signs 26 0x90b790a6a09597b3975396539053935093b8b387907590b49873975387b193719450b13093b890b7b38794759075917381739753)) = box26277_13_gram49_run64 := by decide +kernel

private theorem box26277_13_gram49_run : box26277_13_gram43_right.bind (run row26277Orientation.signs 90 0x90b790a6a09597b3975396539053935093b8b387907590b49873975387b193719450b13093b890b7b3879475907591738173975387b19871b13093b893b7b38797b5817387b198717140b530b130b38797b58173703287b13250b530b130b3878173a06287b17140b130b387a265527381737153703287b132507140b130a5b9b3879165736452738173703287b13250654063407140b530b1306310b38771536072703287b15341504154703270764071407320) = box26277_13_gram49_run64 :=
  run_from_eq row26277Orientation.signs 32 58 0x90b790a6a09597b3975396539053935093b8b387907590b49873975387b193719450b13093b890b7b3879475907591738173975387b19871b13093b893b7b38797b5817387b198717140b530b130b38797b58173703287b13250b530b130b3878173a06287b17140b130b387a265527381737153703287b132507140b130a5b9b3879165736452738173703287b13250654063407140b530b1306310b38771536072703287b15341504154703270764071407320 box26277_13_gram49_run0_eq (run_from_eq row26277Orientation.signs 32 26 0x90b790a6a09597b3975396539053935093b8b387907590b49873975387b193719450b13093b890b7b3879475907591738173975387b19871b13093b893b7b38797b5817387b198717140b530b130b38797b58173703287b13250b530b130b3878173a06287b17140b130b387a265527381737153 box26277_13_gram49_run32_eq (box26277_13_gram49_run64_eq))

def box26277_13_gram49 : Tree 12 := .close 90 0x90b790a6a09597b3975396539053935093b8b387907590b49873975387b193719450b13093b890b7b3879475907591738173975387b19871b13093b893b7b38797b5817387b198717140b530b130b38797b58173703287b13250b530b130b3878173a06287b17140b130b387a265527381737153703287b132507140b130a5b9b3879165736452738173703287b13250654063407140b530b1306310b38771536072703287b15341504154703270764071407320
private theorem box26277_13_gram49_checked : box26277_13_gram49.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box26277_13_gram49_run (by decide +kernel)

def box26277_13_gram43 : Tree 12 := .split 5 0x87b3b340b341b140b130 0 7 (106364620958415) box26277_13_gram44 box26277_13_gram49
private theorem box26277_13_gram43_checked : box26277_13_gram43.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box26277_13_gram43_run box26277_13_gram43_left_eq box26277_13_gram43_right_eq box26277_13_gram44_checked box26277_13_gram49_checked

private def box26277_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram42_right.bind (run row26277Orientation.signs 1 0xb340))).map Grid.toRows)
private def box26277_13_gram50_run0 : Option (Grid 12) := box26277_13_gram50_run0Rows.map Grid.ofRows
private theorem box26277_13_gram50_run0_eq : (box26277_13_gram42_right.bind (run row26277Orientation.signs 1 0xb340)) = box26277_13_gram50_run0 := by decide +kernel

private theorem box26277_13_gram50_run : box26277_13_gram42_right.bind (run row26277Orientation.signs 1 0xb340) = box26277_13_gram50_run0 :=
  box26277_13_gram50_run0_eq

private def box26277_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram50_run0 0 0 0 7 (106364620958415) false).map Grid.toRows)
private def box26277_13_gram50_left : Option (Grid 12) := box26277_13_gram50_leftRows.map Grid.ofRows
private theorem box26277_13_gram50_left_eq : splitChild? row26277Orientation.signs box26277_13_gram50_run0 0 0 0 7 (106364620958415) false = box26277_13_gram50_left := by decide +kernel

private def box26277_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram50_run0 0 0 0 7 (106364620958415) true).map Grid.toRows)
private def box26277_13_gram50_right : Option (Grid 12) := box26277_13_gram50_rightRows.map Grid.ofRows
private theorem box26277_13_gram50_right_eq : splitChild? row26277Orientation.signs box26277_13_gram50_run0 0 0 0 7 (106364620958415) true = box26277_13_gram50_right := by decide +kernel

private def box26277_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram50_left.bind (run row26277Orientation.signs 3 0xb37073407140))).map Grid.toRows)
private def box26277_13_gram51_run0 : Option (Grid 12) := box26277_13_gram51_run0Rows.map Grid.ofRows
private theorem box26277_13_gram51_run0_eq : (box26277_13_gram50_left.bind (run row26277Orientation.signs 3 0xb37073407140)) = box26277_13_gram51_run0 := by decide +kernel

private theorem box26277_13_gram51_run : box26277_13_gram50_left.bind (run row26277Orientation.signs 3 0xb37073407140) = box26277_13_gram51_run0 :=
  box26277_13_gram51_run0_eq

private def box26277_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram51_run0 0 0 0 11 (192958717578682) false).map Grid.toRows)
private def box26277_13_gram51_left : Option (Grid 12) := box26277_13_gram51_leftRows.map Grid.ofRows
private theorem box26277_13_gram51_left_eq : splitChild? row26277Orientation.signs box26277_13_gram51_run0 0 0 0 11 (192958717578682) false = box26277_13_gram51_left := by decide +kernel

private def box26277_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram51_run0 0 0 0 11 (192958717578682) true).map Grid.toRows)
private def box26277_13_gram51_right : Option (Grid 12) := box26277_13_gram51_rightRows.map Grid.ofRows
private theorem box26277_13_gram51_right_eq : splitChild? row26277Orientation.signs box26277_13_gram51_run0 0 0 0 11 (192958717578682) true = box26277_13_gram51_right := by decide +kernel

private def box26277_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram51_left.bind (run row26277Orientation.signs 17 0x70b880b7807387b18730b13073b880b7b387807387b1b340b140b13087b3b470b340))).map Grid.toRows)
private def box26277_13_gram52_run0 : Option (Grid 12) := box26277_13_gram52_run0Rows.map Grid.ofRows
private theorem box26277_13_gram52_run0_eq : (box26277_13_gram51_left.bind (run row26277Orientation.signs 17 0x70b880b7807387b18730b13073b880b7b387807387b1b340b140b13087b3b470b340)) = box26277_13_gram52_run0 := by decide +kernel

private theorem box26277_13_gram52_run : box26277_13_gram51_left.bind (run row26277Orientation.signs 17 0x70b880b7807387b18730b13073b880b7b387807387b1b340b140b13087b3b470b340) = box26277_13_gram52_run0 :=
  box26277_13_gram52_run0_eq

def box26277_13_gram52 : Tree 12 := .close 17 0x70b880b7807387b18730b13073b880b7b387807387b1b340b140b13087b3b470b340
private theorem box26277_13_gram52_checked : box26277_13_gram52.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box26277_13_gram52_run (by decide +kernel)

private def box26277_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram51_right.bind (run row26277Orientation.signs 16 0x73b8873282b13270b130213073b882b03270b34082b780b787b3b470b270b340))).map Grid.toRows)
private def box26277_13_gram53_run0 : Option (Grid 12) := box26277_13_gram53_run0Rows.map Grid.ofRows
private theorem box26277_13_gram53_run0_eq : (box26277_13_gram51_right.bind (run row26277Orientation.signs 16 0x73b8873282b13270b130213073b882b03270b34082b780b787b3b470b270b340)) = box26277_13_gram53_run0 := by decide +kernel

private theorem box26277_13_gram53_run : box26277_13_gram51_right.bind (run row26277Orientation.signs 16 0x73b8873282b13270b130213073b882b03270b34082b780b787b3b470b270b340) = box26277_13_gram53_run0 :=
  box26277_13_gram53_run0_eq

def box26277_13_gram53 : Tree 12 := .close 16 0x73b8873282b13270b130213073b882b03270b34082b780b787b3b470b270b340
private theorem box26277_13_gram53_checked : box26277_13_gram53.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box26277_13_gram53_run (by decide +kernel)

def box26277_13_gram51 : Tree 12 := .split 3 0xb37073407140 0 11 (192958717578682) box26277_13_gram52 box26277_13_gram53
private theorem box26277_13_gram51_checked : box26277_13_gram51.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box26277_13_gram51_run box26277_13_gram51_left_eq box26277_13_gram51_right_eq box26277_13_gram52_checked box26277_13_gram53_checked

private def box26277_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram50_right.bind (run row26277Orientation.signs 30 0xb387916587b1325071408764736452738463703286b13250b6406540b3406340b1406140b130b32063107153b6726072534150415470b27076407320))).map Grid.toRows)
private def box26277_13_gram54_run0 : Option (Grid 12) := box26277_13_gram54_run0Rows.map Grid.ofRows
private theorem box26277_13_gram54_run0_eq : (box26277_13_gram50_right.bind (run row26277Orientation.signs 30 0xb387916587b1325071408764736452738463703286b13250b6406540b3406340b1406140b130b32063107153b6726072534150415470b27076407320)) = box26277_13_gram54_run0 := by decide +kernel

private theorem box26277_13_gram54_run : box26277_13_gram50_right.bind (run row26277Orientation.signs 30 0xb387916587b1325071408764736452738463703286b13250b6406540b3406340b1406140b130b32063107153b6726072534150415470b27076407320) = box26277_13_gram54_run0 :=
  box26277_13_gram54_run0_eq

private def box26277_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram54_run0 0 0 0 11 (192958717578682) false).map Grid.toRows)
private def box26277_13_gram54_left : Option (Grid 12) := box26277_13_gram54_leftRows.map Grid.ofRows
private theorem box26277_13_gram54_left_eq : splitChild? row26277Orientation.signs box26277_13_gram54_run0 0 0 0 11 (192958717578682) false = box26277_13_gram54_left := by decide +kernel

private def box26277_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram54_run0 0 0 0 11 (192958717578682) true).map Grid.toRows)
private def box26277_13_gram54_right : Option (Grid 12) := box26277_13_gram54_rightRows.map Grid.ofRows
private theorem box26277_13_gram54_right_eq : splitChild? row26277Orientation.signs box26277_13_gram54_run0 0 0 0 11 (192958717578682) true = box26277_13_gram54_right := by decide +kernel

private def box26277_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram54_left.bind (run row26277Orientation.signs 30 0x90b49053937194519051b43093b891b8b38797b5b573817387b19871b130b38797b5b5738173715387b1b13073b8b387817387b1b340b140b530b130))).map Grid.toRows)
private def box26277_13_gram55_run0 : Option (Grid 12) := box26277_13_gram55_run0Rows.map Grid.ofRows
private theorem box26277_13_gram55_run0_eq : (box26277_13_gram54_left.bind (run row26277Orientation.signs 30 0x90b49053937194519051b43093b891b8b38797b5b573817387b19871b130b38797b5b5738173715387b1b13073b8b387817387b1b340b140b530b130)) = box26277_13_gram55_run0 := by decide +kernel

private theorem box26277_13_gram55_run : box26277_13_gram54_left.bind (run row26277Orientation.signs 30 0x90b49053937194519051b43093b891b8b38797b5b573817387b19871b130b38797b5b5738173715387b1b13073b8b387817387b1b340b140b530b130) = box26277_13_gram55_run0 :=
  box26277_13_gram55_run0_eq

def box26277_13_gram55 : Tree 12 := .close 30 0x90b49053937194519051b43093b891b8b38797b5b573817387b19871b130b38797b5b5738173715387b1b13073b8b387817387b1b340b140b530b130
private theorem box26277_13_gram55_checked : box26277_13_gram55.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box26277_13_gram55_run (by decide +kernel)

private def box26277_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram54_right.bind (run row26277Orientation.signs 23 0x80b780738732703287b13250b13082b752b7b387b2878273817387b1b530b230b13073b8b38787b1b340b140b130))).map Grid.toRows)
private def box26277_13_gram56_run0 : Option (Grid 12) := box26277_13_gram56_run0Rows.map Grid.ofRows
private theorem box26277_13_gram56_run0_eq : (box26277_13_gram54_right.bind (run row26277Orientation.signs 23 0x80b780738732703287b13250b13082b752b7b387b2878273817387b1b530b230b13073b8b38787b1b340b140b130)) = box26277_13_gram56_run0 := by decide +kernel

private theorem box26277_13_gram56_run : box26277_13_gram54_right.bind (run row26277Orientation.signs 23 0x80b780738732703287b13250b13082b752b7b387b2878273817387b1b530b230b13073b8b38787b1b340b140b130) = box26277_13_gram56_run0 :=
  box26277_13_gram56_run0_eq

def box26277_13_gram56 : Tree 12 := .close 23 0x80b780738732703287b13250b13082b752b7b387b2878273817387b1b530b230b13073b8b38787b1b340b140b130
private theorem box26277_13_gram56_checked : box26277_13_gram56.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box26277_13_gram56_run (by decide +kernel)

def box26277_13_gram54 : Tree 12 := .split 30 0xb387916587b1325071408764736452738463703286b13250b6406540b3406340b1406140b130b32063107153b6726072534150415470b27076407320 0 11 (192958717578682) box26277_13_gram55 box26277_13_gram56
private theorem box26277_13_gram54_checked : box26277_13_gram54.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box26277_13_gram54_run box26277_13_gram54_left_eq box26277_13_gram54_right_eq box26277_13_gram55_checked box26277_13_gram56_checked

def box26277_13_gram50 : Tree 12 := .split 1 0xb340 0 7 (106364620958415) box26277_13_gram51 box26277_13_gram54
private theorem box26277_13_gram50_checked : box26277_13_gram50.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box26277_13_gram50_run box26277_13_gram50_left_eq box26277_13_gram50_right_eq box26277_13_gram51_checked box26277_13_gram54_checked

def box26277_13_gram42 : Tree 12 := .split 4 0x7032504154703270 0 11 (176957449321791) box26277_13_gram43 box26277_13_gram50
private theorem box26277_13_gram42_checked : box26277_13_gram42.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box26277_13_gram42_run box26277_13_gram42_left_eq box26277_13_gram42_right_eq box26277_13_gram43_checked box26277_13_gram50_checked

def box26277_13_gram28 : Tree 12 := .split 0 0x0 0 7 (80526323947531) box26277_13_gram29 box26277_13_gram42
theorem box26277_13_gram28_checked : box26277_13_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box26277_13_gram28_run box26277_13_gram28_left_eq box26277_13_gram28_right_eq box26277_13_gram29_checked box26277_13_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
