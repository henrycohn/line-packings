module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box12.Bounds

/-! # Gram checks for row 26277 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26277_12_gram28_run : box26277_12_gram6_right.bind (run row26277Orientation.signs 0 0x0) = box26277_12_gram6_right :=
  run_from_zero row26277Orientation.signs 0 box26277_12_gram6_right

private def box26277_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram6_right 0 0 0 7 (80662067664412) false).map Grid.toRows)
private def box26277_12_gram28_left : Option (Grid 12) := box26277_12_gram28_leftRows.map Grid.ofRows
private theorem box26277_12_gram28_left_eq : splitChild? row26277Orientation.signs box26277_12_gram6_right 0 0 0 7 (80662067664412) false = box26277_12_gram28_left := by decide +kernel

private def box26277_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram6_right 0 0 0 7 (80662067664412) true).map Grid.toRows)
private def box26277_12_gram28_right : Option (Grid 12) := box26277_12_gram28_rightRows.map Grid.ofRows
private theorem box26277_12_gram28_right_eq : splitChild? row26277Orientation.signs box26277_12_gram6_right 0 0 0 7 (80662067664412) true = box26277_12_gram28_right := by decide +kernel

private theorem box26277_12_gram29_run : box26277_12_gram28_left.bind (run row26277Orientation.signs 0 0x0) = box26277_12_gram28_left :=
  run_from_zero row26277Orientation.signs 0 box26277_12_gram28_left

private def box26277_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram28_left 0 0 0 11 (176249998527298) false).map Grid.toRows)
private def box26277_12_gram29_left : Option (Grid 12) := box26277_12_gram29_leftRows.map Grid.ofRows
private theorem box26277_12_gram29_left_eq : splitChild? row26277Orientation.signs box26277_12_gram28_left 0 0 0 11 (176249998527298) false = box26277_12_gram29_left := by decide +kernel

private def box26277_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram28_left 0 0 0 11 (176249998527298) true).map Grid.toRows)
private def box26277_12_gram29_right : Option (Grid 12) := box26277_12_gram29_rightRows.map Grid.ofRows
private theorem box26277_12_gram29_right_eq : splitChild? row26277Orientation.signs box26277_12_gram28_left 0 0 0 11 (176249998527298) true = box26277_12_gram29_right := by decide +kernel

private def box26277_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram29_left.bind (run row26277Orientation.signs 1 0xb370))).map Grid.toRows)
private def box26277_12_gram30_run0 : Option (Grid 12) := box26277_12_gram30_run0Rows.map Grid.ofRows
private theorem box26277_12_gram30_run0_eq : (box26277_12_gram29_left.bind (run row26277Orientation.signs 1 0xb370)) = box26277_12_gram30_run0 := by decide +kernel

private theorem box26277_12_gram30_run : box26277_12_gram29_left.bind (run row26277Orientation.signs 1 0xb370) = box26277_12_gram30_run0 :=
  box26277_12_gram30_run0_eq

private def box26277_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram30_run0 0 0 0 7 (53625114574435) false).map Grid.toRows)
private def box26277_12_gram30_left : Option (Grid 12) := box26277_12_gram30_leftRows.map Grid.ofRows
private theorem box26277_12_gram30_left_eq : splitChild? row26277Orientation.signs box26277_12_gram30_run0 0 0 0 7 (53625114574435) false = box26277_12_gram30_left := by decide +kernel

private def box26277_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram30_run0 0 0 0 7 (53625114574435) true).map Grid.toRows)
private def box26277_12_gram30_right : Option (Grid 12) := box26277_12_gram30_rightRows.map Grid.ofRows
private theorem box26277_12_gram30_right_eq : splitChild? row26277Orientation.signs box26277_12_gram30_run0 0 0 0 7 (53625114574435) true = box26277_12_gram30_right := by decide +kernel

private def box26277_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram30_left.bind (run row26277Orientation.signs 10 0x80b787b080b787b080b7847380b3b340b4707340))).map Grid.toRows)
private def box26277_12_gram31_run0 : Option (Grid 12) := box26277_12_gram31_run0Rows.map Grid.ofRows
private theorem box26277_12_gram31_run0_eq : (box26277_12_gram30_left.bind (run row26277Orientation.signs 10 0x80b787b080b787b080b7847380b3b340b4707340)) = box26277_12_gram31_run0 := by decide +kernel

private theorem box26277_12_gram31_run : box26277_12_gram30_left.bind (run row26277Orientation.signs 10 0x80b787b080b787b080b7847380b3b340b4707340) = box26277_12_gram31_run0 :=
  box26277_12_gram31_run0_eq

private def box26277_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram31_run0 0 0 0 11 (160079722826627) false).map Grid.toRows)
private def box26277_12_gram31_left : Option (Grid 12) := box26277_12_gram31_leftRows.map Grid.ofRows
private theorem box26277_12_gram31_left_eq : splitChild? row26277Orientation.signs box26277_12_gram31_run0 0 0 0 11 (160079722826627) false = box26277_12_gram31_left := by decide +kernel

private def box26277_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram31_run0 0 0 0 11 (160079722826627) true).map Grid.toRows)
private def box26277_12_gram31_right : Option (Grid 12) := box26277_12_gram31_rightRows.map Grid.ofRows
private theorem box26277_12_gram31_right_eq : splitChild? row26277Orientation.signs box26277_12_gram31_run0 0 0 0 11 (160079722826627) true = box26277_12_gram31_right := by decide +kernel

private def box26277_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram31_left.bind (run row26277Orientation.signs 9 0x804384b0b47070b880b7804387b084b0b470))).map Grid.toRows)
private def box26277_12_gram32_run0 : Option (Grid 12) := box26277_12_gram32_run0Rows.map Grid.ofRows
private theorem box26277_12_gram32_run0_eq : (box26277_12_gram31_left.bind (run row26277Orientation.signs 9 0x804384b0b47070b880b7804387b084b0b470)) = box26277_12_gram32_run0 := by decide +kernel

private theorem box26277_12_gram32_run : box26277_12_gram31_left.bind (run row26277Orientation.signs 9 0x804384b0b47070b880b7804387b084b0b470) = box26277_12_gram32_run0 :=
  box26277_12_gram32_run0_eq

def box26277_12_gram32 : Tree 12 := .close 9 0x804384b0b47070b880b7804387b084b0b470
private theorem box26277_12_gram32_checked : box26277_12_gram32.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box26277_12_gram32_run (by decide +kernel)

private def box26277_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram31_right.bind (run row26277Orientation.signs 10 0xb28787b082b0873073b882b780b780b3b270b340))).map Grid.toRows)
private def box26277_12_gram33_run0 : Option (Grid 12) := box26277_12_gram33_run0Rows.map Grid.ofRows
private theorem box26277_12_gram33_run0_eq : (box26277_12_gram31_right.bind (run row26277Orientation.signs 10 0xb28787b082b0873073b882b780b780b3b270b340)) = box26277_12_gram33_run0 := by decide +kernel

private theorem box26277_12_gram33_run : box26277_12_gram31_right.bind (run row26277Orientation.signs 10 0xb28787b082b0873073b882b780b780b3b270b340) = box26277_12_gram33_run0 :=
  box26277_12_gram33_run0_eq

def box26277_12_gram33 : Tree 12 := .close 10 0xb28787b082b0873073b882b780b780b3b270b340
private theorem box26277_12_gram33_checked : box26277_12_gram33.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box26277_12_gram33_run (by decide +kernel)

def box26277_12_gram31 : Tree 12 := .split 10 0x80b787b080b787b080b7847380b3b340b4707340 0 11 (160079722826627) box26277_12_gram32 box26277_12_gram33
private theorem box26277_12_gram31_checked : box26277_12_gram31.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box26277_12_gram31_run box26277_12_gram31_left_eq box26277_12_gram31_right_eq box26277_12_gram32_checked box26277_12_gram33_checked

private def box26277_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram30_right.bind (run row26277Orientation.signs 7 0x80b787b080b780b3b340b4707140))).map Grid.toRows)
private def box26277_12_gram34_run0 : Option (Grid 12) := box26277_12_gram34_run0Rows.map Grid.ofRows
private theorem box26277_12_gram34_run0_eq : (box26277_12_gram30_right.bind (run row26277Orientation.signs 7 0x80b787b080b780b3b340b4707140)) = box26277_12_gram34_run0 := by decide +kernel

private theorem box26277_12_gram34_run : box26277_12_gram30_right.bind (run row26277Orientation.signs 7 0x80b787b080b780b3b340b4707140) = box26277_12_gram34_run0 :=
  box26277_12_gram34_run0_eq

private def box26277_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram34_run0 0 0 0 11 (160079722826627) false).map Grid.toRows)
private def box26277_12_gram34_left : Option (Grid 12) := box26277_12_gram34_leftRows.map Grid.ofRows
private theorem box26277_12_gram34_left_eq : splitChild? row26277Orientation.signs box26277_12_gram34_run0 0 0 0 11 (160079722826627) false = box26277_12_gram34_left := by decide +kernel

private def box26277_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram34_run0 0 0 0 11 (160079722826627) true).map Grid.toRows)
private def box26277_12_gram34_right : Option (Grid 12) := box26277_12_gram34_rightRows.map Grid.ofRows
private theorem box26277_12_gram34_right_eq : splitChild? row26277Orientation.signs box26277_12_gram34_run0 0 0 0 11 (160079722826627) true = box26277_12_gram34_right := by decide +kernel

private def box26277_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram34_left.bind (run row26277Orientation.signs 14 0x80b7804387b084b0873073b880b780b387b187b0b470b340b140b130))).map Grid.toRows)
private def box26277_12_gram35_run0 : Option (Grid 12) := box26277_12_gram35_run0Rows.map Grid.ofRows
private theorem box26277_12_gram35_run0_eq : (box26277_12_gram34_left.bind (run row26277Orientation.signs 14 0x80b7804387b084b0873073b880b780b387b187b0b470b340b140b130)) = box26277_12_gram35_run0 := by decide +kernel

private theorem box26277_12_gram35_run : box26277_12_gram34_left.bind (run row26277Orientation.signs 14 0x80b7804387b084b0873073b880b780b387b187b0b470b340b140b130) = box26277_12_gram35_run0 :=
  box26277_12_gram35_run0_eq

def box26277_12_gram35 : Tree 12 := .close 14 0x80b7804387b084b0873073b880b780b387b187b0b470b340b140b130
private theorem box26277_12_gram35_checked : box26277_12_gram35.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box26277_12_gram35_run (by decide +kernel)

private def box26277_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram34_right.bind (run row26277Orientation.signs 12 0xb38787b0873073b880b7804387b184b187b0b340b140b130))).map Grid.toRows)
private def box26277_12_gram36_run0 : Option (Grid 12) := box26277_12_gram36_run0Rows.map Grid.ofRows
private theorem box26277_12_gram36_run0_eq : (box26277_12_gram34_right.bind (run row26277Orientation.signs 12 0xb38787b0873073b880b7804387b184b187b0b340b140b130)) = box26277_12_gram36_run0 := by decide +kernel

private theorem box26277_12_gram36_run : box26277_12_gram34_right.bind (run row26277Orientation.signs 12 0xb38787b0873073b880b7804387b184b187b0b340b140b130) = box26277_12_gram36_run0 :=
  box26277_12_gram36_run0_eq

def box26277_12_gram36 : Tree 12 := .close 12 0xb38787b0873073b880b7804387b184b187b0b340b140b130
private theorem box26277_12_gram36_checked : box26277_12_gram36.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box26277_12_gram36_run (by decide +kernel)

def box26277_12_gram34 : Tree 12 := .split 7 0x80b787b080b780b3b340b4707140 0 11 (160079722826627) box26277_12_gram35 box26277_12_gram36
private theorem box26277_12_gram34_checked : box26277_12_gram34.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box26277_12_gram34_run box26277_12_gram34_left_eq box26277_12_gram34_right_eq box26277_12_gram35_checked box26277_12_gram36_checked

def box26277_12_gram30 : Tree 12 := .split 1 0xb370 0 7 (53625114574435) box26277_12_gram31 box26277_12_gram34
private theorem box26277_12_gram30_checked : box26277_12_gram30.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box26277_12_gram30_run box26277_12_gram30_left_eq box26277_12_gram30_right_eq box26277_12_gram31_checked box26277_12_gram34_checked

private theorem box26277_12_gram37_run : box26277_12_gram29_right.bind (run row26277Orientation.signs 0 0x0) = box26277_12_gram29_right :=
  run_from_zero row26277Orientation.signs 0 box26277_12_gram29_right

private def box26277_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram29_right 0 0 0 7 (53625114574435) false).map Grid.toRows)
private def box26277_12_gram37_left : Option (Grid 12) := box26277_12_gram37_leftRows.map Grid.ofRows
private theorem box26277_12_gram37_left_eq : splitChild? row26277Orientation.signs box26277_12_gram29_right 0 0 0 7 (53625114574435) false = box26277_12_gram37_left := by decide +kernel

private def box26277_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram29_right 0 0 0 7 (53625114574435) true).map Grid.toRows)
private def box26277_12_gram37_right : Option (Grid 12) := box26277_12_gram37_rightRows.map Grid.ofRows
private theorem box26277_12_gram37_right_eq : splitChild? row26277Orientation.signs box26277_12_gram29_right 0 0 0 7 (53625114574435) true = box26277_12_gram37_right := by decide +kernel

private def box26277_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram37_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130))).map Grid.toRows)
private def box26277_12_gram38_run0 : Option (Grid 12) := box26277_12_gram38_run0Rows.map Grid.ofRows
private theorem box26277_12_gram38_run0_eq : (box26277_12_gram37_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130)) = box26277_12_gram38_run0 := by decide +kernel

private theorem box26277_12_gram38_run : box26277_12_gram37_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130) = box26277_12_gram38_run0 :=
  box26277_12_gram38_run0_eq

def box26277_12_gram38 : Tree 12 := .close 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130
private theorem box26277_12_gram38_checked : box26277_12_gram38.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box26277_12_gram38_run (by decide +kernel)

private def box26277_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram37_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130))).map Grid.toRows)
private def box26277_12_gram39_run0 : Option (Grid 12) := box26277_12_gram39_run0Rows.map Grid.ofRows
private theorem box26277_12_gram39_run0_eq : (box26277_12_gram37_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130)) = box26277_12_gram39_run0 := by decide +kernel

private theorem box26277_12_gram39_run : box26277_12_gram37_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130) = box26277_12_gram39_run0 :=
  box26277_12_gram39_run0_eq

private def box26277_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram39_run0 0 0 0 11 (192420274227969) false).map Grid.toRows)
private def box26277_12_gram39_left : Option (Grid 12) := box26277_12_gram39_leftRows.map Grid.ofRows
private theorem box26277_12_gram39_left_eq : splitChild? row26277Orientation.signs box26277_12_gram39_run0 0 0 0 11 (192420274227969) false = box26277_12_gram39_left := by decide +kernel

private def box26277_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram39_run0 0 0 0 11 (192420274227969) true).map Grid.toRows)
private def box26277_12_gram39_right : Option (Grid 12) := box26277_12_gram39_rightRows.map Grid.ofRows
private theorem box26277_12_gram39_right_eq : splitChild? row26277Orientation.signs box26277_12_gram39_run0 0 0 0 11 (192420274227969) true = box26277_12_gram39_right := by decide +kernel

private def box26277_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram39_left.bind (run row26277Orientation.signs 7 0x70b8873073b880b787b380b3b340))).map Grid.toRows)
private def box26277_12_gram40_run0 : Option (Grid 12) := box26277_12_gram40_run0Rows.map Grid.ofRows
private theorem box26277_12_gram40_run0_eq : (box26277_12_gram39_left.bind (run row26277Orientation.signs 7 0x70b8873073b880b787b380b3b340)) = box26277_12_gram40_run0 := by decide +kernel

private theorem box26277_12_gram40_run : box26277_12_gram39_left.bind (run row26277Orientation.signs 7 0x70b8873073b880b787b380b3b340) = box26277_12_gram40_run0 :=
  box26277_12_gram40_run0_eq

def box26277_12_gram40 : Tree 12 := .close 7 0x70b8873073b880b787b380b3b340
private theorem box26277_12_gram40_checked : box26277_12_gram40.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box26277_12_gram40_run (by decide +kernel)

private def box26277_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram39_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340))).map Grid.toRows)
private def box26277_12_gram41_run0 : Option (Grid 12) := box26277_12_gram41_run0Rows.map Grid.ofRows
private theorem box26277_12_gram41_run0_eq : (box26277_12_gram39_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340)) = box26277_12_gram41_run0 := by decide +kernel

private theorem box26277_12_gram41_run : box26277_12_gram39_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340) = box26277_12_gram41_run0 :=
  box26277_12_gram41_run0_eq

def box26277_12_gram41 : Tree 12 := .close 10 0x82b782b18730b13073b880b787b382b0b270b340
private theorem box26277_12_gram41_checked : box26277_12_gram41.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box26277_12_gram41_run (by decide +kernel)

def box26277_12_gram39 : Tree 12 := .split 6 0x80b7b3702170734071407130 0 11 (192420274227969) box26277_12_gram40 box26277_12_gram41
private theorem box26277_12_gram39_checked : box26277_12_gram39.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box26277_12_gram39_run box26277_12_gram39_left_eq box26277_12_gram39_right_eq box26277_12_gram40_checked box26277_12_gram41_checked

def box26277_12_gram37 : Tree 12 := .split 0 0x0 0 7 (53625114574435) box26277_12_gram38 box26277_12_gram39
private theorem box26277_12_gram37_checked : box26277_12_gram37.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box26277_12_gram37_run box26277_12_gram37_left_eq box26277_12_gram37_right_eq box26277_12_gram38_checked box26277_12_gram39_checked

def box26277_12_gram29 : Tree 12 := .split 0 0x0 0 11 (176249998527298) box26277_12_gram30 box26277_12_gram37
private theorem box26277_12_gram29_checked : box26277_12_gram29.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box26277_12_gram29_run box26277_12_gram29_left_eq box26277_12_gram29_right_eq box26277_12_gram30_checked box26277_12_gram37_checked

private def box26277_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram28_right.bind (run row26277Orientation.signs 4 0x7032547032707640))).map Grid.toRows)
private def box26277_12_gram42_run0 : Option (Grid 12) := box26277_12_gram42_run0Rows.map Grid.ofRows
private theorem box26277_12_gram42_run0_eq : (box26277_12_gram28_right.bind (run row26277Orientation.signs 4 0x7032547032707640)) = box26277_12_gram42_run0 := by decide +kernel

private theorem box26277_12_gram42_run : box26277_12_gram28_right.bind (run row26277Orientation.signs 4 0x7032547032707640) = box26277_12_gram42_run0 :=
  box26277_12_gram42_run0_eq

private def box26277_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram42_run0 0 0 0 11 (176249998527298) false).map Grid.toRows)
private def box26277_12_gram42_left : Option (Grid 12) := box26277_12_gram42_leftRows.map Grid.ofRows
private theorem box26277_12_gram42_left_eq : splitChild? row26277Orientation.signs box26277_12_gram42_run0 0 0 0 11 (176249998527298) false = box26277_12_gram42_left := by decide +kernel

private def box26277_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram42_run0 0 0 0 11 (176249998527298) true).map Grid.toRows)
private def box26277_12_gram42_right : Option (Grid 12) := box26277_12_gram42_rightRows.map Grid.ofRows
private theorem box26277_12_gram42_right_eq : splitChild? row26277Orientation.signs box26277_12_gram42_run0 0 0 0 11 (176249998527298) true = box26277_12_gram42_right := by decide +kernel

private def box26277_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram42_left.bind (run row26277Orientation.signs 9 0x8073b67280b3b273b340b541b341b140b130))).map Grid.toRows)
private def box26277_12_gram43_run0 : Option (Grid 12) := box26277_12_gram43_run0Rows.map Grid.ofRows
private theorem box26277_12_gram43_run0_eq : (box26277_12_gram42_left.bind (run row26277Orientation.signs 9 0x8073b67280b3b273b340b541b341b140b130)) = box26277_12_gram43_run0 := by decide +kernel

private theorem box26277_12_gram43_run : box26277_12_gram42_left.bind (run row26277Orientation.signs 9 0x8073b67280b3b273b340b541b341b140b130) = box26277_12_gram43_run0 :=
  box26277_12_gram43_run0_eq

private def box26277_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram43_run0 0 0 0 7 (106604928303729) false).map Grid.toRows)
private def box26277_12_gram43_left : Option (Grid 12) := box26277_12_gram43_leftRows.map Grid.ofRows
private theorem box26277_12_gram43_left_eq : splitChild? row26277Orientation.signs box26277_12_gram43_run0 0 0 0 7 (106604928303729) false = box26277_12_gram43_left := by decide +kernel

private def box26277_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram43_run0 0 0 0 7 (106604928303729) true).map Grid.toRows)
private def box26277_12_gram43_right : Option (Grid 12) := box26277_12_gram43_rightRows.map Grid.ofRows
private theorem box26277_12_gram43_right_eq : splitChild? row26277Orientation.signs box26277_12_gram43_run0 0 0 0 7 (106604928303729) true = box26277_12_gram43_right := by decide +kernel

private def box26277_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram43_left.bind (run row26277Orientation.signs 6 0xb38787b1b17587b073407140))).map Grid.toRows)
private def box26277_12_gram44_run0 : Option (Grid 12) := box26277_12_gram44_run0Rows.map Grid.ofRows
private theorem box26277_12_gram44_run0_eq : (box26277_12_gram43_left.bind (run row26277Orientation.signs 6 0xb38787b1b17587b073407140)) = box26277_12_gram44_run0 := by decide +kernel

private theorem box26277_12_gram44_run : box26277_12_gram43_left.bind (run row26277Orientation.signs 6 0xb38787b1b17587b073407140) = box26277_12_gram44_run0 :=
  box26277_12_gram44_run0_eq

private def box26277_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram44_run0 0 0 0 11 (160079722826627) false).map Grid.toRows)
private def box26277_12_gram44_left : Option (Grid 12) := box26277_12_gram44_leftRows.map Grid.ofRows
private theorem box26277_12_gram44_left_eq : splitChild? row26277Orientation.signs box26277_12_gram44_run0 0 0 0 11 (160079722826627) false = box26277_12_gram44_left := by decide +kernel

private def box26277_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram44_run0 0 0 0 11 (160079722826627) true).map Grid.toRows)
private def box26277_12_gram44_right : Option (Grid 12) := box26277_12_gram44_rightRows.map Grid.ofRows
private theorem box26277_12_gram44_right_eq : splitChild? row26277Orientation.signs box26277_12_gram44_run0 0 0 0 11 (160079722826627) true = box26277_12_gram44_right := by decide +kernel

private def box26277_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram44_left.bind (run row26277Orientation.signs 16 0x80b7b38780b387b080b7b38780b387b080b7b38780b387b142b0b270b340b140))).map Grid.toRows)
private def box26277_12_gram45_run0 : Option (Grid 12) := box26277_12_gram45_run0Rows.map Grid.ofRows
private theorem box26277_12_gram45_run0_eq : (box26277_12_gram44_left.bind (run row26277Orientation.signs 16 0x80b7b38780b387b080b7b38780b387b080b7b38780b387b142b0b270b340b140)) = box26277_12_gram45_run0 := by decide +kernel

private theorem box26277_12_gram45_run : box26277_12_gram44_left.bind (run row26277Orientation.signs 16 0x80b7b38780b387b080b7b38780b387b080b7b38780b387b142b0b270b340b140) = box26277_12_gram45_run0 :=
  box26277_12_gram45_run0_eq

private def box26277_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram45_run0 0 0 0 7 (93633497984070) false).map Grid.toRows)
private def box26277_12_gram45_left : Option (Grid 12) := box26277_12_gram45_leftRows.map Grid.ofRows
private theorem box26277_12_gram45_left_eq : splitChild? row26277Orientation.signs box26277_12_gram45_run0 0 0 0 7 (93633497984070) false = box26277_12_gram45_left := by decide +kernel

private def box26277_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram45_run0 0 0 0 7 (93633497984070) true).map Grid.toRows)
private def box26277_12_gram45_right : Option (Grid 12) := box26277_12_gram45_rightRows.map Grid.ofRows
private theorem box26277_12_gram45_right_eq : splitChild? row26277Orientation.signs box26277_12_gram45_run0 0 0 0 7 (93633497984070) true = box26277_12_gram45_right := by decide +kernel

private def box26277_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram45_left.bind (run row26277Orientation.signs 8 0x807487b0843080b7804387b084b0b470))).map Grid.toRows)
private def box26277_12_gram46_run0 : Option (Grid 12) := box26277_12_gram46_run0Rows.map Grid.ofRows
private theorem box26277_12_gram46_run0_eq : (box26277_12_gram45_left.bind (run row26277Orientation.signs 8 0x807487b0843080b7804387b084b0b470)) = box26277_12_gram46_run0 := by decide +kernel

private theorem box26277_12_gram46_run : box26277_12_gram45_left.bind (run row26277Orientation.signs 8 0x807487b0843080b7804387b084b0b470) = box26277_12_gram46_run0 :=
  box26277_12_gram46_run0_eq

def box26277_12_gram46 : Tree 12 := .close 8 0x807487b0843080b7804387b084b0b470
private theorem box26277_12_gram46_checked : box26277_12_gram46.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box26277_12_gram46_run (by decide +kernel)

private def box26277_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram45_right.bind (run row26277Orientation.signs 32 0x975397b15390935093b891b890b7b387908797b5978591656574b57385738173807387b1987190515341504187b07640b340b13085b780b7b387918797b5b17591656574b57381738043607276425471b54187b084b0b4704270764073407140))).map Grid.toRows)
private def box26277_12_gram47_run0 : Option (Grid 12) := box26277_12_gram47_run0Rows.map Grid.ofRows
private theorem box26277_12_gram47_run0_eq : (box26277_12_gram45_right.bind (run row26277Orientation.signs 32 0x975397b15390935093b891b890b7b387908797b5978591656574b57385738173807387b1987190515341504187b07640b340b13085b780b7b387918797b5b17591656574b57381738043607276425471b54187b084b0b4704270764073407140)) = box26277_12_gram47_run0 := by decide +kernel

private def box26277_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram47_run0.bind (run row26277Orientation.signs 16 0x975397b15390935093b891b890b7b387908797b5978591656574b57385738173))).map Grid.toRows)
private def box26277_12_gram47_run32 : Option (Grid 12) := box26277_12_gram47_run32Rows.map Grid.ofRows
private theorem box26277_12_gram47_run32_eq : (box26277_12_gram47_run0.bind (run row26277Orientation.signs 16 0x975397b15390935093b891b890b7b387908797b5978591656574b57385738173)) = box26277_12_gram47_run32 := by decide +kernel

private theorem box26277_12_gram47_run : box26277_12_gram45_right.bind (run row26277Orientation.signs 48 0x975397b15390935093b891b890b7b387908797b5978591656574b57385738173807387b1987190515341504187b07640b340b13085b780b7b387918797b5b17591656574b57381738043607276425471b54187b084b0b4704270764073407140) = box26277_12_gram47_run32 :=
  run_from_eq row26277Orientation.signs 32 16 0x975397b15390935093b891b890b7b387908797b5978591656574b57385738173807387b1987190515341504187b07640b340b13085b780b7b387918797b5b17591656574b57381738043607276425471b54187b084b0b4704270764073407140 box26277_12_gram47_run0_eq (box26277_12_gram47_run32_eq)

def box26277_12_gram47 : Tree 12 := .close 48 0x975397b15390935093b891b890b7b387908797b5978591656574b57385738173807387b1987190515341504187b07640b340b13085b780b7b387918797b5b17591656574b57381738043607276425471b54187b084b0b4704270764073407140
private theorem box26277_12_gram47_checked : box26277_12_gram47.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box26277_12_gram47_run (by decide +kernel)

def box26277_12_gram45 : Tree 12 := .split 16 0x80b7b38780b387b080b7b38780b387b080b7b38780b387b142b0b270b340b140 0 7 (93633497984070) box26277_12_gram46 box26277_12_gram47
private theorem box26277_12_gram45_checked : box26277_12_gram45.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box26277_12_gram45_run box26277_12_gram45_left_eq box26277_12_gram45_right_eq box26277_12_gram46_checked box26277_12_gram47_checked

private def box26277_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram44_right.bind (run row26277Orientation.signs 32 0x30b880b7807387b18740b140b4308430b130813080b7b387807387b1b130813080b7b387807387b1b13073b8b387814387b184b0b3408430b13073b880b7b38780b3817387b1b470b340b140b130))).map Grid.toRows)
private def box26277_12_gram48_run0 : Option (Grid 12) := box26277_12_gram48_run0Rows.map Grid.ofRows
private theorem box26277_12_gram48_run0_eq : (box26277_12_gram44_right.bind (run row26277Orientation.signs 32 0x30b880b7807387b18740b140b4308430b130813080b7b387807387b1b130813080b7b387807387b1b13073b8b387814387b184b0b3408430b13073b880b7b38780b3817387b1b470b340b140b130)) = box26277_12_gram48_run0 := by decide +kernel

private def box26277_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram48_run0.bind (run row26277Orientation.signs 7 0x30b880b7807387b18740b140b430))).map Grid.toRows)
private def box26277_12_gram48_run32 : Option (Grid 12) := box26277_12_gram48_run32Rows.map Grid.ofRows
private theorem box26277_12_gram48_run32_eq : (box26277_12_gram48_run0.bind (run row26277Orientation.signs 7 0x30b880b7807387b18740b140b430)) = box26277_12_gram48_run32 := by decide +kernel

private theorem box26277_12_gram48_run : box26277_12_gram44_right.bind (run row26277Orientation.signs 39 0x30b880b7807387b18740b140b4308430b130813080b7b387807387b1b130813080b7b387807387b1b13073b8b387814387b184b0b3408430b13073b880b7b38780b3817387b1b470b340b140b130) = box26277_12_gram48_run32 :=
  run_from_eq row26277Orientation.signs 32 7 0x30b880b7807387b18740b140b4308430b130813080b7b387807387b1b130813080b7b387807387b1b13073b8b387814387b184b0b3408430b13073b880b7b38780b3817387b1b470b340b140b130 box26277_12_gram48_run0_eq (box26277_12_gram48_run32_eq)

def box26277_12_gram48 : Tree 12 := .close 39 0x30b880b7807387b18740b140b4308430b130813080b7b387807387b1b130813080b7b387807387b1b13073b8b387814387b184b0b3408430b13073b880b7b38780b3817387b1b470b340b140b130
private theorem box26277_12_gram48_checked : box26277_12_gram48.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box26277_12_gram48_run (by decide +kernel)

def box26277_12_gram44 : Tree 12 := .split 6 0xb38787b1b17587b073407140 0 11 (160079722826627) box26277_12_gram45 box26277_12_gram48
private theorem box26277_12_gram44_checked : box26277_12_gram44.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box26277_12_gram44_run box26277_12_gram44_left_eq box26277_12_gram44_right_eq box26277_12_gram45_checked box26277_12_gram48_checked

private def box26277_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram43_right.bind (run row26277Orientation.signs 32 0x938798a69875937597b385739753875396538653935085b993b896a8907590b498738573975387b186b193719450b13093b8b3879475907590b491738173975387b19871b13093b893b7b38797b59475817387b198717140b530b130b38797b58173703287b13250b530b130b3878173715387b17140b130b3879165736452738173703287b13250b640654063407140b1306310b38771536072703287b15341504187b054703270764071407320))).map Grid.toRows)
private def box26277_12_gram49_run0 : Option (Grid 12) := box26277_12_gram49_run0Rows.map Grid.ofRows
private theorem box26277_12_gram49_run0_eq : (box26277_12_gram43_right.bind (run row26277Orientation.signs 32 0x938798a69875937597b385739753875396538653935085b993b896a8907590b498738573975387b186b193719450b13093b8b3879475907590b491738173975387b19871b13093b893b7b38797b59475817387b198717140b530b130b38797b58173703287b13250b530b130b3878173715387b17140b130b3879165736452738173703287b13250b640654063407140b1306310b38771536072703287b15341504187b054703270764071407320)) = box26277_12_gram49_run0 := by decide +kernel

private def box26277_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram49_run0.bind (run row26277Orientation.signs 32 0x938798a69875937597b385739753875396538653935085b993b896a8907590b498738573975387b186b193719450b13093b8b3879475907590b491738173975387b19871b13093b893b7b38797b59475817387b198717140b530b130b38797b58173703287b13250b530b130b387))).map Grid.toRows)
private def box26277_12_gram49_run32 : Option (Grid 12) := box26277_12_gram49_run32Rows.map Grid.ofRows
private theorem box26277_12_gram49_run32_eq : (box26277_12_gram49_run0.bind (run row26277Orientation.signs 32 0x938798a69875937597b385739753875396538653935085b993b896a8907590b498738573975387b186b193719450b13093b8b3879475907590b491738173975387b19871b13093b893b7b38797b59475817387b198717140b530b130b38797b58173703287b13250b530b130b387)) = box26277_12_gram49_run32 := by decide +kernel

private def box26277_12_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram49_run32.bind (run row26277Orientation.signs 23 0x938798a69875937597b385739753875396538653935085b993b896a8907590b498738573975387b186b193719450))).map Grid.toRows)
private def box26277_12_gram49_run64 : Option (Grid 12) := box26277_12_gram49_run64Rows.map Grid.ofRows
private theorem box26277_12_gram49_run64_eq : (box26277_12_gram49_run32.bind (run row26277Orientation.signs 23 0x938798a69875937597b385739753875396538653935085b993b896a8907590b498738573975387b186b193719450)) = box26277_12_gram49_run64 := by decide +kernel

private theorem box26277_12_gram49_run : box26277_12_gram43_right.bind (run row26277Orientation.signs 87 0x938798a69875937597b385739753875396538653935085b993b896a8907590b498738573975387b186b193719450b13093b8b3879475907590b491738173975387b19871b13093b893b7b38797b59475817387b198717140b530b130b38797b58173703287b13250b530b130b3878173715387b17140b130b3879165736452738173703287b13250b640654063407140b1306310b38771536072703287b15341504187b054703270764071407320) = box26277_12_gram49_run64 :=
  run_from_eq row26277Orientation.signs 32 55 0x938798a69875937597b385739753875396538653935085b993b896a8907590b498738573975387b186b193719450b13093b8b3879475907590b491738173975387b19871b13093b893b7b38797b59475817387b198717140b530b130b38797b58173703287b13250b530b130b3878173715387b17140b130b3879165736452738173703287b13250b640654063407140b1306310b38771536072703287b15341504187b054703270764071407320 box26277_12_gram49_run0_eq (run_from_eq row26277Orientation.signs 32 23 0x938798a69875937597b385739753875396538653935085b993b896a8907590b498738573975387b186b193719450b13093b8b3879475907590b491738173975387b19871b13093b893b7b38797b59475817387b198717140b530b130b38797b58173703287b13250b530b130b387 box26277_12_gram49_run32_eq (box26277_12_gram49_run64_eq))

def box26277_12_gram49 : Tree 12 := .close 87 0x938798a69875937597b385739753875396538653935085b993b896a8907590b498738573975387b186b193719450b13093b8b3879475907590b491738173975387b19871b13093b893b7b38797b59475817387b198717140b530b130b38797b58173703287b13250b530b130b3878173715387b17140b130b3879165736452738173703287b13250b640654063407140b1306310b38771536072703287b15341504187b054703270764071407320
private theorem box26277_12_gram49_checked : box26277_12_gram49.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box26277_12_gram49_run (by decide +kernel)

def box26277_12_gram43 : Tree 12 := .split 9 0x8073b67280b3b273b340b541b341b140b130 0 7 (106604928303729) box26277_12_gram44 box26277_12_gram49
private theorem box26277_12_gram43_checked : box26277_12_gram43.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box26277_12_gram43_run box26277_12_gram43_left_eq box26277_12_gram43_right_eq box26277_12_gram44_checked box26277_12_gram49_checked

private def box26277_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram42_right.bind (run row26277Orientation.signs 1 0xb340))).map Grid.toRows)
private def box26277_12_gram50_run0 : Option (Grid 12) := box26277_12_gram50_run0Rows.map Grid.ofRows
private theorem box26277_12_gram50_run0_eq : (box26277_12_gram42_right.bind (run row26277Orientation.signs 1 0xb340)) = box26277_12_gram50_run0 := by decide +kernel

private theorem box26277_12_gram50_run : box26277_12_gram42_right.bind (run row26277Orientation.signs 1 0xb340) = box26277_12_gram50_run0 :=
  box26277_12_gram50_run0_eq

private def box26277_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram50_run0 0 0 0 7 (106604928303729) false).map Grid.toRows)
private def box26277_12_gram50_left : Option (Grid 12) := box26277_12_gram50_leftRows.map Grid.ofRows
private theorem box26277_12_gram50_left_eq : splitChild? row26277Orientation.signs box26277_12_gram50_run0 0 0 0 7 (106604928303729) false = box26277_12_gram50_left := by decide +kernel

private def box26277_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram50_run0 0 0 0 7 (106604928303729) true).map Grid.toRows)
private def box26277_12_gram50_right : Option (Grid 12) := box26277_12_gram50_rightRows.map Grid.ofRows
private theorem box26277_12_gram50_right_eq : splitChild? row26277Orientation.signs box26277_12_gram50_run0 0 0 0 7 (106604928303729) true = box26277_12_gram50_right := by decide +kernel

private def box26277_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram50_left.bind (run row26277Orientation.signs 4 0x8073b37073407140))).map Grid.toRows)
private def box26277_12_gram51_run0 : Option (Grid 12) := box26277_12_gram51_run0Rows.map Grid.ofRows
private theorem box26277_12_gram51_run0_eq : (box26277_12_gram50_left.bind (run row26277Orientation.signs 4 0x8073b37073407140)) = box26277_12_gram51_run0 := by decide +kernel

private theorem box26277_12_gram51_run : box26277_12_gram50_left.bind (run row26277Orientation.signs 4 0x8073b37073407140) = box26277_12_gram51_run0 :=
  box26277_12_gram51_run0_eq

private def box26277_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram51_run0 0 0 0 11 (192420274227969) false).map Grid.toRows)
private def box26277_12_gram51_left : Option (Grid 12) := box26277_12_gram51_leftRows.map Grid.ofRows
private theorem box26277_12_gram51_left_eq : splitChild? row26277Orientation.signs box26277_12_gram51_run0 0 0 0 11 (192420274227969) false = box26277_12_gram51_left := by decide +kernel

private def box26277_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram51_run0 0 0 0 11 (192420274227969) true).map Grid.toRows)
private def box26277_12_gram51_right : Option (Grid 12) := box26277_12_gram51_rightRows.map Grid.ofRows
private theorem box26277_12_gram51_right_eq : splitChild? row26277Orientation.signs box26277_12_gram51_run0 0 0 0 11 (192420274227969) true = box26277_12_gram51_right := by decide +kernel

private def box26277_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram51_left.bind (run row26277Orientation.signs 18 0xb38787b3873073b880b7b387807387b1b340b13073b8b38787b187b0b470b340b140b130))).map Grid.toRows)
private def box26277_12_gram52_run0 : Option (Grid 12) := box26277_12_gram52_run0Rows.map Grid.ofRows
private theorem box26277_12_gram52_run0_eq : (box26277_12_gram51_left.bind (run row26277Orientation.signs 18 0xb38787b3873073b880b7b387807387b1b340b13073b8b38787b187b0b470b340b140b130)) = box26277_12_gram52_run0 := by decide +kernel

private theorem box26277_12_gram52_run : box26277_12_gram51_left.bind (run row26277Orientation.signs 18 0xb38787b3873073b880b7b387807387b1b340b13073b8b38787b187b0b470b340b140b130) = box26277_12_gram52_run0 :=
  box26277_12_gram52_run0_eq

def box26277_12_gram52 : Tree 12 := .close 18 0xb38787b3873073b880b7b387807387b1b340b13073b8b38787b187b0b470b340b140b130
private theorem box26277_12_gram52_checked : box26277_12_gram52.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box26277_12_gram52_run (by decide +kernel)

private def box26277_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram51_right.bind (run row26277Orientation.signs 16 0x73b8873282b13270b130213073b882b03270b34082b780b787b3b470b270b340))).map Grid.toRows)
private def box26277_12_gram53_run0 : Option (Grid 12) := box26277_12_gram53_run0Rows.map Grid.ofRows
private theorem box26277_12_gram53_run0_eq : (box26277_12_gram51_right.bind (run row26277Orientation.signs 16 0x73b8873282b13270b130213073b882b03270b34082b780b787b3b470b270b340)) = box26277_12_gram53_run0 := by decide +kernel

private theorem box26277_12_gram53_run : box26277_12_gram51_right.bind (run row26277Orientation.signs 16 0x73b8873282b13270b130213073b882b03270b34082b780b787b3b470b270b340) = box26277_12_gram53_run0 :=
  box26277_12_gram53_run0_eq

def box26277_12_gram53 : Tree 12 := .close 16 0x73b8873282b13270b130213073b882b03270b34082b780b787b3b470b270b340
private theorem box26277_12_gram53_checked : box26277_12_gram53.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box26277_12_gram53_run (by decide +kernel)

def box26277_12_gram51 : Tree 12 := .split 4 0x8073b37073407140 0 11 (192420274227969) box26277_12_gram52 box26277_12_gram53
private theorem box26277_12_gram51_checked : box26277_12_gram51.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box26277_12_gram51_run box26277_12_gram51_left_eq box26277_12_gram51_right_eq box26277_12_gram52_checked box26277_12_gram53_checked

private def box26277_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram50_right.bind (run row26277Orientation.signs 32 0x7140b387703287b13250714091658764736452738463703286b13250b6406540b3406340b1406140b130b32063107153b6726072534150415470b27076407320))).map Grid.toRows)
private def box26277_12_gram54_run0 : Option (Grid 12) := box26277_12_gram54_run0Rows.map Grid.ofRows
private theorem box26277_12_gram54_run0_eq : (box26277_12_gram50_right.bind (run row26277Orientation.signs 32 0x7140b387703287b13250714091658764736452738463703286b13250b6406540b3406340b1406140b130b32063107153b6726072534150415470b27076407320)) = box26277_12_gram54_run0 := by decide +kernel

private theorem box26277_12_gram54_run : box26277_12_gram50_right.bind (run row26277Orientation.signs 32 0x7140b387703287b13250714091658764736452738463703286b13250b6406540b3406340b1406140b130b32063107153b6726072534150415470b27076407320) = box26277_12_gram54_run0 :=
  box26277_12_gram54_run0_eq

private def box26277_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram54_run0 0 0 0 11 (192420274227969) false).map Grid.toRows)
private def box26277_12_gram54_left : Option (Grid 12) := box26277_12_gram54_leftRows.map Grid.ofRows
private theorem box26277_12_gram54_left_eq : splitChild? row26277Orientation.signs box26277_12_gram54_run0 0 0 0 11 (192420274227969) false = box26277_12_gram54_left := by decide +kernel

private def box26277_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram54_run0 0 0 0 11 (192420274227969) true).map Grid.toRows)
private def box26277_12_gram54_right : Option (Grid 12) := box26277_12_gram54_rightRows.map Grid.ofRows
private theorem box26277_12_gram54_right_eq : splitChild? row26277Orientation.signs box26277_12_gram54_run0 0 0 0 11 (192420274227969) true = box26277_12_gram54_right := by decide +kernel

private def box26277_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram54_left.bind (run row26277Orientation.signs 32 0x905393b893b790b7b3879087978590758532703287b19871325085b782b7918797b5b5738273527381738073715387b1b230b13073b8b38787b1b340b140b530b130))).map Grid.toRows)
private def box26277_12_gram55_run0 : Option (Grid 12) := box26277_12_gram55_run0Rows.map Grid.ofRows
private theorem box26277_12_gram55_run0_eq : (box26277_12_gram54_left.bind (run row26277Orientation.signs 32 0x905393b893b790b7b3879087978590758532703287b19871325085b782b7918797b5b5738273527381738073715387b1b230b13073b8b38787b1b340b140b530b130)) = box26277_12_gram55_run0 := by decide +kernel

private def box26277_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram55_run0.bind (run row26277Orientation.signs 1 0x9053))).map Grid.toRows)
private def box26277_12_gram55_run32 : Option (Grid 12) := box26277_12_gram55_run32Rows.map Grid.ofRows
private theorem box26277_12_gram55_run32_eq : (box26277_12_gram55_run0.bind (run row26277Orientation.signs 1 0x9053)) = box26277_12_gram55_run32 := by decide +kernel

private theorem box26277_12_gram55_run : box26277_12_gram54_left.bind (run row26277Orientation.signs 33 0x905393b893b790b7b3879087978590758532703287b19871325085b782b7918797b5b5738273527381738073715387b1b230b13073b8b38787b1b340b140b530b130) = box26277_12_gram55_run32 :=
  run_from_eq row26277Orientation.signs 32 1 0x905393b893b790b7b3879087978590758532703287b19871325085b782b7918797b5b5738273527381738073715387b1b230b13073b8b38787b1b340b140b530b130 box26277_12_gram55_run0_eq (box26277_12_gram55_run32_eq)

def box26277_12_gram55 : Tree 12 := .close 33 0x905393b893b790b7b3879087978590758532703287b19871325085b782b7918797b5b5738273527381738073715387b1b230b13073b8b38787b1b340b140b530b130
private theorem box26277_12_gram55_checked : box26277_12_gram55.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box26277_12_gram55_run (by decide +kernel)

private def box26277_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram54_right.bind (run row26277Orientation.signs 23 0xb28787b382b3b273b37287323250b23082b752b7b387b287827387b1b530b230b13073b8b38787b1b340b140b130))).map Grid.toRows)
private def box26277_12_gram56_run0 : Option (Grid 12) := box26277_12_gram56_run0Rows.map Grid.ofRows
private theorem box26277_12_gram56_run0_eq : (box26277_12_gram54_right.bind (run row26277Orientation.signs 23 0xb28787b382b3b273b37287323250b23082b752b7b387b287827387b1b530b230b13073b8b38787b1b340b140b130)) = box26277_12_gram56_run0 := by decide +kernel

private theorem box26277_12_gram56_run : box26277_12_gram54_right.bind (run row26277Orientation.signs 23 0xb28787b382b3b273b37287323250b23082b752b7b387b287827387b1b530b230b13073b8b38787b1b340b140b130) = box26277_12_gram56_run0 :=
  box26277_12_gram56_run0_eq

def box26277_12_gram56 : Tree 12 := .close 23 0xb28787b382b3b273b37287323250b23082b752b7b387b287827387b1b530b230b13073b8b38787b1b340b140b130
private theorem box26277_12_gram56_checked : box26277_12_gram56.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box26277_12_gram56_run (by decide +kernel)

def box26277_12_gram54 : Tree 12 := .split 32 0x7140b387703287b13250714091658764736452738463703286b13250b6406540b3406340b1406140b130b32063107153b6726072534150415470b27076407320 0 11 (192420274227969) box26277_12_gram55 box26277_12_gram56
private theorem box26277_12_gram54_checked : box26277_12_gram54.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box26277_12_gram54_run box26277_12_gram54_left_eq box26277_12_gram54_right_eq box26277_12_gram55_checked box26277_12_gram56_checked

def box26277_12_gram50 : Tree 12 := .split 1 0xb340 0 7 (106604928303729) box26277_12_gram51 box26277_12_gram54
private theorem box26277_12_gram50_checked : box26277_12_gram50.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box26277_12_gram50_run box26277_12_gram50_left_eq box26277_12_gram50_right_eq box26277_12_gram51_checked box26277_12_gram54_checked

def box26277_12_gram42 : Tree 12 := .split 4 0x7032547032707640 0 11 (176249998527298) box26277_12_gram43 box26277_12_gram50
private theorem box26277_12_gram42_checked : box26277_12_gram42.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box26277_12_gram42_run box26277_12_gram42_left_eq box26277_12_gram42_right_eq box26277_12_gram43_checked box26277_12_gram50_checked

def box26277_12_gram28 : Tree 12 := .split 0 0x0 0 7 (80662067664412) box26277_12_gram29 box26277_12_gram42
theorem box26277_12_gram28_checked : box26277_12_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box26277_12_gram28_run box26277_12_gram28_left_eq box26277_12_gram28_right_eq box26277_12_gram29_checked box26277_12_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
