module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box10.Bounds

/-! # Gram checks for row 26277 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26277_10_gram24_run : box26277_10_gram6_right.bind (run row26277Orientation.signs 0 0x0) = box26277_10_gram6_right :=
  run_from_zero row26277Orientation.signs 0 box26277_10_gram6_right

private def box26277_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram6_right 0 0 0 7 (80900397867442) false).map Grid.toRows)
private def box26277_10_gram24_left : Option (Grid 12) := box26277_10_gram24_leftRows.map Grid.ofRows
private theorem box26277_10_gram24_left_eq : splitChild? row26277Orientation.signs box26277_10_gram6_right 0 0 0 7 (80900397867442) false = box26277_10_gram24_left := by decide +kernel

private def box26277_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram6_right 0 0 0 7 (80900397867442) true).map Grid.toRows)
private def box26277_10_gram24_right : Option (Grid 12) := box26277_10_gram24_rightRows.map Grid.ofRows
private theorem box26277_10_gram24_right_eq : splitChild? row26277Orientation.signs box26277_10_gram6_right 0 0 0 7 (80900397867442) true = box26277_10_gram24_right := by decide +kernel

private theorem box26277_10_gram25_run : box26277_10_gram24_left.bind (run row26277Orientation.signs 0 0x0) = box26277_10_gram24_left :=
  run_from_zero row26277Orientation.signs 0 box26277_10_gram24_left

private def box26277_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram24_left 0 0 0 11 (174849832668266) false).map Grid.toRows)
private def box26277_10_gram25_left : Option (Grid 12) := box26277_10_gram25_leftRows.map Grid.ofRows
private theorem box26277_10_gram25_left_eq : splitChild? row26277Orientation.signs box26277_10_gram24_left 0 0 0 11 (174849832668266) false = box26277_10_gram25_left := by decide +kernel

private def box26277_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram24_left 0 0 0 11 (174849832668266) true).map Grid.toRows)
private def box26277_10_gram25_right : Option (Grid 12) := box26277_10_gram25_rightRows.map Grid.ofRows
private theorem box26277_10_gram25_right_eq : splitChild? row26277Orientation.signs box26277_10_gram24_left 0 0 0 11 (174849832668266) true = box26277_10_gram25_right := by decide +kernel

private def box26277_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram25_left.bind (run row26277Orientation.signs 5 0x80b787b380b3b340b370))).map Grid.toRows)
private def box26277_10_gram26_run0 : Option (Grid 12) := box26277_10_gram26_run0Rows.map Grid.ofRows
private theorem box26277_10_gram26_run0_eq : (box26277_10_gram25_left.bind (run row26277Orientation.signs 5 0x80b787b380b3b340b370)) = box26277_10_gram26_run0 := by decide +kernel

private theorem box26277_10_gram26_run : box26277_10_gram25_left.bind (run row26277Orientation.signs 5 0x80b787b380b3b340b370) = box26277_10_gram26_run0 :=
  box26277_10_gram26_run0_eq

private def box26277_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram26_run0 0 0 0 7 (52653058365846) false).map Grid.toRows)
private def box26277_10_gram26_left : Option (Grid 12) := box26277_10_gram26_leftRows.map Grid.ofRows
private theorem box26277_10_gram26_left_eq : splitChild? row26277Orientation.signs box26277_10_gram26_run0 0 0 0 7 (52653058365846) false = box26277_10_gram26_left := by decide +kernel

private def box26277_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram26_run0 0 0 0 7 (52653058365846) true).map Grid.toRows)
private def box26277_10_gram26_right : Option (Grid 12) := box26277_10_gram26_rightRows.map Grid.ofRows
private theorem box26277_10_gram26_right_eq : splitChild? row26277Orientation.signs box26277_10_gram26_run0 0 0 0 7 (52653058365846) true = box26277_10_gram26_right := by decide +kernel

private def box26277_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram26_left.bind (run row26277Orientation.signs 13 0x704373b8873080b787b073b880b780b387b0b34080b787b0b470))).map Grid.toRows)
private def box26277_10_gram27_run0 : Option (Grid 12) := box26277_10_gram27_run0Rows.map Grid.ofRows
private theorem box26277_10_gram27_run0_eq : (box26277_10_gram26_left.bind (run row26277Orientation.signs 13 0x704373b8873080b787b073b880b780b387b0b34080b787b0b470)) = box26277_10_gram27_run0 := by decide +kernel

private theorem box26277_10_gram27_run : box26277_10_gram26_left.bind (run row26277Orientation.signs 13 0x704373b8873080b787b073b880b780b387b0b34080b787b0b470) = box26277_10_gram27_run0 :=
  box26277_10_gram27_run0_eq

def box26277_10_gram27 : Tree 12 := .close 13 0x704373b8873080b787b073b880b780b387b0b34080b787b0b470
private theorem box26277_10_gram27_checked : box26277_10_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box26277_10_gram27_run (by decide +kernel)

private def box26277_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram26_right.bind (run row26277Orientation.signs 7 0x80b7847387b0b470734071407130))).map Grid.toRows)
private def box26277_10_gram28_run0 : Option (Grid 12) := box26277_10_gram28_run0Rows.map Grid.ofRows
private theorem box26277_10_gram28_run0_eq : (box26277_10_gram26_right.bind (run row26277Orientation.signs 7 0x80b7847387b0b470734071407130)) = box26277_10_gram28_run0 := by decide +kernel

private theorem box26277_10_gram28_run : box26277_10_gram26_right.bind (run row26277Orientation.signs 7 0x80b7847387b0b470734071407130) = box26277_10_gram28_run0 :=
  box26277_10_gram28_run0_eq

private def box26277_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram28_run0 0 0 0 11 (158348909945012) false).map Grid.toRows)
private def box26277_10_gram28_left : Option (Grid 12) := box26277_10_gram28_leftRows.map Grid.ofRows
private theorem box26277_10_gram28_left_eq : splitChild? row26277Orientation.signs box26277_10_gram28_run0 0 0 0 11 (158348909945012) false = box26277_10_gram28_left := by decide +kernel

private def box26277_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram28_run0 0 0 0 11 (158348909945012) true).map Grid.toRows)
private def box26277_10_gram28_right : Option (Grid 12) := box26277_10_gram28_rightRows.map Grid.ofRows
private theorem box26277_10_gram28_right_eq : splitChild? row26277Orientation.signs box26277_10_gram28_run0 0 0 0 11 (158348909945012) true = box26277_10_gram28_right := by decide +kernel

private def box26277_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram28_left.bind (run row26277Orientation.signs 12 0x80b7804384b0873073b880b787b187b0b470b340b140b130))).map Grid.toRows)
private def box26277_10_gram29_run0 : Option (Grid 12) := box26277_10_gram29_run0Rows.map Grid.ofRows
private theorem box26277_10_gram29_run0_eq : (box26277_10_gram28_left.bind (run row26277Orientation.signs 12 0x80b7804384b0873073b880b787b187b0b470b340b140b130)) = box26277_10_gram29_run0 := by decide +kernel

private theorem box26277_10_gram29_run : box26277_10_gram28_left.bind (run row26277Orientation.signs 12 0x80b7804384b0873073b880b787b187b0b470b340b140b130) = box26277_10_gram29_run0 :=
  box26277_10_gram29_run0_eq

def box26277_10_gram29 : Tree 12 := .close 12 0x80b7804384b0873073b880b787b187b0b470b340b140b130
private theorem box26277_10_gram29_checked : box26277_10_gram29.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box26277_10_gram29_run (by decide +kernel)

private def box26277_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram28_right.bind (run row26277Orientation.signs 16 0xb287827387b0b2703270873073b880b7804387b184b187b0b470b340b140b130))).map Grid.toRows)
private def box26277_10_gram30_run0 : Option (Grid 12) := box26277_10_gram30_run0Rows.map Grid.ofRows
private theorem box26277_10_gram30_run0_eq : (box26277_10_gram28_right.bind (run row26277Orientation.signs 16 0xb287827387b0b2703270873073b880b7804387b184b187b0b470b340b140b130)) = box26277_10_gram30_run0 := by decide +kernel

private theorem box26277_10_gram30_run : box26277_10_gram28_right.bind (run row26277Orientation.signs 16 0xb287827387b0b2703270873073b880b7804387b184b187b0b470b340b140b130) = box26277_10_gram30_run0 :=
  box26277_10_gram30_run0_eq

def box26277_10_gram30 : Tree 12 := .close 16 0xb287827387b0b2703270873073b880b7804387b184b187b0b470b340b140b130
private theorem box26277_10_gram30_checked : box26277_10_gram30.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box26277_10_gram30_run (by decide +kernel)

def box26277_10_gram28 : Tree 12 := .split 7 0x80b7847387b0b470734071407130 0 11 (158348909945012) box26277_10_gram29 box26277_10_gram30
private theorem box26277_10_gram28_checked : box26277_10_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box26277_10_gram28_run box26277_10_gram28_left_eq box26277_10_gram28_right_eq box26277_10_gram29_checked box26277_10_gram30_checked

def box26277_10_gram26 : Tree 12 := .split 5 0x80b787b380b3b340b370 0 7 (52653058365846) box26277_10_gram27 box26277_10_gram28
private theorem box26277_10_gram26_checked : box26277_10_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box26277_10_gram26_run box26277_10_gram26_left_eq box26277_10_gram26_right_eq box26277_10_gram27_checked box26277_10_gram28_checked

private theorem box26277_10_gram31_run : box26277_10_gram25_right.bind (run row26277Orientation.signs 0 0x0) = box26277_10_gram25_right :=
  run_from_zero row26277Orientation.signs 0 box26277_10_gram25_right

private def box26277_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram25_right 0 0 0 7 (52653058365846) false).map Grid.toRows)
private def box26277_10_gram31_left : Option (Grid 12) := box26277_10_gram31_leftRows.map Grid.ofRows
private theorem box26277_10_gram31_left_eq : splitChild? row26277Orientation.signs box26277_10_gram25_right 0 0 0 7 (52653058365846) false = box26277_10_gram31_left := by decide +kernel

private def box26277_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram25_right 0 0 0 7 (52653058365846) true).map Grid.toRows)
private def box26277_10_gram31_right : Option (Grid 12) := box26277_10_gram31_rightRows.map Grid.ofRows
private theorem box26277_10_gram31_right_eq : splitChild? row26277Orientation.signs box26277_10_gram25_right 0 0 0 7 (52653058365846) true = box26277_10_gram31_right := by decide +kernel

private def box26277_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram31_left.bind (run row26277Orientation.signs 15 0x70b880b7807387b282b1b140b13082b7b0728741b2702170734071407130))).map Grid.toRows)
private def box26277_10_gram32_run0 : Option (Grid 12) := box26277_10_gram32_run0Rows.map Grid.ofRows
private theorem box26277_10_gram32_run0_eq : (box26277_10_gram31_left.bind (run row26277Orientation.signs 15 0x70b880b7807387b282b1b140b13082b7b0728741b2702170734071407130)) = box26277_10_gram32_run0 := by decide +kernel

private theorem box26277_10_gram32_run : box26277_10_gram31_left.bind (run row26277Orientation.signs 15 0x70b880b7807387b282b1b140b13082b7b0728741b2702170734071407130) = box26277_10_gram32_run0 :=
  box26277_10_gram32_run0_eq

def box26277_10_gram32 : Tree 12 := .close 15 0x70b880b7807387b282b1b140b13082b7b0728741b2702170734071407130
private theorem box26277_10_gram32_checked : box26277_10_gram32.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box26277_10_gram32_run (by decide +kernel)

private def box26277_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram31_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130))).map Grid.toRows)
private def box26277_10_gram33_run0 : Option (Grid 12) := box26277_10_gram33_run0Rows.map Grid.ofRows
private theorem box26277_10_gram33_run0_eq : (box26277_10_gram31_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130)) = box26277_10_gram33_run0 := by decide +kernel

private theorem box26277_10_gram33_run : box26277_10_gram31_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130) = box26277_10_gram33_run0 :=
  box26277_10_gram33_run0_eq

private def box26277_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram33_run0 0 0 0 11 (191350755391520) false).map Grid.toRows)
private def box26277_10_gram33_left : Option (Grid 12) := box26277_10_gram33_leftRows.map Grid.ofRows
private theorem box26277_10_gram33_left_eq : splitChild? row26277Orientation.signs box26277_10_gram33_run0 0 0 0 11 (191350755391520) false = box26277_10_gram33_left := by decide +kernel

private def box26277_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram33_run0 0 0 0 11 (191350755391520) true).map Grid.toRows)
private def box26277_10_gram33_right : Option (Grid 12) := box26277_10_gram33_rightRows.map Grid.ofRows
private theorem box26277_10_gram33_right_eq : splitChild? row26277Orientation.signs box26277_10_gram33_run0 0 0 0 11 (191350755391520) true = box26277_10_gram33_right := by decide +kernel

private def box26277_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram33_left.bind (run row26277Orientation.signs 9 0x30b880b787b0873073b880b787b380b3b340))).map Grid.toRows)
private def box26277_10_gram34_run0 : Option (Grid 12) := box26277_10_gram34_run0Rows.map Grid.ofRows
private theorem box26277_10_gram34_run0_eq : (box26277_10_gram33_left.bind (run row26277Orientation.signs 9 0x30b880b787b0873073b880b787b380b3b340)) = box26277_10_gram34_run0 := by decide +kernel

private theorem box26277_10_gram34_run : box26277_10_gram33_left.bind (run row26277Orientation.signs 9 0x30b880b787b0873073b880b787b380b3b340) = box26277_10_gram34_run0 :=
  box26277_10_gram34_run0_eq

def box26277_10_gram34 : Tree 12 := .close 9 0x30b880b787b0873073b880b787b380b3b340
private theorem box26277_10_gram34_checked : box26277_10_gram34.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box26277_10_gram34_run (by decide +kernel)

private def box26277_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram33_right.bind (run row26277Orientation.signs 11 0x82b7873073b880b787b382b182b0b270b340b140b130))).map Grid.toRows)
private def box26277_10_gram35_run0 : Option (Grid 12) := box26277_10_gram35_run0Rows.map Grid.ofRows
private theorem box26277_10_gram35_run0_eq : (box26277_10_gram33_right.bind (run row26277Orientation.signs 11 0x82b7873073b880b787b382b182b0b270b340b140b130)) = box26277_10_gram35_run0 := by decide +kernel

private theorem box26277_10_gram35_run : box26277_10_gram33_right.bind (run row26277Orientation.signs 11 0x82b7873073b880b787b382b182b0b270b340b140b130) = box26277_10_gram35_run0 :=
  box26277_10_gram35_run0_eq

def box26277_10_gram35 : Tree 12 := .close 11 0x82b7873073b880b787b382b182b0b270b340b140b130
private theorem box26277_10_gram35_checked : box26277_10_gram35.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box26277_10_gram35_run (by decide +kernel)

def box26277_10_gram33 : Tree 12 := .split 6 0x80b7b3702170734071407130 0 11 (191350755391520) box26277_10_gram34 box26277_10_gram35
private theorem box26277_10_gram33_checked : box26277_10_gram33.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box26277_10_gram33_run box26277_10_gram33_left_eq box26277_10_gram33_right_eq box26277_10_gram34_checked box26277_10_gram35_checked

def box26277_10_gram31 : Tree 12 := .split 0 0x0 0 7 (52653058365846) box26277_10_gram32 box26277_10_gram33
private theorem box26277_10_gram31_checked : box26277_10_gram31.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box26277_10_gram31_run box26277_10_gram31_left_eq box26277_10_gram31_right_eq box26277_10_gram32_checked box26277_10_gram33_checked

def box26277_10_gram25 : Tree 12 := .split 0 0x0 0 11 (174849832668266) box26277_10_gram26 box26277_10_gram31
private theorem box26277_10_gram25_checked : box26277_10_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box26277_10_gram25_run box26277_10_gram25_left_eq box26277_10_gram25_right_eq box26277_10_gram26_checked box26277_10_gram31_checked

private def box26277_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram24_right.bind (run row26277Orientation.signs 3 0x703254703270))).map Grid.toRows)
private def box26277_10_gram36_run0 : Option (Grid 12) := box26277_10_gram36_run0Rows.map Grid.ofRows
private theorem box26277_10_gram36_run0_eq : (box26277_10_gram24_right.bind (run row26277Orientation.signs 3 0x703254703270)) = box26277_10_gram36_run0 := by decide +kernel

private theorem box26277_10_gram36_run : box26277_10_gram24_right.bind (run row26277Orientation.signs 3 0x703254703270) = box26277_10_gram36_run0 :=
  box26277_10_gram36_run0_eq

private def box26277_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram36_run0 0 0 0 11 (174849832668266) false).map Grid.toRows)
private def box26277_10_gram36_left : Option (Grid 12) := box26277_10_gram36_leftRows.map Grid.ofRows
private theorem box26277_10_gram36_left_eq : splitChild? row26277Orientation.signs box26277_10_gram36_run0 0 0 0 11 (174849832668266) false = box26277_10_gram36_left := by decide +kernel

private def box26277_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram36_run0 0 0 0 11 (174849832668266) true).map Grid.toRows)
private def box26277_10_gram36_right : Option (Grid 12) := box26277_10_gram36_rightRows.map Grid.ofRows
private theorem box26277_10_gram36_right_eq : splitChild? row26277Orientation.signs box26277_10_gram36_run0 0 0 0 11 (174849832668266) true = box26277_10_gram36_right := by decide +kernel

private def box26277_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram36_left.bind (run row26277Orientation.signs 7 0x807380b3b340b541b341b140b130))).map Grid.toRows)
private def box26277_10_gram37_run0 : Option (Grid 12) := box26277_10_gram37_run0Rows.map Grid.ofRows
private theorem box26277_10_gram37_run0_eq : (box26277_10_gram36_left.bind (run row26277Orientation.signs 7 0x807380b3b340b541b341b140b130)) = box26277_10_gram37_run0 := by decide +kernel

private theorem box26277_10_gram37_run : box26277_10_gram36_left.bind (run row26277Orientation.signs 7 0x807380b3b340b541b341b140b130) = box26277_10_gram37_run0 :=
  box26277_10_gram37_run0_eq

private def box26277_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram37_run0 0 0 0 7 (107069931814495) false).map Grid.toRows)
private def box26277_10_gram37_left : Option (Grid 12) := box26277_10_gram37_leftRows.map Grid.ofRows
private theorem box26277_10_gram37_left_eq : splitChild? row26277Orientation.signs box26277_10_gram37_run0 0 0 0 7 (107069931814495) false = box26277_10_gram37_left := by decide +kernel

private def box26277_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram37_run0 0 0 0 7 (107069931814495) true).map Grid.toRows)
private def box26277_10_gram37_right : Option (Grid 12) := box26277_10_gram37_rightRows.map Grid.ofRows
private theorem box26277_10_gram37_right_eq : splitChild? row26277Orientation.signs box26277_10_gram37_run0 0 0 0 7 (107069931814495) true = box26277_10_gram37_right := by decide +kernel

private def box26277_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram37_left.bind (run row26277Orientation.signs 9 0xb38787b1b130b38787b1b17587b073407140))).map Grid.toRows)
private def box26277_10_gram38_run0 : Option (Grid 12) := box26277_10_gram38_run0Rows.map Grid.ofRows
private theorem box26277_10_gram38_run0_eq : (box26277_10_gram37_left.bind (run row26277Orientation.signs 9 0xb38787b1b130b38787b1b17587b073407140)) = box26277_10_gram38_run0 := by decide +kernel

private theorem box26277_10_gram38_run : box26277_10_gram37_left.bind (run row26277Orientation.signs 9 0xb38787b1b130b38787b1b17587b073407140) = box26277_10_gram38_run0 :=
  box26277_10_gram38_run0_eq

private def box26277_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram38_run0 0 0 0 11 (158348909945012) false).map Grid.toRows)
private def box26277_10_gram38_left : Option (Grid 12) := box26277_10_gram38_leftRows.map Grid.ofRows
private theorem box26277_10_gram38_left_eq : splitChild? row26277Orientation.signs box26277_10_gram38_run0 0 0 0 11 (158348909945012) false = box26277_10_gram38_left := by decide +kernel

private def box26277_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram38_run0 0 0 0 11 (158348909945012) true).map Grid.toRows)
private def box26277_10_gram38_right : Option (Grid 12) := box26277_10_gram38_rightRows.map Grid.ofRows
private theorem box26277_10_gram38_right_eq : splitChild? row26277Orientation.signs box26277_10_gram38_run0 0 0 0 11 (158348909945012) true = box26277_10_gram38_right := by decide +kernel

private def box26277_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram38_left.bind (run row26277Orientation.signs 32 0x937597b393b8b3879873975387b1b13093b8987093b7b38797b5907590b4b5738143804387b184b0b430843094b780b7b38797b5b573814387b18430b13080b7b3878143804387b1b54184b08430b13073b880b7b38780b3817387b1b340b130))).map Grid.toRows)
private def box26277_10_gram39_run0 : Option (Grid 12) := box26277_10_gram39_run0Rows.map Grid.ofRows
private theorem box26277_10_gram39_run0_eq : (box26277_10_gram38_left.bind (run row26277Orientation.signs 32 0x937597b393b8b3879873975387b1b13093b8987093b7b38797b5907590b4b5738143804387b184b0b430843094b780b7b38797b5b573814387b18430b13080b7b3878143804387b1b54184b08430b13073b880b7b38780b3817387b1b340b130)) = box26277_10_gram39_run0 := by decide +kernel

private def box26277_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram39_run0.bind (run row26277Orientation.signs 16 0x937597b393b8b3879873975387b1b13093b8987093b7b38797b5907590b4b573))).map Grid.toRows)
private def box26277_10_gram39_run32 : Option (Grid 12) := box26277_10_gram39_run32Rows.map Grid.ofRows
private theorem box26277_10_gram39_run32_eq : (box26277_10_gram39_run0.bind (run row26277Orientation.signs 16 0x937597b393b8b3879873975387b1b13093b8987093b7b38797b5907590b4b573)) = box26277_10_gram39_run32 := by decide +kernel

private theorem box26277_10_gram39_run : box26277_10_gram38_left.bind (run row26277Orientation.signs 48 0x937597b393b8b3879873975387b1b13093b8987093b7b38797b5907590b4b5738143804387b184b0b430843094b780b7b38797b5b573814387b18430b13080b7b3878143804387b1b54184b08430b13073b880b7b38780b3817387b1b340b130) = box26277_10_gram39_run32 :=
  run_from_eq row26277Orientation.signs 32 16 0x937597b393b8b3879873975387b1b13093b8987093b7b38797b5907590b4b5738143804387b184b0b430843094b780b7b38797b5b573814387b18430b13080b7b3878143804387b1b54184b08430b13073b880b7b38780b3817387b1b340b130 box26277_10_gram39_run0_eq (box26277_10_gram39_run32_eq)

def box26277_10_gram39 : Tree 12 := .close 48 0x937597b393b8b3879873975387b1b13093b8987093b7b38797b5907590b4b5738143804387b184b0b430843094b780b7b38797b5b573814387b18430b13080b7b3878143804387b1b54184b08430b13073b880b7b38780b3817387b1b340b130
private theorem box26277_10_gram39_checked : box26277_10_gram39.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box26277_10_gram39_run (by decide +kernel)

private def box26277_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram38_right.bind (run row26277Orientation.signs 29 0x30b880b7804387b184b08740b140b430843080b7b3878143804387b184b0b340b140b4308430b130813080b7b38780b387b1b470b340b140b130))).map Grid.toRows)
private def box26277_10_gram40_run0 : Option (Grid 12) := box26277_10_gram40_run0Rows.map Grid.ofRows
private theorem box26277_10_gram40_run0_eq : (box26277_10_gram38_right.bind (run row26277Orientation.signs 29 0x30b880b7804387b184b08740b140b430843080b7b3878143804387b184b0b340b140b4308430b130813080b7b38780b387b1b470b340b140b130)) = box26277_10_gram40_run0 := by decide +kernel

private theorem box26277_10_gram40_run : box26277_10_gram38_right.bind (run row26277Orientation.signs 29 0x30b880b7804387b184b08740b140b430843080b7b3878143804387b184b0b340b140b4308430b130813080b7b38780b387b1b470b340b140b130) = box26277_10_gram40_run0 :=
  box26277_10_gram40_run0_eq

def box26277_10_gram40 : Tree 12 := .close 29 0x30b880b7804387b184b08740b140b430843080b7b3878143804387b184b0b340b140b4308430b130813080b7b38780b387b1b470b340b140b130
private theorem box26277_10_gram40_checked : box26277_10_gram40.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box26277_10_gram40_run (by decide +kernel)

def box26277_10_gram38 : Tree 12 := .split 9 0xb38787b1b130b38787b1b17587b073407140 0 11 (158348909945012) box26277_10_gram39 box26277_10_gram40
private theorem box26277_10_gram38_checked : box26277_10_gram38.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box26277_10_gram38_run box26277_10_gram38_left_eq box26277_10_gram38_right_eq box26277_10_gram39_checked box26277_10_gram40_checked

private def box26277_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram37_right.bind (run row26277Orientation.signs 32 0xb985987597b3b593857397538753935085b993b8b387908790b480b39873975387b193719450b13093b890b7b3879087947590759165736480b3857391738173975387b19871764065407140b13093b893b7b38781736072703287b1987132507640714097b552738173703287b132507140b530b130b3879165736452738173703287b13250654063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320))).map Grid.toRows)
private def box26277_10_gram41_run0 : Option (Grid 12) := box26277_10_gram41_run0Rows.map Grid.ofRows
private theorem box26277_10_gram41_run0_eq : (box26277_10_gram37_right.bind (run row26277Orientation.signs 32 0xb985987597b3b593857397538753935085b993b8b387908790b480b39873975387b193719450b13093b890b7b3879087947590759165736480b3857391738173975387b19871764065407140b13093b893b7b38781736072703287b1987132507640714097b552738173703287b132507140b530b130b3879165736452738173703287b13250654063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320)) = box26277_10_gram41_run0 := by decide +kernel

private def box26277_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram41_run0.bind (run row26277Orientation.signs 32 0xb985987597b3b593857397538753935085b993b8b387908790b480b39873975387b193719450b13093b890b7b3879087947590759165736480b3857391738173975387b19871764065407140b13093b893b7b38781736072703287b1987132507640714097b552738173703287b1))).map Grid.toRows)
private def box26277_10_gram41_run32 : Option (Grid 12) := box26277_10_gram41_run32Rows.map Grid.ofRows
private theorem box26277_10_gram41_run32_eq : (box26277_10_gram41_run0.bind (run row26277Orientation.signs 32 0xb985987597b3b593857397538753935085b993b8b387908790b480b39873975387b193719450b13093b890b7b3879087947590759165736480b3857391738173975387b19871764065407140b13093b893b7b38781736072703287b1987132507640714097b552738173703287b1)) = box26277_10_gram41_run32 := by decide +kernel

private def box26277_10_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram41_run32.bind (run row26277Orientation.signs 23 0xb985987597b3b593857397538753935085b993b8b387908790b480b39873975387b193719450b13093b890b7b387))).map Grid.toRows)
private def box26277_10_gram41_run64 : Option (Grid 12) := box26277_10_gram41_run64Rows.map Grid.ofRows
private theorem box26277_10_gram41_run64_eq : (box26277_10_gram41_run32.bind (run row26277Orientation.signs 23 0xb985987597b3b593857397538753935085b993b8b387908790b480b39873975387b193719450b13093b890b7b387)) = box26277_10_gram41_run64 := by decide +kernel

private theorem box26277_10_gram41_run : box26277_10_gram37_right.bind (run row26277Orientation.signs 87 0xb985987597b3b593857397538753935085b993b8b387908790b480b39873975387b193719450b13093b890b7b3879087947590759165736480b3857391738173975387b19871764065407140b13093b893b7b38781736072703287b1987132507640714097b552738173703287b132507140b530b130b3879165736452738173703287b13250654063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320) = box26277_10_gram41_run64 :=
  run_from_eq row26277Orientation.signs 32 55 0xb985987597b3b593857397538753935085b993b8b387908790b480b39873975387b193719450b13093b890b7b3879087947590759165736480b3857391738173975387b19871764065407140b13093b893b7b38781736072703287b1987132507640714097b552738173703287b132507140b530b130b3879165736452738173703287b13250654063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320 box26277_10_gram41_run0_eq (run_from_eq row26277Orientation.signs 32 23 0xb985987597b3b593857397538753935085b993b8b387908790b480b39873975387b193719450b13093b890b7b3879087947590759165736480b3857391738173975387b19871764065407140b13093b893b7b38781736072703287b1987132507640714097b552738173703287b1 box26277_10_gram41_run32_eq (box26277_10_gram41_run64_eq))

def box26277_10_gram41 : Tree 12 := .close 87 0xb985987597b3b593857397538753935085b993b8b387908790b480b39873975387b193719450b13093b890b7b3879087947590759165736480b3857391738173975387b19871764065407140b13093b893b7b38781736072703287b1987132507640714097b552738173703287b132507140b530b130b3879165736452738173703287b13250654063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320
private theorem box26277_10_gram41_checked : box26277_10_gram41.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box26277_10_gram41_run (by decide +kernel)

def box26277_10_gram37 : Tree 12 := .split 7 0x807380b3b340b541b341b140b130 0 7 (107069931814495) box26277_10_gram38 box26277_10_gram41
private theorem box26277_10_gram37_checked : box26277_10_gram37.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box26277_10_gram37_run box26277_10_gram37_left_eq box26277_10_gram37_right_eq box26277_10_gram38_checked box26277_10_gram41_checked

private theorem box26277_10_gram42_run : box26277_10_gram36_right.bind (run row26277Orientation.signs 0 0x0) = box26277_10_gram36_right :=
  run_from_zero row26277Orientation.signs 0 box26277_10_gram36_right

private def box26277_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram36_right 0 0 0 7 (107069931814495) false).map Grid.toRows)
private def box26277_10_gram42_left : Option (Grid 12) := box26277_10_gram42_leftRows.map Grid.ofRows
private theorem box26277_10_gram42_left_eq : splitChild? row26277Orientation.signs box26277_10_gram36_right 0 0 0 7 (107069931814495) false = box26277_10_gram42_left := by decide +kernel

private def box26277_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram36_right 0 0 0 7 (107069931814495) true).map Grid.toRows)
private def box26277_10_gram42_right : Option (Grid 12) := box26277_10_gram42_rightRows.map Grid.ofRows
private theorem box26277_10_gram42_right_eq : splitChild? row26277Orientation.signs box26277_10_gram36_right 0 0 0 7 (107069931814495) true = box26277_10_gram42_right := by decide +kernel

private def box26277_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram42_left.bind (run row26277Orientation.signs 6 0x21308073b370327073407140))).map Grid.toRows)
private def box26277_10_gram43_run0 : Option (Grid 12) := box26277_10_gram43_run0Rows.map Grid.ofRows
private theorem box26277_10_gram43_run0_eq : (box26277_10_gram42_left.bind (run row26277Orientation.signs 6 0x21308073b370327073407140)) = box26277_10_gram43_run0 := by decide +kernel

private theorem box26277_10_gram43_run : box26277_10_gram42_left.bind (run row26277Orientation.signs 6 0x21308073b370327073407140) = box26277_10_gram43_run0 :=
  box26277_10_gram43_run0_eq

private def box26277_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram43_run0 0 0 0 11 (191350755391520) false).map Grid.toRows)
private def box26277_10_gram43_left : Option (Grid 12) := box26277_10_gram43_leftRows.map Grid.ofRows
private theorem box26277_10_gram43_left_eq : splitChild? row26277Orientation.signs box26277_10_gram43_run0 0 0 0 11 (191350755391520) false = box26277_10_gram43_left := by decide +kernel

private def box26277_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram43_run0 0 0 0 11 (191350755391520) true).map Grid.toRows)
private def box26277_10_gram43_right : Option (Grid 12) := box26277_10_gram43_rightRows.map Grid.ofRows
private theorem box26277_10_gram43_right_eq : splitChild? row26277Orientation.signs box26277_10_gram43_run0 0 0 0 11 (191350755391520) true = box26277_10_gram43_right := by decide +kernel

private def box26277_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram43_left.bind (run row26277Orientation.signs 15 0x30b880b7807387b18730b13073b880b7b387807387b187b0b340b140b130))).map Grid.toRows)
private def box26277_10_gram44_run0 : Option (Grid 12) := box26277_10_gram44_run0Rows.map Grid.ofRows
private theorem box26277_10_gram44_run0_eq : (box26277_10_gram43_left.bind (run row26277Orientation.signs 15 0x30b880b7807387b18730b13073b880b7b387807387b187b0b340b140b130)) = box26277_10_gram44_run0 := by decide +kernel

private theorem box26277_10_gram44_run : box26277_10_gram43_left.bind (run row26277Orientation.signs 15 0x30b880b7807387b18730b13073b880b7b387807387b187b0b340b140b130) = box26277_10_gram44_run0 :=
  box26277_10_gram44_run0_eq

def box26277_10_gram44 : Tree 12 := .close 15 0x30b880b7807387b18730b13073b880b7b387807387b187b0b340b140b130
private theorem box26277_10_gram44_checked : box26277_10_gram44.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box26277_10_gram44_run (by decide +kernel)

private def box26277_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram43_right.bind (run row26277Orientation.signs 14 0x73b8873282b182b03270b140b13073b882b780b787b3b470b270b340))).map Grid.toRows)
private def box26277_10_gram45_run0 : Option (Grid 12) := box26277_10_gram45_run0Rows.map Grid.ofRows
private theorem box26277_10_gram45_run0_eq : (box26277_10_gram43_right.bind (run row26277Orientation.signs 14 0x73b8873282b182b03270b140b13073b882b780b787b3b470b270b340)) = box26277_10_gram45_run0 := by decide +kernel

private theorem box26277_10_gram45_run : box26277_10_gram43_right.bind (run row26277Orientation.signs 14 0x73b8873282b182b03270b140b13073b882b780b787b3b470b270b340) = box26277_10_gram45_run0 :=
  box26277_10_gram45_run0_eq

def box26277_10_gram45 : Tree 12 := .close 14 0x73b8873282b182b03270b140b13073b882b780b787b3b470b270b340
private theorem box26277_10_gram45_checked : box26277_10_gram45.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box26277_10_gram45_run (by decide +kernel)

def box26277_10_gram43 : Tree 12 := .split 6 0x21308073b370327073407140 0 11 (191350755391520) box26277_10_gram44 box26277_10_gram45
private theorem box26277_10_gram43_checked : box26277_10_gram43.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box26277_10_gram43_run box26277_10_gram43_left_eq box26277_10_gram43_right_eq box26277_10_gram44_checked box26277_10_gram45_checked

private def box26277_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram42_right.bind (run row26277Orientation.signs 32 0x80b7b387527380736072703287b1b130b387736487b13250764063407140b130b38752736072703287b132507640714052738732703282b182b0b2703250736452732173846370323250b3406340b1407140b1302130b32063106574527380737153b6726072534150415470b270327076407320))).map Grid.toRows)
private def box26277_10_gram46_run0 : Option (Grid 12) := box26277_10_gram46_run0Rows.map Grid.ofRows
private theorem box26277_10_gram46_run0_eq : (box26277_10_gram42_right.bind (run row26277Orientation.signs 32 0x80b7b387527380736072703287b1b130b387736487b13250764063407140b130b38752736072703287b132507640714052738732703282b182b0b2703250736452732173846370323250b3406340b1407140b1302130b32063106574527380737153b6726072534150415470b270327076407320)) = box26277_10_gram46_run0 := by decide +kernel

private def box26277_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram46_run0.bind (run row26277Orientation.signs 26 0x80b7b387527380736072703287b1b130b387736487b13250764063407140b130b38752736072703287b132507640714052738732))).map Grid.toRows)
private def box26277_10_gram46_run32 : Option (Grid 12) := box26277_10_gram46_run32Rows.map Grid.ofRows
private theorem box26277_10_gram46_run32_eq : (box26277_10_gram46_run0.bind (run row26277Orientation.signs 26 0x80b7b387527380736072703287b1b130b387736487b13250764063407140b130b38752736072703287b132507640714052738732)) = box26277_10_gram46_run32 := by decide +kernel

private theorem box26277_10_gram46_run : box26277_10_gram42_right.bind (run row26277Orientation.signs 58 0x80b7b387527380736072703287b1b130b387736487b13250764063407140b130b38752736072703287b132507640714052738732703282b182b0b2703250736452732173846370323250b3406340b1407140b1302130b32063106574527380737153b6726072534150415470b270327076407320) = box26277_10_gram46_run32 :=
  run_from_eq row26277Orientation.signs 32 26 0x80b7b387527380736072703287b1b130b387736487b13250764063407140b130b38752736072703287b132507640714052738732703282b182b0b2703250736452732173846370323250b3406340b1407140b1302130b32063106574527380737153b6726072534150415470b270327076407320 box26277_10_gram46_run0_eq (box26277_10_gram46_run32_eq)

private def box26277_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram46_run32 0 0 0 11 (191350755391520) false).map Grid.toRows)
private def box26277_10_gram46_left : Option (Grid 12) := box26277_10_gram46_leftRows.map Grid.ofRows
private theorem box26277_10_gram46_left_eq : splitChild? row26277Orientation.signs box26277_10_gram46_run32 0 0 0 11 (191350755391520) false = box26277_10_gram46_left := by decide +kernel

private def box26277_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram46_run32 0 0 0 11 (191350755391520) true).map Grid.toRows)
private def box26277_10_gram46_right : Option (Grid 12) := box26277_10_gram46_rightRows.map Grid.ofRows
private theorem box26277_10_gram46_right_eq : splitChild? row26277Orientation.signs box26277_10_gram46_run32 0 0 0 11 (191350755391520) true = box26277_10_gram46_right := by decide +kernel

private def box26277_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram46_left.bind (run row26277Orientation.signs 32 0x50a9509890b780b750b790a698b597859875a08497b39873b573807397536072a5628532703287b184b19371965132b0a46076406540b1406140b4308430b230b13093b898b785b782b780b7b387b287918793b697b5a285a2659165a084a083b5738573827352738173807371536072703287b184b132b0b27076406540b14071406140b4308430b2308230b130a5b9a3b873b885b780b7b387a486736480b381736072703287b186b184b13250b6407640b3406340b14071406140b5308430b130))).map Grid.toRows)
private def box26277_10_gram47_run0 : Option (Grid 12) := box26277_10_gram47_run0Rows.map Grid.ofRows
private theorem box26277_10_gram47_run0_eq : (box26277_10_gram46_left.bind (run row26277Orientation.signs 32 0x50a9509890b780b750b790a698b597859875a08497b39873b573807397536072a5628532703287b184b19371965132b0a46076406540b1406140b4308430b230b13093b898b785b782b780b7b387b287918793b697b5a285a2659165a084a083b5738573827352738173807371536072703287b184b132b0b27076406540b14071406140b4308430b2308230b130a5b9a3b873b885b780b7b387a486736480b381736072703287b186b184b13250b6407640b3406340b14071406140b5308430b130)) = box26277_10_gram47_run0 := by decide +kernel

private def box26277_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram47_run0.bind (run row26277Orientation.signs 32 0x50a9509890b780b750b790a698b597859875a08497b39873b573807397536072a5628532703287b184b19371965132b0a46076406540b1406140b4308430b230b13093b898b785b782b780b7b387b287918793b697b5a285a2659165a084a083b5738573827352738173807371536072703287b184b132b0b27076406540b1407140))).map Grid.toRows)
private def box26277_10_gram47_run32 : Option (Grid 12) := box26277_10_gram47_run32Rows.map Grid.ofRows
private theorem box26277_10_gram47_run32_eq : (box26277_10_gram47_run0.bind (run row26277Orientation.signs 32 0x50a9509890b780b750b790a698b597859875a08497b39873b573807397536072a5628532703287b184b19371965132b0a46076406540b1406140b4308430b230b13093b898b785b782b780b7b387b287918793b697b5a285a2659165a084a083b5738573827352738173807371536072703287b184b132b0b27076406540b1407140)) = box26277_10_gram47_run32 := by decide +kernel

private def box26277_10_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram47_run32.bind (run row26277Orientation.signs 32 0x50a9509890b780b750b790a698b597859875a08497b39873b573807397536072a5628532703287b184b19371965132b0a46076406540b1406140b4308430b230b130))).map Grid.toRows)
private def box26277_10_gram47_run64 : Option (Grid 12) := box26277_10_gram47_run64Rows.map Grid.ofRows
private theorem box26277_10_gram47_run64_eq : (box26277_10_gram47_run32.bind (run row26277Orientation.signs 32 0x50a9509890b780b750b790a698b597859875a08497b39873b573807397536072a5628532703287b184b19371965132b0a46076406540b1406140b4308430b230b130)) = box26277_10_gram47_run64 := by decide +kernel

private def box26277_10_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram47_run64.bind (run row26277Orientation.signs 1 0x50a9))).map Grid.toRows)
private def box26277_10_gram47_run96 : Option (Grid 12) := box26277_10_gram47_run96Rows.map Grid.ofRows
private theorem box26277_10_gram47_run96_eq : (box26277_10_gram47_run64.bind (run row26277Orientation.signs 1 0x50a9)) = box26277_10_gram47_run96 := by decide +kernel

private theorem box26277_10_gram47_run : box26277_10_gram46_left.bind (run row26277Orientation.signs 97 0x50a9509890b780b750b790a698b597859875a08497b39873b573807397536072a5628532703287b184b19371965132b0a46076406540b1406140b4308430b230b13093b898b785b782b780b7b387b287918793b697b5a285a2659165a084a083b5738573827352738173807371536072703287b184b132b0b27076406540b14071406140b4308430b2308230b130a5b9a3b873b885b780b7b387a486736480b381736072703287b186b184b13250b6407640b3406340b14071406140b5308430b130) = box26277_10_gram47_run96 :=
  run_from_eq row26277Orientation.signs 32 65 0x50a9509890b780b750b790a698b597859875a08497b39873b573807397536072a5628532703287b184b19371965132b0a46076406540b1406140b4308430b230b13093b898b785b782b780b7b387b287918793b697b5a285a2659165a084a083b5738573827352738173807371536072703287b184b132b0b27076406540b14071406140b4308430b2308230b130a5b9a3b873b885b780b7b387a486736480b381736072703287b186b184b13250b6407640b3406340b14071406140b5308430b130 box26277_10_gram47_run0_eq (run_from_eq row26277Orientation.signs 32 33 0x50a9509890b780b750b790a698b597859875a08497b39873b573807397536072a5628532703287b184b19371965132b0a46076406540b1406140b4308430b230b13093b898b785b782b780b7b387b287918793b697b5a285a2659165a084a083b5738573827352738173807371536072703287b184b132b0b27076406540b1407140 box26277_10_gram47_run32_eq (run_from_eq row26277Orientation.signs 32 1 0x50a9509890b780b750b790a698b597859875a08497b39873b573807397536072a5628532703287b184b19371965132b0a46076406540b1406140b4308430b230b130 box26277_10_gram47_run64_eq (box26277_10_gram47_run96_eq)))

def box26277_10_gram47 : Tree 12 := .close 97 0x50a9509890b780b750b790a698b597859875a08497b39873b573807397536072a5628532703287b184b19371965132b0a46076406540b1406140b4308430b230b13093b898b785b782b780b7b387b287918793b697b5a285a2659165a084a083b5738573827352738173807371536072703287b184b132b0b27076406540b14071406140b4308430b2308230b130a5b9a3b873b885b780b7b387a486736480b381736072703287b186b184b13250b6407640b3406340b14071406140b5308430b130
private theorem box26277_10_gram47_checked : box26277_10_gram47.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box26277_10_gram47_run (by decide +kernel)

private def box26277_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram46_right.bind (run row26277Orientation.signs 14 0x80b78073873287b182b13250b13073b882b7b38787b1b340b230b130))).map Grid.toRows)
private def box26277_10_gram48_run0 : Option (Grid 12) := box26277_10_gram48_run0Rows.map Grid.ofRows
private theorem box26277_10_gram48_run0_eq : (box26277_10_gram46_right.bind (run row26277Orientation.signs 14 0x80b78073873287b182b13250b13073b882b7b38787b1b340b230b130)) = box26277_10_gram48_run0 := by decide +kernel

private theorem box26277_10_gram48_run : box26277_10_gram46_right.bind (run row26277Orientation.signs 14 0x80b78073873287b182b13250b13073b882b7b38787b1b340b230b130) = box26277_10_gram48_run0 :=
  box26277_10_gram48_run0_eq

def box26277_10_gram48 : Tree 12 := .close 14 0x80b78073873287b182b13250b13073b882b7b38787b1b340b230b130
private theorem box26277_10_gram48_checked : box26277_10_gram48.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box26277_10_gram48_run (by decide +kernel)

def box26277_10_gram46 : Tree 12 := .split 58 0x80b7b387527380736072703287b1b130b387736487b13250764063407140b130b38752736072703287b132507640714052738732703282b182b0b2703250736452732173846370323250b3406340b1407140b1302130b32063106574527380737153b6726072534150415470b270327076407320 0 11 (191350755391520) box26277_10_gram47 box26277_10_gram48
private theorem box26277_10_gram46_checked : box26277_10_gram46.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box26277_10_gram46_run box26277_10_gram46_left_eq box26277_10_gram46_right_eq box26277_10_gram47_checked box26277_10_gram48_checked

def box26277_10_gram42 : Tree 12 := .split 0 0x0 0 7 (107069931814495) box26277_10_gram43 box26277_10_gram46
private theorem box26277_10_gram42_checked : box26277_10_gram42.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box26277_10_gram42_run box26277_10_gram42_left_eq box26277_10_gram42_right_eq box26277_10_gram43_checked box26277_10_gram46_checked

def box26277_10_gram36 : Tree 12 := .split 3 0x703254703270 0 11 (174849832668266) box26277_10_gram37 box26277_10_gram42
private theorem box26277_10_gram36_checked : box26277_10_gram36.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box26277_10_gram36_run box26277_10_gram36_left_eq box26277_10_gram36_right_eq box26277_10_gram37_checked box26277_10_gram42_checked

def box26277_10_gram24 : Tree 12 := .split 0 0x0 0 7 (80900397867442) box26277_10_gram25 box26277_10_gram36
theorem box26277_10_gram24_checked : box26277_10_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box26277_10_gram24_run box26277_10_gram24_left_eq box26277_10_gram24_right_eq box26277_10_gram25_checked box26277_10_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
