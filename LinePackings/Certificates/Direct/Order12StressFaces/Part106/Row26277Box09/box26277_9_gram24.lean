module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box09.Bounds

/-! # Gram checks for row 26277 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26277_9_gram24_run : box26277_9_gram6_right.bind (run row26277Orientation.signs 0 0x0) = box26277_9_gram6_right :=
  run_from_zero row26277Orientation.signs 0 box26277_9_gram6_right

private def box26277_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram6_right 0 0 0 7 (80480235959032) false).map Grid.toRows)
private def box26277_9_gram24_left : Option (Grid 12) := box26277_9_gram24_leftRows.map Grid.ofRows
private theorem box26277_9_gram24_left_eq : splitChild? row26277Orientation.signs box26277_9_gram6_right 0 0 0 7 (80480235959032) false = box26277_9_gram24_left := by decide +kernel

private def box26277_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram6_right 0 0 0 7 (80480235959032) true).map Grid.toRows)
private def box26277_9_gram24_right : Option (Grid 12) := box26277_9_gram24_rightRows.map Grid.ofRows
private theorem box26277_9_gram24_right_eq : splitChild? row26277Orientation.signs box26277_9_gram6_right 0 0 0 7 (80480235959032) true = box26277_9_gram24_right := by decide +kernel

private theorem box26277_9_gram25_run : box26277_9_gram24_left.bind (run row26277Orientation.signs 0 0x0) = box26277_9_gram24_left :=
  run_from_zero row26277Orientation.signs 0 box26277_9_gram24_left

private def box26277_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram24_left 0 0 0 11 (174156852101113) false).map Grid.toRows)
private def box26277_9_gram25_left : Option (Grid 12) := box26277_9_gram25_leftRows.map Grid.ofRows
private theorem box26277_9_gram25_left_eq : splitChild? row26277Orientation.signs box26277_9_gram24_left 0 0 0 11 (174156852101113) false = box26277_9_gram25_left := by decide +kernel

private def box26277_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram24_left 0 0 0 11 (174156852101113) true).map Grid.toRows)
private def box26277_9_gram25_right : Option (Grid 12) := box26277_9_gram25_rightRows.map Grid.ofRows
private theorem box26277_9_gram25_right_eq : splitChild? row26277Orientation.signs box26277_9_gram24_left 0 0 0 11 (174156852101113) true = box26277_9_gram25_right := by decide +kernel

private def box26277_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram25_left.bind (run row26277Orientation.signs 7 0x80b787b373b880b3b340b370b130))).map Grid.toRows)
private def box26277_9_gram26_run0 : Option (Grid 12) := box26277_9_gram26_run0Rows.map Grid.ofRows
private theorem box26277_9_gram26_run0_eq : (box26277_9_gram25_left.bind (run row26277Orientation.signs 7 0x80b787b373b880b3b340b370b130)) = box26277_9_gram26_run0 := by decide +kernel

private theorem box26277_9_gram26_run : box26277_9_gram25_left.bind (run row26277Orientation.signs 7 0x80b787b373b880b3b340b370b130) = box26277_9_gram26_run0 :=
  box26277_9_gram26_run0_eq

private def box26277_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram26_run0 0 0 0 7 (51898821410473) false).map Grid.toRows)
private def box26277_9_gram26_left : Option (Grid 12) := box26277_9_gram26_leftRows.map Grid.ofRows
private theorem box26277_9_gram26_left_eq : splitChild? row26277Orientation.signs box26277_9_gram26_run0 0 0 0 7 (51898821410473) false = box26277_9_gram26_left := by decide +kernel

private def box26277_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram26_run0 0 0 0 7 (51898821410473) true).map Grid.toRows)
private def box26277_9_gram26_right : Option (Grid 12) := box26277_9_gram26_rightRows.map Grid.ofRows
private theorem box26277_9_gram26_right_eq : splitChild? row26277Orientation.signs box26277_9_gram26_run0 0 0 0 7 (51898821410473) true = box26277_9_gram26_right := by decide +kernel

private def box26277_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram26_left.bind (run row26277Orientation.signs 13 0x734073b870b880b787b0873073b880b787b0b34080b787b0b470))).map Grid.toRows)
private def box26277_9_gram27_run0 : Option (Grid 12) := box26277_9_gram27_run0Rows.map Grid.ofRows
private theorem box26277_9_gram27_run0_eq : (box26277_9_gram26_left.bind (run row26277Orientation.signs 13 0x734073b870b880b787b0873073b880b787b0b34080b787b0b470)) = box26277_9_gram27_run0 := by decide +kernel

private theorem box26277_9_gram27_run : box26277_9_gram26_left.bind (run row26277Orientation.signs 13 0x734073b870b880b787b0873073b880b787b0b34080b787b0b470) = box26277_9_gram27_run0 :=
  box26277_9_gram27_run0_eq

def box26277_9_gram27 : Tree 12 := .close 13 0x734073b870b880b787b0873073b880b787b0b34080b787b0b470
private theorem box26277_9_gram27_checked : box26277_9_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box26277_9_gram27_run (by decide +kernel)

private def box26277_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram26_right.bind (run row26277Orientation.signs 32 0x80b7804387b084b080b7804387b084b080b7804387b084b0804384b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b080b780b384b187b0b340b14080b7847387b0b4707340))).map Grid.toRows)
private def box26277_9_gram28_run0 : Option (Grid 12) := box26277_9_gram28_run0Rows.map Grid.ofRows
private theorem box26277_9_gram28_run0_eq : (box26277_9_gram26_right.bind (run row26277Orientation.signs 32 0x80b7804387b084b080b7804387b084b080b7804387b084b0804384b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b080b780b384b187b0b340b14080b7847387b0b4707340)) = box26277_9_gram28_run0 := by decide +kernel

private def box26277_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram28_run0.bind (run row26277Orientation.signs 16 0x80b7804387b084b080b7804387b084b080b7804387b084b0804384b080b78043))).map Grid.toRows)
private def box26277_9_gram28_run32 : Option (Grid 12) := box26277_9_gram28_run32Rows.map Grid.ofRows
private theorem box26277_9_gram28_run32_eq : (box26277_9_gram28_run0.bind (run row26277Orientation.signs 16 0x80b7804387b084b080b7804387b084b080b7804387b084b0804384b080b78043)) = box26277_9_gram28_run32 := by decide +kernel

private theorem box26277_9_gram28_run : box26277_9_gram26_right.bind (run row26277Orientation.signs 48 0x80b7804387b084b080b7804387b084b080b7804387b084b0804384b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b080b780b384b187b0b340b14080b7847387b0b4707340) = box26277_9_gram28_run32 :=
  run_from_eq row26277Orientation.signs 32 16 0x80b7804387b084b080b7804387b084b080b7804387b084b0804384b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b080b780b384b187b0b340b14080b7847387b0b4707340 box26277_9_gram28_run0_eq (box26277_9_gram28_run32_eq)

private def box26277_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram28_run32 0 0 0 11 (157494157047749) false).map Grid.toRows)
private def box26277_9_gram28_left : Option (Grid 12) := box26277_9_gram28_leftRows.map Grid.ofRows
private theorem box26277_9_gram28_left_eq : splitChild? row26277Orientation.signs box26277_9_gram28_run32 0 0 0 11 (157494157047749) false = box26277_9_gram28_left := by decide +kernel

private def box26277_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram28_run32 0 0 0 11 (157494157047749) true).map Grid.toRows)
private def box26277_9_gram28_right : Option (Grid 12) := box26277_9_gram28_rightRows.map Grid.ofRows
private theorem box26277_9_gram28_right_eq : splitChild? row26277Orientation.signs box26277_9_gram28_run32 0 0 0 11 (157494157047749) true = box26277_9_gram28_right := by decide +kernel

private def box26277_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram28_left.bind (run row26277Orientation.signs 9 0xb8708740843070b880b7804387b084b0b470))).map Grid.toRows)
private def box26277_9_gram29_run0 : Option (Grid 12) := box26277_9_gram29_run0Rows.map Grid.ofRows
private theorem box26277_9_gram29_run0_eq : (box26277_9_gram28_left.bind (run row26277Orientation.signs 9 0xb8708740843070b880b7804387b084b0b470)) = box26277_9_gram29_run0 := by decide +kernel

private theorem box26277_9_gram29_run : box26277_9_gram28_left.bind (run row26277Orientation.signs 9 0xb8708740843070b880b7804387b084b0b470) = box26277_9_gram29_run0 :=
  box26277_9_gram29_run0_eq

def box26277_9_gram29 : Tree 12 := .close 9 0xb8708740843070b880b7804387b084b0b470
private theorem box26277_9_gram29_checked : box26277_9_gram29.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box26277_9_gram29_run (by decide +kernel)

private def box26277_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram28_right.bind (run row26277Orientation.signs 10 0xb870873073b870b880b7804387b084b0b470b340))).map Grid.toRows)
private def box26277_9_gram30_run0 : Option (Grid 12) := box26277_9_gram30_run0Rows.map Grid.ofRows
private theorem box26277_9_gram30_run0_eq : (box26277_9_gram28_right.bind (run row26277Orientation.signs 10 0xb870873073b870b880b7804387b084b0b470b340)) = box26277_9_gram30_run0 := by decide +kernel

private theorem box26277_9_gram30_run : box26277_9_gram28_right.bind (run row26277Orientation.signs 10 0xb870873073b870b880b7804387b084b0b470b340) = box26277_9_gram30_run0 :=
  box26277_9_gram30_run0_eq

def box26277_9_gram30 : Tree 12 := .close 10 0xb870873073b870b880b7804387b084b0b470b340
private theorem box26277_9_gram30_checked : box26277_9_gram30.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box26277_9_gram30_run (by decide +kernel)

def box26277_9_gram28 : Tree 12 := .split 48 0x80b7804387b084b080b7804387b084b080b7804387b084b0804384b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b080b780b384b187b0b340b14080b7847387b0b4707340 0 11 (157494157047749) box26277_9_gram29 box26277_9_gram30
private theorem box26277_9_gram28_checked : box26277_9_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box26277_9_gram28_run box26277_9_gram28_left_eq box26277_9_gram28_right_eq box26277_9_gram29_checked box26277_9_gram30_checked

def box26277_9_gram26 : Tree 12 := .split 7 0x80b787b373b880b3b340b370b130 0 7 (51898821410473) box26277_9_gram27 box26277_9_gram28
private theorem box26277_9_gram26_checked : box26277_9_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box26277_9_gram26_run box26277_9_gram26_left_eq box26277_9_gram26_right_eq box26277_9_gram27_checked box26277_9_gram28_checked

private theorem box26277_9_gram31_run : box26277_9_gram25_right.bind (run row26277Orientation.signs 0 0x0) = box26277_9_gram25_right :=
  run_from_zero row26277Orientation.signs 0 box26277_9_gram25_right

private def box26277_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram25_right 0 0 0 7 (51898821410473) false).map Grid.toRows)
private def box26277_9_gram31_left : Option (Grid 12) := box26277_9_gram31_leftRows.map Grid.ofRows
private theorem box26277_9_gram31_left_eq : splitChild? row26277Orientation.signs box26277_9_gram25_right 0 0 0 7 (51898821410473) false = box26277_9_gram31_left := by decide +kernel

private def box26277_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram25_right 0 0 0 7 (51898821410473) true).map Grid.toRows)
private def box26277_9_gram31_right : Option (Grid 12) := box26277_9_gram31_rightRows.map Grid.ofRows
private theorem box26277_9_gram31_right_eq : splitChild? row26277Orientation.signs box26277_9_gram25_right 0 0 0 7 (51898821410473) true = box26277_9_gram31_right := by decide +kernel

private def box26277_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram31_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130))).map Grid.toRows)
private def box26277_9_gram32_run0 : Option (Grid 12) := box26277_9_gram32_run0Rows.map Grid.ofRows
private theorem box26277_9_gram32_run0_eq : (box26277_9_gram31_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130)) = box26277_9_gram32_run0 := by decide +kernel

private theorem box26277_9_gram32_run : box26277_9_gram31_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130) = box26277_9_gram32_run0 :=
  box26277_9_gram32_run0_eq

def box26277_9_gram32 : Tree 12 := .close 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130
private theorem box26277_9_gram32_checked : box26277_9_gram32.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box26277_9_gram32_run (by decide +kernel)

private def box26277_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram31_right.bind (run row26277Orientation.signs 5 0x80b7b370217071407130))).map Grid.toRows)
private def box26277_9_gram33_run0 : Option (Grid 12) := box26277_9_gram33_run0Rows.map Grid.ofRows
private theorem box26277_9_gram33_run0_eq : (box26277_9_gram31_right.bind (run row26277Orientation.signs 5 0x80b7b370217071407130)) = box26277_9_gram33_run0 := by decide +kernel

private theorem box26277_9_gram33_run : box26277_9_gram31_right.bind (run row26277Orientation.signs 5 0x80b7b370217071407130) = box26277_9_gram33_run0 :=
  box26277_9_gram33_run0_eq

private def box26277_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram33_run0 0 0 0 11 (190819547154477) false).map Grid.toRows)
private def box26277_9_gram33_left : Option (Grid 12) := box26277_9_gram33_leftRows.map Grid.ofRows
private theorem box26277_9_gram33_left_eq : splitChild? row26277Orientation.signs box26277_9_gram33_run0 0 0 0 11 (190819547154477) false = box26277_9_gram33_left := by decide +kernel

private def box26277_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram33_run0 0 0 0 11 (190819547154477) true).map Grid.toRows)
private def box26277_9_gram33_right : Option (Grid 12) := box26277_9_gram33_rightRows.map Grid.ofRows
private theorem box26277_9_gram33_right_eq : splitChild? row26277Orientation.signs box26277_9_gram33_run0 0 0 0 11 (190819547154477) true = box26277_9_gram33_right := by decide +kernel

private def box26277_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram33_left.bind (run row26277Orientation.signs 11 0x30b880b787b0b340873073b880b787b380b3b470b340))).map Grid.toRows)
private def box26277_9_gram34_run0 : Option (Grid 12) := box26277_9_gram34_run0Rows.map Grid.ofRows
private theorem box26277_9_gram34_run0_eq : (box26277_9_gram33_left.bind (run row26277Orientation.signs 11 0x30b880b787b0b340873073b880b787b380b3b470b340)) = box26277_9_gram34_run0 := by decide +kernel

private theorem box26277_9_gram34_run : box26277_9_gram33_left.bind (run row26277Orientation.signs 11 0x30b880b787b0b340873073b880b787b380b3b470b340) = box26277_9_gram34_run0 :=
  box26277_9_gram34_run0_eq

def box26277_9_gram34 : Tree 12 := .close 11 0x30b880b787b0b340873073b880b787b380b3b470b340
private theorem box26277_9_gram34_checked : box26277_9_gram34.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box26277_9_gram34_run (by decide +kernel)

private def box26277_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram33_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340))).map Grid.toRows)
private def box26277_9_gram35_run0 : Option (Grid 12) := box26277_9_gram35_run0Rows.map Grid.ofRows
private theorem box26277_9_gram35_run0_eq : (box26277_9_gram33_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340)) = box26277_9_gram35_run0 := by decide +kernel

private theorem box26277_9_gram35_run : box26277_9_gram33_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340) = box26277_9_gram35_run0 :=
  box26277_9_gram35_run0_eq

def box26277_9_gram35 : Tree 12 := .close 10 0x82b782b18730b13073b880b787b382b0b270b340
private theorem box26277_9_gram35_checked : box26277_9_gram35.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box26277_9_gram35_run (by decide +kernel)

def box26277_9_gram33 : Tree 12 := .split 5 0x80b7b370217071407130 0 11 (190819547154477) box26277_9_gram34 box26277_9_gram35
private theorem box26277_9_gram33_checked : box26277_9_gram33.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box26277_9_gram33_run box26277_9_gram33_left_eq box26277_9_gram33_right_eq box26277_9_gram34_checked box26277_9_gram35_checked

def box26277_9_gram31 : Tree 12 := .split 0 0x0 0 7 (51898821410473) box26277_9_gram32 box26277_9_gram33
private theorem box26277_9_gram31_checked : box26277_9_gram31.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box26277_9_gram31_run box26277_9_gram31_left_eq box26277_9_gram31_right_eq box26277_9_gram32_checked box26277_9_gram33_checked

def box26277_9_gram25 : Tree 12 := .split 0 0x0 0 11 (174156852101113) box26277_9_gram26 box26277_9_gram31
private theorem box26277_9_gram25_checked : box26277_9_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box26277_9_gram25_run box26277_9_gram25_left_eq box26277_9_gram25_right_eq box26277_9_gram26_checked box26277_9_gram31_checked

private def box26277_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram24_right.bind (run row26277Orientation.signs 4 0x7032547032707640))).map Grid.toRows)
private def box26277_9_gram36_run0 : Option (Grid 12) := box26277_9_gram36_run0Rows.map Grid.ofRows
private theorem box26277_9_gram36_run0_eq : (box26277_9_gram24_right.bind (run row26277Orientation.signs 4 0x7032547032707640)) = box26277_9_gram36_run0 := by decide +kernel

private theorem box26277_9_gram36_run : box26277_9_gram24_right.bind (run row26277Orientation.signs 4 0x7032547032707640) = box26277_9_gram36_run0 :=
  box26277_9_gram36_run0_eq

private def box26277_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram36_run0 0 0 0 11 (174156852101113) false).map Grid.toRows)
private def box26277_9_gram36_left : Option (Grid 12) := box26277_9_gram36_leftRows.map Grid.ofRows
private theorem box26277_9_gram36_left_eq : splitChild? row26277Orientation.signs box26277_9_gram36_run0 0 0 0 11 (174156852101113) false = box26277_9_gram36_left := by decide +kernel

private def box26277_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram36_run0 0 0 0 11 (174156852101113) true).map Grid.toRows)
private def box26277_9_gram36_right : Option (Grid 12) := box26277_9_gram36_rightRows.map Grid.ofRows
private theorem box26277_9_gram36_right_eq : splitChild? row26277Orientation.signs box26277_9_gram36_run0 0 0 0 11 (174156852101113) true = box26277_9_gram36_right := by decide +kernel

private def box26277_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram36_left.bind (run row26277Orientation.signs 10 0x8073715373b8b672b340b273b541b341b140b130))).map Grid.toRows)
private def box26277_9_gram37_run0 : Option (Grid 12) := box26277_9_gram37_run0Rows.map Grid.ofRows
private theorem box26277_9_gram37_run0_eq : (box26277_9_gram36_left.bind (run row26277Orientation.signs 10 0x8073715373b8b672b340b273b541b341b140b130)) = box26277_9_gram37_run0 := by decide +kernel

private theorem box26277_9_gram37_run : box26277_9_gram36_left.bind (run row26277Orientation.signs 10 0x8073715373b8b672b340b273b541b341b140b130) = box26277_9_gram37_run0 :=
  box26277_9_gram37_run0_eq

private def box26277_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram37_run0 0 0 0 7 (107038988503316) false).map Grid.toRows)
private def box26277_9_gram37_left : Option (Grid 12) := box26277_9_gram37_leftRows.map Grid.ofRows
private theorem box26277_9_gram37_left_eq : splitChild? row26277Orientation.signs box26277_9_gram37_run0 0 0 0 7 (107038988503316) false = box26277_9_gram37_left := by decide +kernel

private def box26277_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram37_run0 0 0 0 7 (107038988503316) true).map Grid.toRows)
private def box26277_9_gram37_right : Option (Grid 12) := box26277_9_gram37_rightRows.map Grid.ofRows
private theorem box26277_9_gram37_right_eq : splitChild? row26277Orientation.signs box26277_9_gram37_run0 0 0 0 7 (107038988503316) true = box26277_9_gram37_right := by decide +kernel

private def box26277_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram37_left.bind (run row26277Orientation.signs 14 0xb38787b1b130b38787b1b130b38787b1b1756072547187b073407140))).map Grid.toRows)
private def box26277_9_gram38_run0 : Option (Grid 12) := box26277_9_gram38_run0Rows.map Grid.ofRows
private theorem box26277_9_gram38_run0_eq : (box26277_9_gram37_left.bind (run row26277Orientation.signs 14 0xb38787b1b130b38787b1b130b38787b1b1756072547187b073407140)) = box26277_9_gram38_run0 := by decide +kernel

private theorem box26277_9_gram38_run : box26277_9_gram37_left.bind (run row26277Orientation.signs 14 0xb38787b1b130b38787b1b130b38787b1b1756072547187b073407140) = box26277_9_gram38_run0 :=
  box26277_9_gram38_run0_eq

private def box26277_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram38_run0 0 0 0 11 (157494157047749) false).map Grid.toRows)
private def box26277_9_gram38_left : Option (Grid 12) := box26277_9_gram38_leftRows.map Grid.ofRows
private theorem box26277_9_gram38_left_eq : splitChild? row26277Orientation.signs box26277_9_gram38_run0 0 0 0 11 (157494157047749) false = box26277_9_gram38_left := by decide +kernel

private def box26277_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram38_run0 0 0 0 11 (157494157047749) true).map Grid.toRows)
private def box26277_9_gram38_right : Option (Grid 12) := box26277_9_gram38_rightRows.map Grid.ofRows
private theorem box26277_9_gram38_right_eq : splitChild? row26277Orientation.signs box26277_9_gram38_run0 0 0 0 11 (157494157047749) true = box26277_9_gram38_right := by decide +kernel

private def box26277_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram38_left.bind (run row26277Orientation.signs 32 0x9740943093b894b790b7908797b394b398739753935093b893b790b7b387908790a69785a084a0838573804387b15341504184b098708430b13085b754b790b780b7b387a48697b59075b5738143804387b186b184b0b4308430b13080b7b38797b5b5738143804387b1b681b54184b08430b13073b880b7b38780b3817387b1b640b340b130))).map Grid.toRows)
private def box26277_9_gram39_run0 : Option (Grid 12) := box26277_9_gram39_run0Rows.map Grid.ofRows
private theorem box26277_9_gram39_run0_eq : (box26277_9_gram38_left.bind (run row26277Orientation.signs 32 0x9740943093b894b790b7908797b394b398739753935093b893b790b7b387908790a69785a084a0838573804387b15341504184b098708430b13085b754b790b780b7b387a48697b59075b5738143804387b186b184b0b4308430b13080b7b38797b5b5738143804387b1b681b54184b08430b13073b880b7b38780b3817387b1b640b340b130)) = box26277_9_gram39_run0 := by decide +kernel

private def box26277_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram39_run0.bind (run row26277Orientation.signs 32 0x9740943093b894b790b7908797b394b398739753935093b893b790b7b387908790a69785a084a0838573804387b15341504184b098708430b13085b754b790b780b7b387a486))).map Grid.toRows)
private def box26277_9_gram39_run32 : Option (Grid 12) := box26277_9_gram39_run32Rows.map Grid.ofRows
private theorem box26277_9_gram39_run32_eq : (box26277_9_gram39_run0.bind (run row26277Orientation.signs 32 0x9740943093b894b790b7908797b394b398739753935093b893b790b7b387908790a69785a084a0838573804387b15341504184b098708430b13085b754b790b780b7b387a486)) = box26277_9_gram39_run32 := by decide +kernel

private def box26277_9_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram39_run32.bind (run row26277Orientation.signs 3 0x9740943093b8))).map Grid.toRows)
private def box26277_9_gram39_run64 : Option (Grid 12) := box26277_9_gram39_run64Rows.map Grid.ofRows
private theorem box26277_9_gram39_run64_eq : (box26277_9_gram39_run32.bind (run row26277Orientation.signs 3 0x9740943093b8)) = box26277_9_gram39_run64 := by decide +kernel

private theorem box26277_9_gram39_run : box26277_9_gram38_left.bind (run row26277Orientation.signs 67 0x9740943093b894b790b7908797b394b398739753935093b893b790b7b387908790a69785a084a0838573804387b15341504184b098708430b13085b754b790b780b7b387a48697b59075b5738143804387b186b184b0b4308430b13080b7b38797b5b5738143804387b1b681b54184b08430b13073b880b7b38780b3817387b1b640b340b130) = box26277_9_gram39_run64 :=
  run_from_eq row26277Orientation.signs 32 35 0x9740943093b894b790b7908797b394b398739753935093b893b790b7b387908790a69785a084a0838573804387b15341504184b098708430b13085b754b790b780b7b387a48697b59075b5738143804387b186b184b0b4308430b13080b7b38797b5b5738143804387b1b681b54184b08430b13073b880b7b38780b3817387b1b640b340b130 box26277_9_gram39_run0_eq (run_from_eq row26277Orientation.signs 32 3 0x9740943093b894b790b7908797b394b398739753935093b893b790b7b387908790a69785a084a0838573804387b15341504184b098708430b13085b754b790b780b7b387a486 box26277_9_gram39_run32_eq (box26277_9_gram39_run64_eq))

def box26277_9_gram39 : Tree 12 := .close 67 0x9740943093b894b790b7908797b394b398739753935093b893b790b7b387908790a69785a084a0838573804387b15341504184b098708430b13085b754b790b780b7b387a48697b59075b5738143804387b186b184b0b4308430b13080b7b38797b5b5738143804387b1b681b54184b08430b13073b880b7b38780b3817387b1b640b340b130
private theorem box26277_9_gram39_checked : box26277_9_gram39.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box26277_9_gram39_run (by decide +kernel)

private def box26277_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram38_right.bind (run row26277Orientation.signs 13 0x80b78740843080b7804387b084b080b780b387b1b470b340b130))).map Grid.toRows)
private def box26277_9_gram40_run0 : Option (Grid 12) := box26277_9_gram40_run0Rows.map Grid.ofRows
private theorem box26277_9_gram40_run0_eq : (box26277_9_gram38_right.bind (run row26277Orientation.signs 13 0x80b78740843080b7804387b084b080b780b387b1b470b340b130)) = box26277_9_gram40_run0 := by decide +kernel

private theorem box26277_9_gram40_run : box26277_9_gram38_right.bind (run row26277Orientation.signs 13 0x80b78740843080b7804387b084b080b780b387b1b470b340b130) = box26277_9_gram40_run0 :=
  box26277_9_gram40_run0_eq

def box26277_9_gram40 : Tree 12 := .close 13 0x80b78740843080b7804387b084b080b780b387b1b470b340b130
private theorem box26277_9_gram40_checked : box26277_9_gram40.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box26277_9_gram40_run (by decide +kernel)

def box26277_9_gram38 : Tree 12 := .split 14 0xb38787b1b130b38787b1b130b38787b1b1756072547187b073407140 0 11 (157494157047749) box26277_9_gram39 box26277_9_gram40
private theorem box26277_9_gram38_checked : box26277_9_gram38.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box26277_9_gram38_run box26277_9_gram38_left_eq box26277_9_gram38_right_eq box26277_9_gram39_checked box26277_9_gram40_checked

private def box26277_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram37_right.bind (run row26277Orientation.signs 32 0x86a996a898a69873975387b186b1b68193719650b6406540b13093b8b38790879075916590b4736480b3917381739753607287b198717640654071406140b13093b893b7b38797b59165736481736072703287b186b198713250b64076406540634071406140b530b130b38797b57364527381736072703287b1325076407140b530b130b3879165736452738173703287b13250654063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320))).map Grid.toRows)
private def box26277_9_gram41_run0 : Option (Grid 12) := box26277_9_gram41_run0Rows.map Grid.ofRows
private theorem box26277_9_gram41_run0_eq : (box26277_9_gram37_right.bind (run row26277Orientation.signs 32 0x86a996a898a69873975387b186b1b68193719650b6406540b13093b8b38790879075916590b4736480b3917381739753607287b198717640654071406140b13093b893b7b38797b59165736481736072703287b186b198713250b64076406540634071406140b530b130b38797b57364527381736072703287b1325076407140b530b130b3879165736452738173703287b13250654063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320)) = box26277_9_gram41_run0 := by decide +kernel

private def box26277_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram41_run0.bind (run row26277Orientation.signs 32 0x86a996a898a69873975387b186b1b68193719650b6406540b13093b8b38790879075916590b4736480b3917381739753607287b198717640654071406140b13093b893b7b38797b59165736481736072703287b186b198713250b64076406540634071406140b530b130b38797b57364527381736072703287b13250))).map Grid.toRows)
private def box26277_9_gram41_run32 : Option (Grid 12) := box26277_9_gram41_run32Rows.map Grid.ofRows
private theorem box26277_9_gram41_run32_eq : (box26277_9_gram41_run0.bind (run row26277Orientation.signs 32 0x86a996a898a69873975387b186b1b68193719650b6406540b13093b8b38790879075916590b4736480b3917381739753607287b198717640654071406140b13093b893b7b38797b59165736481736072703287b186b198713250b64076406540634071406140b530b130b38797b57364527381736072703287b13250)) = box26277_9_gram41_run32 := by decide +kernel

private def box26277_9_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram41_run32.bind (run row26277Orientation.signs 30 0x86a996a898a69873975387b186b1b68193719650b6406540b13093b8b38790879075916590b4736480b3917381739753607287b19871764065407140))).map Grid.toRows)
private def box26277_9_gram41_run64 : Option (Grid 12) := box26277_9_gram41_run64Rows.map Grid.ofRows
private theorem box26277_9_gram41_run64_eq : (box26277_9_gram41_run32.bind (run row26277Orientation.signs 30 0x86a996a898a69873975387b186b1b68193719650b6406540b13093b8b38790879075916590b4736480b3917381739753607287b19871764065407140)) = box26277_9_gram41_run64 := by decide +kernel

private theorem box26277_9_gram41_run : box26277_9_gram37_right.bind (run row26277Orientation.signs 94 0x86a996a898a69873975387b186b1b68193719650b6406540b13093b8b38790879075916590b4736480b3917381739753607287b198717640654071406140b13093b893b7b38797b59165736481736072703287b186b198713250b64076406540634071406140b530b130b38797b57364527381736072703287b1325076407140b530b130b3879165736452738173703287b13250654063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320) = box26277_9_gram41_run64 :=
  run_from_eq row26277Orientation.signs 32 62 0x86a996a898a69873975387b186b1b68193719650b6406540b13093b8b38790879075916590b4736480b3917381739753607287b198717640654071406140b13093b893b7b38797b59165736481736072703287b186b198713250b64076406540634071406140b530b130b38797b57364527381736072703287b1325076407140b530b130b3879165736452738173703287b13250654063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320 box26277_9_gram41_run0_eq (run_from_eq row26277Orientation.signs 32 30 0x86a996a898a69873975387b186b1b68193719650b6406540b13093b8b38790879075916590b4736480b3917381739753607287b198717640654071406140b13093b893b7b38797b59165736481736072703287b186b198713250b64076406540634071406140b530b130b38797b57364527381736072703287b13250 box26277_9_gram41_run32_eq (box26277_9_gram41_run64_eq))

def box26277_9_gram41 : Tree 12 := .close 94 0x86a996a898a69873975387b186b1b68193719650b6406540b13093b8b38790879075916590b4736480b3917381739753607287b198717640654071406140b13093b893b7b38797b59165736481736072703287b186b198713250b64076406540634071406140b530b130b38797b57364527381736072703287b1325076407140b530b130b3879165736452738173703287b13250654063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320
private theorem box26277_9_gram41_checked : box26277_9_gram41.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box26277_9_gram41_run (by decide +kernel)

def box26277_9_gram37 : Tree 12 := .split 10 0x8073715373b8b672b340b273b541b341b140b130 0 7 (107038988503316) box26277_9_gram38 box26277_9_gram41
private theorem box26277_9_gram37_checked : box26277_9_gram37.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box26277_9_gram37_run box26277_9_gram37_left_eq box26277_9_gram37_right_eq box26277_9_gram38_checked box26277_9_gram41_checked

private def box26277_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram36_right.bind (run row26277Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box26277_9_gram42_run0 : Option (Grid 12) := box26277_9_gram42_run0Rows.map Grid.ofRows
private theorem box26277_9_gram42_run0_eq : (box26277_9_gram36_right.bind (run row26277Orientation.signs 2 0xb672b270)) = box26277_9_gram42_run0 := by decide +kernel

private theorem box26277_9_gram42_run : box26277_9_gram36_right.bind (run row26277Orientation.signs 2 0xb672b270) = box26277_9_gram42_run0 :=
  box26277_9_gram42_run0_eq

private def box26277_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram42_run0 0 0 0 7 (107068169988378) false).map Grid.toRows)
private def box26277_9_gram42_left : Option (Grid 12) := box26277_9_gram42_leftRows.map Grid.ofRows
private theorem box26277_9_gram42_left_eq : splitChild? row26277Orientation.signs box26277_9_gram42_run0 0 0 0 7 (107068169988378) false = box26277_9_gram42_left := by decide +kernel

private def box26277_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram42_run0 0 0 0 7 (107068169988378) true).map Grid.toRows)
private def box26277_9_gram42_right : Option (Grid 12) := box26277_9_gram42_rightRows.map Grid.ofRows
private theorem box26277_9_gram42_right_eq : splitChild? row26277Orientation.signs box26277_9_gram42_run0 0 0 0 7 (107068169988378) true = box26277_9_gram42_right := by decide +kernel

private def box26277_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram42_left.bind (run row26277Orientation.signs 8 0x80b787b3b3402130b370327073407140))).map Grid.toRows)
private def box26277_9_gram43_run0 : Option (Grid 12) := box26277_9_gram43_run0Rows.map Grid.ofRows
private theorem box26277_9_gram43_run0_eq : (box26277_9_gram42_left.bind (run row26277Orientation.signs 8 0x80b787b3b3402130b370327073407140)) = box26277_9_gram43_run0 := by decide +kernel

private theorem box26277_9_gram43_run : box26277_9_gram42_left.bind (run row26277Orientation.signs 8 0x80b787b3b3402130b370327073407140) = box26277_9_gram43_run0 :=
  box26277_9_gram43_run0_eq

private def box26277_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram43_run0 0 0 0 11 (190819547154477) false).map Grid.toRows)
private def box26277_9_gram43_left : Option (Grid 12) := box26277_9_gram43_leftRows.map Grid.ofRows
private theorem box26277_9_gram43_left_eq : splitChild? row26277Orientation.signs box26277_9_gram43_run0 0 0 0 11 (190819547154477) false = box26277_9_gram43_left := by decide +kernel

private def box26277_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram43_run0 0 0 0 11 (190819547154477) true).map Grid.toRows)
private def box26277_9_gram43_right : Option (Grid 12) := box26277_9_gram43_rightRows.map Grid.ofRows
private theorem box26277_9_gram43_right_eq : splitChild? row26277Orientation.signs box26277_9_gram43_run0 0 0 0 11 (190819547154477) true = box26277_9_gram43_right := by decide +kernel

private def box26277_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram43_left.bind (run row26277Orientation.signs 14 0x80b7807387b1b140873073b880b7807387b187b0b470b340b140b130))).map Grid.toRows)
private def box26277_9_gram44_run0 : Option (Grid 12) := box26277_9_gram44_run0Rows.map Grid.ofRows
private theorem box26277_9_gram44_run0_eq : (box26277_9_gram43_left.bind (run row26277Orientation.signs 14 0x80b7807387b1b140873073b880b7807387b187b0b470b340b140b130)) = box26277_9_gram44_run0 := by decide +kernel

private theorem box26277_9_gram44_run : box26277_9_gram43_left.bind (run row26277Orientation.signs 14 0x80b7807387b1b140873073b880b7807387b187b0b470b340b140b130) = box26277_9_gram44_run0 :=
  box26277_9_gram44_run0_eq

def box26277_9_gram44 : Tree 12 := .close 14 0x80b7807387b1b140873073b880b7807387b187b0b470b340b140b130
private theorem box26277_9_gram44_checked : box26277_9_gram44.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box26277_9_gram44_run (by decide +kernel)

private def box26277_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram43_right.bind (run row26277Orientation.signs 11 0x73b8873282b182b03270b13073b882b780b7b270b340))).map Grid.toRows)
private def box26277_9_gram45_run0 : Option (Grid 12) := box26277_9_gram45_run0Rows.map Grid.ofRows
private theorem box26277_9_gram45_run0_eq : (box26277_9_gram43_right.bind (run row26277Orientation.signs 11 0x73b8873282b182b03270b13073b882b780b7b270b340)) = box26277_9_gram45_run0 := by decide +kernel

private theorem box26277_9_gram45_run : box26277_9_gram43_right.bind (run row26277Orientation.signs 11 0x73b8873282b182b03270b13073b882b780b7b270b340) = box26277_9_gram45_run0 :=
  box26277_9_gram45_run0_eq

def box26277_9_gram45 : Tree 12 := .close 11 0x73b8873282b182b03270b13073b882b780b7b270b340
private theorem box26277_9_gram45_checked : box26277_9_gram45.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box26277_9_gram45_run (by decide +kernel)

def box26277_9_gram43 : Tree 12 := .split 8 0x80b787b3b3402130b370327073407140 0 11 (190819547154477) box26277_9_gram44 box26277_9_gram45
private theorem box26277_9_gram43_checked : box26277_9_gram43.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box26277_9_gram43_run box26277_9_gram43_left_eq box26277_9_gram43_right_eq box26277_9_gram44_checked box26277_9_gram45_checked

private def box26277_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram42_right.bind (run row26277Orientation.signs 32 0x80b7b38773645273703287b13250764063407140b130b387736452736072703287b13250764063407140b130b387736452736072703287b13250764063407140b130b3877364527380736072703287b132506340714073645273325076407364527360728732703282b182b0b2703250764052732173846370323250b3406340b1407140b130213063105273807371536072534150415470b370327076407320))).map Grid.toRows)
private def box26277_9_gram46_run0 : Option (Grid 12) := box26277_9_gram46_run0Rows.map Grid.ofRows
private theorem box26277_9_gram46_run0_eq : (box26277_9_gram42_right.bind (run row26277Orientation.signs 32 0x80b7b38773645273703287b13250764063407140b130b387736452736072703287b13250764063407140b130b387736452736072703287b13250764063407140b130b3877364527380736072703287b132506340714073645273325076407364527360728732703282b182b0b2703250764052732173846370323250b3406340b1407140b130213063105273807371536072534150415470b370327076407320)) = box26277_9_gram46_run0 := by decide +kernel

private def box26277_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram46_run0.bind (run row26277Orientation.signs 32 0x80b7b38773645273703287b13250764063407140b130b387736452736072703287b13250764063407140b130b387736452736072703287b13250764063407140b130b3877364527380736072703287b132506340714073645273325076407364))).map Grid.toRows)
private def box26277_9_gram46_run32 : Option (Grid 12) := box26277_9_gram46_run32Rows.map Grid.ofRows
private theorem box26277_9_gram46_run32_eq : (box26277_9_gram46_run0.bind (run row26277Orientation.signs 32 0x80b7b38773645273703287b13250764063407140b130b387736452736072703287b13250764063407140b130b387736452736072703287b13250764063407140b130b3877364527380736072703287b132506340714073645273325076407364)) = box26277_9_gram46_run32 := by decide +kernel

private def box26277_9_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram46_run32.bind (run row26277Orientation.signs 16 0x80b7b38773645273703287b13250764063407140b130b3877364527360727032))).map Grid.toRows)
private def box26277_9_gram46_run64 : Option (Grid 12) := box26277_9_gram46_run64Rows.map Grid.ofRows
private theorem box26277_9_gram46_run64_eq : (box26277_9_gram46_run32.bind (run row26277Orientation.signs 16 0x80b7b38773645273703287b13250764063407140b130b3877364527360727032)) = box26277_9_gram46_run64 := by decide +kernel

private theorem box26277_9_gram46_run : box26277_9_gram42_right.bind (run row26277Orientation.signs 80 0x80b7b38773645273703287b13250764063407140b130b387736452736072703287b13250764063407140b130b387736452736072703287b13250764063407140b130b3877364527380736072703287b132506340714073645273325076407364527360728732703282b182b0b2703250764052732173846370323250b3406340b1407140b130213063105273807371536072534150415470b370327076407320) = box26277_9_gram46_run64 :=
  run_from_eq row26277Orientation.signs 32 48 0x80b7b38773645273703287b13250764063407140b130b387736452736072703287b13250764063407140b130b387736452736072703287b13250764063407140b130b3877364527380736072703287b132506340714073645273325076407364527360728732703282b182b0b2703250764052732173846370323250b3406340b1407140b130213063105273807371536072534150415470b370327076407320 box26277_9_gram46_run0_eq (run_from_eq row26277Orientation.signs 32 16 0x80b7b38773645273703287b13250764063407140b130b387736452736072703287b13250764063407140b130b387736452736072703287b13250764063407140b130b3877364527380736072703287b132506340714073645273325076407364 box26277_9_gram46_run32_eq (box26277_9_gram46_run64_eq))

private def box26277_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram46_run64 0 0 0 11 (190819547154477) false).map Grid.toRows)
private def box26277_9_gram46_left : Option (Grid 12) := box26277_9_gram46_leftRows.map Grid.ofRows
private theorem box26277_9_gram46_left_eq : splitChild? row26277Orientation.signs box26277_9_gram46_run64 0 0 0 11 (190819547154477) false = box26277_9_gram46_left := by decide +kernel

private def box26277_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram46_run64 0 0 0 11 (190819547154477) true).map Grid.toRows)
private def box26277_9_gram46_right : Option (Grid 12) := box26277_9_gram46_rightRows.map Grid.ofRows
private theorem box26277_9_gram46_right_eq : splitChild? row26277Orientation.signs box26277_9_gram46_run64 0 0 0 11 (190819547154477) true = box26277_9_gram46_right := by decide +kernel

private def box26277_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram46_left.bind (run row26277Orientation.signs 32 0xb98598b4b5739482853298b132b09850945092509840b1408530b4308430b13092b885b794b782b742b790b780b750b7b387b287918790a697b596b59165a084a083b573827381738073703287b194b184b1987132b0b270b6406540b14071406140b4308430b230b13073b880b7b387a48697b59165736480b38173607287b186b184b1b681b64076406540b340b1406140b5308430b130))).map Grid.toRows)
private def box26277_9_gram47_run0 : Option (Grid 12) := box26277_9_gram47_run0Rows.map Grid.ofRows
private theorem box26277_9_gram47_run0_eq : (box26277_9_gram46_left.bind (run row26277Orientation.signs 32 0xb98598b4b5739482853298b132b09850945092509840b1408530b4308430b13092b885b794b782b742b790b780b750b7b387b287918790a697b596b59165a084a083b573827381738073703287b194b184b1987132b0b270b6406540b14071406140b4308430b230b13073b880b7b387a48697b59165736480b38173607287b186b184b1b681b64076406540b340b1406140b5308430b130)) = box26277_9_gram47_run0 := by decide +kernel

private def box26277_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram47_run0.bind (run row26277Orientation.signs 32 0xb98598b4b5739482853298b132b09850945092509840b1408530b4308430b13092b885b794b782b742b790b780b750b7b387b287918790a697b596b59165a084a083b573827381738073703287b194b184b1987132b0b270))).map Grid.toRows)
private def box26277_9_gram47_run32 : Option (Grid 12) := box26277_9_gram47_run32Rows.map Grid.ofRows
private theorem box26277_9_gram47_run32_eq : (box26277_9_gram47_run0.bind (run row26277Orientation.signs 32 0xb98598b4b5739482853298b132b09850945092509840b1408530b4308430b13092b885b794b782b742b790b780b750b7b387b287918790a697b596b59165a084a083b573827381738073703287b194b184b1987132b0b270)) = box26277_9_gram47_run32 := by decide +kernel

private def box26277_9_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram47_run32.bind (run row26277Orientation.signs 12 0xb98598b4b5739482853298b132b09850945092509840b140))).map Grid.toRows)
private def box26277_9_gram47_run64 : Option (Grid 12) := box26277_9_gram47_run64Rows.map Grid.ofRows
private theorem box26277_9_gram47_run64_eq : (box26277_9_gram47_run32.bind (run row26277Orientation.signs 12 0xb98598b4b5739482853298b132b09850945092509840b140)) = box26277_9_gram47_run64 := by decide +kernel

private theorem box26277_9_gram47_run : box26277_9_gram46_left.bind (run row26277Orientation.signs 76 0xb98598b4b5739482853298b132b09850945092509840b1408530b4308430b13092b885b794b782b742b790b780b750b7b387b287918790a697b596b59165a084a083b573827381738073703287b194b184b1987132b0b270b6406540b14071406140b4308430b230b13073b880b7b387a48697b59165736480b38173607287b186b184b1b681b64076406540b340b1406140b5308430b130) = box26277_9_gram47_run64 :=
  run_from_eq row26277Orientation.signs 32 44 0xb98598b4b5739482853298b132b09850945092509840b1408530b4308430b13092b885b794b782b742b790b780b750b7b387b287918790a697b596b59165a084a083b573827381738073703287b194b184b1987132b0b270b6406540b14071406140b4308430b230b13073b880b7b387a48697b59165736480b38173607287b186b184b1b681b64076406540b340b1406140b5308430b130 box26277_9_gram47_run0_eq (run_from_eq row26277Orientation.signs 32 12 0xb98598b4b5739482853298b132b09850945092509840b1408530b4308430b13092b885b794b782b742b790b780b750b7b387b287918790a697b596b59165a084a083b573827381738073703287b194b184b1987132b0b270 box26277_9_gram47_run32_eq (box26277_9_gram47_run64_eq))

def box26277_9_gram47 : Tree 12 := .close 76 0xb98598b4b5739482853298b132b09850945092509840b1408530b4308430b13092b885b794b782b742b790b780b750b7b387b287918790a697b596b59165a084a083b573827381738073703287b194b184b1987132b0b270b6406540b14071406140b4308430b230b13073b880b7b387a48697b59165736480b38173607287b186b184b1b681b64076406540b340b1406140b5308430b130
private theorem box26277_9_gram47_checked : box26277_9_gram47.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box26277_9_gram47_run (by decide +kernel)

private def box26277_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram46_right.bind (run row26277Orientation.signs 29 0xb28787b38273b372873287b13250b230b13073b882b752b7b387b28773648273817387b1b5603250b64076406540b340b1407140b530b230b130))).map Grid.toRows)
private def box26277_9_gram48_run0 : Option (Grid 12) := box26277_9_gram48_run0Rows.map Grid.ofRows
private theorem box26277_9_gram48_run0_eq : (box26277_9_gram46_right.bind (run row26277Orientation.signs 29 0xb28787b38273b372873287b13250b230b13073b882b752b7b387b28773648273817387b1b5603250b64076406540b340b1407140b530b230b130)) = box26277_9_gram48_run0 := by decide +kernel

private theorem box26277_9_gram48_run : box26277_9_gram46_right.bind (run row26277Orientation.signs 29 0xb28787b38273b372873287b13250b230b13073b882b752b7b387b28773648273817387b1b5603250b64076406540b340b1407140b530b230b130) = box26277_9_gram48_run0 :=
  box26277_9_gram48_run0_eq

def box26277_9_gram48 : Tree 12 := .close 29 0xb28787b38273b372873287b13250b230b13073b882b752b7b387b28773648273817387b1b5603250b64076406540b340b1407140b530b230b130
private theorem box26277_9_gram48_checked : box26277_9_gram48.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box26277_9_gram48_run (by decide +kernel)

def box26277_9_gram46 : Tree 12 := .split 80 0x80b7b38773645273703287b13250764063407140b130b387736452736072703287b13250764063407140b130b387736452736072703287b13250764063407140b130b3877364527380736072703287b132506340714073645273325076407364527360728732703282b182b0b2703250764052732173846370323250b3406340b1407140b130213063105273807371536072534150415470b370327076407320 0 11 (190819547154477) box26277_9_gram47 box26277_9_gram48
private theorem box26277_9_gram46_checked : box26277_9_gram46.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box26277_9_gram46_run box26277_9_gram46_left_eq box26277_9_gram46_right_eq box26277_9_gram47_checked box26277_9_gram48_checked

def box26277_9_gram42 : Tree 12 := .split 2 0xb672b270 0 7 (107068169988378) box26277_9_gram43 box26277_9_gram46
private theorem box26277_9_gram42_checked : box26277_9_gram42.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box26277_9_gram42_run box26277_9_gram42_left_eq box26277_9_gram42_right_eq box26277_9_gram43_checked box26277_9_gram46_checked

def box26277_9_gram36 : Tree 12 := .split 4 0x7032547032707640 0 11 (174156852101113) box26277_9_gram37 box26277_9_gram42
private theorem box26277_9_gram36_checked : box26277_9_gram36.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box26277_9_gram36_run box26277_9_gram36_left_eq box26277_9_gram36_right_eq box26277_9_gram37_checked box26277_9_gram42_checked

def box26277_9_gram24 : Tree 12 := .split 0 0x0 0 7 (80480235959032) box26277_9_gram25 box26277_9_gram36
theorem box26277_9_gram24_checked : box26277_9_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box26277_9_gram24_run box26277_9_gram24_left_eq box26277_9_gram24_right_eq box26277_9_gram25_checked box26277_9_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
