module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box08.Bounds

/-! # Gram checks for row 26277 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26277_8_gram24_run : box26277_8_gram6_right.bind (run row26277Orientation.signs 0 0x0) = box26277_8_gram6_right :=
  run_from_zero row26277Orientation.signs 0 box26277_8_gram6_right

private def box26277_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram6_right 0 0 0 7 (80056553395009) false).map Grid.toRows)
private def box26277_8_gram24_left : Option (Grid 12) := box26277_8_gram24_leftRows.map Grid.ofRows
private theorem box26277_8_gram24_left_eq : splitChild? row26277Orientation.signs box26277_8_gram6_right 0 0 0 7 (80056553395009) false = box26277_8_gram24_left := by decide +kernel

private def box26277_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram6_right 0 0 0 7 (80056553395009) true).map Grid.toRows)
private def box26277_8_gram24_right : Option (Grid 12) := box26277_8_gram24_rightRows.map Grid.ofRows
private theorem box26277_8_gram24_right_eq : splitChild? row26277Orientation.signs box26277_8_gram6_right 0 0 0 7 (80056553395009) true = box26277_8_gram24_right := by decide +kernel

private theorem box26277_8_gram25_run : box26277_8_gram24_left.bind (run row26277Orientation.signs 0 0x0) = box26277_8_gram24_left :=
  run_from_zero row26277Orientation.signs 0 box26277_8_gram24_left

private def box26277_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram24_left 0 0 0 11 (173468441932230) false).map Grid.toRows)
private def box26277_8_gram25_left : Option (Grid 12) := box26277_8_gram25_leftRows.map Grid.ofRows
private theorem box26277_8_gram25_left_eq : splitChild? row26277Orientation.signs box26277_8_gram24_left 0 0 0 11 (173468441932230) false = box26277_8_gram25_left := by decide +kernel

private def box26277_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram24_left 0 0 0 11 (173468441932230) true).map Grid.toRows)
private def box26277_8_gram25_right : Option (Grid 12) := box26277_8_gram25_rightRows.map Grid.ofRows
private theorem box26277_8_gram25_right_eq : splitChild? row26277Orientation.signs box26277_8_gram24_left 0 0 0 11 (173468441932230) true = box26277_8_gram25_right := by decide +kernel

private def box26277_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram25_left.bind (run row26277Orientation.signs 5 0x80b780b3b340b370b130))).map Grid.toRows)
private def box26277_8_gram26_run0 : Option (Grid 12) := box26277_8_gram26_run0Rows.map Grid.ofRows
private theorem box26277_8_gram26_run0_eq : (box26277_8_gram25_left.bind (run row26277Orientation.signs 5 0x80b780b3b340b370b130)) = box26277_8_gram26_run0 := by decide +kernel

private theorem box26277_8_gram26_run : box26277_8_gram25_left.bind (run row26277Orientation.signs 5 0x80b780b3b340b370b130) = box26277_8_gram26_run0 :=
  box26277_8_gram26_run0_eq

private def box26277_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram26_run0 0 0 0 7 (51143793896550) false).map Grid.toRows)
private def box26277_8_gram26_left : Option (Grid 12) := box26277_8_gram26_leftRows.map Grid.ofRows
private theorem box26277_8_gram26_left_eq : splitChild? row26277Orientation.signs box26277_8_gram26_run0 0 0 0 7 (51143793896550) false = box26277_8_gram26_left := by decide +kernel

private def box26277_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram26_run0 0 0 0 7 (51143793896550) true).map Grid.toRows)
private def box26277_8_gram26_right : Option (Grid 12) := box26277_8_gram26_rightRows.map Grid.ofRows
private theorem box26277_8_gram26_right_eq : splitChild? row26277Orientation.signs box26277_8_gram26_run0 0 0 0 7 (51143793896550) true = box26277_8_gram26_right := by decide +kernel

private def box26277_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram26_left.bind (run row26277Orientation.signs 10 0x70b880b7873073b880b787b0b34080b787b0b470))).map Grid.toRows)
private def box26277_8_gram27_run0 : Option (Grid 12) := box26277_8_gram27_run0Rows.map Grid.ofRows
private theorem box26277_8_gram27_run0_eq : (box26277_8_gram26_left.bind (run row26277Orientation.signs 10 0x70b880b7873073b880b787b0b34080b787b0b470)) = box26277_8_gram27_run0 := by decide +kernel

private theorem box26277_8_gram27_run : box26277_8_gram26_left.bind (run row26277Orientation.signs 10 0x70b880b7873073b880b787b0b34080b787b0b470) = box26277_8_gram27_run0 :=
  box26277_8_gram27_run0_eq

def box26277_8_gram27 : Tree 12 := .close 10 0x70b880b7873073b880b787b0b34080b787b0b470
private theorem box26277_8_gram27_checked : box26277_8_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box26277_8_gram27_run (by decide +kernel)

private def box26277_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram26_right.bind (run row26277Orientation.signs 32 0x73b88740843080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b080b780b384b187b0b340b14080b78473b4707340))).map Grid.toRows)
private def box26277_8_gram28_run0 : Option (Grid 12) := box26277_8_gram28_run0Rows.map Grid.ofRows
private theorem box26277_8_gram28_run0_eq : (box26277_8_gram26_right.bind (run row26277Orientation.signs 32 0x73b88740843080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b080b780b384b187b0b340b14080b78473b4707340)) = box26277_8_gram28_run0 := by decide +kernel

private def box26277_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram28_run0.bind (run row26277Orientation.signs 4 0x73b88740843080b7))).map Grid.toRows)
private def box26277_8_gram28_run32 : Option (Grid 12) := box26277_8_gram28_run32Rows.map Grid.ofRows
private theorem box26277_8_gram28_run32_eq : (box26277_8_gram28_run0.bind (run row26277Orientation.signs 4 0x73b88740843080b7)) = box26277_8_gram28_run32 := by decide +kernel

private theorem box26277_8_gram28_run : box26277_8_gram26_right.bind (run row26277Orientation.signs 36 0x73b88740843080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b080b780b384b187b0b340b14080b78473b4707340) = box26277_8_gram28_run32 :=
  run_from_eq row26277Orientation.signs 32 4 0x73b88740843080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b080b780b384b187b0b340b14080b78473b4707340 box26277_8_gram28_run0_eq (box26277_8_gram28_run32_eq)

def box26277_8_gram28 : Tree 12 := .close 36 0x73b88740843080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b080b780b384b187b0b340b14080b78473b4707340
private theorem box26277_8_gram28_checked : box26277_8_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box26277_8_gram28_run (by decide +kernel)

def box26277_8_gram26 : Tree 12 := .split 5 0x80b780b3b340b370b130 0 7 (51143793896550) box26277_8_gram27 box26277_8_gram28
private theorem box26277_8_gram26_checked : box26277_8_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box26277_8_gram26_run box26277_8_gram26_left_eq box26277_8_gram26_right_eq box26277_8_gram27_checked box26277_8_gram28_checked

private theorem box26277_8_gram29_run : box26277_8_gram25_right.bind (run row26277Orientation.signs 0 0x0) = box26277_8_gram25_right :=
  run_from_zero row26277Orientation.signs 0 box26277_8_gram25_right

private def box26277_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram25_right 0 0 0 7 (51143793896550) false).map Grid.toRows)
private def box26277_8_gram29_left : Option (Grid 12) := box26277_8_gram29_leftRows.map Grid.ofRows
private theorem box26277_8_gram29_left_eq : splitChild? row26277Orientation.signs box26277_8_gram25_right 0 0 0 7 (51143793896550) false = box26277_8_gram29_left := by decide +kernel

private def box26277_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram25_right 0 0 0 7 (51143793896550) true).map Grid.toRows)
private def box26277_8_gram29_right : Option (Grid 12) := box26277_8_gram29_rightRows.map Grid.ofRows
private theorem box26277_8_gram29_right_eq : splitChild? row26277Orientation.signs box26277_8_gram25_right 0 0 0 7 (51143793896550) true = box26277_8_gram29_right := by decide +kernel

private def box26277_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram29_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130))).map Grid.toRows)
private def box26277_8_gram30_run0 : Option (Grid 12) := box26277_8_gram30_run0Rows.map Grid.ofRows
private theorem box26277_8_gram30_run0_eq : (box26277_8_gram29_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130)) = box26277_8_gram30_run0 := by decide +kernel

private theorem box26277_8_gram30_run : box26277_8_gram29_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130) = box26277_8_gram30_run0 :=
  box26277_8_gram30_run0_eq

def box26277_8_gram30 : Tree 12 := .close 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130
private theorem box26277_8_gram30_checked : box26277_8_gram30.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box26277_8_gram30_run (by decide +kernel)

private def box26277_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram29_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130))).map Grid.toRows)
private def box26277_8_gram31_run0 : Option (Grid 12) := box26277_8_gram31_run0Rows.map Grid.ofRows
private theorem box26277_8_gram31_run0_eq : (box26277_8_gram29_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130)) = box26277_8_gram31_run0 := by decide +kernel

private theorem box26277_8_gram31_run : box26277_8_gram29_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130) = box26277_8_gram31_run0 :=
  box26277_8_gram31_run0_eq

private def box26277_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram31_run0 0 0 0 11 (190290624116569) false).map Grid.toRows)
private def box26277_8_gram31_left : Option (Grid 12) := box26277_8_gram31_leftRows.map Grid.ofRows
private theorem box26277_8_gram31_left_eq : splitChild? row26277Orientation.signs box26277_8_gram31_run0 0 0 0 11 (190290624116569) false = box26277_8_gram31_left := by decide +kernel

private def box26277_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram31_run0 0 0 0 11 (190290624116569) true).map Grid.toRows)
private def box26277_8_gram31_right : Option (Grid 12) := box26277_8_gram31_rightRows.map Grid.ofRows
private theorem box26277_8_gram31_right_eq : splitChild? row26277Orientation.signs box26277_8_gram31_run0 0 0 0 11 (190290624116569) true = box26277_8_gram31_right := by decide +kernel

private def box26277_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram31_left.bind (run row26277Orientation.signs 9 0x80b7807387b0873073b880b787b380b3b340))).map Grid.toRows)
private def box26277_8_gram32_run0 : Option (Grid 12) := box26277_8_gram32_run0Rows.map Grid.ofRows
private theorem box26277_8_gram32_run0_eq : (box26277_8_gram31_left.bind (run row26277Orientation.signs 9 0x80b7807387b0873073b880b787b380b3b340)) = box26277_8_gram32_run0 := by decide +kernel

private theorem box26277_8_gram32_run : box26277_8_gram31_left.bind (run row26277Orientation.signs 9 0x80b7807387b0873073b880b787b380b3b340) = box26277_8_gram32_run0 :=
  box26277_8_gram32_run0_eq

def box26277_8_gram32 : Tree 12 := .close 9 0x80b7807387b0873073b880b787b380b3b340
private theorem box26277_8_gram32_checked : box26277_8_gram32.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box26277_8_gram32_run (by decide +kernel)

private def box26277_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram31_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340))).map Grid.toRows)
private def box26277_8_gram33_run0 : Option (Grid 12) := box26277_8_gram33_run0Rows.map Grid.ofRows
private theorem box26277_8_gram33_run0_eq : (box26277_8_gram31_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340)) = box26277_8_gram33_run0 := by decide +kernel

private theorem box26277_8_gram33_run : box26277_8_gram31_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340) = box26277_8_gram33_run0 :=
  box26277_8_gram33_run0_eq

def box26277_8_gram33 : Tree 12 := .close 10 0x82b782b18730b13073b880b787b382b0b270b340
private theorem box26277_8_gram33_checked : box26277_8_gram33.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box26277_8_gram33_run (by decide +kernel)

def box26277_8_gram31 : Tree 12 := .split 6 0x80b7b3702170734071407130 0 11 (190290624116569) box26277_8_gram32 box26277_8_gram33
private theorem box26277_8_gram31_checked : box26277_8_gram31.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box26277_8_gram31_run box26277_8_gram31_left_eq box26277_8_gram31_right_eq box26277_8_gram32_checked box26277_8_gram33_checked

def box26277_8_gram29 : Tree 12 := .split 0 0x0 0 7 (51143793896550) box26277_8_gram30 box26277_8_gram31
private theorem box26277_8_gram29_checked : box26277_8_gram29.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box26277_8_gram29_run box26277_8_gram29_left_eq box26277_8_gram29_right_eq box26277_8_gram30_checked box26277_8_gram31_checked

def box26277_8_gram25 : Tree 12 := .split 0 0x0 0 11 (173468441932230) box26277_8_gram26 box26277_8_gram29
private theorem box26277_8_gram25_checked : box26277_8_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box26277_8_gram25_run box26277_8_gram25_left_eq box26277_8_gram25_right_eq box26277_8_gram26_checked box26277_8_gram29_checked

private def box26277_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram24_right.bind (run row26277Orientation.signs 4 0x6072703254707640))).map Grid.toRows)
private def box26277_8_gram34_run0 : Option (Grid 12) := box26277_8_gram34_run0Rows.map Grid.ofRows
private theorem box26277_8_gram34_run0_eq : (box26277_8_gram24_right.bind (run row26277Orientation.signs 4 0x6072703254707640)) = box26277_8_gram34_run0 := by decide +kernel

private theorem box26277_8_gram34_run : box26277_8_gram24_right.bind (run row26277Orientation.signs 4 0x6072703254707640) = box26277_8_gram34_run0 :=
  box26277_8_gram34_run0_eq

private def box26277_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram34_run0 0 0 0 11 (173468441932230) false).map Grid.toRows)
private def box26277_8_gram34_left : Option (Grid 12) := box26277_8_gram34_leftRows.map Grid.ofRows
private theorem box26277_8_gram34_left_eq : splitChild? row26277Orientation.signs box26277_8_gram34_run0 0 0 0 11 (173468441932230) false = box26277_8_gram34_left := by decide +kernel

private def box26277_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram34_run0 0 0 0 11 (173468441932230) true).map Grid.toRows)
private def box26277_8_gram34_right : Option (Grid 12) := box26277_8_gram34_rightRows.map Grid.ofRows
private theorem box26277_8_gram34_right_eq : splitChild? row26277Orientation.signs box26277_8_gram34_run0 0 0 0 11 (173468441932230) true = box26277_8_gram34_right := by decide +kernel

private def box26277_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram34_left.bind (run row26277Orientation.signs 12 0x80737153b6727032327073b8b273b340b541b341b140b130))).map Grid.toRows)
private def box26277_8_gram35_run0 : Option (Grid 12) := box26277_8_gram35_run0Rows.map Grid.ofRows
private theorem box26277_8_gram35_run0_eq : (box26277_8_gram34_left.bind (run row26277Orientation.signs 12 0x80737153b6727032327073b8b273b340b541b341b140b130)) = box26277_8_gram35_run0 := by decide +kernel

private theorem box26277_8_gram35_run : box26277_8_gram34_left.bind (run row26277Orientation.signs 12 0x80737153b6727032327073b8b273b340b541b341b140b130) = box26277_8_gram35_run0 :=
  box26277_8_gram35_run0_eq

private def box26277_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram35_run0 0 0 0 7 (106982196725640) false).map Grid.toRows)
private def box26277_8_gram35_left : Option (Grid 12) := box26277_8_gram35_leftRows.map Grid.ofRows
private theorem box26277_8_gram35_left_eq : splitChild? row26277Orientation.signs box26277_8_gram35_run0 0 0 0 7 (106982196725640) false = box26277_8_gram35_left := by decide +kernel

private def box26277_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram35_run0 0 0 0 7 (106982196725640) true).map Grid.toRows)
private def box26277_8_gram35_right : Option (Grid 12) := box26277_8_gram35_rightRows.map Grid.ofRows
private theorem box26277_8_gram35_right_eq : splitChild? row26277Orientation.signs box26277_8_gram35_run0 0 0 0 7 (106982196725640) true = box26277_8_gram35_right := by decide +kernel

private def box26277_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram35_left.bind (run row26277Orientation.signs 21 0x80b7b387807387b1b130b38787b1b130b3879165657487b153417640b1756072547187b0764073407140))).map Grid.toRows)
private def box26277_8_gram36_run0 : Option (Grid 12) := box26277_8_gram36_run0Rows.map Grid.ofRows
private theorem box26277_8_gram36_run0_eq : (box26277_8_gram35_left.bind (run row26277Orientation.signs 21 0x80b7b387807387b1b130b38787b1b130b3879165657487b153417640b1756072547187b0764073407140)) = box26277_8_gram36_run0 := by decide +kernel

private theorem box26277_8_gram36_run : box26277_8_gram35_left.bind (run row26277Orientation.signs 21 0x80b7b387807387b1b130b38787b1b130b3879165657487b153417640b1756072547187b0764073407140) = box26277_8_gram36_run0 :=
  box26277_8_gram36_run0_eq

private def box26277_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram36_run0 0 0 0 11 (156646259747891) false).map Grid.toRows)
private def box26277_8_gram36_left : Option (Grid 12) := box26277_8_gram36_leftRows.map Grid.ofRows
private theorem box26277_8_gram36_left_eq : splitChild? row26277Orientation.signs box26277_8_gram36_run0 0 0 0 11 (156646259747891) false = box26277_8_gram36_left := by decide +kernel

private def box26277_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram36_run0 0 0 0 11 (156646259747891) true).map Grid.toRows)
private def box26277_8_gram36_right : Option (Grid 12) := box26277_8_gram36_rightRows.map Grid.ofRows
private theorem box26277_8_gram36_right_eq : splitChild? row26277Orientation.signs box26277_8_gram36_run0 0 0 0 11 (156646259747891) true = box26277_8_gram36_right := by decide +kernel

private def box26277_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram36_left.bind (run row26277Orientation.signs 32 0x9031935093b891b890b7908798b59875917597b39873b57385739753814380435341504184b0b13093b885b754b793b780b7b38787b19871905187b0b4308430b13080b7b387918797b5b5738143804387b084b0843073b880b7b387804387b1b54184b0b340b130))).map Grid.toRows)
private def box26277_8_gram37_run0 : Option (Grid 12) := box26277_8_gram37_run0Rows.map Grid.ofRows
private theorem box26277_8_gram37_run0_eq : (box26277_8_gram36_left.bind (run row26277Orientation.signs 32 0x9031935093b891b890b7908798b59875917597b39873b57385739753814380435341504184b0b13093b885b754b793b780b7b38787b19871905187b0b4308430b13080b7b387918797b5b5738143804387b084b0843073b880b7b387804387b1b54184b0b340b130)) = box26277_8_gram37_run0 := by decide +kernel

private def box26277_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram37_run0.bind (run row26277Orientation.signs 20 0x9031935093b891b890b7908798b59875917597b39873b57385739753814380435341504184b0b130))).map Grid.toRows)
private def box26277_8_gram37_run32 : Option (Grid 12) := box26277_8_gram37_run32Rows.map Grid.ofRows
private theorem box26277_8_gram37_run32_eq : (box26277_8_gram37_run0.bind (run row26277Orientation.signs 20 0x9031935093b891b890b7908798b59875917597b39873b57385739753814380435341504184b0b130)) = box26277_8_gram37_run32 := by decide +kernel

private theorem box26277_8_gram37_run : box26277_8_gram36_left.bind (run row26277Orientation.signs 52 0x9031935093b891b890b7908798b59875917597b39873b57385739753814380435341504184b0b13093b885b754b793b780b7b38787b19871905187b0b4308430b13080b7b387918797b5b5738143804387b084b0843073b880b7b387804387b1b54184b0b340b130) = box26277_8_gram37_run32 :=
  run_from_eq row26277Orientation.signs 32 20 0x9031935093b891b890b7908798b59875917597b39873b57385739753814380435341504184b0b13093b885b754b793b780b7b38787b19871905187b0b4308430b13080b7b387918797b5b5738143804387b084b0843073b880b7b387804387b1b54184b0b340b130 box26277_8_gram37_run0_eq (box26277_8_gram37_run32_eq)

def box26277_8_gram37 : Tree 12 := .close 52 0x9031935093b891b890b7908798b59875917597b39873b57385739753814380435341504184b0b13093b885b754b793b780b7b38787b19871905187b0b4308430b13080b7b387918797b5b5738143804387b084b0843073b880b7b387804387b1b54184b0b340b130
private theorem box26277_8_gram37_checked : box26277_8_gram37.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box26277_8_gram37_run (by decide +kernel)

private def box26277_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram36_right.bind (run row26277Orientation.signs 16 0xb38787b08740843073b880b7804387b084b080b780b387b1b470b340b140b130))).map Grid.toRows)
private def box26277_8_gram38_run0 : Option (Grid 12) := box26277_8_gram38_run0Rows.map Grid.ofRows
private theorem box26277_8_gram38_run0_eq : (box26277_8_gram36_right.bind (run row26277Orientation.signs 16 0xb38787b08740843073b880b7804387b084b080b780b387b1b470b340b140b130)) = box26277_8_gram38_run0 := by decide +kernel

private theorem box26277_8_gram38_run : box26277_8_gram36_right.bind (run row26277Orientation.signs 16 0xb38787b08740843073b880b7804387b084b080b780b387b1b470b340b140b130) = box26277_8_gram38_run0 :=
  box26277_8_gram38_run0_eq

def box26277_8_gram38 : Tree 12 := .close 16 0xb38787b08740843073b880b7804387b084b080b780b387b1b470b340b140b130
private theorem box26277_8_gram38_checked : box26277_8_gram38.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box26277_8_gram38_run (by decide +kernel)

def box26277_8_gram36 : Tree 12 := .split 21 0x80b7b387807387b1b130b38787b1b130b3879165657487b153417640b1756072547187b0764073407140 0 11 (156646259747891) box26277_8_gram37 box26277_8_gram38
private theorem box26277_8_gram36_checked : box26277_8_gram36.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box26277_8_gram36_run box26277_8_gram36_left_eq box26277_8_gram36_right_eq box26277_8_gram37_checked box26277_8_gram38_checked

private def box26277_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram35_right.bind (run row26277Orientation.signs 32 0xb39893b7b397938798a6736497b39873975387b186b1b68193719650b640764065406140b13093b890b7b387908790759165736480b3917381739753607287b186b1987176406540634071406140b13093b893b7b38797b59165736481736072703287b198713250b64076406540634071406140b530b130b38797b591657364527381736072703287b1325076406540734071406140b530b130b387736452738173703287b1325063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320))).map Grid.toRows)
private def box26277_8_gram39_run0 : Option (Grid 12) := box26277_8_gram39_run0Rows.map Grid.ofRows
private theorem box26277_8_gram39_run0_eq : (box26277_8_gram35_right.bind (run row26277Orientation.signs 32 0xb39893b7b397938798a6736497b39873975387b186b1b68193719650b640764065406140b13093b890b7b387908790759165736480b3917381739753607287b186b1987176406540634071406140b13093b893b7b38797b59165736481736072703287b198713250b64076406540634071406140b530b130b38797b591657364527381736072703287b1325076406540734071406140b530b130b387736452738173703287b1325063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320)) = box26277_8_gram39_run0 := by decide +kernel

private def box26277_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram39_run0.bind (run row26277Orientation.signs 32 0xb39893b7b397938798a6736497b39873975387b186b1b68193719650b640764065406140b13093b890b7b387908790759165736480b3917381739753607287b186b1987176406540634071406140b13093b893b7b38797b59165736481736072703287b198713250b64076406540634071406140b530b130b38797b591657364527381736072703287b132507640))).map Grid.toRows)
private def box26277_8_gram39_run32 : Option (Grid 12) := box26277_8_gram39_run32Rows.map Grid.ofRows
private theorem box26277_8_gram39_run32_eq : (box26277_8_gram39_run0.bind (run row26277Orientation.signs 32 0xb39893b7b397938798a6736497b39873975387b186b1b68193719650b640764065406140b13093b890b7b387908790759165736480b3917381739753607287b186b1987176406540634071406140b13093b893b7b38797b59165736481736072703287b198713250b64076406540634071406140b530b130b38797b591657364527381736072703287b132507640)) = box26277_8_gram39_run32 := by decide +kernel

private def box26277_8_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram39_run32.bind (run row26277Orientation.signs 32 0xb39893b7b397938798a6736497b39873975387b186b1b68193719650b640764065406140b13093b890b7b387908790759165736480b3917381739753607287b186b1987176406540634071406140))).map Grid.toRows)
private def box26277_8_gram39_run64 : Option (Grid 12) := box26277_8_gram39_run64Rows.map Grid.ofRows
private theorem box26277_8_gram39_run64_eq : (box26277_8_gram39_run32.bind (run row26277Orientation.signs 32 0xb39893b7b397938798a6736497b39873975387b186b1b68193719650b640764065406140b13093b890b7b387908790759165736480b3917381739753607287b186b1987176406540634071406140)) = box26277_8_gram39_run64 := by decide +kernel

private def box26277_8_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram39_run64.bind (run row26277Orientation.signs 7 0xb39893b7b397938798a6736497b3))).map Grid.toRows)
private def box26277_8_gram39_run96 : Option (Grid 12) := box26277_8_gram39_run96Rows.map Grid.ofRows
private theorem box26277_8_gram39_run96_eq : (box26277_8_gram39_run64.bind (run row26277Orientation.signs 7 0xb39893b7b397938798a6736497b3)) = box26277_8_gram39_run96 := by decide +kernel

private theorem box26277_8_gram39_run : box26277_8_gram35_right.bind (run row26277Orientation.signs 103 0xb39893b7b397938798a6736497b39873975387b186b1b68193719650b640764065406140b13093b890b7b387908790759165736480b3917381739753607287b186b1987176406540634071406140b13093b893b7b38797b59165736481736072703287b198713250b64076406540634071406140b530b130b38797b591657364527381736072703287b1325076406540734071406140b530b130b387736452738173703287b1325063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320) = box26277_8_gram39_run96 :=
  run_from_eq row26277Orientation.signs 32 71 0xb39893b7b397938798a6736497b39873975387b186b1b68193719650b640764065406140b13093b890b7b387908790759165736480b3917381739753607287b186b1987176406540634071406140b13093b893b7b38797b59165736481736072703287b198713250b64076406540634071406140b530b130b38797b591657364527381736072703287b1325076406540734071406140b530b130b387736452738173703287b1325063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320 box26277_8_gram39_run0_eq (run_from_eq row26277Orientation.signs 32 39 0xb39893b7b397938798a6736497b39873975387b186b1b68193719650b640764065406140b13093b890b7b387908790759165736480b3917381739753607287b186b1987176406540634071406140b13093b893b7b38797b59165736481736072703287b198713250b64076406540634071406140b530b130b38797b591657364527381736072703287b132507640 box26277_8_gram39_run32_eq (run_from_eq row26277Orientation.signs 32 7 0xb39893b7b397938798a6736497b39873975387b186b1b68193719650b640764065406140b13093b890b7b387908790759165736480b3917381739753607287b186b1987176406540634071406140 box26277_8_gram39_run64_eq (box26277_8_gram39_run96_eq)))

def box26277_8_gram39 : Tree 12 := .close 103 0xb39893b7b397938798a6736497b39873975387b186b1b68193719650b640764065406140b13093b890b7b387908790759165736480b3917381739753607287b186b1987176406540634071406140b13093b893b7b38797b59165736481736072703287b198713250b64076406540634071406140b530b130b38797b591657364527381736072703287b1325076406540734071406140b530b130b387736452738173703287b1325063407140b1306310b3875273817371536072703287b15341504187b054703270764071407320
private theorem box26277_8_gram39_checked : box26277_8_gram39.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box26277_8_gram39_run (by decide +kernel)

def box26277_8_gram35 : Tree 12 := .split 12 0x80737153b6727032327073b8b273b340b541b341b140b130 0 7 (106982196725640) box26277_8_gram36 box26277_8_gram39
private theorem box26277_8_gram35_checked : box26277_8_gram35.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box26277_8_gram35_run box26277_8_gram35_left_eq box26277_8_gram35_right_eq box26277_8_gram36_checked box26277_8_gram39_checked

private theorem box26277_8_gram40_run : box26277_8_gram34_right.bind (run row26277Orientation.signs 0 0x0) = box26277_8_gram34_right :=
  run_from_zero row26277Orientation.signs 0 box26277_8_gram34_right

private def box26277_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram34_right 0 0 0 7 (107059894795178) false).map Grid.toRows)
private def box26277_8_gram40_left : Option (Grid 12) := box26277_8_gram40_leftRows.map Grid.ofRows
private theorem box26277_8_gram40_left_eq : splitChild? row26277Orientation.signs box26277_8_gram34_right 0 0 0 7 (107059894795178) false = box26277_8_gram40_left := by decide +kernel

private def box26277_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram34_right 0 0 0 7 (107059894795178) true).map Grid.toRows)
private def box26277_8_gram40_right : Option (Grid 12) := box26277_8_gram40_rightRows.map Grid.ofRows
private theorem box26277_8_gram40_right_eq : splitChild? row26277Orientation.signs box26277_8_gram34_right 0 0 0 7 (107059894795178) true = box26277_8_gram40_right := by decide +kernel

private def box26277_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram40_left.bind (run row26277Orientation.signs 8 0x80b787b3b3402130b370327073407140))).map Grid.toRows)
private def box26277_8_gram41_run0 : Option (Grid 12) := box26277_8_gram41_run0Rows.map Grid.ofRows
private theorem box26277_8_gram41_run0_eq : (box26277_8_gram40_left.bind (run row26277Orientation.signs 8 0x80b787b3b3402130b370327073407140)) = box26277_8_gram41_run0 := by decide +kernel

private theorem box26277_8_gram41_run : box26277_8_gram40_left.bind (run row26277Orientation.signs 8 0x80b787b3b3402130b370327073407140) = box26277_8_gram41_run0 :=
  box26277_8_gram41_run0_eq

private def box26277_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram41_run0 0 0 0 11 (190290624116569) false).map Grid.toRows)
private def box26277_8_gram41_left : Option (Grid 12) := box26277_8_gram41_leftRows.map Grid.ofRows
private theorem box26277_8_gram41_left_eq : splitChild? row26277Orientation.signs box26277_8_gram41_run0 0 0 0 11 (190290624116569) false = box26277_8_gram41_left := by decide +kernel

private def box26277_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram41_run0 0 0 0 11 (190290624116569) true).map Grid.toRows)
private def box26277_8_gram41_right : Option (Grid 12) := box26277_8_gram41_rightRows.map Grid.ofRows
private theorem box26277_8_gram41_right_eq : splitChild? row26277Orientation.signs box26277_8_gram41_run0 0 0 0 11 (190290624116569) true = box26277_8_gram41_right := by decide +kernel

private def box26277_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram41_left.bind (run row26277Orientation.signs 10 0x80b78073873073b880b787b187b0b340b140b130))).map Grid.toRows)
private def box26277_8_gram42_run0 : Option (Grid 12) := box26277_8_gram42_run0Rows.map Grid.ofRows
private theorem box26277_8_gram42_run0_eq : (box26277_8_gram41_left.bind (run row26277Orientation.signs 10 0x80b78073873073b880b787b187b0b340b140b130)) = box26277_8_gram42_run0 := by decide +kernel

private theorem box26277_8_gram42_run : box26277_8_gram41_left.bind (run row26277Orientation.signs 10 0x80b78073873073b880b787b187b0b340b140b130) = box26277_8_gram42_run0 :=
  box26277_8_gram42_run0_eq

def box26277_8_gram42 : Tree 12 := .close 10 0x80b78073873073b880b787b187b0b340b140b130
private theorem box26277_8_gram42_checked : box26277_8_gram42.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box26277_8_gram42_run (by decide +kernel)

private def box26277_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram41_right.bind (run row26277Orientation.signs 10 0x73b8873282b182b0b13073b882b780b7b270b340))).map Grid.toRows)
private def box26277_8_gram43_run0 : Option (Grid 12) := box26277_8_gram43_run0Rows.map Grid.ofRows
private theorem box26277_8_gram43_run0_eq : (box26277_8_gram41_right.bind (run row26277Orientation.signs 10 0x73b8873282b182b0b13073b882b780b7b270b340)) = box26277_8_gram43_run0 := by decide +kernel

private theorem box26277_8_gram43_run : box26277_8_gram41_right.bind (run row26277Orientation.signs 10 0x73b8873282b182b0b13073b882b780b7b270b340) = box26277_8_gram43_run0 :=
  box26277_8_gram43_run0_eq

def box26277_8_gram43 : Tree 12 := .close 10 0x73b8873282b182b0b13073b882b780b7b270b340
private theorem box26277_8_gram43_checked : box26277_8_gram43.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box26277_8_gram43_run (by decide +kernel)

def box26277_8_gram41 : Tree 12 := .split 8 0x80b787b3b3402130b370327073407140 0 11 (190290624116569) box26277_8_gram42 box26277_8_gram43
private theorem box26277_8_gram41_checked : box26277_8_gram41.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box26277_8_gram41_run box26277_8_gram41_left_eq box26277_8_gram41_right_eq box26277_8_gram42_checked box26277_8_gram43_checked

private def box26277_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram40_right.bind (run row26277Orientation.signs 32 0x80b7b38773645273817380736072703287b13250764063407140b130b3877364527381736072703287b186b13250b6407640634071406140b130b387736452736072703287b132507640b130b387736452736072703287b132507640634071405273607276407364846360728732703282b182b0b270325076402130527370323250b3406340b140b130b3206310657480737153b6726072534150415470b27076407320))).map Grid.toRows)
private def box26277_8_gram44_run0 : Option (Grid 12) := box26277_8_gram44_run0Rows.map Grid.ofRows
private theorem box26277_8_gram44_run0_eq : (box26277_8_gram40_right.bind (run row26277Orientation.signs 32 0x80b7b38773645273817380736072703287b13250764063407140b130b3877364527381736072703287b186b13250b6407640634071406140b130b387736452736072703287b132507640b130b387736452736072703287b132507640634071405273607276407364846360728732703282b182b0b270325076402130527370323250b3406340b140b130b3206310657480737153b6726072534150415470b27076407320)) = box26277_8_gram44_run0 := by decide +kernel

private def box26277_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram44_run0.bind (run row26277Orientation.signs 32 0x80b7b38773645273817380736072703287b13250764063407140b130b3877364527381736072703287b186b13250b6407640634071406140b130b387736452736072703287b132507640b130b387736452736072703287b1325076406340714052736072))).map Grid.toRows)
private def box26277_8_gram44_run32 : Option (Grid 12) := box26277_8_gram44_run32Rows.map Grid.ofRows
private theorem box26277_8_gram44_run32_eq : (box26277_8_gram44_run0.bind (run row26277Orientation.signs 32 0x80b7b38773645273817380736072703287b13250764063407140b130b3877364527381736072703287b186b13250b6407640634071406140b130b387736452736072703287b132507640b130b387736452736072703287b1325076406340714052736072)) = box26277_8_gram44_run32 := by decide +kernel

private def box26277_8_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram44_run32.bind (run row26277Orientation.signs 18 0x80b7b38773645273817380736072703287b13250764063407140b130b387736452738173))).map Grid.toRows)
private def box26277_8_gram44_run64 : Option (Grid 12) := box26277_8_gram44_run64Rows.map Grid.ofRows
private theorem box26277_8_gram44_run64_eq : (box26277_8_gram44_run32.bind (run row26277Orientation.signs 18 0x80b7b38773645273817380736072703287b13250764063407140b130b387736452738173)) = box26277_8_gram44_run64 := by decide +kernel

private theorem box26277_8_gram44_run : box26277_8_gram40_right.bind (run row26277Orientation.signs 82 0x80b7b38773645273817380736072703287b13250764063407140b130b3877364527381736072703287b186b13250b6407640634071406140b130b387736452736072703287b132507640b130b387736452736072703287b132507640634071405273607276407364846360728732703282b182b0b270325076402130527370323250b3406340b140b130b3206310657480737153b6726072534150415470b27076407320) = box26277_8_gram44_run64 :=
  run_from_eq row26277Orientation.signs 32 50 0x80b7b38773645273817380736072703287b13250764063407140b130b3877364527381736072703287b186b13250b6407640634071406140b130b387736452736072703287b132507640b130b387736452736072703287b132507640634071405273607276407364846360728732703282b182b0b270325076402130527370323250b3406340b140b130b3206310657480737153b6726072534150415470b27076407320 box26277_8_gram44_run0_eq (run_from_eq row26277Orientation.signs 32 18 0x80b7b38773645273817380736072703287b13250764063407140b130b3877364527381736072703287b186b13250b6407640634071406140b130b387736452736072703287b132507640b130b387736452736072703287b1325076406340714052736072 box26277_8_gram44_run32_eq (box26277_8_gram44_run64_eq))

private def box26277_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram44_run64 0 0 0 11 (190290624116569) false).map Grid.toRows)
private def box26277_8_gram44_left : Option (Grid 12) := box26277_8_gram44_leftRows.map Grid.ofRows
private theorem box26277_8_gram44_left_eq : splitChild? row26277Orientation.signs box26277_8_gram44_run64 0 0 0 11 (190290624116569) false = box26277_8_gram44_left := by decide +kernel

private def box26277_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram44_run64 0 0 0 11 (190290624116569) true).map Grid.toRows)
private def box26277_8_gram44_right : Option (Grid 12) := box26277_8_gram44_rightRows.map Grid.ofRows
private theorem box26277_8_gram44_right_eq : splitChild? row26277Orientation.signs box26277_8_gram44_run64 0 0 0 11 (190290624116569) true = box26277_8_gram44_right := by decide +kernel

private def box26277_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram44_left.bind (run row26277Orientation.signs 32 0x10b990a696b5a084a083b57380736072b532703287b184b1b68132b0b64076406540b14071406140b4308430b230b13073b880b7b387b287a486736480b3827381736072703287b186b184b1b6813250b6407640b3406340b14071406140b4308430b130))).map Grid.toRows)
private def box26277_8_gram45_run0 : Option (Grid 12) := box26277_8_gram45_run0Rows.map Grid.ofRows
private theorem box26277_8_gram45_run0_eq : (box26277_8_gram44_left.bind (run row26277Orientation.signs 32 0x10b990a696b5a084a083b57380736072b532703287b184b1b68132b0b64076406540b14071406140b4308430b230b13073b880b7b387b287a486736480b3827381736072703287b186b184b1b6813250b6407640b3406340b14071406140b4308430b130)) = box26277_8_gram45_run0 := by decide +kernel

private def box26277_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram45_run0.bind (run row26277Orientation.signs 18 0x10b990a696b5a084a083b57380736072b532703287b184b1b68132b0b64076406540b140))).map Grid.toRows)
private def box26277_8_gram45_run32 : Option (Grid 12) := box26277_8_gram45_run32Rows.map Grid.ofRows
private theorem box26277_8_gram45_run32_eq : (box26277_8_gram45_run0.bind (run row26277Orientation.signs 18 0x10b990a696b5a084a083b57380736072b532703287b184b1b68132b0b64076406540b140)) = box26277_8_gram45_run32 := by decide +kernel

private theorem box26277_8_gram45_run : box26277_8_gram44_left.bind (run row26277Orientation.signs 50 0x10b990a696b5a084a083b57380736072b532703287b184b1b68132b0b64076406540b14071406140b4308430b230b13073b880b7b387b287a486736480b3827381736072703287b186b184b1b6813250b6407640b3406340b14071406140b4308430b130) = box26277_8_gram45_run32 :=
  run_from_eq row26277Orientation.signs 32 18 0x10b990a696b5a084a083b57380736072b532703287b184b1b68132b0b64076406540b14071406140b4308430b230b13073b880b7b387b287a486736480b3827381736072703287b186b184b1b6813250b6407640b3406340b14071406140b4308430b130 box26277_8_gram45_run0_eq (box26277_8_gram45_run32_eq)

def box26277_8_gram45 : Tree 12 := .close 50 0x10b990a696b5a084a083b57380736072b532703287b184b1b68132b0b64076406540b14071406140b4308430b230b13073b880b7b387b287a486736480b3827381736072703287b186b184b1b6813250b6407640b3406340b14071406140b4308430b130
private theorem box26277_8_gram45_checked : box26277_8_gram45.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box26277_8_gram45_run (by decide +kernel)

private def box26277_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram44_right.bind (run row26277Orientation.signs 9 0xb2878273873287b1b13073b882b7b340b230))).map Grid.toRows)
private def box26277_8_gram46_run0 : Option (Grid 12) := box26277_8_gram46_run0Rows.map Grid.ofRows
private theorem box26277_8_gram46_run0_eq : (box26277_8_gram44_right.bind (run row26277Orientation.signs 9 0xb2878273873287b1b13073b882b7b340b230)) = box26277_8_gram46_run0 := by decide +kernel

private theorem box26277_8_gram46_run : box26277_8_gram44_right.bind (run row26277Orientation.signs 9 0xb2878273873287b1b13073b882b7b340b230) = box26277_8_gram46_run0 :=
  box26277_8_gram46_run0_eq

def box26277_8_gram46 : Tree 12 := .close 9 0xb2878273873287b1b13073b882b7b340b230
private theorem box26277_8_gram46_checked : box26277_8_gram46.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box26277_8_gram46_run (by decide +kernel)

def box26277_8_gram44 : Tree 12 := .split 82 0x80b7b38773645273817380736072703287b13250764063407140b130b3877364527381736072703287b186b13250b6407640634071406140b130b387736452736072703287b132507640b130b387736452736072703287b132507640634071405273607276407364846360728732703282b182b0b270325076402130527370323250b3406340b140b130b3206310657480737153b6726072534150415470b27076407320 0 11 (190290624116569) box26277_8_gram45 box26277_8_gram46
private theorem box26277_8_gram44_checked : box26277_8_gram44.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box26277_8_gram44_run box26277_8_gram44_left_eq box26277_8_gram44_right_eq box26277_8_gram45_checked box26277_8_gram46_checked

def box26277_8_gram40 : Tree 12 := .split 0 0x0 0 7 (107059894795178) box26277_8_gram41 box26277_8_gram44
private theorem box26277_8_gram40_checked : box26277_8_gram40.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box26277_8_gram40_run box26277_8_gram40_left_eq box26277_8_gram40_right_eq box26277_8_gram41_checked box26277_8_gram44_checked

def box26277_8_gram34 : Tree 12 := .split 4 0x6072703254707640 0 11 (173468441932230) box26277_8_gram35 box26277_8_gram40
private theorem box26277_8_gram34_checked : box26277_8_gram34.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box26277_8_gram34_run box26277_8_gram34_left_eq box26277_8_gram34_right_eq box26277_8_gram35_checked box26277_8_gram40_checked

def box26277_8_gram24 : Tree 12 := .split 0 0x0 0 7 (80056553395009) box26277_8_gram25 box26277_8_gram34
theorem box26277_8_gram24_checked : box26277_8_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box26277_8_gram24_run box26277_8_gram24_left_eq box26277_8_gram24_right_eq box26277_8_gram25_checked box26277_8_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
