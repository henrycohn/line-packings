module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box07.Bounds

/-! # Gram checks for row 26277 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26277_7_gram22_run : box26277_7_gram6_right.bind (run row26277Orientation.signs 0 0x0) = box26277_7_gram6_right :=
  run_from_zero row26277Orientation.signs 0 box26277_7_gram6_right

private def box26277_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram6_right 0 0 0 7 (79629503082678) false).map Grid.toRows)
private def box26277_7_gram22_left : Option (Grid 12) := box26277_7_gram22_leftRows.map Grid.ofRows
private theorem box26277_7_gram22_left_eq : splitChild? row26277Orientation.signs box26277_7_gram6_right 0 0 0 7 (79629503082678) false = box26277_7_gram22_left := by decide +kernel

private def box26277_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram6_right 0 0 0 7 (79629503082678) true).map Grid.toRows)
private def box26277_7_gram22_right : Option (Grid 12) := box26277_7_gram22_rightRows.map Grid.ofRows
private theorem box26277_7_gram22_right_eq : splitChild? row26277Orientation.signs box26277_7_gram6_right 0 0 0 7 (79629503082678) true = box26277_7_gram22_right := by decide +kernel

private theorem box26277_7_gram23_run : box26277_7_gram22_left.bind (run row26277Orientation.signs 0 0x0) = box26277_7_gram22_left :=
  run_from_zero row26277Orientation.signs 0 box26277_7_gram22_left

private def box26277_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram22_left 0 0 0 11 (172784487250592) false).map Grid.toRows)
private def box26277_7_gram23_left : Option (Grid 12) := box26277_7_gram23_leftRows.map Grid.ofRows
private theorem box26277_7_gram23_left_eq : splitChild? row26277Orientation.signs box26277_7_gram22_left 0 0 0 11 (172784487250592) false = box26277_7_gram23_left := by decide +kernel

private def box26277_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram22_left 0 0 0 11 (172784487250592) true).map Grid.toRows)
private def box26277_7_gram23_right : Option (Grid 12) := box26277_7_gram23_rightRows.map Grid.ofRows
private theorem box26277_7_gram23_right_eq : splitChild? row26277Orientation.signs box26277_7_gram22_left 0 0 0 11 (172784487250592) true = box26277_7_gram23_right := by decide +kernel

private def box26277_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram23_left.bind (run row26277Orientation.signs 9 0x82b080b787b373b880b3b340b341b140b130))).map Grid.toRows)
private def box26277_7_gram24_run0 : Option (Grid 12) := box26277_7_gram24_run0Rows.map Grid.ofRows
private theorem box26277_7_gram24_run0_eq : (box26277_7_gram23_left.bind (run row26277Orientation.signs 9 0x82b080b787b373b880b3b340b341b140b130)) = box26277_7_gram24_run0 := by decide +kernel

private theorem box26277_7_gram24_run : box26277_7_gram23_left.bind (run row26277Orientation.signs 9 0x82b080b787b373b880b3b340b341b140b130) = box26277_7_gram24_run0 :=
  box26277_7_gram24_run0_eq

private def box26277_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram24_run0 0 0 0 7 (50388052277729) false).map Grid.toRows)
private def box26277_7_gram24_left : Option (Grid 12) := box26277_7_gram24_leftRows.map Grid.ofRows
private theorem box26277_7_gram24_left_eq : splitChild? row26277Orientation.signs box26277_7_gram24_run0 0 0 0 7 (50388052277729) false = box26277_7_gram24_left := by decide +kernel

private def box26277_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram24_run0 0 0 0 7 (50388052277729) true).map Grid.toRows)
private def box26277_7_gram24_right : Option (Grid 12) := box26277_7_gram24_rightRows.map Grid.ofRows
private theorem box26277_7_gram24_right_eq : splitChild? row26277Orientation.signs box26277_7_gram24_run0 0 0 0 7 (50388052277729) true = box26277_7_gram24_right := by decide +kernel

private def box26277_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram24_left.bind (run row26277Orientation.signs 17 0xb28782b187b0b27021708730713073b870b880b780b387b0b340873080b787b0b470))).map Grid.toRows)
private def box26277_7_gram25_run0 : Option (Grid 12) := box26277_7_gram25_run0Rows.map Grid.ofRows
private theorem box26277_7_gram25_run0_eq : (box26277_7_gram24_left.bind (run row26277Orientation.signs 17 0xb28782b187b0b27021708730713073b870b880b780b387b0b340873080b787b0b470)) = box26277_7_gram25_run0 := by decide +kernel

private theorem box26277_7_gram25_run : box26277_7_gram24_left.bind (run row26277Orientation.signs 17 0xb28782b187b0b27021708730713073b870b880b780b387b0b340873080b787b0b470) = box26277_7_gram25_run0 :=
  box26277_7_gram25_run0_eq

def box26277_7_gram25 : Tree 12 := .close 17 0xb28782b187b0b27021708730713073b870b880b780b387b0b340873080b787b0b470
private theorem box26277_7_gram25_checked : box26277_7_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box26277_7_gram25_run (by decide +kernel)

private def box26277_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram24_right.bind (run row26277Orientation.signs 23 0x70b88740843080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b080b384b1b340b140b470))).map Grid.toRows)
private def box26277_7_gram26_run0 : Option (Grid 12) := box26277_7_gram26_run0Rows.map Grid.ofRows
private theorem box26277_7_gram26_run0_eq : (box26277_7_gram24_right.bind (run row26277Orientation.signs 23 0x70b88740843080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b080b384b1b340b140b470)) = box26277_7_gram26_run0 := by decide +kernel

private theorem box26277_7_gram26_run : box26277_7_gram24_right.bind (run row26277Orientation.signs 23 0x70b88740843080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b080b384b1b340b140b470) = box26277_7_gram26_run0 :=
  box26277_7_gram26_run0_eq

def box26277_7_gram26 : Tree 12 := .close 23 0x70b88740843080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b080b384b1b340b140b470
private theorem box26277_7_gram26_checked : box26277_7_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box26277_7_gram26_run (by decide +kernel)

def box26277_7_gram24 : Tree 12 := .split 9 0x82b080b787b373b880b3b340b341b140b130 0 7 (50388052277729) box26277_7_gram25 box26277_7_gram26
private theorem box26277_7_gram24_checked : box26277_7_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box26277_7_gram24_run box26277_7_gram24_left_eq box26277_7_gram24_right_eq box26277_7_gram25_checked box26277_7_gram26_checked

private theorem box26277_7_gram27_run : box26277_7_gram23_right.bind (run row26277Orientation.signs 0 0x0) = box26277_7_gram23_right :=
  run_from_zero row26277Orientation.signs 0 box26277_7_gram23_right

private def box26277_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram23_right 0 0 0 7 (50388052277729) false).map Grid.toRows)
private def box26277_7_gram27_left : Option (Grid 12) := box26277_7_gram27_leftRows.map Grid.ofRows
private theorem box26277_7_gram27_left_eq : splitChild? row26277Orientation.signs box26277_7_gram23_right 0 0 0 7 (50388052277729) false = box26277_7_gram27_left := by decide +kernel

private def box26277_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram23_right 0 0 0 7 (50388052277729) true).map Grid.toRows)
private def box26277_7_gram27_right : Option (Grid 12) := box26277_7_gram27_rightRows.map Grid.ofRows
private theorem box26277_7_gram27_right_eq : splitChild? row26277Orientation.signs box26277_7_gram23_right 0 0 0 7 (50388052277729) true = box26277_7_gram27_right := by decide +kernel

private def box26277_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram27_left.bind (run row26277Orientation.signs 17 0x70b880b7807387b282b182b0b140b13082b780b78741b370b2702170734071407130))).map Grid.toRows)
private def box26277_7_gram28_run0 : Option (Grid 12) := box26277_7_gram28_run0Rows.map Grid.ofRows
private theorem box26277_7_gram28_run0_eq : (box26277_7_gram27_left.bind (run row26277Orientation.signs 17 0x70b880b7807387b282b182b0b140b13082b780b78741b370b2702170734071407130)) = box26277_7_gram28_run0 := by decide +kernel

private theorem box26277_7_gram28_run : box26277_7_gram27_left.bind (run row26277Orientation.signs 17 0x70b880b7807387b282b182b0b140b13082b780b78741b370b2702170734071407130) = box26277_7_gram28_run0 :=
  box26277_7_gram28_run0_eq

def box26277_7_gram28 : Tree 12 := .close 17 0x70b880b7807387b282b182b0b140b13082b780b78741b370b2702170734071407130
private theorem box26277_7_gram28_checked : box26277_7_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box26277_7_gram28_run (by decide +kernel)

private def box26277_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram27_right.bind (run row26277Orientation.signs 5 0x80b7b370217071407130))).map Grid.toRows)
private def box26277_7_gram29_run0 : Option (Grid 12) := box26277_7_gram29_run0Rows.map Grid.ofRows
private theorem box26277_7_gram29_run0_eq : (box26277_7_gram27_right.bind (run row26277Orientation.signs 5 0x80b7b370217071407130)) = box26277_7_gram29_run0 := by decide +kernel

private theorem box26277_7_gram29_run : box26277_7_gram27_right.bind (run row26277Orientation.signs 5 0x80b7b370217071407130) = box26277_7_gram29_run0 :=
  box26277_7_gram29_run0_eq

private def box26277_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram29_run0 0 0 0 11 (189763928822284) false).map Grid.toRows)
private def box26277_7_gram29_left : Option (Grid 12) := box26277_7_gram29_leftRows.map Grid.ofRows
private theorem box26277_7_gram29_left_eq : splitChild? row26277Orientation.signs box26277_7_gram29_run0 0 0 0 11 (189763928822284) false = box26277_7_gram29_left := by decide +kernel

private def box26277_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram29_run0 0 0 0 11 (189763928822284) true).map Grid.toRows)
private def box26277_7_gram29_right : Option (Grid 12) := box26277_7_gram29_rightRows.map Grid.ofRows
private theorem box26277_7_gram29_right_eq : splitChild? row26277Orientation.signs box26277_7_gram29_run0 0 0 0 11 (189763928822284) true = box26277_7_gram29_right := by decide +kernel

private def box26277_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram29_left.bind (run row26277Orientation.signs 10 0x80b78073704387b0873073b880b787b380b3b340))).map Grid.toRows)
private def box26277_7_gram30_run0 : Option (Grid 12) := box26277_7_gram30_run0Rows.map Grid.ofRows
private theorem box26277_7_gram30_run0_eq : (box26277_7_gram29_left.bind (run row26277Orientation.signs 10 0x80b78073704387b0873073b880b787b380b3b340)) = box26277_7_gram30_run0 := by decide +kernel

private theorem box26277_7_gram30_run : box26277_7_gram29_left.bind (run row26277Orientation.signs 10 0x80b78073704387b0873073b880b787b380b3b340) = box26277_7_gram30_run0 :=
  box26277_7_gram30_run0_eq

def box26277_7_gram30 : Tree 12 := .close 10 0x80b78073704387b0873073b880b787b380b3b340
private theorem box26277_7_gram30_checked : box26277_7_gram30.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box26277_7_gram30_run (by decide +kernel)

private def box26277_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram29_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340))).map Grid.toRows)
private def box26277_7_gram31_run0 : Option (Grid 12) := box26277_7_gram31_run0Rows.map Grid.ofRows
private theorem box26277_7_gram31_run0_eq : (box26277_7_gram29_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340)) = box26277_7_gram31_run0 := by decide +kernel

private theorem box26277_7_gram31_run : box26277_7_gram29_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340) = box26277_7_gram31_run0 :=
  box26277_7_gram31_run0_eq

def box26277_7_gram31 : Tree 12 := .close 10 0x82b782b18730b13073b880b787b382b0b270b340
private theorem box26277_7_gram31_checked : box26277_7_gram31.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box26277_7_gram31_run (by decide +kernel)

def box26277_7_gram29 : Tree 12 := .split 5 0x80b7b370217071407130 0 11 (189763928822284) box26277_7_gram30 box26277_7_gram31
private theorem box26277_7_gram29_checked : box26277_7_gram29.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box26277_7_gram29_run box26277_7_gram29_left_eq box26277_7_gram29_right_eq box26277_7_gram30_checked box26277_7_gram31_checked

def box26277_7_gram27 : Tree 12 := .split 0 0x0 0 7 (50388052277729) box26277_7_gram28 box26277_7_gram29
private theorem box26277_7_gram27_checked : box26277_7_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box26277_7_gram27_run box26277_7_gram27_left_eq box26277_7_gram27_right_eq box26277_7_gram28_checked box26277_7_gram29_checked

def box26277_7_gram23 : Tree 12 := .split 0 0x0 0 11 (172784487250592) box26277_7_gram24 box26277_7_gram27
private theorem box26277_7_gram23_checked : box26277_7_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box26277_7_gram23_run box26277_7_gram23_left_eq box26277_7_gram23_right_eq box26277_7_gram24_checked box26277_7_gram27_checked

private def box26277_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram22_right.bind (run row26277Orientation.signs 2 0x54707640))).map Grid.toRows)
private def box26277_7_gram32_run0 : Option (Grid 12) := box26277_7_gram32_run0Rows.map Grid.ofRows
private theorem box26277_7_gram32_run0_eq : (box26277_7_gram22_right.bind (run row26277Orientation.signs 2 0x54707640)) = box26277_7_gram32_run0 := by decide +kernel

private theorem box26277_7_gram32_run : box26277_7_gram22_right.bind (run row26277Orientation.signs 2 0x54707640) = box26277_7_gram32_run0 :=
  box26277_7_gram32_run0_eq

private def box26277_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram32_run0 0 0 0 11 (172784487250592) false).map Grid.toRows)
private def box26277_7_gram32_left : Option (Grid 12) := box26277_7_gram32_leftRows.map Grid.ofRows
private theorem box26277_7_gram32_left_eq : splitChild? row26277Orientation.signs box26277_7_gram32_run0 0 0 0 11 (172784487250592) false = box26277_7_gram32_left := by decide +kernel

private def box26277_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram32_run0 0 0 0 11 (172784487250592) true).map Grid.toRows)
private def box26277_7_gram32_right : Option (Grid 12) := box26277_7_gram32_rightRows.map Grid.ofRows
private theorem box26277_7_gram32_right_eq : splitChild? row26277Orientation.signs box26277_7_gram32_run0 0 0 0 11 (172784487250592) true = box26277_7_gram32_right := by decide +kernel

private def box26277_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram32_left.bind (run row26277Orientation.signs 8 0xb67280b3b273b340b541b341b140b130))).map Grid.toRows)
private def box26277_7_gram33_run0 : Option (Grid 12) := box26277_7_gram33_run0Rows.map Grid.ofRows
private theorem box26277_7_gram33_run0_eq : (box26277_7_gram32_left.bind (run row26277Orientation.signs 8 0xb67280b3b273b340b541b341b140b130)) = box26277_7_gram33_run0 := by decide +kernel

private theorem box26277_7_gram33_run : box26277_7_gram32_left.bind (run row26277Orientation.signs 8 0xb67280b3b273b340b541b341b140b130) = box26277_7_gram33_run0 :=
  box26277_7_gram33_run0_eq

private def box26277_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram33_run0 0 0 0 7 (106930181292790) false).map Grid.toRows)
private def box26277_7_gram33_left : Option (Grid 12) := box26277_7_gram33_leftRows.map Grid.ofRows
private theorem box26277_7_gram33_left_eq : splitChild? row26277Orientation.signs box26277_7_gram33_run0 0 0 0 7 (106930181292790) false = box26277_7_gram33_left := by decide +kernel

private def box26277_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram33_run0 0 0 0 7 (106930181292790) true).map Grid.toRows)
private def box26277_7_gram33_right : Option (Grid 12) := box26277_7_gram33_rightRows.map Grid.ofRows
private theorem box26277_7_gram33_right_eq : splitChild? row26277Orientation.signs box26277_7_gram33_run0 0 0 0 7 (106930181292790) true = box26277_7_gram33_right := by decide +kernel

private def box26277_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram33_left.bind (run row26277Orientation.signs 23 0x807387b1b13080b7b38787b1b130b38787b1b130b3879165657487b1534150417640b1756072547187b073407140))).map Grid.toRows)
private def box26277_7_gram34_run0 : Option (Grid 12) := box26277_7_gram34_run0Rows.map Grid.ofRows
private theorem box26277_7_gram34_run0_eq : (box26277_7_gram33_left.bind (run row26277Orientation.signs 23 0x807387b1b13080b7b38787b1b130b38787b1b130b3879165657487b1534150417640b1756072547187b073407140)) = box26277_7_gram34_run0 := by decide +kernel

private theorem box26277_7_gram34_run : box26277_7_gram33_left.bind (run row26277Orientation.signs 23 0x807387b1b13080b7b38787b1b130b38787b1b130b3879165657487b1534150417640b1756072547187b073407140) = box26277_7_gram34_run0 :=
  box26277_7_gram34_run0_eq

private def box26277_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram34_run0 0 0 0 11 (155805045678900) false).map Grid.toRows)
private def box26277_7_gram34_left : Option (Grid 12) := box26277_7_gram34_leftRows.map Grid.ofRows
private theorem box26277_7_gram34_left_eq : splitChild? row26277Orientation.signs box26277_7_gram34_run0 0 0 0 11 (155805045678900) false = box26277_7_gram34_left := by decide +kernel

private def box26277_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram34_run0 0 0 0 11 (155805045678900) true).map Grid.toRows)
private def box26277_7_gram34_right : Option (Grid 12) := box26277_7_gram34_rightRows.map Grid.ofRows
private theorem box26277_7_gram34_right_eq : splitChild? row26277Orientation.signs box26277_7_gram34_run0 0 0 0 11 (155805045678900) true = box26277_7_gram34_right := by decide +kernel

private def box26277_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram34_left.bind (run row26277Orientation.signs 32 0xb975b57397535341935093b854b793b790b7b387908790a69785a084857387b1987187b0b430b13085b780b7b3879187a48697b5a083b5738143804387b186b184b0b5308430b13073b880b7b3878143804387b184b0b640b3408430b130))).map Grid.toRows)
private def box26277_7_gram35_run0 : Option (Grid 12) := box26277_7_gram35_run0Rows.map Grid.ofRows
private theorem box26277_7_gram35_run0_eq : (box26277_7_gram34_left.bind (run row26277Orientation.signs 32 0xb975b57397535341935093b854b793b790b7b387908790a69785a084857387b1987187b0b430b13085b780b7b3879187a48697b5a083b5738143804387b186b184b0b5308430b13073b880b7b3878143804387b184b0b640b3408430b130)) = box26277_7_gram35_run0 := by decide +kernel

private def box26277_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram35_run0.bind (run row26277Orientation.signs 15 0xb975b57397535341935093b854b793b790b7b387908790a69785a0848573))).map Grid.toRows)
private def box26277_7_gram35_run32 : Option (Grid 12) := box26277_7_gram35_run32Rows.map Grid.ofRows
private theorem box26277_7_gram35_run32_eq : (box26277_7_gram35_run0.bind (run row26277Orientation.signs 15 0xb975b57397535341935093b854b793b790b7b387908790a69785a0848573)) = box26277_7_gram35_run32 := by decide +kernel

private theorem box26277_7_gram35_run : box26277_7_gram34_left.bind (run row26277Orientation.signs 47 0xb975b57397535341935093b854b793b790b7b387908790a69785a084857387b1987187b0b430b13085b780b7b3879187a48697b5a083b5738143804387b186b184b0b5308430b13073b880b7b3878143804387b184b0b640b3408430b130) = box26277_7_gram35_run32 :=
  run_from_eq row26277Orientation.signs 32 15 0xb975b57397535341935093b854b793b790b7b387908790a69785a084857387b1987187b0b430b13085b780b7b3879187a48697b5a083b5738143804387b186b184b0b5308430b13073b880b7b3878143804387b184b0b640b3408430b130 box26277_7_gram35_run0_eq (box26277_7_gram35_run32_eq)

def box26277_7_gram35 : Tree 12 := .close 47 0xb975b57397535341935093b854b793b790b7b387908790a69785a084857387b1987187b0b430b13085b780b7b3879187a48697b5a083b5738143804387b186b184b0b5308430b13073b880b7b3878143804387b184b0b640b3408430b130
private theorem box26277_7_gram35_checked : box26277_7_gram35.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box26277_7_gram35_run (by decide +kernel)

private def box26277_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram34_right.bind (run row26277Orientation.signs 11 0x80b7804384b08740843080b780b387b1b340b140b130))).map Grid.toRows)
private def box26277_7_gram36_run0 : Option (Grid 12) := box26277_7_gram36_run0Rows.map Grid.ofRows
private theorem box26277_7_gram36_run0_eq : (box26277_7_gram34_right.bind (run row26277Orientation.signs 11 0x80b7804384b08740843080b780b387b1b340b140b130)) = box26277_7_gram36_run0 := by decide +kernel

private theorem box26277_7_gram36_run : box26277_7_gram34_right.bind (run row26277Orientation.signs 11 0x80b7804384b08740843080b780b387b1b340b140b130) = box26277_7_gram36_run0 :=
  box26277_7_gram36_run0_eq

def box26277_7_gram36 : Tree 12 := .close 11 0x80b7804384b08740843080b780b387b1b340b140b130
private theorem box26277_7_gram36_checked : box26277_7_gram36.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box26277_7_gram36_run (by decide +kernel)

def box26277_7_gram34 : Tree 12 := .split 23 0x807387b1b13080b7b38787b1b130b38787b1b130b3879165657487b1534150417640b1756072547187b073407140 0 11 (155805045678900) box26277_7_gram35 box26277_7_gram36
private theorem box26277_7_gram34_checked : box26277_7_gram34.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box26277_7_gram34_run box26277_7_gram34_left_eq box26277_7_gram34_right_eq box26277_7_gram35_checked box26277_7_gram36_checked

private def box26277_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram33_right.bind (run row26277Orientation.signs 32 0x90a6a09590b490536072a562a0619650945093507640654093b894b793b790b7b3879087a2859075a265a1658273527397536072703287b1987132507640654071406140b13093b885b793b7b38797b59165736480b3b5738573527381736072703287b19871325076406540634071406140b130b38797b591657364527381736072703287b1325076406540634071406140b530b130a5b9b38752738173703287b132507140b530b1306310b387657471536072703287b15341504187b054703270764071407320))).map Grid.toRows)
private def box26277_7_gram37_run0 : Option (Grid 12) := box26277_7_gram37_run0Rows.map Grid.ofRows
private theorem box26277_7_gram37_run0_eq : (box26277_7_gram33_right.bind (run row26277Orientation.signs 32 0x90a6a09590b490536072a562a0619650945093507640654093b894b793b790b7b3879087a2859075a265a1658273527397536072703287b1987132507640654071406140b13093b885b793b7b38797b59165736480b3b5738573527381736072703287b19871325076406540634071406140b130b38797b591657364527381736072703287b1325076406540634071406140b530b130a5b9b38752738173703287b132507140b530b1306310b387657471536072703287b15341504187b054703270764071407320)) = box26277_7_gram37_run0 := by decide +kernel

private def box26277_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram37_run0.bind (run row26277Orientation.signs 32 0x90a6a09590b490536072a562a0619650945093507640654093b894b793b790b7b3879087a2859075a265a1658273527397536072703287b1987132507640654071406140b13093b885b793b7b38797b59165736480b3b5738573527381736072703287b19871325076406540634071406140b130b38797b591657364527381736072703287b13250))).map Grid.toRows)
private def box26277_7_gram37_run32 : Option (Grid 12) := box26277_7_gram37_run32Rows.map Grid.ofRows
private theorem box26277_7_gram37_run32_eq : (box26277_7_gram37_run0.bind (run row26277Orientation.signs 32 0x90a6a09590b490536072a562a0619650945093507640654093b894b793b790b7b3879087a2859075a265a1658273527397536072703287b1987132507640654071406140b13093b885b793b7b38797b59165736480b3b5738573527381736072703287b19871325076406540634071406140b130b38797b591657364527381736072703287b13250)) = box26277_7_gram37_run32 := by decide +kernel

private def box26277_7_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram37_run32.bind (run row26277Orientation.signs 32 0x90a6a09590b490536072a562a0619650945093507640654093b894b793b790b7b3879087a2859075a265a1658273527397536072703287b1987132507640654071406140b13093b8))).map Grid.toRows)
private def box26277_7_gram37_run64 : Option (Grid 12) := box26277_7_gram37_run64Rows.map Grid.ofRows
private theorem box26277_7_gram37_run64_eq : (box26277_7_gram37_run32.bind (run row26277Orientation.signs 32 0x90a6a09590b490536072a562a0619650945093507640654093b894b793b790b7b3879087a2859075a265a1658273527397536072703287b1987132507640654071406140b13093b8)) = box26277_7_gram37_run64 := by decide +kernel

private def box26277_7_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram37_run64.bind (run row26277Orientation.signs 4 0x90a6a09590b49053))).map Grid.toRows)
private def box26277_7_gram37_run96 : Option (Grid 12) := box26277_7_gram37_run96Rows.map Grid.ofRows
private theorem box26277_7_gram37_run96_eq : (box26277_7_gram37_run64.bind (run row26277Orientation.signs 4 0x90a6a09590b49053)) = box26277_7_gram37_run96 := by decide +kernel

private theorem box26277_7_gram37_run : box26277_7_gram33_right.bind (run row26277Orientation.signs 100 0x90a6a09590b490536072a562a0619650945093507640654093b894b793b790b7b3879087a2859075a265a1658273527397536072703287b1987132507640654071406140b13093b885b793b7b38797b59165736480b3b5738573527381736072703287b19871325076406540634071406140b130b38797b591657364527381736072703287b1325076406540634071406140b530b130a5b9b38752738173703287b132507140b530b1306310b387657471536072703287b15341504187b054703270764071407320) = box26277_7_gram37_run96 :=
  run_from_eq row26277Orientation.signs 32 68 0x90a6a09590b490536072a562a0619650945093507640654093b894b793b790b7b3879087a2859075a265a1658273527397536072703287b1987132507640654071406140b13093b885b793b7b38797b59165736480b3b5738573527381736072703287b19871325076406540634071406140b130b38797b591657364527381736072703287b1325076406540634071406140b530b130a5b9b38752738173703287b132507140b530b1306310b387657471536072703287b15341504187b054703270764071407320 box26277_7_gram37_run0_eq (run_from_eq row26277Orientation.signs 32 36 0x90a6a09590b490536072a562a0619650945093507640654093b894b793b790b7b3879087a2859075a265a1658273527397536072703287b1987132507640654071406140b13093b885b793b7b38797b59165736480b3b5738573527381736072703287b19871325076406540634071406140b130b38797b591657364527381736072703287b13250 box26277_7_gram37_run32_eq (run_from_eq row26277Orientation.signs 32 4 0x90a6a09590b490536072a562a0619650945093507640654093b894b793b790b7b3879087a2859075a265a1658273527397536072703287b1987132507640654071406140b13093b8 box26277_7_gram37_run64_eq (box26277_7_gram37_run96_eq)))

def box26277_7_gram37 : Tree 12 := .close 100 0x90a6a09590b490536072a562a0619650945093507640654093b894b793b790b7b3879087a2859075a265a1658273527397536072703287b1987132507640654071406140b13093b885b793b7b38797b59165736480b3b5738573527381736072703287b19871325076406540634071406140b130b38797b591657364527381736072703287b1325076406540634071406140b530b130a5b9b38752738173703287b132507140b530b1306310b387657471536072703287b15341504187b054703270764071407320
private theorem box26277_7_gram37_checked : box26277_7_gram37.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box26277_7_gram37_run (by decide +kernel)

def box26277_7_gram33 : Tree 12 := .split 8 0xb67280b3b273b340b541b341b140b130 0 7 (106930181292790) box26277_7_gram34 box26277_7_gram37
private theorem box26277_7_gram33_checked : box26277_7_gram33.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box26277_7_gram33_run box26277_7_gram33_left_eq box26277_7_gram33_right_eq box26277_7_gram34_checked box26277_7_gram37_checked

private theorem box26277_7_gram38_run : box26277_7_gram32_right.bind (run row26277Orientation.signs 0 0x0) = box26277_7_gram32_right :=
  run_from_zero row26277Orientation.signs 0 box26277_7_gram32_right

private def box26277_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram32_right 0 0 0 7 (107045449543484) false).map Grid.toRows)
private def box26277_7_gram38_left : Option (Grid 12) := box26277_7_gram38_leftRows.map Grid.ofRows
private theorem box26277_7_gram38_left_eq : splitChild? row26277Orientation.signs box26277_7_gram32_right 0 0 0 7 (107045449543484) false = box26277_7_gram38_left := by decide +kernel

private def box26277_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram32_right 0 0 0 7 (107045449543484) true).map Grid.toRows)
private def box26277_7_gram38_right : Option (Grid 12) := box26277_7_gram38_rightRows.map Grid.ofRows
private theorem box26277_7_gram38_right_eq : splitChild? row26277Orientation.signs box26277_7_gram32_right 0 0 0 7 (107045449543484) true = box26277_7_gram38_right := by decide +kernel

private def box26277_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram38_left.bind (run row26277Orientation.signs 6 0x80b787b3b340b37073407140))).map Grid.toRows)
private def box26277_7_gram39_run0 : Option (Grid 12) := box26277_7_gram39_run0Rows.map Grid.ofRows
private theorem box26277_7_gram39_run0_eq : (box26277_7_gram38_left.bind (run row26277Orientation.signs 6 0x80b787b3b340b37073407140)) = box26277_7_gram39_run0 := by decide +kernel

private theorem box26277_7_gram39_run : box26277_7_gram38_left.bind (run row26277Orientation.signs 6 0x80b787b3b340b37073407140) = box26277_7_gram39_run0 :=
  box26277_7_gram39_run0_eq

private def box26277_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram39_run0 0 0 0 11 (189763928822284) false).map Grid.toRows)
private def box26277_7_gram39_left : Option (Grid 12) := box26277_7_gram39_leftRows.map Grid.ofRows
private theorem box26277_7_gram39_left_eq : splitChild? row26277Orientation.signs box26277_7_gram39_run0 0 0 0 11 (189763928822284) false = box26277_7_gram39_left := by decide +kernel

private def box26277_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_7_gram39_run0 0 0 0 11 (189763928822284) true).map Grid.toRows)
private def box26277_7_gram39_right : Option (Grid 12) := box26277_7_gram39_rightRows.map Grid.ofRows
private theorem box26277_7_gram39_right_eq : splitChild? row26277Orientation.signs box26277_7_gram39_run0 0 0 0 11 (189763928822284) true = box26277_7_gram39_right := by decide +kernel

private def box26277_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram39_left.bind (run row26277Orientation.signs 15 0xb38787b1b340b1408730b13073b880b7b38787b187b0b470b340b140b130))).map Grid.toRows)
private def box26277_7_gram40_run0 : Option (Grid 12) := box26277_7_gram40_run0Rows.map Grid.ofRows
private theorem box26277_7_gram40_run0_eq : (box26277_7_gram39_left.bind (run row26277Orientation.signs 15 0xb38787b1b340b1408730b13073b880b7b38787b187b0b470b340b140b130)) = box26277_7_gram40_run0 := by decide +kernel

private theorem box26277_7_gram40_run : box26277_7_gram39_left.bind (run row26277Orientation.signs 15 0xb38787b1b340b1408730b13073b880b7b38787b187b0b470b340b140b130) = box26277_7_gram40_run0 :=
  box26277_7_gram40_run0_eq

def box26277_7_gram40 : Tree 12 := .close 15 0xb38787b1b340b1408730b13073b880b7b38787b187b0b470b340b140b130
private theorem box26277_7_gram40_checked : box26277_7_gram40.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box26277_7_gram40_run (by decide +kernel)

private def box26277_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram39_right.bind (run row26277Orientation.signs 14 0x73b8873282b182b03270b140b13073b882b780b787b3b470b270b340))).map Grid.toRows)
private def box26277_7_gram41_run0 : Option (Grid 12) := box26277_7_gram41_run0Rows.map Grid.ofRows
private theorem box26277_7_gram41_run0_eq : (box26277_7_gram39_right.bind (run row26277Orientation.signs 14 0x73b8873282b182b03270b140b13073b882b780b787b3b470b270b340)) = box26277_7_gram41_run0 := by decide +kernel

private theorem box26277_7_gram41_run : box26277_7_gram39_right.bind (run row26277Orientation.signs 14 0x73b8873282b182b03270b140b13073b882b780b787b3b470b270b340) = box26277_7_gram41_run0 :=
  box26277_7_gram41_run0_eq

def box26277_7_gram41 : Tree 12 := .close 14 0x73b8873282b182b03270b140b13073b882b780b787b3b470b270b340
private theorem box26277_7_gram41_checked : box26277_7_gram41.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box26277_7_gram41_run (by decide +kernel)

def box26277_7_gram39 : Tree 12 := .split 6 0x80b787b3b340b37073407140 0 11 (189763928822284) box26277_7_gram40 box26277_7_gram41
private theorem box26277_7_gram39_checked : box26277_7_gram39.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box26277_7_gram39_run box26277_7_gram39_left_eq box26277_7_gram39_right_eq box26277_7_gram40_checked box26277_7_gram41_checked

private def box26277_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram38_right.bind (run row26277Orientation.signs 32 0xa0955093a5639053a392a09290525390935093b893b792b790b7b3879075a26597b3527397539253703287b198719251b230b130213093b891b893b7b38787b198713250a5b997b591657364b57352738173b53287b1654063406140b130b387b287736482738173607287b13250764063407140b230b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b387736452736072703287b132507640634071407364527360728732703282b18261b2703250764061402130a3b852732173703286b13250b640b3406340b1407140b130b32063107153b6726072534150415470b27076407320))).map Grid.toRows)
private def box26277_7_gram42_run0 : Option (Grid 12) := box26277_7_gram42_run0Rows.map Grid.ofRows
private theorem box26277_7_gram42_run0_eq : (box26277_7_gram38_right.bind (run row26277Orientation.signs 32 0xa0955093a5639053a392a09290525390935093b893b792b790b7b3879075a26597b3527397539253703287b198719251b230b130213093b891b893b7b38787b198713250a5b997b591657364b57352738173b53287b1654063406140b130b387b287736482738173607287b13250764063407140b230b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b387736452736072703287b132507640634071407364527360728732703282b18261b2703250764061402130a3b852732173703286b13250b640b3406340b1407140b130b32063107153b6726072534150415470b27076407320)) = box26277_7_gram42_run0 := by decide +kernel

private def box26277_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram42_run0.bind (run row26277Orientation.signs 32 0xa0955093a5639053a392a09290525390935093b893b792b790b7b3879075a26597b3527397539253703287b198719251b230b130213093b891b893b7b38787b198713250a5b997b591657364b57352738173b53287b1654063406140b130b387b287736482738173607287b13250764063407140b230b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b387736452736072703287b13250764063407140736452736072))).map Grid.toRows)
private def box26277_7_gram42_run32 : Option (Grid 12) := box26277_7_gram42_run32Rows.map Grid.ofRows
private theorem box26277_7_gram42_run32_eq : (box26277_7_gram42_run0.bind (run row26277Orientation.signs 32 0xa0955093a5639053a392a09290525390935093b893b792b790b7b3879075a26597b3527397539253703287b198719251b230b130213093b891b893b7b38787b198713250a5b997b591657364b57352738173b53287b1654063406140b130b387b287736482738173607287b13250764063407140b230b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b387736452736072703287b13250764063407140736452736072)) = box26277_7_gram42_run32 := by decide +kernel

private def box26277_7_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram42_run32.bind (run row26277Orientation.signs 32 0xa0955093a5639053a392a09290525390935093b893b792b790b7b3879075a26597b3527397539253703287b198719251b230b130213093b891b893b7b38787b198713250a5b997b591657364b57352738173b53287b1654063406140b130b387b287736482738173607287b13250764063407140b230b130b3877364527381736072703287b13250764063407140b130b3877364527381736072))).map Grid.toRows)
private def box26277_7_gram42_run64 : Option (Grid 12) := box26277_7_gram42_run64Rows.map Grid.ofRows
private theorem box26277_7_gram42_run64_eq : (box26277_7_gram42_run32.bind (run row26277Orientation.signs 32 0xa0955093a5639053a392a09290525390935093b893b792b790b7b3879075a26597b3527397539253703287b198719251b230b130213093b891b893b7b38787b198713250a5b997b591657364b57352738173b53287b1654063406140b130b387b287736482738173607287b13250764063407140b230b130b3877364527381736072703287b13250764063407140b130b3877364527381736072)) = box26277_7_gram42_run64 := by decide +kernel

private def box26277_7_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram42_run64.bind (run row26277Orientation.signs 32 0xa0955093a5639053a392a09290525390935093b893b792b790b7b3879075a26597b3527397539253703287b198719251b230b130213093b891b893b7b38787b198713250a5b997b591657364b57352738173b53287b165406340))).map Grid.toRows)
private def box26277_7_gram42_run96 : Option (Grid 12) := box26277_7_gram42_run96Rows.map Grid.ofRows
private theorem box26277_7_gram42_run96_eq : (box26277_7_gram42_run64.bind (run row26277Orientation.signs 32 0xa0955093a5639053a392a09290525390935093b893b792b790b7b3879075a26597b3527397539253703287b198719251b230b130213093b891b893b7b38787b198713250a5b997b591657364b57352738173b53287b165406340)) = box26277_7_gram42_run96 := by decide +kernel

private def box26277_7_gram42_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_7_gram42_run96.bind (run row26277Orientation.signs 13 0xa0955093a5639053a392a09290525390935093b893b792b790b7))).map Grid.toRows)
private def box26277_7_gram42_run128 : Option (Grid 12) := box26277_7_gram42_run128Rows.map Grid.ofRows
private theorem box26277_7_gram42_run128_eq : (box26277_7_gram42_run96.bind (run row26277Orientation.signs 13 0xa0955093a5639053a392a09290525390935093b893b792b790b7)) = box26277_7_gram42_run128 := by decide +kernel

private theorem box26277_7_gram42_run : box26277_7_gram38_right.bind (run row26277Orientation.signs 141 0xa0955093a5639053a392a09290525390935093b893b792b790b7b3879075a26597b3527397539253703287b198719251b230b130213093b891b893b7b38787b198713250a5b997b591657364b57352738173b53287b1654063406140b130b387b287736482738173607287b13250764063407140b230b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b387736452736072703287b132507640634071407364527360728732703282b18261b2703250764061402130a3b852732173703286b13250b640b3406340b1407140b130b32063107153b6726072534150415470b27076407320) = box26277_7_gram42_run128 :=
  run_from_eq row26277Orientation.signs 32 109 0xa0955093a5639053a392a09290525390935093b893b792b790b7b3879075a26597b3527397539253703287b198719251b230b130213093b891b893b7b38787b198713250a5b997b591657364b57352738173b53287b1654063406140b130b387b287736482738173607287b13250764063407140b230b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b387736452736072703287b132507640634071407364527360728732703282b18261b2703250764061402130a3b852732173703286b13250b640b3406340b1407140b130b32063107153b6726072534150415470b27076407320 box26277_7_gram42_run0_eq (run_from_eq row26277Orientation.signs 32 77 0xa0955093a5639053a392a09290525390935093b893b792b790b7b3879075a26597b3527397539253703287b198719251b230b130213093b891b893b7b38787b198713250a5b997b591657364b57352738173b53287b1654063406140b130b387b287736482738173607287b13250764063407140b230b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b387736452736072703287b13250764063407140736452736072 box26277_7_gram42_run32_eq (run_from_eq row26277Orientation.signs 32 45 0xa0955093a5639053a392a09290525390935093b893b792b790b7b3879075a26597b3527397539253703287b198719251b230b130213093b891b893b7b38787b198713250a5b997b591657364b57352738173b53287b1654063406140b130b387b287736482738173607287b13250764063407140b230b130b3877364527381736072703287b13250764063407140b130b3877364527381736072 box26277_7_gram42_run64_eq (run_from_eq row26277Orientation.signs 32 13 0xa0955093a5639053a392a09290525390935093b893b792b790b7b3879075a26597b3527397539253703287b198719251b230b130213093b891b893b7b38787b198713250a5b997b591657364b57352738173b53287b165406340 box26277_7_gram42_run96_eq (box26277_7_gram42_run128_eq))))

def box26277_7_gram42 : Tree 12 := .close 141 0xa0955093a5639053a392a09290525390935093b893b792b790b7b3879075a26597b3527397539253703287b198719251b230b130213093b891b893b7b38787b198713250a5b997b591657364b57352738173b53287b1654063406140b130b387b287736482738173607287b13250764063407140b230b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b3877364527381736072703287b13250764063407140b130b387736452736072703287b132507640634071407364527360728732703282b18261b2703250764061402130a3b852732173703286b13250b640b3406340b1407140b130b32063107153b6726072534150415470b27076407320
private theorem box26277_7_gram42_checked : box26277_7_gram42.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box26277_7_gram42_run (by decide +kernel)

def box26277_7_gram38 : Tree 12 := .split 0 0x0 0 7 (107045449543484) box26277_7_gram39 box26277_7_gram42
private theorem box26277_7_gram38_checked : box26277_7_gram38.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box26277_7_gram38_run box26277_7_gram38_left_eq box26277_7_gram38_right_eq box26277_7_gram39_checked box26277_7_gram42_checked

def box26277_7_gram32 : Tree 12 := .split 2 0x54707640 0 11 (172784487250592) box26277_7_gram33 box26277_7_gram38
private theorem box26277_7_gram32_checked : box26277_7_gram32.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box26277_7_gram32_run box26277_7_gram32_left_eq box26277_7_gram32_right_eq box26277_7_gram33_checked box26277_7_gram38_checked

def box26277_7_gram22 : Tree 12 := .split 0 0x0 0 7 (79629503082678) box26277_7_gram23 box26277_7_gram32
theorem box26277_7_gram22_checked : box26277_7_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box26277_7_gram22_run box26277_7_gram22_left_eq box26277_7_gram22_right_eq box26277_7_gram23_checked box26277_7_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
