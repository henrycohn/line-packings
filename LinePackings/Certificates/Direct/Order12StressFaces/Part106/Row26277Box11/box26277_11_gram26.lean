module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box11.Bounds

/-! # Gram checks for row 26277 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26277_11_gram26_run : box26277_11_gram6_right.bind (run row26277Orientation.signs 0 0x0) = box26277_11_gram6_right :=
  run_from_zero row26277Orientation.signs 0 box26277_11_gram6_right

private def box26277_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram6_right 0 0 0 7 (80795210297794) false).map Grid.toRows)
private def box26277_11_gram26_left : Option (Grid 12) := box26277_11_gram26_leftRows.map Grid.ofRows
private theorem box26277_11_gram26_left_eq : splitChild? row26277Orientation.signs box26277_11_gram6_right 0 0 0 7 (80795210297794) false = box26277_11_gram26_left := by decide +kernel

private def box26277_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram6_right 0 0 0 7 (80795210297794) true).map Grid.toRows)
private def box26277_11_gram26_right : Option (Grid 12) := box26277_11_gram26_rightRows.map Grid.ofRows
private theorem box26277_11_gram26_right_eq : splitChild? row26277Orientation.signs box26277_11_gram6_right 0 0 0 7 (80795210297794) true = box26277_11_gram26_right := by decide +kernel

private theorem box26277_11_gram27_run : box26277_11_gram26_left.bind (run row26277Orientation.signs 0 0x0) = box26277_11_gram26_left :=
  run_from_zero row26277Orientation.signs 0 box26277_11_gram26_left

private def box26277_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram26_left 0 0 0 11 (175547505206665) false).map Grid.toRows)
private def box26277_11_gram27_left : Option (Grid 12) := box26277_11_gram27_leftRows.map Grid.ofRows
private theorem box26277_11_gram27_left_eq : splitChild? row26277Orientation.signs box26277_11_gram26_left 0 0 0 11 (175547505206665) false = box26277_11_gram27_left := by decide +kernel

private def box26277_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram26_left 0 0 0 11 (175547505206665) true).map Grid.toRows)
private def box26277_11_gram27_right : Option (Grid 12) := box26277_11_gram27_rightRows.map Grid.ofRows
private theorem box26277_11_gram27_right_eq : splitChild? row26277Orientation.signs box26277_11_gram26_left 0 0 0 11 (175547505206665) true = box26277_11_gram27_right := by decide +kernel

private def box26277_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram27_left.bind (run row26277Orientation.signs 5 0x80b787b380b3b340b370))).map Grid.toRows)
private def box26277_11_gram28_run0 : Option (Grid 12) := box26277_11_gram28_run0Rows.map Grid.ofRows
private theorem box26277_11_gram28_run0_eq : (box26277_11_gram27_left.bind (run row26277Orientation.signs 5 0x80b787b380b3b340b370)) = box26277_11_gram28_run0 := by decide +kernel

private theorem box26277_11_gram28_run : box26277_11_gram27_left.bind (run row26277Orientation.signs 5 0x80b787b380b3b340b370) = box26277_11_gram28_run0 :=
  box26277_11_gram28_run0_eq

private def box26277_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram28_run0 0 0 0 7 (53145590351446) false).map Grid.toRows)
private def box26277_11_gram28_left : Option (Grid 12) := box26277_11_gram28_leftRows.map Grid.ofRows
private theorem box26277_11_gram28_left_eq : splitChild? row26277Orientation.signs box26277_11_gram28_run0 0 0 0 7 (53145590351446) false = box26277_11_gram28_left := by decide +kernel

private def box26277_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram28_run0 0 0 0 7 (53145590351446) true).map Grid.toRows)
private def box26277_11_gram28_right : Option (Grid 12) := box26277_11_gram28_rightRows.map Grid.ofRows
private theorem box26277_11_gram28_right_eq : splitChild? row26277Orientation.signs box26277_11_gram28_run0 0 0 0 7 (53145590351446) true = box26277_11_gram28_right := by decide +kernel

private def box26277_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram28_left.bind (run row26277Orientation.signs 30 0x80b78073704387b0873073b880b7873073b880b787b0873073b880b787b0873080b787b080b787b080b787b073b880b780b387b0b34080b787b0b470))).map Grid.toRows)
private def box26277_11_gram29_run0 : Option (Grid 12) := box26277_11_gram29_run0Rows.map Grid.ofRows
private theorem box26277_11_gram29_run0_eq : (box26277_11_gram28_left.bind (run row26277Orientation.signs 30 0x80b78073704387b0873073b880b7873073b880b787b0873073b880b787b0873080b787b080b787b080b787b073b880b780b387b0b34080b787b0b470)) = box26277_11_gram29_run0 := by decide +kernel

private theorem box26277_11_gram29_run : box26277_11_gram28_left.bind (run row26277Orientation.signs 30 0x80b78073704387b0873073b880b7873073b880b787b0873073b880b787b0873080b787b080b787b080b787b073b880b780b387b0b34080b787b0b470) = box26277_11_gram29_run0 :=
  box26277_11_gram29_run0_eq

def box26277_11_gram29 : Tree 12 := .close 30 0x80b78073704387b0873073b880b7873073b880b787b0873073b880b787b0873080b787b080b787b080b787b073b880b780b387b0b34080b787b0b470
private theorem box26277_11_gram29_checked : box26277_11_gram29.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box26277_11_gram29_run (by decide +kernel)

private def box26277_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram28_right.bind (run row26277Orientation.signs 7 0x80b780b387b0b340b47071407130))).map Grid.toRows)
private def box26277_11_gram30_run0 : Option (Grid 12) := box26277_11_gram30_run0Rows.map Grid.ofRows
private theorem box26277_11_gram30_run0_eq : (box26277_11_gram28_right.bind (run row26277Orientation.signs 7 0x80b780b387b0b340b47071407130)) = box26277_11_gram30_run0 := by decide +kernel

private theorem box26277_11_gram30_run : box26277_11_gram28_right.bind (run row26277Orientation.signs 7 0x80b780b387b0b340b47071407130) = box26277_11_gram30_run0 :=
  box26277_11_gram30_run0_eq

private def box26277_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram30_run0 0 0 0 11 (159210700799144) false).map Grid.toRows)
private def box26277_11_gram30_left : Option (Grid 12) := box26277_11_gram30_leftRows.map Grid.ofRows
private theorem box26277_11_gram30_left_eq : splitChild? row26277Orientation.signs box26277_11_gram30_run0 0 0 0 11 (159210700799144) false = box26277_11_gram30_left := by decide +kernel

private def box26277_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram30_run0 0 0 0 11 (159210700799144) true).map Grid.toRows)
private def box26277_11_gram30_right : Option (Grid 12) := box26277_11_gram30_rightRows.map Grid.ofRows
private theorem box26277_11_gram30_right_eq : splitChild? row26277Orientation.signs box26277_11_gram30_run0 0 0 0 11 (159210700799144) true = box26277_11_gram30_right := by decide +kernel

private def box26277_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram30_left.bind (run row26277Orientation.signs 12 0x80b7804384b0873073b880b787b187b0b470b340b140b130))).map Grid.toRows)
private def box26277_11_gram31_run0 : Option (Grid 12) := box26277_11_gram31_run0Rows.map Grid.ofRows
private theorem box26277_11_gram31_run0_eq : (box26277_11_gram30_left.bind (run row26277Orientation.signs 12 0x80b7804384b0873073b880b787b187b0b470b340b140b130)) = box26277_11_gram31_run0 := by decide +kernel

private theorem box26277_11_gram31_run : box26277_11_gram30_left.bind (run row26277Orientation.signs 12 0x80b7804384b0873073b880b787b187b0b470b340b140b130) = box26277_11_gram31_run0 :=
  box26277_11_gram31_run0_eq

def box26277_11_gram31 : Tree 12 := .close 12 0x80b7804384b0873073b880b787b187b0b470b340b140b130
private theorem box26277_11_gram31_checked : box26277_11_gram31.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box26277_11_gram31_run (by decide +kernel)

private def box26277_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram30_right.bind (run row26277Orientation.signs 17 0xb287827387b03270873073b882b780b7804387b184b187b0b470b270b340b140b130))).map Grid.toRows)
private def box26277_11_gram32_run0 : Option (Grid 12) := box26277_11_gram32_run0Rows.map Grid.ofRows
private theorem box26277_11_gram32_run0_eq : (box26277_11_gram30_right.bind (run row26277Orientation.signs 17 0xb287827387b03270873073b882b780b7804387b184b187b0b470b270b340b140b130)) = box26277_11_gram32_run0 := by decide +kernel

private theorem box26277_11_gram32_run : box26277_11_gram30_right.bind (run row26277Orientation.signs 17 0xb287827387b03270873073b882b780b7804387b184b187b0b470b270b340b140b130) = box26277_11_gram32_run0 :=
  box26277_11_gram32_run0_eq

def box26277_11_gram32 : Tree 12 := .close 17 0xb287827387b03270873073b882b780b7804387b184b187b0b470b270b340b140b130
private theorem box26277_11_gram32_checked : box26277_11_gram32.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box26277_11_gram32_run (by decide +kernel)

def box26277_11_gram30 : Tree 12 := .split 7 0x80b780b387b0b340b47071407130 0 11 (159210700799144) box26277_11_gram31 box26277_11_gram32
private theorem box26277_11_gram30_checked : box26277_11_gram30.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box26277_11_gram30_run box26277_11_gram30_left_eq box26277_11_gram30_right_eq box26277_11_gram31_checked box26277_11_gram32_checked

def box26277_11_gram28 : Tree 12 := .split 5 0x80b787b380b3b340b370 0 7 (53145590351446) box26277_11_gram29 box26277_11_gram30
private theorem box26277_11_gram28_checked : box26277_11_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box26277_11_gram28_run box26277_11_gram28_left_eq box26277_11_gram28_right_eq box26277_11_gram29_checked box26277_11_gram30_checked

private theorem box26277_11_gram33_run : box26277_11_gram27_right.bind (run row26277Orientation.signs 0 0x0) = box26277_11_gram27_right :=
  run_from_zero row26277Orientation.signs 0 box26277_11_gram27_right

private def box26277_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram27_right 0 0 0 7 (53145590351446) false).map Grid.toRows)
private def box26277_11_gram33_left : Option (Grid 12) := box26277_11_gram33_leftRows.map Grid.ofRows
private theorem box26277_11_gram33_left_eq : splitChild? row26277Orientation.signs box26277_11_gram27_right 0 0 0 7 (53145590351446) false = box26277_11_gram33_left := by decide +kernel

private def box26277_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram27_right 0 0 0 7 (53145590351446) true).map Grid.toRows)
private def box26277_11_gram33_right : Option (Grid 12) := box26277_11_gram33_rightRows.map Grid.ofRows
private theorem box26277_11_gram33_right_eq : splitChild? row26277Orientation.signs box26277_11_gram27_right 0 0 0 7 (53145590351446) true = box26277_11_gram33_right := by decide +kernel

private def box26277_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram33_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130))).map Grid.toRows)
private def box26277_11_gram34_run0 : Option (Grid 12) := box26277_11_gram34_run0Rows.map Grid.ofRows
private theorem box26277_11_gram34_run0_eq : (box26277_11_gram33_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130)) = box26277_11_gram34_run0 := by decide +kernel

private theorem box26277_11_gram34_run : box26277_11_gram33_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130) = box26277_11_gram34_run0 :=
  box26277_11_gram34_run0_eq

def box26277_11_gram34 : Tree 12 := .close 14 0x70b880b7807387b282b1b140b13082b7b072b2702170734071407130
private theorem box26277_11_gram34_checked : box26277_11_gram34.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box26277_11_gram34_run (by decide +kernel)

private def box26277_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram33_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130))).map Grid.toRows)
private def box26277_11_gram35_run0 : Option (Grid 12) := box26277_11_gram35_run0Rows.map Grid.ofRows
private theorem box26277_11_gram35_run0_eq : (box26277_11_gram33_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130)) = box26277_11_gram35_run0 := by decide +kernel

private theorem box26277_11_gram35_run : box26277_11_gram33_right.bind (run row26277Orientation.signs 6 0x80b7b3702170734071407130) = box26277_11_gram35_run0 :=
  box26277_11_gram35_run0_eq

private def box26277_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram35_run0 0 0 0 11 (191884309614186) false).map Grid.toRows)
private def box26277_11_gram35_left : Option (Grid 12) := box26277_11_gram35_leftRows.map Grid.ofRows
private theorem box26277_11_gram35_left_eq : splitChild? row26277Orientation.signs box26277_11_gram35_run0 0 0 0 11 (191884309614186) false = box26277_11_gram35_left := by decide +kernel

private def box26277_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram35_run0 0 0 0 11 (191884309614186) true).map Grid.toRows)
private def box26277_11_gram35_right : Option (Grid 12) := box26277_11_gram35_rightRows.map Grid.ofRows
private theorem box26277_11_gram35_right_eq : splitChild? row26277Orientation.signs box26277_11_gram35_run0 0 0 0 11 (191884309614186) true = box26277_11_gram35_right := by decide +kernel

private def box26277_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram35_left.bind (run row26277Orientation.signs 11 0x30b880b787b0b340873073b880b787b380b3b470b340))).map Grid.toRows)
private def box26277_11_gram36_run0 : Option (Grid 12) := box26277_11_gram36_run0Rows.map Grid.ofRows
private theorem box26277_11_gram36_run0_eq : (box26277_11_gram35_left.bind (run row26277Orientation.signs 11 0x30b880b787b0b340873073b880b787b380b3b470b340)) = box26277_11_gram36_run0 := by decide +kernel

private theorem box26277_11_gram36_run : box26277_11_gram35_left.bind (run row26277Orientation.signs 11 0x30b880b787b0b340873073b880b787b380b3b470b340) = box26277_11_gram36_run0 :=
  box26277_11_gram36_run0_eq

def box26277_11_gram36 : Tree 12 := .close 11 0x30b880b787b0b340873073b880b787b380b3b470b340
private theorem box26277_11_gram36_checked : box26277_11_gram36.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box26277_11_gram36_run (by decide +kernel)

private def box26277_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram35_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340))).map Grid.toRows)
private def box26277_11_gram37_run0 : Option (Grid 12) := box26277_11_gram37_run0Rows.map Grid.ofRows
private theorem box26277_11_gram37_run0_eq : (box26277_11_gram35_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340)) = box26277_11_gram37_run0 := by decide +kernel

private theorem box26277_11_gram37_run : box26277_11_gram35_right.bind (run row26277Orientation.signs 10 0x82b782b18730b13073b880b787b382b0b270b340) = box26277_11_gram37_run0 :=
  box26277_11_gram37_run0_eq

def box26277_11_gram37 : Tree 12 := .close 10 0x82b782b18730b13073b880b787b382b0b270b340
private theorem box26277_11_gram37_checked : box26277_11_gram37.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box26277_11_gram37_run (by decide +kernel)

def box26277_11_gram35 : Tree 12 := .split 6 0x80b7b3702170734071407130 0 11 (191884309614186) box26277_11_gram36 box26277_11_gram37
private theorem box26277_11_gram35_checked : box26277_11_gram35.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box26277_11_gram35_run box26277_11_gram35_left_eq box26277_11_gram35_right_eq box26277_11_gram36_checked box26277_11_gram37_checked

def box26277_11_gram33 : Tree 12 := .split 0 0x0 0 7 (53145590351446) box26277_11_gram34 box26277_11_gram35
private theorem box26277_11_gram33_checked : box26277_11_gram33.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box26277_11_gram33_run box26277_11_gram33_left_eq box26277_11_gram33_right_eq box26277_11_gram34_checked box26277_11_gram35_checked

def box26277_11_gram27 : Tree 12 := .split 0 0x0 0 11 (175547505206665) box26277_11_gram28 box26277_11_gram33
private theorem box26277_11_gram27_checked : box26277_11_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box26277_11_gram27_run box26277_11_gram27_left_eq box26277_11_gram27_right_eq box26277_11_gram28_checked box26277_11_gram33_checked

private def box26277_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram26_right.bind (run row26277Orientation.signs 4 0x7032547032707640))).map Grid.toRows)
private def box26277_11_gram38_run0 : Option (Grid 12) := box26277_11_gram38_run0Rows.map Grid.ofRows
private theorem box26277_11_gram38_run0_eq : (box26277_11_gram26_right.bind (run row26277Orientation.signs 4 0x7032547032707640)) = box26277_11_gram38_run0 := by decide +kernel

private theorem box26277_11_gram38_run : box26277_11_gram26_right.bind (run row26277Orientation.signs 4 0x7032547032707640) = box26277_11_gram38_run0 :=
  box26277_11_gram38_run0_eq

private def box26277_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram38_run0 0 0 0 11 (175547505206665) false).map Grid.toRows)
private def box26277_11_gram38_left : Option (Grid 12) := box26277_11_gram38_leftRows.map Grid.ofRows
private theorem box26277_11_gram38_left_eq : splitChild? row26277Orientation.signs box26277_11_gram38_run0 0 0 0 11 (175547505206665) false = box26277_11_gram38_left := by decide +kernel

private def box26277_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram38_run0 0 0 0 11 (175547505206665) true).map Grid.toRows)
private def box26277_11_gram38_right : Option (Grid 12) := box26277_11_gram38_rightRows.map Grid.ofRows
private theorem box26277_11_gram38_right_eq : splitChild? row26277Orientation.signs box26277_11_gram38_run0 0 0 0 11 (175547505206665) true = box26277_11_gram38_right := by decide +kernel

private def box26277_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram38_left.bind (run row26277Orientation.signs 9 0x8073b67280b3b273b340b541b341b140b130))).map Grid.toRows)
private def box26277_11_gram39_run0 : Option (Grid 12) := box26277_11_gram39_run0Rows.map Grid.ofRows
private theorem box26277_11_gram39_run0_eq : (box26277_11_gram38_left.bind (run row26277Orientation.signs 9 0x8073b67280b3b273b340b541b341b140b130)) = box26277_11_gram39_run0 := by decide +kernel

private theorem box26277_11_gram39_run : box26277_11_gram38_left.bind (run row26277Orientation.signs 9 0x8073b67280b3b273b340b541b341b140b130) = box26277_11_gram39_run0 :=
  box26277_11_gram39_run0_eq

private def box26277_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram39_run0 0 0 0 7 (106843632215275) false).map Grid.toRows)
private def box26277_11_gram39_left : Option (Grid 12) := box26277_11_gram39_leftRows.map Grid.ofRows
private theorem box26277_11_gram39_left_eq : splitChild? row26277Orientation.signs box26277_11_gram39_run0 0 0 0 7 (106843632215275) false = box26277_11_gram39_left := by decide +kernel

private def box26277_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram39_run0 0 0 0 7 (106843632215275) true).map Grid.toRows)
private def box26277_11_gram39_right : Option (Grid 12) := box26277_11_gram39_rightRows.map Grid.ofRows
private theorem box26277_11_gram39_right_eq : splitChild? row26277Orientation.signs box26277_11_gram39_run0 0 0 0 7 (106843632215275) true = box26277_11_gram39_right := by decide +kernel

private def box26277_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram39_left.bind (run row26277Orientation.signs 15 0xb38787b1b130b38787b1b130b38787b1b130b38787b1b17587b073407140))).map Grid.toRows)
private def box26277_11_gram40_run0 : Option (Grid 12) := box26277_11_gram40_run0Rows.map Grid.ofRows
private theorem box26277_11_gram40_run0_eq : (box26277_11_gram39_left.bind (run row26277Orientation.signs 15 0xb38787b1b130b38787b1b130b38787b1b130b38787b1b17587b073407140)) = box26277_11_gram40_run0 := by decide +kernel

private theorem box26277_11_gram40_run : box26277_11_gram39_left.bind (run row26277Orientation.signs 15 0xb38787b1b130b38787b1b130b38787b1b130b38787b1b17587b073407140) = box26277_11_gram40_run0 :=
  box26277_11_gram40_run0_eq

private def box26277_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram40_run0 0 0 0 11 (159210700799144) false).map Grid.toRows)
private def box26277_11_gram40_left : Option (Grid 12) := box26277_11_gram40_leftRows.map Grid.ofRows
private theorem box26277_11_gram40_left_eq : splitChild? row26277Orientation.signs box26277_11_gram40_run0 0 0 0 11 (159210700799144) false = box26277_11_gram40_left := by decide +kernel

private def box26277_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram40_run0 0 0 0 11 (159210700799144) true).map Grid.toRows)
private def box26277_11_gram40_right : Option (Grid 12) := box26277_11_gram40_rightRows.map Grid.ofRows
private theorem box26277_11_gram40_right_eq : splitChild? row26277Orientation.signs box26277_11_gram40_run0 0 0 0 11 (159210700799144) true = box26277_11_gram40_right := by decide +kernel

private def box26277_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram40_left.bind (run row26277Orientation.signs 32 0x9740943093b894b790b7947597539053534150419850935093b854b793b790b79087907597b398739753804387b15341504184b0b430b13093b885b754b793b780b7b38797b5b5738573814387b184b09870b4308430b13080b7b38797b5907590b4b5738143804387b184b0b4308430b13094b780b7b38797b5b5738143804387b184b08430b13080b7b3878143804387b184b08430b13080b7b38781438043b54187b084b0843080b780b387b1b130b387817387b1b340b130))).map Grid.toRows)
private def box26277_11_gram41_run0 : Option (Grid 12) := box26277_11_gram41_run0Rows.map Grid.ofRows
private theorem box26277_11_gram41_run0_eq : (box26277_11_gram40_left.bind (run row26277Orientation.signs 32 0x9740943093b894b790b7947597539053534150419850935093b854b793b790b79087907597b398739753804387b15341504184b0b430b13093b885b754b793b780b7b38797b5b5738573814387b184b09870b4308430b13080b7b38797b5907590b4b5738143804387b184b0b4308430b13094b780b7b38797b5b5738143804387b184b08430b13080b7b3878143804387b184b08430b13080b7b38781438043b54187b084b0843080b780b387b1b130b387817387b1b340b130)) = box26277_11_gram41_run0 := by decide +kernel

private def box26277_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram41_run0.bind (run row26277Orientation.signs 32 0x9740943093b894b790b7947597539053534150419850935093b854b793b790b79087907597b398739753804387b15341504184b0b430b13093b885b754b793b780b7b38797b5b5738573814387b184b09870b4308430b13080b7b38797b5907590b4b5738143804387b184b0b4308430b13094b780b7b38797b5))).map Grid.toRows)
private def box26277_11_gram41_run32 : Option (Grid 12) := box26277_11_gram41_run32Rows.map Grid.ofRows
private theorem box26277_11_gram41_run32_eq : (box26277_11_gram41_run0.bind (run row26277Orientation.signs 32 0x9740943093b894b790b7947597539053534150419850935093b854b793b790b79087907597b398739753804387b15341504184b0b430b13093b885b754b793b780b7b38797b5b5738573814387b184b09870b4308430b13080b7b38797b5907590b4b5738143804387b184b0b4308430b13094b780b7b38797b5)) = box26277_11_gram41_run32 := by decide +kernel

private def box26277_11_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram41_run32.bind (run row26277Orientation.signs 29 0x9740943093b894b790b7947597539053534150419850935093b854b793b790b79087907597b398739753804387b15341504184b0b430b13093b8))).map Grid.toRows)
private def box26277_11_gram41_run64 : Option (Grid 12) := box26277_11_gram41_run64Rows.map Grid.ofRows
private theorem box26277_11_gram41_run64_eq : (box26277_11_gram41_run32.bind (run row26277Orientation.signs 29 0x9740943093b894b790b7947597539053534150419850935093b854b793b790b79087907597b398739753804387b15341504184b0b430b13093b8)) = box26277_11_gram41_run64 := by decide +kernel

private theorem box26277_11_gram41_run : box26277_11_gram40_left.bind (run row26277Orientation.signs 93 0x9740943093b894b790b7947597539053534150419850935093b854b793b790b79087907597b398739753804387b15341504184b0b430b13093b885b754b793b780b7b38797b5b5738573814387b184b09870b4308430b13080b7b38797b5907590b4b5738143804387b184b0b4308430b13094b780b7b38797b5b5738143804387b184b08430b13080b7b3878143804387b184b08430b13080b7b38781438043b54187b084b0843080b780b387b1b130b387817387b1b340b130) = box26277_11_gram41_run64 :=
  run_from_eq row26277Orientation.signs 32 61 0x9740943093b894b790b7947597539053534150419850935093b854b793b790b79087907597b398739753804387b15341504184b0b430b13093b885b754b793b780b7b38797b5b5738573814387b184b09870b4308430b13080b7b38797b5907590b4b5738143804387b184b0b4308430b13094b780b7b38797b5b5738143804387b184b08430b13080b7b3878143804387b184b08430b13080b7b38781438043b54187b084b0843080b780b387b1b130b387817387b1b340b130 box26277_11_gram41_run0_eq (run_from_eq row26277Orientation.signs 32 29 0x9740943093b894b790b7947597539053534150419850935093b854b793b790b79087907597b398739753804387b15341504184b0b430b13093b885b754b793b780b7b38797b5b5738573814387b184b09870b4308430b13080b7b38797b5907590b4b5738143804387b184b0b4308430b13094b780b7b38797b5 box26277_11_gram41_run32_eq (box26277_11_gram41_run64_eq))

def box26277_11_gram41 : Tree 12 := .close 93 0x9740943093b894b790b7947597539053534150419850935093b854b793b790b79087907597b398739753804387b15341504184b0b430b13093b885b754b793b780b7b38797b5b5738573814387b184b09870b4308430b13080b7b38797b5907590b4b5738143804387b184b0b4308430b13094b780b7b38797b5b5738143804387b184b08430b13080b7b3878143804387b184b08430b13080b7b38781438043b54187b084b0843080b780b387b1b130b387817387b1b340b130
private theorem box26277_11_gram41_checked : box26277_11_gram41.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box26277_11_gram41_run (by decide +kernel)

private def box26277_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram40_right.bind (run row26277Orientation.signs 26 0x80b7807387b187408430b130813080b7b387807387b1b13073b8b387814387b084b0b340843073b880b780b387b1b470b340b130))).map Grid.toRows)
private def box26277_11_gram42_run0 : Option (Grid 12) := box26277_11_gram42_run0Rows.map Grid.ofRows
private theorem box26277_11_gram42_run0_eq : (box26277_11_gram40_right.bind (run row26277Orientation.signs 26 0x80b7807387b187408430b130813080b7b387807387b1b13073b8b387814387b084b0b340843073b880b780b387b1b470b340b130)) = box26277_11_gram42_run0 := by decide +kernel

private theorem box26277_11_gram42_run : box26277_11_gram40_right.bind (run row26277Orientation.signs 26 0x80b7807387b187408430b130813080b7b387807387b1b13073b8b387814387b084b0b340843073b880b780b387b1b470b340b130) = box26277_11_gram42_run0 :=
  box26277_11_gram42_run0_eq

def box26277_11_gram42 : Tree 12 := .close 26 0x80b7807387b187408430b130813080b7b387807387b1b13073b8b387814387b084b0b340843073b880b780b387b1b470b340b130
private theorem box26277_11_gram42_checked : box26277_11_gram42.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box26277_11_gram42_run (by decide +kernel)

def box26277_11_gram40 : Tree 12 := .split 15 0xb38787b1b130b38787b1b130b38787b1b130b38787b1b17587b073407140 0 11 (159210700799144) box26277_11_gram41 box26277_11_gram42
private theorem box26277_11_gram40_checked : box26277_11_gram40.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box26277_11_gram40_run box26277_11_gram40_left_eq box26277_11_gram40_right_eq box26277_11_gram41_checked box26277_11_gram42_checked

private def box26277_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram39_right.bind (run row26277Orientation.signs 32 0x98a6987597b38573975387538653965085b993b896a8b387907590b498738573975387b186b1b6819371b13093b891739753987193b893b7b38797b59475817387b186b198717140b530b130b38797b587b1b530b130b38781737153703287b191657364817387b13250b6406540634071406140b1306310b38771536072703287b15341504187b054703270764071407320))).map Grid.toRows)
private def box26277_11_gram43_run0 : Option (Grid 12) := box26277_11_gram43_run0Rows.map Grid.ofRows
private theorem box26277_11_gram43_run0_eq : (box26277_11_gram39_right.bind (run row26277Orientation.signs 32 0x98a6987597b38573975387538653965085b993b896a8b387907590b498738573975387b186b1b6819371b13093b891739753987193b893b7b38797b59475817387b186b198717140b530b130b38797b587b1b530b130b38781737153703287b191657364817387b13250b6406540634071406140b1306310b38771536072703287b15341504187b054703270764071407320)) = box26277_11_gram43_run0 := by decide +kernel

private def box26277_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram43_run0.bind (run row26277Orientation.signs 32 0x98a6987597b38573975387538653965085b993b896a8b387907590b498738573975387b186b1b6819371b13093b891739753987193b893b7b38797b59475817387b186b198717140b530b130b38797b587b1))).map Grid.toRows)
private def box26277_11_gram43_run32 : Option (Grid 12) := box26277_11_gram43_run32Rows.map Grid.ofRows
private theorem box26277_11_gram43_run32_eq : (box26277_11_gram43_run0.bind (run row26277Orientation.signs 32 0x98a6987597b38573975387538653965085b993b896a8b387907590b498738573975387b186b1b6819371b13093b891739753987193b893b7b38797b59475817387b186b198717140b530b130b38797b587b1)) = box26277_11_gram43_run32 := by decide +kernel

private def box26277_11_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram43_run32.bind (run row26277Orientation.signs 9 0x98a6987597b38573975387538653965085b9))).map Grid.toRows)
private def box26277_11_gram43_run64 : Option (Grid 12) := box26277_11_gram43_run64Rows.map Grid.ofRows
private theorem box26277_11_gram43_run64_eq : (box26277_11_gram43_run32.bind (run row26277Orientation.signs 9 0x98a6987597b38573975387538653965085b9)) = box26277_11_gram43_run64 := by decide +kernel

private theorem box26277_11_gram43_run : box26277_11_gram39_right.bind (run row26277Orientation.signs 73 0x98a6987597b38573975387538653965085b993b896a8b387907590b498738573975387b186b1b6819371b13093b891739753987193b893b7b38797b59475817387b186b198717140b530b130b38797b587b1b530b130b38781737153703287b191657364817387b13250b6406540634071406140b1306310b38771536072703287b15341504187b054703270764071407320) = box26277_11_gram43_run64 :=
  run_from_eq row26277Orientation.signs 32 41 0x98a6987597b38573975387538653965085b993b896a8b387907590b498738573975387b186b1b6819371b13093b891739753987193b893b7b38797b59475817387b186b198717140b530b130b38797b587b1b530b130b38781737153703287b191657364817387b13250b6406540634071406140b1306310b38771536072703287b15341504187b054703270764071407320 box26277_11_gram43_run0_eq (run_from_eq row26277Orientation.signs 32 9 0x98a6987597b38573975387538653965085b993b896a8b387907590b498738573975387b186b1b6819371b13093b891739753987193b893b7b38797b59475817387b186b198717140b530b130b38797b587b1 box26277_11_gram43_run32_eq (box26277_11_gram43_run64_eq))

def box26277_11_gram43 : Tree 12 := .close 73 0x98a6987597b38573975387538653965085b993b896a8b387907590b498738573975387b186b1b6819371b13093b891739753987193b893b7b38797b59475817387b186b198717140b530b130b38797b587b1b530b130b38781737153703287b191657364817387b13250b6406540634071406140b1306310b38771536072703287b15341504187b054703270764071407320
private theorem box26277_11_gram43_checked : box26277_11_gram43.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box26277_11_gram43_run (by decide +kernel)

def box26277_11_gram39 : Tree 12 := .split 9 0x8073b67280b3b273b340b541b341b140b130 0 7 (106843632215275) box26277_11_gram40 box26277_11_gram43
private theorem box26277_11_gram39_checked : box26277_11_gram39.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box26277_11_gram39_run box26277_11_gram39_left_eq box26277_11_gram39_right_eq box26277_11_gram40_checked box26277_11_gram43_checked

private theorem box26277_11_gram44_run : box26277_11_gram38_right.bind (run row26277Orientation.signs 0 0x0) = box26277_11_gram38_right :=
  run_from_zero row26277Orientation.signs 0 box26277_11_gram38_right

private def box26277_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram38_right 0 0 0 7 (106843632215275) false).map Grid.toRows)
private def box26277_11_gram44_left : Option (Grid 12) := box26277_11_gram44_leftRows.map Grid.ofRows
private theorem box26277_11_gram44_left_eq : splitChild? row26277Orientation.signs box26277_11_gram38_right 0 0 0 7 (106843632215275) false = box26277_11_gram44_left := by decide +kernel

private def box26277_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram38_right 0 0 0 7 (106843632215275) true).map Grid.toRows)
private def box26277_11_gram44_right : Option (Grid 12) := box26277_11_gram44_rightRows.map Grid.ofRows
private theorem box26277_11_gram44_right_eq : splitChild? row26277Orientation.signs box26277_11_gram38_right 0 0 0 7 (106843632215275) true = box26277_11_gram44_right := by decide +kernel

private def box26277_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram44_left.bind (run row26277Orientation.signs 4 0x8073b37073407140))).map Grid.toRows)
private def box26277_11_gram45_run0 : Option (Grid 12) := box26277_11_gram45_run0Rows.map Grid.ofRows
private theorem box26277_11_gram45_run0_eq : (box26277_11_gram44_left.bind (run row26277Orientation.signs 4 0x8073b37073407140)) = box26277_11_gram45_run0 := by decide +kernel

private theorem box26277_11_gram45_run : box26277_11_gram44_left.bind (run row26277Orientation.signs 4 0x8073b37073407140) = box26277_11_gram45_run0 :=
  box26277_11_gram45_run0_eq

private def box26277_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram45_run0 0 0 0 11 (191884309614186) false).map Grid.toRows)
private def box26277_11_gram45_left : Option (Grid 12) := box26277_11_gram45_leftRows.map Grid.ofRows
private theorem box26277_11_gram45_left_eq : splitChild? row26277Orientation.signs box26277_11_gram45_run0 0 0 0 11 (191884309614186) false = box26277_11_gram45_left := by decide +kernel

private def box26277_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram45_run0 0 0 0 11 (191884309614186) true).map Grid.toRows)
private def box26277_11_gram45_right : Option (Grid 12) := box26277_11_gram45_rightRows.map Grid.ofRows
private theorem box26277_11_gram45_right_eq : splitChild? row26277Orientation.signs box26277_11_gram45_run0 0 0 0 11 (191884309614186) true = box26277_11_gram45_right := by decide +kernel

private def box26277_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram45_left.bind (run row26277Orientation.signs 30 0xb28787b382b3b27332b0b370873073b882b780b7b387b287827387b13270b340b1408730b13073b880b7b387807387b187b0b470b270b340b140b130))).map Grid.toRows)
private def box26277_11_gram46_run0 : Option (Grid 12) := box26277_11_gram46_run0Rows.map Grid.ofRows
private theorem box26277_11_gram46_run0_eq : (box26277_11_gram45_left.bind (run row26277Orientation.signs 30 0xb28787b382b3b27332b0b370873073b882b780b7b387b287827387b13270b340b1408730b13073b880b7b387807387b187b0b470b270b340b140b130)) = box26277_11_gram46_run0 := by decide +kernel

private theorem box26277_11_gram46_run : box26277_11_gram45_left.bind (run row26277Orientation.signs 30 0xb28787b382b3b27332b0b370873073b882b780b7b387b287827387b13270b340b1408730b13073b880b7b387807387b187b0b470b270b340b140b130) = box26277_11_gram46_run0 :=
  box26277_11_gram46_run0_eq

def box26277_11_gram46 : Tree 12 := .close 30 0xb28787b382b3b27332b0b370873073b882b780b7b387b287827387b13270b340b1408730b13073b880b7b387807387b187b0b470b270b340b140b130
private theorem box26277_11_gram46_checked : box26277_11_gram46.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box26277_11_gram46_run (by decide +kernel)

private def box26277_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram45_right.bind (run row26277Orientation.signs 21 0x70b880b78073873287b182b1213073b887b382b03270b340b140b13073b882b780b787b3b470b270b340))).map Grid.toRows)
private def box26277_11_gram47_run0 : Option (Grid 12) := box26277_11_gram47_run0Rows.map Grid.ofRows
private theorem box26277_11_gram47_run0_eq : (box26277_11_gram45_right.bind (run row26277Orientation.signs 21 0x70b880b78073873287b182b1213073b887b382b03270b340b140b13073b882b780b787b3b470b270b340)) = box26277_11_gram47_run0 := by decide +kernel

private theorem box26277_11_gram47_run : box26277_11_gram45_right.bind (run row26277Orientation.signs 21 0x70b880b78073873287b182b1213073b887b382b03270b340b140b13073b882b780b787b3b470b270b340) = box26277_11_gram47_run0 :=
  box26277_11_gram47_run0_eq

def box26277_11_gram47 : Tree 12 := .close 21 0x70b880b78073873287b182b1213073b887b382b03270b340b140b13073b882b780b787b3b470b270b340
private theorem box26277_11_gram47_checked : box26277_11_gram47.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box26277_11_gram47_run (by decide +kernel)

def box26277_11_gram45 : Tree 12 := .split 4 0x8073b37073407140 0 11 (191884309614186) box26277_11_gram46 box26277_11_gram47
private theorem box26277_11_gram45_checked : box26277_11_gram45.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box26277_11_gram45_run box26277_11_gram45_left_eq box26277_11_gram45_right_eq box26277_11_gram46_checked box26277_11_gram47_checked

private def box26277_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram44_right.bind (run row26277Orientation.signs 32 0xb38787b1b130b38787b1b130b38787b17140b130b387703287b182b03250714091658764736452738463703286b13250b6406540b3406340b140b130b320631080737153b6726072534150415470b27076407320))).map Grid.toRows)
private def box26277_11_gram48_run0 : Option (Grid 12) := box26277_11_gram48_run0Rows.map Grid.ofRows
private theorem box26277_11_gram48_run0_eq : (box26277_11_gram44_right.bind (run row26277Orientation.signs 32 0xb38787b1b130b38787b1b130b38787b17140b130b387703287b182b03250714091658764736452738463703286b13250b6406540b3406340b140b130b320631080737153b6726072534150415470b27076407320)) = box26277_11_gram48_run0 := by decide +kernel

private def box26277_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram48_run0.bind (run row26277Orientation.signs 10 0xb38787b1b130b38787b1b130b38787b17140b130))).map Grid.toRows)
private def box26277_11_gram48_run32 : Option (Grid 12) := box26277_11_gram48_run32Rows.map Grid.ofRows
private theorem box26277_11_gram48_run32_eq : (box26277_11_gram48_run0.bind (run row26277Orientation.signs 10 0xb38787b1b130b38787b1b130b38787b17140b130)) = box26277_11_gram48_run32 := by decide +kernel

private theorem box26277_11_gram48_run : box26277_11_gram44_right.bind (run row26277Orientation.signs 42 0xb38787b1b130b38787b1b130b38787b17140b130b387703287b182b03250714091658764736452738463703286b13250b6406540b3406340b140b130b320631080737153b6726072534150415470b27076407320) = box26277_11_gram48_run32 :=
  run_from_eq row26277Orientation.signs 32 10 0xb38787b1b130b38787b1b130b38787b17140b130b387703287b182b03250714091658764736452738463703286b13250b6406540b3406340b140b130b320631080737153b6726072534150415470b27076407320 box26277_11_gram48_run0_eq (box26277_11_gram48_run32_eq)

private def box26277_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram48_run32 0 0 0 11 (191884309614186) false).map Grid.toRows)
private def box26277_11_gram48_left : Option (Grid 12) := box26277_11_gram48_leftRows.map Grid.ofRows
private theorem box26277_11_gram48_left_eq : splitChild? row26277Orientation.signs box26277_11_gram48_run32 0 0 0 11 (191884309614186) false = box26277_11_gram48_left := by decide +kernel

private def box26277_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram48_run32 0 0 0 11 (191884309614186) true).map Grid.toRows)
private def box26277_11_gram48_right : Option (Grid 12) := box26277_11_gram48_rightRows.map Grid.ofRows
private theorem box26277_11_gram48_right_eq : splitChild? row26277Orientation.signs box26277_11_gram48_run32 0 0 0 11 (191884309614186) true = box26277_11_gram48_right := by decide +kernel

private def box26277_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram48_left.bind (run row26277Orientation.signs 32 0x953093b893b790b7b387908797859075853297b187b182b19871b13085b782b7b387918797b5b573527381738073715387b1b230b13073b8b38787b1b340b140b530b130))).map Grid.toRows)
private def box26277_11_gram49_run0 : Option (Grid 12) := box26277_11_gram49_run0Rows.map Grid.ofRows
private theorem box26277_11_gram49_run0_eq : (box26277_11_gram48_left.bind (run row26277Orientation.signs 32 0x953093b893b790b7b387908797859075853297b187b182b19871b13085b782b7b387918797b5b573527381738073715387b1b230b13073b8b38787b1b340b140b530b130)) = box26277_11_gram49_run0 := by decide +kernel

private def box26277_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram49_run0.bind (run row26277Orientation.signs 2 0x953093b8))).map Grid.toRows)
private def box26277_11_gram49_run32 : Option (Grid 12) := box26277_11_gram49_run32Rows.map Grid.ofRows
private theorem box26277_11_gram49_run32_eq : (box26277_11_gram49_run0.bind (run row26277Orientation.signs 2 0x953093b8)) = box26277_11_gram49_run32 := by decide +kernel

private theorem box26277_11_gram49_run : box26277_11_gram48_left.bind (run row26277Orientation.signs 34 0x953093b893b790b7b387908797859075853297b187b182b19871b13085b782b7b387918797b5b573527381738073715387b1b230b13073b8b38787b1b340b140b530b130) = box26277_11_gram49_run32 :=
  run_from_eq row26277Orientation.signs 32 2 0x953093b893b790b7b387908797859075853297b187b182b19871b13085b782b7b387918797b5b573527381738073715387b1b230b13073b8b38787b1b340b140b530b130 box26277_11_gram49_run0_eq (box26277_11_gram49_run32_eq)

def box26277_11_gram49 : Tree 12 := .close 34 0x953093b893b790b7b387908797859075853297b187b182b19871b13085b782b7b387918797b5b573527381738073715387b1b230b13073b8b38787b1b340b140b530b130
private theorem box26277_11_gram49_checked : box26277_11_gram49.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box26277_11_gram49_run (by decide +kernel)

private def box26277_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram48_right.bind (run row26277Orientation.signs 13 0x73b8873282b13250b13073b882b752b7b270b560b340b530b230))).map Grid.toRows)
private def box26277_11_gram50_run0 : Option (Grid 12) := box26277_11_gram50_run0Rows.map Grid.ofRows
private theorem box26277_11_gram50_run0_eq : (box26277_11_gram48_right.bind (run row26277Orientation.signs 13 0x73b8873282b13250b13073b882b752b7b270b560b340b530b230)) = box26277_11_gram50_run0 := by decide +kernel

private theorem box26277_11_gram50_run : box26277_11_gram48_right.bind (run row26277Orientation.signs 13 0x73b8873282b13250b13073b882b752b7b270b560b340b530b230) = box26277_11_gram50_run0 :=
  box26277_11_gram50_run0_eq

def box26277_11_gram50 : Tree 12 := .close 13 0x73b8873282b13250b13073b882b752b7b270b560b340b530b230
private theorem box26277_11_gram50_checked : box26277_11_gram50.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box26277_11_gram50_run (by decide +kernel)

def box26277_11_gram48 : Tree 12 := .split 42 0xb38787b1b130b38787b1b130b38787b17140b130b387703287b182b03250714091658764736452738463703286b13250b6406540b3406340b140b130b320631080737153b6726072534150415470b27076407320 0 11 (191884309614186) box26277_11_gram49 box26277_11_gram50
private theorem box26277_11_gram48_checked : box26277_11_gram48.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box26277_11_gram48_run box26277_11_gram48_left_eq box26277_11_gram48_right_eq box26277_11_gram49_checked box26277_11_gram50_checked

def box26277_11_gram44 : Tree 12 := .split 0 0x0 0 7 (106843632215275) box26277_11_gram45 box26277_11_gram48
private theorem box26277_11_gram44_checked : box26277_11_gram44.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box26277_11_gram44_run box26277_11_gram44_left_eq box26277_11_gram44_right_eq box26277_11_gram45_checked box26277_11_gram48_checked

def box26277_11_gram38 : Tree 12 := .split 4 0x7032547032707640 0 11 (175547505206665) box26277_11_gram39 box26277_11_gram44
private theorem box26277_11_gram38_checked : box26277_11_gram38.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box26277_11_gram38_run box26277_11_gram38_left_eq box26277_11_gram38_right_eq box26277_11_gram39_checked box26277_11_gram44_checked

def box26277_11_gram26 : Tree 12 := .split 0 0x0 0 7 (80795210297794) box26277_11_gram27 box26277_11_gram38
theorem box26277_11_gram26_checked : box26277_11_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box26277_11_gram26_run box26277_11_gram26_left_eq box26277_11_gram26_right_eq box26277_11_gram27_checked box26277_11_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
