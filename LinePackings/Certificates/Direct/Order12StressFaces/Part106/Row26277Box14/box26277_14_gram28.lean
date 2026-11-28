module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box14.Bounds

/-! # Gram checks for row 26277 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26277_14_gram28_run : box26277_14_gram6_right.bind (run row26277Orientation.signs 0 0x0) = box26277_14_gram6_right :=
  run_from_zero row26277Orientation.signs 0 box26277_14_gram6_right

private def box26277_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram6_right 0 0 0 7 (80387978032311) false).map Grid.toRows)
private def box26277_14_gram28_left : Option (Grid 12) := box26277_14_gram28_leftRows.map Grid.ofRows
private theorem box26277_14_gram28_left_eq : splitChild? row26277Orientation.signs box26277_14_gram6_right 0 0 0 7 (80387978032311) false = box26277_14_gram28_left := by decide +kernel

private def box26277_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram6_right 0 0 0 7 (80387978032311) true).map Grid.toRows)
private def box26277_14_gram28_right : Option (Grid 12) := box26277_14_gram28_rightRows.map Grid.ofRows
private theorem box26277_14_gram28_right_eq : splitChild? row26277Orientation.signs box26277_14_gram6_right 0 0 0 7 (80387978032311) true = box26277_14_gram28_right := by decide +kernel

private theorem box26277_14_gram29_run : box26277_14_gram28_left.bind (run row26277Orientation.signs 0 0x0) = box26277_14_gram28_left :=
  run_from_zero row26277Orientation.signs 0 box26277_14_gram28_left

private def box26277_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram28_left 0 0 0 11 (177670002881334) false).map Grid.toRows)
private def box26277_14_gram29_left : Option (Grid 12) := box26277_14_gram29_leftRows.map Grid.ofRows
private theorem box26277_14_gram29_left_eq : splitChild? row26277Orientation.signs box26277_14_gram28_left 0 0 0 11 (177670002881334) false = box26277_14_gram29_left := by decide +kernel

private def box26277_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram28_left 0 0 0 11 (177670002881334) true).map Grid.toRows)
private def box26277_14_gram29_right : Option (Grid 12) := box26277_14_gram29_rightRows.map Grid.ofRows
private theorem box26277_14_gram29_right_eq : splitChild? row26277Orientation.signs box26277_14_gram28_left 0 0 0 11 (177670002881334) true = box26277_14_gram29_right := by decide +kernel

private def box26277_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram29_left.bind (run row26277Orientation.signs 1 0xb370))).map Grid.toRows)
private def box26277_14_gram30_run0 : Option (Grid 12) := box26277_14_gram30_run0Rows.map Grid.ofRows
private theorem box26277_14_gram30_run0_eq : (box26277_14_gram29_left.bind (run row26277Orientation.signs 1 0xb370)) = box26277_14_gram30_run0 := by decide +kernel

private theorem box26277_14_gram30_run : box26277_14_gram29_left.bind (run row26277Orientation.signs 1 0xb370) = box26277_14_gram30_run0 :=
  box26277_14_gram30_run0_eq

private def box26277_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram30_run0 0 0 0 7 (54583170145510) false).map Grid.toRows)
private def box26277_14_gram30_left : Option (Grid 12) := box26277_14_gram30_leftRows.map Grid.ofRows
private theorem box26277_14_gram30_left_eq : splitChild? row26277Orientation.signs box26277_14_gram30_run0 0 0 0 7 (54583170145510) false = box26277_14_gram30_left := by decide +kernel

private def box26277_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram30_run0 0 0 0 7 (54583170145510) true).map Grid.toRows)
private def box26277_14_gram30_right : Option (Grid 12) := box26277_14_gram30_rightRows.map Grid.ofRows
private theorem box26277_14_gram30_right_eq : splitChild? row26277Orientation.signs box26277_14_gram30_run0 0 0 0 7 (54583170145510) true = box26277_14_gram30_right := by decide +kernel

private def box26277_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram30_left.bind (run row26277Orientation.signs 5 0x80b787b380b3b340b470))).map Grid.toRows)
private def box26277_14_gram31_run0 : Option (Grid 12) := box26277_14_gram31_run0Rows.map Grid.ofRows
private theorem box26277_14_gram31_run0_eq : (box26277_14_gram30_left.bind (run row26277Orientation.signs 5 0x80b787b380b3b340b470)) = box26277_14_gram31_run0 := by decide +kernel

private theorem box26277_14_gram31_run : box26277_14_gram30_left.bind (run row26277Orientation.signs 5 0x80b787b380b3b340b470) = box26277_14_gram31_run0 :=
  box26277_14_gram31_run0_eq

private def box26277_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram31_run0 0 0 0 11 (161840293450748) false).map Grid.toRows)
private def box26277_14_gram31_left : Option (Grid 12) := box26277_14_gram31_leftRows.map Grid.ofRows
private theorem box26277_14_gram31_left_eq : splitChild? row26277Orientation.signs box26277_14_gram31_run0 0 0 0 11 (161840293450748) false = box26277_14_gram31_left := by decide +kernel

private def box26277_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram31_run0 0 0 0 11 (161840293450748) true).map Grid.toRows)
private def box26277_14_gram31_right : Option (Grid 12) := box26277_14_gram31_rightRows.map Grid.ofRows
private theorem box26277_14_gram31_right_eq : splitChild? row26277Orientation.signs box26277_14_gram31_run0 0 0 0 11 (161840293450748) true = box26277_14_gram31_right := by decide +kernel

private def box26277_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram31_left.bind (run row26277Orientation.signs 16 0xb287827387b0873073b870b880b7804384b187b032b0b470b270b340b140b130))).map Grid.toRows)
private def box26277_14_gram32_run0 : Option (Grid 12) := box26277_14_gram32_run0Rows.map Grid.ofRows
private theorem box26277_14_gram32_run0_eq : (box26277_14_gram31_left.bind (run row26277Orientation.signs 16 0xb287827387b0873073b870b880b7804384b187b032b0b470b270b340b140b130)) = box26277_14_gram32_run0 := by decide +kernel

private theorem box26277_14_gram32_run : box26277_14_gram31_left.bind (run row26277Orientation.signs 16 0xb287827387b0873073b870b880b7804384b187b032b0b470b270b340b140b130) = box26277_14_gram32_run0 :=
  box26277_14_gram32_run0_eq

def box26277_14_gram32 : Tree 12 := .close 16 0xb287827387b0873073b870b880b7804384b187b032b0b470b270b340b140b130
private theorem box26277_14_gram32_checked : box26277_14_gram32.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box26277_14_gram32_run (by decide +kernel)

private def box26277_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram31_right.bind (run row26277Orientation.signs 14 0xb28782b187b0b2702170b1408730b130713073b880b787b380b3b340))).map Grid.toRows)
private def box26277_14_gram33_run0 : Option (Grid 12) := box26277_14_gram33_run0Rows.map Grid.ofRows
private theorem box26277_14_gram33_run0_eq : (box26277_14_gram31_right.bind (run row26277Orientation.signs 14 0xb28782b187b0b2702170b1408730b130713073b880b787b380b3b340)) = box26277_14_gram33_run0 := by decide +kernel

private theorem box26277_14_gram33_run : box26277_14_gram31_right.bind (run row26277Orientation.signs 14 0xb28782b187b0b2702170b1408730b130713073b880b787b380b3b340) = box26277_14_gram33_run0 :=
  box26277_14_gram33_run0_eq

def box26277_14_gram33 : Tree 12 := .close 14 0xb28782b187b0b2702170b1408730b130713073b880b787b380b3b340
private theorem box26277_14_gram33_checked : box26277_14_gram33.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box26277_14_gram33_run (by decide +kernel)

def box26277_14_gram31 : Tree 12 := .split 5 0x80b787b380b3b340b470 0 11 (161840293450748) box26277_14_gram32 box26277_14_gram33
private theorem box26277_14_gram31_checked : box26277_14_gram31.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box26277_14_gram31_run box26277_14_gram31_left_eq box26277_14_gram31_right_eq box26277_14_gram32_checked box26277_14_gram33_checked

private def box26277_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram30_right.bind (run row26277Orientation.signs 10 0x80b787b080b787b380b3b340b470734071407130))).map Grid.toRows)
private def box26277_14_gram34_run0 : Option (Grid 12) := box26277_14_gram34_run0Rows.map Grid.ofRows
private theorem box26277_14_gram34_run0_eq : (box26277_14_gram30_right.bind (run row26277Orientation.signs 10 0x80b787b080b787b380b3b340b470734071407130)) = box26277_14_gram34_run0 := by decide +kernel

private theorem box26277_14_gram34_run : box26277_14_gram30_right.bind (run row26277Orientation.signs 10 0x80b787b080b787b380b3b340b470734071407130) = box26277_14_gram34_run0 :=
  box26277_14_gram34_run0_eq

private def box26277_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram34_run0 0 0 0 11 (161840293450748) false).map Grid.toRows)
private def box26277_14_gram34_left : Option (Grid 12) := box26277_14_gram34_leftRows.map Grid.ofRows
private theorem box26277_14_gram34_left_eq : splitChild? row26277Orientation.signs box26277_14_gram34_run0 0 0 0 11 (161840293450748) false = box26277_14_gram34_left := by decide +kernel

private def box26277_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram34_run0 0 0 0 11 (161840293450748) true).map Grid.toRows)
private def box26277_14_gram34_right : Option (Grid 12) := box26277_14_gram34_rightRows.map Grid.ofRows
private theorem box26277_14_gram34_right_eq : splitChild? row26277Orientation.signs box26277_14_gram34_run0 0 0 0 11 (161840293450748) true = box26277_14_gram34_right := by decide +kernel

private def box26277_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram34_left.bind (run row26277Orientation.signs 14 0x80b7804387b084b0873073b880b780b387b187b0b470b340b140b130))).map Grid.toRows)
private def box26277_14_gram35_run0 : Option (Grid 12) := box26277_14_gram35_run0Rows.map Grid.ofRows
private theorem box26277_14_gram35_run0_eq : (box26277_14_gram34_left.bind (run row26277Orientation.signs 14 0x80b7804387b084b0873073b880b780b387b187b0b470b340b140b130)) = box26277_14_gram35_run0 := by decide +kernel

private theorem box26277_14_gram35_run : box26277_14_gram34_left.bind (run row26277Orientation.signs 14 0x80b7804387b084b0873073b880b780b387b187b0b470b340b140b130) = box26277_14_gram35_run0 :=
  box26277_14_gram35_run0_eq

def box26277_14_gram35 : Tree 12 := .close 14 0x80b7804387b084b0873073b880b780b387b187b0b470b340b140b130
private theorem box26277_14_gram35_checked : box26277_14_gram35.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box26277_14_gram35_run (by decide +kernel)

private def box26277_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram34_right.bind (run row26277Orientation.signs 11 0xb38787b0873073b880b780b387b187b0b340b140b130))).map Grid.toRows)
private def box26277_14_gram36_run0 : Option (Grid 12) := box26277_14_gram36_run0Rows.map Grid.ofRows
private theorem box26277_14_gram36_run0_eq : (box26277_14_gram34_right.bind (run row26277Orientation.signs 11 0xb38787b0873073b880b780b387b187b0b340b140b130)) = box26277_14_gram36_run0 := by decide +kernel

private theorem box26277_14_gram36_run : box26277_14_gram34_right.bind (run row26277Orientation.signs 11 0xb38787b0873073b880b780b387b187b0b340b140b130) = box26277_14_gram36_run0 :=
  box26277_14_gram36_run0_eq

def box26277_14_gram36 : Tree 12 := .close 11 0xb38787b0873073b880b780b387b187b0b340b140b130
private theorem box26277_14_gram36_checked : box26277_14_gram36.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box26277_14_gram36_run (by decide +kernel)

def box26277_14_gram34 : Tree 12 := .split 10 0x80b787b080b787b380b3b340b470734071407130 0 11 (161840293450748) box26277_14_gram35 box26277_14_gram36
private theorem box26277_14_gram34_checked : box26277_14_gram34.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box26277_14_gram34_run box26277_14_gram34_left_eq box26277_14_gram34_right_eq box26277_14_gram35_checked box26277_14_gram36_checked

def box26277_14_gram30 : Tree 12 := .split 1 0xb370 0 7 (54583170145510) box26277_14_gram31 box26277_14_gram34
private theorem box26277_14_gram30_checked : box26277_14_gram30.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box26277_14_gram30_run box26277_14_gram30_left_eq box26277_14_gram30_right_eq box26277_14_gram31_checked box26277_14_gram34_checked

private theorem box26277_14_gram37_run : box26277_14_gram29_right.bind (run row26277Orientation.signs 0 0x0) = box26277_14_gram29_right :=
  run_from_zero row26277Orientation.signs 0 box26277_14_gram29_right

private def box26277_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram29_right 0 0 0 7 (54583170145510) false).map Grid.toRows)
private def box26277_14_gram37_left : Option (Grid 12) := box26277_14_gram37_leftRows.map Grid.ofRows
private theorem box26277_14_gram37_left_eq : splitChild? row26277Orientation.signs box26277_14_gram29_right 0 0 0 7 (54583170145510) false = box26277_14_gram37_left := by decide +kernel

private def box26277_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram29_right 0 0 0 7 (54583170145510) true).map Grid.toRows)
private def box26277_14_gram37_right : Option (Grid 12) := box26277_14_gram37_rightRows.map Grid.ofRows
private theorem box26277_14_gram37_right_eq : splitChild? row26277Orientation.signs box26277_14_gram29_right 0 0 0 7 (54583170145510) true = box26277_14_gram37_right := by decide +kernel

private def box26277_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram37_left.bind (run row26277Orientation.signs 21 0x80b7807387b2873282b132b0b27032702170b3407340b1407140b130b32082b770b2b0728741b2707130))).map Grid.toRows)
private def box26277_14_gram38_run0 : Option (Grid 12) := box26277_14_gram38_run0Rows.map Grid.ofRows
private theorem box26277_14_gram38_run0_eq : (box26277_14_gram37_left.bind (run row26277Orientation.signs 21 0x80b7807387b2873282b132b0b27032702170b3407340b1407140b130b32082b770b2b0728741b2707130)) = box26277_14_gram38_run0 := by decide +kernel

private theorem box26277_14_gram38_run : box26277_14_gram37_left.bind (run row26277Orientation.signs 21 0x80b7807387b2873282b132b0b27032702170b3407340b1407140b130b32082b770b2b0728741b2707130) = box26277_14_gram38_run0 :=
  box26277_14_gram38_run0_eq

def box26277_14_gram38 : Tree 12 := .close 21 0x80b7807387b2873282b132b0b27032702170b3407340b1407140b130b32082b770b2b0728741b2707130
private theorem box26277_14_gram38_checked : box26277_14_gram38.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box26277_14_gram38_run (by decide +kernel)

private def box26277_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram37_right.bind (run row26277Orientation.signs 2 0xb3707340))).map Grid.toRows)
private def box26277_14_gram39_run0 : Option (Grid 12) := box26277_14_gram39_run0Rows.map Grid.ofRows
private theorem box26277_14_gram39_run0_eq : (box26277_14_gram37_right.bind (run row26277Orientation.signs 2 0xb3707340)) = box26277_14_gram39_run0 := by decide +kernel

private theorem box26277_14_gram39_run : box26277_14_gram37_right.bind (run row26277Orientation.signs 2 0xb3707340) = box26277_14_gram39_run0 :=
  box26277_14_gram39_run0_eq

private def box26277_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram39_run0 0 0 0 11 (193499712311920) false).map Grid.toRows)
private def box26277_14_gram39_left : Option (Grid 12) := box26277_14_gram39_leftRows.map Grid.ofRows
private theorem box26277_14_gram39_left_eq : splitChild? row26277Orientation.signs box26277_14_gram39_run0 0 0 0 11 (193499712311920) false = box26277_14_gram39_left := by decide +kernel

private def box26277_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram39_run0 0 0 0 11 (193499712311920) true).map Grid.toRows)
private def box26277_14_gram39_right : Option (Grid 12) := box26277_14_gram39_rightRows.map Grid.ofRows
private theorem box26277_14_gram39_right_eq : splitChild? row26277Orientation.signs box26277_14_gram39_run0 0 0 0 11 (193499712311920) true = box26277_14_gram39_right := by decide +kernel

private def box26277_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram39_left.bind (run row26277Orientation.signs 8 0x73b8b340873073b880b787b3b470b340))).map Grid.toRows)
private def box26277_14_gram40_run0 : Option (Grid 12) := box26277_14_gram40_run0Rows.map Grid.ofRows
private theorem box26277_14_gram40_run0_eq : (box26277_14_gram39_left.bind (run row26277Orientation.signs 8 0x73b8b340873073b880b787b3b470b340)) = box26277_14_gram40_run0 := by decide +kernel

private theorem box26277_14_gram40_run : box26277_14_gram39_left.bind (run row26277Orientation.signs 8 0x73b8b340873073b880b787b3b470b340) = box26277_14_gram40_run0 :=
  box26277_14_gram40_run0_eq

def box26277_14_gram40 : Tree 12 := .close 8 0x73b8b340873073b880b787b3b470b340
private theorem box26277_14_gram40_checked : box26277_14_gram40.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box26277_14_gram40_run (by decide +kernel)

private def box26277_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram39_right.bind (run row26277Orientation.signs 6 0x70b8873073b880b787b3b340))).map Grid.toRows)
private def box26277_14_gram41_run0 : Option (Grid 12) := box26277_14_gram41_run0Rows.map Grid.ofRows
private theorem box26277_14_gram41_run0_eq : (box26277_14_gram39_right.bind (run row26277Orientation.signs 6 0x70b8873073b880b787b3b340)) = box26277_14_gram41_run0 := by decide +kernel

private theorem box26277_14_gram41_run : box26277_14_gram39_right.bind (run row26277Orientation.signs 6 0x70b8873073b880b787b3b340) = box26277_14_gram41_run0 :=
  box26277_14_gram41_run0_eq

def box26277_14_gram41 : Tree 12 := .close 6 0x70b8873073b880b787b3b340
private theorem box26277_14_gram41_checked : box26277_14_gram41.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box26277_14_gram41_run (by decide +kernel)

def box26277_14_gram39 : Tree 12 := .split 2 0xb3707340 0 11 (193499712311920) box26277_14_gram40 box26277_14_gram41
private theorem box26277_14_gram39_checked : box26277_14_gram39.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box26277_14_gram39_run box26277_14_gram39_left_eq box26277_14_gram39_right_eq box26277_14_gram40_checked box26277_14_gram41_checked

def box26277_14_gram37 : Tree 12 := .split 0 0x0 0 7 (54583170145510) box26277_14_gram38 box26277_14_gram39
private theorem box26277_14_gram37_checked : box26277_14_gram37.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box26277_14_gram37_run box26277_14_gram37_left_eq box26277_14_gram37_right_eq box26277_14_gram38_checked box26277_14_gram39_checked

def box26277_14_gram29 : Tree 12 := .split 0 0x0 0 11 (177670002881334) box26277_14_gram30 box26277_14_gram37
private theorem box26277_14_gram29_checked : box26277_14_gram29.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box26277_14_gram29_run box26277_14_gram29_left_eq box26277_14_gram29_right_eq box26277_14_gram30_checked box26277_14_gram37_checked

private def box26277_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram28_right.bind (run row26277Orientation.signs 3 0x705350415470))).map Grid.toRows)
private def box26277_14_gram42_run0 : Option (Grid 12) := box26277_14_gram42_run0Rows.map Grid.ofRows
private theorem box26277_14_gram42_run0_eq : (box26277_14_gram28_right.bind (run row26277Orientation.signs 3 0x705350415470)) = box26277_14_gram42_run0 := by decide +kernel

private theorem box26277_14_gram42_run : box26277_14_gram28_right.bind (run row26277Orientation.signs 3 0x705350415470) = box26277_14_gram42_run0 :=
  box26277_14_gram42_run0_eq

private def box26277_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram42_run0 0 0 0 11 (177670002881334) false).map Grid.toRows)
private def box26277_14_gram42_left : Option (Grid 12) := box26277_14_gram42_leftRows.map Grid.ofRows
private theorem box26277_14_gram42_left_eq : splitChild? row26277Orientation.signs box26277_14_gram42_run0 0 0 0 11 (177670002881334) false = box26277_14_gram42_left := by decide +kernel

private def box26277_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram42_run0 0 0 0 11 (177670002881334) true).map Grid.toRows)
private def box26277_14_gram42_right : Option (Grid 12) := box26277_14_gram42_rightRows.map Grid.ofRows
private theorem box26277_14_gram42_right_eq : splitChild? row26277Orientation.signs box26277_14_gram42_run0 0 0 0 11 (177670002881334) true = box26277_14_gram42_right := by decide +kernel

private def box26277_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram42_left.bind (run row26277Orientation.signs 4 0xb340b341b140b130))).map Grid.toRows)
private def box26277_14_gram43_run0 : Option (Grid 12) := box26277_14_gram43_run0Rows.map Grid.ofRows
private theorem box26277_14_gram43_run0_eq : (box26277_14_gram42_left.bind (run row26277Orientation.signs 4 0xb340b341b140b130)) = box26277_14_gram43_run0 := by decide +kernel

private theorem box26277_14_gram43_run : box26277_14_gram42_left.bind (run row26277Orientation.signs 4 0xb340b341b140b130) = box26277_14_gram43_run0 :=
  box26277_14_gram43_run0_eq

private def box26277_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram43_run0 0 0 0 7 (106108074028560) false).map Grid.toRows)
private def box26277_14_gram43_left : Option (Grid 12) := box26277_14_gram43_leftRows.map Grid.ofRows
private theorem box26277_14_gram43_left_eq : splitChild? row26277Orientation.signs box26277_14_gram43_run0 0 0 0 7 (106108074028560) false = box26277_14_gram43_left := by decide +kernel

private def box26277_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram43_run0 0 0 0 7 (106108074028560) true).map Grid.toRows)
private def box26277_14_gram43_right : Option (Grid 12) := box26277_14_gram43_rightRows.map Grid.ofRows
private theorem box26277_14_gram43_right_eq : splitChild? row26277Orientation.signs box26277_14_gram43_run0 0 0 0 7 (106108074028560) true = box26277_14_gram43_right := by decide +kernel

private def box26277_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram43_left.bind (run row26277Orientation.signs 3 0x807373407140))).map Grid.toRows)
private def box26277_14_gram44_run0 : Option (Grid 12) := box26277_14_gram44_run0Rows.map Grid.ofRows
private theorem box26277_14_gram44_run0_eq : (box26277_14_gram43_left.bind (run row26277Orientation.signs 3 0x807373407140)) = box26277_14_gram44_run0 := by decide +kernel

private theorem box26277_14_gram44_run : box26277_14_gram43_left.bind (run row26277Orientation.signs 3 0x807373407140) = box26277_14_gram44_run0 :=
  box26277_14_gram44_run0_eq

private def box26277_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram44_run0 0 0 0 11 (161840293450748) false).map Grid.toRows)
private def box26277_14_gram44_left : Option (Grid 12) := box26277_14_gram44_leftRows.map Grid.ofRows
private theorem box26277_14_gram44_left_eq : splitChild? row26277Orientation.signs box26277_14_gram44_run0 0 0 0 11 (161840293450748) false = box26277_14_gram44_left := by decide +kernel

private def box26277_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram44_run0 0 0 0 11 (161840293450748) true).map Grid.toRows)
private def box26277_14_gram44_right : Option (Grid 12) := box26277_14_gram44_rightRows.map Grid.ofRows
private theorem box26277_14_gram44_right_eq : splitChild? row26277Orientation.signs box26277_14_gram44_run0 0 0 0 11 (161840293450748) true = box26277_14_gram44_right := by decide +kernel

private def box26277_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram44_left.bind (run row26277Orientation.signs 32 0x80b7b38780b387b080b7b38780b387b080b7b38780b387b080b7b38780b387b0b38780b387b080b7b38787b080b780b387b1b130b387607287b187b042b0b2707640b340b140))).map Grid.toRows)
private def box26277_14_gram45_run0 : Option (Grid 12) := box26277_14_gram45_run0Rows.map Grid.ofRows
private theorem box26277_14_gram45_run0_eq : (box26277_14_gram44_left.bind (run row26277Orientation.signs 32 0x80b7b38780b387b080b7b38780b387b080b7b38780b387b080b7b38780b387b0b38780b387b080b7b38787b080b780b387b1b130b387607287b187b042b0b2707640b340b140)) = box26277_14_gram45_run0 := by decide +kernel

private def box26277_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram45_run0.bind (run row26277Orientation.signs 3 0x80b7b38780b3))).map Grid.toRows)
private def box26277_14_gram45_run32 : Option (Grid 12) := box26277_14_gram45_run32Rows.map Grid.ofRows
private theorem box26277_14_gram45_run32_eq : (box26277_14_gram45_run0.bind (run row26277Orientation.signs 3 0x80b7b38780b3)) = box26277_14_gram45_run32 := by decide +kernel

private theorem box26277_14_gram45_run : box26277_14_gram44_left.bind (run row26277Orientation.signs 35 0x80b7b38780b387b080b7b38780b387b080b7b38780b387b080b7b38780b387b0b38780b387b080b7b38787b080b780b387b1b130b387607287b187b042b0b2707640b340b140) = box26277_14_gram45_run32 :=
  run_from_eq row26277Orientation.signs 32 3 0x80b7b38780b387b080b7b38780b387b080b7b38780b387b080b7b38780b387b0b38780b387b080b7b38787b080b780b387b1b130b387607287b187b042b0b2707640b340b140 box26277_14_gram45_run0_eq (box26277_14_gram45_run32_eq)

private def box26277_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram45_run32 0 0 0 7 (93248026030435) false).map Grid.toRows)
private def box26277_14_gram45_left : Option (Grid 12) := box26277_14_gram45_leftRows.map Grid.ofRows
private theorem box26277_14_gram45_left_eq : splitChild? row26277Orientation.signs box26277_14_gram45_run32 0 0 0 7 (93248026030435) false = box26277_14_gram45_left := by decide +kernel

private def box26277_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram45_run32 0 0 0 7 (93248026030435) true).map Grid.toRows)
private def box26277_14_gram45_right : Option (Grid 12) := box26277_14_gram45_rightRows.map Grid.ofRows
private theorem box26277_14_gram45_right_eq : splitChild? row26277Orientation.signs box26277_14_gram45_run32 0 0 0 7 (93248026030435) true = box26277_14_gram45_right := by decide +kernel

private def box26277_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram45_left.bind (run row26277Orientation.signs 32 0xb985b573857398b19871534187b08740b140b4308430b130813073b885b780b7b387918797b591656574b5738143804354715371b54187b084b0b470b3707640734071408430))).map Grid.toRows)
private def box26277_14_gram46_run0 : Option (Grid 12) := box26277_14_gram46_run0Rows.map Grid.ofRows
private theorem box26277_14_gram46_run0_eq : (box26277_14_gram45_left.bind (run row26277Orientation.signs 32 0xb985b573857398b19871534187b08740b140b4308430b130813073b885b780b7b387918797b591656574b5738143804354715371b54187b084b0b470b3707640734071408430)) = box26277_14_gram46_run0 := by decide +kernel

private def box26277_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram46_run0.bind (run row26277Orientation.signs 3 0xb985b5738573))).map Grid.toRows)
private def box26277_14_gram46_run32 : Option (Grid 12) := box26277_14_gram46_run32Rows.map Grid.ofRows
private theorem box26277_14_gram46_run32_eq : (box26277_14_gram46_run0.bind (run row26277Orientation.signs 3 0xb985b5738573)) = box26277_14_gram46_run32 := by decide +kernel

private theorem box26277_14_gram46_run : box26277_14_gram45_left.bind (run row26277Orientation.signs 35 0xb985b573857398b19871534187b08740b140b4308430b130813073b885b780b7b387918797b591656574b5738143804354715371b54187b084b0b470b3707640734071408430) = box26277_14_gram46_run32 :=
  run_from_eq row26277Orientation.signs 32 3 0xb985b573857398b19871534187b08740b140b4308430b130813073b885b780b7b387918797b591656574b5738143804354715371b54187b084b0b470b3707640734071408430 box26277_14_gram46_run0_eq (box26277_14_gram46_run32_eq)

def box26277_14_gram46 : Tree 12 := .close 35 0xb985b573857398b19871534187b08740b140b4308430b130813073b885b780b7b387918797b591656574b5738143804354715371b54187b084b0b470b3707640734071408430
private theorem box26277_14_gram46_checked : box26277_14_gram46.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box26277_14_gram46_run (by decide +kernel)

private def box26277_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram45_right.bind (run row26277Orientation.signs 32 0x953053b993b890b7b3879087937597b39873807397539371905187b093b891b893b780b7b38797b591656574b573807398715341504187b07640b34080b7b38797b591656574b57381738073607276425471b54187b0b4704270764073407140))).map Grid.toRows)
private def box26277_14_gram47_run0 : Option (Grid 12) := box26277_14_gram47_run0Rows.map Grid.ofRows
private theorem box26277_14_gram47_run0_eq : (box26277_14_gram45_right.bind (run row26277Orientation.signs 32 0x953053b993b890b7b3879087937597b39873807397539371905187b093b891b893b780b7b38797b591656574b573807398715341504187b07640b34080b7b38797b591656574b57381738073607276425471b54187b0b4704270764073407140)) = box26277_14_gram47_run0 := by decide +kernel

private def box26277_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram47_run0.bind (run row26277Orientation.signs 16 0x953053b993b890b7b3879087937597b39873807397539371905187b093b891b8))).map Grid.toRows)
private def box26277_14_gram47_run32 : Option (Grid 12) := box26277_14_gram47_run32Rows.map Grid.ofRows
private theorem box26277_14_gram47_run32_eq : (box26277_14_gram47_run0.bind (run row26277Orientation.signs 16 0x953053b993b890b7b3879087937597b39873807397539371905187b093b891b8)) = box26277_14_gram47_run32 := by decide +kernel

private theorem box26277_14_gram47_run : box26277_14_gram45_right.bind (run row26277Orientation.signs 48 0x953053b993b890b7b3879087937597b39873807397539371905187b093b891b893b780b7b38797b591656574b573807398715341504187b07640b34080b7b38797b591656574b57381738073607276425471b54187b0b4704270764073407140) = box26277_14_gram47_run32 :=
  run_from_eq row26277Orientation.signs 32 16 0x953053b993b890b7b3879087937597b39873807397539371905187b093b891b893b780b7b38797b591656574b573807398715341504187b07640b34080b7b38797b591656574b57381738073607276425471b54187b0b4704270764073407140 box26277_14_gram47_run0_eq (box26277_14_gram47_run32_eq)

def box26277_14_gram47 : Tree 12 := .close 48 0x953053b993b890b7b3879087937597b39873807397539371905187b093b891b893b780b7b38797b591656574b573807398715341504187b07640b34080b7b38797b591656574b57381738073607276425471b54187b0b4704270764073407140
private theorem box26277_14_gram47_checked : box26277_14_gram47.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box26277_14_gram47_run (by decide +kernel)

def box26277_14_gram45 : Tree 12 := .split 35 0x80b7b38780b387b080b7b38780b387b080b7b38780b387b080b7b38780b387b0b38780b387b080b7b38787b080b780b387b1b130b387607287b187b042b0b2707640b340b140 0 7 (93248026030435) box26277_14_gram46 box26277_14_gram47
private theorem box26277_14_gram45_checked : box26277_14_gram45.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box26277_14_gram45_run box26277_14_gram45_left_eq box26277_14_gram45_right_eq box26277_14_gram46_checked box26277_14_gram47_checked

private def box26277_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram44_right.bind (run row26277Orientation.signs 32 0x70b990b79073975397b1935093b891b893b790b790879075987397535341504193b854b793b797b5b5739870b38797b5907590b4b573807387b1b430b130813094b780b7b38797b5b573807387b1b530b130813080b7b38780b387b1b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140))).map Grid.toRows)
private def box26277_14_gram48_run0 : Option (Grid 12) := box26277_14_gram48_run0Rows.map Grid.ofRows
private theorem box26277_14_gram48_run0_eq : (box26277_14_gram44_right.bind (run row26277Orientation.signs 32 0x70b990b79073975397b1935093b891b893b790b790879075987397535341504193b854b793b797b5b5739870b38797b5907590b4b573807387b1b430b130813094b780b7b38797b5b573807387b1b530b130813080b7b38780b387b1b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140)) = box26277_14_gram48_run0 := by decide +kernel

private def box26277_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram48_run0.bind (run row26277Orientation.signs 28 0x70b990b79073975397b1935093b891b893b790b790879075987397535341504193b854b793b797b5b5739870b38797b5907590b4b5738073))).map Grid.toRows)
private def box26277_14_gram48_run32 : Option (Grid 12) := box26277_14_gram48_run32Rows.map Grid.ofRows
private theorem box26277_14_gram48_run32_eq : (box26277_14_gram48_run0.bind (run row26277Orientation.signs 28 0x70b990b79073975397b1935093b891b893b790b790879075987397535341504193b854b793b797b5b5739870b38797b5907590b4b5738073)) = box26277_14_gram48_run32 := by decide +kernel

private theorem box26277_14_gram48_run : box26277_14_gram44_right.bind (run row26277Orientation.signs 60 0x70b990b79073975397b1935093b891b893b790b790879075987397535341504193b854b793b797b5b5739870b38797b5907590b4b573807387b1b430b130813094b780b7b38797b5b573807387b1b530b130813080b7b38780b387b1b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140) = box26277_14_gram48_run32 :=
  run_from_eq row26277Orientation.signs 32 28 0x70b990b79073975397b1935093b891b893b790b790879075987397535341504193b854b793b797b5b5739870b38797b5907590b4b573807387b1b430b130813094b780b7b38797b5b573807387b1b530b130813080b7b38780b387b1b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140 box26277_14_gram48_run0_eq (box26277_14_gram48_run32_eq)

def box26277_14_gram48 : Tree 12 := .close 60 0x70b990b79073975397b1935093b891b893b790b790879075987397535341504193b854b793b797b5b5739870b38797b5907590b4b573807387b1b430b130813094b780b7b38797b5b573807387b1b530b130813080b7b38780b387b1b13073b8b387817387b1b340b13073b8b38787b187b0b470b340b140
private theorem box26277_14_gram48_checked : box26277_14_gram48.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box26277_14_gram48_run (by decide +kernel)

def box26277_14_gram44 : Tree 12 := .split 3 0x807373407140 0 11 (161840293450748) box26277_14_gram45 box26277_14_gram48
private theorem box26277_14_gram44_checked : box26277_14_gram44.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box26277_14_gram44_run box26277_14_gram44_left_eq box26277_14_gram44_right_eq box26277_14_gram45_checked box26277_14_gram48_checked

private def box26277_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram43_right.bind (run row26277Orientation.signs 32 0x60a990b790a6a09597b3975396539053935093b8b387907590b498739753703287b1937194503250b13093b890b7b3879075527391738173975387b19871b13093b893b7b38797b591659173817387b198719650b530b13093b893b7b38797b5916590b4817387b1987196507140b530b130b38797b59475916590b48173a062703287b196503250b530b130b38797b59475a26590b45273817387b132506540b530b130b38797b59475817387b15273817371537140b530b130a5b9b38797b57364703287b1325063407140b530b1306310b3876574527371536072703287b15341504187b054703270764071407320))).map Grid.toRows)
private def box26277_14_gram49_run0 : Option (Grid 12) := box26277_14_gram49_run0Rows.map Grid.ofRows
private theorem box26277_14_gram49_run0_eq : (box26277_14_gram43_right.bind (run row26277Orientation.signs 32 0x60a990b790a6a09597b3975396539053935093b8b387907590b498739753703287b1937194503250b13093b890b7b3879075527391738173975387b19871b13093b893b7b38797b591659173817387b198719650b530b13093b893b7b38797b5916590b4817387b1987196507140b530b130b38797b59475916590b48173a062703287b196503250b530b130b38797b59475a26590b45273817387b132506540b530b130b38797b59475817387b15273817371537140b530b130a5b9b38797b57364703287b1325063407140b530b1306310b3876574527371536072703287b15341504187b054703270764071407320)) = box26277_14_gram49_run0 := by decide +kernel

private def box26277_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram49_run0.bind (run row26277Orientation.signs 32 0x60a990b790a6a09597b3975396539053935093b8b387907590b498739753703287b1937194503250b13093b890b7b3879075527391738173975387b19871b13093b893b7b38797b591659173817387b198719650b530b13093b893b7b38797b5916590b4817387b1987196507140b530b130b38797b59475916590b48173a062703287b196503250b530b130b38797b59475a26590b45273817387b132506540b530b130b38797b59475817387b15273))).map Grid.toRows)
private def box26277_14_gram49_run32 : Option (Grid 12) := box26277_14_gram49_run32Rows.map Grid.ofRows
private theorem box26277_14_gram49_run32_eq : (box26277_14_gram49_run0.bind (run row26277Orientation.signs 32 0x60a990b790a6a09597b3975396539053935093b8b387907590b498739753703287b1937194503250b13093b890b7b3879075527391738173975387b19871b13093b893b7b38797b591659173817387b198719650b530b13093b893b7b38797b5916590b4817387b1987196507140b530b130b38797b59475916590b48173a062703287b196503250b530b130b38797b59475a26590b45273817387b132506540b530b130b38797b59475817387b15273)) = box26277_14_gram49_run32 := by decide +kernel

private def box26277_14_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram49_run32.bind (run row26277Orientation.signs 32 0x60a990b790a6a09597b3975396539053935093b8b387907590b498739753703287b1937194503250b13093b890b7b3879075527391738173975387b19871b13093b893b7b38797b591659173817387b198719650b530b13093b893b7b38797b5916590b4817387b1987196507140b530))).map Grid.toRows)
private def box26277_14_gram49_run64 : Option (Grid 12) := box26277_14_gram49_run64Rows.map Grid.ofRows
private theorem box26277_14_gram49_run64_eq : (box26277_14_gram49_run32.bind (run row26277Orientation.signs 32 0x60a990b790a6a09597b3975396539053935093b8b387907590b498739753703287b1937194503250b13093b890b7b3879075527391738173975387b19871b13093b893b7b38797b591659173817387b198719650b530b13093b893b7b38797b5916590b4817387b1987196507140b530)) = box26277_14_gram49_run64 := by decide +kernel

private def box26277_14_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram49_run64.bind (run row26277Orientation.signs 24 0x60a990b790a6a09597b3975396539053935093b8b387907590b498739753703287b1937194503250b13093b890b7b387))).map Grid.toRows)
private def box26277_14_gram49_run96 : Option (Grid 12) := box26277_14_gram49_run96Rows.map Grid.ofRows
private theorem box26277_14_gram49_run96_eq : (box26277_14_gram49_run64.bind (run row26277Orientation.signs 24 0x60a990b790a6a09597b3975396539053935093b8b387907590b498739753703287b1937194503250b13093b890b7b387)) = box26277_14_gram49_run96 := by decide +kernel

private theorem box26277_14_gram49_run : box26277_14_gram43_right.bind (run row26277Orientation.signs 120 0x60a990b790a6a09597b3975396539053935093b8b387907590b498739753703287b1937194503250b13093b890b7b3879075527391738173975387b19871b13093b893b7b38797b591659173817387b198719650b530b13093b893b7b38797b5916590b4817387b1987196507140b530b130b38797b59475916590b48173a062703287b196503250b530b130b38797b59475a26590b45273817387b132506540b530b130b38797b59475817387b15273817371537140b530b130a5b9b38797b57364703287b1325063407140b530b1306310b3876574527371536072703287b15341504187b054703270764071407320) = box26277_14_gram49_run96 :=
  run_from_eq row26277Orientation.signs 32 88 0x60a990b790a6a09597b3975396539053935093b8b387907590b498739753703287b1937194503250b13093b890b7b3879075527391738173975387b19871b13093b893b7b38797b591659173817387b198719650b530b13093b893b7b38797b5916590b4817387b1987196507140b530b130b38797b59475916590b48173a062703287b196503250b530b130b38797b59475a26590b45273817387b132506540b530b130b38797b59475817387b15273817371537140b530b130a5b9b38797b57364703287b1325063407140b530b1306310b3876574527371536072703287b15341504187b054703270764071407320 box26277_14_gram49_run0_eq (run_from_eq row26277Orientation.signs 32 56 0x60a990b790a6a09597b3975396539053935093b8b387907590b498739753703287b1937194503250b13093b890b7b3879075527391738173975387b19871b13093b893b7b38797b591659173817387b198719650b530b13093b893b7b38797b5916590b4817387b1987196507140b530b130b38797b59475916590b48173a062703287b196503250b530b130b38797b59475a26590b45273817387b132506540b530b130b38797b59475817387b15273 box26277_14_gram49_run32_eq (run_from_eq row26277Orientation.signs 32 24 0x60a990b790a6a09597b3975396539053935093b8b387907590b498739753703287b1937194503250b13093b890b7b3879075527391738173975387b19871b13093b893b7b38797b591659173817387b198719650b530b13093b893b7b38797b5916590b4817387b1987196507140b530 box26277_14_gram49_run64_eq (box26277_14_gram49_run96_eq)))

def box26277_14_gram49 : Tree 12 := .close 120 0x60a990b790a6a09597b3975396539053935093b8b387907590b498739753703287b1937194503250b13093b890b7b3879075527391738173975387b19871b13093b893b7b38797b591659173817387b198719650b530b13093b893b7b38797b5916590b4817387b1987196507140b530b130b38797b59475916590b48173a062703287b196503250b530b130b38797b59475a26590b45273817387b132506540b530b130b38797b59475817387b15273817371537140b530b130a5b9b38797b57364703287b1325063407140b530b1306310b3876574527371536072703287b15341504187b054703270764071407320
private theorem box26277_14_gram49_checked : box26277_14_gram49.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box26277_14_gram49_run (by decide +kernel)

def box26277_14_gram43 : Tree 12 := .split 4 0xb340b341b140b130 0 7 (106108074028560) box26277_14_gram44 box26277_14_gram49
private theorem box26277_14_gram43_checked : box26277_14_gram43.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box26277_14_gram43_run box26277_14_gram43_left_eq box26277_14_gram43_right_eq box26277_14_gram44_checked box26277_14_gram49_checked

private theorem box26277_14_gram50_run : box26277_14_gram42_right.bind (run row26277Orientation.signs 0 0x0) = box26277_14_gram42_right :=
  run_from_zero row26277Orientation.signs 0 box26277_14_gram42_right

private def box26277_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram42_right 0 0 0 7 (106108074028560) false).map Grid.toRows)
private def box26277_14_gram50_left : Option (Grid 12) := box26277_14_gram50_leftRows.map Grid.ofRows
private theorem box26277_14_gram50_left_eq : splitChild? row26277Orientation.signs box26277_14_gram42_right 0 0 0 7 (106108074028560) false = box26277_14_gram50_left := by decide +kernel

private def box26277_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram42_right 0 0 0 7 (106108074028560) true).map Grid.toRows)
private def box26277_14_gram50_right : Option (Grid 12) := box26277_14_gram50_rightRows.map Grid.ofRows
private theorem box26277_14_gram50_right_eq : splitChild? row26277Orientation.signs box26277_14_gram42_right 0 0 0 7 (106108074028560) true = box26277_14_gram50_right := by decide +kernel

private def box26277_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram50_left.bind (run row26277Orientation.signs 3 0xb37073407140))).map Grid.toRows)
private def box26277_14_gram51_run0 : Option (Grid 12) := box26277_14_gram51_run0Rows.map Grid.ofRows
private theorem box26277_14_gram51_run0_eq : (box26277_14_gram50_left.bind (run row26277Orientation.signs 3 0xb37073407140)) = box26277_14_gram51_run0 := by decide +kernel

private theorem box26277_14_gram51_run : box26277_14_gram50_left.bind (run row26277Orientation.signs 3 0xb37073407140) = box26277_14_gram51_run0 :=
  box26277_14_gram51_run0_eq

private def box26277_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram51_run0 0 0 0 11 (193499712311920) false).map Grid.toRows)
private def box26277_14_gram51_left : Option (Grid 12) := box26277_14_gram51_leftRows.map Grid.ofRows
private theorem box26277_14_gram51_left_eq : splitChild? row26277Orientation.signs box26277_14_gram51_run0 0 0 0 11 (193499712311920) false = box26277_14_gram51_left := by decide +kernel

private def box26277_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram51_run0 0 0 0 11 (193499712311920) true).map Grid.toRows)
private def box26277_14_gram51_right : Option (Grid 12) := box26277_14_gram51_rightRows.map Grid.ofRows
private theorem box26277_14_gram51_right_eq : splitChild? row26277Orientation.signs box26277_14_gram51_run0 0 0 0 11 (193499712311920) true = box26277_14_gram51_right := by decide +kernel

private def box26277_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram51_left.bind (run row26277Orientation.signs 20 0x80b7807387b18730b130813080b7b387807387b1b13073b8b38787b1b340b140b13087b3b470b340))).map Grid.toRows)
private def box26277_14_gram52_run0 : Option (Grid 12) := box26277_14_gram52_run0Rows.map Grid.ofRows
private theorem box26277_14_gram52_run0_eq : (box26277_14_gram51_left.bind (run row26277Orientation.signs 20 0x80b7807387b18730b130813080b7b387807387b1b13073b8b38787b1b340b140b13087b3b470b340)) = box26277_14_gram52_run0 := by decide +kernel

private theorem box26277_14_gram52_run : box26277_14_gram51_left.bind (run row26277Orientation.signs 20 0x80b7807387b18730b130813080b7b387807387b1b13073b8b38787b1b340b140b13087b3b470b340) = box26277_14_gram52_run0 :=
  box26277_14_gram52_run0_eq

def box26277_14_gram52 : Tree 12 := .close 20 0x80b7807387b18730b130813080b7b387807387b1b13073b8b38787b1b340b140b13087b3b470b340
private theorem box26277_14_gram52_checked : box26277_14_gram52.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box26277_14_gram52_run (by decide +kernel)

private def box26277_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram51_right.bind (run row26277Orientation.signs 18 0x73b8873282b13270b130213073b8b370327073b882b0b34082b780b787b3b470b270b340))).map Grid.toRows)
private def box26277_14_gram53_run0 : Option (Grid 12) := box26277_14_gram53_run0Rows.map Grid.ofRows
private theorem box26277_14_gram53_run0_eq : (box26277_14_gram51_right.bind (run row26277Orientation.signs 18 0x73b8873282b13270b130213073b8b370327073b882b0b34082b780b787b3b470b270b340)) = box26277_14_gram53_run0 := by decide +kernel

private theorem box26277_14_gram53_run : box26277_14_gram51_right.bind (run row26277Orientation.signs 18 0x73b8873282b13270b130213073b8b370327073b882b0b34082b780b787b3b470b270b340) = box26277_14_gram53_run0 :=
  box26277_14_gram53_run0_eq

def box26277_14_gram53 : Tree 12 := .close 18 0x73b8873282b13270b130213073b8b370327073b882b0b34082b780b787b3b470b270b340
private theorem box26277_14_gram53_checked : box26277_14_gram53.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box26277_14_gram53_run (by decide +kernel)

def box26277_14_gram51 : Tree 12 := .split 3 0xb37073407140 0 11 (193499712311920) box26277_14_gram52 box26277_14_gram53
private theorem box26277_14_gram51_checked : box26277_14_gram51.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box26277_14_gram51_run box26277_14_gram51_left_eq box26277_14_gram51_right_eq box26277_14_gram52_checked box26277_14_gram53_checked

private def box26277_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram50_right.bind (run row26277Orientation.signs 32 0x947590b4975032502130947590b49750947590b452737032975032507140947590b45273703297503250947590b452739750947570329750325090b45273703232506540527371539460325090b4736487b06340947552738073b67260726371534150415470b370b2703270764071307320))).map Grid.toRows)
private def box26277_14_gram54_run0 : Option (Grid 12) := box26277_14_gram54_run0Rows.map Grid.ofRows
private theorem box26277_14_gram54_run0_eq : (box26277_14_gram50_right.bind (run row26277Orientation.signs 32 0x947590b4975032502130947590b49750947590b452737032975032507140947590b45273703297503250947590b452739750947570329750325090b45273703232506540527371539460325090b4736487b06340947552738073b67260726371534150415470b370b2703270764071307320)) = box26277_14_gram54_run0 := by decide +kernel

private def box26277_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram54_run0.bind (run row26277Orientation.signs 25 0x947590b4975032502130947590b49750947590b452737032975032507140947590b45273703297503250947590b452739750))).map Grid.toRows)
private def box26277_14_gram54_run32 : Option (Grid 12) := box26277_14_gram54_run32Rows.map Grid.ofRows
private theorem box26277_14_gram54_run32_eq : (box26277_14_gram54_run0.bind (run row26277Orientation.signs 25 0x947590b4975032502130947590b49750947590b452737032975032507140947590b45273703297503250947590b452739750)) = box26277_14_gram54_run32 := by decide +kernel

private theorem box26277_14_gram54_run : box26277_14_gram50_right.bind (run row26277Orientation.signs 57 0x947590b4975032502130947590b49750947590b452737032975032507140947590b45273703297503250947590b452739750947570329750325090b45273703232506540527371539460325090b4736487b06340947552738073b67260726371534150415470b370b2703270764071307320) = box26277_14_gram54_run32 :=
  run_from_eq row26277Orientation.signs 32 25 0x947590b4975032502130947590b49750947590b452737032975032507140947590b45273703297503250947590b452739750947570329750325090b45273703232506540527371539460325090b4736487b06340947552738073b67260726371534150415470b370b2703270764071307320 box26277_14_gram54_run0_eq (box26277_14_gram54_run32_eq)

private def box26277_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram54_run32 0 0 0 11 (193499712311920) false).map Grid.toRows)
private def box26277_14_gram54_left : Option (Grid 12) := box26277_14_gram54_leftRows.map Grid.ofRows
private theorem box26277_14_gram54_left_eq : splitChild? row26277Orientation.signs box26277_14_gram54_run32 0 0 0 11 (193499712311920) false = box26277_14_gram54_left := by decide +kernel

private def box26277_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram54_run32 0 0 0 11 (193499712311920) true).map Grid.toRows)
private def box26277_14_gram54_right : Option (Grid 12) := box26277_14_gram54_rightRows.map Grid.ofRows
private theorem box26277_14_gram54_right_eq : splitChild? row26277Orientation.signs box26277_14_gram54_run32 0 0 0 11 (193499712311920) true = box26277_14_gram54_right := by decide +kernel

private def box26277_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram54_left.bind (run row26277Orientation.signs 32 0x805385b980b78073985298328532703287b182b1987192503250b13093b885b792b782b7b387b28797b59375916590b4b573827352738173715387b19750b530b430b230b13073b8b38793b6947590b4817387b19750b640b340b140b130))).map Grid.toRows)
private def box26277_14_gram55_run0 : Option (Grid 12) := box26277_14_gram55_run0Rows.map Grid.ofRows
private theorem box26277_14_gram55_run0_eq : (box26277_14_gram54_left.bind (run row26277Orientation.signs 32 0x805385b980b78073985298328532703287b182b1987192503250b13093b885b792b782b7b387b28797b59375916590b4b573827352738173715387b19750b530b430b230b13073b8b38793b6947590b4817387b19750b640b340b140b130)) = box26277_14_gram55_run0 := by decide +kernel

private def box26277_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram55_run0.bind (run row26277Orientation.signs 15 0x805385b980b78073985298328532703287b182b1987192503250b13093b8))).map Grid.toRows)
private def box26277_14_gram55_run32 : Option (Grid 12) := box26277_14_gram55_run32Rows.map Grid.ofRows
private theorem box26277_14_gram55_run32_eq : (box26277_14_gram55_run0.bind (run row26277Orientation.signs 15 0x805385b980b78073985298328532703287b182b1987192503250b13093b8)) = box26277_14_gram55_run32 := by decide +kernel

private theorem box26277_14_gram55_run : box26277_14_gram54_left.bind (run row26277Orientation.signs 47 0x805385b980b78073985298328532703287b182b1987192503250b13093b885b792b782b7b387b28797b59375916590b4b573827352738173715387b19750b530b430b230b13073b8b38793b6947590b4817387b19750b640b340b140b130) = box26277_14_gram55_run32 :=
  run_from_eq row26277Orientation.signs 32 15 0x805385b980b78073985298328532703287b182b1987192503250b13093b885b792b782b7b387b28797b59375916590b4b573827352738173715387b19750b530b430b230b13073b8b38793b6947590b4817387b19750b640b340b140b130 box26277_14_gram55_run0_eq (box26277_14_gram55_run32_eq)

def box26277_14_gram55 : Tree 12 := .close 47 0x805385b980b78073985298328532703287b182b1987192503250b13093b885b792b782b7b387b28797b59375916590b4b573827352738173715387b19750b530b430b230b13073b8b38793b6947590b4817387b19750b640b340b140b130
private theorem box26277_14_gram55_checked : box26277_14_gram55.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box26277_14_gram55_run (by decide +kernel)

private def box26277_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram54_right.bind (run row26277Orientation.signs 22 0x85b78732853287b13250b530b13082b7b387827352738173715387b1b230b13073b8b38787b1b340b140b130))).map Grid.toRows)
private def box26277_14_gram56_run0 : Option (Grid 12) := box26277_14_gram56_run0Rows.map Grid.ofRows
private theorem box26277_14_gram56_run0_eq : (box26277_14_gram54_right.bind (run row26277Orientation.signs 22 0x85b78732853287b13250b530b13082b7b387827352738173715387b1b230b13073b8b38787b1b340b140b130)) = box26277_14_gram56_run0 := by decide +kernel

private theorem box26277_14_gram56_run : box26277_14_gram54_right.bind (run row26277Orientation.signs 22 0x85b78732853287b13250b530b13082b7b387827352738173715387b1b230b13073b8b38787b1b340b140b130) = box26277_14_gram56_run0 :=
  box26277_14_gram56_run0_eq

def box26277_14_gram56 : Tree 12 := .close 22 0x85b78732853287b13250b530b13082b7b387827352738173715387b1b230b13073b8b38787b1b340b140b130
private theorem box26277_14_gram56_checked : box26277_14_gram56.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box26277_14_gram56_run (by decide +kernel)

def box26277_14_gram54 : Tree 12 := .split 57 0x947590b4975032502130947590b49750947590b452737032975032507140947590b45273703297503250947590b452739750947570329750325090b45273703232506540527371539460325090b4736487b06340947552738073b67260726371534150415470b370b2703270764071307320 0 11 (193499712311920) box26277_14_gram55 box26277_14_gram56
private theorem box26277_14_gram54_checked : box26277_14_gram54.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box26277_14_gram54_run box26277_14_gram54_left_eq box26277_14_gram54_right_eq box26277_14_gram55_checked box26277_14_gram56_checked

def box26277_14_gram50 : Tree 12 := .split 0 0x0 0 7 (106108074028560) box26277_14_gram51 box26277_14_gram54
private theorem box26277_14_gram50_checked : box26277_14_gram50.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box26277_14_gram50_run box26277_14_gram50_left_eq box26277_14_gram50_right_eq box26277_14_gram51_checked box26277_14_gram54_checked

def box26277_14_gram42 : Tree 12 := .split 3 0x705350415470 0 11 (177670002881334) box26277_14_gram43 box26277_14_gram50
private theorem box26277_14_gram42_checked : box26277_14_gram42.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box26277_14_gram42_run box26277_14_gram42_left_eq box26277_14_gram42_right_eq box26277_14_gram43_checked box26277_14_gram50_checked

def box26277_14_gram28 : Tree 12 := .split 0 0x0 0 7 (80387978032311) box26277_14_gram29 box26277_14_gram42
theorem box26277_14_gram28_checked : box26277_14_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box26277_14_gram28_run box26277_14_gram28_left_eq box26277_14_gram28_right_eq box26277_14_gram29_checked box26277_14_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
