module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_11_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram227_right.bind (run row12112Orientation.signs 14 0x42103210213032102130321021303210213032102130321072302130))).map Grid.toRows)
private def box12112_11_gram321_run0 : Option (Grid 12) := box12112_11_gram321_run0Rows.map Grid.ofRows
private theorem box12112_11_gram321_run0_eq : (box12112_11_gram227_right.bind (run row12112Orientation.signs 14 0x42103210213032102130321021303210213032102130321072302130)) = box12112_11_gram321_run0 := by decide +kernel

private theorem box12112_11_gram321_run : box12112_11_gram227_right.bind (run row12112Orientation.signs 14 0x42103210213032102130321021303210213032102130321072302130) = box12112_11_gram321_run0 :=
  box12112_11_gram321_run0_eq

private def box12112_11_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram321_run0 0 0 3 6 (-34102146468202) false).map Grid.toRows)
private def box12112_11_gram321_left : Option (Grid 12) := box12112_11_gram321_leftRows.map Grid.ofRows
private theorem box12112_11_gram321_left_eq : splitChild? row12112Orientation.signs box12112_11_gram321_run0 0 0 3 6 (-34102146468202) false = box12112_11_gram321_left := by decide +kernel

private def box12112_11_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram321_run0 0 0 3 6 (-34102146468202) true).map Grid.toRows)
private def box12112_11_gram321_right : Option (Grid 12) := box12112_11_gram321_rightRows.map Grid.ofRows
private theorem box12112_11_gram321_right_eq : splitChild? row12112Orientation.signs box12112_11_gram321_run0 0 0 3 6 (-34102146468202) true = box12112_11_gram321_right := by decide +kernel

private theorem box12112_11_gram322_run : box12112_11_gram321_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram321_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram321_left

private def box12112_11_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram321_left 0 0 2 8 (-66143816184665) false).map Grid.toRows)
private def box12112_11_gram322_left : Option (Grid 12) := box12112_11_gram322_leftRows.map Grid.ofRows
private theorem box12112_11_gram322_left_eq : splitChild? row12112Orientation.signs box12112_11_gram321_left 0 0 2 8 (-66143816184665) false = box12112_11_gram322_left := by decide +kernel

private def box12112_11_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram321_left 0 0 2 8 (-66143816184665) true).map Grid.toRows)
private def box12112_11_gram322_right : Option (Grid 12) := box12112_11_gram322_rightRows.map Grid.ofRows
private theorem box12112_11_gram322_right_eq : splitChild? row12112Orientation.signs box12112_11_gram321_left 0 0 2 8 (-66143816184665) true = box12112_11_gram322_right := by decide +kernel

private def box12112_11_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram322_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_11_gram323_run0 : Option (Grid 12) := box12112_11_gram323_run0Rows.map Grid.ofRows
private theorem box12112_11_gram323_run0_eq : (box12112_11_gram322_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_11_gram323_run0 := by decide +kernel

private theorem box12112_11_gram323_run : box12112_11_gram322_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_11_gram323_run0 :=
  box12112_11_gram323_run0_eq

private def box12112_11_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram323_run0 0 0 3 6 (-58093008236573) false).map Grid.toRows)
private def box12112_11_gram323_left : Option (Grid 12) := box12112_11_gram323_leftRows.map Grid.ofRows
private theorem box12112_11_gram323_left_eq : splitChild? row12112Orientation.signs box12112_11_gram323_run0 0 0 3 6 (-58093008236573) false = box12112_11_gram323_left := by decide +kernel

private def box12112_11_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram323_run0 0 0 3 6 (-58093008236573) true).map Grid.toRows)
private def box12112_11_gram323_right : Option (Grid 12) := box12112_11_gram323_rightRows.map Grid.ofRows
private theorem box12112_11_gram323_right_eq : splitChild? row12112Orientation.signs box12112_11_gram323_run0 0 0 3 6 (-58093008236573) true = box12112_11_gram323_right := by decide +kernel

private def box12112_11_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram323_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_11_gram324_run0 : Option (Grid 12) := box12112_11_gram324_run0Rows.map Grid.ofRows
private theorem box12112_11_gram324_run0_eq : (box12112_11_gram323_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_11_gram324_run0 := by decide +kernel

private theorem box12112_11_gram324_run : box12112_11_gram323_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_11_gram324_run0 :=
  box12112_11_gram324_run0_eq

def box12112_11_gram324 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_11_gram324_checked : box12112_11_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram323_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram324_run (by decide +kernel)

private def box12112_11_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram323_right.bind (run row12112Orientation.signs 2 0x92717263))).map Grid.toRows)
private def box12112_11_gram325_run0 : Option (Grid 12) := box12112_11_gram325_run0Rows.map Grid.ofRows
private theorem box12112_11_gram325_run0_eq : (box12112_11_gram323_right.bind (run row12112Orientation.signs 2 0x92717263)) = box12112_11_gram325_run0 := by decide +kernel

private theorem box12112_11_gram325_run : box12112_11_gram323_right.bind (run row12112Orientation.signs 2 0x92717263) = box12112_11_gram325_run0 :=
  box12112_11_gram325_run0_eq

private def box12112_11_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram325_run0 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram325_left : Option (Grid 12) := box12112_11_gram325_leftRows.map Grid.ofRows
private theorem box12112_11_gram325_left_eq : splitChild? row12112Orientation.signs box12112_11_gram325_run0 0 0 2 8 (-89453929917239) false = box12112_11_gram325_left := by decide +kernel

private def box12112_11_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram325_run0 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram325_right : Option (Grid 12) := box12112_11_gram325_rightRows.map Grid.ofRows
private theorem box12112_11_gram325_right_eq : splitChild? row12112Orientation.signs box12112_11_gram325_run0 0 0 2 8 (-89453929917239) true = box12112_11_gram325_right := by decide +kernel

private def box12112_11_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram325_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_11_gram326_run0 : Option (Grid 12) := box12112_11_gram326_run0Rows.map Grid.ofRows
private theorem box12112_11_gram326_run0_eq : (box12112_11_gram325_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_11_gram326_run0 := by decide +kernel

private theorem box12112_11_gram326_run : box12112_11_gram325_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_11_gram326_run0 :=
  box12112_11_gram326_run0_eq

def box12112_11_gram326 : Tree 12 := .close 2 0x82968632
private theorem box12112_11_gram326_checked : box12112_11_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram325_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram326_run (by decide +kernel)

private def box12112_11_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram325_right.bind (run row12112Orientation.signs 12 0x927190719182928686737632703290217283718381328032))).map Grid.toRows)
private def box12112_11_gram327_run0 : Option (Grid 12) := box12112_11_gram327_run0Rows.map Grid.ofRows
private theorem box12112_11_gram327_run0_eq : (box12112_11_gram325_right.bind (run row12112Orientation.signs 12 0x927190719182928686737632703290217283718381328032)) = box12112_11_gram327_run0 := by decide +kernel

private theorem box12112_11_gram327_run : box12112_11_gram325_right.bind (run row12112Orientation.signs 12 0x927190719182928686737632703290217283718381328032) = box12112_11_gram327_run0 :=
  box12112_11_gram327_run0_eq

private def box12112_11_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram327_run0 0 0 3 6 (-46097577352388) false).map Grid.toRows)
private def box12112_11_gram327_left : Option (Grid 12) := box12112_11_gram327_leftRows.map Grid.ofRows
private theorem box12112_11_gram327_left_eq : splitChild? row12112Orientation.signs box12112_11_gram327_run0 0 0 3 6 (-46097577352388) false = box12112_11_gram327_left := by decide +kernel

private def box12112_11_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram327_run0 0 0 3 6 (-46097577352388) true).map Grid.toRows)
private def box12112_11_gram327_right : Option (Grid 12) := box12112_11_gram327_rightRows.map Grid.ofRows
private theorem box12112_11_gram327_right_eq : splitChild? row12112Orientation.signs box12112_11_gram327_run0 0 0 3 6 (-46097577352388) true = box12112_11_gram327_right := by decide +kernel

private def box12112_11_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram327_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_11_gram328_run0 : Option (Grid 12) := box12112_11_gram328_run0Rows.map Grid.ofRows
private theorem box12112_11_gram328_run0_eq : (box12112_11_gram327_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_11_gram328_run0 := by decide +kernel

private theorem box12112_11_gram328_run : box12112_11_gram327_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_11_gram328_run0 :=
  box12112_11_gram328_run0_eq

def box12112_11_gram328 : Tree 12 := .close 2 0x82968632
private theorem box12112_11_gram328_checked : box12112_11_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram327_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram328_run (by decide +kernel)

private def box12112_11_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram327_right.bind (run row12112Orientation.signs 24 0x648384914391438184618690648061988063918290829362906286909286806390628690613092868673906276326032))).map Grid.toRows)
private def box12112_11_gram329_run0 : Option (Grid 12) := box12112_11_gram329_run0Rows.map Grid.ofRows
private theorem box12112_11_gram329_run0_eq : (box12112_11_gram327_right.bind (run row12112Orientation.signs 24 0x648384914391438184618690648061988063918290829362906286909286806390628690613092868673906276326032)) = box12112_11_gram329_run0 := by decide +kernel

private theorem box12112_11_gram329_run : box12112_11_gram327_right.bind (run row12112Orientation.signs 24 0x648384914391438184618690648061988063918290829362906286909286806390628690613092868673906276326032) = box12112_11_gram329_run0 :=
  box12112_11_gram329_run0_eq

def box12112_11_gram329 : Tree 12 := .close 24 0x648384914391438184618690648061988063918290829362906286909286806390628690613092868673906276326032
private theorem box12112_11_gram329_checked : box12112_11_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram327_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram329_run (by decide +kernel)

def box12112_11_gram327 : Tree 12 := .split 12 0x927190719182928686737632703290217283718381328032 3 6 (-46097577352388) box12112_11_gram328 box12112_11_gram329
private theorem box12112_11_gram327_checked : box12112_11_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram325_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram327_run box12112_11_gram327_left_eq box12112_11_gram327_right_eq box12112_11_gram328_checked box12112_11_gram329_checked

def box12112_11_gram325 : Tree 12 := .split 2 0x92717263 2 8 (-89453929917239) box12112_11_gram326 box12112_11_gram327
private theorem box12112_11_gram325_checked : box12112_11_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram323_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram325_run box12112_11_gram325_left_eq box12112_11_gram325_right_eq box12112_11_gram326_checked box12112_11_gram327_checked

def box12112_11_gram323 : Tree 12 := .split 3 0x927172838632 3 6 (-58093008236573) box12112_11_gram324 box12112_11_gram325
private theorem box12112_11_gram323_checked : box12112_11_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram322_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram323_run box12112_11_gram323_left_eq box12112_11_gram323_right_eq box12112_11_gram324_checked box12112_11_gram325_checked

private def box12112_11_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram322_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132))).map Grid.toRows)
private def box12112_11_gram330_run0 : Option (Grid 12) := box12112_11_gram330_run0Rows.map Grid.ofRows
private theorem box12112_11_gram330_run0_eq : (box12112_11_gram322_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132)) = box12112_11_gram330_run0 := by decide +kernel

private theorem box12112_11_gram330_run : box12112_11_gram322_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132) = box12112_11_gram330_run0 :=
  box12112_11_gram330_run0_eq

def box12112_11_gram330 : Tree 12 := .close 6 0x432142854381842142858132
private theorem box12112_11_gram330_checked : box12112_11_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram322_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram330_run (by decide +kernel)

def box12112_11_gram322 : Tree 12 := .split 0 0x0 2 8 (-66143816184665) box12112_11_gram323 box12112_11_gram330
private theorem box12112_11_gram322_checked : box12112_11_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram321_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram322_run box12112_11_gram322_left_eq box12112_11_gram322_right_eq box12112_11_gram323_checked box12112_11_gram330_checked

private def box12112_11_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram321_right.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_11_gram331_run0 : Option (Grid 12) := box12112_11_gram331_run0Rows.map Grid.ofRows
private theorem box12112_11_gram331_run0_eq : (box12112_11_gram321_right.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_11_gram331_run0 := by decide +kernel

private theorem box12112_11_gram331_run : box12112_11_gram321_right.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_11_gram331_run0 :=
  box12112_11_gram331_run0_eq

private def box12112_11_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram331_run0 0 0 2 8 (-66143816184665) false).map Grid.toRows)
private def box12112_11_gram331_left : Option (Grid 12) := box12112_11_gram331_leftRows.map Grid.ofRows
private theorem box12112_11_gram331_left_eq : splitChild? row12112Orientation.signs box12112_11_gram331_run0 0 0 2 8 (-66143816184665) false = box12112_11_gram331_left := by decide +kernel

private def box12112_11_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram331_run0 0 0 2 8 (-66143816184665) true).map Grid.toRows)
private def box12112_11_gram331_right : Option (Grid 12) := box12112_11_gram331_rightRows.map Grid.ofRows
private theorem box12112_11_gram331_right_eq : splitChild? row12112Orientation.signs box12112_11_gram331_run0 0 0 2 8 (-66143816184665) true = box12112_11_gram331_right := by decide +kernel

private def box12112_11_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram331_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_11_gram332_run0 : Option (Grid 12) := box12112_11_gram332_run0Rows.map Grid.ofRows
private theorem box12112_11_gram332_run0_eq : (box12112_11_gram331_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_11_gram332_run0 := by decide +kernel

private theorem box12112_11_gram332_run : box12112_11_gram331_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_11_gram332_run0 :=
  box12112_11_gram332_run0_eq

private def box12112_11_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram332_run0 0 0 3 6 (-10111284699831) false).map Grid.toRows)
private def box12112_11_gram332_left : Option (Grid 12) := box12112_11_gram332_leftRows.map Grid.ofRows
private theorem box12112_11_gram332_left_eq : splitChild? row12112Orientation.signs box12112_11_gram332_run0 0 0 3 6 (-10111284699831) false = box12112_11_gram332_left := by decide +kernel

private def box12112_11_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram332_run0 0 0 3 6 (-10111284699831) true).map Grid.toRows)
private def box12112_11_gram332_right : Option (Grid 12) := box12112_11_gram332_rightRows.map Grid.ofRows
private theorem box12112_11_gram332_right_eq : splitChild? row12112Orientation.signs box12112_11_gram332_run0 0 0 3 6 (-10111284699831) true = box12112_11_gram332_right := by decide +kernel

private def box12112_11_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram332_left.bind (run row12112Orientation.signs 4 0x9362906260326130))).map Grid.toRows)
private def box12112_11_gram333_run0 : Option (Grid 12) := box12112_11_gram333_run0Rows.map Grid.ofRows
private theorem box12112_11_gram333_run0_eq : (box12112_11_gram332_left.bind (run row12112Orientation.signs 4 0x9362906260326130)) = box12112_11_gram333_run0 := by decide +kernel

private theorem box12112_11_gram333_run : box12112_11_gram332_left.bind (run row12112Orientation.signs 4 0x9362906260326130) = box12112_11_gram333_run0 :=
  box12112_11_gram333_run0_eq

private def box12112_11_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram333_run0 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram333_left : Option (Grid 12) := box12112_11_gram333_leftRows.map Grid.ofRows
private theorem box12112_11_gram333_left_eq : splitChild? row12112Orientation.signs box12112_11_gram333_run0 0 0 2 8 (-89453929917239) false = box12112_11_gram333_left := by decide +kernel

private def box12112_11_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram333_run0 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram333_right : Option (Grid 12) := box12112_11_gram333_rightRows.map Grid.ofRows
private theorem box12112_11_gram333_right_eq : splitChild? row12112Orientation.signs box12112_11_gram333_run0 0 0 2 8 (-89453929917239) true = box12112_11_gram333_right := by decide +kernel

private def box12112_11_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram333_left.bind (run row12112Orientation.signs 8 0x82968632829692717283918386328132))).map Grid.toRows)
private def box12112_11_gram334_run0 : Option (Grid 12) := box12112_11_gram334_run0Rows.map Grid.ofRows
private theorem box12112_11_gram334_run0_eq : (box12112_11_gram333_left.bind (run row12112Orientation.signs 8 0x82968632829692717283918386328132)) = box12112_11_gram334_run0 := by decide +kernel

private theorem box12112_11_gram334_run : box12112_11_gram333_left.bind (run row12112Orientation.signs 8 0x82968632829692717283918386328132) = box12112_11_gram334_run0 :=
  box12112_11_gram334_run0_eq

def box12112_11_gram334 : Tree 12 := .close 8 0x82968632829692717283918386328132
private theorem box12112_11_gram334_checked : box12112_11_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram333_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram334_run (by decide +kernel)

private def box12112_11_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram333_right.bind (run row12112Orientation.signs 13 0x86909071b1658673763270329271728371839182518281328032))).map Grid.toRows)
private def box12112_11_gram335_run0 : Option (Grid 12) := box12112_11_gram335_run0Rows.map Grid.ofRows
private theorem box12112_11_gram335_run0_eq : (box12112_11_gram333_right.bind (run row12112Orientation.signs 13 0x86909071b1658673763270329271728371839182518281328032)) = box12112_11_gram335_run0 := by decide +kernel

private theorem box12112_11_gram335_run : box12112_11_gram333_right.bind (run row12112Orientation.signs 13 0x86909071b1658673763270329271728371839182518281328032) = box12112_11_gram335_run0 :=
  box12112_11_gram335_run0_eq

private def box12112_11_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram335_run0 0 0 3 6 (-22106715584017) false).map Grid.toRows)
private def box12112_11_gram335_left : Option (Grid 12) := box12112_11_gram335_leftRows.map Grid.ofRows
private theorem box12112_11_gram335_left_eq : splitChild? row12112Orientation.signs box12112_11_gram335_run0 0 0 3 6 (-22106715584017) false = box12112_11_gram335_left := by decide +kernel

private def box12112_11_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram335_run0 0 0 3 6 (-22106715584017) true).map Grid.toRows)
private def box12112_11_gram335_right : Option (Grid 12) := box12112_11_gram335_rightRows.map Grid.ofRows
private theorem box12112_11_gram335_right_eq : splitChild? row12112Orientation.signs box12112_11_gram335_run0 0 0 3 6 (-22106715584017) true = box12112_11_gram335_right := by decide +kernel

private def box12112_11_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram335_left.bind (run row12112Orientation.signs 32 0xa0848461a821869064808163806384919071a25190318690a19461949182936290626480928686909063806393628690928680639071869090639182936292868063863261326032))).map Grid.toRows)
private def box12112_11_gram336_run0 : Option (Grid 12) := box12112_11_gram336_run0Rows.map Grid.ofRows
private theorem box12112_11_gram336_run0_eq : (box12112_11_gram335_left.bind (run row12112Orientation.signs 32 0xa0848461a821869064808163806384919071a25190318690a19461949182936290626480928686909063806393628690928680639071869090639182936292868063863261326032)) = box12112_11_gram336_run0 := by decide +kernel

private def box12112_11_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram336_run0.bind (run row12112Orientation.signs 4 0xa0848461a8218690))).map Grid.toRows)
private def box12112_11_gram336_run32 : Option (Grid 12) := box12112_11_gram336_run32Rows.map Grid.ofRows
private theorem box12112_11_gram336_run32_eq : (box12112_11_gram336_run0.bind (run row12112Orientation.signs 4 0xa0848461a8218690)) = box12112_11_gram336_run32 := by decide +kernel

private theorem box12112_11_gram336_run : box12112_11_gram335_left.bind (run row12112Orientation.signs 36 0xa0848461a821869064808163806384919071a25190318690a19461949182936290626480928686909063806393628690928680639071869090639182936292868063863261326032) = box12112_11_gram336_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xa0848461a821869064808163806384919071a25190318690a19461949182936290626480928686909063806393628690928680639071869090639182936292868063863261326032 box12112_11_gram336_run0_eq (box12112_11_gram336_run32_eq)

def box12112_11_gram336 : Tree 12 := .close 36 0xa0848461a821869064808163806384919071a25190318690a19461949182936290626480928686909063806393628690928680639071869090639182936292868063863261326032
private theorem box12112_11_gram336_checked : box12112_11_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram335_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram336_run (by decide +kernel)

private def box12112_11_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram335_right.bind (run row12112Orientation.signs 15 0xb263b372b263b3726194b263b3726480b276768380638632653261326032))).map Grid.toRows)
private def box12112_11_gram337_run0 : Option (Grid 12) := box12112_11_gram337_run0Rows.map Grid.ofRows
private theorem box12112_11_gram337_run0_eq : (box12112_11_gram335_right.bind (run row12112Orientation.signs 15 0xb263b372b263b3726194b263b3726480b276768380638632653261326032)) = box12112_11_gram337_run0 := by decide +kernel

private theorem box12112_11_gram337_run : box12112_11_gram335_right.bind (run row12112Orientation.signs 15 0xb263b372b263b3726194b263b3726480b276768380638632653261326032) = box12112_11_gram337_run0 :=
  box12112_11_gram337_run0_eq

private def box12112_11_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram337_run0 0 0 2 8 (-77798873050952) false).map Grid.toRows)
private def box12112_11_gram337_left : Option (Grid 12) := box12112_11_gram337_leftRows.map Grid.ofRows
private theorem box12112_11_gram337_left_eq : splitChild? row12112Orientation.signs box12112_11_gram337_run0 0 0 2 8 (-77798873050952) false = box12112_11_gram337_left := by decide +kernel

private def box12112_11_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram337_run0 0 0 2 8 (-77798873050952) true).map Grid.toRows)
private def box12112_11_gram337_right : Option (Grid 12) := box12112_11_gram337_rightRows.map Grid.ofRows
private theorem box12112_11_gram337_right_eq : splitChild? row12112Orientation.signs box12112_11_gram337_run0 0 0 2 8 (-77798873050952) true = box12112_11_gram337_right := by decide +kernel

private def box12112_11_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram337_left.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b263a9829182b3729271a2519286a19472837183b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_11_gram338_run0 : Option (Grid 12) := box12112_11_gram338_run0Rows.map Grid.ofRows
private theorem box12112_11_gram338_run0_eq : (box12112_11_gram337_left.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b263a9829182b3729271a2519286a19472837183b2636582538291825182b37286328132)) = box12112_11_gram338_run0 := by decide +kernel

private theorem box12112_11_gram338_run : box12112_11_gram337_left.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b263a9829182b3729271a2519286a19472837183b2636582538291825182b37286328132) = box12112_11_gram338_run0 :=
  box12112_11_gram338_run0_eq

def box12112_11_gram338 : Tree 12 := .close 22 0x21b7b1a5a194b563b263a9829182b3729271a2519286a19472837183b2636582538291825182b37286328132
private theorem box12112_11_gram338_checked : box12112_11_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram337_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram338_run (by decide +kernel)

private def box12112_11_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram337_right.bind (run row12112Orientation.signs 6 0x918491828461928686328132))).map Grid.toRows)
private def box12112_11_gram339_run0 : Option (Grid 12) := box12112_11_gram339_run0Rows.map Grid.ofRows
private theorem box12112_11_gram339_run0_eq : (box12112_11_gram337_right.bind (run row12112Orientation.signs 6 0x918491828461928686328132)) = box12112_11_gram339_run0 := by decide +kernel

private theorem box12112_11_gram339_run : box12112_11_gram337_right.bind (run row12112Orientation.signs 6 0x918491828461928686328132) = box12112_11_gram339_run0 :=
  box12112_11_gram339_run0_eq

def box12112_11_gram339 : Tree 12 := .close 6 0x918491828461928686328132
private theorem box12112_11_gram339_checked : box12112_11_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram337_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram339_run (by decide +kernel)

def box12112_11_gram337 : Tree 12 := .split 15 0xb263b372b263b3726194b263b3726480b276768380638632653261326032 2 8 (-77798873050952) box12112_11_gram338 box12112_11_gram339
private theorem box12112_11_gram337_checked : box12112_11_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram335_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram337_run box12112_11_gram337_left_eq box12112_11_gram337_right_eq box12112_11_gram338_checked box12112_11_gram339_checked

def box12112_11_gram335 : Tree 12 := .split 13 0x86909071b1658673763270329271728371839182518281328032 3 6 (-22106715584017) box12112_11_gram336 box12112_11_gram337
private theorem box12112_11_gram335_checked : box12112_11_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram333_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram335_run box12112_11_gram335_left_eq box12112_11_gram335_right_eq box12112_11_gram336_checked box12112_11_gram337_checked

def box12112_11_gram333 : Tree 12 := .split 4 0x9362906260326130 2 8 (-89453929917239) box12112_11_gram334 box12112_11_gram335
private theorem box12112_11_gram333_checked : box12112_11_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram332_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram333_run box12112_11_gram333_left_eq box12112_11_gram333_right_eq box12112_11_gram334_checked box12112_11_gram335_checked

private def box12112_11_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram332_right.bind (run row12112Orientation.signs 2 0xb1626130))).map Grid.toRows)
private def box12112_11_gram340_run0 : Option (Grid 12) := box12112_11_gram340_run0Rows.map Grid.ofRows
private theorem box12112_11_gram340_run0_eq : (box12112_11_gram332_right.bind (run row12112Orientation.signs 2 0xb1626130)) = box12112_11_gram340_run0 := by decide +kernel

private theorem box12112_11_gram340_run : box12112_11_gram332_right.bind (run row12112Orientation.signs 2 0xb1626130) = box12112_11_gram340_run0 :=
  box12112_11_gram340_run0_eq

private def box12112_11_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram340_run0 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram340_left : Option (Grid 12) := box12112_11_gram340_leftRows.map Grid.ofRows
private theorem box12112_11_gram340_left_eq : splitChild? row12112Orientation.signs box12112_11_gram340_run0 0 0 2 8 (-89453929917239) false = box12112_11_gram340_left := by decide +kernel

private def box12112_11_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram340_run0 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram340_right : Option (Grid 12) := box12112_11_gram340_rightRows.map Grid.ofRows
private theorem box12112_11_gram340_right_eq : splitChild? row12112Orientation.signs box12112_11_gram340_run0 0 0 2 8 (-89453929917239) true = box12112_11_gram340_right := by decide +kernel

private def box12112_11_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram340_left.bind (run row12112Orientation.signs 5 0x90217683728386328132))).map Grid.toRows)
private def box12112_11_gram341_run0 : Option (Grid 12) := box12112_11_gram341_run0Rows.map Grid.ofRows
private theorem box12112_11_gram341_run0_eq : (box12112_11_gram340_left.bind (run row12112Orientation.signs 5 0x90217683728386328132)) = box12112_11_gram341_run0 := by decide +kernel

private theorem box12112_11_gram341_run : box12112_11_gram340_left.bind (run row12112Orientation.signs 5 0x90217683728386328132) = box12112_11_gram341_run0 :=
  box12112_11_gram341_run0_eq

private def box12112_11_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram341_run0 0 0 3 6 (1884146184354) false).map Grid.toRows)
private def box12112_11_gram341_left : Option (Grid 12) := box12112_11_gram341_leftRows.map Grid.ofRows
private theorem box12112_11_gram341_left_eq : splitChild? row12112Orientation.signs box12112_11_gram341_run0 0 0 3 6 (1884146184354) false = box12112_11_gram341_left := by decide +kernel

private def box12112_11_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram341_run0 0 0 3 6 (1884146184354) true).map Grid.toRows)
private def box12112_11_gram341_right : Option (Grid 12) := box12112_11_gram341_rightRows.map Grid.ofRows
private theorem box12112_11_gram341_right_eq : splitChild? row12112Orientation.signs box12112_11_gram341_run0 0 0 3 6 (1884146184354) true = box12112_11_gram341_right := by decide +kernel

private def box12112_11_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram341_left.bind (run row12112Orientation.signs 32 0x864186908490648061306198609890869183816380639082936284919271907190318690928691837183816390639362869092868063907186907063927190717683918386739063706393628632763261326032))).map Grid.toRows)
private def box12112_11_gram342_run0 : Option (Grid 12) := box12112_11_gram342_run0Rows.map Grid.ofRows
private theorem box12112_11_gram342_run0_eq : (box12112_11_gram341_left.bind (run row12112Orientation.signs 32 0x864186908490648061306198609890869183816380639082936284919271907190318690928691837183816390639362869092868063907186907063927190717683918386739063706393628632763261326032)) = box12112_11_gram342_run0 := by decide +kernel

private def box12112_11_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram342_run0.bind (run row12112Orientation.signs 10 0x8641869084906480613061986098908691838163))).map Grid.toRows)
private def box12112_11_gram342_run32 : Option (Grid 12) := box12112_11_gram342_run32Rows.map Grid.ofRows
private theorem box12112_11_gram342_run32_eq : (box12112_11_gram342_run0.bind (run row12112Orientation.signs 10 0x8641869084906480613061986098908691838163)) = box12112_11_gram342_run32 := by decide +kernel

private theorem box12112_11_gram342_run : box12112_11_gram341_left.bind (run row12112Orientation.signs 42 0x864186908490648061306198609890869183816380639082936284919271907190318690928691837183816390639362869092868063907186907063927190717683918386739063706393628632763261326032) = box12112_11_gram342_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x864186908490648061306198609890869183816380639082936284919271907190318690928691837183816390639362869092868063907186907063927190717683918386739063706393628632763261326032 box12112_11_gram342_run0_eq (box12112_11_gram342_run32_eq)

def box12112_11_gram342 : Tree 12 := .close 42 0x864186908490648061306198609890869183816380639082936284919271907190318690928691837183816390639362869092868063907186907063927190717683918386739063706393628632763261326032
private theorem box12112_11_gram342_checked : box12112_11_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram341_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram342_run (by decide +kernel)

private def box12112_11_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram341_right.bind (run row12112Orientation.signs 32 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b26372638063b372713286907683b2637263906380639362927190718690b37676837132907186909183718372638163906380639362927186908130768372638063869076838063907186909063706390717683918386737063936261326032))).map Grid.toRows)
private def box12112_11_gram343_run0 : Option (Grid 12) := box12112_11_gram343_run0Rows.map Grid.ofRows
private theorem box12112_11_gram343_run0_eq : (box12112_11_gram341_right.bind (run row12112Orientation.signs 32 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b26372638063b372713286907683b2637263906380639362927190718690b37676837132907186909183718372638163906380639362927186908130768372638063869076838063907186909063706390717683918386737063936261326032)) = box12112_11_gram343_run0 := by decide +kernel

private def box12112_11_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram343_run0.bind (run row12112Orientation.signs 32 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b26372638063b372713286907683b2637263906380639362927190718690b376))).map Grid.toRows)
private def box12112_11_gram343_run32 : Option (Grid 12) := box12112_11_gram343_run32Rows.map Grid.ofRows
private theorem box12112_11_gram343_run32_eq : (box12112_11_gram343_run0.bind (run row12112Orientation.signs 32 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b26372638063b372713286907683b2637263906380639362927190718690b376)) = box12112_11_gram343_run32 := by decide +kernel

private def box12112_11_gram343_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram343_run32.bind (run row12112Orientation.signs 22 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b26372638063))).map Grid.toRows)
private def box12112_11_gram343_run64 : Option (Grid 12) := box12112_11_gram343_run64Rows.map Grid.ofRows
private theorem box12112_11_gram343_run64_eq : (box12112_11_gram343_run32.bind (run row12112Orientation.signs 22 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b26372638063)) = box12112_11_gram343_run64 := by decide +kernel

private theorem box12112_11_gram343_run : box12112_11_gram341_right.bind (run row12112Orientation.signs 86 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b26372638063b372713286907683b2637263906380639362927190718690b37676837132907186909183718372638163906380639362927186908130768372638063869076838063907186909063706390717683918386737063936261326032) = box12112_11_gram343_run64 :=
  run_from_eq row12112Orientation.signs 32 54 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b26372638063b372713286907683b2637263906380639362927190718690b37676837132907186909183718372638163906380639362927186908130768372638063869076838063907186909063706390717683918386737063936261326032 box12112_11_gram343_run0_eq (run_from_eq row12112Orientation.signs 32 22 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b26372638063b372713286907683b2637263906380639362927190718690b376 box12112_11_gram343_run32_eq (box12112_11_gram343_run64_eq))

private def box12112_11_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram343_run64 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram343_left : Option (Grid 12) := box12112_11_gram343_leftRows.map Grid.ofRows
private theorem box12112_11_gram343_left_eq : splitChild? row12112Orientation.signs box12112_11_gram343_run64 0 0 2 8 (-101108986783526) false = box12112_11_gram343_left := by decide +kernel

private def box12112_11_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram343_run64 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram343_right : Option (Grid 12) := box12112_11_gram343_rightRows.map Grid.ofRows
private theorem box12112_11_gram343_right_eq : splitChild? row12112Orientation.signs box12112_11_gram343_run64 0 0 2 8 (-101108986783526) true = box12112_11_gram343_right := by decide +kernel

private def box12112_11_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram343_left.bind (run row12112Orientation.signs 15 0x986286329271869082969286906572839183958265825082956286328132))).map Grid.toRows)
private def box12112_11_gram344_run0 : Option (Grid 12) := box12112_11_gram344_run0Rows.map Grid.ofRows
private theorem box12112_11_gram344_run0_eq : (box12112_11_gram343_left.bind (run row12112Orientation.signs 15 0x986286329271869082969286906572839183958265825082956286328132)) = box12112_11_gram344_run0 := by decide +kernel

private theorem box12112_11_gram344_run : box12112_11_gram343_left.bind (run row12112Orientation.signs 15 0x986286329271869082969286906572839183958265825082956286328132) = box12112_11_gram344_run0 :=
  box12112_11_gram344_run0_eq

def box12112_11_gram344 : Tree 12 := .close 15 0x986286329271869082969286906572839183958265825082956286328132
private theorem box12112_11_gram344_checked : box12112_11_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram343_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram344_run (by decide +kernel)

private def box12112_11_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram343_right.bind (run row12112Orientation.signs 28 0x817371b272b1b271b1a5a1949183b563b2636582b372b17293628690928672837183b26390638063938253825182b3728132927190718690))).map Grid.toRows)
private def box12112_11_gram345_run0 : Option (Grid 12) := box12112_11_gram345_run0Rows.map Grid.ofRows
private theorem box12112_11_gram345_run0_eq : (box12112_11_gram343_right.bind (run row12112Orientation.signs 28 0x817371b272b1b271b1a5a1949183b563b2636582b372b17293628690928672837183b26390638063938253825182b3728132927190718690)) = box12112_11_gram345_run0 := by decide +kernel

private theorem box12112_11_gram345_run : box12112_11_gram343_right.bind (run row12112Orientation.signs 28 0x817371b272b1b271b1a5a1949183b563b2636582b372b17293628690928672837183b26390638063938253825182b3728132927190718690) = box12112_11_gram345_run0 :=
  box12112_11_gram345_run0_eq

def box12112_11_gram345 : Tree 12 := .close 28 0x817371b272b1b271b1a5a1949183b563b2636582b372b17293628690928672837183b26390638063938253825182b3728132927190718690
private theorem box12112_11_gram345_checked : box12112_11_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram343_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram345_run (by decide +kernel)

def box12112_11_gram343 : Tree 12 := .split 86 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b26372638063b372713286907683b2637263906380639362927190718690b37676837132907186909183718372638163906380639362927186908130768372638063869076838063907186909063706390717683918386737063936261326032 2 8 (-101108986783526) box12112_11_gram344 box12112_11_gram345
private theorem box12112_11_gram343_checked : box12112_11_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram341_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram343_run box12112_11_gram343_left_eq box12112_11_gram343_right_eq box12112_11_gram344_checked box12112_11_gram345_checked

def box12112_11_gram341 : Tree 12 := .split 5 0x90217683728386328132 3 6 (1884146184354) box12112_11_gram342 box12112_11_gram343
private theorem box12112_11_gram341_checked : box12112_11_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram340_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram341_run box12112_11_gram341_left_eq box12112_11_gram341_right_eq box12112_11_gram342_checked box12112_11_gram343_checked

private def box12112_11_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram340_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b37286328673b2637632428572838132))).map Grid.toRows)
private def box12112_11_gram346_run0 : Option (Grid 12) := box12112_11_gram346_run0Rows.map Grid.ofRows
private theorem box12112_11_gram346_run0_eq : (box12112_11_gram340_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b37286328673b2637632428572838132)) = box12112_11_gram346_run0 := by decide +kernel

private theorem box12112_11_gram346_run : box12112_11_gram340_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b37286328673b2637632428572838132) = box12112_11_gram346_run0 :=
  box12112_11_gram346_run0_eq

private def box12112_11_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram346_run0 0 0 3 6 (1884146184354) false).map Grid.toRows)
private def box12112_11_gram346_left : Option (Grid 12) := box12112_11_gram346_leftRows.map Grid.ofRows
private theorem box12112_11_gram346_left_eq : splitChild? row12112Orientation.signs box12112_11_gram346_run0 0 0 3 6 (1884146184354) false = box12112_11_gram346_left := by decide +kernel

private def box12112_11_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram346_run0 0 0 3 6 (1884146184354) true).map Grid.toRows)
private def box12112_11_gram346_right : Option (Grid 12) := box12112_11_gram346_rightRows.map Grid.ofRows
private theorem box12112_11_gram346_right_eq : splitChild? row12112Orientation.signs box12112_11_gram346_run0 0 0 3 6 (1884146184354) true = box12112_11_gram346_right := by decide +kernel

private def box12112_11_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram346_left.bind (run row12112Orientation.signs 27 0xb387b8738673b863b38776b3b873b863b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b372b2636532))).map Grid.toRows)
private def box12112_11_gram347_run0 : Option (Grid 12) := box12112_11_gram347_run0Rows.map Grid.ofRows
private theorem box12112_11_gram347_run0_eq : (box12112_11_gram346_left.bind (run row12112Orientation.signs 27 0xb387b8738673b863b38776b3b873b863b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b372b2636532)) = box12112_11_gram347_run0 := by decide +kernel

private theorem box12112_11_gram347_run : box12112_11_gram346_left.bind (run row12112Orientation.signs 27 0xb387b8738673b863b38776b3b873b863b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b372b2636532) = box12112_11_gram347_run0 :=
  box12112_11_gram347_run0_eq

private def box12112_11_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram347_run0 0 0 2 8 (-77798873050952) false).map Grid.toRows)
private def box12112_11_gram347_left : Option (Grid 12) := box12112_11_gram347_leftRows.map Grid.ofRows
private theorem box12112_11_gram347_left_eq : splitChild? row12112Orientation.signs box12112_11_gram347_run0 0 0 2 8 (-77798873050952) false = box12112_11_gram347_left := by decide +kernel

private def box12112_11_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram347_run0 0 0 2 8 (-77798873050952) true).map Grid.toRows)
private def box12112_11_gram347_right : Option (Grid 12) := box12112_11_gram347_rightRows.map Grid.ofRows
private theorem box12112_11_gram347_right_eq : splitChild? row12112Orientation.signs box12112_11_gram347_run0 0 0 2 8 (-77798873050952) true = box12112_11_gram347_right := by decide +kernel

private def box12112_11_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram347_left.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947183b56365825382918251828132))).map Grid.toRows)
private def box12112_11_gram348_run0 : Option (Grid 12) := box12112_11_gram348_run0Rows.map Grid.ofRows
private theorem box12112_11_gram348_run0_eq : (box12112_11_gram347_left.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947183b56365825382918251828132)) = box12112_11_gram348_run0 := by decide +kernel

private theorem box12112_11_gram348_run : box12112_11_gram347_left.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947183b56365825382918251828132) = box12112_11_gram348_run0 :=
  box12112_11_gram348_run0_eq

def box12112_11_gram348 : Tree 12 := .close 10 0x21b7b1a5a1947183b56365825382918251828132
private theorem box12112_11_gram348_checked : box12112_11_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram347_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram348_run (by decide +kernel)

private def box12112_11_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram347_right.bind (run row12112Orientation.signs 19 0xb273b2637263b321b387b1a5a1947283b873b863b563b26365825382918251828632b1328132))).map Grid.toRows)
private def box12112_11_gram349_run0 : Option (Grid 12) := box12112_11_gram349_run0Rows.map Grid.ofRows
private theorem box12112_11_gram349_run0_eq : (box12112_11_gram347_right.bind (run row12112Orientation.signs 19 0xb273b2637263b321b387b1a5a1947283b873b863b563b26365825382918251828632b1328132)) = box12112_11_gram349_run0 := by decide +kernel

private theorem box12112_11_gram349_run : box12112_11_gram347_right.bind (run row12112Orientation.signs 19 0xb273b2637263b321b387b1a5a1947283b873b863b563b26365825382918251828632b1328132) = box12112_11_gram349_run0 :=
  box12112_11_gram349_run0_eq

def box12112_11_gram349 : Tree 12 := .close 19 0xb273b2637263b321b387b1a5a1947283b873b863b563b26365825382918251828632b1328132
private theorem box12112_11_gram349_checked : box12112_11_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram347_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram349_run (by decide +kernel)

def box12112_11_gram347 : Tree 12 := .split 27 0xb387b8738673b863b38776b3b873b863b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b372b2636532 2 8 (-77798873050952) box12112_11_gram348 box12112_11_gram349
private theorem box12112_11_gram347_checked : box12112_11_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram346_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram347_run box12112_11_gram347_left_eq box12112_11_gram347_right_eq box12112_11_gram348_checked box12112_11_gram349_checked

private def box12112_11_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram346_right.bind (run row12112Orientation.signs 29 0x63216194918264804031806343b2b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37286326032))).map Grid.toRows)
private def box12112_11_gram350_run0 : Option (Grid 12) := box12112_11_gram350_run0Rows.map Grid.ofRows
private theorem box12112_11_gram350_run0_eq : (box12112_11_gram346_right.bind (run row12112Orientation.signs 29 0x63216194918264804031806343b2b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37286326032)) = box12112_11_gram350_run0 := by decide +kernel

private theorem box12112_11_gram350_run : box12112_11_gram346_right.bind (run row12112Orientation.signs 29 0x63216194918264804031806343b2b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37286326032) = box12112_11_gram350_run0 :=
  box12112_11_gram350_run0_eq

def box12112_11_gram350 : Tree 12 := .close 29 0x63216194918264804031806343b2b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37286326032
private theorem box12112_11_gram350_checked : box12112_11_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram346_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram350_run (by decide +kernel)

def box12112_11_gram346 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b37286328673b2637632428572838132 3 6 (1884146184354) box12112_11_gram347 box12112_11_gram350
private theorem box12112_11_gram346_checked : box12112_11_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram340_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram346_run box12112_11_gram346_left_eq box12112_11_gram346_right_eq box12112_11_gram347_checked box12112_11_gram350_checked

def box12112_11_gram340 : Tree 12 := .split 2 0xb1626130 2 8 (-89453929917239) box12112_11_gram341 box12112_11_gram346
private theorem box12112_11_gram340_checked : box12112_11_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram332_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram340_run box12112_11_gram340_left_eq box12112_11_gram340_right_eq box12112_11_gram341_checked box12112_11_gram346_checked

def box12112_11_gram332 : Tree 12 := .split 2 0x92717283 3 6 (-10111284699831) box12112_11_gram333 box12112_11_gram340
private theorem box12112_11_gram332_checked : box12112_11_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram331_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram332_run box12112_11_gram332_left_eq box12112_11_gram332_right_eq box12112_11_gram333_checked box12112_11_gram340_checked

private def box12112_11_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram331_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132))).map Grid.toRows)
private def box12112_11_gram351_run0 : Option (Grid 12) := box12112_11_gram351_run0Rows.map Grid.ofRows
private theorem box12112_11_gram351_run0_eq : (box12112_11_gram331_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132)) = box12112_11_gram351_run0 := by decide +kernel

private theorem box12112_11_gram351_run : box12112_11_gram331_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132) = box12112_11_gram351_run0 :=
  box12112_11_gram351_run0_eq

def box12112_11_gram351 : Tree 12 := .close 9 0x432043984285936292718421428572838132
private theorem box12112_11_gram351_checked : box12112_11_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram331_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram351_run (by decide +kernel)

def box12112_11_gram331 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-66143816184665) box12112_11_gram332 box12112_11_gram351
private theorem box12112_11_gram331_checked : box12112_11_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram321_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram331_run box12112_11_gram331_left_eq box12112_11_gram331_right_eq box12112_11_gram332_checked box12112_11_gram351_checked

def box12112_11_gram321 : Tree 12 := .split 14 0x42103210213032102130321021303210213032102130321072302130 3 6 (-34102146468202) box12112_11_gram322 box12112_11_gram331
theorem box12112_11_gram321_checked : box12112_11_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram227_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram321_run box12112_11_gram321_left_eq box12112_11_gram321_right_eq box12112_11_gram322_checked box12112_11_gram331_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
