module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_12_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram237_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213032102130321072302130))).map Grid.toRows)
private def box12112_12_gram331_run0 : Option (Grid 12) := box12112_12_gram331_run0Rows.map Grid.ofRows
private theorem box12112_12_gram331_run0_eq : (box12112_12_gram237_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213032102130321072302130)) = box12112_12_gram331_run0 := by decide +kernel

private theorem box12112_12_gram331_run : box12112_12_gram237_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213032102130321072302130) = box12112_12_gram331_run0 :=
  box12112_12_gram331_run0_eq

private def box12112_12_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram331_run0 0 0 3 6 (-33638623846308) false).map Grid.toRows)
private def box12112_12_gram331_left : Option (Grid 12) := box12112_12_gram331_leftRows.map Grid.ofRows
private theorem box12112_12_gram331_left_eq : splitChild? row12112Orientation.signs box12112_12_gram331_run0 0 0 3 6 (-33638623846308) false = box12112_12_gram331_left := by decide +kernel

private def box12112_12_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram331_run0 0 0 3 6 (-33638623846308) true).map Grid.toRows)
private def box12112_12_gram331_right : Option (Grid 12) := box12112_12_gram331_rightRows.map Grid.ofRows
private theorem box12112_12_gram331_right_eq : splitChild? row12112Orientation.signs box12112_12_gram331_run0 0 0 3 6 (-33638623846308) true = box12112_12_gram331_right := by decide +kernel

private theorem box12112_12_gram332_run : box12112_12_gram331_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram331_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram331_left

private def box12112_12_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram331_left 0 0 2 8 (-66595385197878) false).map Grid.toRows)
private def box12112_12_gram332_left : Option (Grid 12) := box12112_12_gram332_leftRows.map Grid.ofRows
private theorem box12112_12_gram332_left_eq : splitChild? row12112Orientation.signs box12112_12_gram331_left 0 0 2 8 (-66595385197878) false = box12112_12_gram332_left := by decide +kernel

private def box12112_12_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram331_left 0 0 2 8 (-66595385197878) true).map Grid.toRows)
private def box12112_12_gram332_right : Option (Grid 12) := box12112_12_gram332_rightRows.map Grid.ofRows
private theorem box12112_12_gram332_right_eq : splitChild? row12112Orientation.signs box12112_12_gram331_left 0 0 2 8 (-66595385197878) true = box12112_12_gram332_right := by decide +kernel

private def box12112_12_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram332_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_12_gram333_run0 : Option (Grid 12) := box12112_12_gram333_run0Rows.map Grid.ofRows
private theorem box12112_12_gram333_run0_eq : (box12112_12_gram332_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_12_gram333_run0 := by decide +kernel

private theorem box12112_12_gram333_run : box12112_12_gram332_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_12_gram333_run0 :=
  box12112_12_gram333_run0_eq

private def box12112_12_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram333_run0 0 0 3 6 (-57601569473329) false).map Grid.toRows)
private def box12112_12_gram333_left : Option (Grid 12) := box12112_12_gram333_leftRows.map Grid.ofRows
private theorem box12112_12_gram333_left_eq : splitChild? row12112Orientation.signs box12112_12_gram333_run0 0 0 3 6 (-57601569473329) false = box12112_12_gram333_left := by decide +kernel

private def box12112_12_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram333_run0 0 0 3 6 (-57601569473329) true).map Grid.toRows)
private def box12112_12_gram333_right : Option (Grid 12) := box12112_12_gram333_rightRows.map Grid.ofRows
private theorem box12112_12_gram333_right_eq : splitChild? row12112Orientation.signs box12112_12_gram333_run0 0 0 3 6 (-57601569473329) true = box12112_12_gram333_right := by decide +kernel

private def box12112_12_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram333_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_12_gram334_run0 : Option (Grid 12) := box12112_12_gram334_run0Rows.map Grid.ofRows
private theorem box12112_12_gram334_run0_eq : (box12112_12_gram333_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_12_gram334_run0 := by decide +kernel

private theorem box12112_12_gram334_run : box12112_12_gram333_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_12_gram334_run0 :=
  box12112_12_gram334_run0_eq

def box12112_12_gram334 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_12_gram334_checked : box12112_12_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram333_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram334_run (by decide +kernel)

private theorem box12112_12_gram335_run : box12112_12_gram333_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram333_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram333_right

private def box12112_12_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram333_right 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram335_left : Option (Grid 12) := box12112_12_gram335_leftRows.map Grid.ofRows
private theorem box12112_12_gram335_left_eq : splitChild? row12112Orientation.signs box12112_12_gram333_right 0 0 2 8 (-89861023753828) false = box12112_12_gram335_left := by decide +kernel

private def box12112_12_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram333_right 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram335_right : Option (Grid 12) := box12112_12_gram335_rightRows.map Grid.ofRows
private theorem box12112_12_gram335_right_eq : splitChild? row12112Orientation.signs box12112_12_gram333_right 0 0 2 8 (-89861023753828) true = box12112_12_gram335_right := by decide +kernel

private def box12112_12_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram335_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_12_gram336_run0 : Option (Grid 12) := box12112_12_gram336_run0Rows.map Grid.ofRows
private theorem box12112_12_gram336_run0_eq : (box12112_12_gram335_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_12_gram336_run0 := by decide +kernel

private theorem box12112_12_gram336_run : box12112_12_gram335_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_12_gram336_run0 :=
  box12112_12_gram336_run0_eq

def box12112_12_gram336 : Tree 12 := .close 2 0x82968632
private theorem box12112_12_gram336_checked : box12112_12_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram335_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram336_run (by decide +kernel)

private def box12112_12_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram335_right.bind (run row12112Orientation.signs 12 0x927190719286867391827632703290217283718381328032))).map Grid.toRows)
private def box12112_12_gram337_run0 : Option (Grid 12) := box12112_12_gram337_run0Rows.map Grid.ofRows
private theorem box12112_12_gram337_run0_eq : (box12112_12_gram335_right.bind (run row12112Orientation.signs 12 0x927190719286867391827632703290217283718381328032)) = box12112_12_gram337_run0 := by decide +kernel

private theorem box12112_12_gram337_run : box12112_12_gram335_right.bind (run row12112Orientation.signs 12 0x927190719286867391827632703290217283718381328032) = box12112_12_gram337_run0 :=
  box12112_12_gram337_run0_eq

private def box12112_12_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram337_run0 0 0 3 6 (-45620096659819) false).map Grid.toRows)
private def box12112_12_gram337_left : Option (Grid 12) := box12112_12_gram337_leftRows.map Grid.ofRows
private theorem box12112_12_gram337_left_eq : splitChild? row12112Orientation.signs box12112_12_gram337_run0 0 0 3 6 (-45620096659819) false = box12112_12_gram337_left := by decide +kernel

private def box12112_12_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram337_run0 0 0 3 6 (-45620096659819) true).map Grid.toRows)
private def box12112_12_gram337_right : Option (Grid 12) := box12112_12_gram337_rightRows.map Grid.ofRows
private theorem box12112_12_gram337_right_eq : splitChild? row12112Orientation.signs box12112_12_gram337_run0 0 0 3 6 (-45620096659819) true = box12112_12_gram337_right := by decide +kernel

private def box12112_12_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram337_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_12_gram338_run0 : Option (Grid 12) := box12112_12_gram338_run0Rows.map Grid.ofRows
private theorem box12112_12_gram338_run0_eq : (box12112_12_gram337_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_12_gram338_run0 := by decide +kernel

private theorem box12112_12_gram338_run : box12112_12_gram337_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_12_gram338_run0 :=
  box12112_12_gram338_run0_eq

def box12112_12_gram338 : Tree 12 := .close 2 0x82968632
private theorem box12112_12_gram338_checked : box12112_12_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram337_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram338_run (by decide +kernel)

private def box12112_12_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram337_right.bind (run row12112Orientation.signs 24 0x648384914391438184618690648061988063918290829362906286909286806390628690613092868673906276326032))).map Grid.toRows)
private def box12112_12_gram339_run0 : Option (Grid 12) := box12112_12_gram339_run0Rows.map Grid.ofRows
private theorem box12112_12_gram339_run0_eq : (box12112_12_gram337_right.bind (run row12112Orientation.signs 24 0x648384914391438184618690648061988063918290829362906286909286806390628690613092868673906276326032)) = box12112_12_gram339_run0 := by decide +kernel

private theorem box12112_12_gram339_run : box12112_12_gram337_right.bind (run row12112Orientation.signs 24 0x648384914391438184618690648061988063918290829362906286909286806390628690613092868673906276326032) = box12112_12_gram339_run0 :=
  box12112_12_gram339_run0_eq

def box12112_12_gram339 : Tree 12 := .close 24 0x648384914391438184618690648061988063918290829362906286909286806390628690613092868673906276326032
private theorem box12112_12_gram339_checked : box12112_12_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram337_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram339_run (by decide +kernel)

def box12112_12_gram337 : Tree 12 := .split 12 0x927190719286867391827632703290217283718381328032 3 6 (-45620096659819) box12112_12_gram338 box12112_12_gram339
private theorem box12112_12_gram337_checked : box12112_12_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram335_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram337_run box12112_12_gram337_left_eq box12112_12_gram337_right_eq box12112_12_gram338_checked box12112_12_gram339_checked

def box12112_12_gram335 : Tree 12 := .split 0 0x0 2 8 (-89861023753828) box12112_12_gram336 box12112_12_gram337
private theorem box12112_12_gram335_checked : box12112_12_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram333_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram335_run box12112_12_gram335_left_eq box12112_12_gram335_right_eq box12112_12_gram336_checked box12112_12_gram337_checked

def box12112_12_gram333 : Tree 12 := .split 3 0x927172838632 3 6 (-57601569473329) box12112_12_gram334 box12112_12_gram335
private theorem box12112_12_gram333_checked : box12112_12_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram332_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram333_run box12112_12_gram333_left_eq box12112_12_gram333_right_eq box12112_12_gram334_checked box12112_12_gram335_checked

private def box12112_12_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram332_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132))).map Grid.toRows)
private def box12112_12_gram340_run0 : Option (Grid 12) := box12112_12_gram340_run0Rows.map Grid.ofRows
private theorem box12112_12_gram340_run0_eq : (box12112_12_gram332_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132)) = box12112_12_gram340_run0 := by decide +kernel

private theorem box12112_12_gram340_run : box12112_12_gram332_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132) = box12112_12_gram340_run0 :=
  box12112_12_gram340_run0_eq

def box12112_12_gram340 : Tree 12 := .close 6 0x432142854381842142858132
private theorem box12112_12_gram340_checked : box12112_12_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram332_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram340_run (by decide +kernel)

def box12112_12_gram332 : Tree 12 := .split 0 0x0 2 8 (-66595385197878) box12112_12_gram333 box12112_12_gram340
private theorem box12112_12_gram332_checked : box12112_12_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram331_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram332_run box12112_12_gram332_left_eq box12112_12_gram332_right_eq box12112_12_gram333_checked box12112_12_gram340_checked

private def box12112_12_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram331_right.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_12_gram341_run0 : Option (Grid 12) := box12112_12_gram341_run0Rows.map Grid.ofRows
private theorem box12112_12_gram341_run0_eq : (box12112_12_gram331_right.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_12_gram341_run0 := by decide +kernel

private theorem box12112_12_gram341_run : box12112_12_gram331_right.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_12_gram341_run0 :=
  box12112_12_gram341_run0_eq

private def box12112_12_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram341_run0 0 0 2 8 (-66595385197878) false).map Grid.toRows)
private def box12112_12_gram341_left : Option (Grid 12) := box12112_12_gram341_leftRows.map Grid.ofRows
private theorem box12112_12_gram341_left_eq : splitChild? row12112Orientation.signs box12112_12_gram341_run0 0 0 2 8 (-66595385197878) false = box12112_12_gram341_left := by decide +kernel

private def box12112_12_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram341_run0 0 0 2 8 (-66595385197878) true).map Grid.toRows)
private def box12112_12_gram341_right : Option (Grid 12) := box12112_12_gram341_rightRows.map Grid.ofRows
private theorem box12112_12_gram341_right_eq : splitChild? row12112Orientation.signs box12112_12_gram341_run0 0 0 2 8 (-66595385197878) true = box12112_12_gram341_right := by decide +kernel

private def box12112_12_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram341_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_12_gram342_run0 : Option (Grid 12) := box12112_12_gram342_run0Rows.map Grid.ofRows
private theorem box12112_12_gram342_run0_eq : (box12112_12_gram341_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_12_gram342_run0 := by decide +kernel

private theorem box12112_12_gram342_run : box12112_12_gram341_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_12_gram342_run0 :=
  box12112_12_gram342_run0_eq

private def box12112_12_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram342_run0 0 0 3 6 (-9675678219287) false).map Grid.toRows)
private def box12112_12_gram342_left : Option (Grid 12) := box12112_12_gram342_leftRows.map Grid.ofRows
private theorem box12112_12_gram342_left_eq : splitChild? row12112Orientation.signs box12112_12_gram342_run0 0 0 3 6 (-9675678219287) false = box12112_12_gram342_left := by decide +kernel

private def box12112_12_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram342_run0 0 0 3 6 (-9675678219287) true).map Grid.toRows)
private def box12112_12_gram342_right : Option (Grid 12) := box12112_12_gram342_rightRows.map Grid.ofRows
private theorem box12112_12_gram342_right_eq : splitChild? row12112Orientation.signs box12112_12_gram342_run0 0 0 3 6 (-9675678219287) true = box12112_12_gram342_right := by decide +kernel

private def box12112_12_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram342_left.bind (run row12112Orientation.signs 3 0x936290626032))).map Grid.toRows)
private def box12112_12_gram343_run0 : Option (Grid 12) := box12112_12_gram343_run0Rows.map Grid.ofRows
private theorem box12112_12_gram343_run0_eq : (box12112_12_gram342_left.bind (run row12112Orientation.signs 3 0x936290626032)) = box12112_12_gram343_run0 := by decide +kernel

private theorem box12112_12_gram343_run : box12112_12_gram342_left.bind (run row12112Orientation.signs 3 0x936290626032) = box12112_12_gram343_run0 :=
  box12112_12_gram343_run0_eq

private def box12112_12_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram343_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram343_left : Option (Grid 12) := box12112_12_gram343_leftRows.map Grid.ofRows
private theorem box12112_12_gram343_left_eq : splitChild? row12112Orientation.signs box12112_12_gram343_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram343_left := by decide +kernel

private def box12112_12_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram343_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram343_right : Option (Grid 12) := box12112_12_gram343_rightRows.map Grid.ofRows
private theorem box12112_12_gram343_right_eq : splitChild? row12112Orientation.signs box12112_12_gram343_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram343_right := by decide +kernel

private def box12112_12_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram343_left.bind (run row12112Orientation.signs 8 0x82968632829692717283918386328132))).map Grid.toRows)
private def box12112_12_gram344_run0 : Option (Grid 12) := box12112_12_gram344_run0Rows.map Grid.ofRows
private theorem box12112_12_gram344_run0_eq : (box12112_12_gram343_left.bind (run row12112Orientation.signs 8 0x82968632829692717283918386328132)) = box12112_12_gram344_run0 := by decide +kernel

private theorem box12112_12_gram344_run : box12112_12_gram343_left.bind (run row12112Orientation.signs 8 0x82968632829692717283918386328132) = box12112_12_gram344_run0 :=
  box12112_12_gram344_run0_eq

def box12112_12_gram344 : Tree 12 := .close 8 0x82968632829692717283918386328132
private theorem box12112_12_gram344_checked : box12112_12_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram343_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram344_run (by decide +kernel)

private def box12112_12_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram343_right.bind (run row12112Orientation.signs 11 0x86909071867376327032927172837183918281328032))).map Grid.toRows)
private def box12112_12_gram345_run0 : Option (Grid 12) := box12112_12_gram345_run0Rows.map Grid.ofRows
private theorem box12112_12_gram345_run0_eq : (box12112_12_gram343_right.bind (run row12112Orientation.signs 11 0x86909071867376327032927172837183918281328032)) = box12112_12_gram345_run0 := by decide +kernel

private theorem box12112_12_gram345_run : box12112_12_gram343_right.bind (run row12112Orientation.signs 11 0x86909071867376327032927172837183918281328032) = box12112_12_gram345_run0 :=
  box12112_12_gram345_run0_eq

private def box12112_12_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram345_run0 0 0 3 6 (-21657151032798) false).map Grid.toRows)
private def box12112_12_gram345_left : Option (Grid 12) := box12112_12_gram345_leftRows.map Grid.ofRows
private theorem box12112_12_gram345_left_eq : splitChild? row12112Orientation.signs box12112_12_gram345_run0 0 0 3 6 (-21657151032798) false = box12112_12_gram345_left := by decide +kernel

private def box12112_12_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram345_run0 0 0 3 6 (-21657151032798) true).map Grid.toRows)
private def box12112_12_gram345_right : Option (Grid 12) := box12112_12_gram345_rightRows.map Grid.ofRows
private theorem box12112_12_gram345_right_eq : splitChild? row12112Orientation.signs box12112_12_gram345_run0 0 0 3 6 (-21657151032798) true = box12112_12_gram345_right := by decide +kernel

private def box12112_12_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram345_left.bind (run row12112Orientation.signs 26 0x61946480806384918690918290629286869090638063936286909286806392719071869090639182936261309286806386326032))).map Grid.toRows)
private def box12112_12_gram346_run0 : Option (Grid 12) := box12112_12_gram346_run0Rows.map Grid.ofRows
private theorem box12112_12_gram346_run0_eq : (box12112_12_gram345_left.bind (run row12112Orientation.signs 26 0x61946480806384918690918290629286869090638063936286909286806392719071869090639182936261309286806386326032)) = box12112_12_gram346_run0 := by decide +kernel

private theorem box12112_12_gram346_run : box12112_12_gram345_left.bind (run row12112Orientation.signs 26 0x61946480806384918690918290629286869090638063936286909286806392719071869090639182936261309286806386326032) = box12112_12_gram346_run0 :=
  box12112_12_gram346_run0_eq

def box12112_12_gram346 : Tree 12 := .close 26 0x61946480806384918690918290629286869090638063936286909286806392719071869090639182936261309286806386326032
private theorem box12112_12_gram346_checked : box12112_12_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram345_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram346_run (by decide +kernel)

private def box12112_12_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram345_right.bind (run row12112Orientation.signs 8 0x61946480928680638632613260326130))).map Grid.toRows)
private def box12112_12_gram347_run0 : Option (Grid 12) := box12112_12_gram347_run0Rows.map Grid.ofRows
private theorem box12112_12_gram347_run0_eq : (box12112_12_gram345_right.bind (run row12112Orientation.signs 8 0x61946480928680638632613260326130)) = box12112_12_gram347_run0 := by decide +kernel

private theorem box12112_12_gram347_run : box12112_12_gram345_right.bind (run row12112Orientation.signs 8 0x61946480928680638632613260326130) = box12112_12_gram347_run0 :=
  box12112_12_gram347_run0_eq

private def box12112_12_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram347_run0 0 0 2 8 (-78228204475853) false).map Grid.toRows)
private def box12112_12_gram347_left : Option (Grid 12) := box12112_12_gram347_leftRows.map Grid.ofRows
private theorem box12112_12_gram347_left_eq : splitChild? row12112Orientation.signs box12112_12_gram347_run0 0 0 2 8 (-78228204475853) false = box12112_12_gram347_left := by decide +kernel

private def box12112_12_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram347_run0 0 0 2 8 (-78228204475853) true).map Grid.toRows)
private def box12112_12_gram347_right : Option (Grid 12) := box12112_12_gram347_rightRows.map Grid.ofRows
private theorem box12112_12_gram347_right_eq : splitChild? row12112Orientation.signs box12112_12_gram347_run0 0 0 2 8 (-78228204475853) true = box12112_12_gram347_right := by decide +kernel

private def box12112_12_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram347_left.bind (run row12112Orientation.signs 18 0x849184618690648061988063869291829082907292719071928672837183918286328132))).map Grid.toRows)
private def box12112_12_gram348_run0 : Option (Grid 12) := box12112_12_gram348_run0Rows.map Grid.ofRows
private theorem box12112_12_gram348_run0_eq : (box12112_12_gram347_left.bind (run row12112Orientation.signs 18 0x849184618690648061988063869291829082907292719071928672837183918286328132)) = box12112_12_gram348_run0 := by decide +kernel

private theorem box12112_12_gram348_run : box12112_12_gram347_left.bind (run row12112Orientation.signs 18 0x849184618690648061988063869291829082907292719071928672837183918286328132) = box12112_12_gram348_run0 :=
  box12112_12_gram348_run0_eq

def box12112_12_gram348 : Tree 12 := .close 18 0x849184618690648061988063869291829082907292719071928672837183918286328132
private theorem box12112_12_gram348_checked : box12112_12_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram347_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram348_run (by decide +kernel)

private def box12112_12_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram347_right.bind (run row12112Orientation.signs 5 0x61949184846186328132))).map Grid.toRows)
private def box12112_12_gram349_run0 : Option (Grid 12) := box12112_12_gram349_run0Rows.map Grid.ofRows
private theorem box12112_12_gram349_run0_eq : (box12112_12_gram347_right.bind (run row12112Orientation.signs 5 0x61949184846186328132)) = box12112_12_gram349_run0 := by decide +kernel

private theorem box12112_12_gram349_run : box12112_12_gram347_right.bind (run row12112Orientation.signs 5 0x61949184846186328132) = box12112_12_gram349_run0 :=
  box12112_12_gram349_run0_eq

def box12112_12_gram349 : Tree 12 := .close 5 0x61949184846186328132
private theorem box12112_12_gram349_checked : box12112_12_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram347_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram349_run (by decide +kernel)

def box12112_12_gram347 : Tree 12 := .split 8 0x61946480928680638632613260326130 2 8 (-78228204475853) box12112_12_gram348 box12112_12_gram349
private theorem box12112_12_gram347_checked : box12112_12_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram345_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram347_run box12112_12_gram347_left_eq box12112_12_gram347_right_eq box12112_12_gram348_checked box12112_12_gram349_checked

def box12112_12_gram345 : Tree 12 := .split 11 0x86909071867376327032927172837183918281328032 3 6 (-21657151032798) box12112_12_gram346 box12112_12_gram347
private theorem box12112_12_gram345_checked : box12112_12_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram343_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram345_run box12112_12_gram345_left_eq box12112_12_gram345_right_eq box12112_12_gram346_checked box12112_12_gram347_checked

def box12112_12_gram343 : Tree 12 := .split 3 0x936290626032 2 8 (-89861023753828) box12112_12_gram344 box12112_12_gram345
private theorem box12112_12_gram343_checked : box12112_12_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram342_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram343_run box12112_12_gram343_left_eq box12112_12_gram343_right_eq box12112_12_gram344_checked box12112_12_gram345_checked

private def box12112_12_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram342_right.bind (run row12112Orientation.signs 2 0xb1626130))).map Grid.toRows)
private def box12112_12_gram350_run0 : Option (Grid 12) := box12112_12_gram350_run0Rows.map Grid.ofRows
private theorem box12112_12_gram350_run0_eq : (box12112_12_gram342_right.bind (run row12112Orientation.signs 2 0xb1626130)) = box12112_12_gram350_run0 := by decide +kernel

private theorem box12112_12_gram350_run : box12112_12_gram342_right.bind (run row12112Orientation.signs 2 0xb1626130) = box12112_12_gram350_run0 :=
  box12112_12_gram350_run0_eq

private def box12112_12_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram350_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram350_left : Option (Grid 12) := box12112_12_gram350_leftRows.map Grid.ofRows
private theorem box12112_12_gram350_left_eq : splitChild? row12112Orientation.signs box12112_12_gram350_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram350_left := by decide +kernel

private def box12112_12_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram350_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram350_right : Option (Grid 12) := box12112_12_gram350_rightRows.map Grid.ofRows
private theorem box12112_12_gram350_right_eq : splitChild? row12112Orientation.signs box12112_12_gram350_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram350_right := by decide +kernel

private def box12112_12_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram350_left.bind (run row12112Orientation.signs 5 0x90217683728386328132))).map Grid.toRows)
private def box12112_12_gram351_run0 : Option (Grid 12) := box12112_12_gram351_run0Rows.map Grid.ofRows
private theorem box12112_12_gram351_run0_eq : (box12112_12_gram350_left.bind (run row12112Orientation.signs 5 0x90217683728386328132)) = box12112_12_gram351_run0 := by decide +kernel

private theorem box12112_12_gram351_run : box12112_12_gram350_left.bind (run row12112Orientation.signs 5 0x90217683728386328132) = box12112_12_gram351_run0 :=
  box12112_12_gram351_run0_eq

private def box12112_12_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram351_run0 0 0 3 6 (2305794594224) false).map Grid.toRows)
private def box12112_12_gram351_left : Option (Grid 12) := box12112_12_gram351_leftRows.map Grid.ofRows
private theorem box12112_12_gram351_left_eq : splitChild? row12112Orientation.signs box12112_12_gram351_run0 0 0 3 6 (2305794594224) false = box12112_12_gram351_left := by decide +kernel

private def box12112_12_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram351_run0 0 0 3 6 (2305794594224) true).map Grid.toRows)
private def box12112_12_gram351_right : Option (Grid 12) := box12112_12_gram351_rightRows.map Grid.ofRows
private theorem box12112_12_gram351_right_eq : splitChild? row12112Orientation.signs box12112_12_gram351_run0 0 0 3 6 (2305794594224) true = box12112_12_gram351_right := by decide +kernel

private def box12112_12_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram351_left.bind (run row12112Orientation.signs 32 0x864186908490648061306198609880969086918381639082936284919271907190318690928691837183816390639362869092868063907186907063927190717683918386739063706393628632763261326032))).map Grid.toRows)
private def box12112_12_gram352_run0 : Option (Grid 12) := box12112_12_gram352_run0Rows.map Grid.ofRows
private theorem box12112_12_gram352_run0_eq : (box12112_12_gram351_left.bind (run row12112Orientation.signs 32 0x864186908490648061306198609880969086918381639082936284919271907190318690928691837183816390639362869092868063907186907063927190717683918386739063706393628632763261326032)) = box12112_12_gram352_run0 := by decide +kernel

private def box12112_12_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram352_run0.bind (run row12112Orientation.signs 10 0x8641869084906480613061986098809690869183))).map Grid.toRows)
private def box12112_12_gram352_run32 : Option (Grid 12) := box12112_12_gram352_run32Rows.map Grid.ofRows
private theorem box12112_12_gram352_run32_eq : (box12112_12_gram352_run0.bind (run row12112Orientation.signs 10 0x8641869084906480613061986098809690869183)) = box12112_12_gram352_run32 := by decide +kernel

private theorem box12112_12_gram352_run : box12112_12_gram351_left.bind (run row12112Orientation.signs 42 0x864186908490648061306198609880969086918381639082936284919271907190318690928691837183816390639362869092868063907186907063927190717683918386739063706393628632763261326032) = box12112_12_gram352_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x864186908490648061306198609880969086918381639082936284919271907190318690928691837183816390639362869092868063907186907063927190717683918386739063706393628632763261326032 box12112_12_gram352_run0_eq (box12112_12_gram352_run32_eq)

def box12112_12_gram352 : Tree 12 := .close 42 0x864186908490648061306198609880969086918381639082936284919271907190318690928691837183816390639362869092868063907186907063927190717683918386739063706393628632763261326032
private theorem box12112_12_gram352_checked : box12112_12_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram351_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram352_run (by decide +kernel)

private def box12112_12_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram351_right.bind (run row12112Orientation.signs 32 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b37293627132927186907683b26372639063806390718690b3767683718381638063936292719071869091837183813080638690806390718690906370639362927190717683918386737063936261326032))).map Grid.toRows)
private def box12112_12_gram353_run0 : Option (Grid 12) := box12112_12_gram353_run0Rows.map Grid.ofRows
private theorem box12112_12_gram353_run0_eq : (box12112_12_gram351_right.bind (run row12112Orientation.signs 32 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b37293627132927186907683b26372639063806390718690b3767683718381638063936292719071869091837183813080638690806390718690906370639362927190717683918386737063936261326032)) = box12112_12_gram353_run0 := by decide +kernel

private def box12112_12_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram353_run0.bind (run row12112Orientation.signs 32 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b37293627132927186907683b26372639063))).map Grid.toRows)
private def box12112_12_gram353_run32 : Option (Grid 12) := box12112_12_gram353_run32Rows.map Grid.ofRows
private theorem box12112_12_gram353_run32_eq : (box12112_12_gram353_run0.bind (run row12112Orientation.signs 32 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b37293627132927186907683b26372639063)) = box12112_12_gram353_run32 := by decide +kernel

private def box12112_12_gram353_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram353_run32.bind (run row12112Orientation.signs 22 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b26372639063))).map Grid.toRows)
private def box12112_12_gram353_run64 : Option (Grid 12) := box12112_12_gram353_run64Rows.map Grid.ofRows
private theorem box12112_12_gram353_run64_eq : (box12112_12_gram353_run32.bind (run row12112Orientation.signs 22 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b26372639063)) = box12112_12_gram353_run64 := by decide +kernel

private theorem box12112_12_gram353_run : box12112_12_gram351_right.bind (run row12112Orientation.signs 86 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b37293627132927186907683b26372639063806390718690b3767683718381638063936292719071869091837183813080638690806390718690906370639362927190717683918386737063936261326032) = box12112_12_gram353_run64 :=
  run_from_eq row12112Orientation.signs 32 54 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b37293627132927186907683b26372639063806390718690b3767683718381638063936292719071869091837183813080638690806390718690906370639362927190717683918386737063936261326032 box12112_12_gram353_run0_eq (run_from_eq row12112Orientation.signs 32 22 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b37293627132927186907683b26372639063 box12112_12_gram353_run32_eq (box12112_12_gram353_run64_eq))

private def box12112_12_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram353_run64 0 0 2 8 (-101493843031803) false).map Grid.toRows)
private def box12112_12_gram353_left : Option (Grid 12) := box12112_12_gram353_leftRows.map Grid.ofRows
private theorem box12112_12_gram353_left_eq : splitChild? row12112Orientation.signs box12112_12_gram353_run64 0 0 2 8 (-101493843031803) false = box12112_12_gram353_left := by decide +kernel

private def box12112_12_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram353_run64 0 0 2 8 (-101493843031803) true).map Grid.toRows)
private def box12112_12_gram353_right : Option (Grid 12) := box12112_12_gram353_rightRows.map Grid.ofRows
private theorem box12112_12_gram353_right_eq : splitChild? row12112Orientation.signs box12112_12_gram353_run64 0 0 2 8 (-101493843031803) true = box12112_12_gram353_right := by decide +kernel

private def box12112_12_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram353_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632))).map Grid.toRows)
private def box12112_12_gram354_run0 : Option (Grid 12) := box12112_12_gram354_run0Rows.map Grid.ofRows
private theorem box12112_12_gram354_run0_eq : (box12112_12_gram353_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632)) = box12112_12_gram354_run0 := by decide +kernel

private theorem box12112_12_gram354_run : box12112_12_gram353_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632) = box12112_12_gram354_run0 :=
  box12112_12_gram354_run0_eq

def box12112_12_gram354 : Tree 12 := .close 7 0x9862863292718296928672838632
private theorem box12112_12_gram354_checked : box12112_12_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram353_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram354_run (by decide +kernel)

private def box12112_12_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram353_right.bind (run row12112Orientation.signs 32 0xa154a1b2b1a2a152a2b15461a25151ba5496b1a5a1949183b563b2636582b372b17295629362a152a2b1927186909286b1a5a1949183b563b2639063806365829382b372b172936292719071869064809286728391837183b26390638063938253825182b3728132927190718690))).map Grid.toRows)
private def box12112_12_gram355_run0 : Option (Grid 12) := box12112_12_gram355_run0Rows.map Grid.ofRows
private theorem box12112_12_gram355_run0_eq : (box12112_12_gram353_right.bind (run row12112Orientation.signs 32 0xa154a1b2b1a2a152a2b15461a25151ba5496b1a5a1949183b563b2636582b372b17295629362a152a2b1927186909286b1a5a1949183b563b2639063806365829382b372b172936292719071869064809286728391837183b26390638063938253825182b3728132927190718690)) = box12112_12_gram355_run0 := by decide +kernel

private def box12112_12_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram355_run0.bind (run row12112Orientation.signs 23 0xa154a1b2b1a2a152a2b15461a25151ba5496b1a5a1949183b563b2636582b372b17295629362a152a2b192718690))).map Grid.toRows)
private def box12112_12_gram355_run32 : Option (Grid 12) := box12112_12_gram355_run32Rows.map Grid.ofRows
private theorem box12112_12_gram355_run32_eq : (box12112_12_gram355_run0.bind (run row12112Orientation.signs 23 0xa154a1b2b1a2a152a2b15461a25151ba5496b1a5a1949183b563b2636582b372b17295629362a152a2b192718690)) = box12112_12_gram355_run32 := by decide +kernel

private theorem box12112_12_gram355_run : box12112_12_gram353_right.bind (run row12112Orientation.signs 55 0xa154a1b2b1a2a152a2b15461a25151ba5496b1a5a1949183b563b2636582b372b17295629362a152a2b1927186909286b1a5a1949183b563b2639063806365829382b372b172936292719071869064809286728391837183b26390638063938253825182b3728132927190718690) = box12112_12_gram355_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xa154a1b2b1a2a152a2b15461a25151ba5496b1a5a1949183b563b2636582b372b17295629362a152a2b1927186909286b1a5a1949183b563b2639063806365829382b372b172936292719071869064809286728391837183b26390638063938253825182b3728132927190718690 box12112_12_gram355_run0_eq (box12112_12_gram355_run32_eq)

def box12112_12_gram355 : Tree 12 := .close 55 0xa154a1b2b1a2a152a2b15461a25151ba5496b1a5a1949183b563b2636582b372b17295629362a152a2b1927186909286b1a5a1949183b563b2639063806365829382b372b172936292719071869064809286728391837183b26390638063938253825182b3728132927190718690
private theorem box12112_12_gram355_checked : box12112_12_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram353_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram355_run (by decide +kernel)

def box12112_12_gram353 : Tree 12 := .split 86 0xb263726390638063b372936271329271907186907683b26372638063b3727132907186907683b263726390638063b372936271329271907186907683b263726390638063b372936271329271907186907683b263726390638063b37293627132927186907683b26372639063806390718690b3767683718381638063936292719071869091837183813080638690806390718690906370639362927190717683918386737063936261326032 2 8 (-101493843031803) box12112_12_gram354 box12112_12_gram355
private theorem box12112_12_gram353_checked : box12112_12_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram351_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram353_run box12112_12_gram353_left_eq box12112_12_gram353_right_eq box12112_12_gram354_checked box12112_12_gram355_checked

def box12112_12_gram351 : Tree 12 := .split 5 0x90217683728386328132 3 6 (2305794594224) box12112_12_gram352 box12112_12_gram353
private theorem box12112_12_gram351_checked : box12112_12_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram350_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram351_run box12112_12_gram351_left_eq box12112_12_gram351_right_eq box12112_12_gram352_checked box12112_12_gram353_checked

private def box12112_12_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram350_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37286328673b2637632728391828132))).map Grid.toRows)
private def box12112_12_gram356_run0 : Option (Grid 12) := box12112_12_gram356_run0Rows.map Grid.ofRows
private theorem box12112_12_gram356_run0_eq : (box12112_12_gram350_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37286328673b2637632728391828132)) = box12112_12_gram356_run0 := by decide +kernel

private theorem box12112_12_gram356_run : box12112_12_gram350_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37286328673b2637632728391828132) = box12112_12_gram356_run0 :=
  box12112_12_gram356_run0_eq

private def box12112_12_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram356_run0 0 0 3 6 (2305794594224) false).map Grid.toRows)
private def box12112_12_gram356_left : Option (Grid 12) := box12112_12_gram356_leftRows.map Grid.ofRows
private theorem box12112_12_gram356_left_eq : splitChild? row12112Orientation.signs box12112_12_gram356_run0 0 0 3 6 (2305794594224) false = box12112_12_gram356_left := by decide +kernel

private def box12112_12_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram356_run0 0 0 3 6 (2305794594224) true).map Grid.toRows)
private def box12112_12_gram356_right : Option (Grid 12) := box12112_12_gram356_rightRows.map Grid.ofRows
private theorem box12112_12_gram356_right_eq : splitChild? row12112Orientation.signs box12112_12_gram356_run0 0 0 3 6 (2305794594224) true = box12112_12_gram356_right := by decide +kernel

private def box12112_12_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram356_left.bind (run row12112Orientation.signs 7 0x61946480b2638063b37261326032))).map Grid.toRows)
private def box12112_12_gram357_run0 : Option (Grid 12) := box12112_12_gram357_run0Rows.map Grid.ofRows
private theorem box12112_12_gram357_run0_eq : (box12112_12_gram356_left.bind (run row12112Orientation.signs 7 0x61946480b2638063b37261326032)) = box12112_12_gram357_run0 := by decide +kernel

private theorem box12112_12_gram357_run : box12112_12_gram356_left.bind (run row12112Orientation.signs 7 0x61946480b2638063b37261326032) = box12112_12_gram357_run0 :=
  box12112_12_gram357_run0_eq

private def box12112_12_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram357_run0 0 0 2 8 (-78228204475853) false).map Grid.toRows)
private def box12112_12_gram357_left : Option (Grid 12) := box12112_12_gram357_leftRows.map Grid.ofRows
private theorem box12112_12_gram357_left_eq : splitChild? row12112Orientation.signs box12112_12_gram357_run0 0 0 2 8 (-78228204475853) false = box12112_12_gram357_left := by decide +kernel

private def box12112_12_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram357_run0 0 0 2 8 (-78228204475853) true).map Grid.toRows)
private def box12112_12_gram357_right : Option (Grid 12) := box12112_12_gram357_rightRows.map Grid.ofRows
private theorem box12112_12_gram357_right_eq : splitChild? row12112Orientation.signs box12112_12_gram357_run0 0 0 2 8 (-78228204475853) true = box12112_12_gram357_right := by decide +kernel

private def box12112_12_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram357_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b37292867283718365825382518286328132))).map Grid.toRows)
private def box12112_12_gram358_run0 : Option (Grid 12) := box12112_12_gram358_run0Rows.map Grid.ofRows
private theorem box12112_12_gram358_run0_eq : (box12112_12_gram357_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b37292867283718365825382518286328132)) = box12112_12_gram358_run0 := by decide +kernel

private theorem box12112_12_gram358_run : box12112_12_gram357_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b37292867283718365825382518286328132) = box12112_12_gram358_run0 :=
  box12112_12_gram358_run0_eq

def box12112_12_gram358 : Tree 12 := .close 15 0x21b7b1a5a194b563b2639182b37292867283718365825382518286328132
private theorem box12112_12_gram358_checked : box12112_12_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram357_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram358_run (by decide +kernel)

private def box12112_12_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram357_right.bind (run row12112Orientation.signs 6 0x619491848461648086328132))).map Grid.toRows)
private def box12112_12_gram359_run0 : Option (Grid 12) := box12112_12_gram359_run0Rows.map Grid.ofRows
private theorem box12112_12_gram359_run0_eq : (box12112_12_gram357_right.bind (run row12112Orientation.signs 6 0x619491848461648086328132)) = box12112_12_gram359_run0 := by decide +kernel

private theorem box12112_12_gram359_run : box12112_12_gram357_right.bind (run row12112Orientation.signs 6 0x619491848461648086328132) = box12112_12_gram359_run0 :=
  box12112_12_gram359_run0_eq

def box12112_12_gram359 : Tree 12 := .close 6 0x619491848461648086328132
private theorem box12112_12_gram359_checked : box12112_12_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram359_run (by decide +kernel)

def box12112_12_gram357 : Tree 12 := .split 7 0x61946480b2638063b37261326032 2 8 (-78228204475853) box12112_12_gram358 box12112_12_gram359
private theorem box12112_12_gram357_checked : box12112_12_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram356_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram357_run box12112_12_gram357_left_eq box12112_12_gram357_right_eq box12112_12_gram358_checked box12112_12_gram359_checked

private def box12112_12_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram356_right.bind (run row12112Orientation.signs 18 0xb38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b3728632))).map Grid.toRows)
private def box12112_12_gram360_run0 : Option (Grid 12) := box12112_12_gram360_run0Rows.map Grid.ofRows
private theorem box12112_12_gram360_run0_eq : (box12112_12_gram356_right.bind (run row12112Orientation.signs 18 0xb38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b3728632)) = box12112_12_gram360_run0 := by decide +kernel

private theorem box12112_12_gram360_run : box12112_12_gram356_right.bind (run row12112Orientation.signs 18 0xb38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b3728632) = box12112_12_gram360_run0 :=
  box12112_12_gram360_run0_eq

private def box12112_12_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram360_run0 0 0 2 8 (-78228204475853) false).map Grid.toRows)
private def box12112_12_gram360_left : Option (Grid 12) := box12112_12_gram360_leftRows.map Grid.ofRows
private theorem box12112_12_gram360_left_eq : splitChild? row12112Orientation.signs box12112_12_gram360_run0 0 0 2 8 (-78228204475853) false = box12112_12_gram360_left := by decide +kernel

private def box12112_12_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram360_run0 0 0 2 8 (-78228204475853) true).map Grid.toRows)
private def box12112_12_gram360_right : Option (Grid 12) := box12112_12_gram360_rightRows.map Grid.ofRows
private theorem box12112_12_gram360_right_eq : splitChild? row12112Orientation.signs box12112_12_gram360_run0 0 0 2 8 (-78228204475853) true = box12112_12_gram360_right := by decide +kernel

private def box12112_12_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram360_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b563b2636582918251828132))).map Grid.toRows)
private def box12112_12_gram361_run0 : Option (Grid 12) := box12112_12_gram361_run0Rows.map Grid.ofRows
private theorem box12112_12_gram361_run0_eq : (box12112_12_gram360_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b563b2636582918251828132)) = box12112_12_gram361_run0 := by decide +kernel

private theorem box12112_12_gram361_run : box12112_12_gram360_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b563b2636582918251828132) = box12112_12_gram361_run0 :=
  box12112_12_gram361_run0_eq

def box12112_12_gram361 : Tree 12 := .close 11 0x21b7b1a5a19472837183b563b2636582918251828132
private theorem box12112_12_gram361_checked : box12112_12_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram360_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram361_run (by decide +kernel)

private def box12112_12_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram360_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947183b563b2637263658253829182518286328132))).map Grid.toRows)
private def box12112_12_gram362_run0 : Option (Grid 12) := box12112_12_gram362_run0Rows.map Grid.ofRows
private theorem box12112_12_gram362_run0_eq : (box12112_12_gram360_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947183b563b2637263658253829182518286328132)) = box12112_12_gram362_run0 := by decide +kernel

private theorem box12112_12_gram362_run : box12112_12_gram360_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947183b563b2637263658253829182518286328132) = box12112_12_gram362_run0 :=
  box12112_12_gram362_run0_eq

def box12112_12_gram362 : Tree 12 := .close 13 0x21b7b1a5a1947183b563b2637263658253829182518286328132
private theorem box12112_12_gram362_checked : box12112_12_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram360_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram362_run (by decide +kernel)

def box12112_12_gram360 : Tree 12 := .split 18 0xb38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b3728632 2 8 (-78228204475853) box12112_12_gram361 box12112_12_gram362
private theorem box12112_12_gram360_checked : box12112_12_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram356_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram360_run box12112_12_gram360_left_eq box12112_12_gram360_right_eq box12112_12_gram361_checked box12112_12_gram362_checked

def box12112_12_gram356 : Tree 12 := .split 13 0xb263b372b263b372b263b37286328673b2637632728391828132 3 6 (2305794594224) box12112_12_gram357 box12112_12_gram360
private theorem box12112_12_gram356_checked : box12112_12_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram350_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram356_run box12112_12_gram356_left_eq box12112_12_gram356_right_eq box12112_12_gram357_checked box12112_12_gram360_checked

def box12112_12_gram350 : Tree 12 := .split 2 0xb1626130 2 8 (-89861023753828) box12112_12_gram351 box12112_12_gram356
private theorem box12112_12_gram350_checked : box12112_12_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram342_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram350_run box12112_12_gram350_left_eq box12112_12_gram350_right_eq box12112_12_gram351_checked box12112_12_gram356_checked

def box12112_12_gram342 : Tree 12 := .split 2 0x92717283 3 6 (-9675678219287) box12112_12_gram343 box12112_12_gram350
private theorem box12112_12_gram342_checked : box12112_12_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram341_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram342_run box12112_12_gram342_left_eq box12112_12_gram342_right_eq box12112_12_gram343_checked box12112_12_gram350_checked

private def box12112_12_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram341_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132))).map Grid.toRows)
private def box12112_12_gram363_run0 : Option (Grid 12) := box12112_12_gram363_run0Rows.map Grid.ofRows
private theorem box12112_12_gram363_run0_eq : (box12112_12_gram341_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132)) = box12112_12_gram363_run0 := by decide +kernel

private theorem box12112_12_gram363_run : box12112_12_gram341_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132) = box12112_12_gram363_run0 :=
  box12112_12_gram363_run0_eq

def box12112_12_gram363 : Tree 12 := .close 9 0x432043984285936292718421428572838132
private theorem box12112_12_gram363_checked : box12112_12_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram341_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram363_run (by decide +kernel)

def box12112_12_gram341 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-66595385197878) box12112_12_gram342 box12112_12_gram363
private theorem box12112_12_gram341_checked : box12112_12_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram331_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram341_run box12112_12_gram341_left_eq box12112_12_gram341_right_eq box12112_12_gram342_checked box12112_12_gram363_checked

def box12112_12_gram331 : Tree 12 := .split 15 0x213042103210213032102130321021303210213032102130321072302130 3 6 (-33638623846308) box12112_12_gram332 box12112_12_gram341
theorem box12112_12_gram331_checked : box12112_12_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram237_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram331_run box12112_12_gram331_left_eq box12112_12_gram331_right_eq box12112_12_gram332_checked box12112_12_gram341_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
