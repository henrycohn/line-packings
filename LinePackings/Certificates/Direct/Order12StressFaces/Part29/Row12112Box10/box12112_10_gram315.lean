module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_10_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram223_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213032102130321072302130))).map Grid.toRows)
private def box12112_10_gram315_run0 : Option (Grid 12) := box12112_10_gram315_run0Rows.map Grid.ofRows
private theorem box12112_10_gram315_run0_eq : (box12112_10_gram223_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213032102130321072302130)) = box12112_10_gram315_run0 := by decide +kernel

private theorem box12112_10_gram315_run : box12112_10_gram223_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213032102130321072302130) = box12112_10_gram315_run0 :=
  box12112_10_gram315_run0_eq

private def box12112_10_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram315_run0 0 0 3 6 (-34564340249300) false).map Grid.toRows)
private def box12112_10_gram315_left : Option (Grid 12) := box12112_10_gram315_leftRows.map Grid.ofRows
private theorem box12112_10_gram315_left_eq : splitChild? row12112Orientation.signs box12112_10_gram315_run0 0 0 3 6 (-34564340249300) false = box12112_10_gram315_left := by decide +kernel

private def box12112_10_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram315_run0 0 0 3 6 (-34564340249300) true).map Grid.toRows)
private def box12112_10_gram315_right : Option (Grid 12) := box12112_10_gram315_rightRows.map Grid.ofRows
private theorem box12112_10_gram315_right_eq : splitChild? row12112Orientation.signs box12112_10_gram315_run0 0 0 3 6 (-34564340249300) true = box12112_10_gram315_right := by decide +kernel

private theorem box12112_10_gram316_run : box12112_10_gram315_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram315_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram315_left

private def box12112_10_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram315_left 0 0 2 8 (-65692610834926) false).map Grid.toRows)
private def box12112_10_gram316_left : Option (Grid 12) := box12112_10_gram316_leftRows.map Grid.ofRows
private theorem box12112_10_gram316_left_eq : splitChild? row12112Orientation.signs box12112_10_gram315_left 0 0 2 8 (-65692610834926) false = box12112_10_gram316_left := by decide +kernel

private def box12112_10_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram315_left 0 0 2 8 (-65692610834926) true).map Grid.toRows)
private def box12112_10_gram316_right : Option (Grid 12) := box12112_10_gram316_rightRows.map Grid.ofRows
private theorem box12112_10_gram316_right_eq : splitChild? row12112Orientation.signs box12112_10_gram315_left 0 0 2 8 (-65692610834926) true = box12112_10_gram316_right := by decide +kernel

private def box12112_10_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram316_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_10_gram317_run0 : Option (Grid 12) := box12112_10_gram317_run0Rows.map Grid.ofRows
private theorem box12112_10_gram317_run0_eq : (box12112_10_gram316_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_10_gram317_run0 := by decide +kernel

private theorem box12112_10_gram317_run : box12112_10_gram316_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_10_gram317_run0 :=
  box12112_10_gram317_run0_eq

private def box12112_10_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram317_run0 0 0 3 6 (-58582985242043) false).map Grid.toRows)
private def box12112_10_gram317_left : Option (Grid 12) := box12112_10_gram317_leftRows.map Grid.ofRows
private theorem box12112_10_gram317_left_eq : splitChild? row12112Orientation.signs box12112_10_gram317_run0 0 0 3 6 (-58582985242043) false = box12112_10_gram317_left := by decide +kernel

private def box12112_10_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram317_run0 0 0 3 6 (-58582985242043) true).map Grid.toRows)
private def box12112_10_gram317_right : Option (Grid 12) := box12112_10_gram317_rightRows.map Grid.ofRows
private theorem box12112_10_gram317_right_eq : splitChild? row12112Orientation.signs box12112_10_gram317_run0 0 0 3 6 (-58582985242043) true = box12112_10_gram317_right := by decide +kernel

private def box12112_10_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram317_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_10_gram318_run0 : Option (Grid 12) := box12112_10_gram318_run0Rows.map Grid.ofRows
private theorem box12112_10_gram318_run0_eq : (box12112_10_gram317_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_10_gram318_run0 := by decide +kernel

private theorem box12112_10_gram318_run : box12112_10_gram317_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_10_gram318_run0 :=
  box12112_10_gram318_run0_eq

def box12112_10_gram318 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_10_gram318_checked : box12112_10_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram317_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram318_run (by decide +kernel)

private def box12112_10_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram317_right.bind (run row12112Orientation.signs 2 0x92717263))).map Grid.toRows)
private def box12112_10_gram319_run0 : Option (Grid 12) := box12112_10_gram319_run0Rows.map Grid.ofRows
private theorem box12112_10_gram319_run0_eq : (box12112_10_gram317_right.bind (run row12112Orientation.signs 2 0x92717263)) = box12112_10_gram319_run0 := by decide +kernel

private theorem box12112_10_gram319_run : box12112_10_gram317_right.bind (run row12112Orientation.signs 2 0x92717263) = box12112_10_gram319_run0 :=
  box12112_10_gram319_run0_eq

private def box12112_10_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram319_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram319_left : Option (Grid 12) := box12112_10_gram319_leftRows.map Grid.ofRows
private theorem box12112_10_gram319_left_eq : splitChild? row12112Orientation.signs box12112_10_gram319_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram319_left := by decide +kernel

private def box12112_10_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram319_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram319_right : Option (Grid 12) := box12112_10_gram319_rightRows.map Grid.ofRows
private theorem box12112_10_gram319_right_eq : splitChild? row12112Orientation.signs box12112_10_gram319_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram319_right := by decide +kernel

private def box12112_10_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram319_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_10_gram320_run0 : Option (Grid 12) := box12112_10_gram320_run0Rows.map Grid.ofRows
private theorem box12112_10_gram320_run0_eq : (box12112_10_gram319_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_10_gram320_run0 := by decide +kernel

private theorem box12112_10_gram320_run : box12112_10_gram319_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_10_gram320_run0 :=
  box12112_10_gram320_run0_eq

def box12112_10_gram320 : Tree 12 := .close 3 0x829692868632
private theorem box12112_10_gram320_checked : box12112_10_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram319_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram320_run (by decide +kernel)

private def box12112_10_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram319_right.bind (run row12112Orientation.signs 12 0x927190719182928686737632703290217283718381328032))).map Grid.toRows)
private def box12112_10_gram321_run0 : Option (Grid 12) := box12112_10_gram321_run0Rows.map Grid.ofRows
private theorem box12112_10_gram321_run0_eq : (box12112_10_gram319_right.bind (run row12112Orientation.signs 12 0x927190719182928686737632703290217283718381328032)) = box12112_10_gram321_run0 := by decide +kernel

private theorem box12112_10_gram321_run : box12112_10_gram319_right.bind (run row12112Orientation.signs 12 0x927190719182928686737632703290217283718381328032) = box12112_10_gram321_run0 :=
  box12112_10_gram321_run0_eq

private def box12112_10_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram321_run0 0 0 3 6 (-46573662745672) false).map Grid.toRows)
private def box12112_10_gram321_left : Option (Grid 12) := box12112_10_gram321_leftRows.map Grid.ofRows
private theorem box12112_10_gram321_left_eq : splitChild? row12112Orientation.signs box12112_10_gram321_run0 0 0 3 6 (-46573662745672) false = box12112_10_gram321_left := by decide +kernel

private def box12112_10_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram321_run0 0 0 3 6 (-46573662745672) true).map Grid.toRows)
private def box12112_10_gram321_right : Option (Grid 12) := box12112_10_gram321_rightRows.map Grid.ofRows
private theorem box12112_10_gram321_right_eq : splitChild? row12112Orientation.signs box12112_10_gram321_run0 0 0 3 6 (-46573662745672) true = box12112_10_gram321_right := by decide +kernel

private def box12112_10_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram321_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_10_gram322_run0 : Option (Grid 12) := box12112_10_gram322_run0Rows.map Grid.ofRows
private theorem box12112_10_gram322_run0_eq : (box12112_10_gram321_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_10_gram322_run0 := by decide +kernel

private theorem box12112_10_gram322_run : box12112_10_gram321_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_10_gram322_run0 :=
  box12112_10_gram322_run0_eq

def box12112_10_gram322 : Tree 12 := .close 3 0x829692868632
private theorem box12112_10_gram322_checked : box12112_10_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram321_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram322_run (by decide +kernel)

private def box12112_10_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram321_right.bind (run row12112Orientation.signs 23 0x64838491439143818461869064806198918290829362906286909286806390628690613092868673906276326032))).map Grid.toRows)
private def box12112_10_gram323_run0 : Option (Grid 12) := box12112_10_gram323_run0Rows.map Grid.ofRows
private theorem box12112_10_gram323_run0_eq : (box12112_10_gram321_right.bind (run row12112Orientation.signs 23 0x64838491439143818461869064806198918290829362906286909286806390628690613092868673906276326032)) = box12112_10_gram323_run0 := by decide +kernel

private theorem box12112_10_gram323_run : box12112_10_gram321_right.bind (run row12112Orientation.signs 23 0x64838491439143818461869064806198918290829362906286909286806390628690613092868673906276326032) = box12112_10_gram323_run0 :=
  box12112_10_gram323_run0_eq

def box12112_10_gram323 : Tree 12 := .close 23 0x64838491439143818461869064806198918290829362906286909286806390628690613092868673906276326032
private theorem box12112_10_gram323_checked : box12112_10_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram321_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram323_run (by decide +kernel)

def box12112_10_gram321 : Tree 12 := .split 12 0x927190719182928686737632703290217283718381328032 3 6 (-46573662745672) box12112_10_gram322 box12112_10_gram323
private theorem box12112_10_gram321_checked : box12112_10_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram319_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram321_run box12112_10_gram321_left_eq box12112_10_gram321_right_eq box12112_10_gram322_checked box12112_10_gram323_checked

def box12112_10_gram319 : Tree 12 := .split 2 0x92717263 2 8 (-89047139133546) box12112_10_gram320 box12112_10_gram321
private theorem box12112_10_gram319_checked : box12112_10_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram317_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram319_run box12112_10_gram319_left_eq box12112_10_gram319_right_eq box12112_10_gram320_checked box12112_10_gram321_checked

def box12112_10_gram317 : Tree 12 := .split 3 0x927172838632 3 6 (-58582985242043) box12112_10_gram318 box12112_10_gram319
private theorem box12112_10_gram317_checked : box12112_10_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram316_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram317_run box12112_10_gram317_left_eq box12112_10_gram317_right_eq box12112_10_gram318_checked box12112_10_gram319_checked

private def box12112_10_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram316_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132))).map Grid.toRows)
private def box12112_10_gram324_run0 : Option (Grid 12) := box12112_10_gram324_run0Rows.map Grid.ofRows
private theorem box12112_10_gram324_run0_eq : (box12112_10_gram316_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132)) = box12112_10_gram324_run0 := by decide +kernel

private theorem box12112_10_gram324_run : box12112_10_gram316_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132) = box12112_10_gram324_run0 :=
  box12112_10_gram324_run0_eq

def box12112_10_gram324 : Tree 12 := .close 6 0x432142854381842142858132
private theorem box12112_10_gram324_checked : box12112_10_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram316_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram324_run (by decide +kernel)

def box12112_10_gram316 : Tree 12 := .split 0 0x0 2 8 (-65692610834926) box12112_10_gram317 box12112_10_gram324
private theorem box12112_10_gram316_checked : box12112_10_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram315_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram316_run box12112_10_gram316_left_eq box12112_10_gram316_right_eq box12112_10_gram317_checked box12112_10_gram324_checked

private def box12112_10_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram315_right.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_10_gram325_run0 : Option (Grid 12) := box12112_10_gram325_run0Rows.map Grid.ofRows
private theorem box12112_10_gram325_run0_eq : (box12112_10_gram315_right.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_10_gram325_run0 := by decide +kernel

private theorem box12112_10_gram325_run : box12112_10_gram315_right.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_10_gram325_run0 :=
  box12112_10_gram325_run0_eq

private def box12112_10_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram325_run0 0 0 2 8 (-65692610834926) false).map Grid.toRows)
private def box12112_10_gram325_left : Option (Grid 12) := box12112_10_gram325_leftRows.map Grid.ofRows
private theorem box12112_10_gram325_left_eq : splitChild? row12112Orientation.signs box12112_10_gram325_run0 0 0 2 8 (-65692610834926) false = box12112_10_gram325_left := by decide +kernel

private def box12112_10_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram325_run0 0 0 2 8 (-65692610834926) true).map Grid.toRows)
private def box12112_10_gram325_right : Option (Grid 12) := box12112_10_gram325_rightRows.map Grid.ofRows
private theorem box12112_10_gram325_right_eq : splitChild? row12112Orientation.signs box12112_10_gram325_run0 0 0 2 8 (-65692610834926) true = box12112_10_gram325_right := by decide +kernel

private def box12112_10_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram325_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_10_gram326_run0 : Option (Grid 12) := box12112_10_gram326_run0Rows.map Grid.ofRows
private theorem box12112_10_gram326_run0_eq : (box12112_10_gram325_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_10_gram326_run0 := by decide +kernel

private theorem box12112_10_gram326_run : box12112_10_gram325_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_10_gram326_run0 :=
  box12112_10_gram326_run0_eq

private def box12112_10_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram326_run0 0 0 3 6 (-10545695256557) false).map Grid.toRows)
private def box12112_10_gram326_left : Option (Grid 12) := box12112_10_gram326_leftRows.map Grid.ofRows
private theorem box12112_10_gram326_left_eq : splitChild? row12112Orientation.signs box12112_10_gram326_run0 0 0 3 6 (-10545695256557) false = box12112_10_gram326_left := by decide +kernel

private def box12112_10_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram326_run0 0 0 3 6 (-10545695256557) true).map Grid.toRows)
private def box12112_10_gram326_right : Option (Grid 12) := box12112_10_gram326_rightRows.map Grid.ofRows
private theorem box12112_10_gram326_right_eq : splitChild? row12112Orientation.signs box12112_10_gram326_run0 0 0 3 6 (-10545695256557) true = box12112_10_gram326_right := by decide +kernel

private def box12112_10_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram326_left.bind (run row12112Orientation.signs 3 0x936265326130))).map Grid.toRows)
private def box12112_10_gram327_run0 : Option (Grid 12) := box12112_10_gram327_run0Rows.map Grid.ofRows
private theorem box12112_10_gram327_run0_eq : (box12112_10_gram326_left.bind (run row12112Orientation.signs 3 0x936265326130)) = box12112_10_gram327_run0 := by decide +kernel

private theorem box12112_10_gram327_run : box12112_10_gram326_left.bind (run row12112Orientation.signs 3 0x936265326130) = box12112_10_gram327_run0 :=
  box12112_10_gram327_run0_eq

private def box12112_10_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram327_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram327_left : Option (Grid 12) := box12112_10_gram327_leftRows.map Grid.ofRows
private theorem box12112_10_gram327_left_eq : splitChild? row12112Orientation.signs box12112_10_gram327_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram327_left := by decide +kernel

private def box12112_10_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram327_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram327_right : Option (Grid 12) := box12112_10_gram327_rightRows.map Grid.ofRows
private theorem box12112_10_gram327_right_eq : splitChild? row12112Orientation.signs box12112_10_gram327_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram327_right := by decide +kernel

private def box12112_10_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram327_left.bind (run row12112Orientation.signs 23 0x98656593956386929582658293828652927165988296728386929562863265988296956292717283918386328132))).map Grid.toRows)
private def box12112_10_gram328_run0 : Option (Grid 12) := box12112_10_gram328_run0Rows.map Grid.ofRows
private theorem box12112_10_gram328_run0_eq : (box12112_10_gram327_left.bind (run row12112Orientation.signs 23 0x98656593956386929582658293828652927165988296728386929562863265988296956292717283918386328132)) = box12112_10_gram328_run0 := by decide +kernel

private theorem box12112_10_gram328_run : box12112_10_gram327_left.bind (run row12112Orientation.signs 23 0x98656593956386929582658293828652927165988296728386929562863265988296956292717283918386328132) = box12112_10_gram328_run0 :=
  box12112_10_gram328_run0_eq

def box12112_10_gram328 : Tree 12 := .close 23 0x98656593956386929582658293828652927165988296728386929562863265988296956292717283918386328132
private theorem box12112_10_gram328_checked : box12112_10_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram327_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram328_run (by decide +kernel)

private def box12112_10_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram327_right.bind (run row12112Orientation.signs 11 0x9071b165867376327032927190217283718391828132))).map Grid.toRows)
private def box12112_10_gram329_run0 : Option (Grid 12) := box12112_10_gram329_run0Rows.map Grid.ofRows
private theorem box12112_10_gram329_run0_eq : (box12112_10_gram327_right.bind (run row12112Orientation.signs 11 0x9071b165867376327032927190217283718391828132)) = box12112_10_gram329_run0 := by decide +kernel

private theorem box12112_10_gram329_run : box12112_10_gram327_right.bind (run row12112Orientation.signs 11 0x9071b165867376327032927190217283718391828132) = box12112_10_gram329_run0 :=
  box12112_10_gram329_run0_eq

private def box12112_10_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram329_run0 0 0 3 6 (-22555017752929) false).map Grid.toRows)
private def box12112_10_gram329_left : Option (Grid 12) := box12112_10_gram329_leftRows.map Grid.ofRows
private theorem box12112_10_gram329_left_eq : splitChild? row12112Orientation.signs box12112_10_gram329_run0 0 0 3 6 (-22555017752929) false = box12112_10_gram329_left := by decide +kernel

private def box12112_10_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram329_run0 0 0 3 6 (-22555017752929) true).map Grid.toRows)
private def box12112_10_gram329_right : Option (Grid 12) := box12112_10_gram329_rightRows.map Grid.ofRows
private theorem box12112_10_gram329_right_eq : splitChild? row12112Orientation.signs box12112_10_gram329_run0 0 0 3 6 (-22555017752929) true = box12112_10_gram329_right := by decide +kernel

private def box12112_10_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram329_left.bind (run row12112Orientation.signs 25 0x6194918484616194816386906480619490638063936286906480928680639071869090639182936261309286806386326032))).map Grid.toRows)
private def box12112_10_gram330_run0 : Option (Grid 12) := box12112_10_gram330_run0Rows.map Grid.ofRows
private theorem box12112_10_gram330_run0_eq : (box12112_10_gram329_left.bind (run row12112Orientation.signs 25 0x6194918484616194816386906480619490638063936286906480928680639071869090639182936261309286806386326032)) = box12112_10_gram330_run0 := by decide +kernel

private theorem box12112_10_gram330_run : box12112_10_gram329_left.bind (run row12112Orientation.signs 25 0x6194918484616194816386906480619490638063936286906480928680639071869090639182936261309286806386326032) = box12112_10_gram330_run0 :=
  box12112_10_gram330_run0_eq

def box12112_10_gram330 : Tree 12 := .close 25 0x6194918484616194816386906480619490638063936286906480928680639071869090639182936261309286806386326032
private theorem box12112_10_gram330_checked : box12112_10_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram329_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram330_run (by decide +kernel)

private def box12112_10_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram329_right.bind (run row12112Orientation.signs 10 0x6194b263b37264806130b2767683806386326032))).map Grid.toRows)
private def box12112_10_gram331_run0 : Option (Grid 12) := box12112_10_gram331_run0Rows.map Grid.ofRows
private theorem box12112_10_gram331_run0_eq : (box12112_10_gram329_right.bind (run row12112Orientation.signs 10 0x6194b263b37264806130b2767683806386326032)) = box12112_10_gram331_run0 := by decide +kernel

private theorem box12112_10_gram331_run : box12112_10_gram329_right.bind (run row12112Orientation.signs 10 0x6194b263b37264806130b2767683806386326032) = box12112_10_gram331_run0 :=
  box12112_10_gram331_run0_eq

private def box12112_10_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram331_run0 0 0 2 8 (-77369874984236) false).map Grid.toRows)
private def box12112_10_gram331_left : Option (Grid 12) := box12112_10_gram331_leftRows.map Grid.ofRows
private theorem box12112_10_gram331_left_eq : splitChild? row12112Orientation.signs box12112_10_gram331_run0 0 0 2 8 (-77369874984236) false = box12112_10_gram331_left := by decide +kernel

private def box12112_10_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram331_run0 0 0 2 8 (-77369874984236) true).map Grid.toRows)
private def box12112_10_gram331_right : Option (Grid 12) := box12112_10_gram331_rightRows.map Grid.ofRows
private theorem box12112_10_gram331_right_eq : splitChild? row12112Orientation.signs box12112_10_gram331_run0 0 0 2 8 (-77369874984236) true = box12112_10_gram331_right := by decide +kernel

private def box12112_10_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram331_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b263a9829182b372a8529271a2519286a19472837183b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_10_gram332_run0 : Option (Grid 12) := box12112_10_gram332_run0Rows.map Grid.ofRows
private theorem box12112_10_gram332_run0_eq : (box12112_10_gram331_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b263a9829182b372a8529271a2519286a19472837183b2636582538291825182b37286328132)) = box12112_10_gram332_run0 := by decide +kernel

private theorem box12112_10_gram332_run : box12112_10_gram331_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b263a9829182b372a8529271a2519286a19472837183b2636582538291825182b37286328132) = box12112_10_gram332_run0 :=
  box12112_10_gram332_run0_eq

def box12112_10_gram332 : Tree 12 := .close 23 0x21b7b1a5a194b563b263a9829182b372a8529271a2519286a19472837183b2636582538291825182b37286328132
private theorem box12112_10_gram332_checked : box12112_10_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram331_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram332_run (by decide +kernel)

private def box12112_10_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram331_right.bind (run row12112Orientation.signs 6 0x918491828461928686328132))).map Grid.toRows)
private def box12112_10_gram333_run0 : Option (Grid 12) := box12112_10_gram333_run0Rows.map Grid.ofRows
private theorem box12112_10_gram333_run0_eq : (box12112_10_gram331_right.bind (run row12112Orientation.signs 6 0x918491828461928686328132)) = box12112_10_gram333_run0 := by decide +kernel

private theorem box12112_10_gram333_run : box12112_10_gram331_right.bind (run row12112Orientation.signs 6 0x918491828461928686328132) = box12112_10_gram333_run0 :=
  box12112_10_gram333_run0_eq

def box12112_10_gram333 : Tree 12 := .close 6 0x918491828461928686328132
private theorem box12112_10_gram333_checked : box12112_10_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram331_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram333_run (by decide +kernel)

def box12112_10_gram331 : Tree 12 := .split 10 0x6194b263b37264806130b2767683806386326032 2 8 (-77369874984236) box12112_10_gram332 box12112_10_gram333
private theorem box12112_10_gram331_checked : box12112_10_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram329_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram331_run box12112_10_gram331_left_eq box12112_10_gram331_right_eq box12112_10_gram332_checked box12112_10_gram333_checked

def box12112_10_gram329 : Tree 12 := .split 11 0x9071b165867376327032927190217283718391828132 3 6 (-22555017752929) box12112_10_gram330 box12112_10_gram331
private theorem box12112_10_gram329_checked : box12112_10_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram327_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram329_run box12112_10_gram329_left_eq box12112_10_gram329_right_eq box12112_10_gram330_checked box12112_10_gram331_checked

def box12112_10_gram327 : Tree 12 := .split 3 0x936265326130 2 8 (-89047139133546) box12112_10_gram328 box12112_10_gram329
private theorem box12112_10_gram327_checked : box12112_10_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram326_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram327_run box12112_10_gram327_left_eq box12112_10_gram327_right_eq box12112_10_gram328_checked box12112_10_gram329_checked

private def box12112_10_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram326_right.bind (run row12112Orientation.signs 2 0xb1626130))).map Grid.toRows)
private def box12112_10_gram334_run0 : Option (Grid 12) := box12112_10_gram334_run0Rows.map Grid.ofRows
private theorem box12112_10_gram334_run0_eq : (box12112_10_gram326_right.bind (run row12112Orientation.signs 2 0xb1626130)) = box12112_10_gram334_run0 := by decide +kernel

private theorem box12112_10_gram334_run : box12112_10_gram326_right.bind (run row12112Orientation.signs 2 0xb1626130) = box12112_10_gram334_run0 :=
  box12112_10_gram334_run0_eq

private def box12112_10_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram334_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram334_left : Option (Grid 12) := box12112_10_gram334_leftRows.map Grid.ofRows
private theorem box12112_10_gram334_left_eq : splitChild? row12112Orientation.signs box12112_10_gram334_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram334_left := by decide +kernel

private def box12112_10_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram334_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram334_right : Option (Grid 12) := box12112_10_gram334_rightRows.map Grid.ofRows
private theorem box12112_10_gram334_right_eq : splitChild? row12112Orientation.signs box12112_10_gram334_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram334_right := by decide +kernel

private def box12112_10_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram334_left.bind (run row12112Orientation.signs 5 0x90217683728386328132))).map Grid.toRows)
private def box12112_10_gram335_run0 : Option (Grid 12) := box12112_10_gram335_run0Rows.map Grid.ofRows
private theorem box12112_10_gram335_run0_eq : (box12112_10_gram334_left.bind (run row12112Orientation.signs 5 0x90217683728386328132)) = box12112_10_gram335_run0 := by decide +kernel

private theorem box12112_10_gram335_run : box12112_10_gram334_left.bind (run row12112Orientation.signs 5 0x90217683728386328132) = box12112_10_gram335_run0 :=
  box12112_10_gram335_run0_eq

private def box12112_10_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram335_run0 0 0 3 6 (1463627239814) false).map Grid.toRows)
private def box12112_10_gram335_left : Option (Grid 12) := box12112_10_gram335_leftRows.map Grid.ofRows
private theorem box12112_10_gram335_left_eq : splitChild? row12112Orientation.signs box12112_10_gram335_run0 0 0 3 6 (1463627239814) false = box12112_10_gram335_left := by decide +kernel

private def box12112_10_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram335_run0 0 0 3 6 (1463627239814) true).map Grid.toRows)
private def box12112_10_gram335_right : Option (Grid 12) := box12112_10_gram335_rightRows.map Grid.ofRows
private theorem box12112_10_gram335_right_eq : splitChild? row12112Orientation.signs box12112_10_gram335_run0 0 0 3 6 (1463627239814) true = box12112_10_gram335_right := by decide +kernel

private def box12112_10_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram335_left.bind (run row12112Orientation.signs 32 0x86418690849064806198908681638063908284919271907186909183718381639063806393628690813092868063907186907063927190717683918386739063706393628632763261326032))).map Grid.toRows)
private def box12112_10_gram336_run0 : Option (Grid 12) := box12112_10_gram336_run0Rows.map Grid.ofRows
private theorem box12112_10_gram336_run0_eq : (box12112_10_gram335_left.bind (run row12112Orientation.signs 32 0x86418690849064806198908681638063908284919271907186909183718381639063806393628690813092868063907186907063927190717683918386739063706393628632763261326032)) = box12112_10_gram336_run0 := by decide +kernel

private def box12112_10_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram336_run0.bind (run row12112Orientation.signs 6 0x864186908490648061989086))).map Grid.toRows)
private def box12112_10_gram336_run32 : Option (Grid 12) := box12112_10_gram336_run32Rows.map Grid.ofRows
private theorem box12112_10_gram336_run32_eq : (box12112_10_gram336_run0.bind (run row12112Orientation.signs 6 0x864186908490648061989086)) = box12112_10_gram336_run32 := by decide +kernel

private theorem box12112_10_gram336_run : box12112_10_gram335_left.bind (run row12112Orientation.signs 38 0x86418690849064806198908681638063908284919271907186909183718381639063806393628690813092868063907186907063927190717683918386739063706393628632763261326032) = box12112_10_gram336_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x86418690849064806198908681638063908284919271907186909183718381639063806393628690813092868063907186907063927190717683918386739063706393628632763261326032 box12112_10_gram336_run0_eq (box12112_10_gram336_run32_eq)

def box12112_10_gram336 : Tree 12 := .close 38 0x86418690849064806198908681638063908284919271907186909183718381639063806393628690813092868063907186907063927190717683918386739063706393628632763261326032
private theorem box12112_10_gram336_checked : box12112_10_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram335_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram336_run (by decide +kernel)

private def box12112_10_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram335_right.bind (run row12112Orientation.signs 32 0xb263726390638063b37293627132927190717683b2637263b372713286907683b2637263806386908130b3767683806386908063907186909063706390717683918370639362865265326032))).map Grid.toRows)
private def box12112_10_gram337_run0 : Option (Grid 12) := box12112_10_gram337_run0Rows.map Grid.ofRows
private theorem box12112_10_gram337_run0_eq : (box12112_10_gram335_right.bind (run row12112Orientation.signs 32 0xb263726390638063b37293627132927190717683b2637263b372713286907683b2637263806386908130b3767683806386908063907186909063706390717683918370639362865265326032)) = box12112_10_gram337_run0 := by decide +kernel

private def box12112_10_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram337_run0.bind (run row12112Orientation.signs 6 0xb263726390638063b3729362))).map Grid.toRows)
private def box12112_10_gram337_run32 : Option (Grid 12) := box12112_10_gram337_run32Rows.map Grid.ofRows
private theorem box12112_10_gram337_run32_eq : (box12112_10_gram337_run0.bind (run row12112Orientation.signs 6 0xb263726390638063b3729362)) = box12112_10_gram337_run32 := by decide +kernel

private theorem box12112_10_gram337_run : box12112_10_gram335_right.bind (run row12112Orientation.signs 38 0xb263726390638063b37293627132927190717683b2637263b372713286907683b2637263806386908130b3767683806386908063907186909063706390717683918370639362865265326032) = box12112_10_gram337_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb263726390638063b37293627132927190717683b2637263b372713286907683b2637263806386908130b3767683806386908063907186909063706390717683918370639362865265326032 box12112_10_gram337_run0_eq (box12112_10_gram337_run32_eq)

private def box12112_10_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram337_run32 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram337_left : Option (Grid 12) := box12112_10_gram337_leftRows.map Grid.ofRows
private theorem box12112_10_gram337_left_eq : splitChild? row12112Orientation.signs box12112_10_gram337_run32 0 0 2 8 (-100724403282856) false = box12112_10_gram337_left := by decide +kernel

private def box12112_10_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram337_run32 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram337_right : Option (Grid 12) := box12112_10_gram337_rightRows.map Grid.ofRows
private theorem box12112_10_gram337_right_eq : splitChild? row12112Orientation.signs box12112_10_gram337_run32 0 0 2 8 (-100724403282856) true = box12112_10_gram337_right := by decide +kernel

private def box12112_10_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram337_left.bind (run row12112Orientation.signs 13 0x8192817291527132729192719721958692867283958265828632))).map Grid.toRows)
private def box12112_10_gram338_run0 : Option (Grid 12) := box12112_10_gram338_run0Rows.map Grid.ofRows
private theorem box12112_10_gram338_run0_eq : (box12112_10_gram337_left.bind (run row12112Orientation.signs 13 0x8192817291527132729192719721958692867283958265828632)) = box12112_10_gram338_run0 := by decide +kernel

private theorem box12112_10_gram338_run : box12112_10_gram337_left.bind (run row12112Orientation.signs 13 0x8192817291527132729192719721958692867283958265828632) = box12112_10_gram338_run0 :=
  box12112_10_gram338_run0_eq

def box12112_10_gram338 : Tree 12 := .close 13 0x8192817291527132729192719721958692867283958265828632
private theorem box12112_10_gram338_checked : box12112_10_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram337_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram338_run (by decide +kernel)

private def box12112_10_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram337_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a1949183b563b26365829382b37293628690928672837183b263806353825182b372813290718690))).map Grid.toRows)
private def box12112_10_gram339_run0 : Option (Grid 12) := box12112_10_gram339_run0Rows.map Grid.ofRows
private theorem box12112_10_gram339_run0_eq : (box12112_10_gram337_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a1949183b563b26365829382b37293628690928672837183b263806353825182b372813290718690)) = box12112_10_gram339_run0 := by decide +kernel

private theorem box12112_10_gram339_run : box12112_10_gram337_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a1949183b563b26365829382b37293628690928672837183b263806353825182b372813290718690) = box12112_10_gram339_run0 :=
  box12112_10_gram339_run0_eq

def box12112_10_gram339 : Tree 12 := .close 22 0x21b7b1a5a1949183b563b26365829382b37293628690928672837183b263806353825182b372813290718690
private theorem box12112_10_gram339_checked : box12112_10_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram337_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram339_run (by decide +kernel)

def box12112_10_gram337 : Tree 12 := .split 38 0xb263726390638063b37293627132927190717683b2637263b372713286907683b2637263806386908130b3767683806386908063907186909063706390717683918370639362865265326032 2 8 (-100724403282856) box12112_10_gram338 box12112_10_gram339
private theorem box12112_10_gram337_checked : box12112_10_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram335_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram337_run box12112_10_gram337_left_eq box12112_10_gram337_right_eq box12112_10_gram338_checked box12112_10_gram339_checked

def box12112_10_gram335 : Tree 12 := .split 5 0x90217683728386328132 3 6 (1463627239814) box12112_10_gram336 box12112_10_gram337
private theorem box12112_10_gram335_checked : box12112_10_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram334_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram335_run box12112_10_gram335_left_eq box12112_10_gram335_right_eq box12112_10_gram336_checked box12112_10_gram337_checked

private def box12112_10_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram334_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b37286328673b26376329021428572838132))).map Grid.toRows)
private def box12112_10_gram340_run0 : Option (Grid 12) := box12112_10_gram340_run0Rows.map Grid.ofRows
private theorem box12112_10_gram340_run0_eq : (box12112_10_gram334_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b37286328673b26376329021428572838132)) = box12112_10_gram340_run0 := by decide +kernel

private theorem box12112_10_gram340_run : box12112_10_gram334_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b37286328673b26376329021428572838132) = box12112_10_gram340_run0 :=
  box12112_10_gram340_run0_eq

private def box12112_10_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram340_run0 0 0 3 6 (1463627239814) false).map Grid.toRows)
private def box12112_10_gram340_left : Option (Grid 12) := box12112_10_gram340_leftRows.map Grid.ofRows
private theorem box12112_10_gram340_left_eq : splitChild? row12112Orientation.signs box12112_10_gram340_run0 0 0 3 6 (1463627239814) false = box12112_10_gram340_left := by decide +kernel

private def box12112_10_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram340_run0 0 0 3 6 (1463627239814) true).map Grid.toRows)
private def box12112_10_gram340_right : Option (Grid 12) := box12112_10_gram340_rightRows.map Grid.ofRows
private theorem box12112_10_gram340_right_eq : splitChild? row12112Orientation.signs box12112_10_gram340_run0 0 0 3 6 (1463627239814) true = box12112_10_gram340_right := by decide +kernel

private def box12112_10_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram340_left.bind (run row12112Orientation.signs 32 0xb3879286b8738673b86380638690b38776b3b86390638063936290718690b3879286b8738673b863b26390638063706393629071b387928676b3b8738673b8637063918271329271b387928676b3b8738673b8637263b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372653261326032))).map Grid.toRows)
private def box12112_10_gram341_run0 : Option (Grid 12) := box12112_10_gram341_run0Rows.map Grid.ofRows
private theorem box12112_10_gram341_run0_eq : (box12112_10_gram340_left.bind (run row12112Orientation.signs 32 0xb3879286b8738673b86380638690b38776b3b86390638063936290718690b3879286b8738673b863b26390638063706393629071b387928676b3b8738673b8637063918271329271b387928676b3b8738673b8637263b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372653261326032)) = box12112_10_gram341_run0 := by decide +kernel

private def box12112_10_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram341_run0.bind (run row12112Orientation.signs 32 0xb3879286b8738673b86380638690b38776b3b86390638063936290718690b3879286b8738673b863b26390638063706393629071b387928676b3b8738673b8637063918271329271b387))).map Grid.toRows)
private def box12112_10_gram341_run32 : Option (Grid 12) := box12112_10_gram341_run32Rows.map Grid.ofRows
private theorem box12112_10_gram341_run32_eq : (box12112_10_gram341_run0.bind (run row12112Orientation.signs 32 0xb3879286b8738673b86380638690b38776b3b86390638063936290718690b3879286b8738673b863b26390638063706393629071b387928676b3b8738673b8637063918271329271b387)) = box12112_10_gram341_run32 := by decide +kernel

private def box12112_10_gram341_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram341_run32.bind (run row12112Orientation.signs 5 0xb3879286b8738673b863))).map Grid.toRows)
private def box12112_10_gram341_run64 : Option (Grid 12) := box12112_10_gram341_run64Rows.map Grid.ofRows
private theorem box12112_10_gram341_run64_eq : (box12112_10_gram341_run32.bind (run row12112Orientation.signs 5 0xb3879286b8738673b863)) = box12112_10_gram341_run64 := by decide +kernel

private theorem box12112_10_gram341_run : box12112_10_gram340_left.bind (run row12112Orientation.signs 69 0xb3879286b8738673b86380638690b38776b3b86390638063936290718690b3879286b8738673b863b26390638063706393629071b387928676b3b8738673b8637063918271329271b387928676b3b8738673b8637263b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372653261326032) = box12112_10_gram341_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0xb3879286b8738673b86380638690b38776b3b86390638063936290718690b3879286b8738673b863b26390638063706393629071b387928676b3b8738673b8637063918271329271b387928676b3b8738673b8637263b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372653261326032 box12112_10_gram341_run0_eq (run_from_eq row12112Orientation.signs 32 5 0xb3879286b8738673b86380638690b38776b3b86390638063936290718690b3879286b8738673b863b26390638063706393629071b387928676b3b8738673b8637063918271329271b387 box12112_10_gram341_run32_eq (box12112_10_gram341_run64_eq))

private def box12112_10_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram341_run64 0 0 2 8 (-77369874984236) false).map Grid.toRows)
private def box12112_10_gram341_left : Option (Grid 12) := box12112_10_gram341_leftRows.map Grid.ofRows
private theorem box12112_10_gram341_left_eq : splitChild? row12112Orientation.signs box12112_10_gram341_run64 0 0 2 8 (-77369874984236) false = box12112_10_gram341_left := by decide +kernel

private def box12112_10_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram341_run64 0 0 2 8 (-77369874984236) true).map Grid.toRows)
private def box12112_10_gram341_right : Option (Grid 12) := box12112_10_gram341_rightRows.map Grid.ofRows
private theorem box12112_10_gram341_right_eq : splitChild? row12112Orientation.signs box12112_10_gram341_run64 0 0 2 8 (-77369874984236) true = box12112_10_gram341_right := by decide +kernel

private def box12112_10_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram341_left.bind (run row12112Orientation.signs 8 0xb1a5a194b563658291825182b1328132))).map Grid.toRows)
private def box12112_10_gram342_run0 : Option (Grid 12) := box12112_10_gram342_run0Rows.map Grid.ofRows
private theorem box12112_10_gram342_run0_eq : (box12112_10_gram341_left.bind (run row12112Orientation.signs 8 0xb1a5a194b563658291825182b1328132)) = box12112_10_gram342_run0 := by decide +kernel

private theorem box12112_10_gram342_run : box12112_10_gram341_left.bind (run row12112Orientation.signs 8 0xb1a5a194b563658291825182b1328132) = box12112_10_gram342_run0 :=
  box12112_10_gram342_run0_eq

def box12112_10_gram342 : Tree 12 := .close 8 0xb1a5a194b563658291825182b1328132
private theorem box12112_10_gram342_checked : box12112_10_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram341_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram342_run (by decide +kernel)

private def box12112_10_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram341_right.bind (run row12112Orientation.signs 16 0x71b6b1a5a194619476b376837183b56365825382918251828632b13281326480))).map Grid.toRows)
private def box12112_10_gram343_run0 : Option (Grid 12) := box12112_10_gram343_run0Rows.map Grid.ofRows
private theorem box12112_10_gram343_run0_eq : (box12112_10_gram341_right.bind (run row12112Orientation.signs 16 0x71b6b1a5a194619476b376837183b56365825382918251828632b13281326480)) = box12112_10_gram343_run0 := by decide +kernel

private theorem box12112_10_gram343_run : box12112_10_gram341_right.bind (run row12112Orientation.signs 16 0x71b6b1a5a194619476b376837183b56365825382918251828632b13281326480) = box12112_10_gram343_run0 :=
  box12112_10_gram343_run0_eq

def box12112_10_gram343 : Tree 12 := .close 16 0x71b6b1a5a194619476b376837183b56365825382918251828632b13281326480
private theorem box12112_10_gram343_checked : box12112_10_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram341_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram343_run (by decide +kernel)

def box12112_10_gram341 : Tree 12 := .split 69 0xb3879286b8738673b86380638690b38776b3b86390638063936290718690b3879286b8738673b863b26390638063706393629071b387928676b3b8738673b8637063918271329271b387928676b3b8738673b8637263b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372653261326032 2 8 (-77369874984236) box12112_10_gram342 box12112_10_gram343
private theorem box12112_10_gram341_checked : box12112_10_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram340_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram341_run box12112_10_gram341_left_eq box12112_10_gram341_right_eq box12112_10_gram342_checked box12112_10_gram343_checked

private def box12112_10_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram340_right.bind (run row12112Orientation.signs 19 0x6194918264804031806343b2b263b387b873b863b387b873b863b387b873b863b37286326132))).map Grid.toRows)
private def box12112_10_gram344_run0 : Option (Grid 12) := box12112_10_gram344_run0Rows.map Grid.ofRows
private theorem box12112_10_gram344_run0_eq : (box12112_10_gram340_right.bind (run row12112Orientation.signs 19 0x6194918264804031806343b2b263b387b873b863b387b873b863b387b873b863b37286326132)) = box12112_10_gram344_run0 := by decide +kernel

private theorem box12112_10_gram344_run : box12112_10_gram340_right.bind (run row12112Orientation.signs 19 0x6194918264804031806343b2b263b387b873b863b387b873b863b387b873b863b37286326132) = box12112_10_gram344_run0 :=
  box12112_10_gram344_run0_eq

def box12112_10_gram344 : Tree 12 := .close 19 0x6194918264804031806343b2b263b387b873b863b387b873b863b387b873b863b37286326132
private theorem box12112_10_gram344_checked : box12112_10_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram340_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram344_run (by decide +kernel)

def box12112_10_gram340 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b37286328673b26376329021428572838132 3 6 (1463627239814) box12112_10_gram341 box12112_10_gram344
private theorem box12112_10_gram340_checked : box12112_10_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram334_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram340_run box12112_10_gram340_left_eq box12112_10_gram340_right_eq box12112_10_gram341_checked box12112_10_gram344_checked

def box12112_10_gram334 : Tree 12 := .split 2 0xb1626130 2 8 (-89047139133546) box12112_10_gram335 box12112_10_gram340
private theorem box12112_10_gram334_checked : box12112_10_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram326_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram334_run box12112_10_gram334_left_eq box12112_10_gram334_right_eq box12112_10_gram335_checked box12112_10_gram340_checked

def box12112_10_gram326 : Tree 12 := .split 2 0x92717283 3 6 (-10545695256557) box12112_10_gram327 box12112_10_gram334
private theorem box12112_10_gram326_checked : box12112_10_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram325_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram326_run box12112_10_gram326_left_eq box12112_10_gram326_right_eq box12112_10_gram327_checked box12112_10_gram334_checked

private def box12112_10_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram325_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132))).map Grid.toRows)
private def box12112_10_gram345_run0 : Option (Grid 12) := box12112_10_gram345_run0Rows.map Grid.ofRows
private theorem box12112_10_gram345_run0_eq : (box12112_10_gram325_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132)) = box12112_10_gram345_run0 := by decide +kernel

private theorem box12112_10_gram345_run : box12112_10_gram325_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132) = box12112_10_gram345_run0 :=
  box12112_10_gram345_run0_eq

def box12112_10_gram345 : Tree 12 := .close 9 0x432043984285936292718421428572838132
private theorem box12112_10_gram345_checked : box12112_10_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram325_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram345_run (by decide +kernel)

def box12112_10_gram325 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-65692610834926) box12112_10_gram326 box12112_10_gram345
private theorem box12112_10_gram325_checked : box12112_10_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram315_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram325_run box12112_10_gram325_left_eq box12112_10_gram325_right_eq box12112_10_gram326_checked box12112_10_gram345_checked

def box12112_10_gram315 : Tree 12 := .split 14 0x32102130421032102130321021303210213032102130321072302130 3 6 (-34564340249300) box12112_10_gram316 box12112_10_gram325
theorem box12112_10_gram315_checked : box12112_10_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram223_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram315_run box12112_10_gram315_left_eq box12112_10_gram315_right_eq box12112_10_gram316_checked box12112_10_gram325_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
