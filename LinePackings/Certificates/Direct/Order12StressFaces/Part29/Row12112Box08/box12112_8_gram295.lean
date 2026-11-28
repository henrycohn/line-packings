module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_8_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram207_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213032102130321021306320))).map Grid.toRows)
private def box12112_8_gram295_run0 : Option (Grid 12) := box12112_8_gram295_run0Rows.map Grid.ofRows
private theorem box12112_8_gram295_run0_eq : (box12112_8_gram207_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213032102130321021306320)) = box12112_8_gram295_run0 := by decide +kernel

private theorem box12112_8_gram295_run : box12112_8_gram207_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213032102130321021306320) = box12112_8_gram295_run0 :=
  box12112_8_gram295_run0_eq

private def box12112_8_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram295_run0 0 0 3 6 (-35484746061326) false).map Grid.toRows)
private def box12112_8_gram295_left : Option (Grid 12) := box12112_8_gram295_leftRows.map Grid.ofRows
private theorem box12112_8_gram295_left_eq : splitChild? row12112Orientation.signs box12112_8_gram295_run0 0 0 3 6 (-35484746061326) false = box12112_8_gram295_left := by decide +kernel

private def box12112_8_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram295_run0 0 0 3 6 (-35484746061326) true).map Grid.toRows)
private def box12112_8_gram295_right : Option (Grid 12) := box12112_8_gram295_rightRows.map Grid.ofRows
private theorem box12112_8_gram295_right_eq : splitChild? row12112Orientation.signs box12112_8_gram295_run0 0 0 3 6 (-35484746061326) true = box12112_8_gram295_right := by decide +kernel

private def box12112_8_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram295_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_8_gram296_run0 : Option (Grid 12) := box12112_8_gram296_run0Rows.map Grid.ofRows
private theorem box12112_8_gram296_run0_eq : (box12112_8_gram295_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_8_gram296_run0 := by decide +kernel

private theorem box12112_8_gram296_run : box12112_8_gram295_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_8_gram296_run0 :=
  box12112_8_gram296_run0_eq

private def box12112_8_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram296_run0 0 0 2 8 (-64791291125861) false).map Grid.toRows)
private def box12112_8_gram296_left : Option (Grid 12) := box12112_8_gram296_leftRows.map Grid.ofRows
private theorem box12112_8_gram296_left_eq : splitChild? row12112Orientation.signs box12112_8_gram296_run0 0 0 2 8 (-64791291125861) false = box12112_8_gram296_left := by decide +kernel

private def box12112_8_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram296_run0 0 0 2 8 (-64791291125861) true).map Grid.toRows)
private def box12112_8_gram296_right : Option (Grid 12) := box12112_8_gram296_rightRows.map Grid.ofRows
private theorem box12112_8_gram296_right_eq : splitChild? row12112Orientation.signs box12112_8_gram296_run0 0 0 2 8 (-64791291125861) true = box12112_8_gram296_right := by decide +kernel

private def box12112_8_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram296_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_8_gram297_run0 : Option (Grid 12) := box12112_8_gram297_run0Rows.map Grid.ofRows
private theorem box12112_8_gram297_run0_eq : (box12112_8_gram296_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_8_gram297_run0 := by decide +kernel

private theorem box12112_8_gram297_run : box12112_8_gram296_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_8_gram297_run0 :=
  box12112_8_gram297_run0_eq

private def box12112_8_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram297_run0 0 0 3 6 (-59558559229133) false).map Grid.toRows)
private def box12112_8_gram297_left : Option (Grid 12) := box12112_8_gram297_leftRows.map Grid.ofRows
private theorem box12112_8_gram297_left_eq : splitChild? row12112Orientation.signs box12112_8_gram297_run0 0 0 3 6 (-59558559229133) false = box12112_8_gram297_left := by decide +kernel

private def box12112_8_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram297_run0 0 0 3 6 (-59558559229133) true).map Grid.toRows)
private def box12112_8_gram297_right : Option (Grid 12) := box12112_8_gram297_rightRows.map Grid.ofRows
private theorem box12112_8_gram297_right_eq : splitChild? row12112Orientation.signs box12112_8_gram297_run0 0 0 3 6 (-59558559229133) true = box12112_8_gram297_right := by decide +kernel

private def box12112_8_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram297_left.bind (run row12112Orientation.signs 10 0x9862865265988296928692858673956286326532))).map Grid.toRows)
private def box12112_8_gram298_run0 : Option (Grid 12) := box12112_8_gram298_run0Rows.map Grid.ofRows
private theorem box12112_8_gram298_run0_eq : (box12112_8_gram297_left.bind (run row12112Orientation.signs 10 0x9862865265988296928692858673956286326532)) = box12112_8_gram298_run0 := by decide +kernel

private theorem box12112_8_gram298_run : box12112_8_gram297_left.bind (run row12112Orientation.signs 10 0x9862865265988296928692858673956286326532) = box12112_8_gram298_run0 :=
  box12112_8_gram298_run0_eq

def box12112_8_gram298 : Tree 12 := .close 10 0x9862865265988296928692858673956286326532
private theorem box12112_8_gram298_checked : box12112_8_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram297_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram298_run (by decide +kernel)

private def box12112_8_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram297_right.bind (run row12112Orientation.signs 2 0x95626532))).map Grid.toRows)
private def box12112_8_gram299_run0 : Option (Grid 12) := box12112_8_gram299_run0Rows.map Grid.ofRows
private theorem box12112_8_gram299_run0_eq : (box12112_8_gram297_right.bind (run row12112Orientation.signs 2 0x95626532)) = box12112_8_gram299_run0 := by decide +kernel

private theorem box12112_8_gram299_run : box12112_8_gram297_right.bind (run row12112Orientation.signs 2 0x95626532) = box12112_8_gram299_run0 :=
  box12112_8_gram299_run0_eq

private def box12112_8_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram299_run0 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram299_left : Option (Grid 12) := box12112_8_gram299_leftRows.map Grid.ofRows
private theorem box12112_8_gram299_left_eq : splitChild? row12112Orientation.signs box12112_8_gram299_run0 0 0 2 8 (-88234466724836) false = box12112_8_gram299_left := by decide +kernel

private def box12112_8_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram299_run0 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram299_right : Option (Grid 12) := box12112_8_gram299_rightRows.map Grid.ofRows
private theorem box12112_8_gram299_right_eq : splitChild? row12112Orientation.signs box12112_8_gram299_run0 0 0 2 8 (-88234466724836) true = box12112_8_gram299_right := by decide +kernel

private def box12112_8_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram299_left.bind (run row12112Orientation.signs 3 0x829692858632))).map Grid.toRows)
private def box12112_8_gram300_run0 : Option (Grid 12) := box12112_8_gram300_run0Rows.map Grid.ofRows
private theorem box12112_8_gram300_run0_eq : (box12112_8_gram299_left.bind (run row12112Orientation.signs 3 0x829692858632)) = box12112_8_gram300_run0 := by decide +kernel

private theorem box12112_8_gram300_run : box12112_8_gram299_left.bind (run row12112Orientation.signs 3 0x829692858632) = box12112_8_gram300_run0 :=
  box12112_8_gram300_run0_eq

def box12112_8_gram300 : Tree 12 := .close 3 0x829692858632
private theorem box12112_8_gram300_checked : box12112_8_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram299_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram300_run (by decide +kernel)

private def box12112_8_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram299_right.bind (run row12112Orientation.signs 10 0x9071867370329271902172837183918281328032))).map Grid.toRows)
private def box12112_8_gram301_run0 : Option (Grid 12) := box12112_8_gram301_run0Rows.map Grid.ofRows
private theorem box12112_8_gram301_run0_eq : (box12112_8_gram299_right.bind (run row12112Orientation.signs 10 0x9071867370329271902172837183918281328032)) = box12112_8_gram301_run0 := by decide +kernel

private theorem box12112_8_gram301_run : box12112_8_gram299_right.bind (run row12112Orientation.signs 10 0x9071867370329271902172837183918281328032) = box12112_8_gram301_run0 :=
  box12112_8_gram301_run0_eq

private def box12112_8_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram301_run0 0 0 3 6 (-47521652645230) false).map Grid.toRows)
private def box12112_8_gram301_left : Option (Grid 12) := box12112_8_gram301_leftRows.map Grid.ofRows
private theorem box12112_8_gram301_left_eq : splitChild? row12112Orientation.signs box12112_8_gram301_run0 0 0 3 6 (-47521652645230) false = box12112_8_gram301_left := by decide +kernel

private def box12112_8_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram301_run0 0 0 3 6 (-47521652645230) true).map Grid.toRows)
private def box12112_8_gram301_right : Option (Grid 12) := box12112_8_gram301_rightRows.map Grid.ofRows
private theorem box12112_8_gram301_right_eq : splitChild? row12112Orientation.signs box12112_8_gram301_run0 0 0 3 6 (-47521652645230) true = box12112_8_gram301_right := by decide +kernel

private def box12112_8_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram301_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_8_gram302_run0 : Option (Grid 12) := box12112_8_gram302_run0Rows.map Grid.ofRows
private theorem box12112_8_gram302_run0_eq : (box12112_8_gram301_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_8_gram302_run0 := by decide +kernel

private theorem box12112_8_gram302_run : box12112_8_gram301_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_8_gram302_run0 :=
  box12112_8_gram302_run0_eq

def box12112_8_gram302 : Tree 12 := .close 3 0x829692868632
private theorem box12112_8_gram302_checked : box12112_8_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram301_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram302_run (by decide +kernel)

private def box12112_8_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram301_right.bind (run row12112Orientation.signs 23 0x64838491439143818461869064806198918290829362906286909286806390628690613092868673906276326032))).map Grid.toRows)
private def box12112_8_gram303_run0 : Option (Grid 12) := box12112_8_gram303_run0Rows.map Grid.ofRows
private theorem box12112_8_gram303_run0_eq : (box12112_8_gram301_right.bind (run row12112Orientation.signs 23 0x64838491439143818461869064806198918290829362906286909286806390628690613092868673906276326032)) = box12112_8_gram303_run0 := by decide +kernel

private theorem box12112_8_gram303_run : box12112_8_gram301_right.bind (run row12112Orientation.signs 23 0x64838491439143818461869064806198918290829362906286909286806390628690613092868673906276326032) = box12112_8_gram303_run0 :=
  box12112_8_gram303_run0_eq

def box12112_8_gram303 : Tree 12 := .close 23 0x64838491439143818461869064806198918290829362906286909286806390628690613092868673906276326032
private theorem box12112_8_gram303_checked : box12112_8_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram301_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram303_run (by decide +kernel)

def box12112_8_gram301 : Tree 12 := .split 10 0x9071867370329271902172837183918281328032 3 6 (-47521652645230) box12112_8_gram302 box12112_8_gram303
private theorem box12112_8_gram301_checked : box12112_8_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram299_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram301_run box12112_8_gram301_left_eq box12112_8_gram301_right_eq box12112_8_gram302_checked box12112_8_gram303_checked

def box12112_8_gram299 : Tree 12 := .split 2 0x95626532 2 8 (-88234466724836) box12112_8_gram300 box12112_8_gram301
private theorem box12112_8_gram299_checked : box12112_8_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram297_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram299_run box12112_8_gram299_left_eq box12112_8_gram299_right_eq box12112_8_gram300_checked box12112_8_gram301_checked

def box12112_8_gram297 : Tree 12 := .split 3 0x927172838632 3 6 (-59558559229133) box12112_8_gram298 box12112_8_gram299
private theorem box12112_8_gram297_checked : box12112_8_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram296_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram297_run box12112_8_gram297_left_eq box12112_8_gram297_right_eq box12112_8_gram298_checked box12112_8_gram299_checked

private def box12112_8_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram296_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132))).map Grid.toRows)
private def box12112_8_gram304_run0 : Option (Grid 12) := box12112_8_gram304_run0Rows.map Grid.ofRows
private theorem box12112_8_gram304_run0_eq : (box12112_8_gram296_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132)) = box12112_8_gram304_run0 := by decide +kernel

private theorem box12112_8_gram304_run : box12112_8_gram296_right.bind (run row12112Orientation.signs 6 0x432142854381842142858132) = box12112_8_gram304_run0 :=
  box12112_8_gram304_run0_eq

def box12112_8_gram304 : Tree 12 := .close 6 0x432142854381842142858132
private theorem box12112_8_gram304_checked : box12112_8_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram296_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram304_run (by decide +kernel)

def box12112_8_gram296 : Tree 12 := .split 1 0x7263 2 8 (-64791291125861) box12112_8_gram297 box12112_8_gram304
private theorem box12112_8_gram296_checked : box12112_8_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram295_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram296_run box12112_8_gram296_left_eq box12112_8_gram296_right_eq box12112_8_gram297_checked box12112_8_gram304_checked

private def box12112_8_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram295_right.bind (run row12112Orientation.signs 3 0x512050636032))).map Grid.toRows)
private def box12112_8_gram305_run0 : Option (Grid 12) := box12112_8_gram305_run0Rows.map Grid.ofRows
private theorem box12112_8_gram305_run0_eq : (box12112_8_gram295_right.bind (run row12112Orientation.signs 3 0x512050636032)) = box12112_8_gram305_run0 := by decide +kernel

private theorem box12112_8_gram305_run : box12112_8_gram295_right.bind (run row12112Orientation.signs 3 0x512050636032) = box12112_8_gram305_run0 :=
  box12112_8_gram305_run0_eq

private def box12112_8_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram305_run0 0 0 2 8 (-64791291125861) false).map Grid.toRows)
private def box12112_8_gram305_left : Option (Grid 12) := box12112_8_gram305_leftRows.map Grid.ofRows
private theorem box12112_8_gram305_left_eq : splitChild? row12112Orientation.signs box12112_8_gram305_run0 0 0 2 8 (-64791291125861) false = box12112_8_gram305_left := by decide +kernel

private def box12112_8_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram305_run0 0 0 2 8 (-64791291125861) true).map Grid.toRows)
private def box12112_8_gram305_right : Option (Grid 12) := box12112_8_gram305_rightRows.map Grid.ofRows
private theorem box12112_8_gram305_right_eq : splitChild? row12112Orientation.signs box12112_8_gram305_run0 0 0 2 8 (-64791291125861) true = box12112_8_gram305_right := by decide +kernel

private def box12112_8_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram305_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_8_gram306_run0 : Option (Grid 12) := box12112_8_gram306_run0Rows.map Grid.ofRows
private theorem box12112_8_gram306_run0_eq : (box12112_8_gram305_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_8_gram306_run0 := by decide +kernel

private theorem box12112_8_gram306_run : box12112_8_gram305_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_8_gram306_run0 :=
  box12112_8_gram306_run0_eq

private def box12112_8_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram306_run0 0 0 3 6 (-11410932893519) false).map Grid.toRows)
private def box12112_8_gram306_left : Option (Grid 12) := box12112_8_gram306_leftRows.map Grid.ofRows
private theorem box12112_8_gram306_left_eq : splitChild? row12112Orientation.signs box12112_8_gram306_run0 0 0 3 6 (-11410932893519) false = box12112_8_gram306_left := by decide +kernel

private def box12112_8_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram306_run0 0 0 3 6 (-11410932893519) true).map Grid.toRows)
private def box12112_8_gram306_right : Option (Grid 12) := box12112_8_gram306_rightRows.map Grid.ofRows
private theorem box12112_8_gram306_right_eq : splitChild? row12112Orientation.signs box12112_8_gram306_run0 0 0 3 6 (-11410932893519) true = box12112_8_gram306_right := by decide +kernel

private def box12112_8_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram306_left.bind (run row12112Orientation.signs 3 0x726393626532))).map Grid.toRows)
private def box12112_8_gram307_run0 : Option (Grid 12) := box12112_8_gram307_run0Rows.map Grid.ofRows
private theorem box12112_8_gram307_run0_eq : (box12112_8_gram306_left.bind (run row12112Orientation.signs 3 0x726393626532)) = box12112_8_gram307_run0 := by decide +kernel

private theorem box12112_8_gram307_run : box12112_8_gram306_left.bind (run row12112Orientation.signs 3 0x726393626532) = box12112_8_gram307_run0 :=
  box12112_8_gram307_run0_eq

private def box12112_8_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram307_run0 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram307_left : Option (Grid 12) := box12112_8_gram307_leftRows.map Grid.ofRows
private theorem box12112_8_gram307_left_eq : splitChild? row12112Orientation.signs box12112_8_gram307_run0 0 0 2 8 (-88234466724836) false = box12112_8_gram307_left := by decide +kernel

private def box12112_8_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram307_run0 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram307_right : Option (Grid 12) := box12112_8_gram307_rightRows.map Grid.ofRows
private theorem box12112_8_gram307_right_eq : splitChild? row12112Orientation.signs box12112_8_gram307_run0 0 0 2 8 (-88234466724836) true = box12112_8_gram307_right := by decide +kernel

private def box12112_8_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram307_left.bind (run row12112Orientation.signs 18 0x928692858692958295628652927165988296728386328296956292717283918386328132))).map Grid.toRows)
private def box12112_8_gram308_run0 : Option (Grid 12) := box12112_8_gram308_run0Rows.map Grid.ofRows
private theorem box12112_8_gram308_run0_eq : (box12112_8_gram307_left.bind (run row12112Orientation.signs 18 0x928692858692958295628652927165988296728386328296956292717283918386328132)) = box12112_8_gram308_run0 := by decide +kernel

private theorem box12112_8_gram308_run : box12112_8_gram307_left.bind (run row12112Orientation.signs 18 0x928692858692958295628652927165988296728386328296956292717283918386328132) = box12112_8_gram308_run0 :=
  box12112_8_gram308_run0_eq

def box12112_8_gram308 : Tree 12 := .close 18 0x928692858692958295628652927165988296728386328296956292717283918386328132
private theorem box12112_8_gram308_checked : box12112_8_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram307_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram308_run (by decide +kernel)

private def box12112_8_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram307_right.bind (run row12112Orientation.signs 9 0x907186737632703292719021728391828132))).map Grid.toRows)
private def box12112_8_gram309_run0 : Option (Grid 12) := box12112_8_gram309_run0Rows.map Grid.ofRows
private theorem box12112_8_gram309_run0_eq : (box12112_8_gram307_right.bind (run row12112Orientation.signs 9 0x907186737632703292719021728391828132)) = box12112_8_gram309_run0 := by decide +kernel

private theorem box12112_8_gram309_run : box12112_8_gram307_right.bind (run row12112Orientation.signs 9 0x907186737632703292719021728391828132) = box12112_8_gram309_run0 :=
  box12112_8_gram309_run0_eq

private def box12112_8_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram309_run0 0 0 3 6 (-23447839477423) false).map Grid.toRows)
private def box12112_8_gram309_left : Option (Grid 12) := box12112_8_gram309_leftRows.map Grid.ofRows
private theorem box12112_8_gram309_left_eq : splitChild? row12112Orientation.signs box12112_8_gram309_run0 0 0 3 6 (-23447839477423) false = box12112_8_gram309_left := by decide +kernel

private def box12112_8_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram309_run0 0 0 3 6 (-23447839477423) true).map Grid.toRows)
private def box12112_8_gram309_right : Option (Grid 12) := box12112_8_gram309_rightRows.map Grid.ofRows
private theorem box12112_8_gram309_right_eq : splitChild? row12112Orientation.signs box12112_8_gram309_run0 0 0 3 6 (-23447839477423) true = box12112_8_gram309_right := by decide +kernel

private def box12112_8_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram309_left.bind (run row12112Orientation.signs 12 0x632161946480806386909063936261309286806386326032))).map Grid.toRows)
private def box12112_8_gram310_run0 : Option (Grid 12) := box12112_8_gram310_run0Rows.map Grid.ofRows
private theorem box12112_8_gram310_run0_eq : (box12112_8_gram309_left.bind (run row12112Orientation.signs 12 0x632161946480806386909063936261309286806386326032)) = box12112_8_gram310_run0 := by decide +kernel

private theorem box12112_8_gram310_run : box12112_8_gram309_left.bind (run row12112Orientation.signs 12 0x632161946480806386909063936261309286806386326032) = box12112_8_gram310_run0 :=
  box12112_8_gram310_run0_eq

def box12112_8_gram310 : Tree 12 := .close 12 0x632161946480806386909063936261309286806386326032
private theorem box12112_8_gram310_checked : box12112_8_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram309_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram310_run (by decide +kernel)

private def box12112_8_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram309_right.bind (run row12112Orientation.signs 10 0x6194918484616194648080638632613260326130))).map Grid.toRows)
private def box12112_8_gram311_run0 : Option (Grid 12) := box12112_8_gram311_run0Rows.map Grid.ofRows
private theorem box12112_8_gram311_run0_eq : (box12112_8_gram309_right.bind (run row12112Orientation.signs 10 0x6194918484616194648080638632613260326130)) = box12112_8_gram311_run0 := by decide +kernel

private theorem box12112_8_gram311_run : box12112_8_gram309_right.bind (run row12112Orientation.signs 10 0x6194918484616194648080638632613260326130) = box12112_8_gram311_run0 :=
  box12112_8_gram311_run0_eq

def box12112_8_gram311 : Tree 12 := .close 10 0x6194918484616194648080638632613260326130
private theorem box12112_8_gram311_checked : box12112_8_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram309_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram311_run (by decide +kernel)

def box12112_8_gram309 : Tree 12 := .split 9 0x907186737632703292719021728391828132 3 6 (-23447839477423) box12112_8_gram310 box12112_8_gram311
private theorem box12112_8_gram309_checked : box12112_8_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram307_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram309_run box12112_8_gram309_left_eq box12112_8_gram309_right_eq box12112_8_gram310_checked box12112_8_gram311_checked

def box12112_8_gram307 : Tree 12 := .split 3 0x726393626532 2 8 (-88234466724836) box12112_8_gram308 box12112_8_gram309
private theorem box12112_8_gram307_checked : box12112_8_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram306_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram307_run box12112_8_gram307_left_eq box12112_8_gram307_right_eq box12112_8_gram308_checked box12112_8_gram309_checked

private def box12112_8_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram306_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_8_gram312_run0 : Option (Grid 12) := box12112_8_gram312_run0Rows.map Grid.ofRows
private theorem box12112_8_gram312_run0_eq : (box12112_8_gram306_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_8_gram312_run0 := by decide +kernel

private theorem box12112_8_gram312_run : box12112_8_gram306_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_8_gram312_run0 :=
  box12112_8_gram312_run0_eq

private def box12112_8_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram312_run0 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram312_left : Option (Grid 12) := box12112_8_gram312_leftRows.map Grid.ofRows
private theorem box12112_8_gram312_left_eq : splitChild? row12112Orientation.signs box12112_8_gram312_run0 0 0 2 8 (-88234466724836) false = box12112_8_gram312_left := by decide +kernel

private def box12112_8_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram312_run0 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram312_right : Option (Grid 12) := box12112_8_gram312_rightRows.map Grid.ofRows
private theorem box12112_8_gram312_right_eq : splitChild? row12112Orientation.signs box12112_8_gram312_run0 0 0 2 8 (-88234466724836) true = box12112_8_gram312_right := by decide +kernel

private def box12112_8_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram312_left.bind (run row12112Orientation.signs 5 0x90217683728386328132))).map Grid.toRows)
private def box12112_8_gram313_run0 : Option (Grid 12) := box12112_8_gram313_run0Rows.map Grid.ofRows
private theorem box12112_8_gram313_run0_eq : (box12112_8_gram312_left.bind (run row12112Orientation.signs 5 0x90217683728386328132)) = box12112_8_gram313_run0 := by decide +kernel

private theorem box12112_8_gram313_run : box12112_8_gram312_left.bind (run row12112Orientation.signs 5 0x90217683728386328132) = box12112_8_gram313_run0 :=
  box12112_8_gram313_run0_eq

private def box12112_8_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram313_run0 0 0 3 6 (625973690385) false).map Grid.toRows)
private def box12112_8_gram313_left : Option (Grid 12) := box12112_8_gram313_leftRows.map Grid.ofRows
private theorem box12112_8_gram313_left_eq : splitChild? row12112Orientation.signs box12112_8_gram313_run0 0 0 3 6 (625973690385) false = box12112_8_gram313_left := by decide +kernel

private def box12112_8_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram313_run0 0 0 3 6 (625973690385) true).map Grid.toRows)
private def box12112_8_gram313_right : Option (Grid 12) := box12112_8_gram313_rightRows.map Grid.ofRows
private theorem box12112_8_gram313_right_eq : splitChild? row12112Orientation.signs box12112_8_gram313_run0 0 0 3 6 (625973690385) true = box12112_8_gram313_right := by decide +kernel

private def box12112_8_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram313_left.bind (run row12112Orientation.signs 32 0x846384536453432186905496429653869286658295624391927190718690648091837263906380639362927186909286806390718690706390717683918386739063706393628632763265326032))).map Grid.toRows)
private def box12112_8_gram314_run0 : Option (Grid 12) := box12112_8_gram314_run0Rows.map Grid.ofRows
private theorem box12112_8_gram314_run0_eq : (box12112_8_gram313_left.bind (run row12112Orientation.signs 32 0x846384536453432186905496429653869286658295624391927190718690648091837263906380639362927186909286806390718690706390717683918386739063706393628632763265326032)) = box12112_8_gram314_run0 := by decide +kernel

private def box12112_8_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram314_run0.bind (run row12112Orientation.signs 7 0x8463845364534321869054964296))).map Grid.toRows)
private def box12112_8_gram314_run32 : Option (Grid 12) := box12112_8_gram314_run32Rows.map Grid.ofRows
private theorem box12112_8_gram314_run32_eq : (box12112_8_gram314_run0.bind (run row12112Orientation.signs 7 0x8463845364534321869054964296)) = box12112_8_gram314_run32 := by decide +kernel

private theorem box12112_8_gram314_run : box12112_8_gram313_left.bind (run row12112Orientation.signs 39 0x846384536453432186905496429653869286658295624391927190718690648091837263906380639362927186909286806390718690706390717683918386739063706393628632763265326032) = box12112_8_gram314_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x846384536453432186905496429653869286658295624391927190718690648091837263906380639362927186909286806390718690706390717683918386739063706393628632763265326032 box12112_8_gram314_run0_eq (box12112_8_gram314_run32_eq)

def box12112_8_gram314 : Tree 12 := .close 39 0x846384536453432186905496429653869286658295624391927190718690648091837263906380639362927186909286806390718690706390717683918386739063706393628632763265326032
private theorem box12112_8_gram314_checked : box12112_8_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram313_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram314_run (by decide +kernel)

private def box12112_8_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram313_right.bind (run row12112Orientation.signs 32 0x61948063706390718690648076b3918390638063b3729362713270329271907186909183b263726390638063b372936271327032927190718690768372638063713270329071869076839183b263726390638063b37293627132703292719071869076839183b263726390638063b372936271329271869076839071869091837183b263726381639063806393629271907186908130b37676837183726380638690813076838063907186907063907176839183906370639362b1628652653261326032))).map Grid.toRows)
private def box12112_8_gram315_run0 : Option (Grid 12) := box12112_8_gram315_run0Rows.map Grid.ofRows
private theorem box12112_8_gram315_run0_eq : (box12112_8_gram313_right.bind (run row12112Orientation.signs 32 0x61948063706390718690648076b3918390638063b3729362713270329271907186909183b263726390638063b372936271327032927190718690768372638063713270329071869076839183b263726390638063b37293627132703292719071869076839183b263726390638063b372936271329271869076839071869091837183b263726381639063806393629271907186908130b37676837183726380638690813076838063907186907063907176839183906370639362b1628652653261326032)) = box12112_8_gram315_run0 := by decide +kernel

private def box12112_8_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram315_run0.bind (run row12112Orientation.signs 32 0x61948063706390718690648076b3918390638063b3729362713270329271907186909183b263726390638063b372936271327032927190718690768372638063713270329071869076839183b263726390638063b37293627132703292719071869076839183b263726390638063b372936271329271869076839071869091837183b263))).map Grid.toRows)
private def box12112_8_gram315_run32 : Option (Grid 12) := box12112_8_gram315_run32Rows.map Grid.ofRows
private theorem box12112_8_gram315_run32_eq : (box12112_8_gram315_run0.bind (run row12112Orientation.signs 32 0x61948063706390718690648076b3918390638063b3729362713270329271907186909183b263726390638063b372936271327032927190718690768372638063713270329071869076839183b263726390638063b37293627132703292719071869076839183b263726390638063b372936271329271869076839071869091837183b263)) = box12112_8_gram315_run32 := by decide +kernel

private def box12112_8_gram315_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram315_run32.bind (run row12112Orientation.signs 32 0x61948063706390718690648076b3918390638063b3729362713270329271907186909183b263726390638063b37293627132703292719071869076837263806371327032))).map Grid.toRows)
private def box12112_8_gram315_run64 : Option (Grid 12) := box12112_8_gram315_run64Rows.map Grid.ofRows
private theorem box12112_8_gram315_run64_eq : (box12112_8_gram315_run32.bind (run row12112Orientation.signs 32 0x61948063706390718690648076b3918390638063b3729362713270329271907186909183b263726390638063b37293627132703292719071869076837263806371327032)) = box12112_8_gram315_run64 := by decide +kernel

private def box12112_8_gram315_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram315_run64.bind (run row12112Orientation.signs 2 0x61948063))).map Grid.toRows)
private def box12112_8_gram315_run96 : Option (Grid 12) := box12112_8_gram315_run96Rows.map Grid.ofRows
private theorem box12112_8_gram315_run96_eq : (box12112_8_gram315_run64.bind (run row12112Orientation.signs 2 0x61948063)) = box12112_8_gram315_run96 := by decide +kernel

private theorem box12112_8_gram315_run : box12112_8_gram313_right.bind (run row12112Orientation.signs 98 0x61948063706390718690648076b3918390638063b3729362713270329271907186909183b263726390638063b372936271327032927190718690768372638063713270329071869076839183b263726390638063b37293627132703292719071869076839183b263726390638063b372936271329271869076839071869091837183b263726381639063806393629271907186908130b37676837183726380638690813076838063907186907063907176839183906370639362b1628652653261326032) = box12112_8_gram315_run96 :=
  run_from_eq row12112Orientation.signs 32 66 0x61948063706390718690648076b3918390638063b3729362713270329271907186909183b263726390638063b372936271327032927190718690768372638063713270329071869076839183b263726390638063b37293627132703292719071869076839183b263726390638063b372936271329271869076839071869091837183b263726381639063806393629271907186908130b37676837183726380638690813076838063907186907063907176839183906370639362b1628652653261326032 box12112_8_gram315_run0_eq (run_from_eq row12112Orientation.signs 32 34 0x61948063706390718690648076b3918390638063b3729362713270329271907186909183b263726390638063b372936271327032927190718690768372638063713270329071869076839183b263726390638063b37293627132703292719071869076839183b263726390638063b372936271329271869076839071869091837183b263 box12112_8_gram315_run32_eq (run_from_eq row12112Orientation.signs 32 2 0x61948063706390718690648076b3918390638063b3729362713270329271907186909183b263726390638063b37293627132703292719071869076837263806371327032 box12112_8_gram315_run64_eq (box12112_8_gram315_run96_eq)))

private def box12112_8_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram315_run96 0 0 2 8 (-99956054524324) false).map Grid.toRows)
private def box12112_8_gram315_left : Option (Grid 12) := box12112_8_gram315_leftRows.map Grid.ofRows
private theorem box12112_8_gram315_left_eq : splitChild? row12112Orientation.signs box12112_8_gram315_run96 0 0 2 8 (-99956054524324) false = box12112_8_gram315_left := by decide +kernel

private def box12112_8_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram315_run96 0 0 2 8 (-99956054524324) true).map Grid.toRows)
private def box12112_8_gram315_right : Option (Grid 12) := box12112_8_gram315_rightRows.map Grid.ofRows
private theorem box12112_8_gram315_right_eq : splitChild? row12112Orientation.signs box12112_8_gram315_run96 0 0 2 8 (-99956054524324) true = box12112_8_gram315_right := by decide +kernel

private def box12112_8_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram315_left.bind (run row12112Orientation.signs 19 0x6321613061986098906591838163806395826582938260825082956286328132927190718690))).map Grid.toRows)
private def box12112_8_gram316_run0 : Option (Grid 12) := box12112_8_gram316_run0Rows.map Grid.ofRows
private theorem box12112_8_gram316_run0_eq : (box12112_8_gram315_left.bind (run row12112Orientation.signs 19 0x6321613061986098906591838163806395826582938260825082956286328132927190718690)) = box12112_8_gram316_run0 := by decide +kernel

private theorem box12112_8_gram316_run : box12112_8_gram315_left.bind (run row12112Orientation.signs 19 0x6321613061986098906591838163806395826582938260825082956286328132927190718690) = box12112_8_gram316_run0 :=
  box12112_8_gram316_run0_eq

def box12112_8_gram316 : Tree 12 := .close 19 0x6321613061986098906591838163806395826582938260825082956286328132927190718690
private theorem box12112_8_gram316_checked : box12112_8_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram315_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram316_run (by decide +kernel)

private def box12112_8_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram315_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b563b2636582918251828132))).map Grid.toRows)
private def box12112_8_gram317_run0 : Option (Grid 12) := box12112_8_gram317_run0Rows.map Grid.ofRows
private theorem box12112_8_gram317_run0_eq : (box12112_8_gram315_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b563b2636582918251828132)) = box12112_8_gram317_run0 := by decide +kernel

private theorem box12112_8_gram317_run : box12112_8_gram315_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b563b2636582918251828132) = box12112_8_gram317_run0 :=
  box12112_8_gram317_run0_eq

def box12112_8_gram317 : Tree 12 := .close 11 0x21b7b1a5a19472837183b563b2636582918251828132
private theorem box12112_8_gram317_checked : box12112_8_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram315_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram317_run (by decide +kernel)

def box12112_8_gram315 : Tree 12 := .split 98 0x61948063706390718690648076b3918390638063b3729362713270329271907186909183b263726390638063b372936271327032927190718690768372638063713270329071869076839183b263726390638063b37293627132703292719071869076839183b263726390638063b372936271329271869076839071869091837183b263726381639063806393629271907186908130b37676837183726380638690813076838063907186907063907176839183906370639362b1628652653261326032 2 8 (-99956054524324) box12112_8_gram316 box12112_8_gram317
private theorem box12112_8_gram315_checked : box12112_8_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram313_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram315_run box12112_8_gram315_left_eq box12112_8_gram315_right_eq box12112_8_gram316_checked box12112_8_gram317_checked

def box12112_8_gram313 : Tree 12 := .split 5 0x90217683728386328132 3 6 (625973690385) box12112_8_gram314 box12112_8_gram315
private theorem box12112_8_gram313_checked : box12112_8_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram312_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram313_run box12112_8_gram313_left_eq box12112_8_gram313_right_eq box12112_8_gram314_checked box12112_8_gram315_checked

private def box12112_8_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram312_right.bind (run row12112Orientation.signs 6 0x863286526532538291828132))).map Grid.toRows)
private def box12112_8_gram318_run0 : Option (Grid 12) := box12112_8_gram318_run0Rows.map Grid.ofRows
private theorem box12112_8_gram318_run0_eq : (box12112_8_gram312_right.bind (run row12112Orientation.signs 6 0x863286526532538291828132)) = box12112_8_gram318_run0 := by decide +kernel

private theorem box12112_8_gram318_run : box12112_8_gram312_right.bind (run row12112Orientation.signs 6 0x863286526532538291828132) = box12112_8_gram318_run0 :=
  box12112_8_gram318_run0_eq

private def box12112_8_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram318_run0 0 0 3 6 (625973690385) false).map Grid.toRows)
private def box12112_8_gram318_left : Option (Grid 12) := box12112_8_gram318_leftRows.map Grid.ofRows
private theorem box12112_8_gram318_left_eq : splitChild? row12112Orientation.signs box12112_8_gram318_run0 0 0 3 6 (625973690385) false = box12112_8_gram318_left := by decide +kernel

private def box12112_8_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram318_run0 0 0 3 6 (625973690385) true).map Grid.toRows)
private def box12112_8_gram318_right : Option (Grid 12) := box12112_8_gram318_rightRows.map Grid.ofRows
private theorem box12112_8_gram318_right_eq : splitChild? row12112Orientation.signs box12112_8_gram318_run0 0 0 3 6 (625973690385) true = box12112_8_gram318_right := by decide +kernel

private def box12112_8_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram318_left.bind (run row12112Orientation.signs 8 0x61949184846161946480806361326032))).map Grid.toRows)
private def box12112_8_gram319_run0 : Option (Grid 12) := box12112_8_gram319_run0Rows.map Grid.ofRows
private theorem box12112_8_gram319_run0_eq : (box12112_8_gram318_left.bind (run row12112Orientation.signs 8 0x61949184846161946480806361326032)) = box12112_8_gram319_run0 := by decide +kernel

private theorem box12112_8_gram319_run : box12112_8_gram318_left.bind (run row12112Orientation.signs 8 0x61949184846161946480806361326032) = box12112_8_gram319_run0 :=
  box12112_8_gram319_run0_eq

def box12112_8_gram319 : Tree 12 := .close 8 0x61949184846161946480806361326032
private theorem box12112_8_gram319_checked : box12112_8_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram318_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram319_run (by decide +kernel)

private def box12112_8_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram318_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032))).map Grid.toRows)
private def box12112_8_gram320_run0 : Option (Grid 12) := box12112_8_gram320_run0Rows.map Grid.ofRows
private theorem box12112_8_gram320_run0_eq : (box12112_8_gram318_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032)) = box12112_8_gram320_run0 := by decide +kernel

private theorem box12112_8_gram320_run : box12112_8_gram318_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032) = box12112_8_gram320_run0 :=
  box12112_8_gram320_run0_eq

def box12112_8_gram320 : Tree 12 := .close 9 0x619491848461619464808063863261326032
private theorem box12112_8_gram320_checked : box12112_8_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram318_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram320_run (by decide +kernel)

def box12112_8_gram318 : Tree 12 := .split 6 0x863286526532538291828132 3 6 (625973690385) box12112_8_gram319 box12112_8_gram320
private theorem box12112_8_gram318_checked : box12112_8_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram312_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram318_run box12112_8_gram318_left_eq box12112_8_gram318_right_eq box12112_8_gram319_checked box12112_8_gram320_checked

def box12112_8_gram312 : Tree 12 := .split 1 0x6130 2 8 (-88234466724836) box12112_8_gram313 box12112_8_gram318
private theorem box12112_8_gram312_checked : box12112_8_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram306_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram312_run box12112_8_gram312_left_eq box12112_8_gram312_right_eq box12112_8_gram313_checked box12112_8_gram318_checked

def box12112_8_gram306 : Tree 12 := .split 2 0x92717283 3 6 (-11410932893519) box12112_8_gram307 box12112_8_gram312
private theorem box12112_8_gram306_checked : box12112_8_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram305_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram306_run box12112_8_gram306_left_eq box12112_8_gram306_right_eq box12112_8_gram307_checked box12112_8_gram312_checked

private def box12112_8_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram305_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132))).map Grid.toRows)
private def box12112_8_gram321_run0 : Option (Grid 12) := box12112_8_gram321_run0Rows.map Grid.ofRows
private theorem box12112_8_gram321_run0_eq : (box12112_8_gram305_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132)) = box12112_8_gram321_run0 := by decide +kernel

private theorem box12112_8_gram321_run : box12112_8_gram305_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132) = box12112_8_gram321_run0 :=
  box12112_8_gram321_run0_eq

def box12112_8_gram321 : Tree 12 := .close 9 0x432043984285936292718421428572838132
private theorem box12112_8_gram321_checked : box12112_8_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram305_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram321_run (by decide +kernel)

def box12112_8_gram305 : Tree 12 := .split 3 0x512050636032 2 8 (-64791291125861) box12112_8_gram306 box12112_8_gram321
private theorem box12112_8_gram305_checked : box12112_8_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram295_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram305_run box12112_8_gram305_left_eq box12112_8_gram305_right_eq box12112_8_gram306_checked box12112_8_gram321_checked

def box12112_8_gram295 : Tree 12 := .split 15 0x213042103210213032102130321021303210213032102130321021306320 3 6 (-35484746061326) box12112_8_gram296 box12112_8_gram305
theorem box12112_8_gram295_checked : box12112_8_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram207_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram295_run box12112_8_gram295_left_eq box12112_8_gram295_right_eq box12112_8_gram296_checked box12112_8_gram305_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
