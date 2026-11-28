module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1343_right.bind (run row27686Orientation.signs 10 0x3210213054a1a47132a7a17575a3a27375a1a351))).map Grid.toRows)
private def box27686_17_gram1469_run0 : Option (Grid 12) := box27686_17_gram1469_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1469_run0_eq : (box27686_17_gram1343_right.bind (run row27686Orientation.signs 10 0x3210213054a1a47132a7a17575a3a27375a1a351)) = box27686_17_gram1469_run0 := by decide +kernel

private theorem box27686_17_gram1469_run : box27686_17_gram1343_right.bind (run row27686Orientation.signs 10 0x3210213054a1a47132a7a17575a3a27375a1a351) = box27686_17_gram1469_run0 :=
  box27686_17_gram1469_run0_eq

private def box27686_17_gram1469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1469_run0 0 0 3 7 (87880863369495) false).map Grid.toRows)
private def box27686_17_gram1469_left : Option (Grid 12) := box27686_17_gram1469_leftRows.map Grid.ofRows
private theorem box27686_17_gram1469_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1469_run0 0 0 3 7 (87880863369495) false = box27686_17_gram1469_left := by decide +kernel

private def box27686_17_gram1469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1469_run0 0 0 3 7 (87880863369495) true).map Grid.toRows)
private def box27686_17_gram1469_right : Option (Grid 12) := box27686_17_gram1469_rightRows.map Grid.ofRows
private theorem box27686_17_gram1469_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1469_run0 0 0 3 7 (87880863369495) true = box27686_17_gram1469_right := by decide +kernel

private def box27686_17_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1469_left.bind (run row27686Orientation.signs 4 0x327070a2a0317031))).map Grid.toRows)
private def box27686_17_gram1470_run0 : Option (Grid 12) := box27686_17_gram1470_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1470_run0_eq : (box27686_17_gram1469_left.bind (run row27686Orientation.signs 4 0x327070a2a0317031)) = box27686_17_gram1470_run0 := by decide +kernel

private theorem box27686_17_gram1470_run : box27686_17_gram1469_left.bind (run row27686Orientation.signs 4 0x327070a2a0317031) = box27686_17_gram1470_run0 :=
  box27686_17_gram1470_run0_eq

private def box27686_17_gram1470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1470_run0 0 0 1 7 (-47814080201127) false).map Grid.toRows)
private def box27686_17_gram1470_left : Option (Grid 12) := box27686_17_gram1470_leftRows.map Grid.ofRows
private theorem box27686_17_gram1470_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1470_run0 0 0 1 7 (-47814080201127) false = box27686_17_gram1470_left := by decide +kernel

private def box27686_17_gram1470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1470_run0 0 0 1 7 (-47814080201127) true).map Grid.toRows)
private def box27686_17_gram1470_right : Option (Grid 12) := box27686_17_gram1470_rightRows.map Grid.ofRows
private theorem box27686_17_gram1470_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1470_run0 0 0 1 7 (-47814080201127) true = box27686_17_gram1470_right := by decide +kernel

private theorem box27686_17_gram1471_run : box27686_17_gram1470_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1470_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1470_left

private def box27686_17_gram1471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1470_left 0 0 1 10 (175655255623801) false).map Grid.toRows)
private def box27686_17_gram1471_left : Option (Grid 12) := box27686_17_gram1471_leftRows.map Grid.ofRows
private theorem box27686_17_gram1471_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1470_left 0 0 1 10 (175655255623801) false = box27686_17_gram1471_left := by decide +kernel

private def box27686_17_gram1471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1470_left 0 0 1 10 (175655255623801) true).map Grid.toRows)
private def box27686_17_gram1471_right : Option (Grid 12) := box27686_17_gram1471_rightRows.map Grid.ofRows
private theorem box27686_17_gram1471_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1470_left 0 0 1 10 (175655255623801) true = box27686_17_gram1471_right := by decide +kernel

private def box27686_17_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1471_left.bind (run row27686Orientation.signs 10 0x2130327032a7a35153717051507370a275a1a031))).map Grid.toRows)
private def box27686_17_gram1472_run0 : Option (Grid 12) := box27686_17_gram1472_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1472_run0_eq : (box27686_17_gram1471_left.bind (run row27686Orientation.signs 10 0x2130327032a7a35153717051507370a275a1a031)) = box27686_17_gram1472_run0 := by decide +kernel

private theorem box27686_17_gram1472_run : box27686_17_gram1471_left.bind (run row27686Orientation.signs 10 0x2130327032a7a35153717051507370a275a1a031) = box27686_17_gram1472_run0 :=
  box27686_17_gram1472_run0_eq

private def box27686_17_gram1472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1472_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
private def box27686_17_gram1472_left : Option (Grid 12) := box27686_17_gram1472_leftRows.map Grid.ofRows
private theorem box27686_17_gram1472_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1472_run0 0 0 3 7 (75957669076354) false = box27686_17_gram1472_left := by decide +kernel

private def box27686_17_gram1472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1472_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
private def box27686_17_gram1472_right : Option (Grid 12) := box27686_17_gram1472_rightRows.map Grid.ofRows
private theorem box27686_17_gram1472_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1472_run0 0 0 3 7 (75957669076354) true = box27686_17_gram1472_right := by decide +kernel

private def box27686_17_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1472_left.bind (run row27686Orientation.signs 26 0x10a3a372a072a32170212130321032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a37170313270))).map Grid.toRows)
private def box27686_17_gram1473_run0 : Option (Grid 12) := box27686_17_gram1473_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1473_run0_eq : (box27686_17_gram1472_left.bind (run row27686Orientation.signs 26 0x10a3a372a072a32170212130321032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a37170313270)) = box27686_17_gram1473_run0 := by decide +kernel

private theorem box27686_17_gram1473_run : box27686_17_gram1472_left.bind (run row27686Orientation.signs 26 0x10a3a372a072a32170212130321032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a37170313270) = box27686_17_gram1473_run0 :=
  box27686_17_gram1473_run0_eq

def box27686_17_gram1473 : Tree 12 := .close 26 0x10a3a372a072a32170212130321032a721a7a273a372a3212130321021a7a27332a02130321032a721a7a273a072a37170313270
private theorem box27686_17_gram1473_checked : box27686_17_gram1473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1472_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1473_run (by decide +kernel)

private def box27686_17_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1472_right.bind (run row27686Orientation.signs 10 0x10a3a372321021a7a2733271213032a7a3713270))).map Grid.toRows)
private def box27686_17_gram1474_run0 : Option (Grid 12) := box27686_17_gram1474_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1474_run0_eq : (box27686_17_gram1472_right.bind (run row27686Orientation.signs 10 0x10a3a372321021a7a2733271213032a7a3713270)) = box27686_17_gram1474_run0 := by decide +kernel

private theorem box27686_17_gram1474_run : box27686_17_gram1472_right.bind (run row27686Orientation.signs 10 0x10a3a372321021a7a2733271213032a7a3713270) = box27686_17_gram1474_run0 :=
  box27686_17_gram1474_run0_eq

def box27686_17_gram1474 : Tree 12 := .close 10 0x10a3a372321021a7a2733271213032a7a3713270
private theorem box27686_17_gram1474_checked : box27686_17_gram1474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1472_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1474_run (by decide +kernel)

def box27686_17_gram1472 : Tree 12 := .split 10 0x2130327032a7a35153717051507370a275a1a031 3 7 (75957669076354) box27686_17_gram1473 box27686_17_gram1474
private theorem box27686_17_gram1472_checked : box27686_17_gram1472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1471_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1472_run box27686_17_gram1472_left_eq box27686_17_gram1472_right_eq box27686_17_gram1473_checked box27686_17_gram1474_checked

private def box27686_17_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1471_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_17_gram1475_run0 : Option (Grid 12) := box27686_17_gram1475_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1475_run0_eq : (box27686_17_gram1471_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_17_gram1475_run0 := by decide +kernel

private theorem box27686_17_gram1475_run : box27686_17_gram1471_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_17_gram1475_run0 :=
  box27686_17_gram1475_run0_eq

def box27686_17_gram1475 : Tree 12 := .close 1 0xa031
private theorem box27686_17_gram1475_checked : box27686_17_gram1475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1471_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1475_run (by decide +kernel)

def box27686_17_gram1471 : Tree 12 := .split 0 0x0 1 10 (175655255623801) box27686_17_gram1472 box27686_17_gram1475
private theorem box27686_17_gram1471_checked : box27686_17_gram1471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1470_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1471_run box27686_17_gram1471_left_eq box27686_17_gram1471_right_eq box27686_17_gram1472_checked box27686_17_gram1475_checked

private def box27686_17_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1470_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031))).map Grid.toRows)
private def box27686_17_gram1476_run0 : Option (Grid 12) := box27686_17_gram1476_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1476_run0_eq : (box27686_17_gram1470_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031)) = box27686_17_gram1476_run0 := by decide +kernel

private theorem box27686_17_gram1476_run : box27686_17_gram1470_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031) = box27686_17_gram1476_run0 :=
  box27686_17_gram1476_run0_eq

def box27686_17_gram1476 : Tree 12 := .close 12 0x321021a7a27332a02130321032a721a7a273a072a3717031
private theorem box27686_17_gram1476_checked : box27686_17_gram1476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1470_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1476_run (by decide +kernel)

def box27686_17_gram1470 : Tree 12 := .split 4 0x327070a2a0317031 1 7 (-47814080201127) box27686_17_gram1471 box27686_17_gram1476
private theorem box27686_17_gram1470_checked : box27686_17_gram1470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1469_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1470_run box27686_17_gram1470_left_eq box27686_17_gram1470_right_eq box27686_17_gram1471_checked box27686_17_gram1476_checked

private def box27686_17_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1469_right.bind (run row27686Orientation.signs 32 0x32a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153412130321075a354a1a35153412130321032a7a17575a354a1a3515341213043a732a7a17575a3))).map Grid.toRows)
private def box27686_17_gram1477_run0 : Option (Grid 12) := box27686_17_gram1477_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1477_run0_eq : (box27686_17_gram1469_right.bind (run row27686Orientation.signs 32 0x32a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153412130321075a354a1a35153412130321032a7a17575a354a1a3515341213043a732a7a17575a3)) = box27686_17_gram1477_run0 := by decide +kernel

private def box27686_17_gram1477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1477_run0.bind (run row27686Orientation.signs 32 0x32a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130))).map Grid.toRows)
private def box27686_17_gram1477_run32 : Option (Grid 12) := box27686_17_gram1477_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1477_run32_eq : (box27686_17_gram1477_run0.bind (run row27686Orientation.signs 32 0x32a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130)) = box27686_17_gram1477_run32 := by decide +kernel

private def box27686_17_gram1477_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1477_run32.bind (run row27686Orientation.signs 17 0x32a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a3))).map Grid.toRows)
private def box27686_17_gram1477_run64 : Option (Grid 12) := box27686_17_gram1477_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1477_run64_eq : (box27686_17_gram1477_run32.bind (run row27686Orientation.signs 17 0x32a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a3)) = box27686_17_gram1477_run64 := by decide +kernel

private theorem box27686_17_gram1477_run : box27686_17_gram1469_right.bind (run row27686Orientation.signs 81 0x32a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153412130321075a354a1a35153412130321032a7a17575a354a1a3515341213043a732a7a17575a3) = box27686_17_gram1477_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x32a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153412130321075a354a1a35153412130321032a7a17575a354a1a3515341213043a732a7a17575a3 box27686_17_gram1477_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x32a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130 box27686_17_gram1477_run32_eq (box27686_17_gram1477_run64_eq))

private def box27686_17_gram1477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1477_run64 0 0 1 7 (-47867059323538) false).map Grid.toRows)
private def box27686_17_gram1477_left : Option (Grid 12) := box27686_17_gram1477_leftRows.map Grid.ofRows
private theorem box27686_17_gram1477_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1477_run64 0 0 1 7 (-47867059323538) false = box27686_17_gram1477_left := by decide +kernel

private def box27686_17_gram1477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1477_run64 0 0 1 7 (-47867059323538) true).map Grid.toRows)
private def box27686_17_gram1477_right : Option (Grid 12) := box27686_17_gram1477_rightRows.map Grid.ofRows
private theorem box27686_17_gram1477_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1477_run64 0 0 1 7 (-47867059323538) true = box27686_17_gram1477_right := by decide +kernel

private def box27686_17_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1477_left.bind (run row27686Orientation.signs 32 0x7241423143212130321042a732a721a7a273a4714271a35153212130321032a721a7a175a2735271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a35153212130321032a775a35271a35153212130321032a775a343715271a3514231532121303210))).map Grid.toRows)
private def box27686_17_gram1478_run0 : Option (Grid 12) := box27686_17_gram1478_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1478_run0_eq : (box27686_17_gram1477_left.bind (run row27686Orientation.signs 32 0x7241423143212130321042a732a721a7a273a4714271a35153212130321032a721a7a175a2735271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a35153212130321032a775a35271a35153212130321032a775a343715271a3514231532121303210)) = box27686_17_gram1478_run0 := by decide +kernel

private def box27686_17_gram1478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1478_run0.bind (run row27686Orientation.signs 24 0x7241423143212130321042a732a721a7a273a4714271a35153212130321032a721a7a175a2735271a351532121303210))).map Grid.toRows)
private def box27686_17_gram1478_run32 : Option (Grid 12) := box27686_17_gram1478_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1478_run32_eq : (box27686_17_gram1478_run0.bind (run row27686Orientation.signs 24 0x7241423143212130321042a732a721a7a273a4714271a35153212130321032a721a7a175a2735271a351532121303210)) = box27686_17_gram1478_run32 := by decide +kernel

private theorem box27686_17_gram1478_run : box27686_17_gram1477_left.bind (run row27686Orientation.signs 56 0x7241423143212130321042a732a721a7a273a4714271a35153212130321032a721a7a175a2735271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a35153212130321032a775a35271a35153212130321032a775a343715271a3514231532121303210) = box27686_17_gram1478_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x7241423143212130321042a732a721a7a273a4714271a35153212130321032a721a7a175a2735271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a35153212130321032a775a35271a35153212130321032a775a343715271a3514231532121303210 box27686_17_gram1478_run0_eq (box27686_17_gram1478_run32_eq)

def box27686_17_gram1478 : Tree 12 := .close 56 0x7241423143212130321042a732a721a7a273a4714271a35153212130321032a721a7a175a2735271a35153212130321032a721a775a3a2735271a35153212130321032a775a35271a35153212130321032a775a35271a35153212130321032a775a343715271a3514231532121303210
private theorem box27686_17_gram1478_checked : box27686_17_gram1478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1477_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1478_run (by decide +kernel)

private def box27686_17_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1477_right.bind (run row27686Orientation.signs 3 0x10a3a3723271))).map Grid.toRows)
private def box27686_17_gram1479_run0 : Option (Grid 12) := box27686_17_gram1479_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1479_run0_eq : (box27686_17_gram1477_right.bind (run row27686Orientation.signs 3 0x10a3a3723271)) = box27686_17_gram1479_run0 := by decide +kernel

private theorem box27686_17_gram1479_run : box27686_17_gram1477_right.bind (run row27686Orientation.signs 3 0x10a3a3723271) = box27686_17_gram1479_run0 :=
  box27686_17_gram1479_run0_eq

def box27686_17_gram1479 : Tree 12 := .close 3 0x10a3a3723271
private theorem box27686_17_gram1479_checked : box27686_17_gram1479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1477_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1479_run (by decide +kernel)

def box27686_17_gram1477 : Tree 12 := .split 81 0x32a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321032a775a35273a35153412130321075a354a1a35153412130321032a7a17575a354a1a3515341213043a732a7a17575a3 1 7 (-47867059323538) box27686_17_gram1478 box27686_17_gram1479
private theorem box27686_17_gram1477_checked : box27686_17_gram1477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1469_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1477_run box27686_17_gram1477_left_eq box27686_17_gram1477_right_eq box27686_17_gram1478_checked box27686_17_gram1479_checked

def box27686_17_gram1469 : Tree 12 := .split 10 0x3210213054a1a47132a7a17575a3a27375a1a351 3 7 (87880863369495) box27686_17_gram1470 box27686_17_gram1477
theorem box27686_17_gram1469_checked : box27686_17_gram1469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1343_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1469_run box27686_17_gram1469_left_eq box27686_17_gram1469_right_eq box27686_17_gram1470_checked box27686_17_gram1477_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
