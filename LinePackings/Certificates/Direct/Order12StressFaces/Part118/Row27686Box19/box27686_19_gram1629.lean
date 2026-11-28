module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1487_right.bind (run row27686Orientation.signs 4 0x754154a1a471a351))).map Grid.toRows)
private def box27686_19_gram1629_run0 : Option (Grid 12) := box27686_19_gram1629_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1629_run0_eq : (box27686_19_gram1487_right.bind (run row27686Orientation.signs 4 0x754154a1a471a351)) = box27686_19_gram1629_run0 := by decide +kernel

private theorem box27686_19_gram1629_run : box27686_19_gram1487_right.bind (run row27686Orientation.signs 4 0x754154a1a471a351) = box27686_19_gram1629_run0 :=
  box27686_19_gram1629_run0_eq

private def box27686_19_gram1629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1629_run0 0 0 3 7 (88537680917979) false).map Grid.toRows)
private def box27686_19_gram1629_left : Option (Grid 12) := box27686_19_gram1629_leftRows.map Grid.ofRows
private theorem box27686_19_gram1629_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1629_run0 0 0 3 7 (88537680917979) false = box27686_19_gram1629_left := by decide +kernel

private def box27686_19_gram1629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1629_run0 0 0 3 7 (88537680917979) true).map Grid.toRows)
private def box27686_19_gram1629_right : Option (Grid 12) := box27686_19_gram1629_rightRows.map Grid.ofRows
private theorem box27686_19_gram1629_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1629_run0 0 0 3 7 (88537680917979) true = box27686_19_gram1629_right := by decide +kernel

private def box27686_19_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1629_left.bind (run row27686Orientation.signs 7 0x3270213070a2a031703171a575a3))).map Grid.toRows)
private def box27686_19_gram1630_run0 : Option (Grid 12) := box27686_19_gram1630_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1630_run0_eq : (box27686_19_gram1629_left.bind (run row27686Orientation.signs 7 0x3270213070a2a031703171a575a3)) = box27686_19_gram1630_run0 := by decide +kernel

private theorem box27686_19_gram1630_run : box27686_19_gram1629_left.bind (run row27686Orientation.signs 7 0x3270213070a2a031703171a575a3) = box27686_19_gram1630_run0 :=
  box27686_19_gram1630_run0_eq

private def box27686_19_gram1630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1630_run0 0 0 1 7 (-48713039022238) false).map Grid.toRows)
private def box27686_19_gram1630_left : Option (Grid 12) := box27686_19_gram1630_leftRows.map Grid.ofRows
private theorem box27686_19_gram1630_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1630_run0 0 0 1 7 (-48713039022238) false = box27686_19_gram1630_left := by decide +kernel

private def box27686_19_gram1630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1630_run0 0 0 1 7 (-48713039022238) true).map Grid.toRows)
private def box27686_19_gram1630_right : Option (Grid 12) := box27686_19_gram1630_rightRows.map Grid.ofRows
private theorem box27686_19_gram1630_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1630_run0 0 0 1 7 (-48713039022238) true = box27686_19_gram1630_right := by decide +kernel

private theorem box27686_19_gram1631_run : box27686_19_gram1630_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1630_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1630_left

private def box27686_19_gram1631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1630_left 0 0 1 10 (176211502733899) false).map Grid.toRows)
private def box27686_19_gram1631_left : Option (Grid 12) := box27686_19_gram1631_leftRows.map Grid.ofRows
private theorem box27686_19_gram1631_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1630_left 0 0 1 10 (176211502733899) false = box27686_19_gram1631_left := by decide +kernel

private def box27686_19_gram1631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1630_left 0 0 1 10 (176211502733899) true).map Grid.toRows)
private def box27686_19_gram1631_right : Option (Grid 12) := box27686_19_gram1631_rightRows.map Grid.ofRows
private theorem box27686_19_gram1631_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1630_left 0 0 1 10 (176211502733899) true = box27686_19_gram1631_right := by decide +kernel

private def box27686_19_gram1632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1631_left.bind (run row27686Orientation.signs 5 0x7051507370a275a1a031))).map Grid.toRows)
private def box27686_19_gram1632_run0 : Option (Grid 12) := box27686_19_gram1632_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1632_run0_eq : (box27686_19_gram1631_left.bind (run row27686Orientation.signs 5 0x7051507370a275a1a031)) = box27686_19_gram1632_run0 := by decide +kernel

private theorem box27686_19_gram1632_run : box27686_19_gram1631_left.bind (run row27686Orientation.signs 5 0x7051507370a275a1a031) = box27686_19_gram1632_run0 :=
  box27686_19_gram1632_run0_eq

private def box27686_19_gram1632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1632_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram1632_left : Option (Grid 12) := box27686_19_gram1632_leftRows.map Grid.ofRows
private theorem box27686_19_gram1632_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1632_run0 0 0 3 7 (76643224788993) false = box27686_19_gram1632_left := by decide +kernel

private def box27686_19_gram1632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1632_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram1632_right : Option (Grid 12) := box27686_19_gram1632_rightRows.map Grid.ofRows
private theorem box27686_19_gram1632_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1632_run0 0 0 3 7 (76643224788993) true = box27686_19_gram1632_right := by decide +kernel

private def box27686_19_gram1633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1632_left.bind (run row27686Orientation.signs 24 0x321032a721a7a273a372a3212130321032a721a7a273a3212130321021a7a27332a0213032a7a273a072a37170313270))).map Grid.toRows)
private def box27686_19_gram1633_run0 : Option (Grid 12) := box27686_19_gram1633_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1633_run0_eq : (box27686_19_gram1632_left.bind (run row27686Orientation.signs 24 0x321032a721a7a273a372a3212130321032a721a7a273a3212130321021a7a27332a0213032a7a273a072a37170313270)) = box27686_19_gram1633_run0 := by decide +kernel

private theorem box27686_19_gram1633_run : box27686_19_gram1632_left.bind (run row27686Orientation.signs 24 0x321032a721a7a273a372a3212130321032a721a7a273a3212130321021a7a27332a0213032a7a273a072a37170313270) = box27686_19_gram1633_run0 :=
  box27686_19_gram1633_run0_eq

def box27686_19_gram1633 : Tree 12 := .close 24 0x321032a721a7a273a372a3212130321032a721a7a273a3212130321021a7a27332a0213032a7a273a072a37170313270
private theorem box27686_19_gram1633_checked : box27686_19_gram1633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1632_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1633_run (by decide +kernel)

private def box27686_19_gram1634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1632_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a3212130321021a7a273213032a7a273a3713270))).map Grid.toRows)
private def box27686_19_gram1634_run0 : Option (Grid 12) := box27686_19_gram1634_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1634_run0_eq : (box27686_19_gram1632_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a3212130321021a7a273213032a7a273a3713270)) = box27686_19_gram1634_run0 := by decide +kernel

private theorem box27686_19_gram1634_run : box27686_19_gram1632_right.bind (run row27686Orientation.signs 14 0x321032a721a7a273a3212130321021a7a273213032a7a273a3713270) = box27686_19_gram1634_run0 :=
  box27686_19_gram1634_run0_eq

def box27686_19_gram1634 : Tree 12 := .close 14 0x321032a721a7a273a3212130321021a7a273213032a7a273a3713270
private theorem box27686_19_gram1634_checked : box27686_19_gram1634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1632_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1634_run (by decide +kernel)

def box27686_19_gram1632 : Tree 12 := .split 5 0x7051507370a275a1a031 3 7 (76643224788993) box27686_19_gram1633 box27686_19_gram1634
private theorem box27686_19_gram1632_checked : box27686_19_gram1632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1631_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1632_run box27686_19_gram1632_left_eq box27686_19_gram1632_right_eq box27686_19_gram1633_checked box27686_19_gram1634_checked

private def box27686_19_gram1635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1631_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram1635_run0 : Option (Grid 12) := box27686_19_gram1635_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1635_run0_eq : (box27686_19_gram1631_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram1635_run0 := by decide +kernel

private theorem box27686_19_gram1635_run : box27686_19_gram1631_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram1635_run0 :=
  box27686_19_gram1635_run0_eq

def box27686_19_gram1635 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram1635_checked : box27686_19_gram1635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1631_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1635_run (by decide +kernel)

def box27686_19_gram1631 : Tree 12 := .split 0 0x0 1 10 (176211502733899) box27686_19_gram1632 box27686_19_gram1635
private theorem box27686_19_gram1631_checked : box27686_19_gram1631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1630_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1631_run box27686_19_gram1631_left_eq box27686_19_gram1631_right_eq box27686_19_gram1632_checked box27686_19_gram1635_checked

private def box27686_19_gram1636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1630_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031))).map Grid.toRows)
private def box27686_19_gram1636_run0 : Option (Grid 12) := box27686_19_gram1636_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1636_run0_eq : (box27686_19_gram1630_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031)) = box27686_19_gram1636_run0 := by decide +kernel

private theorem box27686_19_gram1636_run : box27686_19_gram1630_right.bind (run row27686Orientation.signs 12 0x321021a7a27332a02130321032a721a7a273a072a3717031) = box27686_19_gram1636_run0 :=
  box27686_19_gram1636_run0_eq

def box27686_19_gram1636 : Tree 12 := .close 12 0x321021a7a27332a02130321032a721a7a273a072a3717031
private theorem box27686_19_gram1636_checked : box27686_19_gram1636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1630_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1636_run (by decide +kernel)

def box27686_19_gram1630 : Tree 12 := .split 7 0x3270213070a2a031703171a575a3 1 7 (-48713039022238) box27686_19_gram1631 box27686_19_gram1636
private theorem box27686_19_gram1630_checked : box27686_19_gram1630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1629_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1630_run box27686_19_gram1630_left_eq box27686_19_gram1630_right_eq box27686_19_gram1631_checked box27686_19_gram1636_checked

private def box27686_19_gram1637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1629_right.bind (run row27686Orientation.signs 32 0x32a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a3515321213032a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321052732130321032a775a3a35153412130321054a1213043a732a7a17575a3a273))).map Grid.toRows)
private def box27686_19_gram1637_run0 : Option (Grid 12) := box27686_19_gram1637_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1637_run0_eq : (box27686_19_gram1629_right.bind (run row27686Orientation.signs 32 0x32a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a3515321213032a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321052732130321032a775a3a35153412130321054a1213043a732a7a17575a3a273)) = box27686_19_gram1637_run0 := by decide +kernel

private def box27686_19_gram1637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1637_run0.bind (run row27686Orientation.signs 32 0x32a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a3515321213032a775a3a2735273a3515321))).map Grid.toRows)
private def box27686_19_gram1637_run32 : Option (Grid 12) := box27686_19_gram1637_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1637_run32_eq : (box27686_19_gram1637_run0.bind (run row27686Orientation.signs 32 0x32a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a3515321213032a775a3a2735273a3515321)) = box27686_19_gram1637_run32 := by decide +kernel

private def box27686_19_gram1637_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1637_run32.bind (run row27686Orientation.signs 13 0x32a775a3a2735273a35153212130321032a775a3a2735273a351))).map Grid.toRows)
private def box27686_19_gram1637_run64 : Option (Grid 12) := box27686_19_gram1637_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1637_run64_eq : (box27686_19_gram1637_run32.bind (run row27686Orientation.signs 13 0x32a775a3a2735273a35153212130321032a775a3a2735273a351)) = box27686_19_gram1637_run64 := by decide +kernel

private theorem box27686_19_gram1637_run : box27686_19_gram1629_right.bind (run row27686Orientation.signs 77 0x32a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a3515321213032a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321052732130321032a775a3a35153412130321054a1213043a732a7a17575a3a273) = box27686_19_gram1637_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x32a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a3515321213032a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321052732130321032a775a3a35153412130321054a1213043a732a7a17575a3a273 box27686_19_gram1637_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x32a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a3515321213032a775a3a2735273a3515321 box27686_19_gram1637_run32_eq (box27686_19_gram1637_run64_eq))

private def box27686_19_gram1637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1637_run64 0 0 1 7 (-48868619133785) false).map Grid.toRows)
private def box27686_19_gram1637_left : Option (Grid 12) := box27686_19_gram1637_leftRows.map Grid.ofRows
private theorem box27686_19_gram1637_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1637_run64 0 0 1 7 (-48868619133785) false = box27686_19_gram1637_left := by decide +kernel

private def box27686_19_gram1637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1637_run64 0 0 1 7 (-48868619133785) true).map Grid.toRows)
private def box27686_19_gram1637_right : Option (Grid 12) := box27686_19_gram1637_rightRows.map Grid.ofRows
private theorem box27686_19_gram1637_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1637_run64 0 0 1 7 (-48868619133785) true = box27686_19_gram1637_right := by decide +kernel

private def box27686_19_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1637_left.bind (run row27686Orientation.signs 32 0x7241423143212130321042a732a721a7a273a4714271a351435153212130321032a721a7a17575a3a27354715271a35153212130321032a721a775a3a2735271a35153212130321032a775a3a2735271a3514231532121303210))).map Grid.toRows)
private def box27686_19_gram1638_run0 : Option (Grid 12) := box27686_19_gram1638_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1638_run0_eq : (box27686_19_gram1637_left.bind (run row27686Orientation.signs 32 0x7241423143212130321042a732a721a7a273a4714271a351435153212130321032a721a7a17575a3a27354715271a35153212130321032a721a775a3a2735271a35153212130321032a775a3a2735271a3514231532121303210)) = box27686_19_gram1638_run0 := by decide +kernel

private def box27686_19_gram1638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1638_run0.bind (run row27686Orientation.signs 13 0x7241423143212130321042a732a721a7a273a4714271a3514351))).map Grid.toRows)
private def box27686_19_gram1638_run32 : Option (Grid 12) := box27686_19_gram1638_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1638_run32_eq : (box27686_19_gram1638_run0.bind (run row27686Orientation.signs 13 0x7241423143212130321042a732a721a7a273a4714271a3514351)) = box27686_19_gram1638_run32 := by decide +kernel

private theorem box27686_19_gram1638_run : box27686_19_gram1637_left.bind (run row27686Orientation.signs 45 0x7241423143212130321042a732a721a7a273a4714271a351435153212130321032a721a7a17575a3a27354715271a35153212130321032a721a775a3a2735271a35153212130321032a775a3a2735271a3514231532121303210) = box27686_19_gram1638_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x7241423143212130321042a732a721a7a273a4714271a351435153212130321032a721a7a17575a3a27354715271a35153212130321032a721a775a3a2735271a35153212130321032a775a3a2735271a3514231532121303210 box27686_19_gram1638_run0_eq (box27686_19_gram1638_run32_eq)

def box27686_19_gram1638 : Tree 12 := .close 45 0x7241423143212130321042a732a721a7a273a4714271a351435153212130321032a721a7a17575a3a27354715271a35153212130321032a721a775a3a2735271a35153212130321032a775a3a2735271a3514231532121303210
private theorem box27686_19_gram1638_checked : box27686_19_gram1638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1637_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1638_run (by decide +kernel)

private def box27686_19_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1637_right.bind (run row27686Orientation.signs 3 0x10a3a3723271))).map Grid.toRows)
private def box27686_19_gram1639_run0 : Option (Grid 12) := box27686_19_gram1639_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1639_run0_eq : (box27686_19_gram1637_right.bind (run row27686Orientation.signs 3 0x10a3a3723271)) = box27686_19_gram1639_run0 := by decide +kernel

private theorem box27686_19_gram1639_run : box27686_19_gram1637_right.bind (run row27686Orientation.signs 3 0x10a3a3723271) = box27686_19_gram1639_run0 :=
  box27686_19_gram1639_run0_eq

def box27686_19_gram1639 : Tree 12 := .close 3 0x10a3a3723271
private theorem box27686_19_gram1639_checked : box27686_19_gram1639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1637_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1639_run (by decide +kernel)

def box27686_19_gram1637 : Tree 12 := .split 77 0x32a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a35153212130321032a775a3a2735273a3515321213032a775a3a2735273a35153212130321032a775a35273a35153212130321032a775a35273a35153212130321052732130321032a775a3a35153412130321054a1213043a732a7a17575a3a273 1 7 (-48868619133785) box27686_19_gram1638 box27686_19_gram1639
private theorem box27686_19_gram1637_checked : box27686_19_gram1637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1629_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1637_run box27686_19_gram1637_left_eq box27686_19_gram1637_right_eq box27686_19_gram1638_checked box27686_19_gram1639_checked

def box27686_19_gram1629 : Tree 12 := .split 4 0x754154a1a471a351 3 7 (88537680917979) box27686_19_gram1630 box27686_19_gram1637
theorem box27686_19_gram1629_checked : box27686_19_gram1629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1487_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1629_run box27686_19_gram1629_left_eq box27686_19_gram1629_right_eq box27686_19_gram1630_checked box27686_19_gram1637_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
