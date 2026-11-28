module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_3_gram113_run : box30328_3_gram112_left.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram112_left :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram112_left

private def box30328_3_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram112_left 0 0 5 7 (-158661617238822) false).map Grid.toRows)
private def box30328_3_gram113_left : Option (Grid 12) := box30328_3_gram113_leftRows.map Grid.ofRows
private theorem box30328_3_gram113_left_eq : splitChild? row30328Orientation.signs box30328_3_gram112_left 0 0 5 7 (-158661617238822) false = box30328_3_gram113_left := by decide +kernel

private def box30328_3_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram112_left 0 0 5 7 (-158661617238822) true).map Grid.toRows)
private def box30328_3_gram113_right : Option (Grid 12) := box30328_3_gram113_rightRows.map Grid.ofRows
private theorem box30328_3_gram113_right_eq : splitChild? row30328Orientation.signs box30328_3_gram112_left 0 0 5 7 (-158661617238822) true = box30328_3_gram113_right := by decide +kernel

private def box30328_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram113_left.bind (run row30328Orientation.signs 6 0x612071a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_3_gram114_run0 : Option (Grid 12) := box30328_3_gram114_run0Rows.map Grid.ofRows
private theorem box30328_3_gram114_run0_eq : (box30328_3_gram113_left.bind (run row30328Orientation.signs 6 0x612071a572b5a1b5b2a5ba75)) = box30328_3_gram114_run0 := by decide +kernel

private theorem box30328_3_gram114_run : box30328_3_gram113_left.bind (run row30328Orientation.signs 6 0x612071a572b5a1b5b2a5ba75) = box30328_3_gram114_run0 :=
  box30328_3_gram114_run0_eq

private def box30328_3_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram114_run0 0 0 0 5 (180863021787637) false).map Grid.toRows)
private def box30328_3_gram114_left : Option (Grid 12) := box30328_3_gram114_leftRows.map Grid.ofRows
private theorem box30328_3_gram114_left_eq : splitChild? row30328Orientation.signs box30328_3_gram114_run0 0 0 0 5 (180863021787637) false = box30328_3_gram114_left := by decide +kernel

private def box30328_3_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram114_run0 0 0 0 5 (180863021787637) true).map Grid.toRows)
private def box30328_3_gram114_right : Option (Grid 12) := box30328_3_gram114_rightRows.map Grid.ofRows
private theorem box30328_3_gram114_right_eq : splitChild? row30328Orientation.signs box30328_3_gram114_run0 0 0 0 5 (180863021787637) true = box30328_3_gram114_right := by decide +kernel

private def box30328_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram114_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150))).map Grid.toRows)
private def box30328_3_gram115_run0 : Option (Grid 12) := box30328_3_gram115_run0Rows.map Grid.ofRows
private theorem box30328_3_gram115_run0_eq : (box30328_3_gram114_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150)) = box30328_3_gram115_run0 := by decide +kernel

private theorem box30328_3_gram115_run : box30328_3_gram114_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150) = box30328_3_gram115_run0 :=
  box30328_3_gram115_run0_eq

private def box30328_3_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram115_run0 0 0 0 7 (38880622799189) false).map Grid.toRows)
private def box30328_3_gram115_left : Option (Grid 12) := box30328_3_gram115_leftRows.map Grid.ofRows
private theorem box30328_3_gram115_left_eq : splitChild? row30328Orientation.signs box30328_3_gram115_run0 0 0 0 7 (38880622799189) false = box30328_3_gram115_left := by decide +kernel

private def box30328_3_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram115_run0 0 0 0 7 (38880622799189) true).map Grid.toRows)
private def box30328_3_gram115_right : Option (Grid 12) := box30328_3_gram115_rightRows.map Grid.ofRows
private theorem box30328_3_gram115_right_eq : splitChild? row30328Orientation.signs box30328_3_gram115_run0 0 0 0 7 (38880622799189) true = box30328_3_gram115_right := by decide +kernel

private def box30328_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram115_left.bind (run row30328Orientation.signs 21 0x20a772b172a1b271a271a051a1b071b0ba70b1702170712072b571a5b0a5a172a072b052b27172a07120))).map Grid.toRows)
private def box30328_3_gram116_run0 : Option (Grid 12) := box30328_3_gram116_run0Rows.map Grid.ofRows
private theorem box30328_3_gram116_run0_eq : (box30328_3_gram115_left.bind (run row30328Orientation.signs 21 0x20a772b172a1b271a271a051a1b071b0ba70b1702170712072b571a5b0a5a172a072b052b27172a07120)) = box30328_3_gram116_run0 := by decide +kernel

private theorem box30328_3_gram116_run : box30328_3_gram115_left.bind (run row30328Orientation.signs 21 0x20a772b172a1b271a271a051a1b071b0ba70b1702170712072b571a5b0a5a172a072b052b27172a07120) = box30328_3_gram116_run0 :=
  box30328_3_gram116_run0_eq

def box30328_3_gram116 : Tree 12 := .close 21 0x20a772b172a1b271a271a051a1b071b0ba70b1702170712072b571a5b0a5a172a072b052b27172a07120
private theorem box30328_3_gram116_checked : box30328_3_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram115_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram116_run (by decide +kernel)

private theorem box30328_3_gram117_run : box30328_3_gram115_right.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram115_right :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram115_right

private def box30328_3_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram115_right 0 0 5 7 (-181594186095601) false).map Grid.toRows)
private def box30328_3_gram117_left : Option (Grid 12) := box30328_3_gram117_leftRows.map Grid.ofRows
private theorem box30328_3_gram117_left_eq : splitChild? row30328Orientation.signs box30328_3_gram115_right 0 0 5 7 (-181594186095601) false = box30328_3_gram117_left := by decide +kernel

private def box30328_3_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram115_right 0 0 5 7 (-181594186095601) true).map Grid.toRows)
private def box30328_3_gram117_right : Option (Grid 12) := box30328_3_gram117_rightRows.map Grid.ofRows
private theorem box30328_3_gram117_right_eq : splitChild? row30328Orientation.signs box30328_3_gram115_right 0 0 5 7 (-181594186095601) true = box30328_3_gram117_right := by decide +kernel

private def box30328_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram117_left.bind (run row30328Orientation.signs 32 0x61a9917697a2a67291726172a6b076b0a1b071b061b097a072a0ba70a270b17092a672b590a26072b052b271b071a051a1b071b072a0a67092a672b571a5a672a172a0726072b052b271b071a05172a0712021ba72b5a1b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_3_gram118_run0 : Option (Grid 12) := box30328_3_gram118_run0Rows.map Grid.ofRows
private theorem box30328_3_gram118_run0_eq : (box30328_3_gram117_left.bind (run row30328Orientation.signs 32 0x61a9917697a2a67291726172a6b076b0a1b071b061b097a072a0ba70a270b17092a672b590a26072b052b271b071a051a1b071b072a0a67092a672b571a5a672a172a0726072b052b271b071a05172a0712021ba72b5a1b5a0b5b2a571a5b0a5ba75)) = box30328_3_gram118_run0 := by decide +kernel

private def box30328_3_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram118_run0.bind (run row30328Orientation.signs 17 0x61a9917697a2a67291726172a6b076b0a1b071b061b097a072a0ba70a270b17092a6))).map Grid.toRows)
private def box30328_3_gram118_run32 : Option (Grid 12) := box30328_3_gram118_run32Rows.map Grid.ofRows
private theorem box30328_3_gram118_run32_eq : (box30328_3_gram118_run0.bind (run row30328Orientation.signs 17 0x61a9917697a2a67291726172a6b076b0a1b071b061b097a072a0ba70a270b17092a6)) = box30328_3_gram118_run32 := by decide +kernel

private theorem box30328_3_gram118_run : box30328_3_gram117_left.bind (run row30328Orientation.signs 49 0x61a9917697a2a67291726172a6b076b0a1b071b061b097a072a0ba70a270b17092a672b590a26072b052b271b071a051a1b071b072a0a67092a672b571a5a672a172a0726072b052b271b071a05172a0712021ba72b5a1b5a0b5b2a571a5b0a5ba75) = box30328_3_gram118_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x61a9917697a2a67291726172a6b076b0a1b071b061b097a072a0ba70a270b17092a672b590a26072b052b271b071a051a1b071b072a0a67092a672b571a5a672a172a0726072b052b271b071a05172a0712021ba72b5a1b5a0b5b2a571a5b0a5ba75 box30328_3_gram118_run0_eq (box30328_3_gram118_run32_eq)

def box30328_3_gram118 : Tree 12 := .close 49 0x61a9917697a2a67291726172a6b076b0a1b071b061b097a072a0ba70a270b17092a672b590a26072b052b271b071a051a1b071b072a0a67092a672b571a5a672a172a0726072b052b271b071a05172a0712021ba72b5a1b5a0b5b2a571a5b0a5ba75
private theorem box30328_3_gram118_checked : box30328_3_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram117_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram118_run (by decide +kernel)

private def box30328_3_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram117_right.bind (run row30328Orientation.signs 28 0x10b771a2a172b052a2b172b172a1b27171b072a0a270b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_3_gram119_run0 : Option (Grid 12) := box30328_3_gram119_run0Rows.map Grid.ofRows
private theorem box30328_3_gram119_run0_eq : (box30328_3_gram117_right.bind (run row30328Orientation.signs 28 0x10b771a2a172b052a2b172b172a1b27171b072a0a270b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75)) = box30328_3_gram119_run0 := by decide +kernel

private theorem box30328_3_gram119_run : box30328_3_gram117_right.bind (run row30328Orientation.signs 28 0x10b771a2a172b052a2b172b172a1b27171b072a0a270b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75) = box30328_3_gram119_run0 :=
  box30328_3_gram119_run0_eq

def box30328_3_gram119 : Tree 12 := .close 28 0x10b771a2a172b052a2b172b172a1b27171b072a0a270b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75
private theorem box30328_3_gram119_checked : box30328_3_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram117_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram119_run (by decide +kernel)

def box30328_3_gram117 : Tree 12 := .split 0 0x0 5 7 (-181594186095601) box30328_3_gram118 box30328_3_gram119
private theorem box30328_3_gram117_checked : box30328_3_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram115_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram117_run box30328_3_gram117_left_eq box30328_3_gram117_right_eq box30328_3_gram118_checked box30328_3_gram119_checked

def box30328_3_gram115 : Tree 12 := .split 5 0x72a0a0b5b052a0512150 0 7 (38880622799189) box30328_3_gram116 box30328_3_gram117
private theorem box30328_3_gram115_checked : box30328_3_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram114_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram115_run box30328_3_gram115_left_eq box30328_3_gram115_right_eq box30328_3_gram116_checked box30328_3_gram117_checked

private def box30328_3_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram114_right.bind (run row30328Orientation.signs 10 0xa05172b5a0b5b0a5a1b2b052b2a1a051a1522150))).map Grid.toRows)
private def box30328_3_gram120_run0 : Option (Grid 12) := box30328_3_gram120_run0Rows.map Grid.ofRows
private theorem box30328_3_gram120_run0_eq : (box30328_3_gram114_right.bind (run row30328Orientation.signs 10 0xa05172b5a0b5b0a5a1b2b052b2a1a051a1522150)) = box30328_3_gram120_run0 := by decide +kernel

private theorem box30328_3_gram120_run : box30328_3_gram114_right.bind (run row30328Orientation.signs 10 0xa05172b5a0b5b0a5a1b2b052b2a1a051a1522150) = box30328_3_gram120_run0 :=
  box30328_3_gram120_run0_eq

private def box30328_3_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram120_run0 0 0 0 7 (38880622799189) false).map Grid.toRows)
private def box30328_3_gram120_left : Option (Grid 12) := box30328_3_gram120_leftRows.map Grid.ofRows
private theorem box30328_3_gram120_left_eq : splitChild? row30328Orientation.signs box30328_3_gram120_run0 0 0 0 7 (38880622799189) false = box30328_3_gram120_left := by decide +kernel

private def box30328_3_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram120_run0 0 0 0 7 (38880622799189) true).map Grid.toRows)
private def box30328_3_gram120_right : Option (Grid 12) := box30328_3_gram120_rightRows.map Grid.ofRows
private theorem box30328_3_gram120_right_eq : splitChild? row30328Orientation.signs box30328_3_gram120_run0 0 0 0 7 (38880622799189) true = box30328_3_gram120_right := by decide +kernel

private def box30328_3_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram120_left.bind (run row30328Orientation.signs 32 0x761061a971a2a672a17291726172607272b1b27171b072a0a670217092a672b571a597a2a0726072b052b271b071a051a1b072a0a670712092a672b571a5a0726072b052b271a051a1b072a0a670712072b571a5b0a5a0726072b052b271a051a1b072a072b571a5b0a5a072b2a1a051a1b072a0b0a5b062a051a1b0a072607272a0))).map Grid.toRows)
private def box30328_3_gram121_run0 : Option (Grid 12) := box30328_3_gram121_run0Rows.map Grid.ofRows
private theorem box30328_3_gram121_run0_eq : (box30328_3_gram120_left.bind (run row30328Orientation.signs 32 0x761061a971a2a672a17291726172607272b1b27171b072a0a670217092a672b571a597a2a0726072b052b271b071a051a1b072a0a670712092a672b571a5a0726072b052b271a051a1b072a0a670712072b571a5b0a5a0726072b052b271a051a1b072a072b571a5b0a5a072b2a1a051a1b072a0b0a5b062a051a1b0a072607272a0)) = box30328_3_gram121_run0 := by decide +kernel

private def box30328_3_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram121_run0.bind (run row30328Orientation.signs 32 0x761061a971a2a672a17291726172607272b1b27171b072a0a670217092a672b571a597a2a0726072b052b271b071a051a1b072a0a670712092a672b571a5a0726072))).map Grid.toRows)
private def box30328_3_gram121_run32 : Option (Grid 12) := box30328_3_gram121_run32Rows.map Grid.ofRows
private theorem box30328_3_gram121_run32_eq : (box30328_3_gram121_run0.bind (run row30328Orientation.signs 32 0x761061a971a2a672a17291726172607272b1b27171b072a0a670217092a672b571a597a2a0726072b052b271b071a051a1b072a0a670712092a672b571a5a0726072)) = box30328_3_gram121_run32 := by decide +kernel

private def box30328_3_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram121_run32.bind (run row30328Orientation.signs 1 0x7610))).map Grid.toRows)
private def box30328_3_gram121_run64 : Option (Grid 12) := box30328_3_gram121_run64Rows.map Grid.ofRows
private theorem box30328_3_gram121_run64_eq : (box30328_3_gram121_run32.bind (run row30328Orientation.signs 1 0x7610)) = box30328_3_gram121_run64 := by decide +kernel

private theorem box30328_3_gram121_run : box30328_3_gram120_left.bind (run row30328Orientation.signs 65 0x761061a971a2a672a17291726172607272b1b27171b072a0a670217092a672b571a597a2a0726072b052b271b071a051a1b072a0a670712092a672b571a5a0726072b052b271a051a1b072a0a670712072b571a5b0a5a0726072b052b271a051a1b072a072b571a5b0a5a072b2a1a051a1b072a0b0a5b062a051a1b0a072607272a0) = box30328_3_gram121_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x761061a971a2a672a17291726172607272b1b27171b072a0a670217092a672b571a597a2a0726072b052b271b071a051a1b072a0a670712092a672b571a5a0726072b052b271a051a1b072a0a670712072b571a5b0a5a0726072b052b271a051a1b072a072b571a5b0a5a072b2a1a051a1b072a0b0a5b062a051a1b0a072607272a0 box30328_3_gram121_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x761061a971a2a672a17291726172607272b1b27171b072a0a670217092a672b571a597a2a0726072b052b271b071a051a1b072a0a670712092a672b571a5a0726072 box30328_3_gram121_run32_eq (box30328_3_gram121_run64_eq))

def box30328_3_gram121 : Tree 12 := .close 65 0x761061a971a2a672a17291726172607272b1b27171b072a0a670217092a672b571a597a2a0726072b052b271b071a051a1b072a0a670712092a672b571a5a0726072b052b271a051a1b072a0a670712072b571a5b0a5a0726072b052b271a051a1b072a072b571a5b0a5a072b2a1a051a1b072a0b0a5b062a051a1b0a072607272a0
private theorem box30328_3_gram121_checked : box30328_3_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram120_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram121_run (by decide +kernel)

private theorem box30328_3_gram122_run : box30328_3_gram120_right.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram120_right :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram120_right

private def box30328_3_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram120_right 0 0 5 7 (-181594186095601) false).map Grid.toRows)
private def box30328_3_gram122_left : Option (Grid 12) := box30328_3_gram122_leftRows.map Grid.ofRows
private theorem box30328_3_gram122_left_eq : splitChild? row30328Orientation.signs box30328_3_gram120_right 0 0 5 7 (-181594186095601) false = box30328_3_gram122_left := by decide +kernel

private def box30328_3_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram120_right 0 0 5 7 (-181594186095601) true).map Grid.toRows)
private def box30328_3_gram122_right : Option (Grid 12) := box30328_3_gram122_rightRows.map Grid.ofRows
private theorem box30328_3_gram122_right_eq : splitChild? row30328Orientation.signs box30328_3_gram120_right 0 0 5 7 (-181594186095601) true = box30328_3_gram122_right := by decide +kernel

private def box30328_3_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram122_left.bind (run row30328Orientation.signs 32 0x61a9917697a271a2a67291726172a2b172b1a6b076b0a1b071b097a0b2a072a021ba61a990a792a6a0b5b1a2b0a290a2a67291726072a2b172b1a0b1b071a1b071b0b2a072a0a0b571a597a2b1a2b0a2a2b1a0b1b271b071ba21a1b0721021ba92a672b5a0b571a5ba75a172b052b27172507150))).map Grid.toRows)
private def box30328_3_gram123_run0 : Option (Grid 12) := box30328_3_gram123_run0Rows.map Grid.ofRows
private theorem box30328_3_gram123_run0_eq : (box30328_3_gram122_left.bind (run row30328Orientation.signs 32 0x61a9917697a271a2a67291726172a2b172b1a6b076b0a1b071b097a0b2a072a021ba61a990a792a6a0b5b1a2b0a290a2a67291726072a2b172b1a0b1b071a1b071b0b2a072a0a0b571a597a2b1a2b0a2a2b1a0b1b271b071ba21a1b0721021ba92a672b5a0b571a5ba75a172b052b27172507150)) = box30328_3_gram123_run0 := by decide +kernel

private def box30328_3_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram123_run0.bind (run row30328Orientation.signs 26 0x61a9917697a271a2a67291726172a2b172b1a6b076b0a1b071b097a0b2a072a021ba61a990a792a6a0b5b1a2b0a290a2a6729172))).map Grid.toRows)
private def box30328_3_gram123_run32 : Option (Grid 12) := box30328_3_gram123_run32Rows.map Grid.ofRows
private theorem box30328_3_gram123_run32_eq : (box30328_3_gram123_run0.bind (run row30328Orientation.signs 26 0x61a9917697a271a2a67291726172a2b172b1a6b076b0a1b071b097a0b2a072a021ba61a990a792a6a0b5b1a2b0a290a2a6729172)) = box30328_3_gram123_run32 := by decide +kernel

private theorem box30328_3_gram123_run : box30328_3_gram122_left.bind (run row30328Orientation.signs 58 0x61a9917697a271a2a67291726172a2b172b1a6b076b0a1b071b097a0b2a072a021ba61a990a792a6a0b5b1a2b0a290a2a67291726072a2b172b1a0b1b071a1b071b0b2a072a0a0b571a597a2b1a2b0a2a2b1a0b1b271b071ba21a1b0721021ba92a672b5a0b571a5ba75a172b052b27172507150) = box30328_3_gram123_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x61a9917697a271a2a67291726172a2b172b1a6b076b0a1b071b097a0b2a072a021ba61a990a792a6a0b5b1a2b0a290a2a67291726072a2b172b1a0b1b071a1b071b0b2a072a0a0b571a597a2b1a2b0a2a2b1a0b1b271b071ba21a1b0721021ba92a672b5a0b571a5ba75a172b052b27172507150 box30328_3_gram123_run0_eq (box30328_3_gram123_run32_eq)

def box30328_3_gram123 : Tree 12 := .close 58 0x61a9917697a271a2a67291726172a2b172b1a6b076b0a1b071b097a0b2a072a021ba61a990a792a6a0b5b1a2b0a290a2a67291726072a2b172b1a0b1b071a1b071b0b2a072a0a0b571a597a2b1a2b0a2a2b1a0b1b271b071ba21a1b0721021ba92a672b5a0b571a5ba75a172b052b27172507150
private theorem box30328_3_gram123_checked : box30328_3_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram122_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram123_run (by decide +kernel)

private def box30328_3_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram122_right.bind (run row30328Orientation.signs 32 0x761061a9a672a172917261726072a2b172b1a6b0a1b071b0b2a072a0b1a597a2a172a0726072b052a2b1b271b071a051ba21a1b021707120721021ba92a672b571a5a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_3_gram124_run0 : Option (Grid 12) := box30328_3_gram124_run0Rows.map Grid.ofRows
private theorem box30328_3_gram124_run0_eq : (box30328_3_gram122_right.bind (run row30328Orientation.signs 32 0x761061a9a672a172917261726072a2b172b1a6b0a1b071b0b2a072a0b1a597a2a172a0726072b052a2b1b271b071a051ba21a1b021707120721021ba92a672b571a5a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75)) = box30328_3_gram124_run0 := by decide +kernel

private def box30328_3_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram124_run0.bind (run row30328Orientation.signs 16 0x761061a9a672a172917261726072a2b172b1a6b0a1b071b0b2a072a0b1a597a2))).map Grid.toRows)
private def box30328_3_gram124_run32 : Option (Grid 12) := box30328_3_gram124_run32Rows.map Grid.ofRows
private theorem box30328_3_gram124_run32_eq : (box30328_3_gram124_run0.bind (run row30328Orientation.signs 16 0x761061a9a672a172917261726072a2b172b1a6b0a1b071b0b2a072a0b1a597a2)) = box30328_3_gram124_run32 := by decide +kernel

private theorem box30328_3_gram124_run : box30328_3_gram122_right.bind (run row30328Orientation.signs 48 0x761061a9a672a172917261726072a2b172b1a6b0a1b071b0b2a072a0b1a597a2a172a0726072b052a2b1b271b071a051ba21a1b021707120721021ba92a672b571a5a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75) = box30328_3_gram124_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x761061a9a672a172917261726072a2b172b1a6b0a1b071b0b2a072a0b1a597a2a172a0726072b052a2b1b271b071a051ba21a1b021707120721021ba92a672b571a5a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75 box30328_3_gram124_run0_eq (box30328_3_gram124_run32_eq)

def box30328_3_gram124 : Tree 12 := .close 48 0x761061a9a672a172917261726072a2b172b1a6b0a1b071b0b2a072a0b1a597a2a172a0726072b052a2b1b271b071a051ba21a1b021707120721021ba92a672b571a5a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75
private theorem box30328_3_gram124_checked : box30328_3_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram122_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram124_run (by decide +kernel)

def box30328_3_gram122 : Tree 12 := .split 0 0x0 5 7 (-181594186095601) box30328_3_gram123 box30328_3_gram124
private theorem box30328_3_gram122_checked : box30328_3_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram120_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram122_run box30328_3_gram122_left_eq box30328_3_gram122_right_eq box30328_3_gram123_checked box30328_3_gram124_checked

def box30328_3_gram120 : Tree 12 := .split 10 0xa05172b5a0b5b0a5a1b2b052b2a1a051a1522150 0 7 (38880622799189) box30328_3_gram121 box30328_3_gram122
private theorem box30328_3_gram120_checked : box30328_3_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram114_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram120_run box30328_3_gram120_left_eq box30328_3_gram120_right_eq box30328_3_gram121_checked box30328_3_gram122_checked

def box30328_3_gram114 : Tree 12 := .split 6 0x612071a572b5a1b5b2a5ba75 0 5 (180863021787637) box30328_3_gram115 box30328_3_gram120
private theorem box30328_3_gram114_checked : box30328_3_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram114_run box30328_3_gram114_left_eq box30328_3_gram114_right_eq box30328_3_gram115_checked box30328_3_gram120_checked

private def box30328_3_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram113_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_3_gram125_run0 : Option (Grid 12) := box30328_3_gram125_run0Rows.map Grid.ofRows
private theorem box30328_3_gram125_run0_eq : (box30328_3_gram113_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_3_gram125_run0 := by decide +kernel

private theorem box30328_3_gram125_run : box30328_3_gram113_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_3_gram125_run0 :=
  box30328_3_gram125_run0_eq

private def box30328_3_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram125_run0 0 0 0 5 (180863021787637) false).map Grid.toRows)
private def box30328_3_gram125_left : Option (Grid 12) := box30328_3_gram125_leftRows.map Grid.ofRows
private theorem box30328_3_gram125_left_eq : splitChild? row30328Orientation.signs box30328_3_gram125_run0 0 0 0 5 (180863021787637) false = box30328_3_gram125_left := by decide +kernel

private def box30328_3_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram125_run0 0 0 0 5 (180863021787637) true).map Grid.toRows)
private def box30328_3_gram125_right : Option (Grid 12) := box30328_3_gram125_rightRows.map Grid.ofRows
private theorem box30328_3_gram125_right_eq : splitChild? row30328Orientation.signs box30328_3_gram125_run0 0 0 0 5 (180863021787637) true = box30328_3_gram125_right := by decide +kernel

private def box30328_3_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram125_left.bind (run row30328Orientation.signs 32 0xa075a07272b15071a051705171b0b1702170752071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b27172a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_3_gram126_run0 : Option (Grid 12) := box30328_3_gram126_run0Rows.map Grid.ofRows
private theorem box30328_3_gram126_run0_eq : (box30328_3_gram125_left.bind (run row30328Orientation.signs 32 0xa075a07272b15071a051705171b0b1702170752071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b27172a0a051712072b571a5a152b2512150)) = box30328_3_gram126_run0 := by decide +kernel

private def box30328_3_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram126_run0.bind (run row30328Orientation.signs 1 0xa075))).map Grid.toRows)
private def box30328_3_gram126_run32 : Option (Grid 12) := box30328_3_gram126_run32Rows.map Grid.ofRows
private theorem box30328_3_gram126_run32_eq : (box30328_3_gram126_run0.bind (run row30328Orientation.signs 1 0xa075)) = box30328_3_gram126_run32 := by decide +kernel

private theorem box30328_3_gram126_run : box30328_3_gram125_left.bind (run row30328Orientation.signs 33 0xa075a07272b15071a051705171b0b1702170752071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b27172a0a051712072b571a5a152b2512150) = box30328_3_gram126_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xa075a07272b15071a051705171b0b1702170752071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b27172a0a051712072b571a5a152b2512150 box30328_3_gram126_run0_eq (box30328_3_gram126_run32_eq)

def box30328_3_gram126 : Tree 12 := .close 33 0xa075a07272b15071a051705171b0b1702170752071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b27172a0a051712072b571a5a152b2512150
private theorem box30328_3_gram126_checked : box30328_3_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram125_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram126_run (by decide +kernel)

private def box30328_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram125_right.bind (run row30328Orientation.signs 9 0xa07272a0a051612072b571a5a152b2512150))).map Grid.toRows)
private def box30328_3_gram127_run0 : Option (Grid 12) := box30328_3_gram127_run0Rows.map Grid.ofRows
private theorem box30328_3_gram127_run0_eq : (box30328_3_gram125_right.bind (run row30328Orientation.signs 9 0xa07272a0a051612072b571a5a152b2512150)) = box30328_3_gram127_run0 := by decide +kernel

private theorem box30328_3_gram127_run : box30328_3_gram125_right.bind (run row30328Orientation.signs 9 0xa07272a0a051612072b571a5a152b2512150) = box30328_3_gram127_run0 :=
  box30328_3_gram127_run0_eq

private def box30328_3_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram127_run0 0 0 0 7 (38880622799189) false).map Grid.toRows)
private def box30328_3_gram127_left : Option (Grid 12) := box30328_3_gram127_leftRows.map Grid.ofRows
private theorem box30328_3_gram127_left_eq : splitChild? row30328Orientation.signs box30328_3_gram127_run0 0 0 0 7 (38880622799189) false = box30328_3_gram127_left := by decide +kernel

private def box30328_3_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram127_run0 0 0 0 7 (38880622799189) true).map Grid.toRows)
private def box30328_3_gram127_right : Option (Grid 12) := box30328_3_gram127_rightRows.map Grid.ofRows
private theorem box30328_3_gram127_right_eq : splitChild? row30328Orientation.signs box30328_3_gram127_run0 0 0 0 7 (38880622799189) true = box30328_3_gram127_right := by decide +kernel

private def box30328_3_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram127_left.bind (run row30328Orientation.signs 25 0xa271a1b071b072a0ba702170a0b772b571a5b052b271b071a0512170752071207210b0a772b571a5a172b27172a021707120))).map Grid.toRows)
private def box30328_3_gram128_run0 : Option (Grid 12) := box30328_3_gram128_run0Rows.map Grid.ofRows
private theorem box30328_3_gram128_run0_eq : (box30328_3_gram127_left.bind (run row30328Orientation.signs 25 0xa271a1b071b072a0ba702170a0b772b571a5b052b271b071a0512170752071207210b0a772b571a5a172b27172a021707120)) = box30328_3_gram128_run0 := by decide +kernel

private theorem box30328_3_gram128_run : box30328_3_gram127_left.bind (run row30328Orientation.signs 25 0xa271a1b071b072a0ba702170a0b772b571a5b052b271b071a0512170752071207210b0a772b571a5a172b27172a021707120) = box30328_3_gram128_run0 :=
  box30328_3_gram128_run0_eq

def box30328_3_gram128 : Tree 12 := .close 25 0xa271a1b071b072a0ba702170a0b772b571a5b052b271b071a0512170752071207210b0a772b571a5a172b27172a021707120
private theorem box30328_3_gram128_checked : box30328_3_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram127_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram128_run (by decide +kernel)

private theorem box30328_3_gram129_run : box30328_3_gram127_right.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram127_right :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram127_right

private def box30328_3_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram127_right 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram129_left : Option (Grid 12) := box30328_3_gram129_leftRows.map Grid.ofRows
private theorem box30328_3_gram129_left_eq : splitChild? row30328Orientation.signs box30328_3_gram127_right 0 0 5 7 (-135729048382044) false = box30328_3_gram129_left := by decide +kernel

private def box30328_3_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram127_right 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram129_right : Option (Grid 12) := box30328_3_gram129_rightRows.map Grid.ofRows
private theorem box30328_3_gram129_right_eq : splitChild? row30328Orientation.signs box30328_3_gram127_right 0 0 5 7 (-135729048382044) true = box30328_3_gram129_right := by decide +kernel

private def box30328_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram129_left.bind (run row30328Orientation.signs 32 0x61a9a17291726172a2b1a1b071b0b2a072a0a670217071a597a2a672a0726072b052b271b071a051a1b072a0712092a672b5a672a072b052a051a1b0b2a072a0a072b052b2a1b0717251a0512170712072b571a5a1b2b2a1b0a5ba75))).map Grid.toRows)
private def box30328_3_gram130_run0 : Option (Grid 12) := box30328_3_gram130_run0Rows.map Grid.ofRows
private theorem box30328_3_gram130_run0_eq : (box30328_3_gram129_left.bind (run row30328Orientation.signs 32 0x61a9a17291726172a2b1a1b071b0b2a072a0a670217071a597a2a672a0726072b052b271b071a051a1b072a0712092a672b5a672a072b052a051a1b0b2a072a0a072b052b2a1b0717251a0512170712072b571a5a1b2b2a1b0a5ba75)) = box30328_3_gram130_run0 := by decide +kernel

private def box30328_3_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram130_run0.bind (run row30328Orientation.signs 14 0x61a9a17291726172a2b1a1b071b0b2a072a0a670217071a597a2a672))).map Grid.toRows)
private def box30328_3_gram130_run32 : Option (Grid 12) := box30328_3_gram130_run32Rows.map Grid.ofRows
private theorem box30328_3_gram130_run32_eq : (box30328_3_gram130_run0.bind (run row30328Orientation.signs 14 0x61a9a17291726172a2b1a1b071b0b2a072a0a670217071a597a2a672)) = box30328_3_gram130_run32 := by decide +kernel

private theorem box30328_3_gram130_run : box30328_3_gram129_left.bind (run row30328Orientation.signs 46 0x61a9a17291726172a2b1a1b071b0b2a072a0a670217071a597a2a672a0726072b052b271b071a051a1b072a0712092a672b5a672a072b052a051a1b0b2a072a0a072b052b2a1b0717251a0512170712072b571a5a1b2b2a1b0a5ba75) = box30328_3_gram130_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x61a9a17291726172a2b1a1b071b0b2a072a0a670217071a597a2a672a0726072b052b271b071a051a1b072a0712092a672b5a672a072b052a051a1b0b2a072a0a072b052b2a1b0717251a0512170712072b571a5a1b2b2a1b0a5ba75 box30328_3_gram130_run0_eq (box30328_3_gram130_run32_eq)

def box30328_3_gram130 : Tree 12 := .close 46 0x61a9a17291726172a2b1a1b071b0b2a072a0a670217071a597a2a672a0726072b052b271b071a051a1b072a0712092a672b5a672a072b052a051a1b0b2a072a0a072b052b2a1b0717251a0512170712072b571a5a1b2b2a1b0a5ba75
private theorem box30328_3_gram130_checked : box30328_3_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram129_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram130_run (by decide +kernel)

private def box30328_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram129_right.bind (run row30328Orientation.signs 32 0x20b5b071502171b021707250715072b5b1a571a5a175a172b052b27171b072a0712072b5b052b071b251a051217072b571a5a152b2512170712072b571a5b0a5ba75))).map Grid.toRows)
private def box30328_3_gram131_run0 : Option (Grid 12) := box30328_3_gram131_run0Rows.map Grid.ofRows
private theorem box30328_3_gram131_run0_eq : (box30328_3_gram129_right.bind (run row30328Orientation.signs 32 0x20b5b071502171b021707250715072b5b1a571a5a175a172b052b27171b072a0712072b5b052b071b251a051217072b571a5a152b2512170712072b571a5b0a5ba75)) = box30328_3_gram131_run0 := by decide +kernel

private def box30328_3_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram131_run0.bind (run row30328Orientation.signs 1 0x20b5))).map Grid.toRows)
private def box30328_3_gram131_run32 : Option (Grid 12) := box30328_3_gram131_run32Rows.map Grid.ofRows
private theorem box30328_3_gram131_run32_eq : (box30328_3_gram131_run0.bind (run row30328Orientation.signs 1 0x20b5)) = box30328_3_gram131_run32 := by decide +kernel

private theorem box30328_3_gram131_run : box30328_3_gram129_right.bind (run row30328Orientation.signs 33 0x20b5b071502171b021707250715072b5b1a571a5a175a172b052b27171b072a0712072b5b052b071b251a051217072b571a5a152b2512170712072b571a5b0a5ba75) = box30328_3_gram131_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x20b5b071502171b021707250715072b5b1a571a5a175a172b052b27171b072a0712072b5b052b071b251a051217072b571a5a152b2512170712072b571a5b0a5ba75 box30328_3_gram131_run0_eq (box30328_3_gram131_run32_eq)

def box30328_3_gram131 : Tree 12 := .close 33 0x20b5b071502171b021707250715072b5b1a571a5a175a172b052b27171b072a0712072b5b052b071b251a051217072b571a5a152b2512170712072b571a5b0a5ba75
private theorem box30328_3_gram131_checked : box30328_3_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram129_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram131_run (by decide +kernel)

def box30328_3_gram129 : Tree 12 := .split 0 0x0 5 7 (-135729048382044) box30328_3_gram130 box30328_3_gram131
private theorem box30328_3_gram129_checked : box30328_3_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram127_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram129_run box30328_3_gram129_left_eq box30328_3_gram129_right_eq box30328_3_gram130_checked box30328_3_gram131_checked

def box30328_3_gram127 : Tree 12 := .split 9 0xa07272a0a051612072b571a5a152b2512150 0 7 (38880622799189) box30328_3_gram128 box30328_3_gram129
private theorem box30328_3_gram127_checked : box30328_3_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram125_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram127_run box30328_3_gram127_left_eq box30328_3_gram127_right_eq box30328_3_gram128_checked box30328_3_gram129_checked

def box30328_3_gram125 : Tree 12 := .split 1 0xba75 0 5 (180863021787637) box30328_3_gram126 box30328_3_gram127
private theorem box30328_3_gram125_checked : box30328_3_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram113_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram125_run box30328_3_gram125_left_eq box30328_3_gram125_right_eq box30328_3_gram126_checked box30328_3_gram127_checked

def box30328_3_gram113 : Tree 12 := .split 0 0x0 5 7 (-158661617238822) box30328_3_gram114 box30328_3_gram125
theorem box30328_3_gram113_checked : box30328_3_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram112_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram113_run box30328_3_gram113_left_eq box30328_3_gram113_right_eq box30328_3_gram114_checked box30328_3_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
