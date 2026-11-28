module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_4_gram115_run : box30328_4_gram114_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram114_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram114_left

private def box30328_4_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram114_left 0 0 5 7 (-159029961506795) false).map Grid.toRows)
private def box30328_4_gram115_left : Option (Grid 12) := box30328_4_gram115_leftRows.map Grid.ofRows
private theorem box30328_4_gram115_left_eq : splitChild? row30328Orientation.signs box30328_4_gram114_left 0 0 5 7 (-159029961506795) false = box30328_4_gram115_left := by decide +kernel

private def box30328_4_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram114_left 0 0 5 7 (-159029961506795) true).map Grid.toRows)
private def box30328_4_gram115_right : Option (Grid 12) := box30328_4_gram115_rightRows.map Grid.ofRows
private theorem box30328_4_gram115_right_eq : splitChild? row30328Orientation.signs box30328_4_gram114_left 0 0 5 7 (-159029961506795) true = box30328_4_gram115_right := by decide +kernel

private def box30328_4_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram115_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram116_run0 : Option (Grid 12) := box30328_4_gram116_run0Rows.map Grid.ofRows
private theorem box30328_4_gram116_run0_eq : (box30328_4_gram115_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_4_gram116_run0 := by decide +kernel

private theorem box30328_4_gram116_run : box30328_4_gram115_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_4_gram116_run0 :=
  box30328_4_gram116_run0_eq

private def box30328_4_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram116_run0 0 0 0 5 (181091730033100) false).map Grid.toRows)
private def box30328_4_gram116_left : Option (Grid 12) := box30328_4_gram116_leftRows.map Grid.ofRows
private theorem box30328_4_gram116_left_eq : splitChild? row30328Orientation.signs box30328_4_gram116_run0 0 0 0 5 (181091730033100) false = box30328_4_gram116_left := by decide +kernel

private def box30328_4_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram116_run0 0 0 0 5 (181091730033100) true).map Grid.toRows)
private def box30328_4_gram116_right : Option (Grid 12) := box30328_4_gram116_rightRows.map Grid.ofRows
private theorem box30328_4_gram116_right_eq : splitChild? row30328Orientation.signs box30328_4_gram116_run0 0 0 0 5 (181091730033100) true = box30328_4_gram116_right := by decide +kernel

private def box30328_4_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram116_left.bind (run row30328Orientation.signs 7 0xa07272a06120a0b5b052a0512150))).map Grid.toRows)
private def box30328_4_gram117_run0 : Option (Grid 12) := box30328_4_gram117_run0Rows.map Grid.ofRows
private theorem box30328_4_gram117_run0_eq : (box30328_4_gram116_left.bind (run row30328Orientation.signs 7 0xa07272a06120a0b5b052a0512150)) = box30328_4_gram117_run0 := by decide +kernel

private theorem box30328_4_gram117_run : box30328_4_gram116_left.bind (run row30328Orientation.signs 7 0xa07272a06120a0b5b052a0512150) = box30328_4_gram117_run0 :=
  box30328_4_gram117_run0_eq

private def box30328_4_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram117_run0 0 0 0 7 (39373272796630) false).map Grid.toRows)
private def box30328_4_gram117_left : Option (Grid 12) := box30328_4_gram117_leftRows.map Grid.ofRows
private theorem box30328_4_gram117_left_eq : splitChild? row30328Orientation.signs box30328_4_gram117_run0 0 0 0 7 (39373272796630) false = box30328_4_gram117_left := by decide +kernel

private def box30328_4_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram117_run0 0 0 0 7 (39373272796630) true).map Grid.toRows)
private def box30328_4_gram117_right : Option (Grid 12) := box30328_4_gram117_rightRows.map Grid.ofRows
private theorem box30328_4_gram117_right_eq : splitChild? row30328Orientation.signs box30328_4_gram117_run0 0 0 0 7 (39373272796630) true = box30328_4_gram117_right := by decide +kernel

private def box30328_4_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram117_left.bind (run row30328Orientation.signs 22 0x10b771a2a172b052a2b172b1b27171b072a0ba70b1702170712072b571a5b0a5a172a072b052b27172a07120))).map Grid.toRows)
private def box30328_4_gram118_run0 : Option (Grid 12) := box30328_4_gram118_run0Rows.map Grid.ofRows
private theorem box30328_4_gram118_run0_eq : (box30328_4_gram117_left.bind (run row30328Orientation.signs 22 0x10b771a2a172b052a2b172b1b27171b072a0ba70b1702170712072b571a5b0a5a172a072b052b27172a07120)) = box30328_4_gram118_run0 := by decide +kernel

private theorem box30328_4_gram118_run : box30328_4_gram117_left.bind (run row30328Orientation.signs 22 0x10b771a2a172b052a2b172b1b27171b072a0ba70b1702170712072b571a5b0a5a172a072b052b27172a07120) = box30328_4_gram118_run0 :=
  box30328_4_gram118_run0_eq

def box30328_4_gram118 : Tree 12 := .close 22 0x10b771a2a172b052a2b172b1b27171b072a0ba70b1702170712072b571a5b0a5a172a072b052b27172a07120
private theorem box30328_4_gram118_checked : box30328_4_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram117_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram118_run (by decide +kernel)

private theorem box30328_4_gram119_run : box30328_4_gram117_right.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram117_right :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram117_right

private def box30328_4_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram117_right 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram119_left : Option (Grid 12) := box30328_4_gram119_leftRows.map Grid.ofRows
private theorem box30328_4_gram119_left_eq : splitChild? row30328Orientation.signs box30328_4_gram117_right 0 0 5 7 (-181870717206320) false = box30328_4_gram119_left := by decide +kernel

private def box30328_4_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram117_right 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram119_right : Option (Grid 12) := box30328_4_gram119_rightRows.map Grid.ofRows
private theorem box30328_4_gram119_right_eq : splitChild? row30328Orientation.signs box30328_4_gram117_right 0 0 5 7 (-181870717206320) true = box30328_4_gram119_right := by decide +kernel

private def box30328_4_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram119_left.bind (run row30328Orientation.signs 32 0x762176b072a021ba61a9b0a2a6729172a051a6b0a1b071b061b097a0b2a072a0ba70a270b170217090a772b590a2a0726072b052b271b071a051a1b071b0721021ba92a672b571a5b0a2a672a1726172a072b271b071a051ba2172a0712021ba72b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_4_gram120_run0 : Option (Grid 12) := box30328_4_gram120_run0Rows.map Grid.ofRows
private theorem box30328_4_gram120_run0_eq : (box30328_4_gram119_left.bind (run row30328Orientation.signs 32 0x762176b072a021ba61a9b0a2a6729172a051a6b0a1b071b061b097a0b2a072a0ba70a270b170217090a772b590a2a0726072b052b271b071a051a1b071b0721021ba92a672b571a5b0a2a672a1726172a072b271b071a051ba2172a0712021ba72b5a1b5b2a571a5b0a5ba75)) = box30328_4_gram120_run0 := by decide +kernel

private def box30328_4_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram120_run0.bind (run row30328Orientation.signs 22 0x762176b072a021ba61a9b0a2a6729172a051a6b0a1b071b061b097a0b2a072a0ba70a270b170217090a772b5))).map Grid.toRows)
private def box30328_4_gram120_run32 : Option (Grid 12) := box30328_4_gram120_run32Rows.map Grid.ofRows
private theorem box30328_4_gram120_run32_eq : (box30328_4_gram120_run0.bind (run row30328Orientation.signs 22 0x762176b072a021ba61a9b0a2a6729172a051a6b0a1b071b061b097a0b2a072a0ba70a270b170217090a772b5)) = box30328_4_gram120_run32 := by decide +kernel

private theorem box30328_4_gram120_run : box30328_4_gram119_left.bind (run row30328Orientation.signs 54 0x762176b072a021ba61a9b0a2a6729172a051a6b0a1b071b061b097a0b2a072a0ba70a270b170217090a772b590a2a0726072b052b271b071a051a1b071b0721021ba92a672b571a5b0a2a672a1726172a072b271b071a051ba2172a0712021ba72b5a1b5b2a571a5b0a5ba75) = box30328_4_gram120_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x762176b072a021ba61a9b0a2a6729172a051a6b0a1b071b061b097a0b2a072a0ba70a270b170217090a772b590a2a0726072b052b271b071a051a1b071b0721021ba92a672b571a5b0a2a672a1726172a072b271b071a051ba2172a0712021ba72b5a1b5b2a571a5b0a5ba75 box30328_4_gram120_run0_eq (box30328_4_gram120_run32_eq)

def box30328_4_gram120 : Tree 12 := .close 54 0x762176b072a021ba61a9b0a2a6729172a051a6b0a1b071b061b097a0b2a072a0ba70a270b170217090a772b590a2a0726072b052b271b071a051a1b071b0721021ba92a672b571a5b0a2a672a1726172a072b271b071a051ba2172a0712021ba72b5a1b5b2a571a5b0a5ba75
private theorem box30328_4_gram120_checked : box30328_4_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram119_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram120_run (by decide +kernel)

private def box30328_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram119_right.bind (run row30328Orientation.signs 27 0xba70ba10a072b052a2b172b1b271b071a051a1b071b0b1702170721072b571a5a172a072b052b271b071712072b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_4_gram121_run0 : Option (Grid 12) := box30328_4_gram121_run0Rows.map Grid.ofRows
private theorem box30328_4_gram121_run0_eq : (box30328_4_gram119_right.bind (run row30328Orientation.signs 27 0xba70ba10a072b052a2b172b1b271b071a051a1b071b0b1702170721072b571a5a172a072b052b271b071712072b5b2a571a5b0a5ba75)) = box30328_4_gram121_run0 := by decide +kernel

private theorem box30328_4_gram121_run : box30328_4_gram119_right.bind (run row30328Orientation.signs 27 0xba70ba10a072b052a2b172b1b271b071a051a1b071b0b1702170721072b571a5a172a072b052b271b071712072b5b2a571a5b0a5ba75) = box30328_4_gram121_run0 :=
  box30328_4_gram121_run0_eq

def box30328_4_gram121 : Tree 12 := .close 27 0xba70ba10a072b052a2b172b1b271b071a051a1b071b0b1702170721072b571a5a172a072b052b271b071712072b5b2a571a5b0a5ba75
private theorem box30328_4_gram121_checked : box30328_4_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram119_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram121_run (by decide +kernel)

def box30328_4_gram119 : Tree 12 := .split 0 0x0 5 7 (-181870717206320) box30328_4_gram120 box30328_4_gram121
private theorem box30328_4_gram119_checked : box30328_4_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram117_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram119_run box30328_4_gram119_left_eq box30328_4_gram119_right_eq box30328_4_gram120_checked box30328_4_gram121_checked

def box30328_4_gram117 : Tree 12 := .split 7 0xa07272a06120a0b5b052a0512150 0 7 (39373272796630) box30328_4_gram118 box30328_4_gram119
private theorem box30328_4_gram117_checked : box30328_4_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram116_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram117_run box30328_4_gram117_left_eq box30328_4_gram117_right_eq box30328_4_gram118_checked box30328_4_gram119_checked

private def box30328_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram116_right.bind (run row30328Orientation.signs 13 0xa051ba2172b5a0b571a5b0a5a1b2b052b2a1a0516120a1b22150))).map Grid.toRows)
private def box30328_4_gram122_run0 : Option (Grid 12) := box30328_4_gram122_run0Rows.map Grid.ofRows
private theorem box30328_4_gram122_run0_eq : (box30328_4_gram116_right.bind (run row30328Orientation.signs 13 0xa051ba2172b5a0b571a5b0a5a1b2b052b2a1a0516120a1b22150)) = box30328_4_gram122_run0 := by decide +kernel

private theorem box30328_4_gram122_run : box30328_4_gram116_right.bind (run row30328Orientation.signs 13 0xa051ba2172b5a0b571a5b0a5a1b2b052b2a1a0516120a1b22150) = box30328_4_gram122_run0 :=
  box30328_4_gram122_run0_eq

private def box30328_4_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram122_run0 0 0 0 7 (39373272796630) false).map Grid.toRows)
private def box30328_4_gram122_left : Option (Grid 12) := box30328_4_gram122_leftRows.map Grid.ofRows
private theorem box30328_4_gram122_left_eq : splitChild? row30328Orientation.signs box30328_4_gram122_run0 0 0 0 7 (39373272796630) false = box30328_4_gram122_left := by decide +kernel

private def box30328_4_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram122_run0 0 0 0 7 (39373272796630) true).map Grid.toRows)
private def box30328_4_gram122_right : Option (Grid 12) := box30328_4_gram122_rightRows.map Grid.ofRows
private theorem box30328_4_gram122_right_eq : splitChild? row30328Orientation.signs box30328_4_gram122_run0 0 0 0 7 (39373272796630) true = box30328_4_gram122_right := by decide +kernel

private def box30328_4_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram122_left.bind (run row30328Orientation.signs 32 0x761061a971a2a672a1729172607272b1b27171b072a0a670217092a672b571a597a2a672a0726072b052b271b071a051a1b072a0a67021707120b0a792a672b571a5a672a0726072b052b271a051ba21a1b072a0a670712072b571a5a0726072b052b271a051a1b072a072b571a5b0a5a072b052b271a051a1b072a072b571a5b0a5a072b062a051a1b072a0a0726072b2a1a051a1b072a072b5b0a5b2a1a051a1b0b062a072607272a0))).map Grid.toRows)
private def box30328_4_gram123_run0 : Option (Grid 12) := box30328_4_gram123_run0Rows.map Grid.ofRows
private theorem box30328_4_gram123_run0_eq : (box30328_4_gram122_left.bind (run row30328Orientation.signs 32 0x761061a971a2a672a1729172607272b1b27171b072a0a670217092a672b571a597a2a672a0726072b052b271b071a051a1b072a0a67021707120b0a792a672b571a5a672a0726072b052b271a051ba21a1b072a0a670712072b571a5a0726072b052b271a051a1b072a072b571a5b0a5a072b052b271a051a1b072a072b571a5b0a5a072b062a051a1b072a0a0726072b2a1a051a1b072a072b5b0a5b2a1a051a1b0b062a072607272a0)) = box30328_4_gram123_run0 := by decide +kernel

private def box30328_4_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram123_run0.bind (run row30328Orientation.signs 32 0x761061a971a2a672a1729172607272b1b27171b072a0a670217092a672b571a597a2a672a0726072b052b271b071a051a1b072a0a67021707120b0a792a672b571a5a672a0726072b052b271a051ba21a1b072a0a670712072b571a5a0726072b052b271a051a1b072a0))).map Grid.toRows)
private def box30328_4_gram123_run32 : Option (Grid 12) := box30328_4_gram123_run32Rows.map Grid.ofRows
private theorem box30328_4_gram123_run32_eq : (box30328_4_gram123_run0.bind (run row30328Orientation.signs 32 0x761061a971a2a672a1729172607272b1b27171b072a0a670217092a672b571a597a2a672a0726072b052b271b071a051a1b072a0a67021707120b0a792a672b571a5a672a0726072b052b271a051ba21a1b072a0a670712072b571a5a0726072b052b271a051a1b072a0)) = box30328_4_gram123_run32 := by decide +kernel

private def box30328_4_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram123_run32.bind (run row30328Orientation.signs 21 0x761061a971a2a672a1729172607272b1b27171b072a0a670217092a672b571a597a2a672a0726072b052))).map Grid.toRows)
private def box30328_4_gram123_run64 : Option (Grid 12) := box30328_4_gram123_run64Rows.map Grid.ofRows
private theorem box30328_4_gram123_run64_eq : (box30328_4_gram123_run32.bind (run row30328Orientation.signs 21 0x761061a971a2a672a1729172607272b1b27171b072a0a670217092a672b571a597a2a672a0726072b052)) = box30328_4_gram123_run64 := by decide +kernel

private theorem box30328_4_gram123_run : box30328_4_gram122_left.bind (run row30328Orientation.signs 85 0x761061a971a2a672a1729172607272b1b27171b072a0a670217092a672b571a597a2a672a0726072b052b271b071a051a1b072a0a67021707120b0a792a672b571a5a672a0726072b052b271a051ba21a1b072a0a670712072b571a5a0726072b052b271a051a1b072a072b571a5b0a5a072b052b271a051a1b072a072b571a5b0a5a072b062a051a1b072a0a0726072b2a1a051a1b072a072b5b0a5b2a1a051a1b0b062a072607272a0) = box30328_4_gram123_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x761061a971a2a672a1729172607272b1b27171b072a0a670217092a672b571a597a2a672a0726072b052b271b071a051a1b072a0a67021707120b0a792a672b571a5a672a0726072b052b271a051ba21a1b072a0a670712072b571a5a0726072b052b271a051a1b072a072b571a5b0a5a072b052b271a051a1b072a072b571a5b0a5a072b062a051a1b072a0a0726072b2a1a051a1b072a072b5b0a5b2a1a051a1b0b062a072607272a0 box30328_4_gram123_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x761061a971a2a672a1729172607272b1b27171b072a0a670217092a672b571a597a2a672a0726072b052b271b071a051a1b072a0a67021707120b0a792a672b571a5a672a0726072b052b271a051ba21a1b072a0a670712072b571a5a0726072b052b271a051a1b072a0 box30328_4_gram123_run32_eq (box30328_4_gram123_run64_eq))

def box30328_4_gram123 : Tree 12 := .close 85 0x761061a971a2a672a1729172607272b1b27171b072a0a670217092a672b571a597a2a672a0726072b052b271b071a051a1b072a0a67021707120b0a792a672b571a5a672a0726072b052b271a051ba21a1b072a0a670712072b571a5a0726072b052b271a051a1b072a072b571a5b0a5a072b052b271a051a1b072a072b571a5b0a5a072b062a051a1b072a0a0726072b2a1a051a1b072a072b5b0a5b2a1a051a1b0b062a072607272a0
private theorem box30328_4_gram123_checked : box30328_4_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram122_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram123_run (by decide +kernel)

private theorem box30328_4_gram124_run : box30328_4_gram122_right.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram122_right :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram122_right

private def box30328_4_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram122_right 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram124_left : Option (Grid 12) := box30328_4_gram124_leftRows.map Grid.ofRows
private theorem box30328_4_gram124_left_eq : splitChild? row30328Orientation.signs box30328_4_gram122_right 0 0 5 7 (-181870717206320) false = box30328_4_gram124_left := by decide +kernel

private def box30328_4_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram122_right 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram124_right : Option (Grid 12) := box30328_4_gram124_rightRows.map Grid.ofRows
private theorem box30328_4_gram124_right_eq : splitChild? row30328Orientation.signs box30328_4_gram122_right 0 0 5 7 (-181870717206320) true = box30328_4_gram124_right := by decide +kernel

private def box30328_4_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram124_left.bind (run row30328Orientation.signs 32 0x61a9917697a2a67291726172a2b172b1a6b076b0a1b071b0b2a072a021ba61a992a6a0b5b1a5b0a5b0a2a67291726072a2b1a0b1ba21a6b0a1b071b0b2a072a072b5a0b571a597a2b1a2b0a2a1726072a2b1a0b1b271b0717251a1b0712021ba92a672b5a0b571a5b0a5ba75a172b052b27172507150))).map Grid.toRows)
private def box30328_4_gram125_run0 : Option (Grid 12) := box30328_4_gram125_run0Rows.map Grid.ofRows
private theorem box30328_4_gram125_run0_eq : (box30328_4_gram124_left.bind (run row30328Orientation.signs 32 0x61a9917697a2a67291726172a2b172b1a6b076b0a1b071b0b2a072a021ba61a992a6a0b5b1a5b0a5b0a2a67291726072a2b1a0b1ba21a6b0a1b071b0b2a072a072b5a0b571a597a2b1a2b0a2a1726072a2b1a0b1b271b0717251a1b0712021ba92a672b5a0b571a5b0a5ba75a172b052b27172507150)) = box30328_4_gram125_run0 := by decide +kernel

private def box30328_4_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram125_run0.bind (run row30328Orientation.signs 27 0x61a9917697a2a67291726172a2b172b1a6b076b0a1b071b0b2a072a021ba61a992a6a0b5b1a5b0a5b0a2a67291726072a2b1a0b1ba21))).map Grid.toRows)
private def box30328_4_gram125_run32 : Option (Grid 12) := box30328_4_gram125_run32Rows.map Grid.ofRows
private theorem box30328_4_gram125_run32_eq : (box30328_4_gram125_run0.bind (run row30328Orientation.signs 27 0x61a9917697a2a67291726172a2b172b1a6b076b0a1b071b0b2a072a021ba61a992a6a0b5b1a5b0a5b0a2a67291726072a2b1a0b1ba21)) = box30328_4_gram125_run32 := by decide +kernel

private theorem box30328_4_gram125_run : box30328_4_gram124_left.bind (run row30328Orientation.signs 59 0x61a9917697a2a67291726172a2b172b1a6b076b0a1b071b0b2a072a021ba61a992a6a0b5b1a5b0a5b0a2a67291726072a2b1a0b1ba21a6b0a1b071b0b2a072a072b5a0b571a597a2b1a2b0a2a1726072a2b1a0b1b271b0717251a1b0712021ba92a672b5a0b571a5b0a5ba75a172b052b27172507150) = box30328_4_gram125_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x61a9917697a2a67291726172a2b172b1a6b076b0a1b071b0b2a072a021ba61a992a6a0b5b1a5b0a5b0a2a67291726072a2b1a0b1ba21a6b0a1b071b0b2a072a072b5a0b571a597a2b1a2b0a2a1726072a2b1a0b1b271b0717251a1b0712021ba92a672b5a0b571a5b0a5ba75a172b052b27172507150 box30328_4_gram125_run0_eq (box30328_4_gram125_run32_eq)

def box30328_4_gram125 : Tree 12 := .close 59 0x61a9917697a2a67291726172a2b172b1a6b076b0a1b071b0b2a072a021ba61a992a6a0b5b1a5b0a5b0a2a67291726072a2b1a0b1ba21a6b0a1b071b0b2a072a072b5a0b571a597a2b1a2b0a2a1726072a2b1a0b1b271b0717251a1b0712021ba92a672b5a0b571a5b0a5ba75a172b052b27172507150
private theorem box30328_4_gram125_checked : box30328_4_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram124_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram125_run (by decide +kernel)

private def box30328_4_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram124_right.bind (run row30328Orientation.signs 32 0x72b172a1b271b2617261a1b072a0716021ba61a9b1a5b0a2a672a17291726172a0726072a2b1b271b0717251a051ba21a6b0a1b071b0217072b571a597a2a0726072b052b271b071a051ba21a1b021707120721021ba92a672b571a5a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_4_gram126_run0 : Option (Grid 12) := box30328_4_gram126_run0Rows.map Grid.ofRows
private theorem box30328_4_gram126_run0_eq : (box30328_4_gram124_right.bind (run row30328Orientation.signs 32 0x72b172a1b271b2617261a1b072a0716021ba61a9b1a5b0a2a672a17291726172a0726072a2b1b271b0717251a051ba21a6b0a1b071b0217072b571a597a2a0726072b052b271b071a051ba21a1b021707120721021ba92a672b571a5a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75)) = box30328_4_gram126_run0 := by decide +kernel

private def box30328_4_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram126_run0.bind (run row30328Orientation.signs 30 0x72b172a1b271b2617261a1b072a0716021ba61a9b1a5b0a2a672a17291726172a0726072a2b1b271b0717251a051ba21a6b0a1b071b0217072b571a5))).map Grid.toRows)
private def box30328_4_gram126_run32 : Option (Grid 12) := box30328_4_gram126_run32Rows.map Grid.ofRows
private theorem box30328_4_gram126_run32_eq : (box30328_4_gram126_run0.bind (run row30328Orientation.signs 30 0x72b172a1b271b2617261a1b072a0716021ba61a9b1a5b0a2a672a17291726172a0726072a2b1b271b0717251a051ba21a6b0a1b071b0217072b571a5)) = box30328_4_gram126_run32 := by decide +kernel

private theorem box30328_4_gram126_run : box30328_4_gram124_right.bind (run row30328Orientation.signs 62 0x72b172a1b271b2617261a1b072a0716021ba61a9b1a5b0a2a672a17291726172a0726072a2b1b271b0717251a051ba21a6b0a1b071b0217072b571a597a2a0726072b052b271b071a051ba21a1b021707120721021ba92a672b571a5a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75) = box30328_4_gram126_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x72b172a1b271b2617261a1b072a0716021ba61a9b1a5b0a2a672a17291726172a0726072a2b1b271b0717251a051ba21a6b0a1b071b0217072b571a597a2a0726072b052b271b071a051ba21a1b021707120721021ba92a672b571a5a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75 box30328_4_gram126_run0_eq (box30328_4_gram126_run32_eq)

def box30328_4_gram126 : Tree 12 := .close 62 0x72b172a1b271b2617261a1b072a0716021ba61a9b1a5b0a2a672a17291726172a0726072a2b1b271b0717251a051ba21a6b0a1b071b0217072b571a597a2a0726072b052b271b071a051ba21a1b021707120721021ba92a672b571a5a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75
private theorem box30328_4_gram126_checked : box30328_4_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram124_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram126_run (by decide +kernel)

def box30328_4_gram124 : Tree 12 := .split 0 0x0 5 7 (-181870717206320) box30328_4_gram125 box30328_4_gram126
private theorem box30328_4_gram124_checked : box30328_4_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram122_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram124_run box30328_4_gram124_left_eq box30328_4_gram124_right_eq box30328_4_gram125_checked box30328_4_gram126_checked

def box30328_4_gram122 : Tree 12 := .split 13 0xa051ba2172b5a0b571a5b0a5a1b2b052b2a1a0516120a1b22150 0 7 (39373272796630) box30328_4_gram123 box30328_4_gram124
private theorem box30328_4_gram122_checked : box30328_4_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram116_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram122_run box30328_4_gram122_left_eq box30328_4_gram122_right_eq box30328_4_gram123_checked box30328_4_gram124_checked

def box30328_4_gram116 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (181091730033100) box30328_4_gram117 box30328_4_gram122
private theorem box30328_4_gram116_checked : box30328_4_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram115_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram116_run box30328_4_gram116_left_eq box30328_4_gram116_right_eq box30328_4_gram117_checked box30328_4_gram122_checked

private def box30328_4_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram115_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_4_gram127_run0 : Option (Grid 12) := box30328_4_gram127_run0Rows.map Grid.ofRows
private theorem box30328_4_gram127_run0_eq : (box30328_4_gram115_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_4_gram127_run0 := by decide +kernel

private theorem box30328_4_gram127_run : box30328_4_gram115_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_4_gram127_run0 :=
  box30328_4_gram127_run0_eq

private def box30328_4_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram127_run0 0 0 0 5 (181091730033100) false).map Grid.toRows)
private def box30328_4_gram127_left : Option (Grid 12) := box30328_4_gram127_leftRows.map Grid.ofRows
private theorem box30328_4_gram127_left_eq : splitChild? row30328Orientation.signs box30328_4_gram127_run0 0 0 0 5 (181091730033100) false = box30328_4_gram127_left := by decide +kernel

private def box30328_4_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram127_run0 0 0 0 5 (181091730033100) true).map Grid.toRows)
private def box30328_4_gram127_right : Option (Grid 12) := box30328_4_gram127_rightRows.map Grid.ofRows
private theorem box30328_4_gram127_right_eq : splitChild? row30328Orientation.signs box30328_4_gram127_run0 0 0 0 5 (181091730033100) true = box30328_4_gram127_right := by decide +kernel

private def box30328_4_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram127_left.bind (run row30328Orientation.signs 32 0x2170725071502150751050b772b570b571a5a172b052b271b07171b0217071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b27172a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_4_gram128_run0 : Option (Grid 12) := box30328_4_gram128_run0Rows.map Grid.ofRows
private theorem box30328_4_gram128_run0_eq : (box30328_4_gram127_left.bind (run row30328Orientation.signs 32 0x2170725071502150751050b772b570b571a5a172b052b271b07171b0217071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b27172a0a051712072b571a5a152b2512150)) = box30328_4_gram128_run0 := by decide +kernel

private def box30328_4_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram128_run0.bind (run row30328Orientation.signs 6 0x2170725071502150751050b7))).map Grid.toRows)
private def box30328_4_gram128_run32 : Option (Grid 12) := box30328_4_gram128_run32Rows.map Grid.ofRows
private theorem box30328_4_gram128_run32_eq : (box30328_4_gram128_run0.bind (run row30328Orientation.signs 6 0x2170725071502150751050b7)) = box30328_4_gram128_run32 := by decide +kernel

private theorem box30328_4_gram128_run : box30328_4_gram127_left.bind (run row30328Orientation.signs 38 0x2170725071502150751050b772b570b571a5a172b052b271b07171b0217071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b27172a0a051712072b571a5a152b2512150) = box30328_4_gram128_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x2170725071502150751050b772b570b571a5a172b052b271b07171b0217071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b27172a0a051712072b571a5a152b2512150 box30328_4_gram128_run0_eq (box30328_4_gram128_run32_eq)

def box30328_4_gram128 : Tree 12 := .close 38 0x2170725071502150751050b772b570b571a5a172b052b271b07171b0217071207210b0a772b571a5a172b052b271a0517120721072b571a5a172b27172a0a051712072b571a5a152b2512150
private theorem box30328_4_gram128_checked : box30328_4_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram127_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram128_run (by decide +kernel)

private def box30328_4_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram127_right.bind (run row30328Orientation.signs 9 0xa07272a0a051612072b571a5a152b2512150))).map Grid.toRows)
private def box30328_4_gram129_run0 : Option (Grid 12) := box30328_4_gram129_run0Rows.map Grid.ofRows
private theorem box30328_4_gram129_run0_eq : (box30328_4_gram127_right.bind (run row30328Orientation.signs 9 0xa07272a0a051612072b571a5a152b2512150)) = box30328_4_gram129_run0 := by decide +kernel

private theorem box30328_4_gram129_run : box30328_4_gram127_right.bind (run row30328Orientation.signs 9 0xa07272a0a051612072b571a5a152b2512150) = box30328_4_gram129_run0 :=
  box30328_4_gram129_run0_eq

private def box30328_4_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram129_run0 0 0 0 7 (39373272796630) false).map Grid.toRows)
private def box30328_4_gram129_left : Option (Grid 12) := box30328_4_gram129_leftRows.map Grid.ofRows
private theorem box30328_4_gram129_left_eq : splitChild? row30328Orientation.signs box30328_4_gram129_run0 0 0 0 7 (39373272796630) false = box30328_4_gram129_left := by decide +kernel

private def box30328_4_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram129_run0 0 0 0 7 (39373272796630) true).map Grid.toRows)
private def box30328_4_gram129_right : Option (Grid 12) := box30328_4_gram129_rightRows.map Grid.ofRows
private theorem box30328_4_gram129_right_eq : splitChild? row30328Orientation.signs box30328_4_gram129_run0 0 0 0 7 (39373272796630) true = box30328_4_gram129_right := by decide +kernel

private def box30328_4_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram129_left.bind (run row30328Orientation.signs 29 0xa07272b172a1a051a1b071b072a0ba70b170a0b7a2b571a5a172b052b271b071a051ba2121707120721072b571a5b0a5a172b27172a021707120))).map Grid.toRows)
private def box30328_4_gram130_run0 : Option (Grid 12) := box30328_4_gram130_run0Rows.map Grid.ofRows
private theorem box30328_4_gram130_run0_eq : (box30328_4_gram129_left.bind (run row30328Orientation.signs 29 0xa07272b172a1a051a1b071b072a0ba70b170a0b7a2b571a5a172b052b271b071a051ba2121707120721072b571a5b0a5a172b27172a021707120)) = box30328_4_gram130_run0 := by decide +kernel

private theorem box30328_4_gram130_run : box30328_4_gram129_left.bind (run row30328Orientation.signs 29 0xa07272b172a1a051a1b071b072a0ba70b170a0b7a2b571a5a172b052b271b071a051ba2121707120721072b571a5b0a5a172b27172a021707120) = box30328_4_gram130_run0 :=
  box30328_4_gram130_run0_eq

def box30328_4_gram130 : Tree 12 := .close 29 0xa07272b172a1a051a1b071b072a0ba70b170a0b7a2b571a5a172b052b271b071a051ba2121707120721072b571a5b0a5a172b27172a021707120
private theorem box30328_4_gram130_checked : box30328_4_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram129_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram130_run (by decide +kernel)

private theorem box30328_4_gram131_run : box30328_4_gram129_right.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram129_right :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram129_right

private def box30328_4_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram129_right 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram131_left : Option (Grid 12) := box30328_4_gram131_leftRows.map Grid.ofRows
private theorem box30328_4_gram131_left_eq : splitChild? row30328Orientation.signs box30328_4_gram129_right 0 0 5 7 (-136189205807270) false = box30328_4_gram131_left := by decide +kernel

private def box30328_4_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram129_right 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram131_right : Option (Grid 12) := box30328_4_gram131_rightRows.map Grid.ofRows
private theorem box30328_4_gram131_right_eq : splitChild? row30328Orientation.signs box30328_4_gram129_right 0 0 5 7 (-136189205807270) true = box30328_4_gram131_right := by decide +kernel

private def box30328_4_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram131_left.bind (run row30328Orientation.signs 32 0x6197917697a2617297617261762172a02170716061a992a6a2b572b5a672a17291726172a07260727152a2b1b271a051ba21a1b071b0b2a072a0a670217092a672b571a597a2a672a0726072b052b071a051a1b0b2a072a0712092a672b571a5a1b2a672a072b052b071a051a1b0b2a072a02170712072b571a5a1b2a072b052b2a1b0717251a0512170712072b571a5b0a5a1b2b2a1ba75))).map Grid.toRows)
private def box30328_4_gram132_run0 : Option (Grid 12) := box30328_4_gram132_run0Rows.map Grid.ofRows
private theorem box30328_4_gram132_run0_eq : (box30328_4_gram131_left.bind (run row30328Orientation.signs 32 0x6197917697a2617297617261762172a02170716061a992a6a2b572b5a672a17291726172a07260727152a2b1b271a051ba21a1b071b0b2a072a0a670217092a672b571a597a2a672a0726072b052b071a051a1b0b2a072a0712092a672b571a5a1b2a672a072b052b071a051a1b0b2a072a02170712072b571a5a1b2a072b052b2a1b0717251a0512170712072b571a5b0a5a1b2b2a1ba75)) = box30328_4_gram132_run0 := by decide +kernel

private def box30328_4_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram132_run0.bind (run row30328Orientation.signs 32 0x6197917697a2617297617261762172a02170716061a992a6a2b572b5a672a17291726172a07260727152a2b1b271a051ba21a1b071b0b2a072a0a670217092a672b571a597a2a672a0726072b052b071a051a1b0b2a072a0))).map Grid.toRows)
private def box30328_4_gram132_run32 : Option (Grid 12) := box30328_4_gram132_run32Rows.map Grid.ofRows
private theorem box30328_4_gram132_run32_eq : (box30328_4_gram132_run0.bind (run row30328Orientation.signs 32 0x6197917697a2617297617261762172a02170716061a992a6a2b572b5a672a17291726172a07260727152a2b1b271a051ba21a1b071b0b2a072a0a670217092a672b571a597a2a672a0726072b052b071a051a1b0b2a072a0)) = box30328_4_gram132_run32 := by decide +kernel

private def box30328_4_gram132_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram132_run32.bind (run row30328Orientation.signs 12 0x6197917697a2617297617261762172a02170716061a992a6))).map Grid.toRows)
private def box30328_4_gram132_run64 : Option (Grid 12) := box30328_4_gram132_run64Rows.map Grid.ofRows
private theorem box30328_4_gram132_run64_eq : (box30328_4_gram132_run32.bind (run row30328Orientation.signs 12 0x6197917697a2617297617261762172a02170716061a992a6)) = box30328_4_gram132_run64 := by decide +kernel

private theorem box30328_4_gram132_run : box30328_4_gram131_left.bind (run row30328Orientation.signs 76 0x6197917697a2617297617261762172a02170716061a992a6a2b572b5a672a17291726172a07260727152a2b1b271a051ba21a1b071b0b2a072a0a670217092a672b571a597a2a672a0726072b052b071a051a1b0b2a072a0712092a672b571a5a1b2a672a072b052b071a051a1b0b2a072a02170712072b571a5a1b2a072b052b2a1b0717251a0512170712072b571a5b0a5a1b2b2a1ba75) = box30328_4_gram132_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x6197917697a2617297617261762172a02170716061a992a6a2b572b5a672a17291726172a07260727152a2b1b271a051ba21a1b071b0b2a072a0a670217092a672b571a597a2a672a0726072b052b071a051a1b0b2a072a0712092a672b571a5a1b2a672a072b052b071a051a1b0b2a072a02170712072b571a5a1b2a072b052b2a1b0717251a0512170712072b571a5b0a5a1b2b2a1ba75 box30328_4_gram132_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x6197917697a2617297617261762172a02170716061a992a6a2b572b5a672a17291726172a07260727152a2b1b271a051ba21a1b071b0b2a072a0a670217092a672b571a597a2a672a0726072b052b071a051a1b0b2a072a0 box30328_4_gram132_run32_eq (box30328_4_gram132_run64_eq))

def box30328_4_gram132 : Tree 12 := .close 76 0x6197917697a2617297617261762172a02170716061a992a6a2b572b5a672a17291726172a07260727152a2b1b271a051ba21a1b071b0b2a072a0a670217092a672b571a597a2a672a0726072b052b071a051a1b0b2a072a0712092a672b571a5a1b2a672a072b052b071a051a1b0b2a072a02170712072b571a5a1b2a072b052b2a1b0717251a0512170712072b571a5b0a5a1b2b2a1ba75
private theorem box30328_4_gram132_checked : box30328_4_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram131_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram132_run (by decide +kernel)

private def box30328_4_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram131_right.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b072a0217092a6a2b572b5b052b271a051a1b071b072a071a5a672a072a152b052b071b251a05172a02170712072b571a5a152b251a051217072b571a5a152b2512170712072b571a5b0a5ba75))).map Grid.toRows)
private def box30328_4_gram133_run0 : Option (Grid 12) := box30328_4_gram133_run0Rows.map Grid.ofRows
private theorem box30328_4_gram133_run0_eq : (box30328_4_gram131_right.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b072a0217092a6a2b572b5b052b271a051a1b071b072a071a5a672a072a152b052b071b251a05172a02170712072b571a5a152b251a051217072b571a5a152b2512170712072b571a5b0a5ba75)) = box30328_4_gram133_run0 := by decide +kernel

private def box30328_4_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram133_run0.bind (run row30328Orientation.signs 12 0x61a9a672a1729172617271b072a0217092a6a2b572b5b052))).map Grid.toRows)
private def box30328_4_gram133_run32 : Option (Grid 12) := box30328_4_gram133_run32Rows.map Grid.ofRows
private theorem box30328_4_gram133_run32_eq : (box30328_4_gram133_run0.bind (run row30328Orientation.signs 12 0x61a9a672a1729172617271b072a0217092a6a2b572b5b052)) = box30328_4_gram133_run32 := by decide +kernel

private theorem box30328_4_gram133_run : box30328_4_gram131_right.bind (run row30328Orientation.signs 44 0x61a9a672a1729172617271b072a0217092a6a2b572b5b052b271a051a1b071b072a071a5a672a072a152b052b071b251a05172a02170712072b571a5a152b251a051217072b571a5a152b2512170712072b571a5b0a5ba75) = box30328_4_gram133_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x61a9a672a1729172617271b072a0217092a6a2b572b5b052b271a051a1b071b072a071a5a672a072a152b052b071b251a05172a02170712072b571a5a152b251a051217072b571a5a152b2512170712072b571a5b0a5ba75 box30328_4_gram133_run0_eq (box30328_4_gram133_run32_eq)

def box30328_4_gram133 : Tree 12 := .close 44 0x61a9a672a1729172617271b072a0217092a6a2b572b5b052b271a051a1b071b072a071a5a672a072a152b052b071b251a05172a02170712072b571a5a152b251a051217072b571a5a152b2512170712072b571a5b0a5ba75
private theorem box30328_4_gram133_checked : box30328_4_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram131_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram133_run (by decide +kernel)

def box30328_4_gram131 : Tree 12 := .split 0 0x0 5 7 (-136189205807270) box30328_4_gram132 box30328_4_gram133
private theorem box30328_4_gram131_checked : box30328_4_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram129_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram131_run box30328_4_gram131_left_eq box30328_4_gram131_right_eq box30328_4_gram132_checked box30328_4_gram133_checked

def box30328_4_gram129 : Tree 12 := .split 9 0xa07272a0a051612072b571a5a152b2512150 0 7 (39373272796630) box30328_4_gram130 box30328_4_gram131
private theorem box30328_4_gram129_checked : box30328_4_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram127_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram129_run box30328_4_gram129_left_eq box30328_4_gram129_right_eq box30328_4_gram130_checked box30328_4_gram131_checked

def box30328_4_gram127 : Tree 12 := .split 1 0xba75 0 5 (181091730033100) box30328_4_gram128 box30328_4_gram129
private theorem box30328_4_gram127_checked : box30328_4_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram115_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram127_run box30328_4_gram127_left_eq box30328_4_gram127_right_eq box30328_4_gram128_checked box30328_4_gram129_checked

def box30328_4_gram115 : Tree 12 := .split 0 0x0 5 7 (-159029961506795) box30328_4_gram116 box30328_4_gram127
theorem box30328_4_gram115_checked : box30328_4_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram114_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram115_run box30328_4_gram115_left_eq box30328_4_gram115_right_eq box30328_4_gram116_checked box30328_4_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
