module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_23_gram154_run : box30328_23_gram153_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram153_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram153_left

private def box30328_23_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram153_left 0 0 5 7 (-166691653488424) false).map Grid.toRows)
private def box30328_23_gram154_left : Option (Grid 12) := box30328_23_gram154_leftRows.map Grid.ofRows
private theorem box30328_23_gram154_left_eq : splitChild? row30328Orientation.signs box30328_23_gram153_left 0 0 5 7 (-166691653488424) false = box30328_23_gram154_left := by decide +kernel

private def box30328_23_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram153_left 0 0 5 7 (-166691653488424) true).map Grid.toRows)
private def box30328_23_gram154_right : Option (Grid 12) := box30328_23_gram154_rightRows.map Grid.ofRows
private theorem box30328_23_gram154_right_eq : splitChild? row30328Orientation.signs box30328_23_gram153_left 0 0 5 7 (-166691653488424) true = box30328_23_gram154_right := by decide +kernel

private def box30328_23_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram154_left.bind (run row30328Orientation.signs 9 0xa07272a071a5a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram155_run0 : Option (Grid 12) := box30328_23_gram155_run0Rows.map Grid.ofRows
private theorem box30328_23_gram155_run0_eq : (box30328_23_gram154_left.bind (run row30328Orientation.signs 9 0xa07272a071a5a072a05172b5a1b5b2a5ba75)) = box30328_23_gram155_run0 := by decide +kernel

private theorem box30328_23_gram155_run : box30328_23_gram154_left.bind (run row30328Orientation.signs 9 0xa07272a071a5a072a05172b5a1b5b2a5ba75) = box30328_23_gram155_run0 :=
  box30328_23_gram155_run0_eq

private def box30328_23_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram155_run0 0 0 0 5 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram155_left : Option (Grid 12) := box30328_23_gram155_leftRows.map Grid.ofRows
private theorem box30328_23_gram155_left_eq : splitChild? row30328Orientation.signs box30328_23_gram155_run0 0 0 0 5 (139903880076989) false = box30328_23_gram155_left := by decide +kernel

private def box30328_23_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram155_run0 0 0 0 5 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram155_right : Option (Grid 12) := box30328_23_gram155_rightRows.map Grid.ofRows
private theorem box30328_23_gram155_right_eq : splitChild? row30328Orientation.signs box30328_23_gram155_run0 0 0 0 5 (139903880076989) true = box30328_23_gram155_right := by decide +kernel

private def box30328_23_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram155_left.bind (run row30328Orientation.signs 32 0xa072b07172a0a27072b571a5b271a051a1b071b0ba70b0a5b052b271a05172a0ba70a120712072b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150))).map Grid.toRows)
private def box30328_23_gram156_run0 : Option (Grid 12) := box30328_23_gram156_run0Rows.map Grid.ofRows
private theorem box30328_23_gram156_run0_eq : (box30328_23_gram155_left.bind (run row30328Orientation.signs 32 0xa072b07172a0a27072b571a5b271a051a1b071b0ba70b0a5b052b271a05172a0ba70a120712072b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150)) = box30328_23_gram156_run0 := by decide +kernel

private def box30328_23_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram156_run0.bind (run row30328Orientation.signs 25 0xa072b07172a0a27072b571a5b271a051a1b071b0ba70b0a5b052b271a05172a0ba70a120712072b571a5b0a5a072b052b271))).map Grid.toRows)
private def box30328_23_gram156_run32 : Option (Grid 12) := box30328_23_gram156_run32Rows.map Grid.ofRows
private theorem box30328_23_gram156_run32_eq : (box30328_23_gram156_run0.bind (run row30328Orientation.signs 25 0xa072b07172a0a27072b571a5b271a051a1b071b0ba70b0a5b052b271a05172a0ba70a120712072b571a5b0a5a072b052b271)) = box30328_23_gram156_run32 := by decide +kernel

private theorem box30328_23_gram156_run : box30328_23_gram155_left.bind (run row30328Orientation.signs 57 0xa072b07172a0a27072b571a5b271a051a1b071b0ba70b0a5b052b271a05172a0ba70a120712072b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150) = box30328_23_gram156_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0xa072b07172a0a27072b571a5b271a051a1b071b0ba70b0a5b052b271a05172a0ba70a120712072b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150 box30328_23_gram156_run0_eq (box30328_23_gram156_run32_eq)

private def box30328_23_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram156_run32 0 0 0 7 (51220514646336) false).map Grid.toRows)
private def box30328_23_gram156_left : Option (Grid 12) := box30328_23_gram156_leftRows.map Grid.ofRows
private theorem box30328_23_gram156_left_eq : splitChild? row30328Orientation.signs box30328_23_gram156_run32 0 0 0 7 (51220514646336) false = box30328_23_gram156_left := by decide +kernel

private def box30328_23_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram156_run32 0 0 0 7 (51220514646336) true).map Grid.toRows)
private def box30328_23_gram156_right : Option (Grid 12) := box30328_23_gram156_rightRows.map Grid.ofRows
private theorem box30328_23_gram156_right_eq : splitChild? row30328Orientation.signs box30328_23_gram156_run32 0 0 0 7 (51220514646336) true = box30328_23_gram156_right := by decide +kernel

private def box30328_23_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram156_left.bind (run row30328Orientation.signs 9 0xa075a0727052507171b075a072a0a270b170))).map Grid.toRows)
private def box30328_23_gram157_run0 : Option (Grid 12) := box30328_23_gram157_run0Rows.map Grid.ofRows
private theorem box30328_23_gram157_run0_eq : (box30328_23_gram156_left.bind (run row30328Orientation.signs 9 0xa075a0727052507171b075a072a0a270b170)) = box30328_23_gram157_run0 := by decide +kernel

private theorem box30328_23_gram157_run : box30328_23_gram156_left.bind (run row30328Orientation.signs 9 0xa075a0727052507171b075a072a0a270b170) = box30328_23_gram157_run0 :=
  box30328_23_gram157_run0_eq

def box30328_23_gram157 : Tree 12 := .close 9 0xa075a0727052507171b075a072a0a270b170
private theorem box30328_23_gram157_checked : box30328_23_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram156_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram157_run (by decide +kernel)

private def box30328_23_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram156_right.bind (run row30328Orientation.signs 13 0x71a575a0a0726072b07172b571a571b075a0b3a072a0a370ba50))).map Grid.toRows)
private def box30328_23_gram158_run0 : Option (Grid 12) := box30328_23_gram158_run0Rows.map Grid.ofRows
private theorem box30328_23_gram158_run0_eq : (box30328_23_gram156_right.bind (run row30328Orientation.signs 13 0x71a575a0a0726072b07172b571a571b075a0b3a072a0a370ba50)) = box30328_23_gram158_run0 := by decide +kernel

private theorem box30328_23_gram158_run : box30328_23_gram156_right.bind (run row30328Orientation.signs 13 0x71a575a0a0726072b07172b571a571b075a0b3a072a0a370ba50) = box30328_23_gram158_run0 :=
  box30328_23_gram158_run0_eq

private def box30328_23_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram158_run0 0 0 5 7 (-190058478075203) false).map Grid.toRows)
private def box30328_23_gram158_left : Option (Grid 12) := box30328_23_gram158_leftRows.map Grid.ofRows
private theorem box30328_23_gram158_left_eq : splitChild? row30328Orientation.signs box30328_23_gram158_run0 0 0 5 7 (-190058478075203) false = box30328_23_gram158_left := by decide +kernel

private def box30328_23_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram158_run0 0 0 5 7 (-190058478075203) true).map Grid.toRows)
private def box30328_23_gram158_right : Option (Grid 12) := box30328_23_gram158_rightRows.map Grid.ofRows
private theorem box30328_23_gram158_right_eq : splitChild? row30328Orientation.signs box30328_23_gram158_run0 0 0 5 7 (-190058478075203) true = box30328_23_gram158_right := by decide +kernel

private def box30328_23_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram158_left.bind (run row30328Orientation.signs 32 0x918498729172873271b097a072a032a08730813082b680b69276907687658653a37263726072605276b065b097a0b2a0321090a2a07260726052b07172a0a270b1703170217053b731b792a672b571a5a672a6b065b071b0b170))).map Grid.toRows)
private def box30328_23_gram159_run0 : Option (Grid 12) := box30328_23_gram159_run0Rows.map Grid.ofRows
private theorem box30328_23_gram159_run0_eq : (box30328_23_gram158_left.bind (run row30328Orientation.signs 32 0x918498729172873271b097a072a032a08730813082b680b69276907687658653a37263726072605276b065b097a0b2a0321090a2a07260726052b07172a0a270b1703170217053b731b792a672b571a5a672a6b065b071b0b170)) = box30328_23_gram159_run0 := by decide +kernel

private def box30328_23_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram159_run0.bind (run row30328Orientation.signs 13 0x918498729172873271b097a072a032a08730813082b680b69276))).map Grid.toRows)
private def box30328_23_gram159_run32 : Option (Grid 12) := box30328_23_gram159_run32Rows.map Grid.ofRows
private theorem box30328_23_gram159_run32_eq : (box30328_23_gram159_run0.bind (run row30328Orientation.signs 13 0x918498729172873271b097a072a032a08730813082b680b69276)) = box30328_23_gram159_run32 := by decide +kernel

private theorem box30328_23_gram159_run : box30328_23_gram158_left.bind (run row30328Orientation.signs 45 0x918498729172873271b097a072a032a08730813082b680b69276907687658653a37263726072605276b065b097a0b2a0321090a2a07260726052b07172a0a270b1703170217053b731b792a672b571a5a672a6b065b071b0b170) = box30328_23_gram159_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x918498729172873271b097a072a032a08730813082b680b69276907687658653a37263726072605276b065b097a0b2a0321090a2a07260726052b07172a0a270b1703170217053b731b792a672b571a5a672a6b065b071b0b170 box30328_23_gram159_run0_eq (box30328_23_gram159_run32_eq)

def box30328_23_gram159 : Tree 12 := .close 45 0x918498729172873271b097a072a032a08730813082b680b69276907687658653a37263726072605276b065b097a0b2a0321090a2a07260726052b07172a0a270b1703170217053b731b792a672b571a5a672a6b065b071b0b170
private theorem box30328_23_gram159_checked : box30328_23_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram158_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram159_run (by decide +kernel)

private def box30328_23_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram158_right.bind (run row30328Orientation.signs 3 0x20a772b5a075))).map Grid.toRows)
private def box30328_23_gram160_run0 : Option (Grid 12) := box30328_23_gram160_run0Rows.map Grid.ofRows
private theorem box30328_23_gram160_run0_eq : (box30328_23_gram158_right.bind (run row30328Orientation.signs 3 0x20a772b5a075)) = box30328_23_gram160_run0 := by decide +kernel

private theorem box30328_23_gram160_run : box30328_23_gram158_right.bind (run row30328Orientation.signs 3 0x20a772b5a075) = box30328_23_gram160_run0 :=
  box30328_23_gram160_run0_eq

def box30328_23_gram160 : Tree 12 := .close 3 0x20a772b5a075
private theorem box30328_23_gram160_checked : box30328_23_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram158_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram160_run (by decide +kernel)

def box30328_23_gram158 : Tree 12 := .split 13 0x71a575a0a0726072b07172b571a571b075a0b3a072a0a370ba50 5 7 (-190058478075203) box30328_23_gram159 box30328_23_gram160
private theorem box30328_23_gram158_checked : box30328_23_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram156_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram158_run box30328_23_gram158_left_eq box30328_23_gram158_right_eq box30328_23_gram159_checked box30328_23_gram160_checked

def box30328_23_gram156 : Tree 12 := .split 57 0xa072b07172a0a27072b571a5b271a051a1b071b0ba70b0a5b052b271a05172a0ba70a120712072b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150 0 7 (51220514646336) box30328_23_gram157 box30328_23_gram158
private theorem box30328_23_gram156_checked : box30328_23_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram155_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram156_run box30328_23_gram156_left_eq box30328_23_gram156_right_eq box30328_23_gram157_checked box30328_23_gram158_checked

private def box30328_23_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram155_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150))).map Grid.toRows)
private def box30328_23_gram161_run0 : Option (Grid 12) := box30328_23_gram161_run0Rows.map Grid.ofRows
private theorem box30328_23_gram161_run0_eq : (box30328_23_gram155_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150)) = box30328_23_gram161_run0 := by decide +kernel

private theorem box30328_23_gram161_run : box30328_23_gram155_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150) = box30328_23_gram161_run0 :=
  box30328_23_gram161_run0_eq

private def box30328_23_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram161_run0 0 0 0 7 (48814234817367) false).map Grid.toRows)
private def box30328_23_gram161_left : Option (Grid 12) := box30328_23_gram161_leftRows.map Grid.ofRows
private theorem box30328_23_gram161_left_eq : splitChild? row30328Orientation.signs box30328_23_gram161_run0 0 0 0 7 (48814234817367) false = box30328_23_gram161_left := by decide +kernel

private def box30328_23_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram161_run0 0 0 0 7 (48814234817367) true).map Grid.toRows)
private def box30328_23_gram161_right : Option (Grid 12) := box30328_23_gram161_rightRows.map Grid.ofRows
private theorem box30328_23_gram161_right_eq : splitChild? row30328Orientation.signs box30328_23_gram161_run0 0 0 0 7 (48814234817367) true = box30328_23_gram161_right := by decide +kernel

private def box30328_23_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram161_left.bind (run row30328Orientation.signs 32 0x71969176617276b071b097a072a0a27021ba90a7907697a2b0a290a2a0726072b271b071a05176b0a1b071b072a0ba70a270b170217092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b27172a0ba707120))).map Grid.toRows)
private def box30328_23_gram162_run0 : Option (Grid 12) := box30328_23_gram162_run0Rows.map Grid.ofRows
private theorem box30328_23_gram162_run0_eq : (box30328_23_gram161_left.bind (run row30328Orientation.signs 32 0x71969176617276b071b097a072a0a27021ba90a7907697a2b0a290a2a0726072b271b071a05176b0a1b071b072a0ba70a270b170217092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b27172a0ba707120)) = box30328_23_gram162_run0 := by decide +kernel

private def box30328_23_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram162_run0.bind (run row30328Orientation.signs 19 0x71969176617276b071b097a072a0a27021ba90a7907697a2b0a290a2a0726072b271b071a051))).map Grid.toRows)
private def box30328_23_gram162_run32 : Option (Grid 12) := box30328_23_gram162_run32Rows.map Grid.ofRows
private theorem box30328_23_gram162_run32_eq : (box30328_23_gram162_run0.bind (run row30328Orientation.signs 19 0x71969176617276b071b097a072a0a27021ba90a7907697a2b0a290a2a0726072b271b071a051)) = box30328_23_gram162_run32 := by decide +kernel

private theorem box30328_23_gram162_run : box30328_23_gram161_left.bind (run row30328Orientation.signs 51 0x71969176617276b071b097a072a0a27021ba90a7907697a2b0a290a2a0726072b271b071a05176b0a1b071b072a0ba70a270b170217092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b27172a0ba707120) = box30328_23_gram162_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x71969176617276b071b097a072a0a27021ba90a7907697a2b0a290a2a0726072b271b071a05176b0a1b071b072a0ba70a270b170217092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b27172a0ba707120 box30328_23_gram162_run0_eq (box30328_23_gram162_run32_eq)

def box30328_23_gram162 : Tree 12 := .close 51 0x71969176617276b071b097a072a0a27021ba90a7907697a2b0a290a2a0726072b271b071a05176b0a1b071b072a0ba70a270b170217092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b27172a0ba707120
private theorem box30328_23_gram162_checked : box30328_23_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram161_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram162_run (by decide +kernel)

private theorem box30328_23_gram163_run : box30328_23_gram161_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram161_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram161_right

private def box30328_23_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram161_right 0 0 5 7 (-187456383755066) false).map Grid.toRows)
private def box30328_23_gram163_left : Option (Grid 12) := box30328_23_gram163_leftRows.map Grid.ofRows
private theorem box30328_23_gram163_left_eq : splitChild? row30328Orientation.signs box30328_23_gram161_right 0 0 5 7 (-187456383755066) false = box30328_23_gram163_left := by decide +kernel

private def box30328_23_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram161_right 0 0 5 7 (-187456383755066) true).map Grid.toRows)
private def box30328_23_gram163_right : Option (Grid 12) := box30328_23_gram163_rightRows.map Grid.ofRows
private theorem box30328_23_gram163_right_eq : splitChild? row30328Orientation.signs box30328_23_gram161_right 0 0 5 7 (-187456383755066) true = box30328_23_gram163_right := by decide +kernel

private def box30328_23_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram163_left.bind (run row30328Orientation.signs 32 0xb052b071a051a1b071b0b2a0a37065a2a672a0726072b052b271b07172a0a67072b571a5a172a0726072a051a1b071b0b2a072a071a5b0a5b052a05172b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram164_run0 : Option (Grid 12) := box30328_23_gram164_run0Rows.map Grid.ofRows
private theorem box30328_23_gram164_run0_eq : (box30328_23_gram163_left.bind (run row30328Orientation.signs 32 0xb052b071a051a1b071b0b2a0a37065a2a672a0726072b052b271b07172a0a67072b571a5a172a0726072a051a1b071b0b2a072a071a5b0a5b052a05172b5a1b5a0b5b2a5ba75)) = box30328_23_gram164_run0 := by decide +kernel

private def box30328_23_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram164_run0.bind (run row30328Orientation.signs 3 0xb052b071a051))).map Grid.toRows)
private def box30328_23_gram164_run32 : Option (Grid 12) := box30328_23_gram164_run32Rows.map Grid.ofRows
private theorem box30328_23_gram164_run32_eq : (box30328_23_gram164_run0.bind (run row30328Orientation.signs 3 0xb052b071a051)) = box30328_23_gram164_run32 := by decide +kernel

private theorem box30328_23_gram164_run : box30328_23_gram163_left.bind (run row30328Orientation.signs 35 0xb052b071a051a1b071b0b2a0a37065a2a672a0726072b052b271b07172a0a67072b571a5a172a0726072a051a1b071b0b2a072a071a5b0a5b052a05172b5a1b5a0b5b2a5ba75) = box30328_23_gram164_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0xb052b071a051a1b071b0b2a0a37065a2a672a0726072b052b271b07172a0a67072b571a5a172a0726072a051a1b071b0b2a072a071a5b0a5b052a05172b5a1b5a0b5b2a5ba75 box30328_23_gram164_run0_eq (box30328_23_gram164_run32_eq)

private def box30328_23_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram164_run32 0 0 0 5 (151290085734442) false).map Grid.toRows)
private def box30328_23_gram164_left : Option (Grid 12) := box30328_23_gram164_leftRows.map Grid.ofRows
private theorem box30328_23_gram164_left_eq : splitChild? row30328Orientation.signs box30328_23_gram164_run32 0 0 0 5 (151290085734442) false = box30328_23_gram164_left := by decide +kernel

private def box30328_23_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram164_run32 0 0 0 5 (151290085734442) true).map Grid.toRows)
private def box30328_23_gram164_right : Option (Grid 12) := box30328_23_gram164_rightRows.map Grid.ofRows
private theorem box30328_23_gram164_right_eq : splitChild? row30328Orientation.signs box30328_23_gram164_run32 0 0 0 5 (151290085734442) true = box30328_23_gram164_right := by decide +kernel

private def box30328_23_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram164_left.bind (run row30328Orientation.signs 32 0x9083907397a293a2938298728052984287329841934197a032a0813082b680b64296927691769076819486538253a372637291726172423176b065b097a032a0531064a961a963b843b853b731b782b690b69276865390a2a672a372637291726072605286b1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a0b3703170b310531053b731b792a6a0b5b0a590a2a3726172a07260726052a6b076b065b071b0b3a072a032a0ba70a270b170ba50421092a6a372b052a051a6b072a032a0ba70a2702150))).map Grid.toRows)
private def box30328_23_gram165_run0 : Option (Grid 12) := box30328_23_gram165_run0Rows.map Grid.ofRows
private theorem box30328_23_gram165_run0_eq : (box30328_23_gram164_left.bind (run row30328Orientation.signs 32 0x9083907397a293a2938298728052984287329841934197a032a0813082b680b64296927691769076819486538253a372637291726172423176b065b097a032a0531064a961a963b843b853b731b782b690b69276865390a2a672a372637291726072605286b1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a0b3703170b310531053b731b792a6a0b5b0a590a2a3726172a07260726052a6b076b065b071b0b3a072a032a0ba70a270b170ba50421092a6a372b052a051a6b072a032a0ba70a2702150)) = box30328_23_gram165_run0 := by decide +kernel

private def box30328_23_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram165_run0.bind (run row30328Orientation.signs 32 0x9083907397a293a2938298728052984287329841934197a032a0813082b680b64296927691769076819486538253a372637291726172423176b065b097a032a0531064a961a963b843b853b731b782b690b69276865390a2a672a372637291726072605286b1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a0b3703170b310531053b7))).map Grid.toRows)
private def box30328_23_gram165_run32 : Option (Grid 12) := box30328_23_gram165_run32Rows.map Grid.ofRows
private theorem box30328_23_gram165_run32_eq : (box30328_23_gram165_run0.bind (run row30328Orientation.signs 32 0x9083907397a293a2938298728052984287329841934197a032a0813082b680b64296927691769076819486538253a372637291726172423176b065b097a032a0531064a961a963b843b853b731b782b690b69276865390a2a672a372637291726072605286b1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a0b3703170b310531053b7)) = box30328_23_gram165_run32 := by decide +kernel

private def box30328_23_gram165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram165_run32.bind (run row30328Orientation.signs 32 0x9083907397a293a2938298728052984287329841934197a032a0813082b680b64296927691769076819486538253a372637291726172423176b065b097a032a0531064a961a9))).map Grid.toRows)
private def box30328_23_gram165_run64 : Option (Grid 12) := box30328_23_gram165_run64Rows.map Grid.ofRows
private theorem box30328_23_gram165_run64_eq : (box30328_23_gram165_run32.bind (run row30328Orientation.signs 32 0x9083907397a293a2938298728052984287329841934197a032a0813082b680b64296927691769076819486538253a372637291726172423176b065b097a032a0531064a961a9)) = box30328_23_gram165_run64 := by decide +kernel

private def box30328_23_gram165_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram165_run64.bind (run row30328Orientation.signs 3 0x9083907397a2))).map Grid.toRows)
private def box30328_23_gram165_run96 : Option (Grid 12) := box30328_23_gram165_run96Rows.map Grid.ofRows
private theorem box30328_23_gram165_run96_eq : (box30328_23_gram165_run64.bind (run row30328Orientation.signs 3 0x9083907397a2)) = box30328_23_gram165_run96 := by decide +kernel

private theorem box30328_23_gram165_run : box30328_23_gram164_left.bind (run row30328Orientation.signs 99 0x9083907397a293a2938298728052984287329841934197a032a0813082b680b64296927691769076819486538253a372637291726172423176b065b097a032a0531064a961a963b843b853b731b782b690b69276865390a2a672a372637291726072605286b1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a0b3703170b310531053b731b792a6a0b5b0a590a2a3726172a07260726052a6b076b065b071b0b3a072a032a0ba70a270b170ba50421092a6a372b052a051a6b072a032a0ba70a2702150) = box30328_23_gram165_run96 :=
  run_from_eq row30328Orientation.signs 32 67 0x9083907397a293a2938298728052984287329841934197a032a0813082b680b64296927691769076819486538253a372637291726172423176b065b097a032a0531064a961a963b843b853b731b782b690b69276865390a2a672a372637291726072605286b1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a0b3703170b310531053b731b792a6a0b5b0a590a2a3726172a07260726052a6b076b065b071b0b3a072a032a0ba70a270b170ba50421092a6a372b052a051a6b072a032a0ba70a2702150 box30328_23_gram165_run0_eq (run_from_eq row30328Orientation.signs 32 35 0x9083907397a293a2938298728052984287329841934197a032a0813082b680b64296927691769076819486538253a372637291726172423176b065b097a032a0531064a961a963b843b853b731b782b690b69276865390a2a672a372637291726072605286b1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a0b3703170b310531053b7 box30328_23_gram165_run32_eq (run_from_eq row30328Orientation.signs 32 3 0x9083907397a293a2938298728052984287329841934197a032a0813082b680b64296927691769076819486538253a372637291726172423176b065b097a032a0531064a961a9 box30328_23_gram165_run64_eq (box30328_23_gram165_run96_eq)))

def box30328_23_gram165 : Tree 12 := .close 99 0x9083907397a293a2938298728052984287329841934197a032a0813082b680b64296927691769076819486538253a372637291726172423176b065b097a032a0531064a961a963b843b853b731b782b690b69276865390a2a672a372637291726072605286b1a451a6b076b065b0a1b071b0b9a097a0b2a072a032a0b3703170b310531053b731b792a6a0b5b0a590a2a3726172a07260726052a6b076b065b071b0b3a072a032a0ba70a270b170ba50421092a6a372b052a051a6b072a032a0ba70a2702150
private theorem box30328_23_gram165_checked : box30328_23_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram164_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram165_run (by decide +kernel)

private def box30328_23_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram164_right.bind (run row30328Orientation.signs 32 0x53b731b7b31031b792a6b0a5b052a05176b0a1b071b0b2a0ba70a270b1703170b31031b7a0b5b0a590a2a67261726072b052a05176b0a1b071b0b2a072a0ba70a270b1703170ba50b31031b792a6a0b5b0a563726072b052a051a6b076b0a1b071b0b2a072a0ba70a270b1703170b31031b7a0b5b0a56072b052a05176b0a1b0a0b5b0a571b0b3a0b2a0ba70a270b1703170ba50a0b5b0a5a372b052a051a1b071b0b2a072a032a0ba70a270b170a0b5b0a5a372b052b271a051a1b071b072a032a0ba70a270b170ba502150))).map Grid.toRows)
private def box30328_23_gram166_run0 : Option (Grid 12) := box30328_23_gram166_run0Rows.map Grid.ofRows
private theorem box30328_23_gram166_run0_eq : (box30328_23_gram164_right.bind (run row30328Orientation.signs 32 0x53b731b7b31031b792a6b0a5b052a05176b0a1b071b0b2a0ba70a270b1703170b31031b7a0b5b0a590a2a67261726072b052a05176b0a1b071b0b2a072a0ba70a270b1703170ba50b31031b792a6a0b5b0a563726072b052a051a6b076b0a1b071b0b2a072a0ba70a270b1703170b31031b7a0b5b0a56072b052a05176b0a1b0a0b5b0a571b0b3a0b2a0ba70a270b1703170ba50a0b5b0a5a372b052a051a1b071b0b2a072a032a0ba70a270b170a0b5b0a5a372b052b271a051a1b071b072a032a0ba70a270b170ba502150)) = box30328_23_gram166_run0 := by decide +kernel

private def box30328_23_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram166_run0.bind (run row30328Orientation.signs 32 0x53b731b7b31031b792a6b0a5b052a05176b0a1b071b0b2a0ba70a270b1703170b31031b7a0b5b0a590a2a67261726072b052a05176b0a1b071b0b2a072a0ba70a270b1703170ba50b31031b792a6a0b5b0a563726072b052a051a6b076b0a1b071b0b2a072a0ba70a270b1703170b31031b7a0b5b0a56072b052a05176b0a1b0a0b5b0a571b0b3a0b2a0ba70))).map Grid.toRows)
private def box30328_23_gram166_run32 : Option (Grid 12) := box30328_23_gram166_run32Rows.map Grid.ofRows
private theorem box30328_23_gram166_run32_eq : (box30328_23_gram166_run0.bind (run row30328Orientation.signs 32 0x53b731b7b31031b792a6b0a5b052a05176b0a1b071b0b2a0ba70a270b1703170b31031b7a0b5b0a590a2a67261726072b052a05176b0a1b071b0b2a072a0ba70a270b1703170ba50b31031b792a6a0b5b0a563726072b052a051a6b076b0a1b071b0b2a072a0ba70a270b1703170b31031b7a0b5b0a56072b052a05176b0a1b0a0b5b0a571b0b3a0b2a0ba70)) = box30328_23_gram166_run32 := by decide +kernel

private def box30328_23_gram166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram166_run32.bind (run row30328Orientation.signs 32 0x53b731b7b31031b792a6b0a5b052a05176b0a1b071b0b2a0ba70a270b1703170b31031b7a0b5b0a590a2a67261726072b052a05176b0a1b071b0b2a072a0ba70a270b1703170ba50b31031b7))).map Grid.toRows)
private def box30328_23_gram166_run64 : Option (Grid 12) := box30328_23_gram166_run64Rows.map Grid.ofRows
private theorem box30328_23_gram166_run64_eq : (box30328_23_gram166_run32.bind (run row30328Orientation.signs 32 0x53b731b7b31031b792a6b0a5b052a05176b0a1b071b0b2a0ba70a270b1703170b31031b7a0b5b0a590a2a67261726072b052a05176b0a1b071b0b2a072a0ba70a270b1703170ba50b31031b7)) = box30328_23_gram166_run64 := by decide +kernel

private def box30328_23_gram166_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram166_run64.bind (run row30328Orientation.signs 6 0x53b731b7b31031b792a6b0a5))).map Grid.toRows)
private def box30328_23_gram166_run96 : Option (Grid 12) := box30328_23_gram166_run96Rows.map Grid.ofRows
private theorem box30328_23_gram166_run96_eq : (box30328_23_gram166_run64.bind (run row30328Orientation.signs 6 0x53b731b7b31031b792a6b0a5)) = box30328_23_gram166_run96 := by decide +kernel

private theorem box30328_23_gram166_run : box30328_23_gram164_right.bind (run row30328Orientation.signs 102 0x53b731b7b31031b792a6b0a5b052a05176b0a1b071b0b2a0ba70a270b1703170b31031b7a0b5b0a590a2a67261726072b052a05176b0a1b071b0b2a072a0ba70a270b1703170ba50b31031b792a6a0b5b0a563726072b052a051a6b076b0a1b071b0b2a072a0ba70a270b1703170b31031b7a0b5b0a56072b052a05176b0a1b0a0b5b0a571b0b3a0b2a0ba70a270b1703170ba50a0b5b0a5a372b052a051a1b071b0b2a072a032a0ba70a270b170a0b5b0a5a372b052b271a051a1b071b072a032a0ba70a270b170ba502150) = box30328_23_gram166_run96 :=
  run_from_eq row30328Orientation.signs 32 70 0x53b731b7b31031b792a6b0a5b052a05176b0a1b071b0b2a0ba70a270b1703170b31031b7a0b5b0a590a2a67261726072b052a05176b0a1b071b0b2a072a0ba70a270b1703170ba50b31031b792a6a0b5b0a563726072b052a051a6b076b0a1b071b0b2a072a0ba70a270b1703170b31031b7a0b5b0a56072b052a05176b0a1b0a0b5b0a571b0b3a0b2a0ba70a270b1703170ba50a0b5b0a5a372b052a051a1b071b0b2a072a032a0ba70a270b170a0b5b0a5a372b052b271a051a1b071b072a032a0ba70a270b170ba502150 box30328_23_gram166_run0_eq (run_from_eq row30328Orientation.signs 32 38 0x53b731b7b31031b792a6b0a5b052a05176b0a1b071b0b2a0ba70a270b1703170b31031b7a0b5b0a590a2a67261726072b052a05176b0a1b071b0b2a072a0ba70a270b1703170ba50b31031b792a6a0b5b0a563726072b052a051a6b076b0a1b071b0b2a072a0ba70a270b1703170b31031b7a0b5b0a56072b052a05176b0a1b0a0b5b0a571b0b3a0b2a0ba70 box30328_23_gram166_run32_eq (run_from_eq row30328Orientation.signs 32 6 0x53b731b7b31031b792a6b0a5b052a05176b0a1b071b0b2a0ba70a270b1703170b31031b7a0b5b0a590a2a67261726072b052a05176b0a1b071b0b2a072a0ba70a270b1703170ba50b31031b7 box30328_23_gram166_run64_eq (box30328_23_gram166_run96_eq)))

private def box30328_23_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram166_run96 0 0 0 7 (60200440474820) false).map Grid.toRows)
private def box30328_23_gram166_left : Option (Grid 12) := box30328_23_gram166_leftRows.map Grid.ofRows
private theorem box30328_23_gram166_left_eq : splitChild? row30328Orientation.signs box30328_23_gram166_run96 0 0 0 7 (60200440474820) false = box30328_23_gram166_left := by decide +kernel

private def box30328_23_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram166_run96 0 0 0 7 (60200440474820) true).map Grid.toRows)
private def box30328_23_gram166_right : Option (Grid 12) := box30328_23_gram166_rightRows.map Grid.ofRows
private theorem box30328_23_gram166_right_eq : splitChild? row30328Orientation.signs box30328_23_gram166_run96 0 0 0 7 (60200440474820) true = box30328_23_gram166_right := by decide +kernel

private def box30328_23_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram166_left.bind (run row30328Orientation.signs 32 0x94329271436193416341423171b097a093a032a0a370317043104210321021ba64a942a961a940a963b843b831b790a790a6927691769076a0b5865397a2a6726572a172917261726072b052b271b071a451a051a6b076b065b0a1b071b097a072a0ba70b3706370a270b17031705310))).map Grid.toRows)
private def box30328_23_gram167_run0 : Option (Grid 12) := box30328_23_gram167_run0Rows.map Grid.ofRows
private theorem box30328_23_gram167_run0_eq : (box30328_23_gram166_left.bind (run row30328Orientation.signs 32 0x94329271436193416341423171b097a093a032a0a370317043104210321021ba64a942a961a940a963b843b831b790a790a6927691769076a0b5865397a2a6726572a172917261726072b052b271b071a451a051a6b076b065b0a1b071b097a072a0ba70b3706370a270b17031705310)) = box30328_23_gram167_run0 := by decide +kernel

private def box30328_23_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram167_run0.bind (run row30328Orientation.signs 24 0x94329271436193416341423171b097a093a032a0a370317043104210321021ba64a942a961a940a963b843b831b790a7))).map Grid.toRows)
private def box30328_23_gram167_run32 : Option (Grid 12) := box30328_23_gram167_run32Rows.map Grid.ofRows
private theorem box30328_23_gram167_run32_eq : (box30328_23_gram167_run0.bind (run row30328Orientation.signs 24 0x94329271436193416341423171b097a093a032a0a370317043104210321021ba64a942a961a940a963b843b831b790a7)) = box30328_23_gram167_run32 := by decide +kernel

private theorem box30328_23_gram167_run : box30328_23_gram166_left.bind (run row30328Orientation.signs 56 0x94329271436193416341423171b097a093a032a0a370317043104210321021ba64a942a961a940a963b843b831b790a790a6927691769076a0b5865397a2a6726572a172917261726072b052b271b071a451a051a6b076b065b0a1b071b097a072a0ba70b3706370a270b17031705310) = box30328_23_gram167_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x94329271436193416341423171b097a093a032a0a370317043104210321021ba64a942a961a940a963b843b831b790a790a6927691769076a0b5865397a2a6726572a172917261726072b052b271b071a451a051a6b076b065b0a1b071b097a072a0ba70b3706370a270b17031705310 box30328_23_gram167_run0_eq (box30328_23_gram167_run32_eq)

def box30328_23_gram167 : Tree 12 := .close 56 0x94329271436193416341423171b097a093a032a0a370317043104210321021ba64a942a961a940a963b843b831b790a790a6927691769076a0b5865397a2a6726572a172917261726072b052b271b071a451a051a6b076b065b0a1b071b097a072a0ba70b3706370a270b17031705310
private theorem box30328_23_gram167_checked : box30328_23_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram166_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram167_run (by decide +kernel)

private def box30328_23_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram166_right.bind (run row30328Orientation.signs 32 0x61a991849872917261728732813297a072a0813082b692a68753865382538052653263705310321063b853b782b6865390a286b1a6b076b065b0b370637031705310))).map Grid.toRows)
private def box30328_23_gram168_run0 : Option (Grid 12) := box30328_23_gram168_run0Rows.map Grid.ofRows
private theorem box30328_23_gram168_run0_eq : (box30328_23_gram166_right.bind (run row30328Orientation.signs 32 0x61a991849872917261728732813297a072a0813082b692a68753865382538052653263705310321063b853b782b6865390a286b1a6b076b065b0b370637031705310)) = box30328_23_gram168_run0 := by decide +kernel

private def box30328_23_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram168_run0.bind (run row30328Orientation.signs 1 0x61a9))).map Grid.toRows)
private def box30328_23_gram168_run32 : Option (Grid 12) := box30328_23_gram168_run32Rows.map Grid.ofRows
private theorem box30328_23_gram168_run32_eq : (box30328_23_gram168_run0.bind (run row30328Orientation.signs 1 0x61a9)) = box30328_23_gram168_run32 := by decide +kernel

private theorem box30328_23_gram168_run : box30328_23_gram166_right.bind (run row30328Orientation.signs 33 0x61a991849872917261728732813297a072a0813082b692a68753865382538052653263705310321063b853b782b6865390a286b1a6b076b065b0b370637031705310) = box30328_23_gram168_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x61a991849872917261728732813297a072a0813082b692a68753865382538052653263705310321063b853b782b6865390a286b1a6b076b065b0b370637031705310 box30328_23_gram168_run0_eq (box30328_23_gram168_run32_eq)

def box30328_23_gram168 : Tree 12 := .close 33 0x61a991849872917261728732813297a072a0813082b692a68753865382538052653263705310321063b853b782b6865390a286b1a6b076b065b0b370637031705310
private theorem box30328_23_gram168_checked : box30328_23_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram166_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram168_run (by decide +kernel)

def box30328_23_gram166 : Tree 12 := .split 102 0x53b731b7b31031b792a6b0a5b052a05176b0a1b071b0b2a0ba70a270b1703170b31031b7a0b5b0a590a2a67261726072b052a05176b0a1b071b0b2a072a0ba70a270b1703170ba50b31031b792a6a0b5b0a563726072b052a051a6b076b0a1b071b0b2a072a0ba70a270b1703170b31031b7a0b5b0a56072b052a05176b0a1b0a0b5b0a571b0b3a0b2a0ba70a270b1703170ba50a0b5b0a5a372b052a051a1b071b0b2a072a032a0ba70a270b170a0b5b0a5a372b052b271a051a1b071b072a032a0ba70a270b170ba502150 0 7 (60200440474820) box30328_23_gram167 box30328_23_gram168
private theorem box30328_23_gram166_checked : box30328_23_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram164_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram166_run box30328_23_gram166_left_eq box30328_23_gram166_right_eq box30328_23_gram167_checked box30328_23_gram168_checked

def box30328_23_gram164 : Tree 12 := .split 35 0xb052b071a051a1b071b0b2a0a37065a2a672a0726072b052b271b07172a0a67072b571a5a172a0726072a051a1b071b0b2a072a071a5b0a5b052a05172b5a1b5a0b5b2a5ba75 0 5 (151290085734442) box30328_23_gram165 box30328_23_gram166
private theorem box30328_23_gram164_checked : box30328_23_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram163_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram164_run box30328_23_gram164_left_eq box30328_23_gram164_right_eq box30328_23_gram165_checked box30328_23_gram166_checked

private def box30328_23_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram163_right.bind (run row30328Orientation.signs 32 0x631061a963b831b78653a672657263725372917261726072a6b076b0a1b071b097a072a032a0ba70b170b310531031b7b3a290a2a372a0726072b05270b1b071a05176b0a1b071b0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a0b170b0a792a672b571a5a672a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_23_gram169_run0 : Option (Grid 12) := box30328_23_gram169_run0Rows.map Grid.ofRows
private theorem box30328_23_gram169_run0_eq : (box30328_23_gram163_right.bind (run row30328Orientation.signs 32 0x631061a963b831b78653a672657263725372917261726072a6b076b0a1b071b097a072a032a0ba70b170b310531031b7b3a290a2a372a0726072b05270b1b071a05176b0a1b071b0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a0b170b0a792a672b571a5a672a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_23_gram169_run0 := by decide +kernel

private def box30328_23_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram169_run0.bind (run row30328Orientation.signs 32 0x631061a963b831b78653a672657263725372917261726072a6b076b0a1b071b097a072a032a0ba70b170b310531031b7b3a290a2a372a0726072b05270b1b071a05176b0a1b071b0b2a072a032a0ba70a370))).map Grid.toRows)
private def box30328_23_gram169_run32 : Option (Grid 12) := box30328_23_gram169_run32Rows.map Grid.ofRows
private theorem box30328_23_gram169_run32_eq : (box30328_23_gram169_run0.bind (run row30328Orientation.signs 32 0x631061a963b831b78653a672657263725372917261726072a6b076b0a1b071b097a072a032a0ba70b170b310531031b7b3a290a2a372a0726072b05270b1b071a05176b0a1b071b0b2a072a032a0ba70a370)) = box30328_23_gram169_run32 := by decide +kernel

private def box30328_23_gram169_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram169_run32.bind (run row30328Orientation.signs 9 0x631061a963b831b78653a672657263725372))).map Grid.toRows)
private def box30328_23_gram169_run64 : Option (Grid 12) := box30328_23_gram169_run64Rows.map Grid.ofRows
private theorem box30328_23_gram169_run64_eq : (box30328_23_gram169_run32.bind (run row30328Orientation.signs 9 0x631061a963b831b78653a672657263725372)) = box30328_23_gram169_run64 := by decide +kernel

private theorem box30328_23_gram169_run : box30328_23_gram163_right.bind (run row30328Orientation.signs 73 0x631061a963b831b78653a672657263725372917261726072a6b076b0a1b071b097a072a032a0ba70b170b310531031b7b3a290a2a372a0726072b05270b1b071a05176b0a1b071b0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a0b170b0a792a672b571a5a672a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_23_gram169_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x631061a963b831b78653a672657263725372917261726072a6b076b0a1b071b097a072a032a0ba70b170b310531031b7b3a290a2a372a0726072b05270b1b071a05176b0a1b071b0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a0b170b0a792a672b571a5a672a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_23_gram169_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x631061a963b831b78653a672657263725372917261726072a6b076b0a1b071b097a072a032a0ba70b170b310531031b7b3a290a2a372a0726072b05270b1b071a05176b0a1b071b0b2a072a032a0ba70a370 box30328_23_gram169_run32_eq (box30328_23_gram169_run64_eq))

def box30328_23_gram169 : Tree 12 := .close 73 0x631061a963b831b78653a672657263725372917261726072a6b076b0a1b071b097a072a032a0ba70b170b310531031b7b3a290a2a372a0726072b05270b1b071a05176b0a1b071b0b2a072a032a0ba70a370a270b17072b571a5a0726072b052b271b071a051a1b071b072a0b170b0a792a672b571a5a672a172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_23_gram169_checked : box30328_23_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram163_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram169_run (by decide +kernel)

def box30328_23_gram163 : Tree 12 := .split 0 0x0 5 7 (-187456383755066) box30328_23_gram164 box30328_23_gram169
private theorem box30328_23_gram163_checked : box30328_23_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram161_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram163_run box30328_23_gram163_left_eq box30328_23_gram163_right_eq box30328_23_gram164_checked box30328_23_gram169_checked

def box30328_23_gram161 : Tree 12 := .split 4 0xa0b5b052a0512150 0 7 (48814234817367) box30328_23_gram162 box30328_23_gram163
private theorem box30328_23_gram161_checked : box30328_23_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram155_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram161_run box30328_23_gram161_left_eq box30328_23_gram161_right_eq box30328_23_gram162_checked box30328_23_gram163_checked

def box30328_23_gram155 : Tree 12 := .split 9 0xa07272a071a5a072a05172b5a1b5b2a5ba75 0 5 (139903880076989) box30328_23_gram156 box30328_23_gram161
private theorem box30328_23_gram155_checked : box30328_23_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram154_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram155_run box30328_23_gram155_left_eq box30328_23_gram155_right_eq box30328_23_gram156_checked box30328_23_gram161_checked

private def box30328_23_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram154_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram170_run0 : Option (Grid 12) := box30328_23_gram170_run0Rows.map Grid.ofRows
private theorem box30328_23_gram170_run0_eq : (box30328_23_gram154_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_23_gram170_run0 := by decide +kernel

private theorem box30328_23_gram170_run : box30328_23_gram154_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_23_gram170_run0 :=
  box30328_23_gram170_run0_eq

private def box30328_23_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram170_run0 0 0 0 5 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram170_left : Option (Grid 12) := box30328_23_gram170_leftRows.map Grid.ofRows
private theorem box30328_23_gram170_left_eq : splitChild? row30328Orientation.signs box30328_23_gram170_run0 0 0 0 5 (139903880076989) false = box30328_23_gram170_left := by decide +kernel

private def box30328_23_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram170_run0 0 0 0 5 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram170_right : Option (Grid 12) := box30328_23_gram170_rightRows.map Grid.ofRows
private theorem box30328_23_gram170_right_eq : splitChild? row30328Orientation.signs box30328_23_gram170_run0 0 0 0 5 (139903880076989) true = box30328_23_gram170_right := by decide +kernel

private def box30328_23_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram170_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150))).map Grid.toRows)
private def box30328_23_gram171_run0 : Option (Grid 12) := box30328_23_gram171_run0Rows.map Grid.ofRows
private theorem box30328_23_gram171_run0_eq : (box30328_23_gram170_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150)) = box30328_23_gram171_run0 := by decide +kernel

private theorem box30328_23_gram171_run : box30328_23_gram170_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150) = box30328_23_gram171_run0 :=
  box30328_23_gram171_run0_eq

private def box30328_23_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram171_run0 0 0 0 7 (48814234817367) false).map Grid.toRows)
private def box30328_23_gram171_left : Option (Grid 12) := box30328_23_gram171_leftRows.map Grid.ofRows
private theorem box30328_23_gram171_left_eq : splitChild? row30328Orientation.signs box30328_23_gram171_run0 0 0 0 7 (48814234817367) false = box30328_23_gram171_left := by decide +kernel

private def box30328_23_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram171_run0 0 0 0 7 (48814234817367) true).map Grid.toRows)
private def box30328_23_gram171_right : Option (Grid 12) := box30328_23_gram171_rightRows.map Grid.ofRows
private theorem box30328_23_gram171_right_eq : splitChild? row30328Orientation.signs box30328_23_gram171_run0 0 0 0 7 (48814234817367) true = box30328_23_gram171_right := by decide +kernel

private def box30328_23_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram171_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072))).map Grid.toRows)
private def box30328_23_gram172_run0 : Option (Grid 12) := box30328_23_gram172_run0Rows.map Grid.ofRows
private theorem box30328_23_gram172_run0_eq : (box30328_23_gram171_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072)) = box30328_23_gram172_run0 := by decide +kernel

private theorem box30328_23_gram172_run : box30328_23_gram171_left.bind (run row30328Orientation.signs 7 0x70a5a075a051a120a0b7b0a7a072) = box30328_23_gram172_run0 :=
  box30328_23_gram172_run0_eq

def box30328_23_gram172 : Tree 12 := .close 7 0x70a5a075a051a120a0b7b0a7a072
private theorem box30328_23_gram172_checked : box30328_23_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram171_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram172_run (by decide +kernel)

private theorem box30328_23_gram173_run : box30328_23_gram171_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram171_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram171_right

private def box30328_23_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram171_right 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram173_left : Option (Grid 12) := box30328_23_gram173_leftRows.map Grid.ofRows
private theorem box30328_23_gram173_left_eq : splitChild? row30328Orientation.signs box30328_23_gram171_right 0 0 5 7 (-145926923221783) false = box30328_23_gram173_left := by decide +kernel

private def box30328_23_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram171_right 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram173_right : Option (Grid 12) := box30328_23_gram173_rightRows.map Grid.ofRows
private theorem box30328_23_gram173_right_eq : splitChild? row30328Orientation.signs box30328_23_gram171_right 0 0 5 7 (-145926923221783) true = box30328_23_gram173_right := by decide +kernel

private def box30328_23_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram173_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram174_run0 : Option (Grid 12) := box30328_23_gram174_run0Rows.map Grid.ofRows
private theorem box30328_23_gram174_run0_eq : (box30328_23_gram173_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_23_gram174_run0 := by decide +kernel

private theorem box30328_23_gram174_run : box30328_23_gram173_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_23_gram174_run0 :=
  box30328_23_gram174_run0_eq

def box30328_23_gram174 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_23_gram174_checked : box30328_23_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram173_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram174_run (by decide +kernel)

private def box30328_23_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram173_right.bind (run row30328Orientation.signs 7 0x20512170725072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_23_gram175_run0 : Option (Grid 12) := box30328_23_gram175_run0Rows.map Grid.ofRows
private theorem box30328_23_gram175_run0_eq : (box30328_23_gram173_right.bind (run row30328Orientation.signs 7 0x20512170725072b5b2a571a5ba75)) = box30328_23_gram175_run0 := by decide +kernel

private theorem box30328_23_gram175_run : box30328_23_gram173_right.bind (run row30328Orientation.signs 7 0x20512170725072b5b2a571a5ba75) = box30328_23_gram175_run0 :=
  box30328_23_gram175_run0_eq

def box30328_23_gram175 : Tree 12 := .close 7 0x20512170725072b5b2a571a5ba75
private theorem box30328_23_gram175_checked : box30328_23_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram173_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram175_run (by decide +kernel)

def box30328_23_gram173 : Tree 12 := .split 0 0x0 5 7 (-145926923221783) box30328_23_gram174 box30328_23_gram175
private theorem box30328_23_gram173_checked : box30328_23_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram171_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram173_run box30328_23_gram173_left_eq box30328_23_gram173_right_eq box30328_23_gram174_checked box30328_23_gram175_checked

def box30328_23_gram171 : Tree 12 := .split 5 0x72a0a0b5b052a0512150 0 7 (48814234817367) box30328_23_gram172 box30328_23_gram173
private theorem box30328_23_gram171_checked : box30328_23_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram170_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram171_run box30328_23_gram171_left_eq box30328_23_gram171_right_eq box30328_23_gram172_checked box30328_23_gram173_checked

private def box30328_23_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram170_right.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_23_gram176_run0 : Option (Grid 12) := box30328_23_gram176_run0Rows.map Grid.ofRows
private theorem box30328_23_gram176_run0_eq : (box30328_23_gram170_right.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_23_gram176_run0 := by decide +kernel

private theorem box30328_23_gram176_run : box30328_23_gram170_right.bind (run row30328Orientation.signs 2 0x60522150) = box30328_23_gram176_run0 :=
  box30328_23_gram176_run0_eq

private def box30328_23_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram176_run0 0 0 0 7 (48814234817367) false).map Grid.toRows)
private def box30328_23_gram176_left : Option (Grid 12) := box30328_23_gram176_leftRows.map Grid.ofRows
private theorem box30328_23_gram176_left_eq : splitChild? row30328Orientation.signs box30328_23_gram176_run0 0 0 0 7 (48814234817367) false = box30328_23_gram176_left := by decide +kernel

private def box30328_23_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram176_run0 0 0 0 7 (48814234817367) true).map Grid.toRows)
private def box30328_23_gram176_right : Option (Grid 12) := box30328_23_gram176_rightRows.map Grid.ofRows
private theorem box30328_23_gram176_right_eq : splitChild? row30328Orientation.signs box30328_23_gram176_run0 0 0 0 7 (48814234817367) true = box30328_23_gram176_right := by decide +kernel

private def box30328_23_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram176_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_23_gram177_run0 : Option (Grid 12) := box30328_23_gram177_run0Rows.map Grid.ofRows
private theorem box30328_23_gram177_run0_eq : (box30328_23_gram176_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_23_gram177_run0 := by decide +kernel

private theorem box30328_23_gram177_run : box30328_23_gram176_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_23_gram177_run0 :=
  box30328_23_gram177_run0_eq

private def box30328_23_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram177_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram177_left : Option (Grid 12) := box30328_23_gram177_leftRows.map Grid.ofRows
private theorem box30328_23_gram177_left_eq : splitChild? row30328Orientation.signs box30328_23_gram177_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram177_left := by decide +kernel

private def box30328_23_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram177_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram177_right : Option (Grid 12) := box30328_23_gram177_rightRows.map Grid.ofRows
private theorem box30328_23_gram177_right_eq : splitChild? row30328Orientation.signs box30328_23_gram177_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram177_right := by decide +kernel

private def box30328_23_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram177_left.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_23_gram178_run0 : Option (Grid 12) := box30328_23_gram178_run0Rows.map Grid.ofRows
private theorem box30328_23_gram178_run0_eq : (box30328_23_gram177_left.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75)) = box30328_23_gram178_run0 := by decide +kernel

private theorem box30328_23_gram178_run : box30328_23_gram177_left.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75) = box30328_23_gram178_run0 :=
  box30328_23_gram178_run0_eq

def box30328_23_gram178 : Tree 12 := .close 7 0x51707150712072b5b2a571a5ba75
private theorem box30328_23_gram178_checked : box30328_23_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram177_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram178_run (by decide +kernel)

private def box30328_23_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram177_right.bind (run row30328Orientation.signs 6 0x107671a5a165615260526570))).map Grid.toRows)
private def box30328_23_gram179_run0 : Option (Grid 12) := box30328_23_gram179_run0Rows.map Grid.ofRows
private theorem box30328_23_gram179_run0_eq : (box30328_23_gram177_right.bind (run row30328Orientation.signs 6 0x107671a5a165615260526570)) = box30328_23_gram179_run0 := by decide +kernel

private theorem box30328_23_gram179_run : box30328_23_gram177_right.bind (run row30328Orientation.signs 6 0x107671a5a165615260526570) = box30328_23_gram179_run0 :=
  box30328_23_gram179_run0_eq

def box30328_23_gram179 : Tree 12 := .close 6 0x107671a5a165615260526570
private theorem box30328_23_gram179_checked : box30328_23_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram177_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram179_run (by decide +kernel)

def box30328_23_gram177 : Tree 12 := .split 1 0x7120 5 7 (-145926923221783) box30328_23_gram178 box30328_23_gram179
private theorem box30328_23_gram177_checked : box30328_23_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram176_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram177_run box30328_23_gram177_left_eq box30328_23_gram177_right_eq box30328_23_gram178_checked box30328_23_gram179_checked

private theorem box30328_23_gram180_run : box30328_23_gram176_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram176_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram176_right

private def box30328_23_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram176_right 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram180_left : Option (Grid 12) := box30328_23_gram180_leftRows.map Grid.ofRows
private theorem box30328_23_gram180_left_eq : splitChild? row30328Orientation.signs box30328_23_gram176_right 0 0 5 7 (-145926923221783) false = box30328_23_gram180_left := by decide +kernel

private def box30328_23_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram176_right 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram180_right : Option (Grid 12) := box30328_23_gram180_rightRows.map Grid.ofRows
private theorem box30328_23_gram180_right_eq : splitChild? row30328Orientation.signs box30328_23_gram176_right 0 0 5 7 (-145926923221783) true = box30328_23_gram180_right := by decide +kernel

private def box30328_23_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram180_left.bind (run row30328Orientation.signs 17 0x20a7a2b572b5b275a075a051a1b0b2a072a0a0b7b0a7b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram181_run0 : Option (Grid 12) := box30328_23_gram181_run0Rows.map Grid.ofRows
private theorem box30328_23_gram181_run0_eq : (box30328_23_gram180_left.bind (run row30328Orientation.signs 17 0x20a7a2b572b5b275a075a051a1b0b2a072a0a0b7b0a7b052a05172b5a1b5b2a5ba75)) = box30328_23_gram181_run0 := by decide +kernel

private theorem box30328_23_gram181_run : box30328_23_gram180_left.bind (run row30328Orientation.signs 17 0x20a7a2b572b5b275a075a051a1b0b2a072a0a0b7b0a7b052a05172b5a1b5b2a5ba75) = box30328_23_gram181_run0 :=
  box30328_23_gram181_run0_eq

def box30328_23_gram181 : Tree 12 := .close 17 0x20a7a2b572b5b275a075a051a1b0b2a072a0a0b7b0a7b052a05172b5a1b5b2a5ba75
private theorem box30328_23_gram181_checked : box30328_23_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram180_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram181_run (by decide +kernel)

private def box30328_23_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram180_right.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_23_gram182_run0 : Option (Grid 12) := box30328_23_gram182_run0Rows.map Grid.ofRows
private theorem box30328_23_gram182_run0_eq : (box30328_23_gram180_right.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75)) = box30328_23_gram182_run0 := by decide +kernel

private theorem box30328_23_gram182_run : box30328_23_gram180_right.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75) = box30328_23_gram182_run0 :=
  box30328_23_gram182_run0_eq

def box30328_23_gram182 : Tree 12 := .close 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75
private theorem box30328_23_gram182_checked : box30328_23_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram180_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram182_run (by decide +kernel)

def box30328_23_gram180 : Tree 12 := .split 0 0x0 5 7 (-145926923221783) box30328_23_gram181 box30328_23_gram182
private theorem box30328_23_gram180_checked : box30328_23_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram176_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram180_run box30328_23_gram180_left_eq box30328_23_gram180_right_eq box30328_23_gram181_checked box30328_23_gram182_checked

def box30328_23_gram176 : Tree 12 := .split 2 0x60522150 0 7 (48814234817367) box30328_23_gram177 box30328_23_gram180
private theorem box30328_23_gram176_checked : box30328_23_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram170_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram176_run box30328_23_gram176_left_eq box30328_23_gram176_right_eq box30328_23_gram177_checked box30328_23_gram180_checked

def box30328_23_gram170 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (139903880076989) box30328_23_gram171 box30328_23_gram176
private theorem box30328_23_gram170_checked : box30328_23_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram154_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram170_run box30328_23_gram170_left_eq box30328_23_gram170_right_eq box30328_23_gram171_checked box30328_23_gram176_checked

def box30328_23_gram154 : Tree 12 := .split 0 0x0 5 7 (-166691653488424) box30328_23_gram155 box30328_23_gram170
theorem box30328_23_gram154_checked : box30328_23_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram153_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram154_run box30328_23_gram154_left_eq box30328_23_gram154_right_eq box30328_23_gram155_checked box30328_23_gram170_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
