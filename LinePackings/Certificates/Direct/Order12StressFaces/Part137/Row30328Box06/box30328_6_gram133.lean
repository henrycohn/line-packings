module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_6_gram133_run : box30328_6_gram132_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram132_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram132_left

private def box30328_6_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram132_left 0 0 5 7 (-159776755304081) false).map Grid.toRows)
private def box30328_6_gram133_left : Option (Grid 12) := box30328_6_gram133_leftRows.map Grid.ofRows
private theorem box30328_6_gram133_left_eq : splitChild? row30328Orientation.signs box30328_6_gram132_left 0 0 5 7 (-159776755304081) false = box30328_6_gram133_left := by decide +kernel

private def box30328_6_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram132_left 0 0 5 7 (-159776755304081) true).map Grid.toRows)
private def box30328_6_gram133_right : Option (Grid 12) := box30328_6_gram133_rightRows.map Grid.ofRows
private theorem box30328_6_gram133_right_eq : splitChild? row30328Orientation.signs box30328_6_gram132_left 0 0 5 7 (-159776755304081) true = box30328_6_gram133_right := by decide +kernel

private def box30328_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram133_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram134_run0 : Option (Grid 12) := box30328_6_gram134_run0Rows.map Grid.ofRows
private theorem box30328_6_gram134_run0_eq : (box30328_6_gram133_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_6_gram134_run0 := by decide +kernel

private theorem box30328_6_gram134_run : box30328_6_gram133_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_6_gram134_run0 :=
  box30328_6_gram134_run0_eq

private def box30328_6_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram134_run0 0 0 0 5 (181549328355761) false).map Grid.toRows)
private def box30328_6_gram134_left : Option (Grid 12) := box30328_6_gram134_leftRows.map Grid.ofRows
private theorem box30328_6_gram134_left_eq : splitChild? row30328Orientation.signs box30328_6_gram134_run0 0 0 0 5 (181549328355761) false = box30328_6_gram134_left := by decide +kernel

private def box30328_6_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram134_run0 0 0 0 5 (181549328355761) true).map Grid.toRows)
private def box30328_6_gram134_right : Option (Grid 12) := box30328_6_gram134_rightRows.map Grid.ofRows
private theorem box30328_6_gram134_right_eq : splitChild? row30328Orientation.signs box30328_6_gram134_run0 0 0 0 5 (181549328355761) true = box30328_6_gram134_right := by decide +kernel

private def box30328_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram134_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_6_gram135_run0 : Option (Grid 12) := box30328_6_gram135_run0Rows.map Grid.ofRows
private theorem box30328_6_gram135_run0_eq : (box30328_6_gram134_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150)) = box30328_6_gram135_run0 := by decide +kernel

private theorem box30328_6_gram135_run : box30328_6_gram134_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150) = box30328_6_gram135_run0 :=
  box30328_6_gram135_run0_eq

private def box30328_6_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram135_run0 0 0 0 7 (40359845613659) false).map Grid.toRows)
private def box30328_6_gram135_left : Option (Grid 12) := box30328_6_gram135_leftRows.map Grid.ofRows
private theorem box30328_6_gram135_left_eq : splitChild? row30328Orientation.signs box30328_6_gram135_run0 0 0 0 7 (40359845613659) false = box30328_6_gram135_left := by decide +kernel

private def box30328_6_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram135_run0 0 0 0 7 (40359845613659) true).map Grid.toRows)
private def box30328_6_gram135_right : Option (Grid 12) := box30328_6_gram135_rightRows.map Grid.ofRows
private theorem box30328_6_gram135_right_eq : splitChild? row30328Orientation.signs box30328_6_gram135_run0 0 0 0 7 (40359845613659) true = box30328_6_gram135_right := by decide +kernel

private def box30328_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram135_left.bind (run row30328Orientation.signs 26 0xa2b1b271a1b072a0ba70b170217072b571a5a072b052b271b071a051a1b071b072a0ba7072b571a5a172a072b052b27172a07120))).map Grid.toRows)
private def box30328_6_gram136_run0 : Option (Grid 12) := box30328_6_gram136_run0Rows.map Grid.ofRows
private theorem box30328_6_gram136_run0_eq : (box30328_6_gram135_left.bind (run row30328Orientation.signs 26 0xa2b1b271a1b072a0ba70b170217072b571a5a072b052b271b071a051a1b071b072a0ba7072b571a5a172a072b052b27172a07120)) = box30328_6_gram136_run0 := by decide +kernel

private theorem box30328_6_gram136_run : box30328_6_gram135_left.bind (run row30328Orientation.signs 26 0xa2b1b271a1b072a0ba70b170217072b571a5a072b052b271b071a051a1b071b072a0ba7072b571a5a172a072b052b27172a07120) = box30328_6_gram136_run0 :=
  box30328_6_gram136_run0_eq

def box30328_6_gram136 : Tree 12 := .close 26 0xa2b1b271a1b072a0ba70b170217072b571a5a072b052b271b071a051a1b071b072a0ba7072b571a5a172a072b052b27172a07120
private theorem box30328_6_gram136_checked : box30328_6_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram135_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram136_run (by decide +kernel)

private theorem box30328_6_gram137_run : box30328_6_gram135_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram135_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram135_right

private def box30328_6_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram135_right 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram137_left : Option (Grid 12) := box30328_6_gram137_leftRows.map Grid.ofRows
private theorem box30328_6_gram137_left_eq : splitChild? row30328Orientation.signs box30328_6_gram135_right 0 0 5 7 (-182428832058430) false = box30328_6_gram137_left := by decide +kernel

private def box30328_6_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram135_right 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram137_right : Option (Grid 12) := box30328_6_gram137_rightRows.map Grid.ofRows
private theorem box30328_6_gram137_right_eq : splitChild? row30328Orientation.signs box30328_6_gram135_right 0 0 5 7 (-182428832058430) true = box30328_6_gram137_right := by decide +kernel

private def box30328_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram137_left.bind (run row30328Orientation.signs 32 0x10b7719697a2b0a291726172a0b1927176b0a1b071b097a0b2a072a0ba70a270b17021ba90a79276907697a290a29172a0726072b052b071a05176b0a1b071b0b2a072a0ba70a270b17092a672b571a597a2a0726072b052b271b071a051ba21a1b071b072a0a67092a671a5b0a5b0a2a672a172a0726072a05172a0712021ba72b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_6_gram138_run0 : Option (Grid 12) := box30328_6_gram138_run0Rows.map Grid.ofRows
private theorem box30328_6_gram138_run0_eq : (box30328_6_gram137_left.bind (run row30328Orientation.signs 32 0x10b7719697a2b0a291726172a0b1927176b0a1b071b097a0b2a072a0ba70a270b17021ba90a79276907697a290a29172a0726072b052b071a05176b0a1b071b0b2a072a0ba70a270b17092a672b571a597a2a0726072b052b271b071a051ba21a1b071b072a0a67092a671a5b0a5b0a2a672a172a0726072a05172a0712021ba72b5a1b5a0b5b2a571a5ba75)) = box30328_6_gram138_run0 := by decide +kernel

private def box30328_6_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram138_run0.bind (run row30328Orientation.signs 32 0x10b7719697a2b0a291726172a0b1927176b0a1b071b097a0b2a072a0ba70a270b17021ba90a79276907697a290a29172a0726072b052b071a05176b0a1b071b0b2a072a0ba70a270b17092a6))).map Grid.toRows)
private def box30328_6_gram138_run32 : Option (Grid 12) := box30328_6_gram138_run32Rows.map Grid.ofRows
private theorem box30328_6_gram138_run32_eq : (box30328_6_gram138_run0.bind (run row30328Orientation.signs 32 0x10b7719697a2b0a291726172a0b1927176b0a1b071b097a0b2a072a0ba70a270b17021ba90a79276907697a290a29172a0726072b052b071a05176b0a1b071b0b2a072a0ba70a270b17092a6)) = box30328_6_gram138_run32 := by decide +kernel

private def box30328_6_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram138_run32.bind (run row30328Orientation.signs 6 0x10b7719697a2b0a291726172))).map Grid.toRows)
private def box30328_6_gram138_run64 : Option (Grid 12) := box30328_6_gram138_run64Rows.map Grid.ofRows
private theorem box30328_6_gram138_run64_eq : (box30328_6_gram138_run32.bind (run row30328Orientation.signs 6 0x10b7719697a2b0a291726172)) = box30328_6_gram138_run64 := by decide +kernel

private theorem box30328_6_gram138_run : box30328_6_gram137_left.bind (run row30328Orientation.signs 70 0x10b7719697a2b0a291726172a0b1927176b0a1b071b097a0b2a072a0ba70a270b17021ba90a79276907697a290a29172a0726072b052b071a05176b0a1b071b0b2a072a0ba70a270b17092a672b571a597a2a0726072b052b271b071a051ba21a1b071b072a0a67092a671a5b0a5b0a2a672a172a0726072a05172a0712021ba72b5a1b5a0b5b2a571a5ba75) = box30328_6_gram138_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x10b7719697a2b0a291726172a0b1927176b0a1b071b097a0b2a072a0ba70a270b17021ba90a79276907697a290a29172a0726072b052b071a05176b0a1b071b0b2a072a0ba70a270b17092a672b571a597a2a0726072b052b271b071a051ba21a1b071b072a0a67092a671a5b0a5b0a2a672a172a0726072a05172a0712021ba72b5a1b5a0b5b2a571a5ba75 box30328_6_gram138_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x10b7719697a2b0a291726172a0b1927176b0a1b071b097a0b2a072a0ba70a270b17021ba90a79276907697a290a29172a0726072b052b071a05176b0a1b071b0b2a072a0ba70a270b17092a6 box30328_6_gram138_run32_eq (box30328_6_gram138_run64_eq))

def box30328_6_gram138 : Tree 12 := .close 70 0x10b7719697a2b0a291726172a0b1927176b0a1b071b097a0b2a072a0ba70a270b17021ba90a79276907697a290a29172a0726072b052b071a05176b0a1b071b0b2a072a0ba70a270b17092a672b571a597a2a0726072b052b271b071a051ba21a1b071b072a0a67092a671a5b0a5b0a2a672a172a0726072a05172a0712021ba72b5a1b5a0b5b2a571a5ba75
private theorem box30328_6_gram138_checked : box30328_6_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram137_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram138_run (by decide +kernel)

private def box30328_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram137_right.bind (run row30328Orientation.signs 32 0xa07272b1a0b1a1b071b0b2a072a0ba70a270b170217072b570a2a072b052a2b172b1b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_6_gram139_run0 : Option (Grid 12) := box30328_6_gram139_run0Rows.map Grid.ofRows
private theorem box30328_6_gram139_run0_eq : (box30328_6_gram137_right.bind (run row30328Orientation.signs 32 0xa07272b1a0b1a1b071b0b2a072a0ba70a270b170217072b570a2a072b052a2b172b1b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_6_gram139_run0 := by decide +kernel

private def box30328_6_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram139_run0.bind (run row30328Orientation.signs 9 0xa07272b1a0b1a1b071b0b2a072a0ba70a270))).map Grid.toRows)
private def box30328_6_gram139_run32 : Option (Grid 12) := box30328_6_gram139_run32Rows.map Grid.ofRows
private theorem box30328_6_gram139_run32_eq : (box30328_6_gram139_run0.bind (run row30328Orientation.signs 9 0xa07272b1a0b1a1b071b0b2a072a0ba70a270)) = box30328_6_gram139_run32 := by decide +kernel

private theorem box30328_6_gram139_run : box30328_6_gram137_right.bind (run row30328Orientation.signs 41 0xa07272b1a0b1a1b071b0b2a072a0ba70a270b170217072b570a2a072b052a2b172b1b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_6_gram139_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0xa07272b1a0b1a1b071b0b2a072a0ba70a270b170217072b570a2a072b052a2b172b1b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_6_gram139_run0_eq (box30328_6_gram139_run32_eq)

def box30328_6_gram139 : Tree 12 := .close 41 0xa07272b1a0b1a1b071b0b2a072a0ba70a270b170217072b570a2a072b052a2b172b1b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_6_gram139_checked : box30328_6_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram137_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram139_run (by decide +kernel)

def box30328_6_gram137 : Tree 12 := .split 0 0x0 5 7 (-182428832058430) box30328_6_gram138 box30328_6_gram139
private theorem box30328_6_gram137_checked : box30328_6_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram135_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram137_run box30328_6_gram137_left_eq box30328_6_gram137_right_eq box30328_6_gram138_checked box30328_6_gram139_checked

def box30328_6_gram135 : Tree 12 := .split 6 0x6120a0b5b0a5b052a0512150 0 7 (40359845613659) box30328_6_gram136 box30328_6_gram137
private theorem box30328_6_gram135_checked : box30328_6_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram134_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram135_run box30328_6_gram135_left_eq box30328_6_gram135_right_eq box30328_6_gram136_checked box30328_6_gram137_checked

private def box30328_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram134_right.bind (run row30328Orientation.signs 5 0xa051612071a5a1b22150))).map Grid.toRows)
private def box30328_6_gram140_run0 : Option (Grid 12) := box30328_6_gram140_run0Rows.map Grid.ofRows
private theorem box30328_6_gram140_run0_eq : (box30328_6_gram134_right.bind (run row30328Orientation.signs 5 0xa051612071a5a1b22150)) = box30328_6_gram140_run0 := by decide +kernel

private theorem box30328_6_gram140_run : box30328_6_gram134_right.bind (run row30328Orientation.signs 5 0xa051612071a5a1b22150) = box30328_6_gram140_run0 :=
  box30328_6_gram140_run0_eq

private def box30328_6_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram140_run0 0 0 0 7 (40359845613659) false).map Grid.toRows)
private def box30328_6_gram140_left : Option (Grid 12) := box30328_6_gram140_leftRows.map Grid.ofRows
private theorem box30328_6_gram140_left_eq : splitChild? row30328Orientation.signs box30328_6_gram140_run0 0 0 0 7 (40359845613659) false = box30328_6_gram140_left := by decide +kernel

private def box30328_6_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram140_run0 0 0 0 7 (40359845613659) true).map Grid.toRows)
private def box30328_6_gram140_right : Option (Grid 12) := box30328_6_gram140_rightRows.map Grid.ofRows
private theorem box30328_6_gram140_right_eq : splitChild? row30328Orientation.signs box30328_6_gram140_run0 0 0 0 7 (40359845613659) true = box30328_6_gram140_right := by decide +kernel

private def box30328_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram140_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_6_gram141_run0 : Option (Grid 12) := box30328_6_gram141_run0Rows.map Grid.ofRows
private theorem box30328_6_gram141_run0_eq : (box30328_6_gram140_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_6_gram141_run0 := by decide +kernel

private theorem box30328_6_gram141_run : box30328_6_gram140_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_6_gram141_run0 :=
  box30328_6_gram141_run0_eq

private def box30328_6_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram141_run0 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram141_left : Option (Grid 12) := box30328_6_gram141_leftRows.map Grid.ofRows
private theorem box30328_6_gram141_left_eq : splitChild? row30328Orientation.signs box30328_6_gram141_run0 0 0 5 7 (-182428832058430) false = box30328_6_gram141_left := by decide +kernel

private def box30328_6_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram141_run0 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram141_right : Option (Grid 12) := box30328_6_gram141_rightRows.map Grid.ofRows
private theorem box30328_6_gram141_right_eq : splitChild? row30328Orientation.signs box30328_6_gram141_run0 0 0 5 7 (-182428832058430) true = box30328_6_gram141_right := by decide +kernel

private def box30328_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram141_left.bind (run row30328Orientation.signs 25 0x10b7b1a271a2b0a2a2b172b1a0b1b27121707120721021ba72b571a5b1a2a172a072b052b2717120721021ba72b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram142_run0 : Option (Grid 12) := box30328_6_gram142_run0Rows.map Grid.ofRows
private theorem box30328_6_gram142_run0_eq : (box30328_6_gram141_left.bind (run row30328Orientation.signs 25 0x10b7b1a271a2b0a2a2b172b1a0b1b27121707120721021ba72b571a5b1a2a172a072b052b2717120721021ba72b5b2a5ba75)) = box30328_6_gram142_run0 := by decide +kernel

private theorem box30328_6_gram142_run : box30328_6_gram141_left.bind (run row30328Orientation.signs 25 0x10b7b1a271a2b0a2a2b172b1a0b1b27121707120721021ba72b571a5b1a2a172a072b052b2717120721021ba72b5b2a5ba75) = box30328_6_gram142_run0 :=
  box30328_6_gram142_run0_eq

def box30328_6_gram142 : Tree 12 := .close 25 0x10b7b1a271a2b0a2a2b172b1a0b1b27121707120721021ba72b571a5b1a2a172a072b052b2717120721021ba72b5b2a5ba75
private theorem box30328_6_gram142_checked : box30328_6_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram141_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram142_run (by decide +kernel)

private def box30328_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram141_right.bind (run row30328Orientation.signs 28 0xa072a2b172b1b2717251a051a1b071b0b170217072b571a5a172a072b052b271b071a05121707120721021ba72b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_6_gram143_run0 : Option (Grid 12) := box30328_6_gram143_run0Rows.map Grid.ofRows
private theorem box30328_6_gram143_run0_eq : (box30328_6_gram141_right.bind (run row30328Orientation.signs 28 0xa072a2b172b1b2717251a051a1b071b0b170217072b571a5a172a072b052b271b071a05121707120721021ba72b5a1b5b2a571a5b0a5ba75)) = box30328_6_gram143_run0 := by decide +kernel

private theorem box30328_6_gram143_run : box30328_6_gram141_right.bind (run row30328Orientation.signs 28 0xa072a2b172b1b2717251a051a1b071b0b170217072b571a5a172a072b052b271b071a05121707120721021ba72b5a1b5b2a571a5b0a5ba75) = box30328_6_gram143_run0 :=
  box30328_6_gram143_run0_eq

def box30328_6_gram143 : Tree 12 := .close 28 0xa072a2b172b1b2717251a051a1b071b0b170217072b571a5a172a072b052b271b071a05121707120721021ba72b5a1b5b2a571a5b0a5ba75
private theorem box30328_6_gram143_checked : box30328_6_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram141_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram143_run (by decide +kernel)

def box30328_6_gram141 : Tree 12 := .split 1 0x72a0 5 7 (-182428832058430) box30328_6_gram142 box30328_6_gram143
private theorem box30328_6_gram141_checked : box30328_6_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram140_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram141_run box30328_6_gram141_left_eq box30328_6_gram141_right_eq box30328_6_gram142_checked box30328_6_gram143_checked

private theorem box30328_6_gram144_run : box30328_6_gram140_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram140_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram140_right

private def box30328_6_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram140_right 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram144_left : Option (Grid 12) := box30328_6_gram144_leftRows.map Grid.ofRows
private theorem box30328_6_gram144_left_eq : splitChild? row30328Orientation.signs box30328_6_gram140_right 0 0 5 7 (-182428832058430) false = box30328_6_gram144_left := by decide +kernel

private def box30328_6_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram140_right 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram144_right : Option (Grid 12) := box30328_6_gram144_rightRows.map Grid.ofRows
private theorem box30328_6_gram144_right_eq : splitChild? row30328Orientation.signs box30328_6_gram140_right 0 0 5 7 (-182428832058430) true = box30328_6_gram144_right := by decide +kernel

private def box30328_6_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram144_left.bind (run row30328Orientation.signs 32 0x762176b072a0716021ba61a9a2b5a0b5b0a5b0a2a672917261726072a2b172b1a0b1a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a597a2b0a2a6726072a2b1a0b1ba21a1b0b2a072a021ba92a672b5a0b5b1a2b0a2a672a1727152a2b1a0b1b271b0717251ba21a1b021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150))).map Grid.toRows)
private def box30328_6_gram145_run0 : Option (Grid 12) := box30328_6_gram145_run0Rows.map Grid.ofRows
private theorem box30328_6_gram145_run0_eq : (box30328_6_gram144_left.bind (run row30328Orientation.signs 32 0x762176b072a0716021ba61a9a2b5a0b5b0a5b0a2a672917261726072a2b172b1a0b1a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a597a2b0a2a6726072a2b1a0b1ba21a1b0b2a072a021ba92a672b5a0b5b1a2b0a2a672a1727152a2b1a0b1b271b0717251ba21a1b021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150)) = box30328_6_gram145_run0 := by decide +kernel

private def box30328_6_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram145_run0.bind (run row30328Orientation.signs 32 0x762176b072a0716021ba61a9a2b5a0b5b0a5b0a2a672917261726072a2b172b1a0b1a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a597a2b0a2a6726072a2b1a0b1))).map Grid.toRows)
private def box30328_6_gram145_run32 : Option (Grid 12) := box30328_6_gram145_run32Rows.map Grid.ofRows
private theorem box30328_6_gram145_run32_eq : (box30328_6_gram145_run0.bind (run row30328Orientation.signs 32 0x762176b072a0716021ba61a9a2b5a0b5b0a5b0a2a672917261726072a2b172b1a0b1a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a597a2b0a2a6726072a2b1a0b1)) = box30328_6_gram145_run32 := by decide +kernel

private def box30328_6_gram145_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram145_run32.bind (run row30328Orientation.signs 1 0x7621))).map Grid.toRows)
private def box30328_6_gram145_run64 : Option (Grid 12) := box30328_6_gram145_run64Rows.map Grid.ofRows
private theorem box30328_6_gram145_run64_eq : (box30328_6_gram145_run32.bind (run row30328Orientation.signs 1 0x7621)) = box30328_6_gram145_run64 := by decide +kernel

private theorem box30328_6_gram145_run : box30328_6_gram144_left.bind (run row30328Orientation.signs 65 0x762176b072a0716021ba61a9a2b5a0b5b0a5b0a2a672917261726072a2b172b1a0b1a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a597a2b0a2a6726072a2b1a0b1ba21a1b0b2a072a021ba92a672b5a0b5b1a2b0a2a672a1727152a2b1a0b1b271b0717251ba21a1b021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150) = box30328_6_gram145_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x762176b072a0716021ba61a9a2b5a0b5b0a5b0a2a672917261726072a2b172b1a0b1a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a597a2b0a2a6726072a2b1a0b1ba21a1b0b2a072a021ba92a672b5a0b5b1a2b0a2a672a1727152a2b1a0b1b271b0717251ba21a1b021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150 box30328_6_gram145_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x762176b072a0716021ba61a9a2b5a0b5b0a5b0a2a672917261726072a2b172b1a0b1a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a597a2b0a2a6726072a2b1a0b1 box30328_6_gram145_run32_eq (box30328_6_gram145_run64_eq))

def box30328_6_gram145 : Tree 12 := .close 65 0x762176b072a0716021ba61a9a2b5a0b5b0a5b0a2a672917261726072a2b172b1a0b1a6b0a1b071b0b2a072a021ba92a6a0b5b1a5b0a597a2b0a2a6726072a2b1a0b1ba21a1b0b2a072a021ba92a672b5a0b5b1a2b0a2a672a1727152a2b1a0b1b271b0717251ba21a1b021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150
private theorem box30328_6_gram145_checked : box30328_6_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram144_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram145_run (by decide +kernel)

private def box30328_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram144_right.bind (run row30328Orientation.signs 32 0x506260717160651061a9917261726072a6b0a1b072a097a2b0a2a672a0726072a2b1b271b0717251a051ba21a1b071b0217092a672b571a5b0a2a672a172a072b271b071a051a1b07120721021ba72b571a5a1b2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_6_gram146_run0 : Option (Grid 12) := box30328_6_gram146_run0Rows.map Grid.ofRows
private theorem box30328_6_gram146_run0_eq : (box30328_6_gram144_right.bind (run row30328Orientation.signs 32 0x506260717160651061a9917261726072a6b0a1b072a097a2b0a2a672a0726072a2b1b271b0717251a051ba21a1b071b0217092a672b571a5b0a2a672a172a072b271b071a051a1b07120721021ba72b571a5a1b2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75)) = box30328_6_gram146_run0 := by decide +kernel

private def box30328_6_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram146_run0.bind (run row30328Orientation.signs 25 0x506260717160651061a9917261726072a6b0a1b072a097a2b0a2a672a0726072a2b1b271b0717251a051ba21a1b071b02170))).map Grid.toRows)
private def box30328_6_gram146_run32 : Option (Grid 12) := box30328_6_gram146_run32Rows.map Grid.ofRows
private theorem box30328_6_gram146_run32_eq : (box30328_6_gram146_run0.bind (run row30328Orientation.signs 25 0x506260717160651061a9917261726072a6b0a1b072a097a2b0a2a672a0726072a2b1b271b0717251a051ba21a1b071b02170)) = box30328_6_gram146_run32 := by decide +kernel

private theorem box30328_6_gram146_run : box30328_6_gram144_right.bind (run row30328Orientation.signs 57 0x506260717160651061a9917261726072a6b0a1b072a097a2b0a2a672a0726072a2b1b271b0717251a051ba21a1b071b0217092a672b571a5b0a2a672a172a072b271b071a051a1b07120721021ba72b571a5a1b2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75) = box30328_6_gram146_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x506260717160651061a9917261726072a6b0a1b072a097a2b0a2a672a0726072a2b1b271b0717251a051ba21a1b071b0217092a672b571a5b0a2a672a172a072b271b071a051a1b07120721021ba72b571a5a1b2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75 box30328_6_gram146_run0_eq (box30328_6_gram146_run32_eq)

def box30328_6_gram146 : Tree 12 := .close 57 0x506260717160651061a9917261726072a6b0a1b072a097a2b0a2a672a0726072a2b1b271b0717251a051ba21a1b071b0217092a672b571a5b0a2a672a172a072b271b071a051a1b07120721021ba72b571a5a1b2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75
private theorem box30328_6_gram146_checked : box30328_6_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram144_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram146_run (by decide +kernel)

def box30328_6_gram144 : Tree 12 := .split 0 0x0 5 7 (-182428832058430) box30328_6_gram145 box30328_6_gram146
private theorem box30328_6_gram144_checked : box30328_6_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram140_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram144_run box30328_6_gram144_left_eq box30328_6_gram144_right_eq box30328_6_gram145_checked box30328_6_gram146_checked

def box30328_6_gram140 : Tree 12 := .split 5 0xa051612071a5a1b22150 0 7 (40359845613659) box30328_6_gram141 box30328_6_gram144
private theorem box30328_6_gram140_checked : box30328_6_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram134_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram140_run box30328_6_gram140_left_eq box30328_6_gram140_right_eq box30328_6_gram141_checked box30328_6_gram144_checked

def box30328_6_gram134 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (181549328355761) box30328_6_gram135 box30328_6_gram140
private theorem box30328_6_gram134_checked : box30328_6_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram133_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram134_run box30328_6_gram134_left_eq box30328_6_gram134_right_eq box30328_6_gram135_checked box30328_6_gram140_checked

private def box30328_6_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram133_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_6_gram147_run0 : Option (Grid 12) := box30328_6_gram147_run0Rows.map Grid.ofRows
private theorem box30328_6_gram147_run0_eq : (box30328_6_gram133_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_6_gram147_run0 := by decide +kernel

private theorem box30328_6_gram147_run : box30328_6_gram133_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_6_gram147_run0 :=
  box30328_6_gram147_run0_eq

private def box30328_6_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram147_run0 0 0 0 5 (181549328355761) false).map Grid.toRows)
private def box30328_6_gram147_left : Option (Grid 12) := box30328_6_gram147_leftRows.map Grid.ofRows
private theorem box30328_6_gram147_left_eq : splitChild? row30328Orientation.signs box30328_6_gram147_run0 0 0 0 5 (181549328355761) false = box30328_6_gram147_left := by decide +kernel

private def box30328_6_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram147_run0 0 0 0 5 (181549328355761) true).map Grid.toRows)
private def box30328_6_gram147_right : Option (Grid 12) := box30328_6_gram147_rightRows.map Grid.ofRows
private theorem box30328_6_gram147_right_eq : splitChild? row30328Orientation.signs box30328_6_gram147_run0 0 0 0 5 (181549328355761) true = box30328_6_gram147_right := by decide +kernel

private def box30328_6_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram147_left.bind (run row30328Orientation.signs 32 0x715075105071705171b0b1707120b0a772b571a5a172b052b271a051721072b571a5a172b2717120721072b571a5a172b271721072a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_6_gram148_run0 : Option (Grid 12) := box30328_6_gram148_run0Rows.map Grid.ofRows
private theorem box30328_6_gram148_run0_eq : (box30328_6_gram147_left.bind (run row30328Orientation.signs 32 0x715075105071705171b0b1707120b0a772b571a5a172b052b271a051721072b571a5a172b2717120721072b571a5a172b271721072a0a051712072b571a5a152b2512150)) = box30328_6_gram148_run0 := by decide +kernel

private def box30328_6_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram148_run0.bind (run row30328Orientation.signs 2 0x71507510))).map Grid.toRows)
private def box30328_6_gram148_run32 : Option (Grid 12) := box30328_6_gram148_run32Rows.map Grid.ofRows
private theorem box30328_6_gram148_run32_eq : (box30328_6_gram148_run0.bind (run row30328Orientation.signs 2 0x71507510)) = box30328_6_gram148_run32 := by decide +kernel

private theorem box30328_6_gram148_run : box30328_6_gram147_left.bind (run row30328Orientation.signs 34 0x715075105071705171b0b1707120b0a772b571a5a172b052b271a051721072b571a5a172b2717120721072b571a5a172b271721072a0a051712072b571a5a152b2512150) = box30328_6_gram148_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x715075105071705171b0b1707120b0a772b571a5a172b052b271a051721072b571a5a172b2717120721072b571a5a172b271721072a0a051712072b571a5a152b2512150 box30328_6_gram148_run0_eq (box30328_6_gram148_run32_eq)

def box30328_6_gram148 : Tree 12 := .close 34 0x715075105071705171b0b1707120b0a772b571a5a172b052b271a051721072b571a5a172b2717120721072b571a5a172b271721072a0a051712072b571a5a152b2512150
private theorem box30328_6_gram148_checked : box30328_6_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram147_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram148_run (by decide +kernel)

private def box30328_6_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram147_right.bind (run row30328Orientation.signs 9 0x72a0a051612072b571a5a152a052b2512150))).map Grid.toRows)
private def box30328_6_gram149_run0 : Option (Grid 12) := box30328_6_gram149_run0Rows.map Grid.ofRows
private theorem box30328_6_gram149_run0_eq : (box30328_6_gram147_right.bind (run row30328Orientation.signs 9 0x72a0a051612072b571a5a152a052b2512150)) = box30328_6_gram149_run0 := by decide +kernel

private theorem box30328_6_gram149_run : box30328_6_gram147_right.bind (run row30328Orientation.signs 9 0x72a0a051612072b571a5a152a052b2512150) = box30328_6_gram149_run0 :=
  box30328_6_gram149_run0_eq

private def box30328_6_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram149_run0 0 0 0 7 (40359845613659) false).map Grid.toRows)
private def box30328_6_gram149_left : Option (Grid 12) := box30328_6_gram149_leftRows.map Grid.ofRows
private theorem box30328_6_gram149_left_eq : splitChild? row30328Orientation.signs box30328_6_gram149_run0 0 0 0 7 (40359845613659) false = box30328_6_gram149_left := by decide +kernel

private def box30328_6_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram149_run0 0 0 0 7 (40359845613659) true).map Grid.toRows)
private def box30328_6_gram149_right : Option (Grid 12) := box30328_6_gram149_rightRows.map Grid.ofRows
private theorem box30328_6_gram149_right_eq : splitChild? row30328Orientation.signs box30328_6_gram149_run0 0 0 0 7 (40359845613659) true = box30328_6_gram149_right := by decide +kernel

private def box30328_6_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram149_left.bind (run row30328Orientation.signs 32 0xa271a1b071b072a0ba702170215071a5a172a072b05272b1b271b071a051502171b072a02170752071207210b0a772b571a5a172b052b271a051ba2172a02170712072b571a5a172a072b27172a021707120))).map Grid.toRows)
private def box30328_6_gram150_run0 : Option (Grid 12) := box30328_6_gram150_run0Rows.map Grid.ofRows
private theorem box30328_6_gram150_run0_eq : (box30328_6_gram149_left.bind (run row30328Orientation.signs 32 0xa271a1b071b072a0ba702170215071a5a172a072b05272b1b271b071a051502171b072a02170752071207210b0a772b571a5a172b052b271a051ba2172a02170712072b571a5a172a072b27172a021707120)) = box30328_6_gram150_run0 := by decide +kernel

private def box30328_6_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram150_run0.bind (run row30328Orientation.signs 9 0xa271a1b071b072a0ba702170215071a5a172))).map Grid.toRows)
private def box30328_6_gram150_run32 : Option (Grid 12) := box30328_6_gram150_run32Rows.map Grid.ofRows
private theorem box30328_6_gram150_run32_eq : (box30328_6_gram150_run0.bind (run row30328Orientation.signs 9 0xa271a1b071b072a0ba702170215071a5a172)) = box30328_6_gram150_run32 := by decide +kernel

private theorem box30328_6_gram150_run : box30328_6_gram149_left.bind (run row30328Orientation.signs 41 0xa271a1b071b072a0ba702170215071a5a172a072b05272b1b271b071a051502171b072a02170752071207210b0a772b571a5a172b052b271a051ba2172a02170712072b571a5a172a072b27172a021707120) = box30328_6_gram150_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0xa271a1b071b072a0ba702170215071a5a172a072b05272b1b271b071a051502171b072a02170752071207210b0a772b571a5a172b052b271a051ba2172a02170712072b571a5a172a072b27172a021707120 box30328_6_gram150_run0_eq (box30328_6_gram150_run32_eq)

def box30328_6_gram150 : Tree 12 := .close 41 0xa271a1b071b072a0ba702170215071a5a172a072b05272b1b271b071a051502171b072a02170752071207210b0a772b571a5a172b052b271a051ba2172a02170712072b571a5a172a072b27172a021707120
private theorem box30328_6_gram150_checked : box30328_6_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram149_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram150_run (by decide +kernel)

private theorem box30328_6_gram151_run : box30328_6_gram149_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram149_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram149_right

private def box30328_6_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram149_right 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram151_left : Option (Grid 12) := box30328_6_gram151_leftRows.map Grid.ofRows
private theorem box30328_6_gram151_left_eq : splitChild? row30328Orientation.signs box30328_6_gram149_right 0 0 5 7 (-137124678549732) false = box30328_6_gram151_left := by decide +kernel

private def box30328_6_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram149_right 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram151_right : Option (Grid 12) := box30328_6_gram151_rightRows.map Grid.ofRows
private theorem box30328_6_gram151_right_eq : splitChild? row30328Orientation.signs box30328_6_gram149_right 0 0 5 7 (-137124678549732) true = box30328_6_gram151_right := by decide +kernel

private def box30328_6_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram151_left.bind (run row30328Orientation.signs 32 0x762172a0716061a9a672a1729172a051a1b071b072a0a6702170a2b572b571a597a2a0726072b052b271b071a051ba21a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712072b571a5a072b052b071a051a1b0b2a072a0712092a672b571a5a1b2a672a072b052b2a1b071a05172a02170712072b5a0b571a5a1b2b052b2a1a051217072b571a5b0a5a1b2b2a1ba75))).map Grid.toRows)
private def box30328_6_gram152_run0 : Option (Grid 12) := box30328_6_gram152_run0Rows.map Grid.ofRows
private theorem box30328_6_gram152_run0_eq : (box30328_6_gram151_left.bind (run row30328Orientation.signs 32 0x762172a0716061a9a672a1729172a051a1b071b072a0a6702170a2b572b571a597a2a0726072b052b271b071a051ba21a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712072b571a5a072b052b071a051a1b0b2a072a0712092a672b571a5a1b2a672a072b052b2a1b071a05172a02170712072b5a0b571a5a1b2b052b2a1a051217072b571a5b0a5a1b2b2a1ba75)) = box30328_6_gram152_run0 := by decide +kernel

private def box30328_6_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram152_run0.bind (run row30328Orientation.signs 32 0x762172a0716061a9a672a1729172a051a1b071b072a0a6702170a2b572b571a597a2a0726072b052b271b071a051ba21a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712072b571a5a072b052b071))).map Grid.toRows)
private def box30328_6_gram152_run32 : Option (Grid 12) := box30328_6_gram152_run32Rows.map Grid.ofRows
private theorem box30328_6_gram152_run32_eq : (box30328_6_gram152_run0.bind (run row30328Orientation.signs 32 0x762172a0716061a9a672a1729172a051a1b071b072a0a6702170a2b572b571a597a2a0726072b052b271b071a051ba21a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712072b571a5a072b052b071)) = box30328_6_gram152_run32 := by decide +kernel

private def box30328_6_gram152_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram152_run32.bind (run row30328Orientation.signs 12 0x762172a0716061a9a672a1729172a051a1b071b072a0a670))).map Grid.toRows)
private def box30328_6_gram152_run64 : Option (Grid 12) := box30328_6_gram152_run64Rows.map Grid.ofRows
private theorem box30328_6_gram152_run64_eq : (box30328_6_gram152_run32.bind (run row30328Orientation.signs 12 0x762172a0716061a9a672a1729172a051a1b071b072a0a670)) = box30328_6_gram152_run64 := by decide +kernel

private theorem box30328_6_gram152_run : box30328_6_gram151_left.bind (run row30328Orientation.signs 76 0x762172a0716061a9a672a1729172a051a1b071b072a0a6702170a2b572b571a597a2a0726072b052b271b071a051ba21a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712072b571a5a072b052b071a051a1b0b2a072a0712092a672b571a5a1b2a672a072b052b2a1b071a05172a02170712072b5a0b571a5a1b2b052b2a1a051217072b571a5b0a5a1b2b2a1ba75) = box30328_6_gram152_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x762172a0716061a9a672a1729172a051a1b071b072a0a6702170a2b572b571a597a2a0726072b052b271b071a051ba21a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712072b571a5a072b052b071a051a1b0b2a072a0712092a672b571a5a1b2a672a072b052b2a1b071a05172a02170712072b5a0b571a5a1b2b052b2a1a051217072b571a5b0a5a1b2b2a1ba75 box30328_6_gram152_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x762172a0716061a9a672a1729172a051a1b071b072a0a6702170a2b572b571a597a2a0726072b052b271b071a051ba21a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712072b571a5a072b052b071 box30328_6_gram152_run32_eq (box30328_6_gram152_run64_eq))

def box30328_6_gram152 : Tree 12 := .close 76 0x762172a0716061a9a672a1729172a051a1b071b072a0a6702170a2b572b571a597a2a0726072b052b271b071a051ba21a1b0b2a072a02170712072b571a5a072b052b071a051a1b0b2a072a0712072b571a5a072b052b071a051a1b0b2a072a0712092a672b571a5a1b2a672a072b052b2a1b071a05172a02170712072b5a0b571a5a1b2b052b2a1a051217072b571a5b0a5a1b2b2a1ba75
private theorem box30328_6_gram152_checked : box30328_6_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram151_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram152_run (by decide +kernel)

private def box30328_6_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram151_right.bind (run row30328Orientation.signs 32 0x762172a0215061a9a1729172a051502171b072a0a670217072b571a5a17597a2a672a0726072b052b271b071a051a1b071b072a092a6a2b572b5b1a5a072a152b052b071b251a05172a02170712072b571a5a672a152b251a051217072b571a5a152b251217072b571a5a152b251217072b571a5a152b251217072b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_6_gram153_run0 : Option (Grid 12) := box30328_6_gram153_run0Rows.map Grid.ofRows
private theorem box30328_6_gram153_run0_eq : (box30328_6_gram151_right.bind (run row30328Orientation.signs 32 0x762172a0215061a9a1729172a051502171b072a0a670217072b571a5a17597a2a672a0726072b052b271b071a051a1b071b072a092a6a2b572b5b1a5a072a152b052b071b251a05172a02170712072b571a5a672a152b251a051217072b571a5a152b251217072b571a5a152b251217072b571a5a152b251217072b5a0b571a5b0a5ba75)) = box30328_6_gram153_run0 := by decide +kernel

private def box30328_6_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram153_run0.bind (run row30328Orientation.signs 32 0x762172a0215061a9a1729172a051502171b072a0a670217072b571a5a17597a2a672a0726072b052b271b071a051a1b071b072a092a6a2b572b5b1a5a072a152b052b071))).map Grid.toRows)
private def box30328_6_gram153_run32 : Option (Grid 12) := box30328_6_gram153_run32Rows.map Grid.ofRows
private theorem box30328_6_gram153_run32_eq : (box30328_6_gram153_run0.bind (run row30328Orientation.signs 32 0x762172a0215061a9a1729172a051502171b072a0a670217072b571a5a17597a2a672a0726072b052b271b071a051a1b071b072a092a6a2b572b5b1a5a072a152b052b071)) = box30328_6_gram153_run32 := by decide +kernel

private def box30328_6_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram153_run32.bind (run row30328Orientation.signs 2 0x762172a0))).map Grid.toRows)
private def box30328_6_gram153_run64 : Option (Grid 12) := box30328_6_gram153_run64Rows.map Grid.ofRows
private theorem box30328_6_gram153_run64_eq : (box30328_6_gram153_run32.bind (run row30328Orientation.signs 2 0x762172a0)) = box30328_6_gram153_run64 := by decide +kernel

private theorem box30328_6_gram153_run : box30328_6_gram151_right.bind (run row30328Orientation.signs 66 0x762172a0215061a9a1729172a051502171b072a0a670217072b571a5a17597a2a672a0726072b052b271b071a051a1b071b072a092a6a2b572b5b1a5a072a152b052b071b251a05172a02170712072b571a5a672a152b251a051217072b571a5a152b251217072b571a5a152b251217072b571a5a152b251217072b5a0b571a5b0a5ba75) = box30328_6_gram153_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x762172a0215061a9a1729172a051502171b072a0a670217072b571a5a17597a2a672a0726072b052b271b071a051a1b071b072a092a6a2b572b5b1a5a072a152b052b071b251a05172a02170712072b571a5a672a152b251a051217072b571a5a152b251217072b571a5a152b251217072b571a5a152b251217072b5a0b571a5b0a5ba75 box30328_6_gram153_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x762172a0215061a9a1729172a051502171b072a0a670217072b571a5a17597a2a672a0726072b052b271b071a051a1b071b072a092a6a2b572b5b1a5a072a152b052b071 box30328_6_gram153_run32_eq (box30328_6_gram153_run64_eq))

def box30328_6_gram153 : Tree 12 := .close 66 0x762172a0215061a9a1729172a051502171b072a0a670217072b571a5a17597a2a672a0726072b052b271b071a051a1b071b072a092a6a2b572b5b1a5a072a152b052b071b251a05172a02170712072b571a5a672a152b251a051217072b571a5a152b251217072b571a5a152b251217072b571a5a152b251217072b5a0b571a5b0a5ba75
private theorem box30328_6_gram153_checked : box30328_6_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram151_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram153_run (by decide +kernel)

def box30328_6_gram151 : Tree 12 := .split 0 0x0 5 7 (-137124678549732) box30328_6_gram152 box30328_6_gram153
private theorem box30328_6_gram151_checked : box30328_6_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram149_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram151_run box30328_6_gram151_left_eq box30328_6_gram151_right_eq box30328_6_gram152_checked box30328_6_gram153_checked

def box30328_6_gram149 : Tree 12 := .split 9 0x72a0a051612072b571a5a152a052b2512150 0 7 (40359845613659) box30328_6_gram150 box30328_6_gram151
private theorem box30328_6_gram149_checked : box30328_6_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram147_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram149_run box30328_6_gram149_left_eq box30328_6_gram149_right_eq box30328_6_gram150_checked box30328_6_gram151_checked

def box30328_6_gram147 : Tree 12 := .split 1 0xba75 0 5 (181549328355761) box30328_6_gram148 box30328_6_gram149
private theorem box30328_6_gram147_checked : box30328_6_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram133_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram147_run box30328_6_gram147_left_eq box30328_6_gram147_right_eq box30328_6_gram148_checked box30328_6_gram149_checked

def box30328_6_gram133 : Tree 12 := .split 0 0x0 5 7 (-159776755304081) box30328_6_gram134 box30328_6_gram147
theorem box30328_6_gram133_checked : box30328_6_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram132_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram133_run box30328_6_gram133_left_eq box30328_6_gram133_right_eq box30328_6_gram134_checked box30328_6_gram147_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
