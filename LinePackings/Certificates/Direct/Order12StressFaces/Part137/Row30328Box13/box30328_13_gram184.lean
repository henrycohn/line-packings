module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_13_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram183_left.bind (run row30328Orientation.signs 6 0x71a572b5a1b571b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram184_run0 : Option (Grid 12) := box30328_13_gram184_run0Rows.map Grid.ofRows
private theorem box30328_13_gram184_run0_eq : (box30328_13_gram183_left.bind (run row30328Orientation.signs 6 0x71a572b5a1b571b5b2a5ba75)) = box30328_13_gram184_run0 := by decide +kernel

private theorem box30328_13_gram184_run : box30328_13_gram183_left.bind (run row30328Orientation.signs 6 0x71a572b5a1b571b5b2a5ba75) = box30328_13_gram184_run0 :=
  box30328_13_gram184_run0_eq

private def box30328_13_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram184_run0 0 0 0 5 (183152831718295) false).map Grid.toRows)
private def box30328_13_gram184_left : Option (Grid 12) := box30328_13_gram184_leftRows.map Grid.ofRows
private theorem box30328_13_gram184_left_eq : splitChild? row30328Orientation.signs box30328_13_gram184_run0 0 0 0 5 (183152831718295) false = box30328_13_gram184_left := by decide +kernel

private def box30328_13_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram184_run0 0 0 0 5 (183152831718295) true).map Grid.toRows)
private def box30328_13_gram184_right : Option (Grid 12) := box30328_13_gram184_rightRows.map Grid.ofRows
private theorem box30328_13_gram184_right_eq : splitChild? row30328Orientation.signs box30328_13_gram184_run0 0 0 0 5 (183152831718295) true = box30328_13_gram184_right := by decide +kernel

private def box30328_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram184_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_13_gram185_run0 : Option (Grid 12) := box30328_13_gram185_run0Rows.map Grid.ofRows
private theorem box30328_13_gram185_run0_eq : (box30328_13_gram184_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150)) = box30328_13_gram185_run0 := by decide +kernel

private theorem box30328_13_gram185_run : box30328_13_gram184_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150) = box30328_13_gram185_run0 :=
  box30328_13_gram185_run0_eq

private def box30328_13_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram185_run0 0 0 0 7 (43826215105809) false).map Grid.toRows)
private def box30328_13_gram185_left : Option (Grid 12) := box30328_13_gram185_leftRows.map Grid.ofRows
private theorem box30328_13_gram185_left_eq : splitChild? row30328Orientation.signs box30328_13_gram185_run0 0 0 0 7 (43826215105809) false = box30328_13_gram185_left := by decide +kernel

private def box30328_13_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram185_run0 0 0 0 7 (43826215105809) true).map Grid.toRows)
private def box30328_13_gram185_right : Option (Grid 12) := box30328_13_gram185_rightRows.map Grid.ofRows
private theorem box30328_13_gram185_right_eq : splitChild? row30328Orientation.signs box30328_13_gram185_run0 0 0 0 7 (43826215105809) true = box30328_13_gram185_right := by decide +kernel

private def box30328_13_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram185_left.bind (run row30328Orientation.signs 32 0xa2b1a1b021b0b2a0b1a0ba70b0a2a072a2b1a0b1b071a1b071b0b2a072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b271a051a1b072a0712072b571a5a172a072b052b27172a07120))).map Grid.toRows)
private def box30328_13_gram186_run0 : Option (Grid 12) := box30328_13_gram186_run0Rows.map Grid.ofRows
private theorem box30328_13_gram186_run0_eq : (box30328_13_gram185_left.bind (run row30328Orientation.signs 32 0xa2b1a1b021b0b2a0b1a0ba70b0a2a072a2b1a0b1b071a1b071b0b2a072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b271a051a1b072a0712072b571a5a172a072b052b27172a07120)) = box30328_13_gram186_run0 := by decide +kernel

private def box30328_13_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram186_run0.bind (run row30328Orientation.signs 17 0xa2b1a1b021b0b2a0b1a0ba70b0a2a072a2b1a0b1b071a1b071b0b2a072a0ba70a270))).map Grid.toRows)
private def box30328_13_gram186_run32 : Option (Grid 12) := box30328_13_gram186_run32Rows.map Grid.ofRows
private theorem box30328_13_gram186_run32_eq : (box30328_13_gram186_run0.bind (run row30328Orientation.signs 17 0xa2b1a1b021b0b2a0b1a0ba70b0a2a072a2b1a0b1b071a1b071b0b2a072a0ba70a270)) = box30328_13_gram186_run32 := by decide +kernel

private theorem box30328_13_gram186_run : box30328_13_gram185_left.bind (run row30328Orientation.signs 49 0xa2b1a1b021b0b2a0b1a0ba70b0a2a072a2b1a0b1b071a1b071b0b2a072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b271a051a1b072a0712072b571a5a172a072b052b27172a07120) = box30328_13_gram186_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0xa2b1a1b021b0b2a0b1a0ba70b0a2a072a2b1a0b1b071a1b071b0b2a072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b271a051a1b072a0712072b571a5a172a072b052b27172a07120 box30328_13_gram186_run0_eq (box30328_13_gram186_run32_eq)

def box30328_13_gram186 : Tree 12 := .close 49 0xa2b1a1b021b0b2a0b1a0ba70b0a2a072a2b1a0b1b071a1b071b0b2a072a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b072a0ba7072b571a5b0a5a172a072b052b271a051a1b072a0712072b571a5a172a072b052b27172a07120
private theorem box30328_13_gram186_checked : box30328_13_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram185_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram186_run (by decide +kernel)

private theorem box30328_13_gram187_run : box30328_13_gram185_right.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram185_right :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram185_right

private def box30328_13_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram185_right 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram187_left : Option (Grid 12) := box30328_13_gram187_leftRows.map Grid.ofRows
private theorem box30328_13_gram187_left_eq : splitChild? row30328Orientation.signs box30328_13_gram185_right 0 0 5 7 (-184436386170806) false = box30328_13_gram187_left := by decide +kernel

private def box30328_13_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram185_right 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram187_right : Option (Grid 12) := box30328_13_gram187_rightRows.map Grid.ofRows
private theorem box30328_13_gram187_right_eq : splitChild? row30328Orientation.signs box30328_13_gram185_right 0 0 5 7 (-184436386170806) true = box30328_13_gram187_right := by decide +kernel

private def box30328_13_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram187_left.bind (run row30328Orientation.signs 32 0x61a9a67291726172a0726072b05271b097a0b2a072a092a6a051a6b0a1b090a2a672a0726072b052b071a051ba21a1b071b0b2a072a092a6a672a072b052b271b071a051ba21a6b0a1b071b072a021ba72b571a5a0726072b052b271b071a051ba21a1b071b072a021ba71a5b0a5b0a2a072a051ba2172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram188_run0 : Option (Grid 12) := box30328_13_gram188_run0Rows.map Grid.ofRows
private theorem box30328_13_gram188_run0_eq : (box30328_13_gram187_left.bind (run row30328Orientation.signs 32 0x61a9a67291726172a0726072b05271b097a0b2a072a092a6a051a6b0a1b090a2a672a0726072b052b071a051ba21a1b071b0b2a072a092a6a672a072b052b271b071a051ba21a6b0a1b071b072a021ba72b571a5a0726072b052b271b071a051ba21a1b071b072a021ba71a5b0a5b0a2a072a051ba2172b5a1b5b2a5ba75)) = box30328_13_gram188_run0 := by decide +kernel

private def box30328_13_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram188_run0.bind (run row30328Orientation.signs 31 0x61a9a67291726172a0726072b05271b097a0b2a072a092a6a051a6b0a1b090a2a672a0726072b052b071a051ba21a1b071b0b2a072a092a6a672a072b052))).map Grid.toRows)
private def box30328_13_gram188_run32 : Option (Grid 12) := box30328_13_gram188_run32Rows.map Grid.ofRows
private theorem box30328_13_gram188_run32_eq : (box30328_13_gram188_run0.bind (run row30328Orientation.signs 31 0x61a9a67291726172a0726072b05271b097a0b2a072a092a6a051a6b0a1b090a2a672a0726072b052b071a051ba21a1b071b0b2a072a092a6a672a072b052)) = box30328_13_gram188_run32 := by decide +kernel

private theorem box30328_13_gram188_run : box30328_13_gram187_left.bind (run row30328Orientation.signs 63 0x61a9a67291726172a0726072b05271b097a0b2a072a092a6a051a6b0a1b090a2a672a0726072b052b071a051ba21a1b071b0b2a072a092a6a672a072b052b271b071a051ba21a6b0a1b071b072a021ba72b571a5a0726072b052b271b071a051ba21a1b071b072a021ba71a5b0a5b0a2a072a051ba2172b5a1b5b2a5ba75) = box30328_13_gram188_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x61a9a67291726172a0726072b05271b097a0b2a072a092a6a051a6b0a1b090a2a672a0726072b052b071a051ba21a1b071b0b2a072a092a6a672a072b052b271b071a051ba21a6b0a1b071b072a021ba72b571a5a0726072b052b271b071a051ba21a1b071b072a021ba71a5b0a5b0a2a072a051ba2172b5a1b5b2a5ba75 box30328_13_gram188_run0_eq (box30328_13_gram188_run32_eq)

private def box30328_13_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram188_run32 0 0 0 5 (171542280333921) false).map Grid.toRows)
private def box30328_13_gram188_left : Option (Grid 12) := box30328_13_gram188_leftRows.map Grid.ofRows
private theorem box30328_13_gram188_left_eq : splitChild? row30328Orientation.signs box30328_13_gram188_run32 0 0 0 5 (171542280333921) false = box30328_13_gram188_left := by decide +kernel

private def box30328_13_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram188_run32 0 0 0 5 (171542280333921) true).map Grid.toRows)
private def box30328_13_gram188_right : Option (Grid 12) := box30328_13_gram188_rightRows.map Grid.ofRows
private theorem box30328_13_gram188_right_eq : splitChild? row30328Orientation.signs box30328_13_gram188_run32 0 0 0 5 (171542280333921) true = box30328_13_gram188_right := by decide +kernel

private def box30328_13_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram188_left.bind (run row30328Orientation.signs 13 0x61a991726172a6b076b0a1b072a0ba70a270b170b052a0512150))).map Grid.toRows)
private def box30328_13_gram189_run0 : Option (Grid 12) := box30328_13_gram189_run0Rows.map Grid.ofRows
private theorem box30328_13_gram189_run0_eq : (box30328_13_gram188_left.bind (run row30328Orientation.signs 13 0x61a991726172a6b076b0a1b072a0ba70a270b170b052a0512150)) = box30328_13_gram189_run0 := by decide +kernel

private theorem box30328_13_gram189_run : box30328_13_gram188_left.bind (run row30328Orientation.signs 13 0x61a991726172a6b076b0a1b072a0ba70a270b170b052a0512150) = box30328_13_gram189_run0 :=
  box30328_13_gram189_run0_eq

def box30328_13_gram189 : Tree 12 := .close 13 0x61a991726172a6b076b0a1b072a0ba70a270b170b052a0512150
private theorem box30328_13_gram189_checked : box30328_13_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram188_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram189_run (by decide +kernel)

private def box30328_13_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram188_right.bind (run row30328Orientation.signs 15 0x61a9a672a172917261727152a2b1b27172617621a6b0a1b072a0ba502150))).map Grid.toRows)
private def box30328_13_gram190_run0 : Option (Grid 12) := box30328_13_gram190_run0Rows.map Grid.ofRows
private theorem box30328_13_gram190_run0_eq : (box30328_13_gram188_right.bind (run row30328Orientation.signs 15 0x61a9a672a172917261727152a2b1b27172617621a6b0a1b072a0ba502150)) = box30328_13_gram190_run0 := by decide +kernel

private theorem box30328_13_gram190_run : box30328_13_gram188_right.bind (run row30328Orientation.signs 15 0x61a9a672a172917261727152a2b1b27172617621a6b0a1b072a0ba502150) = box30328_13_gram190_run0 :=
  box30328_13_gram190_run0_eq

def box30328_13_gram190 : Tree 12 := .close 15 0x61a9a672a172917261727152a2b1b27172617621a6b0a1b072a0ba502150
private theorem box30328_13_gram190_checked : box30328_13_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram188_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram190_run (by decide +kernel)

def box30328_13_gram188 : Tree 12 := .split 63 0x61a9a67291726172a0726072b05271b097a0b2a072a092a6a051a6b0a1b090a2a672a0726072b052b071a051ba21a1b071b0b2a072a092a6a672a072b052b271b071a051ba21a6b0a1b071b072a021ba72b571a5a0726072b052b271b071a051ba21a1b071b072a021ba71a5b0a5b0a2a072a051ba2172b5a1b5b2a5ba75 0 5 (171542280333921) box30328_13_gram189 box30328_13_gram190
private theorem box30328_13_gram188_checked : box30328_13_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram187_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram188_run box30328_13_gram188_left_eq box30328_13_gram188_right_eq box30328_13_gram189_checked box30328_13_gram190_checked

private def box30328_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram187_right.bind (run row30328Orientation.signs 32 0x61a9a67291726172a6b076b0a1b097a072a0ba7090a2a0726072b052b271b071a051a1b071b072a0a270217092a672b571a5a672a072b052a051a1b0b2a072a0a072b052b071a051712072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_13_gram191_run0 : Option (Grid 12) := box30328_13_gram191_run0Rows.map Grid.ofRows
private theorem box30328_13_gram191_run0_eq : (box30328_13_gram187_right.bind (run row30328Orientation.signs 32 0x61a9a67291726172a6b076b0a1b097a072a0ba7090a2a0726072b052b271b071a051a1b071b072a0a270217092a672b571a5a672a072b052a051a1b0b2a072a0a072b052b071a051712072b5a1b5b2a571a5b0a5ba75)) = box30328_13_gram191_run0 := by decide +kernel

private def box30328_13_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram191_run0.bind (run row30328Orientation.signs 11 0x61a9a67291726172a6b076b0a1b097a072a0ba7090a2))).map Grid.toRows)
private def box30328_13_gram191_run32 : Option (Grid 12) := box30328_13_gram191_run32Rows.map Grid.ofRows
private theorem box30328_13_gram191_run32_eq : (box30328_13_gram191_run0.bind (run row30328Orientation.signs 11 0x61a9a67291726172a6b076b0a1b097a072a0ba7090a2)) = box30328_13_gram191_run32 := by decide +kernel

private theorem box30328_13_gram191_run : box30328_13_gram187_right.bind (run row30328Orientation.signs 43 0x61a9a67291726172a6b076b0a1b097a072a0ba7090a2a0726072b052b271b071a051a1b071b072a0a270217092a672b571a5a672a072b052a051a1b0b2a072a0a072b052b071a051712072b5a1b5b2a571a5b0a5ba75) = box30328_13_gram191_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x61a9a67291726172a6b076b0a1b097a072a0ba7090a2a0726072b052b271b071a051a1b071b072a0a270217092a672b571a5a672a072b052a051a1b0b2a072a0a072b052b071a051712072b5a1b5b2a571a5b0a5ba75 box30328_13_gram191_run0_eq (box30328_13_gram191_run32_eq)

def box30328_13_gram191 : Tree 12 := .close 43 0x61a9a67291726172a6b076b0a1b097a072a0ba7090a2a0726072b052b271b071a051a1b071b072a0a270217092a672b571a5a672a072b052a051a1b0b2a072a0a072b052b071a051712072b5a1b5b2a571a5b0a5ba75
private theorem box30328_13_gram191_checked : box30328_13_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram187_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram191_run (by decide +kernel)

def box30328_13_gram187 : Tree 12 := .split 0 0x0 5 7 (-184436386170806) box30328_13_gram188 box30328_13_gram191
private theorem box30328_13_gram187_checked : box30328_13_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram185_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram187_run box30328_13_gram187_left_eq box30328_13_gram187_right_eq box30328_13_gram188_checked box30328_13_gram191_checked

def box30328_13_gram185 : Tree 12 := .split 5 0xa0b5b0a5b052a0512150 0 7 (43826215105809) box30328_13_gram186 box30328_13_gram187
private theorem box30328_13_gram185_checked : box30328_13_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram184_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram185_run box30328_13_gram185_left_eq box30328_13_gram185_right_eq box30328_13_gram186_checked box30328_13_gram187_checked

private def box30328_13_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram184_right.bind (run row30328Orientation.signs 7 0xa051a0b5a1b2b052b2a1ba212150))).map Grid.toRows)
private def box30328_13_gram192_run0 : Option (Grid 12) := box30328_13_gram192_run0Rows.map Grid.ofRows
private theorem box30328_13_gram192_run0_eq : (box30328_13_gram184_right.bind (run row30328Orientation.signs 7 0xa051a0b5a1b2b052b2a1ba212150)) = box30328_13_gram192_run0 := by decide +kernel

private theorem box30328_13_gram192_run : box30328_13_gram184_right.bind (run row30328Orientation.signs 7 0xa051a0b5a1b2b052b2a1ba212150) = box30328_13_gram192_run0 :=
  box30328_13_gram192_run0_eq

private def box30328_13_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram192_run0 0 0 0 7 (43826215105809) false).map Grid.toRows)
private def box30328_13_gram192_left : Option (Grid 12) := box30328_13_gram192_leftRows.map Grid.ofRows
private theorem box30328_13_gram192_left_eq : splitChild? row30328Orientation.signs box30328_13_gram192_run0 0 0 0 7 (43826215105809) false = box30328_13_gram192_left := by decide +kernel

private def box30328_13_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram192_run0 0 0 0 7 (43826215105809) true).map Grid.toRows)
private def box30328_13_gram192_right : Option (Grid 12) := box30328_13_gram192_rightRows.map Grid.ofRows
private theorem box30328_13_gram192_right_eq : splitChild? row30328Orientation.signs box30328_13_gram192_run0 0 0 0 7 (43826215105809) true = box30328_13_gram192_right := by decide +kernel

private def box30328_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram192_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_13_gram193_run0 : Option (Grid 12) := box30328_13_gram193_run0Rows.map Grid.ofRows
private theorem box30328_13_gram193_run0_eq : (box30328_13_gram192_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_13_gram193_run0 := by decide +kernel

private theorem box30328_13_gram193_run : box30328_13_gram192_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_13_gram193_run0 :=
  box30328_13_gram193_run0_eq

private def box30328_13_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram193_run0 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram193_left : Option (Grid 12) := box30328_13_gram193_leftRows.map Grid.ofRows
private theorem box30328_13_gram193_left_eq : splitChild? row30328Orientation.signs box30328_13_gram193_run0 0 0 5 7 (-184436386170806) false = box30328_13_gram193_left := by decide +kernel

private def box30328_13_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram193_run0 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram193_right : Option (Grid 12) := box30328_13_gram193_rightRows.map Grid.ofRows
private theorem box30328_13_gram193_right_eq : splitChild? row30328Orientation.signs box30328_13_gram193_run0 0 0 5 7 (-184436386170806) true = box30328_13_gram193_right := by decide +kernel

private def box30328_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram193_left.bind (run row30328Orientation.signs 32 0x76b0761061a971a2b0a2a672917261726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a090a792a6b1a2b0a290a2a672a172a0726072a2b1a0b1b271b071ba21a1b021707120721021ba92a672b571a5b0a2a672a172a072b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_13_gram194_run0 : Option (Grid 12) := box30328_13_gram194_run0Rows.map Grid.ofRows
private theorem box30328_13_gram194_run0_eq : (box30328_13_gram193_left.bind (run row30328Orientation.signs 32 0x76b0761061a971a2b0a2a672917261726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a090a792a6b1a2b0a290a2a672a172a0726072a2b1a0b1b271b071ba21a1b021707120721021ba92a672b571a5b0a2a672a172a072b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75)) = box30328_13_gram194_run0 := by decide +kernel

private def box30328_13_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram194_run0.bind (run row30328Orientation.signs 27 0x76b0761061a971a2b0a2a672917261726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a090a792a6b1a2b0a290a2a672a172))).map Grid.toRows)
private def box30328_13_gram194_run32 : Option (Grid 12) := box30328_13_gram194_run32Rows.map Grid.ofRows
private theorem box30328_13_gram194_run32_eq : (box30328_13_gram194_run0.bind (run row30328Orientation.signs 27 0x76b0761061a971a2b0a2a672917261726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a090a792a6b1a2b0a290a2a672a172)) = box30328_13_gram194_run32 := by decide +kernel

private theorem box30328_13_gram194_run : box30328_13_gram193_left.bind (run row30328Orientation.signs 59 0x76b0761061a971a2b0a2a672917261726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a090a792a6b1a2b0a290a2a672a172a0726072a2b1a0b1b271b071ba21a1b021707120721021ba92a672b571a5b0a2a672a172a072b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75) = box30328_13_gram194_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x76b0761061a971a2b0a2a672917261726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a090a792a6b1a2b0a290a2a672a172a0726072a2b1a0b1b271b071ba21a1b021707120721021ba92a672b571a5b0a2a672a172a072b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75 box30328_13_gram194_run0_eq (box30328_13_gram194_run32_eq)

def box30328_13_gram194 : Tree 12 := .close 59 0x76b0761061a971a2b0a2a672917261726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a090a792a6b1a2b0a290a2a672a172a0726072a2b1a0b1b271b071ba21a1b021707120721021ba92a672b571a5b0a2a672a172a072b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75
private theorem box30328_13_gram194_checked : box30328_13_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram193_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram194_run (by decide +kernel)

private def box30328_13_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram193_right.bind (run row30328Orientation.signs 32 0x10b7b1a571a2a172b052a2b172b1b2717251ba21a1b071b0b170217021ba72b571a2a172a0727152b052a2b172b1b271b0717251a051ba212170712021ba72b571a5a172b2717120721021ba72b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_13_gram195_run0 : Option (Grid 12) := box30328_13_gram195_run0Rows.map Grid.ofRows
private theorem box30328_13_gram195_run0_eq : (box30328_13_gram193_right.bind (run row30328Orientation.signs 32 0x10b7b1a571a2a172b052a2b172b1b2717251ba21a1b071b0b170217021ba72b571a2a172a0727152b052a2b172b1b271b0717251a051ba212170712021ba72b571a5a172b2717120721021ba72b5a1b5b2a571a5b0a5ba75)) = box30328_13_gram195_run0 := by decide +kernel

private def box30328_13_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram195_run0.bind (run row30328Orientation.signs 12 0x10b7b1a571a2a172b052a2b172b1b2717251ba21a1b071b0))).map Grid.toRows)
private def box30328_13_gram195_run32 : Option (Grid 12) := box30328_13_gram195_run32Rows.map Grid.ofRows
private theorem box30328_13_gram195_run32_eq : (box30328_13_gram195_run0.bind (run row30328Orientation.signs 12 0x10b7b1a571a2a172b052a2b172b1b2717251ba21a1b071b0)) = box30328_13_gram195_run32 := by decide +kernel

private theorem box30328_13_gram195_run : box30328_13_gram193_right.bind (run row30328Orientation.signs 44 0x10b7b1a571a2a172b052a2b172b1b2717251ba21a1b071b0b170217021ba72b571a2a172a0727152b052a2b172b1b271b0717251a051ba212170712021ba72b571a5a172b2717120721021ba72b5a1b5b2a571a5b0a5ba75) = box30328_13_gram195_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x10b7b1a571a2a172b052a2b172b1b2717251ba21a1b071b0b170217021ba72b571a2a172a0727152b052a2b172b1b271b0717251a051ba212170712021ba72b571a5a172b2717120721021ba72b5a1b5b2a571a5b0a5ba75 box30328_13_gram195_run0_eq (box30328_13_gram195_run32_eq)

def box30328_13_gram195 : Tree 12 := .close 44 0x10b7b1a571a2a172b052a2b172b1b2717251ba21a1b071b0b170217021ba72b571a2a172a0727152b052a2b172b1b271b0717251a051ba212170712021ba72b571a5a172b2717120721021ba72b5a1b5b2a571a5b0a5ba75
private theorem box30328_13_gram195_checked : box30328_13_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram193_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram195_run (by decide +kernel)

def box30328_13_gram193 : Tree 12 := .split 1 0x72a0 5 7 (-184436386170806) box30328_13_gram194 box30328_13_gram195
private theorem box30328_13_gram193_checked : box30328_13_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram192_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram193_run box30328_13_gram193_left_eq box30328_13_gram193_right_eq box30328_13_gram194_checked box30328_13_gram195_checked

private theorem box30328_13_gram196_run : box30328_13_gram192_right.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram192_right :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram192_right

private def box30328_13_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram192_right 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram196_left : Option (Grid 12) := box30328_13_gram196_leftRows.map Grid.ofRows
private theorem box30328_13_gram196_left_eq : splitChild? row30328Orientation.signs box30328_13_gram192_right 0 0 5 7 (-184436386170806) false = box30328_13_gram196_left := by decide +kernel

private def box30328_13_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram192_right 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram196_right : Option (Grid 12) := box30328_13_gram196_rightRows.map Grid.ofRows
private theorem box30328_13_gram196_right_eq : splitChild? row30328Orientation.signs box30328_13_gram192_right 0 0 5 7 (-184436386170806) true = box30328_13_gram196_right := by decide +kernel

private def box30328_13_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram196_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram197_run0 : Option (Grid 12) := box30328_13_gram197_run0Rows.map Grid.ofRows
private theorem box30328_13_gram197_run0_eq : (box30328_13_gram196_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram197_run0 := by decide +kernel

private theorem box30328_13_gram197_run : box30328_13_gram196_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram197_run0 :=
  box30328_13_gram197_run0_eq

def box30328_13_gram197 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram197_checked : box30328_13_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram196_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram197_run (by decide +kernel)

private def box30328_13_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram196_right.bind (run row30328Orientation.signs 32 0x21ba92a6b1a53172a0726072b052b071a051ba21a6b0a1b071b0b2a072a0327021ba6372a0726072b052b071a051ba21a1b071b0b2a072a03270a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051ba21a1b071b0b2a072a0217072b571a5b0a2a072b071a051a1b0b2a072a0712021ba72b571a5b0a2a072b071a051a1b0b2a072a072b5a0b571a5b0a2a072a0b1a051a1b0b2a0b071a0517120721021ba72b5a0b571a5b0a5a1b2b052b2a121baa1b5ba75))).map Grid.toRows)
private def box30328_13_gram198_run0 : Option (Grid 12) := box30328_13_gram198_run0Rows.map Grid.ofRows
private theorem box30328_13_gram198_run0_eq : (box30328_13_gram196_right.bind (run row30328Orientation.signs 32 0x21ba92a6b1a53172a0726072b052b071a051ba21a6b0a1b071b0b2a072a0327021ba6372a0726072b052b071a051ba21a1b071b0b2a072a03270a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051ba21a1b071b0b2a072a0217072b571a5b0a2a072b071a051a1b0b2a072a0712021ba72b571a5b0a2a072b071a051a1b0b2a072a072b5a0b571a5b0a2a072a0b1a051a1b0b2a0b071a0517120721021ba72b5a0b571a5b0a5a1b2b052b2a121baa1b5ba75)) = box30328_13_gram198_run0 := by decide +kernel

private def box30328_13_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram198_run0.bind (run row30328Orientation.signs 32 0x21ba92a6b1a53172a0726072b052b071a051ba21a6b0a1b071b0b2a072a0327021ba6372a0726072b052b071a051ba21a1b071b0b2a072a03270a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051ba21a1b071b0b2a072a0217072b571a5b0a2a072b071a051a1b0b2a072a0712021ba72b5))).map Grid.toRows)
private def box30328_13_gram198_run32 : Option (Grid 12) := box30328_13_gram198_run32Rows.map Grid.ofRows
private theorem box30328_13_gram198_run32_eq : (box30328_13_gram198_run0.bind (run row30328Orientation.signs 32 0x21ba92a6b1a53172a0726072b052b071a051ba21a6b0a1b071b0b2a072a0327021ba6372a0726072b052b071a051ba21a1b071b0b2a072a03270a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051ba21a1b071b0b2a072a0217072b571a5b0a2a072b071a051a1b0b2a072a0712021ba72b5)) = box30328_13_gram198_run32 := by decide +kernel

private def box30328_13_gram198_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram198_run32.bind (run row30328Orientation.signs 32 0x21ba92a6b1a53172a0726072b052b071a051ba21a6b0a1b071b0b2a072a0327021ba6372a0726072b052b071a051ba21a1b071b0b2a072a03270a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a0))).map Grid.toRows)
private def box30328_13_gram198_run64 : Option (Grid 12) := box30328_13_gram198_run64Rows.map Grid.ofRows
private theorem box30328_13_gram198_run64_eq : (box30328_13_gram198_run32.bind (run row30328Orientation.signs 32 0x21ba92a6b1a53172a0726072b052b071a051ba21a6b0a1b071b0b2a072a0327021ba6372a0726072b052b071a051ba21a1b071b0b2a072a03270a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a0)) = box30328_13_gram198_run64 := by decide +kernel

private def box30328_13_gram198_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram198_run64.bind (run row30328Orientation.signs 14 0x21ba92a6b1a53172a0726072b052b071a051ba21a6b0a1b071b0b2a0))).map Grid.toRows)
private def box30328_13_gram198_run96 : Option (Grid 12) := box30328_13_gram198_run96Rows.map Grid.ofRows
private theorem box30328_13_gram198_run96_eq : (box30328_13_gram198_run64.bind (run row30328Orientation.signs 14 0x21ba92a6b1a53172a0726072b052b071a051ba21a6b0a1b071b0b2a0)) = box30328_13_gram198_run96 := by decide +kernel

private theorem box30328_13_gram198_run : box30328_13_gram196_right.bind (run row30328Orientation.signs 110 0x21ba92a6b1a53172a0726072b052b071a051ba21a6b0a1b071b0b2a072a0327021ba6372a0726072b052b071a051ba21a1b071b0b2a072a03270a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051ba21a1b071b0b2a072a0217072b571a5b0a2a072b071a051a1b0b2a072a0712021ba72b571a5b0a2a072b071a051a1b0b2a072a072b5a0b571a5b0a2a072a0b1a051a1b0b2a0b071a0517120721021ba72b5a0b571a5b0a5a1b2b052b2a121baa1b5ba75) = box30328_13_gram198_run96 :=
  run_from_eq row30328Orientation.signs 32 78 0x21ba92a6b1a53172a0726072b052b071a051ba21a6b0a1b071b0b2a072a0327021ba6372a0726072b052b071a051ba21a1b071b0b2a072a03270a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051ba21a1b071b0b2a072a0217072b571a5b0a2a072b071a051a1b0b2a072a0712021ba72b571a5b0a2a072b071a051a1b0b2a072a072b5a0b571a5b0a2a072a0b1a051a1b0b2a0b071a0517120721021ba72b5a0b571a5b0a5a1b2b052b2a121baa1b5ba75 box30328_13_gram198_run0_eq (run_from_eq row30328Orientation.signs 32 46 0x21ba92a6b1a53172a0726072b052b071a051ba21a6b0a1b071b0b2a072a0327021ba6372a0726072b052b071a051ba21a1b071b0b2a072a03270a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051ba21a1b071b0b2a072a0217072b571a5b0a2a072b071a051a1b0b2a072a0712021ba72b5 box30328_13_gram198_run32_eq (run_from_eq row30328Orientation.signs 32 14 0x21ba92a6b1a53172a0726072b052b071a051ba21a6b0a1b071b0b2a072a0327021ba6372a0726072b052b071a051ba21a1b071b0b2a072a03270a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a0 box30328_13_gram198_run64_eq (box30328_13_gram198_run96_eq)))

private def box30328_13_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram198_run96 0 0 0 5 (194763383102669) false).map Grid.toRows)
private def box30328_13_gram198_left : Option (Grid 12) := box30328_13_gram198_leftRows.map Grid.ofRows
private theorem box30328_13_gram198_left_eq : splitChild? row30328Orientation.signs box30328_13_gram198_run96 0 0 0 5 (194763383102669) false = box30328_13_gram198_left := by decide +kernel

private def box30328_13_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram198_run96 0 0 0 5 (194763383102669) true).map Grid.toRows)
private def box30328_13_gram198_right : Option (Grid 12) := box30328_13_gram198_rightRows.map Grid.ofRows
private theorem box30328_13_gram198_right_eq : splitChild? row30328Orientation.signs box30328_13_gram198_run96 0 0 0 5 (194763383102669) true = box30328_13_gram198_right := by decide +kernel

private def box30328_13_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram198_left.bind (run row30328Orientation.signs 32 0x10b7b1a271a2b0a2a1727162a2b1b2617261a051a1b0b2a072a061a9b1a5a672a17291726172a072b052b271b071a051ba21a6b0a1b071b072a092a6a2b5b1a597a2a672b052a2b1b071a051ba21a1b071b0b2a02150))).map Grid.toRows)
private def box30328_13_gram199_run0 : Option (Grid 12) := box30328_13_gram199_run0Rows.map Grid.ofRows
private theorem box30328_13_gram199_run0_eq : (box30328_13_gram198_left.bind (run row30328Orientation.signs 32 0x10b7b1a271a2b0a2a1727162a2b1b2617261a051a1b0b2a072a061a9b1a5a672a17291726172a072b052b271b071a051ba21a6b0a1b071b072a092a6a2b5b1a597a2a672b052a2b1b071a051ba21a1b071b0b2a02150)) = box30328_13_gram199_run0 := by decide +kernel

private def box30328_13_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram199_run0.bind (run row30328Orientation.signs 11 0x10b7b1a271a2b0a2a1727162a2b1b2617261a051a1b0))).map Grid.toRows)
private def box30328_13_gram199_run32 : Option (Grid 12) := box30328_13_gram199_run32Rows.map Grid.ofRows
private theorem box30328_13_gram199_run32_eq : (box30328_13_gram199_run0.bind (run row30328Orientation.signs 11 0x10b7b1a271a2b0a2a1727162a2b1b2617261a051a1b0)) = box30328_13_gram199_run32 := by decide +kernel

private theorem box30328_13_gram199_run : box30328_13_gram198_left.bind (run row30328Orientation.signs 43 0x10b7b1a271a2b0a2a1727162a2b1b2617261a051a1b0b2a072a061a9b1a5a672a17291726172a072b052b271b071a051ba21a6b0a1b071b072a092a6a2b5b1a597a2a672b052a2b1b071a051ba21a1b071b0b2a02150) = box30328_13_gram199_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x10b7b1a271a2b0a2a1727162a2b1b2617261a051a1b0b2a072a061a9b1a5a672a17291726172a072b052b271b071a051ba21a6b0a1b071b072a092a6a2b5b1a597a2a672b052a2b1b071a051ba21a1b071b0b2a02150 box30328_13_gram199_run0_eq (box30328_13_gram199_run32_eq)

def box30328_13_gram199 : Tree 12 := .close 43 0x10b7b1a271a2b0a2a1727162a2b1b2617261a051a1b0b2a072a061a9b1a5a672a17291726172a072b052b271b071a051ba21a6b0a1b071b072a092a6a2b5b1a597a2a672b052a2b1b071a051ba21a1b071b0b2a02150
private theorem box30328_13_gram199_checked : box30328_13_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram198_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram199_run (by decide +kernel)

private def box30328_13_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram198_right.bind (run row30328Orientation.signs 32 0x918498a291a281a2a832a821a1b082a0327082b692762176a2b5a0b5b0a581948073a8538753865397a271a2b0a2a372917281727152a0b1b271927172617251ba21a1b071b082a06370327065206510531021ba61a963b8a8b731b782b680b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17291726072715272b1a0b1b2717251ba21a6b0a1b063703270b310531021ba63b892a6a2b5a0b5b1a5b0a58673875397a2b3a2b0a2a672a372a1726172317260727152a2b1b2717251a051ba21a6b0a1b071b0b37063705370327021505310))).map Grid.toRows)
private def box30328_13_gram200_run0 : Option (Grid 12) := box30328_13_gram200_run0Rows.map Grid.ofRows
private theorem box30328_13_gram200_run0_eq : (box30328_13_gram198_right.bind (run row30328Orientation.signs 32 0x918498a291a281a2a832a821a1b082a0327082b692762176a2b5a0b5b0a581948073a8538753865397a271a2b0a2a372917281727152a0b1b271927172617251ba21a1b071b082a06370327065206510531021ba61a963b8a8b731b782b680b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17291726072715272b1a0b1b2717251ba21a6b0a1b063703270b310531021ba63b892a6a2b5a0b5b1a5b0a58673875397a2b3a2b0a2a672a372a1726172317260727152a2b1b2717251a051ba21a6b0a1b071b0b37063705370327021505310)) = box30328_13_gram200_run0 := by decide +kernel

private def box30328_13_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram200_run0.bind (run row30328Orientation.signs 32 0x918498a291a281a2a832a821a1b082a0327082b692762176a2b5a0b5b0a581948073a8538753865397a271a2b0a2a372917281727152a0b1b271927172617251ba21a1b071b082a06370327065206510531021ba61a963b8a8b731b782b680b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17291726072715272b1a0b1b2717251ba21a6b0a1b063703270b310531021ba))).map Grid.toRows)
private def box30328_13_gram200_run32 : Option (Grid 12) := box30328_13_gram200_run32Rows.map Grid.ofRows
private theorem box30328_13_gram200_run32_eq : (box30328_13_gram200_run0.bind (run row30328Orientation.signs 32 0x918498a291a281a2a832a821a1b082a0327082b692762176a2b5a0b5b0a581948073a8538753865397a271a2b0a2a372917281727152a0b1b271927172617251ba21a1b071b082a06370327065206510531021ba61a963b8a8b731b782b680b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17291726072715272b1a0b1b2717251ba21a6b0a1b063703270b310531021ba)) = box30328_13_gram200_run32 := by decide +kernel

private def box30328_13_gram200_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram200_run32.bind (run row30328Orientation.signs 32 0x918498a291a281a2a832a821a1b082a0327082b692762176a2b5a0b5b0a581948073a8538753865397a271a2b0a2a372917281727152a0b1b271927172617251ba21a1b071b082a06370327065206510531021ba61a963b8a8b731b782b6))).map Grid.toRows)
private def box30328_13_gram200_run64 : Option (Grid 12) := box30328_13_gram200_run64Rows.map Grid.ofRows
private theorem box30328_13_gram200_run64_eq : (box30328_13_gram200_run32.bind (run row30328Orientation.signs 32 0x918498a291a281a2a832a821a1b082a0327082b692762176a2b5a0b5b0a581948073a8538753865397a271a2b0a2a372917281727152a0b1b271927172617251ba21a1b071b082a06370327065206510531021ba61a963b8a8b731b782b6)) = box30328_13_gram200_run64 := by decide +kernel

private def box30328_13_gram200_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram200_run64.bind (run row30328Orientation.signs 15 0x918498a291a281a2a832a821a1b082a0327082b692762176a2b5a0b5b0a5))).map Grid.toRows)
private def box30328_13_gram200_run96 : Option (Grid 12) := box30328_13_gram200_run96Rows.map Grid.ofRows
private theorem box30328_13_gram200_run96_eq : (box30328_13_gram200_run64.bind (run row30328Orientation.signs 15 0x918498a291a281a2a832a821a1b082a0327082b692762176a2b5a0b5b0a5)) = box30328_13_gram200_run96 := by decide +kernel

private theorem box30328_13_gram200_run : box30328_13_gram198_right.bind (run row30328Orientation.signs 111 0x918498a291a281a2a832a821a1b082a0327082b692762176a2b5a0b5b0a581948073a8538753865397a271a2b0a2a372917281727152a0b1b271927172617251ba21a1b071b082a06370327065206510531021ba61a963b8a8b731b782b680b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17291726072715272b1a0b1b2717251ba21a6b0a1b063703270b310531021ba63b892a6a2b5a0b5b1a5b0a58673875397a2b3a2b0a2a672a372a1726172317260727152a2b1b2717251a051ba21a6b0a1b071b0b37063705370327021505310) = box30328_13_gram200_run96 :=
  run_from_eq row30328Orientation.signs 32 79 0x918498a291a281a2a832a821a1b082a0327082b692762176a2b5a0b5b0a581948073a8538753865397a271a2b0a2a372917281727152a0b1b271927172617251ba21a1b071b082a06370327065206510531021ba61a963b8a8b731b782b680b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17291726072715272b1a0b1b2717251ba21a6b0a1b063703270b310531021ba63b892a6a2b5a0b5b1a5b0a58673875397a2b3a2b0a2a672a372a1726172317260727152a2b1b2717251a051ba21a6b0a1b071b0b37063705370327021505310 box30328_13_gram200_run0_eq (run_from_eq row30328Orientation.signs 32 47 0x918498a291a281a2a832a821a1b082a0327082b692762176a2b5a0b5b0a581948073a8538753865397a271a2b0a2a372917281727152a0b1b271927172617251ba21a1b071b082a06370327065206510531021ba61a963b8a8b731b782b680b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17291726072715272b1a0b1b2717251ba21a6b0a1b063703270b310531021ba box30328_13_gram200_run32_eq (run_from_eq row30328Orientation.signs 32 15 0x918498a291a281a2a832a821a1b082a0327082b692762176a2b5a0b5b0a581948073a8538753865397a271a2b0a2a372917281727152a0b1b271927172617251ba21a1b071b082a06370327065206510531021ba61a963b8a8b731b782b6 box30328_13_gram200_run64_eq (box30328_13_gram200_run96_eq)))

def box30328_13_gram200 : Tree 12 := .close 111 0x918498a291a281a2a832a821a1b082a0327082b692762176a2b5a0b5b0a581948073a8538753865397a271a2b0a2a372917281727152a0b1b271927172617251ba21a1b071b082a06370327065206510531021ba61a963b8a8b731b782b680b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17291726072715272b1a0b1b2717251ba21a6b0a1b063703270b310531021ba63b892a6a2b5a0b5b1a5b0a58673875397a2b3a2b0a2a672a372a1726172317260727152a2b1b2717251a051ba21a6b0a1b071b0b37063705370327021505310
private theorem box30328_13_gram200_checked : box30328_13_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram198_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram200_run (by decide +kernel)

def box30328_13_gram198 : Tree 12 := .split 110 0x21ba92a6b1a53172a0726072b052b071a051ba21a6b0a1b071b0b2a072a0327021ba6372a0726072b052b071a051ba21a1b071b0b2a072a03270a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051ba21a1b071b0b2a072a0217072b571a5b0a2a072b071a051a1b0b2a072a0712021ba72b571a5b0a2a072b071a051a1b0b2a072a072b5a0b571a5b0a2a072a0b1a051a1b0b2a0b071a0517120721021ba72b5a0b571a5b0a5a1b2b052b2a121baa1b5ba75 0 5 (194763383102669) box30328_13_gram199 box30328_13_gram200
private theorem box30328_13_gram198_checked : box30328_13_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram196_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram198_run box30328_13_gram198_left_eq box30328_13_gram198_right_eq box30328_13_gram199_checked box30328_13_gram200_checked

def box30328_13_gram196 : Tree 12 := .split 0 0x0 5 7 (-184436386170806) box30328_13_gram197 box30328_13_gram198
private theorem box30328_13_gram196_checked : box30328_13_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram192_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram196_run box30328_13_gram196_left_eq box30328_13_gram196_right_eq box30328_13_gram197_checked box30328_13_gram198_checked

def box30328_13_gram192 : Tree 12 := .split 7 0xa051a0b5a1b2b052b2a1ba212150 0 7 (43826215105809) box30328_13_gram193 box30328_13_gram196
private theorem box30328_13_gram192_checked : box30328_13_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram184_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram192_run box30328_13_gram192_left_eq box30328_13_gram192_right_eq box30328_13_gram193_checked box30328_13_gram196_checked

def box30328_13_gram184 : Tree 12 := .split 6 0x71a572b5a1b571b5b2a5ba75 0 5 (183152831718295) box30328_13_gram185 box30328_13_gram192
theorem box30328_13_gram184_checked : box30328_13_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram183_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram184_run box30328_13_gram184_left_eq box30328_13_gram184_right_eq box30328_13_gram185_checked box30328_13_gram192_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
