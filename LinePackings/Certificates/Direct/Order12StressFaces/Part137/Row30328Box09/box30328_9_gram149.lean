module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

/-! # Gram checks for row 30328 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_9_gram149_run : box30328_9_gram148_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram148_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram148_left

private def box30328_9_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram148_left 0 0 5 7 (-160922520053314) false).map Grid.toRows)
private def box30328_9_gram149_left : Option (Grid 12) := box30328_9_gram149_leftRows.map Grid.ofRows
private theorem box30328_9_gram149_left_eq : splitChild? row30328Orientation.signs box30328_9_gram148_left 0 0 5 7 (-160922520053314) false = box30328_9_gram149_left := by decide +kernel

private def box30328_9_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram148_left 0 0 5 7 (-160922520053314) true).map Grid.toRows)
private def box30328_9_gram149_right : Option (Grid 12) := box30328_9_gram149_rightRows.map Grid.ofRows
private theorem box30328_9_gram149_right_eq : splitChild? row30328Orientation.signs box30328_9_gram148_left 0 0 5 7 (-160922520053314) true = box30328_9_gram149_right := by decide +kernel

private def box30328_9_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram149_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_9_gram150_run0 : Option (Grid 12) := box30328_9_gram150_run0Rows.map Grid.ofRows
private theorem box30328_9_gram150_run0_eq : (box30328_9_gram149_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_9_gram150_run0 := by decide +kernel

private theorem box30328_9_gram150_run : box30328_9_gram149_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_9_gram150_run0 :=
  box30328_9_gram150_run0_eq

private def box30328_9_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram150_run0 0 0 0 5 (182236180419090) false).map Grid.toRows)
private def box30328_9_gram150_left : Option (Grid 12) := box30328_9_gram150_leftRows.map Grid.ofRows
private theorem box30328_9_gram150_left_eq : splitChild? row30328Orientation.signs box30328_9_gram150_run0 0 0 0 5 (182236180419090) false = box30328_9_gram150_left := by decide +kernel

private def box30328_9_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram150_run0 0 0 0 5 (182236180419090) true).map Grid.toRows)
private def box30328_9_gram150_right : Option (Grid 12) := box30328_9_gram150_rightRows.map Grid.ofRows
private theorem box30328_9_gram150_right_eq : splitChild? row30328Orientation.signs box30328_9_gram150_run0 0 0 0 5 (182236180419090) true = box30328_9_gram150_right := by decide +kernel

private def box30328_9_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram150_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_9_gram151_run0 : Option (Grid 12) := box30328_9_gram151_run0Rows.map Grid.ofRows
private theorem box30328_9_gram151_run0_eq : (box30328_9_gram150_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150)) = box30328_9_gram151_run0 := by decide +kernel

private theorem box30328_9_gram151_run : box30328_9_gram150_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150) = box30328_9_gram151_run0 :=
  box30328_9_gram151_run0_eq

private def box30328_9_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram151_run0 0 0 0 7 (41842886894570) false).map Grid.toRows)
private def box30328_9_gram151_left : Option (Grid 12) := box30328_9_gram151_leftRows.map Grid.ofRows
private theorem box30328_9_gram151_left_eq : splitChild? row30328Orientation.signs box30328_9_gram151_run0 0 0 0 7 (41842886894570) false = box30328_9_gram151_left := by decide +kernel

private def box30328_9_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram151_run0 0 0 0 7 (41842886894570) true).map Grid.toRows)
private def box30328_9_gram151_right : Option (Grid 12) := box30328_9_gram151_rightRows.map Grid.ofRows
private theorem box30328_9_gram151_right_eq : splitChild? row30328Orientation.signs box30328_9_gram151_run0 0 0 0 7 (41842886894570) true = box30328_9_gram151_right := by decide +kernel

private def box30328_9_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram151_left.bind (run row30328Orientation.signs 28 0xb0a7b0a2a0b1ba21a1b0b2a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b072a0ba70712072b5a072b052b27172a07120))).map Grid.toRows)
private def box30328_9_gram152_run0 : Option (Grid 12) := box30328_9_gram152_run0Rows.map Grid.ofRows
private theorem box30328_9_gram152_run0_eq : (box30328_9_gram151_left.bind (run row30328Orientation.signs 28 0xb0a7b0a2a0b1ba21a1b0b2a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b072a0ba70712072b5a072b052b27172a07120)) = box30328_9_gram152_run0 := by decide +kernel

private theorem box30328_9_gram152_run : box30328_9_gram151_left.bind (run row30328Orientation.signs 28 0xb0a7b0a2a0b1ba21a1b0b2a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b072a0ba70712072b5a072b052b27172a07120) = box30328_9_gram152_run0 :=
  box30328_9_gram152_run0_eq

def box30328_9_gram152 : Tree 12 := .close 28 0xb0a7b0a2a0b1ba21a1b0b2a0ba70a270b170217072b571a5a072b052b271b071a051a1b071b072a0ba70712072b5a072b052b27172a07120
private theorem box30328_9_gram152_checked : box30328_9_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram151_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram152_run (by decide +kernel)

private theorem box30328_9_gram153_run : box30328_9_gram151_right.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram151_right :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram151_right

private def box30328_9_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram151_right 0 0 5 7 (-183278791363246) false).map Grid.toRows)
private def box30328_9_gram153_left : Option (Grid 12) := box30328_9_gram153_leftRows.map Grid.ofRows
private theorem box30328_9_gram153_left_eq : splitChild? row30328Orientation.signs box30328_9_gram151_right 0 0 5 7 (-183278791363246) false = box30328_9_gram153_left := by decide +kernel

private def box30328_9_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram151_right 0 0 5 7 (-183278791363246) true).map Grid.toRows)
private def box30328_9_gram153_right : Option (Grid 12) := box30328_9_gram153_rightRows.map Grid.ofRows
private theorem box30328_9_gram153_right_eq : splitChild? row30328Orientation.signs box30328_9_gram151_right 0 0 5 7 (-183278791363246) true = box30328_9_gram153_right := by decide +kernel

private def box30328_9_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram153_left.bind (run row30328Orientation.signs 32 0xa096a072607290629271607172617621a6b076b097a072a0ba70a270716021ba61a990a7907697a290a2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071a051ba21a6b0a1b071b072a092a672b571a5a672a0726072b052b271b071a051ba21a1b071b072a0a67071a5a0726072b052a05121ba72b5a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_9_gram154_run0 : Option (Grid 12) := box30328_9_gram154_run0Rows.map Grid.ofRows
private theorem box30328_9_gram154_run0_eq : (box30328_9_gram153_left.bind (run row30328Orientation.signs 32 0xa096a072607290629271607172617621a6b076b097a072a0ba70a270716021ba61a990a7907697a290a2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071a051ba21a6b0a1b071b072a092a672b571a5a672a0726072b052b271b071a051ba21a1b071b072a0a67071a5a0726072b052a05121ba72b5a1b5b2a5b0a5ba75)) = box30328_9_gram154_run0 := by decide +kernel

private def box30328_9_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram154_run0.bind (run row30328Orientation.signs 32 0xa096a072607290629271607172617621a6b076b097a072a0ba70a270716021ba61a990a7907697a290a2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071))).map Grid.toRows)
private def box30328_9_gram154_run32 : Option (Grid 12) := box30328_9_gram154_run32Rows.map Grid.ofRows
private theorem box30328_9_gram154_run32_eq : (box30328_9_gram154_run0.bind (run row30328Orientation.signs 32 0xa096a072607290629271607172617621a6b076b097a072a0ba70a270716021ba61a990a7907697a290a2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071)) = box30328_9_gram154_run32 := by decide +kernel

private def box30328_9_gram154_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram154_run32.bind (run row30328Orientation.signs 15 0xa096a072607290629271607172617621a6b076b097a072a0ba70a2707160))).map Grid.toRows)
private def box30328_9_gram154_run64 : Option (Grid 12) := box30328_9_gram154_run64Rows.map Grid.ofRows
private theorem box30328_9_gram154_run64_eq : (box30328_9_gram154_run32.bind (run row30328Orientation.signs 15 0xa096a072607290629271607172617621a6b076b097a072a0ba70a2707160)) = box30328_9_gram154_run64 := by decide +kernel

private theorem box30328_9_gram154_run : box30328_9_gram153_left.bind (run row30328Orientation.signs 79 0xa096a072607290629271607172617621a6b076b097a072a0ba70a270716021ba61a990a7907697a290a2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071a051ba21a6b0a1b071b072a092a672b571a5a672a0726072b052b271b071a051ba21a1b071b072a0a67071a5a0726072b052a05121ba72b5a1b5b2a5b0a5ba75) = box30328_9_gram154_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0xa096a072607290629271607172617621a6b076b097a072a0ba70a270716021ba61a990a7907697a290a2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071a051ba21a6b0a1b071b072a092a672b571a5a672a0726072b052b271b071a051ba21a1b071b072a0a67071a5a0726072b052a05121ba72b5a1b5b2a5b0a5ba75 box30328_9_gram154_run0_eq (run_from_eq row30328Orientation.signs 32 15 0xa096a072607290629271607172617621a6b076b097a072a0ba70a270716021ba61a990a7907697a290a2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071 box30328_9_gram154_run32_eq (box30328_9_gram154_run64_eq))

def box30328_9_gram154 : Tree 12 := .close 79 0xa096a072607290629271607172617621a6b076b097a072a0ba70a270716021ba61a990a7907697a290a2a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071a051ba21a6b0a1b071b072a092a672b571a5a672a0726072b052b271b071a051ba21a1b071b072a0a67071a5a0726072b052a05121ba72b5a1b5b2a5b0a5ba75
private theorem box30328_9_gram154_checked : box30328_9_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram153_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram154_run (by decide +kernel)

private def box30328_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram153_right.bind (run row30328Orientation.signs 32 0x61a991726172a1b071b097a072a0ba70a670a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b072a092a672b571a5a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_9_gram155_run0 : Option (Grid 12) := box30328_9_gram155_run0Rows.map Grid.ofRows
private theorem box30328_9_gram155_run0_eq : (box30328_9_gram153_right.bind (run row30328Orientation.signs 32 0x61a991726172a1b071b097a072a0ba70a670a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b072a092a672b571a5a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_9_gram155_run0 := by decide +kernel

private def box30328_9_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram155_run0.bind (run row30328Orientation.signs 9 0x61a991726172a1b071b097a072a0ba70a670))).map Grid.toRows)
private def box30328_9_gram155_run32 : Option (Grid 12) := box30328_9_gram155_run32Rows.map Grid.ofRows
private theorem box30328_9_gram155_run32_eq : (box30328_9_gram155_run0.bind (run row30328Orientation.signs 9 0x61a991726172a1b071b097a072a0ba70a670)) = box30328_9_gram155_run32 := by decide +kernel

private theorem box30328_9_gram155_run : box30328_9_gram153_right.bind (run row30328Orientation.signs 41 0x61a991726172a1b071b097a072a0ba70a670a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b072a092a672b571a5a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_9_gram155_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x61a991726172a1b071b097a072a0ba70a670a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b072a092a672b571a5a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_9_gram155_run0_eq (box30328_9_gram155_run32_eq)

def box30328_9_gram155 : Tree 12 := .close 41 0x61a991726172a1b071b097a072a0ba70a670a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b072a092a672b571a5a072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_9_gram155_checked : box30328_9_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram153_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram155_run (by decide +kernel)

def box30328_9_gram153 : Tree 12 := .split 0 0x0 5 7 (-183278791363246) box30328_9_gram154 box30328_9_gram155
private theorem box30328_9_gram153_checked : box30328_9_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram151_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram153_run box30328_9_gram153_left_eq box30328_9_gram153_right_eq box30328_9_gram154_checked box30328_9_gram155_checked

def box30328_9_gram151 : Tree 12 := .split 6 0x6120a0b5b0a5b052a0512150 0 7 (41842886894570) box30328_9_gram152 box30328_9_gram153
private theorem box30328_9_gram151_checked : box30328_9_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram150_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram151_run box30328_9_gram151_left_eq box30328_9_gram151_right_eq box30328_9_gram152_checked box30328_9_gram153_checked

private def box30328_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram150_right.bind (run row30328Orientation.signs 7 0xa0516120a0b571a5a1b2b0522150))).map Grid.toRows)
private def box30328_9_gram156_run0 : Option (Grid 12) := box30328_9_gram156_run0Rows.map Grid.ofRows
private theorem box30328_9_gram156_run0_eq : (box30328_9_gram150_right.bind (run row30328Orientation.signs 7 0xa0516120a0b571a5a1b2b0522150)) = box30328_9_gram156_run0 := by decide +kernel

private theorem box30328_9_gram156_run : box30328_9_gram150_right.bind (run row30328Orientation.signs 7 0xa0516120a0b571a5a1b2b0522150) = box30328_9_gram156_run0 :=
  box30328_9_gram156_run0_eq

private def box30328_9_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram156_run0 0 0 0 7 (41842886894570) false).map Grid.toRows)
private def box30328_9_gram156_left : Option (Grid 12) := box30328_9_gram156_leftRows.map Grid.ofRows
private theorem box30328_9_gram156_left_eq : splitChild? row30328Orientation.signs box30328_9_gram156_run0 0 0 0 7 (41842886894570) false = box30328_9_gram156_left := by decide +kernel

private def box30328_9_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram156_run0 0 0 0 7 (41842886894570) true).map Grid.toRows)
private def box30328_9_gram156_right : Option (Grid 12) := box30328_9_gram156_rightRows.map Grid.ofRows
private theorem box30328_9_gram156_right_eq : splitChild? row30328Orientation.signs box30328_9_gram156_run0 0 0 0 7 (41842886894570) true = box30328_9_gram156_right := by decide +kernel

private def box30328_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram156_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_9_gram157_run0 : Option (Grid 12) := box30328_9_gram157_run0Rows.map Grid.ofRows
private theorem box30328_9_gram157_run0_eq : (box30328_9_gram156_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_9_gram157_run0 := by decide +kernel

private theorem box30328_9_gram157_run : box30328_9_gram156_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_9_gram157_run0 :=
  box30328_9_gram157_run0_eq

private def box30328_9_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram157_run0 0 0 5 7 (-183278791363246) false).map Grid.toRows)
private def box30328_9_gram157_left : Option (Grid 12) := box30328_9_gram157_leftRows.map Grid.ofRows
private theorem box30328_9_gram157_left_eq : splitChild? row30328Orientation.signs box30328_9_gram157_run0 0 0 5 7 (-183278791363246) false = box30328_9_gram157_left := by decide +kernel

private def box30328_9_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram157_run0 0 0 5 7 (-183278791363246) true).map Grid.toRows)
private def box30328_9_gram157_right : Option (Grid 12) := box30328_9_gram157_rightRows.map Grid.ofRows
private theorem box30328_9_gram157_right_eq : splitChild? row30328Orientation.signs box30328_9_gram157_run0 0 0 5 7 (-183278791363246) true = box30328_9_gram157_right := by decide +kernel

private def box30328_9_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram157_left.bind (run row30328Orientation.signs 32 0x72b172a1a1b071b0b170217071a2b0a2a172a072a2b172b1a0b1b271b07121707120721021ba72b571a5b1a2a172b052b271ba217120721021ba72b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_9_gram158_run0 : Option (Grid 12) := box30328_9_gram158_run0Rows.map Grid.ofRows
private theorem box30328_9_gram158_run0_eq : (box30328_9_gram157_left.bind (run row30328Orientation.signs 32 0x72b172a1a1b071b0b170217071a2b0a2a172a072a2b172b1a0b1b271b07121707120721021ba72b571a5b1a2a172b052b271ba217120721021ba72b5a1b5b2a571a5ba75)) = box30328_9_gram158_run0 := by decide +kernel

private def box30328_9_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram158_run0.bind (run row30328Orientation.signs 2 0x72b172a1))).map Grid.toRows)
private def box30328_9_gram158_run32 : Option (Grid 12) := box30328_9_gram158_run32Rows.map Grid.ofRows
private theorem box30328_9_gram158_run32_eq : (box30328_9_gram158_run0.bind (run row30328Orientation.signs 2 0x72b172a1)) = box30328_9_gram158_run32 := by decide +kernel

private theorem box30328_9_gram158_run : box30328_9_gram157_left.bind (run row30328Orientation.signs 34 0x72b172a1a1b071b0b170217071a2b0a2a172a072a2b172b1a0b1b271b07121707120721021ba72b571a5b1a2a172b052b271ba217120721021ba72b5a1b5b2a571a5ba75) = box30328_9_gram158_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x72b172a1a1b071b0b170217071a2b0a2a172a072a2b172b1a0b1b271b07121707120721021ba72b571a5b1a2a172b052b271ba217120721021ba72b5a1b5b2a571a5ba75 box30328_9_gram158_run0_eq (box30328_9_gram158_run32_eq)

def box30328_9_gram158 : Tree 12 := .close 34 0x72b172a1a1b071b0b170217071a2b0a2a172a072a2b172b1a0b1b271b07121707120721021ba72b571a5b1a2a172b052b271ba217120721021ba72b5a1b5b2a571a5ba75
private theorem box30328_9_gram158_checked : box30328_9_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram157_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram158_run (by decide +kernel)

private def box30328_9_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram157_right.bind (run row30328Orientation.signs 23 0x10b7b1a271a2a172b052a2b172b1b27121707120721021ba72b571a5a172b2717120721021ba72b5b2a571a5ba75))).map Grid.toRows)
private def box30328_9_gram159_run0 : Option (Grid 12) := box30328_9_gram159_run0Rows.map Grid.ofRows
private theorem box30328_9_gram159_run0_eq : (box30328_9_gram157_right.bind (run row30328Orientation.signs 23 0x10b7b1a271a2a172b052a2b172b1b27121707120721021ba72b571a5a172b2717120721021ba72b5b2a571a5ba75)) = box30328_9_gram159_run0 := by decide +kernel

private theorem box30328_9_gram159_run : box30328_9_gram157_right.bind (run row30328Orientation.signs 23 0x10b7b1a271a2a172b052a2b172b1b27121707120721021ba72b571a5a172b2717120721021ba72b5b2a571a5ba75) = box30328_9_gram159_run0 :=
  box30328_9_gram159_run0_eq

def box30328_9_gram159 : Tree 12 := .close 23 0x10b7b1a271a2a172b052a2b172b1b27121707120721021ba72b571a5a172b2717120721021ba72b5b2a571a5ba75
private theorem box30328_9_gram159_checked : box30328_9_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram157_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram159_run (by decide +kernel)

def box30328_9_gram157 : Tree 12 := .split 1 0x72a0 5 7 (-183278791363246) box30328_9_gram158 box30328_9_gram159
private theorem box30328_9_gram157_checked : box30328_9_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram156_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram157_run box30328_9_gram157_left_eq box30328_9_gram157_right_eq box30328_9_gram158_checked box30328_9_gram159_checked

private theorem box30328_9_gram160_run : box30328_9_gram156_right.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram156_right :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram156_right

private def box30328_9_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram156_right 0 0 5 7 (-183278791363246) false).map Grid.toRows)
private def box30328_9_gram160_left : Option (Grid 12) := box30328_9_gram160_leftRows.map Grid.ofRows
private theorem box30328_9_gram160_left_eq : splitChild? row30328Orientation.signs box30328_9_gram156_right 0 0 5 7 (-183278791363246) false = box30328_9_gram160_left := by decide +kernel

private def box30328_9_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram156_right 0 0 5 7 (-183278791363246) true).map Grid.toRows)
private def box30328_9_gram160_right : Option (Grid 12) := box30328_9_gram160_rightRows.map Grid.ofRows
private theorem box30328_9_gram160_right_eq : splitChild? row30328Orientation.signs box30328_9_gram156_right 0 0 5 7 (-183278791363246) true = box30328_9_gram160_right := by decide +kernel

private def box30328_9_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram160_left.bind (run row30328Orientation.signs 32 0xa0727052a2b1a0b1b261726176b0a1b072a061a9a2b5a0b5b1a5b0a5b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b0b2a021ba92a6a0b5b0a5b1a2b0a2a672a1726072a2b1a0b1b271ba21a1b021ba72b5a0b571a5b0a5ba75a075a172b052b27172507150))).map Grid.toRows)
private def box30328_9_gram161_run0 : Option (Grid 12) := box30328_9_gram161_run0Rows.map Grid.ofRows
private theorem box30328_9_gram161_run0_eq : (box30328_9_gram160_left.bind (run row30328Orientation.signs 32 0xa0727052a2b1a0b1b261726176b0a1b072a061a9a2b5a0b5b1a5b0a5b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b0b2a021ba92a6a0b5b0a5b1a2b0a2a672a1726072a2b1a0b1b271ba21a1b021ba72b5a0b571a5b0a5ba75a075a172b052b27172507150)) = box30328_9_gram161_run0 := by decide +kernel

private def box30328_9_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram161_run0.bind (run row30328Orientation.signs 32 0xa0727052a2b1a0b1b261726176b0a1b072a061a9a2b5a0b5b1a5b0a5b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b1a5b0a597a2b0a2))).map Grid.toRows)
private def box30328_9_gram161_run32 : Option (Grid 12) := box30328_9_gram161_run32Rows.map Grid.ofRows
private theorem box30328_9_gram161_run32_eq : (box30328_9_gram161_run0.bind (run row30328Orientation.signs 32 0xa0727052a2b1a0b1b261726176b0a1b072a061a9a2b5a0b5b1a5b0a5b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b1a5b0a597a2b0a2)) = box30328_9_gram161_run32 := by decide +kernel

private theorem box30328_9_gram161_run : box30328_9_gram160_left.bind (run row30328Orientation.signs 64 0xa0727052a2b1a0b1b261726176b0a1b072a061a9a2b5a0b5b1a5b0a5b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b0b2a021ba92a6a0b5b0a5b1a2b0a2a672a1726072a2b1a0b1b271ba21a1b021ba72b5a0b571a5b0a5ba75a075a172b052b27172507150) = box30328_9_gram161_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0xa0727052a2b1a0b1b261726176b0a1b072a061a9a2b5a0b5b1a5b0a5b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b0b2a021ba92a6a0b5b0a5b1a2b0a2a672a1726072a2b1a0b1b271ba21a1b021ba72b5a0b571a5b0a5ba75a075a172b052b27172507150 box30328_9_gram161_run0_eq (box30328_9_gram161_run32_eq)

def box30328_9_gram161 : Tree 12 := .close 64 0xa0727052a2b1a0b1b261726176b0a1b072a061a9a2b5a0b5b1a5b0a5b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b0b2a021ba92a6a0b5b0a5b1a2b0a2a672a1726072a2b1a0b1b271ba21a1b021ba72b5a0b571a5b0a5ba75a075a172b052b27172507150
private theorem box30328_9_gram161_checked : box30328_9_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram160_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram161_run (by decide +kernel)

private def box30328_9_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram160_right.bind (run row30328Orientation.signs 32 0x762176b021707160721061a99176217697a2a672a1726072b062b07160717261a6b072a0716021ba61a992a6a2b5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a092a6b0a2a672a072b271b071a051ba21a6b0a1b071b072a0217072b571a5b0a2a0726072b071a051ba21a1b071b0b2a072a072b571a5b0a2a172a072a0b1b271b071a0517120721021ba72b571a5b0a5a1b2b052b2a121baa1b5ba75))).map Grid.toRows)
private def box30328_9_gram162_run0 : Option (Grid 12) := box30328_9_gram162_run0Rows.map Grid.ofRows
private theorem box30328_9_gram162_run0_eq : (box30328_9_gram160_right.bind (run row30328Orientation.signs 32 0x762176b021707160721061a99176217697a2a672a1726072b062b07160717261a6b072a0716021ba61a992a6a2b5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a092a6b0a2a672a072b271b071a051ba21a6b0a1b071b072a0217072b571a5b0a2a0726072b071a051ba21a1b071b0b2a072a072b571a5b0a2a172a072a0b1b271b071a0517120721021ba72b571a5b0a5a1b2b052b2a121baa1b5ba75)) = box30328_9_gram162_run0 := by decide +kernel

private def box30328_9_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram162_run0.bind (run row30328Orientation.signs 32 0x762176b021707160721061a99176217697a2a672a1726072b062b07160717261a6b072a0716021ba61a992a6a2b5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a092a6b0a2a672a072b271b071a051ba21a6b0a1b071b072a0217072b5))).map Grid.toRows)
private def box30328_9_gram162_run32 : Option (Grid 12) := box30328_9_gram162_run32Rows.map Grid.ofRows
private theorem box30328_9_gram162_run32_eq : (box30328_9_gram162_run0.bind (run row30328Orientation.signs 32 0x762176b021707160721061a99176217697a2a672a1726072b062b07160717261a6b072a0716021ba61a992a6a2b5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a092a6b0a2a672a072b271b071a051ba21a6b0a1b071b072a0217072b5)) = box30328_9_gram162_run32 := by decide +kernel

private def box30328_9_gram162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram162_run32.bind (run row30328Orientation.signs 32 0x762176b021707160721061a99176217697a2a672a1726072b062b07160717261a6b072a0716021ba61a992a6a2b5b0a2a67291726172a0726072b071a051ba21))).map Grid.toRows)
private def box30328_9_gram162_run64 : Option (Grid 12) := box30328_9_gram162_run64Rows.map Grid.ofRows
private theorem box30328_9_gram162_run64_eq : (box30328_9_gram162_run32.bind (run row30328Orientation.signs 32 0x762176b021707160721061a99176217697a2a672a1726072b062b07160717261a6b072a0716021ba61a992a6a2b5b0a2a67291726172a0726072b071a051ba21)) = box30328_9_gram162_run64 := by decide +kernel

private theorem box30328_9_gram162_run : box30328_9_gram160_right.bind (run row30328Orientation.signs 96 0x762176b021707160721061a99176217697a2a672a1726072b062b07160717261a6b072a0716021ba61a992a6a2b5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a092a6b0a2a672a072b271b071a051ba21a6b0a1b071b072a0217072b571a5b0a2a0726072b071a051ba21a1b071b0b2a072a072b571a5b0a2a172a072a0b1b271b071a0517120721021ba72b571a5b0a5a1b2b052b2a121baa1b5ba75) = box30328_9_gram162_run64 :=
  run_from_eq row30328Orientation.signs 32 64 0x762176b021707160721061a99176217697a2a672a1726072b062b07160717261a6b072a0716021ba61a992a6a2b5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a092a6b0a2a672a072b271b071a051ba21a6b0a1b071b072a0217072b571a5b0a2a0726072b071a051ba21a1b071b0b2a072a072b571a5b0a2a172a072a0b1b271b071a0517120721021ba72b571a5b0a5a1b2b052b2a121baa1b5ba75 box30328_9_gram162_run0_eq (run_from_eq row30328Orientation.signs 32 32 0x762176b021707160721061a99176217697a2a672a1726072b062b07160717261a6b072a0716021ba61a992a6a2b5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a092a6b0a2a672a072b271b071a051ba21a6b0a1b071b072a0217072b5 box30328_9_gram162_run32_eq (box30328_9_gram162_run64_eq))

def box30328_9_gram162 : Tree 12 := .close 96 0x762176b021707160721061a99176217697a2a672a1726072b062b07160717261a6b072a0716021ba61a992a6a2b5b0a2a67291726172a0726072b071a051ba21a6b0a1b071b0b2a072a0a2b5b1a597a2a0726072b052b071a051ba21a1b071b0b2a072a092a6b0a2a672a072b271b071a051ba21a6b0a1b071b072a0217072b571a5b0a2a0726072b071a051ba21a1b071b0b2a072a072b571a5b0a2a172a072a0b1b271b071a0517120721021ba72b571a5b0a5a1b2b052b2a121baa1b5ba75
private theorem box30328_9_gram162_checked : box30328_9_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram160_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram162_run (by decide +kernel)

def box30328_9_gram160 : Tree 12 := .split 0 0x0 5 7 (-183278791363246) box30328_9_gram161 box30328_9_gram162
private theorem box30328_9_gram160_checked : box30328_9_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram156_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram160_run box30328_9_gram160_left_eq box30328_9_gram160_right_eq box30328_9_gram161_checked box30328_9_gram162_checked

def box30328_9_gram156 : Tree 12 := .split 7 0xa0516120a0b571a5a1b2b0522150 0 7 (41842886894570) box30328_9_gram157 box30328_9_gram160
private theorem box30328_9_gram156_checked : box30328_9_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram150_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram156_run box30328_9_gram156_left_eq box30328_9_gram156_right_eq box30328_9_gram157_checked box30328_9_gram160_checked

def box30328_9_gram150 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (182236180419090) box30328_9_gram151 box30328_9_gram156
private theorem box30328_9_gram150_checked : box30328_9_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram149_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram150_run box30328_9_gram150_left_eq box30328_9_gram150_right_eq box30328_9_gram151_checked box30328_9_gram156_checked

private def box30328_9_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram149_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_9_gram163_run0 : Option (Grid 12) := box30328_9_gram163_run0Rows.map Grid.ofRows
private theorem box30328_9_gram163_run0_eq : (box30328_9_gram149_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_9_gram163_run0 := by decide +kernel

private theorem box30328_9_gram163_run : box30328_9_gram149_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_9_gram163_run0 :=
  box30328_9_gram163_run0_eq

private def box30328_9_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram163_run0 0 0 0 5 (182236180419090) false).map Grid.toRows)
private def box30328_9_gram163_left : Option (Grid 12) := box30328_9_gram163_leftRows.map Grid.ofRows
private theorem box30328_9_gram163_left_eq : splitChild? row30328Orientation.signs box30328_9_gram163_run0 0 0 0 5 (182236180419090) false = box30328_9_gram163_left := by decide +kernel

private def box30328_9_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram163_run0 0 0 0 5 (182236180419090) true).map Grid.toRows)
private def box30328_9_gram163_right : Option (Grid 12) := box30328_9_gram163_rightRows.map Grid.ofRows
private theorem box30328_9_gram163_right_eq : splitChild? row30328Orientation.signs box30328_9_gram163_run0 0 0 0 5 (182236180419090) true = box30328_9_gram163_right := by decide +kernel

private def box30328_9_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram163_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_9_gram164_run0 : Option (Grid 12) := box30328_9_gram164_run0Rows.map Grid.ofRows
private theorem box30328_9_gram164_run0_eq : (box30328_9_gram163_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150)) = box30328_9_gram164_run0 := by decide +kernel

private theorem box30328_9_gram164_run : box30328_9_gram163_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150) = box30328_9_gram164_run0 :=
  box30328_9_gram164_run0_eq

private def box30328_9_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram164_run0 0 0 0 7 (41842886894570) false).map Grid.toRows)
private def box30328_9_gram164_left : Option (Grid 12) := box30328_9_gram164_leftRows.map Grid.ofRows
private theorem box30328_9_gram164_left_eq : splitChild? row30328Orientation.signs box30328_9_gram164_run0 0 0 0 7 (41842886894570) false = box30328_9_gram164_left := by decide +kernel

private def box30328_9_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram164_run0 0 0 0 7 (41842886894570) true).map Grid.toRows)
private def box30328_9_gram164_right : Option (Grid 12) := box30328_9_gram164_rightRows.map Grid.ofRows
private theorem box30328_9_gram164_right_eq : splitChild? row30328Orientation.signs box30328_9_gram164_run0 0 0 0 7 (41842886894570) true = box30328_9_gram164_right := by decide +kernel

private def box30328_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram164_left.bind (run row30328Orientation.signs 8 0x7520721072b571a5a172b27171207210))).map Grid.toRows)
private def box30328_9_gram165_run0 : Option (Grid 12) := box30328_9_gram165_run0Rows.map Grid.ofRows
private theorem box30328_9_gram165_run0_eq : (box30328_9_gram164_left.bind (run row30328Orientation.signs 8 0x7520721072b571a5a172b27171207210)) = box30328_9_gram165_run0 := by decide +kernel

private theorem box30328_9_gram165_run : box30328_9_gram164_left.bind (run row30328Orientation.signs 8 0x7520721072b571a5a172b27171207210) = box30328_9_gram165_run0 :=
  box30328_9_gram165_run0_eq

def box30328_9_gram165 : Tree 12 := .close 8 0x7520721072b571a5a172b27171207210
private theorem box30328_9_gram165_checked : box30328_9_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram164_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram165_run (by decide +kernel)

private theorem box30328_9_gram166_run : box30328_9_gram164_right.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram164_right :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram164_right

private def box30328_9_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram164_right 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram166_left : Option (Grid 12) := box30328_9_gram166_leftRows.map Grid.ofRows
private theorem box30328_9_gram166_left_eq : splitChild? row30328Orientation.signs box30328_9_gram164_right 0 0 5 7 (-138566248743382) false = box30328_9_gram166_left := by decide +kernel

private def box30328_9_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram164_right 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram166_right : Option (Grid 12) := box30328_9_gram166_rightRows.map Grid.ofRows
private theorem box30328_9_gram166_right_eq : splitChild? row30328Orientation.signs box30328_9_gram164_right 0 0 5 7 (-138566248743382) true = box30328_9_gram166_right := by decide +kernel

private def box30328_9_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram166_left.bind (run row30328Orientation.signs 25 0x217072507150215050b772b570b5b052b271b071502121707120721072b571a5a172b052b2717120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_9_gram167_run0 : Option (Grid 12) := box30328_9_gram167_run0Rows.map Grid.ofRows
private theorem box30328_9_gram167_run0_eq : (box30328_9_gram166_left.bind (run row30328Orientation.signs 25 0x217072507150215050b772b570b5b052b271b071502121707120721072b571a5a172b052b2717120721072b5b2a571a5ba75)) = box30328_9_gram167_run0 := by decide +kernel

private theorem box30328_9_gram167_run : box30328_9_gram166_left.bind (run row30328Orientation.signs 25 0x217072507150215050b772b570b5b052b271b071502121707120721072b571a5a172b052b2717120721072b5b2a571a5ba75) = box30328_9_gram167_run0 :=
  box30328_9_gram167_run0_eq

def box30328_9_gram167 : Tree 12 := .close 25 0x217072507150215050b772b570b5b052b271b071502121707120721072b571a5a172b052b2717120721072b5b2a571a5ba75
private theorem box30328_9_gram167_checked : box30328_9_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram166_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram167_run (by decide +kernel)

private def box30328_9_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram166_right.bind (run row30328Orientation.signs 13 0xb710b0a771a5b075b052b271a05171207210a1b772b571a5ba75))).map Grid.toRows)
private def box30328_9_gram168_run0 : Option (Grid 12) := box30328_9_gram168_run0Rows.map Grid.ofRows
private theorem box30328_9_gram168_run0_eq : (box30328_9_gram166_right.bind (run row30328Orientation.signs 13 0xb710b0a771a5b075b052b271a05171207210a1b772b571a5ba75)) = box30328_9_gram168_run0 := by decide +kernel

private theorem box30328_9_gram168_run : box30328_9_gram166_right.bind (run row30328Orientation.signs 13 0xb710b0a771a5b075b052b271a05171207210a1b772b571a5ba75) = box30328_9_gram168_run0 :=
  box30328_9_gram168_run0_eq

def box30328_9_gram168 : Tree 12 := .close 13 0xb710b0a771a5b075b052b271a05171207210a1b772b571a5ba75
private theorem box30328_9_gram168_checked : box30328_9_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram166_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram168_run (by decide +kernel)

def box30328_9_gram166 : Tree 12 := .split 0 0x0 5 7 (-138566248743382) box30328_9_gram167 box30328_9_gram168
private theorem box30328_9_gram166_checked : box30328_9_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram164_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram166_run box30328_9_gram166_left_eq box30328_9_gram166_right_eq box30328_9_gram167_checked box30328_9_gram168_checked

def box30328_9_gram164 : Tree 12 := .split 8 0x72a0a051712072b571a5a152b2512150 0 7 (41842886894570) box30328_9_gram165 box30328_9_gram166
private theorem box30328_9_gram164_checked : box30328_9_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram163_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram164_run box30328_9_gram164_left_eq box30328_9_gram164_right_eq box30328_9_gram165_checked box30328_9_gram166_checked

private def box30328_9_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram163_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150))).map Grid.toRows)
private def box30328_9_gram169_run0 : Option (Grid 12) := box30328_9_gram169_run0Rows.map Grid.ofRows
private theorem box30328_9_gram169_run0_eq : (box30328_9_gram163_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150)) = box30328_9_gram169_run0 := by decide +kernel

private theorem box30328_9_gram169_run : box30328_9_gram163_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150) = box30328_9_gram169_run0 :=
  box30328_9_gram169_run0_eq

private def box30328_9_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram169_run0 0 0 0 7 (41842886894570) false).map Grid.toRows)
private def box30328_9_gram169_left : Option (Grid 12) := box30328_9_gram169_leftRows.map Grid.ofRows
private theorem box30328_9_gram169_left_eq : splitChild? row30328Orientation.signs box30328_9_gram169_run0 0 0 0 7 (41842886894570) false = box30328_9_gram169_left := by decide +kernel

private def box30328_9_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram169_run0 0 0 0 7 (41842886894570) true).map Grid.toRows)
private def box30328_9_gram169_right : Option (Grid 12) := box30328_9_gram169_rightRows.map Grid.ofRows
private theorem box30328_9_gram169_right_eq : splitChild? row30328Orientation.signs box30328_9_gram169_run0 0 0 0 7 (41842886894570) true = box30328_9_gram169_right := by decide +kernel

private def box30328_9_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram169_left.bind (run row30328Orientation.signs 32 0x10b7b1a571a2a172b05272b1b27171b072a0ba70b170a2b5b052b271b071a051ba2172a021707120b0a772b571a5a172b271a05172a02170712072b571a5a172b271a05172a02170712072b571a5a152b271a05172a02170712072b571a5a072a152b251a05172a0217072b571a5a152b251217072b571a5a152b251217072b571a5a152b25121707120))).map Grid.toRows)
private def box30328_9_gram170_run0 : Option (Grid 12) := box30328_9_gram170_run0Rows.map Grid.ofRows
private theorem box30328_9_gram170_run0_eq : (box30328_9_gram169_left.bind (run row30328Orientation.signs 32 0x10b7b1a571a2a172b05272b1b27171b072a0ba70b170a2b5b052b271b071a051ba2172a021707120b0a772b571a5a172b271a05172a02170712072b571a5a172b271a05172a02170712072b571a5a152b271a05172a02170712072b571a5a072a152b251a05172a0217072b571a5a152b251217072b571a5a152b251217072b571a5a152b25121707120)) = box30328_9_gram170_run0 := by decide +kernel

private def box30328_9_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram170_run0.bind (run row30328Orientation.signs 32 0x10b7b1a571a2a172b05272b1b27171b072a0ba70b170a2b5b052b271b071a051ba2172a021707120b0a772b571a5a172b271a05172a02170712072b571a5a172b271a05172a021707120))).map Grid.toRows)
private def box30328_9_gram170_run32 : Option (Grid 12) := box30328_9_gram170_run32Rows.map Grid.ofRows
private theorem box30328_9_gram170_run32_eq : (box30328_9_gram170_run0.bind (run row30328Orientation.signs 32 0x10b7b1a571a2a172b05272b1b27171b072a0ba70b170a2b5b052b271b071a051ba2172a021707120b0a772b571a5a172b271a05172a02170712072b571a5a172b271a05172a021707120)) = box30328_9_gram170_run32 := by decide +kernel

private def box30328_9_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram170_run32.bind (run row30328Orientation.signs 5 0x10b7b1a571a2a172b052))).map Grid.toRows)
private def box30328_9_gram170_run64 : Option (Grid 12) := box30328_9_gram170_run64Rows.map Grid.ofRows
private theorem box30328_9_gram170_run64_eq : (box30328_9_gram170_run32.bind (run row30328Orientation.signs 5 0x10b7b1a571a2a172b052)) = box30328_9_gram170_run64 := by decide +kernel

private theorem box30328_9_gram170_run : box30328_9_gram169_left.bind (run row30328Orientation.signs 69 0x10b7b1a571a2a172b05272b1b27171b072a0ba70b170a2b5b052b271b071a051ba2172a021707120b0a772b571a5a172b271a05172a02170712072b571a5a172b271a05172a02170712072b571a5a152b271a05172a02170712072b571a5a072a152b251a05172a0217072b571a5a152b251217072b571a5a152b251217072b571a5a152b25121707120) = box30328_9_gram170_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x10b7b1a571a2a172b05272b1b27171b072a0ba70b170a2b5b052b271b071a051ba2172a021707120b0a772b571a5a172b271a05172a02170712072b571a5a172b271a05172a02170712072b571a5a152b271a05172a02170712072b571a5a072a152b251a05172a0217072b571a5a152b251217072b571a5a152b251217072b571a5a152b25121707120 box30328_9_gram170_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x10b7b1a571a2a172b05272b1b27171b072a0ba70b170a2b5b052b271b071a051ba2172a021707120b0a772b571a5a172b271a05172a02170712072b571a5a172b271a05172a021707120 box30328_9_gram170_run32_eq (box30328_9_gram170_run64_eq))

def box30328_9_gram170 : Tree 12 := .close 69 0x10b7b1a571a2a172b05272b1b27171b072a0ba70b170a2b5b052b271b071a051ba2172a021707120b0a772b571a5a172b271a05172a02170712072b571a5a172b271a05172a02170712072b571a5a152b271a05172a02170712072b571a5a072a152b251a05172a0217072b571a5a152b251217072b571a5a152b251217072b571a5a152b25121707120
private theorem box30328_9_gram170_checked : box30328_9_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram169_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram170_run (by decide +kernel)

private theorem box30328_9_gram171_run : box30328_9_gram169_right.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram169_right :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram169_right

private def box30328_9_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram169_right 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram171_left : Option (Grid 12) := box30328_9_gram171_leftRows.map Grid.ofRows
private theorem box30328_9_gram171_left_eq : splitChild? row30328Orientation.signs box30328_9_gram169_right 0 0 5 7 (-138566248743382) false = box30328_9_gram171_left := by decide +kernel

private def box30328_9_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram169_right 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram171_right : Option (Grid 12) := box30328_9_gram171_rightRows.map Grid.ofRows
private theorem box30328_9_gram171_right_eq : splitChild? row30328Orientation.signs box30328_9_gram169_right 0 0 5 7 (-138566248743382) true = box30328_9_gram171_right := by decide +kernel

private def box30328_9_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram171_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_9_gram172_run0 : Option (Grid 12) := box30328_9_gram172_run0Rows.map Grid.ofRows
private theorem box30328_9_gram172_run0_eq : (box30328_9_gram171_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_9_gram172_run0 := by decide +kernel

private theorem box30328_9_gram172_run : box30328_9_gram171_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_9_gram172_run0 :=
  box30328_9_gram172_run0_eq

private def box30328_9_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram172_run0 0 0 0 5 (193935621546133) false).map Grid.toRows)
private def box30328_9_gram172_left : Option (Grid 12) := box30328_9_gram172_leftRows.map Grid.ofRows
private theorem box30328_9_gram172_left_eq : splitChild? row30328Orientation.signs box30328_9_gram172_run0 0 0 0 5 (193935621546133) false = box30328_9_gram172_left := by decide +kernel

private def box30328_9_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram172_run0 0 0 0 5 (193935621546133) true).map Grid.toRows)
private def box30328_9_gram172_right : Option (Grid 12) := box30328_9_gram172_rightRows.map Grid.ofRows
private theorem box30328_9_gram172_right_eq : splitChild? row30328Orientation.signs box30328_9_gram172_run0 0 0 0 5 (193935621546133) true = box30328_9_gram172_right := by decide +kernel

private def box30328_9_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram172_left.bind (run row30328Orientation.signs 25 0x61a9a672a1729172617271b02170721092a6a2b572b571a597a2a672a172b052b2717120721092a672b571a5a1b2b2a12150))).map Grid.toRows)
private def box30328_9_gram173_run0 : Option (Grid 12) := box30328_9_gram173_run0Rows.map Grid.ofRows
private theorem box30328_9_gram173_run0_eq : (box30328_9_gram172_left.bind (run row30328Orientation.signs 25 0x61a9a672a1729172617271b02170721092a6a2b572b571a597a2a672a172b052b2717120721092a672b571a5a1b2b2a12150)) = box30328_9_gram173_run0 := by decide +kernel

private theorem box30328_9_gram173_run : box30328_9_gram172_left.bind (run row30328Orientation.signs 25 0x61a9a672a1729172617271b02170721092a6a2b572b571a597a2a672a172b052b2717120721092a672b571a5a1b2b2a12150) = box30328_9_gram173_run0 :=
  box30328_9_gram173_run0_eq

def box30328_9_gram173 : Tree 12 := .close 25 0x61a9a672a1729172617271b02170721092a6a2b572b571a597a2a672a172b052b2717120721092a672b571a5a1b2b2a12150
private theorem box30328_9_gram173_checked : box30328_9_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram172_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram173_run (by decide +kernel)

private def box30328_9_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram172_right.bind (run row30328Orientation.signs 32 0x762172a0716061a9a1729172a05171b072a0a67097a2a672a1726072b052b271b071a051a1b071b02170721092a6a2b572b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_9_gram174_run0 : Option (Grid 12) := box30328_9_gram174_run0Rows.map Grid.ofRows
private theorem box30328_9_gram174_run0_eq : (box30328_9_gram172_right.bind (run row30328Orientation.signs 32 0x762172a0716061a9a1729172a05171b072a0a67097a2a672a1726072b052b271b071a051a1b071b02170721092a6a2b572b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5a152b052b2512150)) = box30328_9_gram174_run0 := by decide +kernel

private def box30328_9_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram174_run0.bind (run row30328Orientation.signs 10 0x762172a0716061a9a1729172a05171b072a0a670))).map Grid.toRows)
private def box30328_9_gram174_run32 : Option (Grid 12) := box30328_9_gram174_run32Rows.map Grid.ofRows
private theorem box30328_9_gram174_run32_eq : (box30328_9_gram174_run0.bind (run row30328Orientation.signs 10 0x762172a0716061a9a1729172a05171b072a0a670)) = box30328_9_gram174_run32 := by decide +kernel

private theorem box30328_9_gram174_run : box30328_9_gram172_right.bind (run row30328Orientation.signs 42 0x762172a0716061a9a1729172a05171b072a0a67097a2a672a1726072b052b271b071a051a1b071b02170721092a6a2b572b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5a152b052b2512150) = box30328_9_gram174_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x762172a0716061a9a1729172a05171b072a0a67097a2a672a1726072b052b271b071a051a1b071b02170721092a6a2b572b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5a152b052b2512150 box30328_9_gram174_run0_eq (box30328_9_gram174_run32_eq)

def box30328_9_gram174 : Tree 12 := .close 42 0x762172a0716061a9a1729172a05171b072a0a67097a2a672a1726072b052b271b071a051a1b071b02170721092a6a2b572b5b1a571a5a672a172a072b052b271b071a0517120721072b571a5a152b052b2512150
private theorem box30328_9_gram174_checked : box30328_9_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram172_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram174_run (by decide +kernel)

def box30328_9_gram172 : Tree 12 := .split 1 0xba75 0 5 (193935621546133) box30328_9_gram173 box30328_9_gram174
private theorem box30328_9_gram172_checked : box30328_9_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram171_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram172_run box30328_9_gram172_left_eq box30328_9_gram172_right_eq box30328_9_gram173_checked box30328_9_gram174_checked

private def box30328_9_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram171_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_9_gram175_run0 : Option (Grid 12) := box30328_9_gram175_run0Rows.map Grid.ofRows
private theorem box30328_9_gram175_run0_eq : (box30328_9_gram171_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_9_gram175_run0 := by decide +kernel

private theorem box30328_9_gram175_run : box30328_9_gram171_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_9_gram175_run0 :=
  box30328_9_gram175_run0_eq

private def box30328_9_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram175_run0 0 0 0 5 (193935621546133) false).map Grid.toRows)
private def box30328_9_gram175_left : Option (Grid 12) := box30328_9_gram175_leftRows.map Grid.ofRows
private theorem box30328_9_gram175_left_eq : splitChild? row30328Orientation.signs box30328_9_gram175_run0 0 0 0 5 (193935621546133) false = box30328_9_gram175_left := by decide +kernel

private def box30328_9_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram175_run0 0 0 0 5 (193935621546133) true).map Grid.toRows)
private def box30328_9_gram175_right : Option (Grid 12) := box30328_9_gram175_rightRows.map Grid.ofRows
private theorem box30328_9_gram175_right_eq : splitChild? row30328Orientation.signs box30328_9_gram175_run0 0 0 0 5 (193935621546133) true = box30328_9_gram175_right := by decide +kernel

private def box30328_9_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram175_left.bind (run row30328Orientation.signs 7 0x7150712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_9_gram176_run0 : Option (Grid 12) := box30328_9_gram176_run0Rows.map Grid.ofRows
private theorem box30328_9_gram176_run0_eq : (box30328_9_gram175_left.bind (run row30328Orientation.signs 7 0x7150712072b571a5a152b2512150)) = box30328_9_gram176_run0 := by decide +kernel

private theorem box30328_9_gram176_run : box30328_9_gram175_left.bind (run row30328Orientation.signs 7 0x7150712072b571a5a152b2512150) = box30328_9_gram176_run0 :=
  box30328_9_gram176_run0_eq

def box30328_9_gram176 : Tree 12 := .close 7 0x7150712072b571a5a152b2512150
private theorem box30328_9_gram176_checked : box30328_9_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram175_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram176_run (by decide +kernel)

private def box30328_9_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram175_right.bind (run row30328Orientation.signs 32 0x71969176918497a281a2a17291726172a83271b072a032a061a9a8b782b692a6a2b58675876597a2a6726572a372a172b052b271b071a051327021707210a2b572b5b1a571a5a175b052b2717251712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_9_gram177_run0 : Option (Grid 12) := box30328_9_gram177_run0Rows.map Grid.ofRows
private theorem box30328_9_gram177_run0_eq : (box30328_9_gram175_right.bind (run row30328Orientation.signs 32 0x71969176918497a281a2a17291726172a83271b072a032a061a9a8b782b692a6a2b58675876597a2a6726572a372a172b052b271b071a051327021707210a2b572b5b1a571a5a175b052b2717251712072b571a5a152b2512150)) = box30328_9_gram177_run0 := by decide +kernel

private def box30328_9_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram177_run0.bind (run row30328Orientation.signs 13 0x71969176918497a281a2a17291726172a83271b072a032a061a9))).map Grid.toRows)
private def box30328_9_gram177_run32 : Option (Grid 12) := box30328_9_gram177_run32Rows.map Grid.ofRows
private theorem box30328_9_gram177_run32_eq : (box30328_9_gram177_run0.bind (run row30328Orientation.signs 13 0x71969176918497a281a2a17291726172a83271b072a032a061a9)) = box30328_9_gram177_run32 := by decide +kernel

private theorem box30328_9_gram177_run : box30328_9_gram175_right.bind (run row30328Orientation.signs 45 0x71969176918497a281a2a17291726172a83271b072a032a061a9a8b782b692a6a2b58675876597a2a6726572a372a172b052b271b071a051327021707210a2b572b5b1a571a5a175b052b2717251712072b571a5a152b2512150) = box30328_9_gram177_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x71969176918497a281a2a17291726172a83271b072a032a061a9a8b782b692a6a2b58675876597a2a6726572a372a172b052b271b071a051327021707210a2b572b5b1a571a5a175b052b2717251712072b571a5a152b2512150 box30328_9_gram177_run0_eq (box30328_9_gram177_run32_eq)

def box30328_9_gram177 : Tree 12 := .close 45 0x71969176918497a281a2a17291726172a83271b072a032a061a9a8b782b692a6a2b58675876597a2a6726572a372a172b052b271b071a051327021707210a2b572b5b1a571a5a175b052b2717251712072b571a5a152b2512150
private theorem box30328_9_gram177_checked : box30328_9_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram175_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram177_run (by decide +kernel)

def box30328_9_gram175 : Tree 12 := .split 1 0xba75 0 5 (193935621546133) box30328_9_gram176 box30328_9_gram177
private theorem box30328_9_gram175_checked : box30328_9_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram171_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram175_run box30328_9_gram175_left_eq box30328_9_gram175_right_eq box30328_9_gram176_checked box30328_9_gram177_checked

def box30328_9_gram171 : Tree 12 := .split 0 0x0 5 7 (-138566248743382) box30328_9_gram172 box30328_9_gram175
private theorem box30328_9_gram171_checked : box30328_9_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram169_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram171_run box30328_9_gram171_left_eq box30328_9_gram171_right_eq box30328_9_gram172_checked box30328_9_gram175_checked

def box30328_9_gram169 : Tree 12 := .split 8 0x72a0a051612072b571a5a152b2512150 0 7 (41842886894570) box30328_9_gram170 box30328_9_gram171
private theorem box30328_9_gram169_checked : box30328_9_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram163_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram169_run box30328_9_gram169_left_eq box30328_9_gram169_right_eq box30328_9_gram170_checked box30328_9_gram171_checked

def box30328_9_gram163 : Tree 12 := .split 1 0xba75 0 5 (182236180419090) box30328_9_gram164 box30328_9_gram169
private theorem box30328_9_gram163_checked : box30328_9_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram149_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram163_run box30328_9_gram163_left_eq box30328_9_gram163_right_eq box30328_9_gram164_checked box30328_9_gram169_checked

def box30328_9_gram149 : Tree 12 := .split 0 0x0 5 7 (-160922520053314) box30328_9_gram150 box30328_9_gram163
theorem box30328_9_gram149_checked : box30328_9_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram148_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram149_run box30328_9_gram149_left_eq box30328_9_gram149_right_eq box30328_9_gram150_checked box30328_9_gram163_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
