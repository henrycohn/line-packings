module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_8_gram143_run : box30328_8_gram142_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram142_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram142_left

private def box30328_8_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram142_left 0 0 5 7 (-160537160604604) false).map Grid.toRows)
private def box30328_8_gram143_left : Option (Grid 12) := box30328_8_gram143_leftRows.map Grid.ofRows
private theorem box30328_8_gram143_left_eq : splitChild? row30328Orientation.signs box30328_8_gram142_left 0 0 5 7 (-160537160604604) false = box30328_8_gram143_left := by decide +kernel

private def box30328_8_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram142_left 0 0 5 7 (-160537160604604) true).map Grid.toRows)
private def box30328_8_gram143_right : Option (Grid 12) := box30328_8_gram143_rightRows.map Grid.ofRows
private theorem box30328_8_gram143_right_eq : splitChild? row30328Orientation.signs box30328_8_gram142_left 0 0 5 7 (-160537160604604) true = box30328_8_gram143_right := by decide +kernel

private def box30328_8_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram143_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram144_run0 : Option (Grid 12) := box30328_8_gram144_run0Rows.map Grid.ofRows
private theorem box30328_8_gram144_run0_eq : (box30328_8_gram143_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_8_gram144_run0 := by decide +kernel

private theorem box30328_8_gram144_run : box30328_8_gram143_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_8_gram144_run0 :=
  box30328_8_gram144_run0_eq

private def box30328_8_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram144_run0 0 0 0 5 (182007169120735) false).map Grid.toRows)
private def box30328_8_gram144_left : Option (Grid 12) := box30328_8_gram144_leftRows.map Grid.ofRows
private theorem box30328_8_gram144_left_eq : splitChild? row30328Orientation.signs box30328_8_gram144_run0 0 0 0 5 (182007169120735) false = box30328_8_gram144_left := by decide +kernel

private def box30328_8_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram144_run0 0 0 0 5 (182007169120735) true).map Grid.toRows)
private def box30328_8_gram144_right : Option (Grid 12) := box30328_8_gram144_rightRows.map Grid.ofRows
private theorem box30328_8_gram144_right_eq : splitChild? row30328Orientation.signs box30328_8_gram144_run0 0 0 0 5 (182007169120735) true = box30328_8_gram144_right := by decide +kernel

private def box30328_8_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram144_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_8_gram145_run0 : Option (Grid 12) := box30328_8_gram145_run0Rows.map Grid.ofRows
private theorem box30328_8_gram145_run0_eq : (box30328_8_gram144_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150)) = box30328_8_gram145_run0 := by decide +kernel

private theorem box30328_8_gram145_run : box30328_8_gram144_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150) = box30328_8_gram145_run0 :=
  box30328_8_gram145_run0_eq

private def box30328_8_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram145_run0 0 0 0 7 (41348115526885) false).map Grid.toRows)
private def box30328_8_gram145_left : Option (Grid 12) := box30328_8_gram145_leftRows.map Grid.ofRows
private theorem box30328_8_gram145_left_eq : splitChild? row30328Orientation.signs box30328_8_gram145_run0 0 0 0 7 (41348115526885) false = box30328_8_gram145_left := by decide +kernel

private def box30328_8_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram145_run0 0 0 0 7 (41348115526885) true).map Grid.toRows)
private def box30328_8_gram145_right : Option (Grid 12) := box30328_8_gram145_rightRows.map Grid.ofRows
private theorem box30328_8_gram145_right_eq : splitChild? row30328Orientation.signs box30328_8_gram145_run0 0 0 0 7 (41348115526885) true = box30328_8_gram145_right := by decide +kernel

private def box30328_8_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram145_left.bind (run row30328Orientation.signs 28 0xa07272b1a0b1a1b071b0b2a072a0ba70b170217072b571a5a072b052b271b071a051a1b071b072a0ba70712072b5a072b052b27172a07120))).map Grid.toRows)
private def box30328_8_gram146_run0 : Option (Grid 12) := box30328_8_gram146_run0Rows.map Grid.ofRows
private theorem box30328_8_gram146_run0_eq : (box30328_8_gram145_left.bind (run row30328Orientation.signs 28 0xa07272b1a0b1a1b071b0b2a072a0ba70b170217072b571a5a072b052b271b071a051a1b071b072a0ba70712072b5a072b052b27172a07120)) = box30328_8_gram146_run0 := by decide +kernel

private theorem box30328_8_gram146_run : box30328_8_gram145_left.bind (run row30328Orientation.signs 28 0xa07272b1a0b1a1b071b0b2a072a0ba70b170217072b571a5a072b052b271b071a051a1b071b072a0ba70712072b5a072b052b27172a07120) = box30328_8_gram146_run0 :=
  box30328_8_gram146_run0_eq

def box30328_8_gram146 : Tree 12 := .close 28 0xa07272b1a0b1a1b071b0b2a072a0ba70b170217072b571a5a072b052b271b071a051a1b071b072a0ba70712072b5a072b052b27172a07120
private theorem box30328_8_gram146_checked : box30328_8_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram145_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram146_run (by decide +kernel)

private theorem box30328_8_gram147_run : box30328_8_gram145_right.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram145_right :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram145_right

private def box30328_8_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram145_right 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram147_left : Option (Grid 12) := box30328_8_gram147_leftRows.map Grid.ofRows
private theorem box30328_8_gram147_left_eq : splitChild? row30328Orientation.signs box30328_8_gram145_right 0 0 5 7 (-182993752662158) false = box30328_8_gram147_left := by decide +kernel

private def box30328_8_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram145_right 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram147_right : Option (Grid 12) := box30328_8_gram147_rightRows.map Grid.ofRows
private theorem box30328_8_gram147_right_eq : splitChild? row30328Orientation.signs box30328_8_gram145_right 0 0 5 7 (-182993752662158) true = box30328_8_gram147_right := by decide +kernel

private def box30328_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram147_left.bind (run row30328Orientation.signs 32 0x726176b072a0a27061a9a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17090a2a0726072b052b271b071a051ba21a1b071b072a092a672b571a5a672a072b052b271b071a051a1b071b072a0a67071a56072b052a05172b5a1b5a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_8_gram148_run0 : Option (Grid 12) := box30328_8_gram148_run0Rows.map Grid.ofRows
private theorem box30328_8_gram148_run0_eq : (box30328_8_gram147_left.bind (run row30328Orientation.signs 32 0x726176b072a0a27061a9a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17090a2a0726072b052b271b071a051ba21a1b071b072a092a672b571a5a672a072b052b271b071a051a1b071b072a0a67071a56072b052a05172b5a1b5a0b5b2a5b0a5ba75)) = box30328_8_gram148_run0 := by decide +kernel

private def box30328_8_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram148_run0.bind (run row30328Orientation.signs 25 0x726176b072a0a27061a9a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17090a2a072))).map Grid.toRows)
private def box30328_8_gram148_run32 : Option (Grid 12) := box30328_8_gram148_run32Rows.map Grid.ofRows
private theorem box30328_8_gram148_run32_eq : (box30328_8_gram148_run0.bind (run row30328Orientation.signs 25 0x726176b072a0a27061a9a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17090a2a072)) = box30328_8_gram148_run32 := by decide +kernel

private theorem box30328_8_gram148_run : box30328_8_gram147_left.bind (run row30328Orientation.signs 57 0x726176b072a0a27061a9a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17090a2a0726072b052b271b071a051ba21a1b071b072a092a672b571a5a672a072b052b271b071a051a1b071b072a0a67071a56072b052a05172b5a1b5a0b5b2a5b0a5ba75) = box30328_8_gram148_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x726176b072a0a27061a9a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17090a2a0726072b052b271b071a051ba21a1b071b072a092a672b571a5a672a072b052b271b071a051a1b071b072a0a67071a56072b052a05172b5a1b5a0b5b2a5b0a5ba75 box30328_8_gram148_run0_eq (box30328_8_gram148_run32_eq)

def box30328_8_gram148 : Tree 12 := .close 57 0x726176b072a0a27061a9a67291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a0ba70a270b17090a2a0726072b052b271b071a051ba21a1b071b072a092a672b571a5a672a072b052b271b071a051a1b071b072a0a67071a56072b052a05172b5a1b5a0b5b2a5b0a5ba75
private theorem box30328_8_gram148_checked : box30328_8_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram147_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram148_run (by decide +kernel)

private def box30328_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram147_right.bind (run row30328Orientation.signs 32 0x7196917697a29172617276b071b061b072a0a270b170217092a672b597a2a672a0726072b052b271b071a051a1b071b072a0a670b170217092a672b571a5a172a0726072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_8_gram149_run0 : Option (Grid 12) := box30328_8_gram149_run0Rows.map Grid.ofRows
private theorem box30328_8_gram149_run0_eq : (box30328_8_gram147_right.bind (run row30328Orientation.signs 32 0x7196917697a29172617276b071b061b072a0a270b170217092a672b597a2a672a0726072b052b271b071a051a1b071b072a0a670b170217092a672b571a5a172a0726072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_8_gram149_run0 := by decide +kernel

private def box30328_8_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram149_run0.bind (run row30328Orientation.signs 14 0x7196917697a29172617276b071b061b072a0a270b170217092a672b5))).map Grid.toRows)
private def box30328_8_gram149_run32 : Option (Grid 12) := box30328_8_gram149_run32Rows.map Grid.ofRows
private theorem box30328_8_gram149_run32_eq : (box30328_8_gram149_run0.bind (run row30328Orientation.signs 14 0x7196917697a29172617276b071b061b072a0a270b170217092a672b5)) = box30328_8_gram149_run32 := by decide +kernel

private theorem box30328_8_gram149_run : box30328_8_gram147_right.bind (run row30328Orientation.signs 46 0x7196917697a29172617276b071b061b072a0a270b170217092a672b597a2a672a0726072b052b271b071a051a1b071b072a0a670b170217092a672b571a5a172a0726072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_8_gram149_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x7196917697a29172617276b071b061b072a0a270b170217092a672b597a2a672a0726072b052b271b071a051a1b071b072a0a670b170217092a672b571a5a172a0726072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_8_gram149_run0_eq (box30328_8_gram149_run32_eq)

def box30328_8_gram149 : Tree 12 := .close 46 0x7196917697a29172617276b071b061b072a0a270b170217092a672b597a2a672a0726072b052b271b071a051a1b071b072a0a670b170217092a672b571a5a172a0726072b052b271b071a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_8_gram149_checked : box30328_8_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram147_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram149_run (by decide +kernel)

def box30328_8_gram147 : Tree 12 := .split 0 0x0 5 7 (-182993752662158) box30328_8_gram148 box30328_8_gram149
private theorem box30328_8_gram147_checked : box30328_8_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram145_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram147_run box30328_8_gram147_left_eq box30328_8_gram147_right_eq box30328_8_gram148_checked box30328_8_gram149_checked

def box30328_8_gram145 : Tree 12 := .split 6 0x6120a0b5b0a5b052a0512150 0 7 (41348115526885) box30328_8_gram146 box30328_8_gram147
private theorem box30328_8_gram145_checked : box30328_8_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram144_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram145_run box30328_8_gram145_left_eq box30328_8_gram145_right_eq box30328_8_gram146_checked box30328_8_gram147_checked

private def box30328_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram144_right.bind (run row30328Orientation.signs 5 0xa0516120a1b2ba212150))).map Grid.toRows)
private def box30328_8_gram150_run0 : Option (Grid 12) := box30328_8_gram150_run0Rows.map Grid.ofRows
private theorem box30328_8_gram150_run0_eq : (box30328_8_gram144_right.bind (run row30328Orientation.signs 5 0xa0516120a1b2ba212150)) = box30328_8_gram150_run0 := by decide +kernel

private theorem box30328_8_gram150_run : box30328_8_gram144_right.bind (run row30328Orientation.signs 5 0xa0516120a1b2ba212150) = box30328_8_gram150_run0 :=
  box30328_8_gram150_run0_eq

private def box30328_8_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram150_run0 0 0 0 7 (41348115526885) false).map Grid.toRows)
private def box30328_8_gram150_left : Option (Grid 12) := box30328_8_gram150_leftRows.map Grid.ofRows
private theorem box30328_8_gram150_left_eq : splitChild? row30328Orientation.signs box30328_8_gram150_run0 0 0 0 7 (41348115526885) false = box30328_8_gram150_left := by decide +kernel

private def box30328_8_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram150_run0 0 0 0 7 (41348115526885) true).map Grid.toRows)
private def box30328_8_gram150_right : Option (Grid 12) := box30328_8_gram150_rightRows.map Grid.ofRows
private theorem box30328_8_gram150_right_eq : splitChild? row30328Orientation.signs box30328_8_gram150_run0 0 0 0 7 (41348115526885) true = box30328_8_gram150_right := by decide +kernel

private def box30328_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram150_left.bind (run row30328Orientation.signs 2 0x92a672a0))).map Grid.toRows)
private def box30328_8_gram151_run0 : Option (Grid 12) := box30328_8_gram151_run0Rows.map Grid.ofRows
private theorem box30328_8_gram151_run0_eq : (box30328_8_gram150_left.bind (run row30328Orientation.signs 2 0x92a672a0)) = box30328_8_gram151_run0 := by decide +kernel

private theorem box30328_8_gram151_run : box30328_8_gram150_left.bind (run row30328Orientation.signs 2 0x92a672a0) = box30328_8_gram151_run0 :=
  box30328_8_gram151_run0_eq

private def box30328_8_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram151_run0 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram151_left : Option (Grid 12) := box30328_8_gram151_leftRows.map Grid.ofRows
private theorem box30328_8_gram151_left_eq : splitChild? row30328Orientation.signs box30328_8_gram151_run0 0 0 5 7 (-182993752662158) false = box30328_8_gram151_left := by decide +kernel

private def box30328_8_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram151_run0 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram151_right : Option (Grid 12) := box30328_8_gram151_rightRows.map Grid.ofRows
private theorem box30328_8_gram151_right_eq : splitChild? row30328Orientation.signs box30328_8_gram151_run0 0 0 5 7 (-182993752662158) true = box30328_8_gram151_right := by decide +kernel

private def box30328_8_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram151_left.bind (run row30328Orientation.signs 32 0x762176b02170721021ba61a971a2a672a172917261726072b052a2b172b1b271ba2121707120721021ba92a672b571a597a2b1a2a672a172b2717120721021ba72b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_8_gram152_run0 : Option (Grid 12) := box30328_8_gram152_run0Rows.map Grid.ofRows
private theorem box30328_8_gram152_run0_eq : (box30328_8_gram151_left.bind (run row30328Orientation.signs 32 0x762176b02170721021ba61a971a2a672a172917261726072b052a2b172b1b271ba2121707120721021ba92a672b571a597a2b1a2a672a172b2717120721021ba72b5a1b5b2a571a5ba75)) = box30328_8_gram152_run0 := by decide +kernel

private def box30328_8_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram152_run0.bind (run row30328Orientation.signs 5 0x762176b02170721021ba))).map Grid.toRows)
private def box30328_8_gram152_run32 : Option (Grid 12) := box30328_8_gram152_run32Rows.map Grid.ofRows
private theorem box30328_8_gram152_run32_eq : (box30328_8_gram152_run0.bind (run row30328Orientation.signs 5 0x762176b02170721021ba)) = box30328_8_gram152_run32 := by decide +kernel

private theorem box30328_8_gram152_run : box30328_8_gram151_left.bind (run row30328Orientation.signs 37 0x762176b02170721021ba61a971a2a672a172917261726072b052a2b172b1b271ba2121707120721021ba92a672b571a597a2b1a2a672a172b2717120721021ba72b5a1b5b2a571a5ba75) = box30328_8_gram152_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x762176b02170721021ba61a971a2a672a172917261726072b052a2b172b1b271ba2121707120721021ba92a672b571a597a2b1a2a672a172b2717120721021ba72b5a1b5b2a571a5ba75 box30328_8_gram152_run0_eq (box30328_8_gram152_run32_eq)

def box30328_8_gram152 : Tree 12 := .close 37 0x762176b02170721021ba61a971a2a672a172917261726072b052a2b172b1b271ba2121707120721021ba92a672b571a597a2b1a2a672a172b2717120721021ba72b5a1b5b2a571a5ba75
private theorem box30328_8_gram152_checked : box30328_8_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram151_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram152_run (by decide +kernel)

private def box30328_8_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram151_right.bind (run row30328Orientation.signs 31 0x2197927697a271a27152a2b172b1b2717251a1b0b1702170712092a672b571a5a672a172a072b052b271b07121707120721021ba72b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_8_gram153_run0 : Option (Grid 12) := box30328_8_gram153_run0Rows.map Grid.ofRows
private theorem box30328_8_gram153_run0_eq : (box30328_8_gram151_right.bind (run row30328Orientation.signs 31 0x2197927697a271a27152a2b172b1b2717251a1b0b1702170712092a672b571a5a672a172a072b052b271b07121707120721021ba72b5b2a571a5b0a5ba75)) = box30328_8_gram153_run0 := by decide +kernel

private theorem box30328_8_gram153_run : box30328_8_gram151_right.bind (run row30328Orientation.signs 31 0x2197927697a271a27152a2b172b1b2717251a1b0b1702170712092a672b571a5a672a172a072b052b271b07121707120721021ba72b5b2a571a5b0a5ba75) = box30328_8_gram153_run0 :=
  box30328_8_gram153_run0_eq

def box30328_8_gram153 : Tree 12 := .close 31 0x2197927697a271a27152a2b172b1b2717251a1b0b1702170712092a672b571a5a672a172a072b052b271b07121707120721021ba72b5b2a571a5b0a5ba75
private theorem box30328_8_gram153_checked : box30328_8_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram151_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram153_run (by decide +kernel)

def box30328_8_gram151 : Tree 12 := .split 2 0x92a672a0 5 7 (-182993752662158) box30328_8_gram152 box30328_8_gram153
private theorem box30328_8_gram151_checked : box30328_8_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram150_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram151_run box30328_8_gram151_left_eq box30328_8_gram151_right_eq box30328_8_gram152_checked box30328_8_gram153_checked

private theorem box30328_8_gram154_run : box30328_8_gram150_right.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram150_right :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram150_right

private def box30328_8_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram150_right 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram154_left : Option (Grid 12) := box30328_8_gram154_leftRows.map Grid.ofRows
private theorem box30328_8_gram154_left_eq : splitChild? row30328Orientation.signs box30328_8_gram150_right 0 0 5 7 (-182993752662158) false = box30328_8_gram154_left := by decide +kernel

private def box30328_8_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram150_right 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram154_right : Option (Grid 12) := box30328_8_gram154_rightRows.map Grid.ofRows
private theorem box30328_8_gram154_right_eq : splitChild? row30328Orientation.signs box30328_8_gram150_right 0 0 5 7 (-182993752662158) true = box30328_8_gram154_right := by decide +kernel

private def box30328_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram154_left.bind (run row30328Orientation.signs 32 0x70627052605260717261762176b071b072a0651021ba61a9a2b5a0b5b0a565b2b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b092a6a0b5b0a5b1a2b0a2a672a1726072a2b1a0b1b271a1b021ba72b5a0b571a5b0a5ba75a075a172b052b27172507150))).map Grid.toRows)
private def box30328_8_gram155_run0 : Option (Grid 12) := box30328_8_gram155_run0Rows.map Grid.ofRows
private theorem box30328_8_gram155_run0_eq : (box30328_8_gram154_left.bind (run row30328Orientation.signs 32 0x70627052605260717261762176b071b072a0651021ba61a9a2b5a0b5b0a565b2b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b092a6a0b5b0a5b1a2b0a2a672a1726072a2b1a0b1b271a1b021ba72b5a0b571a5b0a5ba75a075a172b052b27172507150)) = box30328_8_gram155_run0 := by decide +kernel

private def box30328_8_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram155_run0.bind (run row30328Orientation.signs 31 0x70627052605260717261762176b071b072a0651021ba61a9a2b5a0b5b0a565b2b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b1a5))).map Grid.toRows)
private def box30328_8_gram155_run32 : Option (Grid 12) := box30328_8_gram155_run32Rows.map Grid.ofRows
private theorem box30328_8_gram155_run32_eq : (box30328_8_gram155_run0.bind (run row30328Orientation.signs 31 0x70627052605260717261762176b071b072a0651021ba61a9a2b5a0b5b0a565b2b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b1a5)) = box30328_8_gram155_run32 := by decide +kernel

private theorem box30328_8_gram155_run : box30328_8_gram154_left.bind (run row30328Orientation.signs 63 0x70627052605260717261762176b071b072a0651021ba61a9a2b5a0b5b0a565b2b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b092a6a0b5b0a5b1a2b0a2a672a1726072a2b1a0b1b271a1b021ba72b5a0b571a5b0a5ba75a075a172b052b27172507150) = box30328_8_gram155_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x70627052605260717261762176b071b072a0651021ba61a9a2b5a0b5b0a565b2b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b092a6a0b5b0a5b1a2b0a2a672a1726072a2b1a0b1b271a1b021ba72b5a0b571a5b0a5ba75a075a172b052b27172507150 box30328_8_gram155_run0_eq (box30328_8_gram155_run32_eq)

def box30328_8_gram155 : Tree 12 := .close 63 0x70627052605260717261762176b071b072a0651021ba61a9a2b5a0b5b0a565b2b0a2a672917261726072a2b1a0b1a6b0a1b071b0b2a072a092a6a0b5b1a5b0a597a2b0a2a2b1a0b1ba21a6b0a1b092a6a0b5b0a5b1a2b0a2a672a1726072a2b1a0b1b271a1b021ba72b5a0b571a5b0a5ba75a075a172b052b27172507150
private theorem box30328_8_gram155_checked : box30328_8_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram154_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram155_run (by decide +kernel)

private def box30328_8_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram154_right.bind (run row30328Orientation.signs 32 0x726176b0721061a92176a1729172b062b0716071a6b072a0716021ba61a992a6a2b5b1a5b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a092a6a2b5b1a597a2b0a2a672a0726072b071a051ba21a6b0a1b071b0b2a072a0217021ba92a672b571a5b0a2a672a0726072b071a051ba21a1b071b0b2a02170721021ba72b571a5b0a2a172a072b271b071a051ba21a1b07120721021ba72b571a5a1b2b0a2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_8_gram156_run0 : Option (Grid 12) := box30328_8_gram156_run0Rows.map Grid.ofRows
private theorem box30328_8_gram156_run0_eq : (box30328_8_gram154_right.bind (run row30328Orientation.signs 32 0x726176b0721061a92176a1729172b062b0716071a6b072a0716021ba61a992a6a2b5b1a5b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a092a6a2b5b1a597a2b0a2a672a0726072b071a051ba21a6b0a1b071b0b2a072a0217021ba92a672b571a5b0a2a672a0726072b071a051ba21a1b071b0b2a02170721021ba72b571a5b0a2a172a072b271b071a051ba21a1b07120721021ba72b571a5a1b2b0a2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75)) = box30328_8_gram156_run0 := by decide +kernel

private def box30328_8_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram156_run0.bind (run row30328Orientation.signs 32 0x726176b0721061a92176a1729172b062b0716071a6b072a0716021ba61a992a6a2b5b1a5b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a092a6a2b5b1a597a2b0a2a672a0726072b071a051ba21a6b0a1b071b0b2a072a0217021ba92a672b571a5b0a2a672a0726072b071a051ba21a1b071b0b2a02170721021ba))).map Grid.toRows)
private def box30328_8_gram156_run32 : Option (Grid 12) := box30328_8_gram156_run32Rows.map Grid.ofRows
private theorem box30328_8_gram156_run32_eq : (box30328_8_gram156_run0.bind (run row30328Orientation.signs 32 0x726176b0721061a92176a1729172b062b0716071a6b072a0716021ba61a992a6a2b5b1a5b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a092a6a2b5b1a597a2b0a2a672a0726072b071a051ba21a6b0a1b071b0b2a072a0217021ba92a672b571a5b0a2a672a0726072b071a051ba21a1b071b0b2a02170721021ba)) = box30328_8_gram156_run32 := by decide +kernel

private def box30328_8_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram156_run32.bind (run row30328Orientation.signs 32 0x726176b0721061a92176a1729172b062b0716071a6b072a0716021ba61a992a6a2b5b1a5b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a092a6a2b5))).map Grid.toRows)
private def box30328_8_gram156_run64 : Option (Grid 12) := box30328_8_gram156_run64Rows.map Grid.ofRows
private theorem box30328_8_gram156_run64_eq : (box30328_8_gram156_run32.bind (run row30328Orientation.signs 32 0x726176b0721061a92176a1729172b062b0716071a6b072a0716021ba61a992a6a2b5b1a5b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a092a6a2b5)) = box30328_8_gram156_run64 := by decide +kernel

private def box30328_8_gram156_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram156_run64.bind (run row30328Orientation.signs 1 0x7261))).map Grid.toRows)
private def box30328_8_gram156_run96 : Option (Grid 12) := box30328_8_gram156_run96Rows.map Grid.ofRows
private theorem box30328_8_gram156_run96_eq : (box30328_8_gram156_run64.bind (run row30328Orientation.signs 1 0x7261)) = box30328_8_gram156_run96 := by decide +kernel

private theorem box30328_8_gram156_run : box30328_8_gram154_right.bind (run row30328Orientation.signs 97 0x726176b0721061a92176a1729172b062b0716071a6b072a0716021ba61a992a6a2b5b1a5b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a092a6a2b5b1a597a2b0a2a672a0726072b071a051ba21a6b0a1b071b0b2a072a0217021ba92a672b571a5b0a2a672a0726072b071a051ba21a1b071b0b2a02170721021ba72b571a5b0a2a172a072b271b071a051ba21a1b07120721021ba72b571a5a1b2b0a2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75) = box30328_8_gram156_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x726176b0721061a92176a1729172b062b0716071a6b072a0716021ba61a992a6a2b5b1a5b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a092a6a2b5b1a597a2b0a2a672a0726072b071a051ba21a6b0a1b071b0b2a072a0217021ba92a672b571a5b0a2a672a0726072b071a051ba21a1b071b0b2a02170721021ba72b571a5b0a2a172a072b271b071a051ba21a1b07120721021ba72b571a5a1b2b0a2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75 box30328_8_gram156_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x726176b0721061a92176a1729172b062b0716071a6b072a0716021ba61a992a6a2b5b1a5b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a092a6a2b5b1a597a2b0a2a672a0726072b071a051ba21a6b0a1b071b0b2a072a0217021ba92a672b571a5b0a2a672a0726072b071a051ba21a1b071b0b2a02170721021ba box30328_8_gram156_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x726176b0721061a92176a1729172b062b0716071a6b072a0716021ba61a992a6a2b5b1a5b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a092a6a2b5 box30328_8_gram156_run64_eq (box30328_8_gram156_run96_eq)))

def box30328_8_gram156 : Tree 12 := .close 97 0x726176b0721061a92176a1729172b062b0716071a6b072a0716021ba61a992a6a2b5b1a5b0a291726172a0726072b071a051ba21a6b0a1b071b0b2a072a092a6a2b5b1a597a2b0a2a672a0726072b071a051ba21a6b0a1b071b0b2a072a0217021ba92a672b571a5b0a2a672a0726072b071a051ba21a1b071b0b2a02170721021ba72b571a5b0a2a172a072b271b071a051ba21a1b07120721021ba72b571a5a1b2b0a2a072b052b2a1b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75
private theorem box30328_8_gram156_checked : box30328_8_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram154_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram156_run (by decide +kernel)

def box30328_8_gram154 : Tree 12 := .split 0 0x0 5 7 (-182993752662158) box30328_8_gram155 box30328_8_gram156
private theorem box30328_8_gram154_checked : box30328_8_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram150_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram154_run box30328_8_gram154_left_eq box30328_8_gram154_right_eq box30328_8_gram155_checked box30328_8_gram156_checked

def box30328_8_gram150 : Tree 12 := .split 5 0xa0516120a1b2ba212150 0 7 (41348115526885) box30328_8_gram151 box30328_8_gram154
private theorem box30328_8_gram150_checked : box30328_8_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram144_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram150_run box30328_8_gram150_left_eq box30328_8_gram150_right_eq box30328_8_gram151_checked box30328_8_gram154_checked

def box30328_8_gram144 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (182007169120735) box30328_8_gram145 box30328_8_gram150
private theorem box30328_8_gram144_checked : box30328_8_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram143_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram144_run box30328_8_gram144_left_eq box30328_8_gram144_right_eq box30328_8_gram145_checked box30328_8_gram150_checked

private def box30328_8_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram143_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_8_gram157_run0 : Option (Grid 12) := box30328_8_gram157_run0Rows.map Grid.ofRows
private theorem box30328_8_gram157_run0_eq : (box30328_8_gram143_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_8_gram157_run0 := by decide +kernel

private theorem box30328_8_gram157_run : box30328_8_gram143_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_8_gram157_run0 :=
  box30328_8_gram157_run0_eq

private def box30328_8_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram157_run0 0 0 0 5 (182007169120735) false).map Grid.toRows)
private def box30328_8_gram157_left : Option (Grid 12) := box30328_8_gram157_leftRows.map Grid.ofRows
private theorem box30328_8_gram157_left_eq : splitChild? row30328Orientation.signs box30328_8_gram157_run0 0 0 0 5 (182007169120735) false = box30328_8_gram157_left := by decide +kernel

private def box30328_8_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram157_run0 0 0 0 5 (182007169120735) true).map Grid.toRows)
private def box30328_8_gram157_right : Option (Grid 12) := box30328_8_gram157_rightRows.map Grid.ofRows
private theorem box30328_8_gram157_right_eq : splitChild? row30328Orientation.signs box30328_8_gram157_run0 0 0 0 5 (182007169120735) true = box30328_8_gram157_right := by decide +kernel

private def box30328_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram157_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_8_gram158_run0 : Option (Grid 12) := box30328_8_gram158_run0Rows.map Grid.ofRows
private theorem box30328_8_gram158_run0_eq : (box30328_8_gram157_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150)) = box30328_8_gram158_run0 := by decide +kernel

private theorem box30328_8_gram158_run : box30328_8_gram157_left.bind (run row30328Orientation.signs 8 0x72a0a051712072b571a5a152b2512150) = box30328_8_gram158_run0 :=
  box30328_8_gram158_run0_eq

private def box30328_8_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram158_run0 0 0 0 7 (41348115526885) false).map Grid.toRows)
private def box30328_8_gram158_left : Option (Grid 12) := box30328_8_gram158_leftRows.map Grid.ofRows
private theorem box30328_8_gram158_left_eq : splitChild? row30328Orientation.signs box30328_8_gram158_run0 0 0 0 7 (41348115526885) false = box30328_8_gram158_left := by decide +kernel

private def box30328_8_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram158_run0 0 0 0 7 (41348115526885) true).map Grid.toRows)
private def box30328_8_gram158_right : Option (Grid 12) := box30328_8_gram158_rightRows.map Grid.ofRows
private theorem box30328_8_gram158_right_eq : splitChild? row30328Orientation.signs box30328_8_gram158_run0 0 0 0 7 (41348115526885) true = box30328_8_gram158_right := by decide +kernel

private def box30328_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram158_left.bind (run row30328Orientation.signs 8 0x7520721072b571a5a172b27171207210))).map Grid.toRows)
private def box30328_8_gram159_run0 : Option (Grid 12) := box30328_8_gram159_run0Rows.map Grid.ofRows
private theorem box30328_8_gram159_run0_eq : (box30328_8_gram158_left.bind (run row30328Orientation.signs 8 0x7520721072b571a5a172b27171207210)) = box30328_8_gram159_run0 := by decide +kernel

private theorem box30328_8_gram159_run : box30328_8_gram158_left.bind (run row30328Orientation.signs 8 0x7520721072b571a5a172b27171207210) = box30328_8_gram159_run0 :=
  box30328_8_gram159_run0_eq

def box30328_8_gram159 : Tree 12 := .close 8 0x7520721072b571a5a172b27171207210
private theorem box30328_8_gram159_checked : box30328_8_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram158_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram159_run (by decide +kernel)

private theorem box30328_8_gram160_run : box30328_8_gram158_right.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram158_right :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram158_right

private def box30328_8_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram158_right 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram160_left : Option (Grid 12) := box30328_8_gram160_leftRows.map Grid.ofRows
private theorem box30328_8_gram160_left_eq : splitChild? row30328Orientation.signs box30328_8_gram158_right 0 0 5 7 (-138080568547050) false = box30328_8_gram160_left := by decide +kernel

private def box30328_8_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram158_right 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram160_right : Option (Grid 12) := box30328_8_gram160_rightRows.map Grid.ofRows
private theorem box30328_8_gram160_right_eq : splitChild? row30328Orientation.signs box30328_8_gram158_right 0 0 5 7 (-138080568547050) true = box30328_8_gram160_right := by decide +kernel

private def box30328_8_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram160_left.bind (run row30328Orientation.signs 30 0x10b7b1a5b07570a2a172b05272b1b271a051ba215021a1b0b17021707120721072b571a5a172a072b052b271b0717120721072b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_8_gram161_run0 : Option (Grid 12) := box30328_8_gram161_run0Rows.map Grid.ofRows
private theorem box30328_8_gram161_run0_eq : (box30328_8_gram160_left.bind (run row30328Orientation.signs 30 0x10b7b1a5b07570a2a172b05272b1b271a051ba215021a1b0b17021707120721072b571a5a172a072b052b271b0717120721072b5b2a571a5b0a5ba75)) = box30328_8_gram161_run0 := by decide +kernel

private theorem box30328_8_gram161_run : box30328_8_gram160_left.bind (run row30328Orientation.signs 30 0x10b7b1a5b07570a2a172b05272b1b271a051ba215021a1b0b17021707120721072b571a5a172a072b052b271b0717120721072b5b2a571a5b0a5ba75) = box30328_8_gram161_run0 :=
  box30328_8_gram161_run0_eq

def box30328_8_gram161 : Tree 12 := .close 30 0x10b7b1a5b07570a2a172b05272b1b271a051ba215021a1b0b17021707120721072b571a5a172a072b052b271b0717120721072b5b2a571a5b0a5ba75
private theorem box30328_8_gram161_checked : box30328_8_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram160_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram161_run (by decide +kernel)

private def box30328_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram160_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052b271a0517210a1b772b571a5ba75))).map Grid.toRows)
private def box30328_8_gram162_run0 : Option (Grid 12) := box30328_8_gram162_run0Rows.map Grid.ofRows
private theorem box30328_8_gram162_run0_eq : (box30328_8_gram160_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052b271a0517210a1b772b571a5ba75)) = box30328_8_gram162_run0 := by decide +kernel

private theorem box30328_8_gram162_run : box30328_8_gram160_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052b271a0517210a1b772b571a5ba75) = box30328_8_gram162_run0 :=
  box30328_8_gram162_run0_eq

def box30328_8_gram162 : Tree 12 := .close 10 0xb0a7b075b052b271a0517210a1b772b571a5ba75
private theorem box30328_8_gram162_checked : box30328_8_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram160_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram162_run (by decide +kernel)

def box30328_8_gram160 : Tree 12 := .split 0 0x0 5 7 (-138080568547050) box30328_8_gram161 box30328_8_gram162
private theorem box30328_8_gram160_checked : box30328_8_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram158_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram160_run box30328_8_gram160_left_eq box30328_8_gram160_right_eq box30328_8_gram161_checked box30328_8_gram162_checked

def box30328_8_gram158 : Tree 12 := .split 8 0x72a0a051712072b571a5a152b2512150 0 7 (41348115526885) box30328_8_gram159 box30328_8_gram160
private theorem box30328_8_gram158_checked : box30328_8_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram157_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram158_run box30328_8_gram158_left_eq box30328_8_gram158_right_eq box30328_8_gram159_checked box30328_8_gram160_checked

private def box30328_8_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram157_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150))).map Grid.toRows)
private def box30328_8_gram163_run0 : Option (Grid 12) := box30328_8_gram163_run0Rows.map Grid.ofRows
private theorem box30328_8_gram163_run0_eq : (box30328_8_gram157_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150)) = box30328_8_gram163_run0 := by decide +kernel

private theorem box30328_8_gram163_run : box30328_8_gram157_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150) = box30328_8_gram163_run0 :=
  box30328_8_gram163_run0_eq

private def box30328_8_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram163_run0 0 0 0 7 (41348115526885) false).map Grid.toRows)
private def box30328_8_gram163_left : Option (Grid 12) := box30328_8_gram163_leftRows.map Grid.ofRows
private theorem box30328_8_gram163_left_eq : splitChild? row30328Orientation.signs box30328_8_gram163_run0 0 0 0 7 (41348115526885) false = box30328_8_gram163_left := by decide +kernel

private def box30328_8_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram163_run0 0 0 0 7 (41348115526885) true).map Grid.toRows)
private def box30328_8_gram163_right : Option (Grid 12) := box30328_8_gram163_rightRows.map Grid.ofRows
private theorem box30328_8_gram163_right_eq : splitChild? row30328Orientation.signs box30328_8_gram163_run0 0 0 0 7 (41348115526885) true = box30328_8_gram163_right := by decide +kernel

private def box30328_8_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram163_left.bind (run row30328Orientation.signs 32 0x761061a9a1b7b1a571a2a672a1729172607272b1b271ba21a1b071b072a0ba70a670b1702170976071a590a2a172a0726072b052b271b071a05172a02170712092a672b571a5b0a5a672a172b271a05172a02170712072b571a5a172b271a05172a02170712072b571a5a072a152b25172a021707120))).map Grid.toRows)
private def box30328_8_gram164_run0 : Option (Grid 12) := box30328_8_gram164_run0Rows.map Grid.ofRows
private theorem box30328_8_gram164_run0_eq : (box30328_8_gram163_left.bind (run row30328Orientation.signs 32 0x761061a9a1b7b1a571a2a672a1729172607272b1b271ba21a1b071b072a0ba70a670b1702170976071a590a2a172a0726072b052b271b071a05172a02170712092a672b571a5b0a5a672a172b271a05172a02170712072b571a5a172b271a05172a02170712072b571a5a072a152b25172a021707120)) = box30328_8_gram164_run0 := by decide +kernel

private def box30328_8_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram164_run0.bind (run row30328Orientation.signs 27 0x761061a9a1b7b1a571a2a672a1729172607272b1b271ba21a1b071b072a0ba70a670b1702170976071a590a2a172a0726072b052b271))).map Grid.toRows)
private def box30328_8_gram164_run32 : Option (Grid 12) := box30328_8_gram164_run32Rows.map Grid.ofRows
private theorem box30328_8_gram164_run32_eq : (box30328_8_gram164_run0.bind (run row30328Orientation.signs 27 0x761061a9a1b7b1a571a2a672a1729172607272b1b271ba21a1b071b072a0ba70a670b1702170976071a590a2a172a0726072b052b271)) = box30328_8_gram164_run32 := by decide +kernel

private theorem box30328_8_gram164_run : box30328_8_gram163_left.bind (run row30328Orientation.signs 59 0x761061a9a1b7b1a571a2a672a1729172607272b1b271ba21a1b071b072a0ba70a670b1702170976071a590a2a172a0726072b052b271b071a05172a02170712092a672b571a5b0a5a672a172b271a05172a02170712072b571a5a172b271a05172a02170712072b571a5a072a152b25172a021707120) = box30328_8_gram164_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x761061a9a1b7b1a571a2a672a1729172607272b1b271ba21a1b071b072a0ba70a670b1702170976071a590a2a172a0726072b052b271b071a05172a02170712092a672b571a5b0a5a672a172b271a05172a02170712072b571a5a172b271a05172a02170712072b571a5a072a152b25172a021707120 box30328_8_gram164_run0_eq (box30328_8_gram164_run32_eq)

def box30328_8_gram164 : Tree 12 := .close 59 0x761061a9a1b7b1a571a2a672a1729172607272b1b271ba21a1b071b072a0ba70a670b1702170976071a590a2a172a0726072b052b271b071a05172a02170712092a672b571a5b0a5a672a172b271a05172a02170712072b571a5a172b271a05172a02170712072b571a5a072a152b25172a021707120
private theorem box30328_8_gram164_checked : box30328_8_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram163_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram164_run (by decide +kernel)

private theorem box30328_8_gram165_run : box30328_8_gram163_right.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram163_right :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram163_right

private def box30328_8_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram163_right 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram165_left : Option (Grid 12) := box30328_8_gram165_leftRows.map Grid.ofRows
private theorem box30328_8_gram165_left_eq : splitChild? row30328Orientation.signs box30328_8_gram163_right 0 0 5 7 (-138080568547050) false = box30328_8_gram165_left := by decide +kernel

private def box30328_8_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram163_right 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram165_right : Option (Grid 12) := box30328_8_gram165_rightRows.map Grid.ofRows
private theorem box30328_8_gram165_right_eq : splitChild? row30328Orientation.signs box30328_8_gram163_right 0 0 5 7 (-138080568547050) true = box30328_8_gram165_right := by decide +kernel

private def box30328_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram165_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_8_gram166_run0 : Option (Grid 12) := box30328_8_gram166_run0Rows.map Grid.ofRows
private theorem box30328_8_gram166_run0_eq : (box30328_8_gram165_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_8_gram166_run0 := by decide +kernel

private theorem box30328_8_gram166_run : box30328_8_gram165_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_8_gram166_run0 :=
  box30328_8_gram166_run0_eq

private def box30328_8_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram166_run0 0 0 0 5 (193728756920223) false).map Grid.toRows)
private def box30328_8_gram166_left : Option (Grid 12) := box30328_8_gram166_leftRows.map Grid.ofRows
private theorem box30328_8_gram166_left_eq : splitChild? row30328Orientation.signs box30328_8_gram166_run0 0 0 0 5 (193728756920223) false = box30328_8_gram166_left := by decide +kernel

private def box30328_8_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram166_run0 0 0 0 5 (193728756920223) true).map Grid.toRows)
private def box30328_8_gram166_right : Option (Grid 12) := box30328_8_gram166_rightRows.map Grid.ofRows
private theorem box30328_8_gram166_right_eq : splitChild? row30328Orientation.signs box30328_8_gram166_run0 0 0 0 5 (193728756920223) true = box30328_8_gram166_right := by decide +kernel

private def box30328_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram166_left.bind (run row30328Orientation.signs 23 0x61a9a672a1729172617221707120721092a6a2b572b571a597a2a672a172b2717120721072b571a5a1b2b2a12150))).map Grid.toRows)
private def box30328_8_gram167_run0 : Option (Grid 12) := box30328_8_gram167_run0Rows.map Grid.ofRows
private theorem box30328_8_gram167_run0_eq : (box30328_8_gram166_left.bind (run row30328Orientation.signs 23 0x61a9a672a1729172617221707120721092a6a2b572b571a597a2a672a172b2717120721072b571a5a1b2b2a12150)) = box30328_8_gram167_run0 := by decide +kernel

private theorem box30328_8_gram167_run : box30328_8_gram166_left.bind (run row30328Orientation.signs 23 0x61a9a672a1729172617221707120721092a6a2b572b571a597a2a672a172b2717120721072b571a5a1b2b2a12150) = box30328_8_gram167_run0 :=
  box30328_8_gram167_run0_eq

def box30328_8_gram167 : Tree 12 := .close 23 0x61a9a672a1729172617221707120721092a6a2b572b571a597a2a672a172b2717120721072b571a5a1b2b2a12150
private theorem box30328_8_gram167_checked : box30328_8_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram166_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram167_run (by decide +kernel)

private def box30328_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram166_right.bind (run row30328Orientation.signs 31 0x61a9a672a1729172617271b072a0a670b1a597a2a0726072b052b271a051217071207210a2b572b571a5a172b2717120721092a672b571a5a152b2512150))).map Grid.toRows)
private def box30328_8_gram168_run0 : Option (Grid 12) := box30328_8_gram168_run0Rows.map Grid.ofRows
private theorem box30328_8_gram168_run0_eq : (box30328_8_gram166_right.bind (run row30328Orientation.signs 31 0x61a9a672a1729172617271b072a0a670b1a597a2a0726072b052b271a051217071207210a2b572b571a5a172b2717120721092a672b571a5a152b2512150)) = box30328_8_gram168_run0 := by decide +kernel

private theorem box30328_8_gram168_run : box30328_8_gram166_right.bind (run row30328Orientation.signs 31 0x61a9a672a1729172617271b072a0a670b1a597a2a0726072b052b271a051217071207210a2b572b571a5a172b2717120721092a672b571a5a152b2512150) = box30328_8_gram168_run0 :=
  box30328_8_gram168_run0_eq

def box30328_8_gram168 : Tree 12 := .close 31 0x61a9a672a1729172617271b072a0a670b1a597a2a0726072b052b271a051217071207210a2b572b571a5a172b2717120721092a672b571a5a152b2512150
private theorem box30328_8_gram168_checked : box30328_8_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram166_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram168_run (by decide +kernel)

def box30328_8_gram166 : Tree 12 := .split 1 0xba75 0 5 (193728756920223) box30328_8_gram167 box30328_8_gram168
private theorem box30328_8_gram166_checked : box30328_8_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram165_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram166_run box30328_8_gram166_left_eq box30328_8_gram166_right_eq box30328_8_gram167_checked box30328_8_gram168_checked

private def box30328_8_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram165_right.bind (run row30328Orientation.signs 4 0x712072b571a5ba75))).map Grid.toRows)
private def box30328_8_gram169_run0 : Option (Grid 12) := box30328_8_gram169_run0Rows.map Grid.ofRows
private theorem box30328_8_gram169_run0_eq : (box30328_8_gram165_right.bind (run row30328Orientation.signs 4 0x712072b571a5ba75)) = box30328_8_gram169_run0 := by decide +kernel

private theorem box30328_8_gram169_run : box30328_8_gram165_right.bind (run row30328Orientation.signs 4 0x712072b571a5ba75) = box30328_8_gram169_run0 :=
  box30328_8_gram169_run0_eq

private def box30328_8_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram169_run0 0 0 0 5 (193728756920223) false).map Grid.toRows)
private def box30328_8_gram169_left : Option (Grid 12) := box30328_8_gram169_leftRows.map Grid.ofRows
private theorem box30328_8_gram169_left_eq : splitChild? row30328Orientation.signs box30328_8_gram169_run0 0 0 0 5 (193728756920223) false = box30328_8_gram169_left := by decide +kernel

private def box30328_8_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram169_run0 0 0 0 5 (193728756920223) true).map Grid.toRows)
private def box30328_8_gram169_right : Option (Grid 12) := box30328_8_gram169_rightRows.map Grid.ofRows
private theorem box30328_8_gram169_right_eq : splitChild? row30328Orientation.signs box30328_8_gram169_run0 0 0 0 5 (193728756920223) true = box30328_8_gram169_right := by decide +kernel

private def box30328_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram169_left.bind (run row30328Orientation.signs 4 0x2170725071502150))).map Grid.toRows)
private def box30328_8_gram170_run0 : Option (Grid 12) := box30328_8_gram170_run0Rows.map Grid.ofRows
private theorem box30328_8_gram170_run0_eq : (box30328_8_gram169_left.bind (run row30328Orientation.signs 4 0x2170725071502150)) = box30328_8_gram170_run0 := by decide +kernel

private theorem box30328_8_gram170_run : box30328_8_gram169_left.bind (run row30328Orientation.signs 4 0x2170725071502150) = box30328_8_gram170_run0 :=
  box30328_8_gram170_run0_eq

def box30328_8_gram170 : Tree 12 := .close 4 0x2170725071502150
private theorem box30328_8_gram170_checked : box30328_8_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram169_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram170_run (by decide +kernel)

private def box30328_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram169_right.bind (run row30328Orientation.signs 32 0x60838673807380a270a26372a07260728752a83287327261a0517621a1b082a072a032a0ba70873061a963b8a8b7b3a782b680b6a2b586758765a6726572a372a1729172a0726072b052b271b071a0513270617021707120b310721097a692a6a2b572b5b1a571a5a175a672b0526052b271b07172512170712072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_8_gram171_run0 : Option (Grid 12) := box30328_8_gram171_run0Rows.map Grid.ofRows
private theorem box30328_8_gram171_run0_eq : (box30328_8_gram169_right.bind (run row30328Orientation.signs 32 0x60838673807380a270a26372a07260728752a83287327261a0517621a1b082a072a032a0ba70873061a963b8a8b7b3a782b680b6a2b586758765a6726572a372a1729172a0726072b052b271b071a0513270617021707120b310721097a692a6a2b572b5b1a571a5a175a672b0526052b271b07172512170712072b571a5b0a5a152b2512150)) = box30328_8_gram171_run0 := by decide +kernel

private def box30328_8_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram171_run0.bind (run row30328Orientation.signs 32 0x60838673807380a270a26372a07260728752a83287327261a0517621a1b082a072a032a0ba70873061a963b8a8b7b3a782b680b6a2b586758765a6726572a372a1729172a072))).map Grid.toRows)
private def box30328_8_gram171_run32 : Option (Grid 12) := box30328_8_gram171_run32Rows.map Grid.ofRows
private theorem box30328_8_gram171_run32_eq : (box30328_8_gram171_run0.bind (run row30328Orientation.signs 32 0x60838673807380a270a26372a07260728752a83287327261a0517621a1b082a072a032a0ba70873061a963b8a8b7b3a782b680b6a2b586758765a6726572a372a1729172a072)) = box30328_8_gram171_run32 := by decide +kernel

private def box30328_8_gram171_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram171_run32.bind (run row30328Orientation.signs 3 0x608386738073))).map Grid.toRows)
private def box30328_8_gram171_run64 : Option (Grid 12) := box30328_8_gram171_run64Rows.map Grid.ofRows
private theorem box30328_8_gram171_run64_eq : (box30328_8_gram171_run32.bind (run row30328Orientation.signs 3 0x608386738073)) = box30328_8_gram171_run64 := by decide +kernel

private theorem box30328_8_gram171_run : box30328_8_gram169_right.bind (run row30328Orientation.signs 67 0x60838673807380a270a26372a07260728752a83287327261a0517621a1b082a072a032a0ba70873061a963b8a8b7b3a782b680b6a2b586758765a6726572a372a1729172a0726072b052b271b071a0513270617021707120b310721097a692a6a2b572b5b1a571a5a175a672b0526052b271b07172512170712072b571a5b0a5a152b2512150) = box30328_8_gram171_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x60838673807380a270a26372a07260728752a83287327261a0517621a1b082a072a032a0ba70873061a963b8a8b7b3a782b680b6a2b586758765a6726572a372a1729172a0726072b052b271b071a0513270617021707120b310721097a692a6a2b572b5b1a571a5a175a672b0526052b271b07172512170712072b571a5b0a5a152b2512150 box30328_8_gram171_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x60838673807380a270a26372a07260728752a83287327261a0517621a1b082a072a032a0ba70873061a963b8a8b7b3a782b680b6a2b586758765a6726572a372a1729172a072 box30328_8_gram171_run32_eq (box30328_8_gram171_run64_eq))

def box30328_8_gram171 : Tree 12 := .close 67 0x60838673807380a270a26372a07260728752a83287327261a0517621a1b082a072a032a0ba70873061a963b8a8b7b3a782b680b6a2b586758765a6726572a372a1729172a0726072b052b271b071a0513270617021707120b310721097a692a6a2b572b5b1a571a5a175a672b0526052b271b07172512170712072b571a5b0a5a152b2512150
private theorem box30328_8_gram171_checked : box30328_8_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram169_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram171_run (by decide +kernel)

def box30328_8_gram169 : Tree 12 := .split 4 0x712072b571a5ba75 0 5 (193728756920223) box30328_8_gram170 box30328_8_gram171
private theorem box30328_8_gram169_checked : box30328_8_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram165_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram169_run box30328_8_gram169_left_eq box30328_8_gram169_right_eq box30328_8_gram170_checked box30328_8_gram171_checked

def box30328_8_gram165 : Tree 12 := .split 0 0x0 5 7 (-138080568547050) box30328_8_gram166 box30328_8_gram169
private theorem box30328_8_gram165_checked : box30328_8_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram163_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram165_run box30328_8_gram165_left_eq box30328_8_gram165_right_eq box30328_8_gram166_checked box30328_8_gram169_checked

def box30328_8_gram163 : Tree 12 := .split 8 0x72a0a051612072b571a5a152b2512150 0 7 (41348115526885) box30328_8_gram164 box30328_8_gram165
private theorem box30328_8_gram163_checked : box30328_8_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram157_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram163_run box30328_8_gram163_left_eq box30328_8_gram163_right_eq box30328_8_gram164_checked box30328_8_gram165_checked

def box30328_8_gram157 : Tree 12 := .split 1 0xba75 0 5 (182007169120735) box30328_8_gram158 box30328_8_gram163
private theorem box30328_8_gram157_checked : box30328_8_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram143_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram157_run box30328_8_gram157_left_eq box30328_8_gram157_right_eq box30328_8_gram158_checked box30328_8_gram163_checked

def box30328_8_gram143 : Tree 12 := .split 0 0x0 5 7 (-160537160604604) box30328_8_gram144 box30328_8_gram157
theorem box30328_8_gram143_checked : box30328_8_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram142_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram143_run box30328_8_gram143_left_eq box30328_8_gram143_right_eq box30328_8_gram144_checked box30328_8_gram157_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
