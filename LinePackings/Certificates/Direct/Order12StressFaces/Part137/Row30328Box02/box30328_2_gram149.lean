module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

/-! # Gram checks for row 30328 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_2_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram148_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_2_gram149_run0 : Option (Grid 12) := box30328_2_gram149_run0Rows.map Grid.ofRows
private theorem box30328_2_gram149_run0_eq : (box30328_2_gram148_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_2_gram149_run0 := by decide +kernel

private theorem box30328_2_gram149_run : box30328_2_gram148_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_2_gram149_run0 :=
  box30328_2_gram149_run0_eq

private def box30328_2_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram149_run0 0 0 0 5 (180634374152753) false).map Grid.toRows)
private def box30328_2_gram149_left : Option (Grid 12) := box30328_2_gram149_leftRows.map Grid.ofRows
private theorem box30328_2_gram149_left_eq : splitChild? row30328Orientation.signs box30328_2_gram149_run0 0 0 0 5 (180634374152753) false = box30328_2_gram149_left := by decide +kernel

private def box30328_2_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram149_run0 0 0 0 5 (180634374152753) true).map Grid.toRows)
private def box30328_2_gram149_right : Option (Grid 12) := box30328_2_gram149_rightRows.map Grid.ofRows
private theorem box30328_2_gram149_right_eq : splitChild? row30328Orientation.signs box30328_2_gram149_run0 0 0 0 5 (180634374152753) true = box30328_2_gram149_right := by decide +kernel

private def box30328_2_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram149_left.bind (run row30328Orientation.signs 6 0xa0516120a1b2b052b2a12150))).map Grid.toRows)
private def box30328_2_gram150_run0 : Option (Grid 12) := box30328_2_gram150_run0Rows.map Grid.ofRows
private theorem box30328_2_gram150_run0_eq : (box30328_2_gram149_left.bind (run row30328Orientation.signs 6 0xa0516120a1b2b052b2a12150)) = box30328_2_gram150_run0 := by decide +kernel

private theorem box30328_2_gram150_run : box30328_2_gram149_left.bind (run row30328Orientation.signs 6 0xa0516120a1b2b052b2a12150) = box30328_2_gram150_run0 :=
  box30328_2_gram150_run0_eq

private def box30328_2_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram150_run0 0 0 0 7 (85803722768117) false).map Grid.toRows)
private def box30328_2_gram150_left : Option (Grid 12) := box30328_2_gram150_leftRows.map Grid.ofRows
private theorem box30328_2_gram150_left_eq : splitChild? row30328Orientation.signs box30328_2_gram150_run0 0 0 0 7 (85803722768117) false = box30328_2_gram150_left := by decide +kernel

private def box30328_2_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram150_run0 0 0 0 7 (85803722768117) true).map Grid.toRows)
private def box30328_2_gram150_right : Option (Grid 12) := box30328_2_gram150_rightRows.map Grid.ofRows
private theorem box30328_2_gram150_right_eq : splitChild? row30328Orientation.signs box30328_2_gram150_run0 0 0 0 7 (85803722768117) true = box30328_2_gram150_right := by decide +kernel

private theorem box30328_2_gram151_run : box30328_2_gram150_left.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram150_left :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram150_left

private def box30328_2_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram150_left 0 0 5 7 (-181319325623257) false).map Grid.toRows)
private def box30328_2_gram151_left : Option (Grid 12) := box30328_2_gram151_leftRows.map Grid.ofRows
private theorem box30328_2_gram151_left_eq : splitChild? row30328Orientation.signs box30328_2_gram150_left 0 0 5 7 (-181319325623257) false = box30328_2_gram151_left := by decide +kernel

private def box30328_2_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram150_left 0 0 5 7 (-181319325623257) true).map Grid.toRows)
private def box30328_2_gram151_right : Option (Grid 12) := box30328_2_gram151_rightRows.map Grid.ofRows
private theorem box30328_2_gram151_right_eq : splitChild? row30328Orientation.signs box30328_2_gram150_left 0 0 5 7 (-181319325623257) true = box30328_2_gram151_right := by decide +kernel

private def box30328_2_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram151_left.bind (run row30328Orientation.signs 32 0x61a99176918497a29872a6728172617287628732a1b072a032a021ba61a982b6927686738753a253825397a2a3729172a07272a032a063b853b792a6867382738753a25397a2a672a372a051a6b0a1b072a032a0b3706370531063b853b792a6b3a2a372a0726072b05286b1b071a051ba21a1b071b0b2a072a032a0317031b7b3a2a672a3726172a072b052b071a051a1b071b0b2a072a032a0a3726372a072b052b071a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b0a2a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_2_gram152_run0 : Option (Grid 12) := box30328_2_gram152_run0Rows.map Grid.ofRows
private theorem box30328_2_gram152_run0_eq : (box30328_2_gram151_left.bind (run row30328Orientation.signs 32 0x61a99176918497a29872a6728172617287628732a1b072a032a021ba61a982b6927686738753a253825397a2a3729172a07272a032a063b853b792a6867382738753a25397a2a672a372a051a6b0a1b072a032a0b3706370531063b853b792a6b3a2a372a0726072b05286b1b071a051ba21a1b071b0b2a072a032a0317031b7b3a2a672a3726172a072b052b071a051a1b071b0b2a072a032a0a3726372a072b052b071a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b0a2a072a05172b5a1b5b2a5ba75)) = box30328_2_gram152_run0 := by decide +kernel

private def box30328_2_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram152_run0.bind (run row30328Orientation.signs 32 0x61a99176918497a29872a6728172617287628732a1b072a032a021ba61a982b6927686738753a253825397a2a3729172a07272a032a063b853b792a6867382738753a25397a2a672a372a051a6b0a1b072a032a0b3706370531063b853b792a6b3a2a372a0726072b05286b1b071a051ba21a1b071b0b2a072a032a0317031b7b3a2a672a3726172a072b052b071a051a1b071b0))).map Grid.toRows)
private def box30328_2_gram152_run32 : Option (Grid 12) := box30328_2_gram152_run32Rows.map Grid.ofRows
private theorem box30328_2_gram152_run32_eq : (box30328_2_gram152_run0.bind (run row30328Orientation.signs 32 0x61a99176918497a29872a6728172617287628732a1b072a032a021ba61a982b6927686738753a253825397a2a3729172a07272a032a063b853b792a6867382738753a25397a2a672a372a051a6b0a1b072a032a0b3706370531063b853b792a6b3a2a372a0726072b05286b1b071a051ba21a1b071b0b2a072a032a0317031b7b3a2a672a3726172a072b052b071a051a1b071b0)) = box30328_2_gram152_run32 := by decide +kernel

private def box30328_2_gram152_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram152_run32.bind (run row30328Orientation.signs 32 0x61a99176918497a29872a6728172617287628732a1b072a032a021ba61a982b6927686738753a253825397a2a3729172a07272a032a063b853b792a6867382738753a25397a2a672a372a051a6b0a1b072a032a0))).map Grid.toRows)
private def box30328_2_gram152_run64 : Option (Grid 12) := box30328_2_gram152_run64Rows.map Grid.ofRows
private theorem box30328_2_gram152_run64_eq : (box30328_2_gram152_run32.bind (run row30328Orientation.signs 32 0x61a99176918497a29872a6728172617287628732a1b072a032a021ba61a982b6927686738753a253825397a2a3729172a07272a032a063b853b792a6867382738753a25397a2a672a372a051a6b0a1b072a032a0)) = box30328_2_gram152_run64 := by decide +kernel

private def box30328_2_gram152_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram152_run64.bind (run row30328Orientation.signs 10 0x61a99176918497a29872a6728172617287628732))).map Grid.toRows)
private def box30328_2_gram152_run96 : Option (Grid 12) := box30328_2_gram152_run96Rows.map Grid.ofRows
private theorem box30328_2_gram152_run96_eq : (box30328_2_gram152_run64.bind (run row30328Orientation.signs 10 0x61a99176918497a29872a6728172617287628732)) = box30328_2_gram152_run96 := by decide +kernel

private theorem box30328_2_gram152_run : box30328_2_gram151_left.bind (run row30328Orientation.signs 106 0x61a99176918497a29872a6728172617287628732a1b072a032a021ba61a982b6927686738753a253825397a2a3729172a07272a032a063b853b792a6867382738753a25397a2a672a372a051a6b0a1b072a032a0b3706370531063b853b792a6b3a2a372a0726072b05286b1b071a051ba21a1b071b0b2a072a032a0317031b7b3a2a672a3726172a072b052b071a051a1b071b0b2a072a032a0a3726372a072b052b071a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b0a2a072a05172b5a1b5b2a5ba75) = box30328_2_gram152_run96 :=
  run_from_eq row30328Orientation.signs 32 74 0x61a99176918497a29872a6728172617287628732a1b072a032a021ba61a982b6927686738753a253825397a2a3729172a07272a032a063b853b792a6867382738753a25397a2a672a372a051a6b0a1b072a032a0b3706370531063b853b792a6b3a2a372a0726072b05286b1b071a051ba21a1b071b0b2a072a032a0317031b7b3a2a672a3726172a072b052b071a051a1b071b0b2a072a032a0a3726372a072b052b071a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b0a2a072a05172b5a1b5b2a5ba75 box30328_2_gram152_run0_eq (run_from_eq row30328Orientation.signs 32 42 0x61a99176918497a29872a6728172617287628732a1b072a032a021ba61a982b6927686738753a253825397a2a3729172a07272a032a063b853b792a6867382738753a25397a2a672a372a051a6b0a1b072a032a0b3706370531063b853b792a6b3a2a372a0726072b05286b1b071a051ba21a1b071b0b2a072a032a0317031b7b3a2a672a3726172a072b052b071a051a1b071b0 box30328_2_gram152_run32_eq (run_from_eq row30328Orientation.signs 32 10 0x61a99176918497a29872a6728172617287628732a1b072a032a021ba61a982b6927686738753a253825397a2a3729172a07272a032a063b853b792a6867382738753a25397a2a672a372a051a6b0a1b072a032a0 box30328_2_gram152_run64_eq (box30328_2_gram152_run96_eq)))

def box30328_2_gram152 : Tree 12 := .close 106 0x61a99176918497a29872a6728172617287628732a1b072a032a021ba61a982b6927686738753a253825397a2a3729172a07272a032a063b853b792a6867382738753a25397a2a672a372a051a6b0a1b072a032a0b3706370531063b853b792a6b3a2a372a0726072b05286b1b071a051ba21a1b071b0b2a072a032a0317031b7b3a2a672a3726172a072b052b071a051a1b071b0b2a072a032a0a3726372a072b052b071a051a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b0a2a072a05172b5a1b5b2a5ba75
private theorem box30328_2_gram152_checked : box30328_2_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram151_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram152_run (by decide +kernel)

private def box30328_2_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram151_right.bind (run row30328Orientation.signs 32 0x60a990a7907697a290a2a072607297617261a0517621a6b0a1b072a0a270716061a992a6a67291726172a0726072b052b071a051a6b0a1b071b0b2a072a072b597a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672b052b071a051a1b0b2a071a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_2_gram153_run0 : Option (Grid 12) := box30328_2_gram153_run0Rows.map Grid.ofRows
private theorem box30328_2_gram153_run0_eq : (box30328_2_gram151_right.bind (run row30328Orientation.signs 32 0x60a990a7907697a290a2a072607297617261a0517621a6b0a1b072a0a270716061a992a6a67291726172a0726072b052b071a051a6b0a1b071b0b2a072a072b597a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672b052b071a051a1b0b2a071a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75)) = box30328_2_gram153_run0 := by decide +kernel

private def box30328_2_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram153_run0.bind (run row30328Orientation.signs 32 0x60a990a7907697a290a2a072607297617261a0517621a6b0a1b072a0a270716061a992a6a67291726172a0726072b052b071a051a6b0a1b071b0b2a072a072b5))).map Grid.toRows)
private def box30328_2_gram153_run32 : Option (Grid 12) := box30328_2_gram153_run32Rows.map Grid.ofRows
private theorem box30328_2_gram153_run32_eq : (box30328_2_gram153_run0.bind (run row30328Orientation.signs 32 0x60a990a7907697a290a2a072607297617261a0517621a6b0a1b072a0a270716061a992a6a67291726172a0726072b052b071a051a6b0a1b071b0b2a072a072b5)) = box30328_2_gram153_run32 := by decide +kernel

private theorem box30328_2_gram153_run : box30328_2_gram151_right.bind (run row30328Orientation.signs 64 0x60a990a7907697a290a2a072607297617261a0517621a6b0a1b072a0a270716061a992a6a67291726172a0726072b052b071a051a6b0a1b071b0b2a072a072b597a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672b052b071a051a1b0b2a071a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75) = box30328_2_gram153_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x60a990a7907697a290a2a072607297617261a0517621a6b0a1b072a0a270716061a992a6a67291726172a0726072b052b071a051a6b0a1b071b0b2a072a072b597a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672b052b071a051a1b0b2a071a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75 box30328_2_gram153_run0_eq (box30328_2_gram153_run32_eq)

def box30328_2_gram153 : Tree 12 := .close 64 0x60a990a7907697a290a2a072607297617261a0517621a6b0a1b072a0a270716061a992a6a67291726172a0726072b052b071a051a6b0a1b071b0b2a072a072b597a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672b052b071a051a1b0b2a071a5b0a5a072b052b2a1a05172a0712072b5a1b5a0b5b2a5ba75
private theorem box30328_2_gram153_checked : box30328_2_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram151_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram153_run (by decide +kernel)

def box30328_2_gram151 : Tree 12 := .split 0 0x0 5 7 (-181319325623257) box30328_2_gram152 box30328_2_gram153
private theorem box30328_2_gram151_checked : box30328_2_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram150_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram151_run box30328_2_gram151_left_eq box30328_2_gram151_right_eq box30328_2_gram152_checked box30328_2_gram153_checked

private def box30328_2_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram150_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_2_gram154_run0 : Option (Grid 12) := box30328_2_gram154_run0Rows.map Grid.ofRows
private theorem box30328_2_gram154_run0_eq : (box30328_2_gram150_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_2_gram154_run0 := by decide +kernel

private theorem box30328_2_gram154_run : box30328_2_gram150_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_2_gram154_run0 :=
  box30328_2_gram154_run0_eq

private def box30328_2_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram154_run0 0 0 5 7 (-181319325623257) false).map Grid.toRows)
private def box30328_2_gram154_left : Option (Grid 12) := box30328_2_gram154_leftRows.map Grid.ofRows
private theorem box30328_2_gram154_left_eq : splitChild? row30328Orientation.signs box30328_2_gram154_run0 0 0 5 7 (-181319325623257) false = box30328_2_gram154_left := by decide +kernel

private def box30328_2_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram154_run0 0 0 5 7 (-181319325623257) true).map Grid.toRows)
private def box30328_2_gram154_right : Option (Grid 12) := box30328_2_gram154_rightRows.map Grid.ofRows
private theorem box30328_2_gram154_right_eq : splitChild? row30328Orientation.signs box30328_2_gram154_run0 0 0 5 7 (-181319325623257) true = box30328_2_gram154_right := by decide +kernel

private def box30328_2_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram154_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_2_gram155_run0 : Option (Grid 12) := box30328_2_gram155_run0Rows.map Grid.ofRows
private theorem box30328_2_gram155_run0_eq : (box30328_2_gram154_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_2_gram155_run0 := by decide +kernel

private theorem box30328_2_gram155_run : box30328_2_gram154_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_2_gram155_run0 :=
  box30328_2_gram155_run0_eq

def box30328_2_gram155 : Tree 12 := .close 1 0x7150
private theorem box30328_2_gram155_checked : box30328_2_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram154_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram155_run (by decide +kernel)

private def box30328_2_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram154_right.bind (run row30328Orientation.signs 32 0x3172607271b072a032a0a372a051a1b032a0a0b5b0a5a372b052b2a072a032a0a372a051a1b072a0327072b5a0b571a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_2_gram156_run0 : Option (Grid 12) := box30328_2_gram156_run0Rows.map Grid.ofRows
private theorem box30328_2_gram156_run0_eq : (box30328_2_gram154_right.bind (run row30328Orientation.signs 32 0x3172607271b072a032a0a372a051a1b032a0a0b5b0a5a372b052b2a072a032a0a372a051a1b072a0327072b5a0b571a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5ba75)) = box30328_2_gram156_run0 := by decide +kernel

private def box30328_2_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram156_run0.bind (run row30328Orientation.signs 2 0x31726072))).map Grid.toRows)
private def box30328_2_gram156_run32 : Option (Grid 12) := box30328_2_gram156_run32Rows.map Grid.ofRows
private theorem box30328_2_gram156_run32_eq : (box30328_2_gram156_run0.bind (run row30328Orientation.signs 2 0x31726072)) = box30328_2_gram156_run32 := by decide +kernel

private theorem box30328_2_gram156_run : box30328_2_gram154_right.bind (run row30328Orientation.signs 34 0x3172607271b072a032a0a372a051a1b032a0a0b5b0a5a372b052b2a072a032a0a372a051a1b072a0327072b5a0b571a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5ba75) = box30328_2_gram156_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x3172607271b072a032a0a372a051a1b032a0a0b5b0a5a372b052b2a072a032a0a372a051a1b072a0327072b5a0b571a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5ba75 box30328_2_gram156_run0_eq (box30328_2_gram156_run32_eq)

private def box30328_2_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram156_run32 0 0 0 5 (168780542729673) false).map Grid.toRows)
private def box30328_2_gram156_left : Option (Grid 12) := box30328_2_gram156_leftRows.map Grid.ofRows
private theorem box30328_2_gram156_left_eq : splitChild? row30328Orientation.signs box30328_2_gram156_run32 0 0 0 5 (168780542729673) false = box30328_2_gram156_left := by decide +kernel

private def box30328_2_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram156_run32 0 0 0 5 (168780542729673) true).map Grid.toRows)
private def box30328_2_gram156_right : Option (Grid 12) := box30328_2_gram156_rightRows.map Grid.ofRows
private theorem box30328_2_gram156_right_eq : splitChild? row30328Orientation.signs box30328_2_gram156_run32 0 0 0 5 (168780542729673) true = box30328_2_gram156_right := by decide +kernel

private def box30328_2_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram156_left.bind (run row30328Orientation.signs 32 0x653232a063b865838653a253a3726532657171b032a0867063b853b7867380738753a253a37263726172b052b2a072a032a0b370531063b8a0b5b0a5a372b05286b1a051a1b071b0b2a072a032a03170b310a0b5b0a561723172b052a0512150))).map Grid.toRows)
private def box30328_2_gram157_run0 : Option (Grid 12) := box30328_2_gram157_run0Rows.map Grid.ofRows
private theorem box30328_2_gram157_run0_eq : (box30328_2_gram156_left.bind (run row30328Orientation.signs 32 0x653232a063b865838653a253a3726532657171b032a0867063b853b7867380738753a253a37263726172b052b2a072a032a0b370531063b8a0b5b0a5a372b05286b1a051a1b071b0b2a072a032a03170b310a0b5b0a561723172b052a0512150)) = box30328_2_gram157_run0 := by decide +kernel

private def box30328_2_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram157_run0.bind (run row30328Orientation.signs 16 0x653232a063b865838653a253a3726532657171b032a0867063b853b786738073))).map Grid.toRows)
private def box30328_2_gram157_run32 : Option (Grid 12) := box30328_2_gram157_run32Rows.map Grid.ofRows
private theorem box30328_2_gram157_run32_eq : (box30328_2_gram157_run0.bind (run row30328Orientation.signs 16 0x653232a063b865838653a253a3726532657171b032a0867063b853b786738073)) = box30328_2_gram157_run32 := by decide +kernel

private theorem box30328_2_gram157_run : box30328_2_gram156_left.bind (run row30328Orientation.signs 48 0x653232a063b865838653a253a3726532657171b032a0867063b853b7867380738753a253a37263726172b052b2a072a032a0b370531063b8a0b5b0a5a372b05286b1a051a1b071b0b2a072a032a03170b310a0b5b0a561723172b052a0512150) = box30328_2_gram157_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x653232a063b865838653a253a3726532657171b032a0867063b853b7867380738753a253a37263726172b052b2a072a032a0b370531063b8a0b5b0a5a372b05286b1a051a1b071b0b2a072a032a03170b310a0b5b0a561723172b052a0512150 box30328_2_gram157_run0_eq (box30328_2_gram157_run32_eq)

def box30328_2_gram157 : Tree 12 := .close 48 0x653232a063b865838653a253a3726532657171b032a0867063b853b7867380738753a253a37263726172b052b2a072a032a0b370531063b8a0b5b0a5a372b05286b1a051a1b071b0b2a072a032a03170b310a0b5b0a561723172b052a0512150
private theorem box30328_2_gram157_checked : box30328_2_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram156_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram157_run (by decide +kernel)

private def box30328_2_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram156_right.bind (run row30328Orientation.signs 32 0x87628732726132a061a982b6a2b572b5a0b571a58253a37291726172b052a6b0a1b0b2a032a0867092a6a2b5a0b5b1a571a5b0a582738073875397a2a372b052a051ba21a6b0a1b0b2a0531092a6a0b5b0a5a672a6b03170725071502150))).map Grid.toRows)
private def box30328_2_gram158_run0 : Option (Grid 12) := box30328_2_gram158_run0Rows.map Grid.ofRows
private theorem box30328_2_gram158_run0_eq : (box30328_2_gram156_right.bind (run row30328Orientation.signs 32 0x87628732726132a061a982b6a2b572b5a0b571a58253a37291726172b052a6b0a1b0b2a032a0867092a6a2b5a0b5b1a571a5b0a582738073875397a2a372b052a051ba21a6b0a1b0b2a0531092a6a0b5b0a5a672a6b03170725071502150)) = box30328_2_gram158_run0 := by decide +kernel

private def box30328_2_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram158_run0.bind (run row30328Orientation.signs 15 0x87628732726132a061a982b6a2b572b5a0b571a58253a37291726172b052))).map Grid.toRows)
private def box30328_2_gram158_run32 : Option (Grid 12) := box30328_2_gram158_run32Rows.map Grid.ofRows
private theorem box30328_2_gram158_run32_eq : (box30328_2_gram158_run0.bind (run row30328Orientation.signs 15 0x87628732726132a061a982b6a2b572b5a0b571a58253a37291726172b052)) = box30328_2_gram158_run32 := by decide +kernel

private theorem box30328_2_gram158_run : box30328_2_gram156_right.bind (run row30328Orientation.signs 47 0x87628732726132a061a982b6a2b572b5a0b571a58253a37291726172b052a6b0a1b0b2a032a0867092a6a2b5a0b5b1a571a5b0a582738073875397a2a372b052a051ba21a6b0a1b0b2a0531092a6a0b5b0a5a672a6b03170725071502150) = box30328_2_gram158_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x87628732726132a061a982b6a2b572b5a0b571a58253a37291726172b052a6b0a1b0b2a032a0867092a6a2b5a0b5b1a571a5b0a582738073875397a2a372b052a051ba21a6b0a1b0b2a0531092a6a0b5b0a5a672a6b03170725071502150 box30328_2_gram158_run0_eq (box30328_2_gram158_run32_eq)

def box30328_2_gram158 : Tree 12 := .close 47 0x87628732726132a061a982b6a2b572b5a0b571a58253a37291726172b052a6b0a1b0b2a032a0867092a6a2b5a0b5b1a571a5b0a582738073875397a2a372b052a051ba21a6b0a1b0b2a0531092a6a0b5b0a5a672a6b03170725071502150
private theorem box30328_2_gram158_checked : box30328_2_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram156_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram158_run (by decide +kernel)

def box30328_2_gram156 : Tree 12 := .split 34 0x3172607271b072a032a0a372a051a1b032a0a0b5b0a5a372b052b2a072a032a0a372a051a1b072a0327072b5a0b571a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5ba75 0 5 (168780542729673) box30328_2_gram157 box30328_2_gram158
private theorem box30328_2_gram156_checked : box30328_2_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram154_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram156_run box30328_2_gram156_left_eq box30328_2_gram156_right_eq box30328_2_gram157_checked box30328_2_gram158_checked

def box30328_2_gram154 : Tree 12 := .split 1 0xa073 5 7 (-181319325623257) box30328_2_gram155 box30328_2_gram156
private theorem box30328_2_gram154_checked : box30328_2_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram150_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram154_run box30328_2_gram154_left_eq box30328_2_gram154_right_eq box30328_2_gram155_checked box30328_2_gram156_checked

def box30328_2_gram150 : Tree 12 := .split 6 0xa0516120a1b2b052b2a12150 0 7 (85803722768117) box30328_2_gram151 box30328_2_gram154
private theorem box30328_2_gram150_checked : box30328_2_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram149_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram150_run box30328_2_gram150_left_eq box30328_2_gram150_right_eq box30328_2_gram151_checked box30328_2_gram154_checked

private def box30328_2_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram149_right.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_2_gram159_run0 : Option (Grid 12) := box30328_2_gram159_run0Rows.map Grid.ofRows
private theorem box30328_2_gram159_run0_eq : (box30328_2_gram149_right.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_2_gram159_run0 := by decide +kernel

private theorem box30328_2_gram159_run : box30328_2_gram149_right.bind (run row30328Orientation.signs 2 0x61202150) = box30328_2_gram159_run0 :=
  box30328_2_gram159_run0_eq

private def box30328_2_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram159_run0 0 0 0 7 (85803722768117) false).map Grid.toRows)
private def box30328_2_gram159_left : Option (Grid 12) := box30328_2_gram159_leftRows.map Grid.ofRows
private theorem box30328_2_gram159_left_eq : splitChild? row30328Orientation.signs box30328_2_gram159_run0 0 0 0 7 (85803722768117) false = box30328_2_gram159_left := by decide +kernel

private def box30328_2_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram159_run0 0 0 0 7 (85803722768117) true).map Grid.toRows)
private def box30328_2_gram159_right : Option (Grid 12) := box30328_2_gram159_rightRows.map Grid.ofRows
private theorem box30328_2_gram159_right_eq : splitChild? row30328Orientation.signs box30328_2_gram159_run0 0 0 0 7 (85803722768117) true = box30328_2_gram159_right := by decide +kernel

private theorem box30328_2_gram160_run : box30328_2_gram159_left.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram159_left :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram159_left

private def box30328_2_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram159_left 0 0 5 7 (-181319325623257) false).map Grid.toRows)
private def box30328_2_gram160_left : Option (Grid 12) := box30328_2_gram160_leftRows.map Grid.ofRows
private theorem box30328_2_gram160_left_eq : splitChild? row30328Orientation.signs box30328_2_gram159_left 0 0 5 7 (-181319325623257) false = box30328_2_gram160_left := by decide +kernel

private def box30328_2_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram159_left 0 0 5 7 (-181319325623257) true).map Grid.toRows)
private def box30328_2_gram160_right : Option (Grid 12) := box30328_2_gram160_rightRows.map Grid.ofRows
private theorem box30328_2_gram160_right_eq : splitChild? row30328Orientation.signs box30328_2_gram159_left 0 0 5 7 (-181319325623257) true = box30328_2_gram160_right := by decide +kernel

private def box30328_2_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram160_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_2_gram161_run0 : Option (Grid 12) := box30328_2_gram161_run0Rows.map Grid.ofRows
private theorem box30328_2_gram161_run0_eq : (box30328_2_gram160_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_2_gram161_run0 := by decide +kernel

private theorem box30328_2_gram161_run : box30328_2_gram160_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_2_gram161_run0 :=
  box30328_2_gram161_run0_eq

def box30328_2_gram161 : Tree 12 := .close 1 0x7150
private theorem box30328_2_gram161_checked : box30328_2_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram160_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram161_run (by decide +kernel)

private def box30328_2_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram160_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a092a672b5a0b571a5b0a5b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b052b2a1a1b5b0a5ba75))).map Grid.toRows)
private def box30328_2_gram162_run0 : Option (Grid 12) := box30328_2_gram162_run0Rows.map Grid.ofRows
private theorem box30328_2_gram162_run0_eq : (box30328_2_gram160_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a092a672b5a0b571a5b0a5b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b052b2a1a1b5b0a5ba75)) = box30328_2_gram162_run0 := by decide +kernel

private def box30328_2_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram162_run0.bind (run row30328Orientation.signs 5 0xa0b5b0a5b0a2a0b1ba21))).map Grid.toRows)
private def box30328_2_gram162_run32 : Option (Grid 12) := box30328_2_gram162_run32Rows.map Grid.ofRows
private theorem box30328_2_gram162_run32_eq : (box30328_2_gram162_run0.bind (run row30328Orientation.signs 5 0xa0b5b0a5b0a2a0b1ba21)) = box30328_2_gram162_run32 := by decide +kernel

private theorem box30328_2_gram162_run : box30328_2_gram160_right.bind (run row30328Orientation.signs 37 0xa0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a092a672b5a0b571a5b0a5b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b052b2a1a1b5b0a5ba75) = box30328_2_gram162_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xa0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a092a672b5a0b571a5b0a5b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b052b2a1a1b5b0a5ba75 box30328_2_gram162_run0_eq (box30328_2_gram162_run32_eq)

private def box30328_2_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram162_run32 0 0 0 5 (192488205575832) false).map Grid.toRows)
private def box30328_2_gram162_left : Option (Grid 12) := box30328_2_gram162_leftRows.map Grid.ofRows
private theorem box30328_2_gram162_left_eq : splitChild? row30328Orientation.signs box30328_2_gram162_run32 0 0 0 5 (192488205575832) false = box30328_2_gram162_left := by decide +kernel

private def box30328_2_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram162_run32 0 0 0 5 (192488205575832) true).map Grid.toRows)
private def box30328_2_gram162_right : Option (Grid 12) := box30328_2_gram162_rightRows.map Grid.ofRows
private theorem box30328_2_gram162_right_eq : splitChild? row30328Orientation.signs box30328_2_gram162_run32 0 0 0 5 (192488205575832) true = box30328_2_gram162_right := by decide +kernel

private def box30328_2_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram162_left.bind (run row30328Orientation.signs 32 0x72b1b271b261726172a0716061a9a2b5a0b5b1a5a672917261726072b052b271a051ba21a6b0a1b071b072a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b071b0b2a02150))).map Grid.toRows)
private def box30328_2_gram163_run0 : Option (Grid 12) := box30328_2_gram163_run0Rows.map Grid.ofRows
private theorem box30328_2_gram163_run0_eq : (box30328_2_gram162_left.bind (run row30328Orientation.signs 32 0x72b1b271b261726172a0716061a9a2b5a0b5b1a5a672917261726072b052b271a051ba21a6b0a1b071b072a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b071b0b2a02150)) = box30328_2_gram163_run0 := by decide +kernel

private def box30328_2_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram163_run0.bind (run row30328Orientation.signs 6 0x72b1b271b261726172a07160))).map Grid.toRows)
private def box30328_2_gram163_run32 : Option (Grid 12) := box30328_2_gram163_run32Rows.map Grid.ofRows
private theorem box30328_2_gram163_run32_eq : (box30328_2_gram163_run0.bind (run row30328Orientation.signs 6 0x72b1b271b261726172a07160)) = box30328_2_gram163_run32 := by decide +kernel

private theorem box30328_2_gram163_run : box30328_2_gram162_left.bind (run row30328Orientation.signs 38 0x72b1b271b261726172a0716061a9a2b5a0b5b1a5a672917261726072b052b271a051ba21a6b0a1b071b072a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b071b0b2a02150) = box30328_2_gram163_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x72b1b271b261726172a0716061a9a2b5a0b5b1a5a672917261726072b052b271a051ba21a6b0a1b071b072a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b071b0b2a02150 box30328_2_gram163_run0_eq (box30328_2_gram163_run32_eq)

def box30328_2_gram163 : Tree 12 := .close 38 0x72b1b271b261726172a0716061a9a2b5a0b5b1a5a672917261726072b052b271a051ba21a6b0a1b071b072a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b071b0b2a02150
private theorem box30328_2_gram163_checked : box30328_2_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram162_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram163_run (by decide +kernel)

private def box30328_2_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram162_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_2_gram164_run0 : Option (Grid 12) := box30328_2_gram164_run0Rows.map Grid.ofRows
private theorem box30328_2_gram164_run0_eq : (box30328_2_gram162_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_2_gram164_run0 := by decide +kernel

private theorem box30328_2_gram164_run : box30328_2_gram162_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_2_gram164_run0 :=
  box30328_2_gram164_run0_eq

def box30328_2_gram164 : Tree 12 := .close 1 0x7150
private theorem box30328_2_gram164_checked : box30328_2_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram162_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram164_run (by decide +kernel)

def box30328_2_gram162 : Tree 12 := .split 37 0xa0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a092a672b5a0b571a5b0a5b0a2a0b1a1b0b2a0b0a2a0b1a1b0b2a0a0b5b052b2a1a1b5b0a5ba75 0 5 (192488205575832) box30328_2_gram163 box30328_2_gram164
private theorem box30328_2_gram162_checked : box30328_2_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram160_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram162_run box30328_2_gram162_left_eq box30328_2_gram162_right_eq box30328_2_gram163_checked box30328_2_gram164_checked

def box30328_2_gram160 : Tree 12 := .split 0 0x0 5 7 (-181319325623257) box30328_2_gram161 box30328_2_gram162
private theorem box30328_2_gram160_checked : box30328_2_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram159_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram160_run box30328_2_gram160_left_eq box30328_2_gram160_right_eq box30328_2_gram161_checked box30328_2_gram162_checked

private def box30328_2_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram159_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_2_gram165_run0 : Option (Grid 12) := box30328_2_gram165_run0Rows.map Grid.ofRows
private theorem box30328_2_gram165_run0_eq : (box30328_2_gram159_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_2_gram165_run0 := by decide +kernel

private theorem box30328_2_gram165_run : box30328_2_gram159_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_2_gram165_run0 :=
  box30328_2_gram165_run0_eq

def box30328_2_gram165 : Tree 12 := .close 1 0x7150
private theorem box30328_2_gram165_checked : box30328_2_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram159_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram165_run (by decide +kernel)

def box30328_2_gram159 : Tree 12 := .split 2 0x61202150 0 7 (85803722768117) box30328_2_gram160 box30328_2_gram165
private theorem box30328_2_gram159_checked : box30328_2_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram149_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram159_run box30328_2_gram159_left_eq box30328_2_gram159_right_eq box30328_2_gram160_checked box30328_2_gram165_checked

def box30328_2_gram149 : Tree 12 := .split 1 0xba75 0 5 (180634374152753) box30328_2_gram150 box30328_2_gram159
theorem box30328_2_gram149_checked : box30328_2_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram148_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram149_run box30328_2_gram149_left_eq box30328_2_gram149_right_eq box30328_2_gram150_checked box30328_2_gram159_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
