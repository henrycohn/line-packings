module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box13.Bounds

/-! # Gram checks for row 12109 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12109_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram0_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_13_gram34_run0 : Option (Grid 12) := box12109_13_gram34_run0Rows.map Grid.ofRows
private theorem box12109_13_gram34_run0_eq : (box12109_13_gram0_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_13_gram34_run0 := by decide +kernel

private theorem box12109_13_gram34_run : box12109_13_gram0_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_13_gram34_run0 :=
  box12109_13_gram34_run0_eq

private def box12109_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram34_run0 0 0 2 3 (91611540871397) false).map Grid.toRows)
private def box12109_13_gram34_left : Option (Grid 12) := box12109_13_gram34_leftRows.map Grid.ofRows
private theorem box12109_13_gram34_left_eq : splitChild? row12109Orientation.signs box12109_13_gram34_run0 0 0 2 3 (91611540871397) false = box12109_13_gram34_left := by decide +kernel

private def box12109_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram34_run0 0 0 2 3 (91611540871397) true).map Grid.toRows)
private def box12109_13_gram34_right : Option (Grid 12) := box12109_13_gram34_rightRows.map Grid.ofRows
private theorem box12109_13_gram34_right_eq : splitChild? row12109Orientation.signs box12109_13_gram34_run0 0 0 2 3 (91611540871397) true = box12109_13_gram34_right := by decide +kernel

private theorem box12109_13_gram35_run : box12109_13_gram34_left.bind (run row12109Orientation.signs 0 0x0) = box12109_13_gram34_left :=
  run_from_zero row12109Orientation.signs 0 box12109_13_gram34_left

private def box12109_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram34_left 0 0 2 8 (-73001715535640) false).map Grid.toRows)
private def box12109_13_gram35_left : Option (Grid 12) := box12109_13_gram35_leftRows.map Grid.ofRows
private theorem box12109_13_gram35_left_eq : splitChild? row12109Orientation.signs box12109_13_gram34_left 0 0 2 8 (-73001715535640) false = box12109_13_gram35_left := by decide +kernel

private def box12109_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram34_left 0 0 2 8 (-73001715535640) true).map Grid.toRows)
private def box12109_13_gram35_right : Option (Grid 12) := box12109_13_gram35_rightRows.map Grid.ofRows
private theorem box12109_13_gram35_right_eq : splitChild? row12109Orientation.signs box12109_13_gram34_left 0 0 2 8 (-73001715535640) true = box12109_13_gram35_right := by decide +kernel

private def box12109_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram35_left.bind (run row12109Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12109_13_gram36_run0 : Option (Grid 12) := box12109_13_gram36_run0Rows.map Grid.ofRows
private theorem box12109_13_gram36_run0_eq : (box12109_13_gram35_left.bind (run row12109Orientation.signs 1 0xa285)) = box12109_13_gram36_run0 := by decide +kernel

private theorem box12109_13_gram36_run : box12109_13_gram35_left.bind (run row12109Orientation.signs 1 0xa285) = box12109_13_gram36_run0 :=
  box12109_13_gram36_run0_eq

private def box12109_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram36_run0 0 0 2 3 (59646916486862) false).map Grid.toRows)
private def box12109_13_gram36_left : Option (Grid 12) := box12109_13_gram36_leftRows.map Grid.ofRows
private theorem box12109_13_gram36_left_eq : splitChild? row12109Orientation.signs box12109_13_gram36_run0 0 0 2 3 (59646916486862) false = box12109_13_gram36_left := by decide +kernel

private def box12109_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram36_run0 0 0 2 3 (59646916486862) true).map Grid.toRows)
private def box12109_13_gram36_right : Option (Grid 12) := box12109_13_gram36_rightRows.map Grid.ofRows
private theorem box12109_13_gram36_right_eq : splitChild? row12109Orientation.signs box12109_13_gram36_run0 0 0 2 3 (59646916486862) true = box12109_13_gram36_right := by decide +kernel

private def box12109_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram36_left.bind (run row12109Orientation.signs 7 0x728572a3b8a7a387a832a2532130))).map Grid.toRows)
private def box12109_13_gram37_run0 : Option (Grid 12) := box12109_13_gram37_run0Rows.map Grid.ofRows
private theorem box12109_13_gram37_run0_eq : (box12109_13_gram36_left.bind (run row12109Orientation.signs 7 0x728572a3b8a7a387a832a2532130)) = box12109_13_gram37_run0 := by decide +kernel

private theorem box12109_13_gram37_run : box12109_13_gram36_left.bind (run row12109Orientation.signs 7 0x728572a3b8a7a387a832a2532130) = box12109_13_gram37_run0 :=
  box12109_13_gram37_run0_eq

private def box12109_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram37_run0 0 0 2 8 (-95661427252296) false).map Grid.toRows)
private def box12109_13_gram37_left : Option (Grid 12) := box12109_13_gram37_leftRows.map Grid.ofRows
private theorem box12109_13_gram37_left_eq : splitChild? row12109Orientation.signs box12109_13_gram37_run0 0 0 2 8 (-95661427252296) false = box12109_13_gram37_left := by decide +kernel

private def box12109_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram37_run0 0 0 2 8 (-95661427252296) true).map Grid.toRows)
private def box12109_13_gram37_right : Option (Grid 12) := box12109_13_gram37_rightRows.map Grid.ofRows
private theorem box12109_13_gram37_right_eq : splitChild? row12109Orientation.signs box12109_13_gram37_run0 0 0 2 8 (-95661427252296) true = box12109_13_gram37_right := by decide +kernel

private def box12109_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram37_left.bind (run row12109Orientation.signs 2 0xa2857283))).map Grid.toRows)
private def box12109_13_gram38_run0 : Option (Grid 12) := box12109_13_gram38_run0Rows.map Grid.ofRows
private theorem box12109_13_gram38_run0_eq : (box12109_13_gram37_left.bind (run row12109Orientation.signs 2 0xa2857283)) = box12109_13_gram38_run0 := by decide +kernel

private theorem box12109_13_gram38_run : box12109_13_gram37_left.bind (run row12109Orientation.signs 2 0xa2857283) = box12109_13_gram38_run0 :=
  box12109_13_gram38_run0_eq

private def box12109_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram38_run0 0 0 2 3 (43664604294595) false).map Grid.toRows)
private def box12109_13_gram38_left : Option (Grid 12) := box12109_13_gram38_leftRows.map Grid.ofRows
private theorem box12109_13_gram38_left_eq : splitChild? row12109Orientation.signs box12109_13_gram38_run0 0 0 2 3 (43664604294595) false = box12109_13_gram38_left := by decide +kernel

private def box12109_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram38_run0 0 0 2 3 (43664604294595) true).map Grid.toRows)
private def box12109_13_gram38_right : Option (Grid 12) := box12109_13_gram38_rightRows.map Grid.ofRows
private theorem box12109_13_gram38_right_eq : splitChild? row12109Orientation.signs box12109_13_gram38_run0 0 0 2 3 (43664604294595) true = box12109_13_gram38_right := by decide +kernel

private def box12109_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram38_left.bind (run row12109Orientation.signs 30 0xb296b2a3b983b3829382937292b6b296b2a3928393a2b372b9a7a98792b6b296b285a285a832b9a7b8a7a987a387a8329271a387a2857283a8322130))).map Grid.toRows)
private def box12109_13_gram39_run0 : Option (Grid 12) := box12109_13_gram39_run0Rows.map Grid.ofRows
private theorem box12109_13_gram39_run0_eq : (box12109_13_gram38_left.bind (run row12109Orientation.signs 30 0xb296b2a3b983b3829382937292b6b296b2a3928393a2b372b9a7a98792b6b296b285a285a832b9a7b8a7a987a387a8329271a387a2857283a8322130)) = box12109_13_gram39_run0 := by decide +kernel

private theorem box12109_13_gram39_run : box12109_13_gram38_left.bind (run row12109Orientation.signs 30 0xb296b2a3b983b3829382937292b6b296b2a3928393a2b372b9a7a98792b6b296b285a285a832b9a7b8a7a987a387a8329271a387a2857283a8322130) = box12109_13_gram39_run0 :=
  box12109_13_gram39_run0_eq

def box12109_13_gram39 : Tree 12 := .close 30 0xb296b2a3b983b3829382937292b6b296b2a3928393a2b372b9a7a98792b6b296b285a285a832b9a7b8a7a987a387a8329271a387a2857283a8322130
private theorem box12109_13_gram39_checked : box12109_13_gram39.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram39_run (by decide +kernel)

private def box12109_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram38_right.bind (run row12109Orientation.signs 8 0x72434271432142a74297728392712130))).map Grid.toRows)
private def box12109_13_gram40_run0 : Option (Grid 12) := box12109_13_gram40_run0Rows.map Grid.ofRows
private theorem box12109_13_gram40_run0_eq : (box12109_13_gram38_right.bind (run row12109Orientation.signs 8 0x72434271432142a74297728392712130)) = box12109_13_gram40_run0 := by decide +kernel

private theorem box12109_13_gram40_run : box12109_13_gram38_right.bind (run row12109Orientation.signs 8 0x72434271432142a74297728392712130) = box12109_13_gram40_run0 :=
  box12109_13_gram40_run0_eq

def box12109_13_gram40 : Tree 12 := .close 8 0x72434271432142a74297728392712130
private theorem box12109_13_gram40_checked : box12109_13_gram40.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram40_run (by decide +kernel)

def box12109_13_gram38 : Tree 12 := .split 2 0xa2857283 2 3 (43664604294595) box12109_13_gram39 box12109_13_gram40
private theorem box12109_13_gram38_checked : box12109_13_gram38.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram38_run box12109_13_gram38_left_eq box12109_13_gram38_right_eq box12109_13_gram39_checked box12109_13_gram40_checked

private def box12109_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram37_right.bind (run row12109Orientation.signs 32 0x8432423143212130329842a74297438792b6b283928393a2a982b3724310b9a792b6a28572a3b283a982b372a83292714031b9a7b8a784a7a987a387438792b6b285a28572a3b283b372a832b9a7b8a784a7a987a387b285a2857283a832))).map Grid.toRows)
private def box12109_13_gram41_run0 : Option (Grid 12) := box12109_13_gram41_run0Rows.map Grid.ofRows
private theorem box12109_13_gram41_run0_eq : (box12109_13_gram37_right.bind (run row12109Orientation.signs 32 0x8432423143212130329842a74297438792b6b283928393a2a982b3724310b9a792b6a28572a3b283a982b372a83292714031b9a7b8a784a7a987a387438792b6b285a28572a3b283b372a832b9a7b8a784a7a987a387b285a2857283a832)) = box12109_13_gram41_run0 := by decide +kernel

private def box12109_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram41_run0.bind (run row12109Orientation.signs 15 0x8432423143212130329842a74297438792b6b283928393a2a982b3724310))).map Grid.toRows)
private def box12109_13_gram41_run32 : Option (Grid 12) := box12109_13_gram41_run32Rows.map Grid.ofRows
private theorem box12109_13_gram41_run32_eq : (box12109_13_gram41_run0.bind (run row12109Orientation.signs 15 0x8432423143212130329842a74297438792b6b283928393a2a982b3724310)) = box12109_13_gram41_run32 := by decide +kernel

private theorem box12109_13_gram41_run : box12109_13_gram37_right.bind (run row12109Orientation.signs 47 0x8432423143212130329842a74297438792b6b283928393a2a982b3724310b9a792b6a28572a3b283a982b372a83292714031b9a7b8a784a7a987a387438792b6b285a28572a3b283b372a832b9a7b8a784a7a987a387b285a2857283a832) = box12109_13_gram41_run32 :=
  run_from_eq row12109Orientation.signs 32 15 0x8432423143212130329842a74297438792b6b283928393a2a982b3724310b9a792b6a28572a3b283a982b372a83292714031b9a7b8a784a7a987a387438792b6b285a28572a3b283b372a832b9a7b8a784a7a987a387b285a2857283a832 box12109_13_gram41_run0_eq (box12109_13_gram41_run32_eq)

def box12109_13_gram41 : Tree 12 := .close 47 0x8432423143212130329842a74297438792b6b283928393a2a982b3724310b9a792b6a28572a3b283a982b372a83292714031b9a7b8a784a7a987a387438792b6b285a28572a3b283b372a832b9a7b8a784a7a987a387b285a2857283a832
private theorem box12109_13_gram41_checked : box12109_13_gram41.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram41_run (by decide +kernel)

def box12109_13_gram37 : Tree 12 := .split 7 0x728572a3b8a7a387a832a2532130 2 8 (-95661427252296) box12109_13_gram38 box12109_13_gram41
private theorem box12109_13_gram37_checked : box12109_13_gram37.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram37_run box12109_13_gram37_left_eq box12109_13_gram37_right_eq box12109_13_gram38_checked box12109_13_gram41_checked

private def box12109_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram36_right.bind (run row12109Orientation.signs 5 0x51a4a1327283a2532130))).map Grid.toRows)
private def box12109_13_gram42_run0 : Option (Grid 12) := box12109_13_gram42_run0Rows.map Grid.ofRows
private theorem box12109_13_gram42_run0_eq : (box12109_13_gram36_right.bind (run row12109Orientation.signs 5 0x51a4a1327283a2532130)) = box12109_13_gram42_run0 := by decide +kernel

private theorem box12109_13_gram42_run : box12109_13_gram36_right.bind (run row12109Orientation.signs 5 0x51a4a1327283a2532130) = box12109_13_gram42_run0 :=
  box12109_13_gram42_run0_eq

private def box12109_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram42_run0 0 0 2 8 (-95661427252296) false).map Grid.toRows)
private def box12109_13_gram42_left : Option (Grid 12) := box12109_13_gram42_leftRows.map Grid.ofRows
private theorem box12109_13_gram42_left_eq : splitChild? row12109Orientation.signs box12109_13_gram42_run0 0 0 2 8 (-95661427252296) false = box12109_13_gram42_left := by decide +kernel

private def box12109_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram42_run0 0 0 2 8 (-95661427252296) true).map Grid.toRows)
private def box12109_13_gram42_right : Option (Grid 12) := box12109_13_gram42_rightRows.map Grid.ofRows
private theorem box12109_13_gram42_right_eq : splitChild? row12109Orientation.signs box12109_13_gram42_run0 0 0 2 8 (-95661427252296) true = box12109_13_gram42_right := by decide +kernel

private def box12109_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram42_left.bind (run row12109Orientation.signs 2 0xb2857285))).map Grid.toRows)
private def box12109_13_gram43_run0 : Option (Grid 12) := box12109_13_gram43_run0Rows.map Grid.ofRows
private theorem box12109_13_gram43_run0_eq : (box12109_13_gram42_left.bind (run row12109Orientation.signs 2 0xb2857285)) = box12109_13_gram43_run0 := by decide +kernel

private theorem box12109_13_gram43_run : box12109_13_gram42_left.bind (run row12109Orientation.signs 2 0xb2857285) = box12109_13_gram43_run0 :=
  box12109_13_gram43_run0_eq

private def box12109_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram43_run0 0 0 2 3 (75629228679129) false).map Grid.toRows)
private def box12109_13_gram43_left : Option (Grid 12) := box12109_13_gram43_leftRows.map Grid.ofRows
private theorem box12109_13_gram43_left_eq : splitChild? row12109Orientation.signs box12109_13_gram43_run0 0 0 2 3 (75629228679129) false = box12109_13_gram43_left := by decide +kernel

private def box12109_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram43_run0 0 0 2 3 (75629228679129) true).map Grid.toRows)
private def box12109_13_gram43_right : Option (Grid 12) := box12109_13_gram43_rightRows.map Grid.ofRows
private theorem box12109_13_gram43_right_eq : splitChild? row12109Orientation.signs box12109_13_gram43_run0 0 0 2 3 (75629228679129) true = box12109_13_gram43_right := by decide +kernel

private def box12109_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram43_left.bind (run row12109Orientation.signs 7 0x75a9b2969582b962927172832130))).map Grid.toRows)
private def box12109_13_gram44_run0 : Option (Grid 12) := box12109_13_gram44_run0Rows.map Grid.ofRows
private theorem box12109_13_gram44_run0_eq : (box12109_13_gram43_left.bind (run row12109Orientation.signs 7 0x75a9b2969582b962927172832130)) = box12109_13_gram44_run0 := by decide +kernel

private theorem box12109_13_gram44_run : box12109_13_gram43_left.bind (run row12109Orientation.signs 7 0x75a9b2969582b962927172832130) = box12109_13_gram44_run0 :=
  box12109_13_gram44_run0_eq

private def box12109_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram44_run0 0 0 2 8 (-106991283110624) false).map Grid.toRows)
private def box12109_13_gram44_left : Option (Grid 12) := box12109_13_gram44_leftRows.map Grid.ofRows
private theorem box12109_13_gram44_left_eq : splitChild? row12109Orientation.signs box12109_13_gram44_run0 0 0 2 8 (-106991283110624) false = box12109_13_gram44_left := by decide +kernel

private def box12109_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram44_run0 0 0 2 8 (-106991283110624) true).map Grid.toRows)
private def box12109_13_gram44_right : Option (Grid 12) := box12109_13_gram44_rightRows.map Grid.ofRows
private theorem box12109_13_gram44_right_eq : splitChild? row12109Orientation.signs box12109_13_gram44_run0 0 0 2 8 (-106991283110624) true = box12109_13_gram44_right := by decide +kernel

private def box12109_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram44_left.bind (run row12109Orientation.signs 32 0xb172b162b2617241429661946482b18261828452b2967285b1a4b4a2b1a286929182917281526152a13251329271427175a94297b28572857283a2539582658253828132))).map Grid.toRows)
private def box12109_13_gram45_run0 : Option (Grid 12) := box12109_13_gram45_run0Rows.map Grid.ofRows
private theorem box12109_13_gram45_run0_eq : (box12109_13_gram44_left.bind (run row12109Orientation.signs 32 0xb172b162b2617241429661946482b18261828452b2967285b1a4b4a2b1a286929182917281526152a13251329271427175a94297b28572857283a2539582658253828132)) = box12109_13_gram45_run0 := by decide +kernel

private def box12109_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram45_run0.bind (run row12109Orientation.signs 2 0xb172b162))).map Grid.toRows)
private def box12109_13_gram45_run32 : Option (Grid 12) := box12109_13_gram45_run32Rows.map Grid.ofRows
private theorem box12109_13_gram45_run32_eq : (box12109_13_gram45_run0.bind (run row12109Orientation.signs 2 0xb172b162)) = box12109_13_gram45_run32 := by decide +kernel

private theorem box12109_13_gram45_run : box12109_13_gram44_left.bind (run row12109Orientation.signs 34 0xb172b162b2617241429661946482b18261828452b2967285b1a4b4a2b1a286929182917281526152a13251329271427175a94297b28572857283a2539582658253828132) = box12109_13_gram45_run32 :=
  run_from_eq row12109Orientation.signs 32 2 0xb172b162b2617241429661946482b18261828452b2967285b1a4b4a2b1a286929182917281526152a13251329271427175a94297b28572857283a2539582658253828132 box12109_13_gram45_run0_eq (box12109_13_gram45_run32_eq)

def box12109_13_gram45 : Tree 12 := .close 34 0xb172b162b2617241429661946482b18261828452b2967285b1a4b4a2b1a286929182917281526152a13251329271427175a94297b28572857283a2539582658253828132
private theorem box12109_13_gram45_checked : box12109_13_gram45.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram45_run (by decide +kernel)

private def box12109_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram44_right.bind (run row12109Orientation.signs 4 0x724142a742977283))).map Grid.toRows)
private def box12109_13_gram46_run0 : Option (Grid 12) := box12109_13_gram46_run0Rows.map Grid.ofRows
private theorem box12109_13_gram46_run0_eq : (box12109_13_gram44_right.bind (run row12109Orientation.signs 4 0x724142a742977283)) = box12109_13_gram46_run0 := by decide +kernel

private theorem box12109_13_gram46_run : box12109_13_gram44_right.bind (run row12109Orientation.signs 4 0x724142a742977283) = box12109_13_gram46_run0 :=
  box12109_13_gram46_run0_eq

def box12109_13_gram46 : Tree 12 := .close 4 0x724142a742977283
private theorem box12109_13_gram46_checked : box12109_13_gram46.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram46_run (by decide +kernel)

def box12109_13_gram44 : Tree 12 := .split 7 0x75a9b2969582b962927172832130 2 8 (-106991283110624) box12109_13_gram45 box12109_13_gram46
private theorem box12109_13_gram44_checked : box12109_13_gram44.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram44_run box12109_13_gram44_left_eq box12109_13_gram44_right_eq box12109_13_gram45_checked box12109_13_gram46_checked

private def box12109_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram43_right.bind (run row12109Orientation.signs 21 0x82b6b296b98586929582b962927172414296648291728452427142977285869292717521728351322130))).map Grid.toRows)
private def box12109_13_gram47_run0 : Option (Grid 12) := box12109_13_gram47_run0Rows.map Grid.ofRows
private theorem box12109_13_gram47_run0_eq : (box12109_13_gram43_right.bind (run row12109Orientation.signs 21 0x82b6b296b98586929582b962927172414296648291728452427142977285869292717521728351322130)) = box12109_13_gram47_run0 := by decide +kernel

private theorem box12109_13_gram47_run : box12109_13_gram43_right.bind (run row12109Orientation.signs 21 0x82b6b296b98586929582b962927172414296648291728452427142977285869292717521728351322130) = box12109_13_gram47_run0 :=
  box12109_13_gram47_run0_eq

def box12109_13_gram47 : Tree 12 := .close 21 0x82b6b296b98586929582b962927172414296648291728452427142977285869292717521728351322130
private theorem box12109_13_gram47_checked : box12109_13_gram47.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram47_run (by decide +kernel)

def box12109_13_gram43 : Tree 12 := .split 2 0xb2857285 2 3 (75629228679129) box12109_13_gram44 box12109_13_gram47
private theorem box12109_13_gram43_checked : box12109_13_gram43.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram43_run box12109_13_gram43_left_eq box12109_13_gram43_right_eq box12109_13_gram44_checked box12109_13_gram47_checked

private def box12109_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram42_right.bind (run row12109Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12109_13_gram48_run0 : Option (Grid 12) := box12109_13_gram48_run0Rows.map Grid.ofRows
private theorem box12109_13_gram48_run0_eq : (box12109_13_gram42_right.bind (run row12109Orientation.signs 1 0x7285)) = box12109_13_gram48_run0 := by decide +kernel

private theorem box12109_13_gram48_run : box12109_13_gram42_right.bind (run row12109Orientation.signs 1 0x7285) = box12109_13_gram48_run0 :=
  box12109_13_gram48_run0_eq

private def box12109_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram48_run0 0 0 2 3 (75629228679129) false).map Grid.toRows)
private def box12109_13_gram48_left : Option (Grid 12) := box12109_13_gram48_leftRows.map Grid.ofRows
private theorem box12109_13_gram48_left_eq : splitChild? row12109Orientation.signs box12109_13_gram48_run0 0 0 2 3 (75629228679129) false = box12109_13_gram48_left := by decide +kernel

private def box12109_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram48_run0 0 0 2 3 (75629228679129) true).map Grid.toRows)
private def box12109_13_gram48_right : Option (Grid 12) := box12109_13_gram48_rightRows.map Grid.ofRows
private theorem box12109_13_gram48_right_eq : splitChild? row12109Orientation.signs box12109_13_gram48_run0 0 0 2 3 (75629228679129) true = box12109_13_gram48_right := by decide +kernel

private def box12109_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram48_left.bind (run row12109Orientation.signs 8 0x842184a742a742977283a83281329271))).map Grid.toRows)
private def box12109_13_gram49_run0 : Option (Grid 12) := box12109_13_gram49_run0Rows.map Grid.ofRows
private theorem box12109_13_gram49_run0_eq : (box12109_13_gram48_left.bind (run row12109Orientation.signs 8 0x842184a742a742977283a83281329271)) = box12109_13_gram49_run0 := by decide +kernel

private theorem box12109_13_gram49_run : box12109_13_gram48_left.bind (run row12109Orientation.signs 8 0x842184a742a742977283a83281329271) = box12109_13_gram49_run0 :=
  box12109_13_gram49_run0_eq

def box12109_13_gram49 : Tree 12 := .close 8 0x842184a742a742977283a83281329271
private theorem box12109_13_gram49_checked : box12109_13_gram49.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram49_run (by decide +kernel)

private def box12109_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram48_right.bind (run row12109Orientation.signs 5 0x728575a9958292712130))).map Grid.toRows)
private def box12109_13_gram50_run0 : Option (Grid 12) := box12109_13_gram50_run0Rows.map Grid.ofRows
private theorem box12109_13_gram50_run0_eq : (box12109_13_gram48_right.bind (run row12109Orientation.signs 5 0x728575a9958292712130)) = box12109_13_gram50_run0 := by decide +kernel

private theorem box12109_13_gram50_run : box12109_13_gram48_right.bind (run row12109Orientation.signs 5 0x728575a9958292712130) = box12109_13_gram50_run0 :=
  box12109_13_gram50_run0_eq

private def box12109_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram50_run0 0 0 2 8 (-84331571393968) false).map Grid.toRows)
private def box12109_13_gram50_left : Option (Grid 12) := box12109_13_gram50_leftRows.map Grid.ofRows
private theorem box12109_13_gram50_left_eq : splitChild? row12109Orientation.signs box12109_13_gram50_run0 0 0 2 8 (-84331571393968) false = box12109_13_gram50_left := by decide +kernel

private def box12109_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram50_run0 0 0 2 8 (-84331571393968) true).map Grid.toRows)
private def box12109_13_gram50_right : Option (Grid 12) := box12109_13_gram50_rightRows.map Grid.ofRows
private theorem box12109_13_gram50_right_eq : splitChild? row12109Orientation.signs box12109_13_gram50_run0 0 0 2 8 (-84331571393968) true = box12109_13_gram50_right := by decide +kernel

private def box12109_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram50_left.bind (run row12109Orientation.signs 13 0x742142a742977283718381329271813072857583728353828032))).map Grid.toRows)
private def box12109_13_gram51_run0 : Option (Grid 12) := box12109_13_gram51_run0Rows.map Grid.ofRows
private theorem box12109_13_gram51_run0_eq : (box12109_13_gram50_left.bind (run row12109Orientation.signs 13 0x742142a742977283718381329271813072857583728353828032)) = box12109_13_gram51_run0 := by decide +kernel

private theorem box12109_13_gram51_run : box12109_13_gram50_left.bind (run row12109Orientation.signs 13 0x742142a742977283718381329271813072857583728353828032) = box12109_13_gram51_run0 :=
  box12109_13_gram51_run0_eq

def box12109_13_gram51 : Tree 12 := .close 13 0x742142a742977283718381329271813072857583728353828032
private theorem box12109_13_gram51_checked : box12109_13_gram51.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram51_run (by decide +kernel)

private def box12109_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram50_right.bind (run row12109Orientation.signs 6 0x742142a74297728371838132))).map Grid.toRows)
private def box12109_13_gram52_run0 : Option (Grid 12) := box12109_13_gram52_run0Rows.map Grid.ofRows
private theorem box12109_13_gram52_run0_eq : (box12109_13_gram50_right.bind (run row12109Orientation.signs 6 0x742142a74297728371838132)) = box12109_13_gram52_run0 := by decide +kernel

private theorem box12109_13_gram52_run : box12109_13_gram50_right.bind (run row12109Orientation.signs 6 0x742142a74297728371838132) = box12109_13_gram52_run0 :=
  box12109_13_gram52_run0_eq

def box12109_13_gram52 : Tree 12 := .close 6 0x742142a74297728371838132
private theorem box12109_13_gram52_checked : box12109_13_gram52.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram52_run (by decide +kernel)

def box12109_13_gram50 : Tree 12 := .split 5 0x728575a9958292712130 2 8 (-84331571393968) box12109_13_gram51 box12109_13_gram52
private theorem box12109_13_gram50_checked : box12109_13_gram50.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram48_right = true :=
  Tree.checkToFrom_split_eq box12109_13_gram50_run box12109_13_gram50_left_eq box12109_13_gram50_right_eq box12109_13_gram51_checked box12109_13_gram52_checked

def box12109_13_gram48 : Tree 12 := .split 1 0x7285 2 3 (75629228679129) box12109_13_gram49 box12109_13_gram50
private theorem box12109_13_gram48_checked : box12109_13_gram48.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box12109_13_gram48_run box12109_13_gram48_left_eq box12109_13_gram48_right_eq box12109_13_gram49_checked box12109_13_gram50_checked

def box12109_13_gram42 : Tree 12 := .split 5 0x51a4a1327283a2532130 2 8 (-95661427252296) box12109_13_gram43 box12109_13_gram48
private theorem box12109_13_gram42_checked : box12109_13_gram42.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box12109_13_gram42_run box12109_13_gram42_left_eq box12109_13_gram42_right_eq box12109_13_gram43_checked box12109_13_gram48_checked

def box12109_13_gram36 : Tree 12 := .split 1 0xa285 2 3 (59646916486862) box12109_13_gram37 box12109_13_gram42
private theorem box12109_13_gram36_checked : box12109_13_gram36.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram36_run box12109_13_gram36_left_eq box12109_13_gram36_right_eq box12109_13_gram37_checked box12109_13_gram42_checked

private def box12109_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram35_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_13_gram53_run0 : Option (Grid 12) := box12109_13_gram53_run0Rows.map Grid.ofRows
private theorem box12109_13_gram53_run0_eq : (box12109_13_gram35_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_13_gram53_run0 := by decide +kernel

private theorem box12109_13_gram53_run : box12109_13_gram35_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_13_gram53_run0 :=
  box12109_13_gram53_run0_eq

private def box12109_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram53_run0 0 0 2 3 (59646916486862) false).map Grid.toRows)
private def box12109_13_gram53_left : Option (Grid 12) := box12109_13_gram53_leftRows.map Grid.ofRows
private theorem box12109_13_gram53_left_eq : splitChild? row12109Orientation.signs box12109_13_gram53_run0 0 0 2 3 (59646916486862) false = box12109_13_gram53_left := by decide +kernel

private def box12109_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram53_run0 0 0 2 3 (59646916486862) true).map Grid.toRows)
private def box12109_13_gram53_right : Option (Grid 12) := box12109_13_gram53_rightRows.map Grid.ofRows
private theorem box12109_13_gram53_right_eq : splitChild? row12109Orientation.signs box12109_13_gram53_run0 0 0 2 3 (59646916486862) true = box12109_13_gram53_right := by decide +kernel

private def box12109_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram53_left.bind (run row12109Orientation.signs 22 0x21b8b1a8b8a7b296b1a49283a832a132813281a9b4a893a8b9a7b8a784a7a987a387a187a832a132a2532130))).map Grid.toRows)
private def box12109_13_gram54_run0 : Option (Grid 12) := box12109_13_gram54_run0Rows.map Grid.ofRows
private theorem box12109_13_gram54_run0_eq : (box12109_13_gram53_left.bind (run row12109Orientation.signs 22 0x21b8b1a8b8a7b296b1a49283a832a132813281a9b4a893a8b9a7b8a784a7a987a387a187a832a132a2532130)) = box12109_13_gram54_run0 := by decide +kernel

private theorem box12109_13_gram54_run : box12109_13_gram53_left.bind (run row12109Orientation.signs 22 0x21b8b1a8b8a7b296b1a49283a832a132813281a9b4a893a8b9a7b8a784a7a987a387a187a832a132a2532130) = box12109_13_gram54_run0 :=
  box12109_13_gram54_run0_eq

def box12109_13_gram54 : Tree 12 := .close 22 0x21b8b1a8b8a7b296b1a49283a832a132813281a9b4a893a8b9a7b8a784a7a987a387a187a832a132a2532130
private theorem box12109_13_gram54_checked : box12109_13_gram54.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram54_run (by decide +kernel)

private def box12109_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram53_right.bind (run row12109Orientation.signs 12 0x218381428453814384324321421084734031432142102130))).map Grid.toRows)
private def box12109_13_gram55_run0 : Option (Grid 12) := box12109_13_gram55_run0Rows.map Grid.ofRows
private theorem box12109_13_gram55_run0_eq : (box12109_13_gram53_right.bind (run row12109Orientation.signs 12 0x218381428453814384324321421084734031432142102130)) = box12109_13_gram55_run0 := by decide +kernel

private theorem box12109_13_gram55_run : box12109_13_gram53_right.bind (run row12109Orientation.signs 12 0x218381428453814384324321421084734031432142102130) = box12109_13_gram55_run0 :=
  box12109_13_gram55_run0_eq

def box12109_13_gram55 : Tree 12 := .close 12 0x218381428453814384324321421084734031432142102130
private theorem box12109_13_gram55_checked : box12109_13_gram55.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram55_run (by decide +kernel)

def box12109_13_gram53 : Tree 12 := .split 1 0x4285 2 3 (59646916486862) box12109_13_gram54 box12109_13_gram55
private theorem box12109_13_gram53_checked : box12109_13_gram53.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box12109_13_gram53_run box12109_13_gram53_left_eq box12109_13_gram53_right_eq box12109_13_gram54_checked box12109_13_gram55_checked

def box12109_13_gram35 : Tree 12 := .split 0 0x0 2 8 (-73001715535640) box12109_13_gram36 box12109_13_gram53
private theorem box12109_13_gram35_checked : box12109_13_gram35.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram35_run box12109_13_gram35_left_eq box12109_13_gram35_right_eq box12109_13_gram36_checked box12109_13_gram53_checked

private def box12109_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram34_right.bind (run row12109Orientation.signs 12 0x213042103210213032102130321021303210425372302130))).map Grid.toRows)
private def box12109_13_gram56_run0 : Option (Grid 12) := box12109_13_gram56_run0Rows.map Grid.ofRows
private theorem box12109_13_gram56_run0_eq : (box12109_13_gram34_right.bind (run row12109Orientation.signs 12 0x213042103210213032102130321021303210425372302130)) = box12109_13_gram56_run0 := by decide +kernel

private theorem box12109_13_gram56_run : box12109_13_gram34_right.bind (run row12109Orientation.signs 12 0x213042103210213032102130321021303210425372302130) = box12109_13_gram56_run0 :=
  box12109_13_gram56_run0_eq

private def box12109_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram56_run0 0 0 2 8 (-73001715535640) false).map Grid.toRows)
private def box12109_13_gram56_left : Option (Grid 12) := box12109_13_gram56_leftRows.map Grid.ofRows
private theorem box12109_13_gram56_left_eq : splitChild? row12109Orientation.signs box12109_13_gram56_run0 0 0 2 8 (-73001715535640) false = box12109_13_gram56_left := by decide +kernel

private def box12109_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram56_run0 0 0 2 8 (-73001715535640) true).map Grid.toRows)
private def box12109_13_gram56_right : Option (Grid 12) := box12109_13_gram56_rightRows.map Grid.ofRows
private theorem box12109_13_gram56_right_eq : splitChild? row12109Orientation.signs box12109_13_gram56_run0 0 0 2 8 (-73001715535640) true = box12109_13_gram56_right := by decide +kernel

private def box12109_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram56_left.bind (run row12109Orientation.signs 3 0x429792717283))).map Grid.toRows)
private def box12109_13_gram57_run0 : Option (Grid 12) := box12109_13_gram57_run0Rows.map Grid.ofRows
private theorem box12109_13_gram57_run0_eq : (box12109_13_gram56_left.bind (run row12109Orientation.signs 3 0x429792717283)) = box12109_13_gram57_run0 := by decide +kernel

private theorem box12109_13_gram57_run : box12109_13_gram56_left.bind (run row12109Orientation.signs 3 0x429792717283) = box12109_13_gram57_run0 :=
  box12109_13_gram57_run0_eq

private def box12109_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram57_run0 0 0 2 8 (-95661427252296) false).map Grid.toRows)
private def box12109_13_gram57_left : Option (Grid 12) := box12109_13_gram57_leftRows.map Grid.ofRows
private theorem box12109_13_gram57_left_eq : splitChild? row12109Orientation.signs box12109_13_gram57_run0 0 0 2 8 (-95661427252296) false = box12109_13_gram57_left := by decide +kernel

private def box12109_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram57_run0 0 0 2 8 (-95661427252296) true).map Grid.toRows)
private def box12109_13_gram57_right : Option (Grid 12) := box12109_13_gram57_rightRows.map Grid.ofRows
private theorem box12109_13_gram57_right_eq : splitChild? row12109Orientation.signs box12109_13_gram57_run0 0 0 2 8 (-95661427252296) true = box12109_13_gram57_right := by decide +kernel

private def box12109_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram57_left.bind (run row12109Orientation.signs 19 0x72917241972192b64296b985728575a472a49582648291728452543292714271b28572838692))).map Grid.toRows)
private def box12109_13_gram58_run0 : Option (Grid 12) := box12109_13_gram58_run0Rows.map Grid.ofRows
private theorem box12109_13_gram58_run0_eq : (box12109_13_gram57_left.bind (run row12109Orientation.signs 19 0x72917241972192b64296b985728575a472a49582648291728452543292714271b28572838692)) = box12109_13_gram58_run0 := by decide +kernel

private theorem box12109_13_gram58_run : box12109_13_gram57_left.bind (run row12109Orientation.signs 19 0x72917241972192b64296b985728575a472a49582648291728452543292714271b28572838692) = box12109_13_gram58_run0 :=
  box12109_13_gram58_run0_eq

def box12109_13_gram58 : Tree 12 := .close 19 0x72917241972192b64296b985728575a472a49582648291728452543292714271b28572838692
private theorem box12109_13_gram58_checked : box12109_13_gram58.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram58_run (by decide +kernel)

private def box12109_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram57_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_13_gram59_run0 : Option (Grid 12) := box12109_13_gram59_run0Rows.map Grid.ofRows
private theorem box12109_13_gram59_run0_eq : (box12109_13_gram57_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_13_gram59_run0 := by decide +kernel

private theorem box12109_13_gram59_run : box12109_13_gram57_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_13_gram59_run0 :=
  box12109_13_gram59_run0_eq

private def box12109_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram59_run0 0 0 2 8 (-84331571393968) false).map Grid.toRows)
private def box12109_13_gram59_left : Option (Grid 12) := box12109_13_gram59_leftRows.map Grid.ofRows
private theorem box12109_13_gram59_left_eq : splitChild? row12109Orientation.signs box12109_13_gram59_run0 0 0 2 8 (-84331571393968) false = box12109_13_gram59_left := by decide +kernel

private def box12109_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_13_gram59_run0 0 0 2 8 (-84331571393968) true).map Grid.toRows)
private def box12109_13_gram59_right : Option (Grid 12) := box12109_13_gram59_rightRows.map Grid.ofRows
private theorem box12109_13_gram59_right_eq : splitChild? row12109Orientation.signs box12109_13_gram59_run0 0 0 2 8 (-84331571393968) true = box12109_13_gram59_right := by decide +kernel

private def box12109_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram59_left.bind (run row12109Orientation.signs 18 0x10855174817374a2758271425142543271327291427175a992b6b985b285728395828132))).map Grid.toRows)
private def box12109_13_gram60_run0 : Option (Grid 12) := box12109_13_gram60_run0Rows.map Grid.ofRows
private theorem box12109_13_gram60_run0_eq : (box12109_13_gram59_left.bind (run row12109Orientation.signs 18 0x10855174817374a2758271425142543271327291427175a992b6b985b285728395828132)) = box12109_13_gram60_run0 := by decide +kernel

private theorem box12109_13_gram60_run : box12109_13_gram59_left.bind (run row12109Orientation.signs 18 0x10855174817374a2758271425142543271327291427175a992b6b985b285728395828132) = box12109_13_gram60_run0 :=
  box12109_13_gram60_run0_eq

def box12109_13_gram60 : Tree 12 := .close 18 0x10855174817374a2758271425142543271327291427175a992b6b985b285728395828132
private theorem box12109_13_gram60_checked : box12109_13_gram60.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box12109_13_gram60_run (by decide +kernel)

private def box12109_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram59_right.bind (run row12109Orientation.signs 6 0x427172417231428571838132))).map Grid.toRows)
private def box12109_13_gram61_run0 : Option (Grid 12) := box12109_13_gram61_run0Rows.map Grid.ofRows
private theorem box12109_13_gram61_run0_eq : (box12109_13_gram59_right.bind (run row12109Orientation.signs 6 0x427172417231428571838132)) = box12109_13_gram61_run0 := by decide +kernel

private theorem box12109_13_gram61_run : box12109_13_gram59_right.bind (run row12109Orientation.signs 6 0x427172417231428571838132) = box12109_13_gram61_run0 :=
  box12109_13_gram61_run0_eq

def box12109_13_gram61 : Tree 12 := .close 6 0x427172417231428571838132
private theorem box12109_13_gram61_checked : box12109_13_gram61.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram61_run (by decide +kernel)

def box12109_13_gram59 : Tree 12 := .split 1 0x4285 2 8 (-84331571393968) box12109_13_gram60 box12109_13_gram61
private theorem box12109_13_gram59_checked : box12109_13_gram59.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box12109_13_gram59_run box12109_13_gram59_left_eq box12109_13_gram59_right_eq box12109_13_gram60_checked box12109_13_gram61_checked

def box12109_13_gram57 : Tree 12 := .split 3 0x429792717283 2 8 (-95661427252296) box12109_13_gram58 box12109_13_gram59
private theorem box12109_13_gram57_checked : box12109_13_gram57.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box12109_13_gram57_run box12109_13_gram57_left_eq box12109_13_gram57_right_eq box12109_13_gram58_checked box12109_13_gram59_checked

private def box12109_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_13_gram56_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12109_13_gram62_run0 : Option (Grid 12) := box12109_13_gram62_run0Rows.map Grid.ofRows
private theorem box12109_13_gram62_run0_eq : (box12109_13_gram56_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132)) = box12109_13_gram62_run0 := by decide +kernel

private theorem box12109_13_gram62_run : box12109_13_gram56_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132) = box12109_13_gram62_run0 :=
  box12109_13_gram62_run0_eq

def box12109_13_gram62 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12109_13_gram62_checked : box12109_13_gram62.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box12109_13_gram62_run (by decide +kernel)

def box12109_13_gram56 : Tree 12 := .split 12 0x213042103210213032102130321021303210425372302130 2 8 (-73001715535640) box12109_13_gram57 box12109_13_gram62
private theorem box12109_13_gram56_checked : box12109_13_gram56.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box12109_13_gram56_run box12109_13_gram56_left_eq box12109_13_gram56_right_eq box12109_13_gram57_checked box12109_13_gram62_checked

def box12109_13_gram34 : Tree 12 := .split 1 0x4285 2 3 (91611540871397) box12109_13_gram35 box12109_13_gram56
theorem box12109_13_gram34_checked : box12109_13_gram34.checkToFrom row12109Orientation.signs (fun _ => false) box12109_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_13_gram34_run box12109_13_gram34_left_eq box12109_13_gram34_right_eq box12109_13_gram35_checked box12109_13_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
