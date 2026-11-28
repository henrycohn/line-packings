module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram96_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
private def box30328_10_gram97_run0 : Option (Grid 12) := box30328_10_gram97_run0Rows.map Grid.ofRows
private theorem box30328_10_gram97_run0_eq : (box30328_10_gram96_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_10_gram97_run0 := by decide +kernel

private theorem box30328_10_gram97_run : box30328_10_gram96_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_10_gram97_run0 :=
  box30328_10_gram97_run0_eq

private def box30328_10_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram97_run0 0 0 0 7 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram97_left : Option (Grid 12) := box30328_10_gram97_leftRows.map Grid.ofRows
private theorem box30328_10_gram97_left_eq : splitChild? row30328Orientation.signs box30328_10_gram97_run0 0 0 0 7 (89047139133544) false = box30328_10_gram97_left := by decide +kernel

private def box30328_10_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram97_run0 0 0 0 7 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram97_right : Option (Grid 12) := box30328_10_gram97_rightRows.map Grid.ofRows
private theorem box30328_10_gram97_right_eq : splitChild? row30328Orientation.signs box30328_10_gram97_run0 0 0 0 7 (89047139133544) true = box30328_10_gram97_right := by decide +kernel

private theorem box30328_10_gram98_run : box30328_10_gram97_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram97_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram97_left

private def box30328_10_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram97_left 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram98_left : Option (Grid 12) := box30328_10_gram98_leftRows.map Grid.ofRows
private theorem box30328_10_gram98_left_eq : splitChild? row30328Orientation.signs box30328_10_gram97_left 0 0 5 7 (-183565563210422) false = box30328_10_gram98_left := by decide +kernel

private def box30328_10_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram97_left 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram98_right : Option (Grid 12) := box30328_10_gram98_rightRows.map Grid.ofRows
private theorem box30328_10_gram98_right_eq : splitChild? row30328Orientation.signs box30328_10_gram97_left 0 0 5 7 (-183565563210422) true = box30328_10_gram98_right := by decide +kernel

private def box30328_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram98_left.bind (run row30328Orientation.signs 32 0xa293926393a293619341316061a963b8918486539872a372917281728732653263b882b6865397a29372637265b097a093a0b2a0321086ba43b853b792a6a85390a2a672a372b071a6b071b072a032a0ba70b370317053b731b792a6a8b5a672a3726172a0726072b07171b0b3a072a032a0ba70a67072b571a5b073a372a0726072b052b271a05171b0b3a072a032a0a370a120a072b052a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_10_gram99_run0 : Option (Grid 12) := box30328_10_gram99_run0Rows.map Grid.ofRows
private theorem box30328_10_gram99_run0_eq : (box30328_10_gram98_left.bind (run row30328Orientation.signs 32 0xa293926393a293619341316061a963b8918486539872a372917281728732653263b882b6865397a29372637265b097a093a0b2a0321086ba43b853b792a6a85390a2a672a372b071a6b071b072a032a0ba70b370317053b731b792a6a8b5a672a3726172a0726072b07171b0b3a072a032a0ba70a67072b571a5b073a372a0726072b052b271a05171b0b3a072a032a0a370a120a072b052a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75)) = box30328_10_gram99_run0 := by decide +kernel

private def box30328_10_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram99_run0.bind (run row30328Orientation.signs 32 0xa293926393a293619341316061a963b8918486539872a372917281728732653263b882b6865397a29372637265b097a093a0b2a0321086ba43b853b792a6a85390a2a672a372b071a6b071b072a032a0ba70b370317053b731b792a6a8b5a672a3726172a0726072b07171b0))).map Grid.toRows)
private def box30328_10_gram99_run32 : Option (Grid 12) := box30328_10_gram99_run32Rows.map Grid.ofRows
private theorem box30328_10_gram99_run32_eq : (box30328_10_gram99_run0.bind (run row30328Orientation.signs 32 0xa293926393a293619341316061a963b8918486539872a372917281728732653263b882b6865397a29372637265b097a093a0b2a0321086ba43b853b792a6a85390a2a672a372b071a6b071b072a032a0ba70b370317053b731b792a6a8b5a672a3726172a0726072b07171b0)) = box30328_10_gram99_run32 := by decide +kernel

private def box30328_10_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram99_run32.bind (run row30328Orientation.signs 22 0xa293926393a293619341316061a963b8918486539872a372917281728732653263b882b6865397a293726372))).map Grid.toRows)
private def box30328_10_gram99_run64 : Option (Grid 12) := box30328_10_gram99_run64Rows.map Grid.ofRows
private theorem box30328_10_gram99_run64_eq : (box30328_10_gram99_run32.bind (run row30328Orientation.signs 22 0xa293926393a293619341316061a963b8918486539872a372917281728732653263b882b6865397a293726372)) = box30328_10_gram99_run64 := by decide +kernel

private theorem box30328_10_gram99_run : box30328_10_gram98_left.bind (run row30328Orientation.signs 86 0xa293926393a293619341316061a963b8918486539872a372917281728732653263b882b6865397a29372637265b097a093a0b2a0321086ba43b853b792a6a85390a2a672a372b071a6b071b072a032a0ba70b370317053b731b792a6a8b5a672a3726172a0726072b07171b0b3a072a032a0ba70a67072b571a5b073a372a0726072b052b271a05171b0b3a072a032a0a370a120a072b052a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75) = box30328_10_gram99_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0xa293926393a293619341316061a963b8918486539872a372917281728732653263b882b6865397a29372637265b097a093a0b2a0321086ba43b853b792a6a85390a2a672a372b071a6b071b072a032a0ba70b370317053b731b792a6a8b5a672a3726172a0726072b07171b0b3a072a032a0ba70a67072b571a5b073a372a0726072b052b271a05171b0b3a072a032a0a370a120a072b052a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75 box30328_10_gram99_run0_eq (run_from_eq row30328Orientation.signs 32 22 0xa293926393a293619341316061a963b8918486539872a372917281728732653263b882b6865397a29372637265b097a093a0b2a0321086ba43b853b792a6a85390a2a672a372b071a6b071b072a032a0ba70b370317053b731b792a6a8b5a672a3726172a0726072b07171b0 box30328_10_gram99_run32_eq (box30328_10_gram99_run64_eq))

def box30328_10_gram99 : Tree 12 := .close 86 0xa293926393a293619341316061a963b8918486539872a372917281728732653263b882b6865397a29372637265b097a093a0b2a0321086ba43b853b792a6a85390a2a672a372b071a6b071b072a032a0ba70b370317053b731b792a6a8b5a672a3726172a0726072b07171b0b3a072a032a0ba70a67072b571a5b073a372a0726072b052b271a05171b0b3a072a032a0a370a120a072b052a05172a0712072b5a1b5a0b5b2a571a5b0a5ba75
private theorem box30328_10_gram99_checked : box30328_10_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram98_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram99_run (by decide +kernel)

private def box30328_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram98_right.bind (run row30328Orientation.signs 29 0x50a770b5b075a075a072b05270b1b0715071a05171b0a270b170b0a772b571a5a172b052b271a051a1b071207210a0b7b0a772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_10_gram100_run0 : Option (Grid 12) := box30328_10_gram100_run0Rows.map Grid.ofRows
private theorem box30328_10_gram100_run0_eq : (box30328_10_gram98_right.bind (run row30328Orientation.signs 29 0x50a770b5b075a075a072b05270b1b0715071a05171b0a270b170b0a772b571a5a172b052b271a051a1b071207210a0b7b0a772b5b2a571a5ba75)) = box30328_10_gram100_run0 := by decide +kernel

private theorem box30328_10_gram100_run : box30328_10_gram98_right.bind (run row30328Orientation.signs 29 0x50a770b5b075a075a072b05270b1b0715071a05171b0a270b170b0a772b571a5a172b052b271a051a1b071207210a0b7b0a772b5b2a571a5ba75) = box30328_10_gram100_run0 :=
  box30328_10_gram100_run0_eq

def box30328_10_gram100 : Tree 12 := .close 29 0x50a770b5b075a075a072b05270b1b0715071a05171b0a270b170b0a772b571a5a172b052b271a051a1b071207210a0b7b0a772b5b2a571a5ba75
private theorem box30328_10_gram100_checked : box30328_10_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram98_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram100_run (by decide +kernel)

def box30328_10_gram98 : Tree 12 := .split 0 0x0 5 7 (-183565563210422) box30328_10_gram99 box30328_10_gram100
private theorem box30328_10_gram98_checked : box30328_10_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram97_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram98_run box30328_10_gram98_left_eq box30328_10_gram98_right_eq box30328_10_gram99_checked box30328_10_gram100_checked

private def box30328_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram97_right.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_10_gram101_run0 : Option (Grid 12) := box30328_10_gram101_run0Rows.map Grid.ofRows
private theorem box30328_10_gram101_run0_eq : (box30328_10_gram97_right.bind (run row30328Orientation.signs 1 0x8073)) = box30328_10_gram101_run0 := by decide +kernel

private theorem box30328_10_gram101_run : box30328_10_gram97_right.bind (run row30328Orientation.signs 1 0x8073) = box30328_10_gram101_run0 :=
  box30328_10_gram101_run0_eq

private def box30328_10_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram101_run0 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram101_left : Option (Grid 12) := box30328_10_gram101_leftRows.map Grid.ofRows
private theorem box30328_10_gram101_left_eq : splitChild? row30328Orientation.signs box30328_10_gram101_run0 0 0 5 7 (-183565563210422) false = box30328_10_gram101_left := by decide +kernel

private def box30328_10_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram101_run0 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram101_right : Option (Grid 12) := box30328_10_gram101_rightRows.map Grid.ofRows
private theorem box30328_10_gram101_right_eq : splitChild? row30328Orientation.signs box30328_10_gram101_run0 0 0 5 7 (-183565563210422) true = box30328_10_gram101_right := by decide +kernel

private def box30328_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram101_left.bind (run row30328Orientation.signs 32 0xb073b3a0a37272a0321031b771a5a051a1b071b0b3a072b5a0b571a5b073b052b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0b073b3a0a370a0b5b073b052a051a1b0b3a0b2a0a370a0b5b073b052b3a0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram102_run0 : Option (Grid 12) := box30328_10_gram102_run0Rows.map Grid.ofRows
private theorem box30328_10_gram102_run0_eq : (box30328_10_gram101_left.bind (run row30328Orientation.signs 32 0xb073b3a0a37272a0321031b771a5a051a1b071b0b3a072b5a0b571a5b073b052b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0b073b3a0a370a0b5b073b052a051a1b0b3a0b2a0a370a0b5b073b052b3a0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_10_gram102_run0 := by decide +kernel

private def box30328_10_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram102_run0.bind (run row30328Orientation.signs 29 0xb073b3a0a37272a0321031b771a5a051a1b071b0b3a072b5a0b571a5b073b052b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0a370a0b5b073))).map Grid.toRows)
private def box30328_10_gram102_run32 : Option (Grid 12) := box30328_10_gram102_run32Rows.map Grid.ofRows
private theorem box30328_10_gram102_run32_eq : (box30328_10_gram102_run0.bind (run row30328Orientation.signs 29 0xb073b3a0a37272a0321031b771a5a051a1b071b0b3a072b5a0b571a5b073b052b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0a370a0b5b073)) = box30328_10_gram102_run32 := by decide +kernel

private theorem box30328_10_gram102_run : box30328_10_gram101_left.bind (run row30328Orientation.signs 61 0xb073b3a0a37272a0321031b771a5a051a1b071b0b3a072b5a0b571a5b073b052b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0b073b3a0a370a0b5b073b052a051a1b0b3a0b2a0a370a0b5b073b052b3a0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_10_gram102_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0xb073b3a0a37272a0321031b771a5a051a1b071b0b3a072b5a0b571a5b073b052b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0b073b3a0a370a0b5b073b052a051a1b0b3a0b2a0a370a0b5b073b052b3a0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75 box30328_10_gram102_run0_eq (box30328_10_gram102_run32_eq)

private def box30328_10_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram102_run32 0 0 0 7 (100724403282854) false).map Grid.toRows)
private def box30328_10_gram102_left : Option (Grid 12) := box30328_10_gram102_leftRows.map Grid.ofRows
private theorem box30328_10_gram102_left_eq : splitChild? row30328Orientation.signs box30328_10_gram102_run32 0 0 0 7 (100724403282854) false = box30328_10_gram102_left := by decide +kernel

private def box30328_10_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram102_run32 0 0 0 7 (100724403282854) true).map Grid.toRows)
private def box30328_10_gram102_right : Option (Grid 12) := box30328_10_gram102_rightRows.map Grid.ofRows
private theorem box30328_10_gram102_right_eq : splitChild? row30328Orientation.signs box30328_10_gram102_run32 0 0 0 7 (100724403282854) true = box30328_10_gram102_right := by decide +kernel

private def box30328_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram102_left.bind (run row30328Orientation.signs 25 0x4296a25365a2a372a072607272a092a6a253a672a372321053b7a6b072a0b370317043b831b7b073a072607271b072a0b370))).map Grid.toRows)
private def box30328_10_gram103_run0 : Option (Grid 12) := box30328_10_gram103_run0Rows.map Grid.ofRows
private theorem box30328_10_gram103_run0_eq : (box30328_10_gram102_left.bind (run row30328Orientation.signs 25 0x4296a25365a2a372a072607272a092a6a253a672a372321053b7a6b072a0b370317043b831b7b073a072607271b072a0b370)) = box30328_10_gram103_run0 := by decide +kernel

private theorem box30328_10_gram103_run : box30328_10_gram102_left.bind (run row30328Orientation.signs 25 0x4296a25365a2a372a072607272a092a6a253a672a372321053b7a6b072a0b370317043b831b7b073a072607271b072a0b370) = box30328_10_gram103_run0 :=
  box30328_10_gram103_run0_eq

private def box30328_10_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram103_run0 0 0 0 5 (124078931581473) false).map Grid.toRows)
private def box30328_10_gram103_left : Option (Grid 12) := box30328_10_gram103_leftRows.map Grid.ofRows
private theorem box30328_10_gram103_left_eq : splitChild? row30328Orientation.signs box30328_10_gram103_run0 0 0 0 5 (124078931581473) false = box30328_10_gram103_left := by decide +kernel

private def box30328_10_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram103_run0 0 0 0 5 (124078931581473) true).map Grid.toRows)
private def box30328_10_gram103_right : Option (Grid 12) := box30328_10_gram103_rightRows.map Grid.ofRows
private theorem box30328_10_gram103_right_eq : splitChild? row30328Orientation.signs box30328_10_gram103_run0 0 0 0 5 (124078931581473) true = box30328_10_gram103_right := by decide +kernel

private def box30328_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram103_left.bind (run row30328Orientation.signs 32 0x856086508520652060b882b680b660856583807386726372607287628732653272a063b882b68673a2538253a3726372873272a05320321087b3a2538253b2508230532031203210a0512150))).map Grid.toRows)
private def box30328_10_gram104_run0 : Option (Grid 12) := box30328_10_gram104_run0Rows.map Grid.ofRows
private theorem box30328_10_gram104_run0_eq : (box30328_10_gram103_left.bind (run row30328Orientation.signs 32 0x856086508520652060b882b680b660856583807386726372607287628732653272a063b882b68673a2538253a3726372873272a05320321087b3a2538253b2508230532031203210a0512150)) = box30328_10_gram104_run0 := by decide +kernel

private def box30328_10_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram104_run0.bind (run row30328Orientation.signs 6 0x856086508520652060b882b6))).map Grid.toRows)
private def box30328_10_gram104_run32 : Option (Grid 12) := box30328_10_gram104_run32Rows.map Grid.ofRows
private theorem box30328_10_gram104_run32_eq : (box30328_10_gram104_run0.bind (run row30328Orientation.signs 6 0x856086508520652060b882b6)) = box30328_10_gram104_run32 := by decide +kernel

private theorem box30328_10_gram104_run : box30328_10_gram103_left.bind (run row30328Orientation.signs 38 0x856086508520652060b882b680b660856583807386726372607287628732653272a063b882b68673a2538253a3726372873272a05320321087b3a2538253b2508230532031203210a0512150) = box30328_10_gram104_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x856086508520652060b882b680b660856583807386726372607287628732653272a063b882b68673a2538253a3726372873272a05320321087b3a2538253b2508230532031203210a0512150 box30328_10_gram104_run0_eq (box30328_10_gram104_run32_eq)

def box30328_10_gram104 : Tree 12 := .close 38 0x856086508520652060b882b680b660856583807386726372607287628732653272a063b882b68673a2538253a3726372873272a05320321087b3a2538253b2508230532031203210a0512150
private theorem box30328_10_gram104_checked : box30328_10_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram103_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram104_run (by decide +kernel)

private def box30328_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram103_right.bind (run row30328Orientation.signs 32 0x634164313160612064a961a963b89184607386539872a1729172817260528732a6326532a43287b063b882b680b692a642966583865397a2a6b065b0b2a072a0ba7064a963b892a6a253a672a3726372a0726072a432a6b072a0ba7086ba4296a853a253a372a0726072a6b072a0ba70ba50321064a953b792a6a253a372a0726072a432a6b071b072a0ba70b370312042103210b052a051b2502150))).map Grid.toRows)
private def box30328_10_gram105_run0 : Option (Grid 12) := box30328_10_gram105_run0Rows.map Grid.ofRows
private theorem box30328_10_gram105_run0_eq : (box30328_10_gram103_right.bind (run row30328Orientation.signs 32 0x634164313160612064a961a963b89184607386539872a1729172817260528732a6326532a43287b063b882b680b692a642966583865397a2a6b065b0b2a072a0ba7064a963b892a6a253a672a3726372a0726072a432a6b072a0ba7086ba4296a853a253a372a0726072a6b072a0ba70ba50321064a953b792a6a253a372a0726072a432a6b071b072a0ba70b370312042103210b052a051b2502150)) = box30328_10_gram105_run0 := by decide +kernel

private def box30328_10_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram105_run0.bind (run row30328Orientation.signs 32 0x634164313160612064a961a963b89184607386539872a1729172817260528732a6326532a43287b063b882b680b692a642966583865397a2a6b065b0b2a072a0ba7064a963b892a6a253a672a3726372a0726072a432a6b072a0ba70))).map Grid.toRows)
private def box30328_10_gram105_run32 : Option (Grid 12) := box30328_10_gram105_run32Rows.map Grid.ofRows
private theorem box30328_10_gram105_run32_eq : (box30328_10_gram105_run0.bind (run row30328Orientation.signs 32 0x634164313160612064a961a963b89184607386539872a1729172817260528732a6326532a43287b063b882b680b692a642966583865397a2a6b065b0b2a072a0ba7064a963b892a6a253a672a3726372a0726072a432a6b072a0ba70)) = box30328_10_gram105_run32 := by decide +kernel

private def box30328_10_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram105_run32.bind (run row30328Orientation.signs 14 0x634164313160612064a961a963b89184607386539872a17291728172))).map Grid.toRows)
private def box30328_10_gram105_run64 : Option (Grid 12) := box30328_10_gram105_run64Rows.map Grid.ofRows
private theorem box30328_10_gram105_run64_eq : (box30328_10_gram105_run32.bind (run row30328Orientation.signs 14 0x634164313160612064a961a963b89184607386539872a17291728172)) = box30328_10_gram105_run64 := by decide +kernel

private theorem box30328_10_gram105_run : box30328_10_gram103_right.bind (run row30328Orientation.signs 78 0x634164313160612064a961a963b89184607386539872a1729172817260528732a6326532a43287b063b882b680b692a642966583865397a2a6b065b0b2a072a0ba7064a963b892a6a253a672a3726372a0726072a432a6b072a0ba7086ba4296a853a253a372a0726072a6b072a0ba70ba50321064a953b792a6a253a372a0726072a432a6b071b072a0ba70b370312042103210b052a051b2502150) = box30328_10_gram105_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x634164313160612064a961a963b89184607386539872a1729172817260528732a6326532a43287b063b882b680b692a642966583865397a2a6b065b0b2a072a0ba7064a963b892a6a253a672a3726372a0726072a432a6b072a0ba7086ba4296a853a253a372a0726072a6b072a0ba70ba50321064a953b792a6a253a372a0726072a432a6b071b072a0ba70b370312042103210b052a051b2502150 box30328_10_gram105_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x634164313160612064a961a963b89184607386539872a1729172817260528732a6326532a43287b063b882b680b692a642966583865397a2a6b065b0b2a072a0ba7064a963b892a6a253a672a3726372a0726072a432a6b072a0ba70 box30328_10_gram105_run32_eq (box30328_10_gram105_run64_eq))

def box30328_10_gram105 : Tree 12 := .close 78 0x634164313160612064a961a963b89184607386539872a1729172817260528732a6326532a43287b063b882b680b692a642966583865397a2a6b065b0b2a072a0ba7064a963b892a6a253a672a3726372a0726072a432a6b072a0ba7086ba4296a853a253a372a0726072a6b072a0ba70ba50321064a953b792a6a253a372a0726072a432a6b071b072a0ba70b370312042103210b052a051b2502150
private theorem box30328_10_gram105_checked : box30328_10_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram103_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram105_run (by decide +kernel)

def box30328_10_gram103 : Tree 12 := .split 25 0x4296a25365a2a372a072607272a092a6a253a672a372321053b7a6b072a0b370317043b831b7b073a072607271b072a0b370 0 5 (124078931581473) box30328_10_gram104 box30328_10_gram105
private theorem box30328_10_gram103_checked : box30328_10_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram102_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram103_run box30328_10_gram103_left_eq box30328_10_gram103_right_eq box30328_10_gram104_checked box30328_10_gram105_checked

private def box30328_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram102_right.bind (run row30328Orientation.signs 32 0x63b865726372321086baa853a372a6b065b032a0317053b772b531a565a2a372a0726072a6b071b0b2a072a032a0b37053b7b0738073a372a0726072b37032707230))).map Grid.toRows)
private def box30328_10_gram106_run0 : Option (Grid 12) := box30328_10_gram106_run0Rows.map Grid.ofRows
private theorem box30328_10_gram106_run0_eq : (box30328_10_gram102_right.bind (run row30328Orientation.signs 32 0x63b865726372321086baa853a372a6b065b032a0317053b772b531a565a2a372a0726072a6b071b0b2a072a032a0b37053b7b0738073a372a0726072b37032707230)) = box30328_10_gram106_run0 := by decide +kernel

private def box30328_10_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram106_run0.bind (run row30328Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30328_10_gram106_run32 : Option (Grid 12) := box30328_10_gram106_run32Rows.map Grid.ofRows
private theorem box30328_10_gram106_run32_eq : (box30328_10_gram106_run0.bind (run row30328Orientation.signs 1 0x63b8)) = box30328_10_gram106_run32 := by decide +kernel

private theorem box30328_10_gram106_run : box30328_10_gram102_right.bind (run row30328Orientation.signs 33 0x63b865726372321086baa853a372a6b065b032a0317053b772b531a565a2a372a0726072a6b071b0b2a072a032a0b37053b7b0738073a372a0726072b37032707230) = box30328_10_gram106_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x63b865726372321086baa853a372a6b065b032a0317053b772b531a565a2a372a0726072a6b071b0b2a072a032a0b37053b7b0738073a372a0726072b37032707230 box30328_10_gram106_run0_eq (box30328_10_gram106_run32_eq)

private def box30328_10_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram106_run32 0 0 0 5 (124078931581473) false).map Grid.toRows)
private def box30328_10_gram106_left : Option (Grid 12) := box30328_10_gram106_leftRows.map Grid.ofRows
private theorem box30328_10_gram106_left_eq : splitChild? row30328Orientation.signs box30328_10_gram106_run32 0 0 0 5 (124078931581473) false = box30328_10_gram106_left := by decide +kernel

private def box30328_10_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram106_run32 0 0 0 5 (124078931581473) true).map Grid.toRows)
private def box30328_10_gram106_right : Option (Grid 12) := box30328_10_gram106_rightRows.map Grid.ofRows
private theorem box30328_10_gram106_right_eq : splitChild? row30328Orientation.signs box30328_10_gram106_run32 0 0 0 5 (124078931581473) true = box30328_10_gram106_right := by decide +kernel

private def box30328_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram106_left.bind (run row30328Orientation.signs 24 0x30767685638565836073876385638653538263726052873276326532321063b882b672b56583865365b08650b2502150))).map Grid.toRows)
private def box30328_10_gram107_run0 : Option (Grid 12) := box30328_10_gram107_run0Rows.map Grid.ofRows
private theorem box30328_10_gram107_run0_eq : (box30328_10_gram106_left.bind (run row30328Orientation.signs 24 0x30767685638565836073876385638653538263726052873276326532321063b882b672b56583865365b08650b2502150)) = box30328_10_gram107_run0 := by decide +kernel

private theorem box30328_10_gram107_run : box30328_10_gram106_left.bind (run row30328Orientation.signs 24 0x30767685638565836073876385638653538263726052873276326532321063b882b672b56583865365b08650b2502150) = box30328_10_gram107_run0 :=
  box30328_10_gram107_run0_eq

def box30328_10_gram107 : Tree 12 := .close 24 0x30767685638565836073876385638653538263726052873276326532321063b882b672b56583865365b08650b2502150
private theorem box30328_10_gram107_checked : box30328_10_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram106_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram107_run (by decide +kernel)

private def box30328_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram106_right.bind (run row30328Orientation.signs 18 0x7063605263b86583865386ba63b8a85386baa3726372a6b065b0ba503210b052a0512150))).map Grid.toRows)
private def box30328_10_gram108_run0 : Option (Grid 12) := box30328_10_gram108_run0Rows.map Grid.ofRows
private theorem box30328_10_gram108_run0_eq : (box30328_10_gram106_right.bind (run row30328Orientation.signs 18 0x7063605263b86583865386ba63b8a85386baa3726372a6b065b0ba503210b052a0512150)) = box30328_10_gram108_run0 := by decide +kernel

private theorem box30328_10_gram108_run : box30328_10_gram106_right.bind (run row30328Orientation.signs 18 0x7063605263b86583865386ba63b8a85386baa3726372a6b065b0ba503210b052a0512150) = box30328_10_gram108_run0 :=
  box30328_10_gram108_run0_eq

def box30328_10_gram108 : Tree 12 := .close 18 0x7063605263b86583865386ba63b8a85386baa3726372a6b065b0ba503210b052a0512150
private theorem box30328_10_gram108_checked : box30328_10_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram106_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram108_run (by decide +kernel)

def box30328_10_gram106 : Tree 12 := .split 33 0x63b865726372321086baa853a372a6b065b032a0317053b772b531a565a2a372a0726072a6b071b0b2a072a032a0b37053b7b0738073a372a0726072b37032707230 0 5 (124078931581473) box30328_10_gram107 box30328_10_gram108
private theorem box30328_10_gram106_checked : box30328_10_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram102_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram106_run box30328_10_gram106_left_eq box30328_10_gram106_right_eq box30328_10_gram107_checked box30328_10_gram108_checked

def box30328_10_gram102 : Tree 12 := .split 61 0xb073b3a0a37272a0321031b771a5a051a1b071b0b3a072b5a0b571a5b073b052b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0b073b3a0a370a0b5b073b052a051a1b0b3a0b2a0a370a0b5b073b052b3a0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75 0 7 (100724403282854) box30328_10_gram103 box30328_10_gram106
private theorem box30328_10_gram102_checked : box30328_10_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram101_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram102_run box30328_10_gram102_left_eq box30328_10_gram102_right_eq box30328_10_gram103_checked box30328_10_gram106_checked

private def box30328_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram101_right.bind (run row30328Orientation.signs 13 0x72a0a07272a0a07272a071a5b052a05172b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram109_run0 : Option (Grid 12) := box30328_10_gram109_run0Rows.map Grid.ofRows
private theorem box30328_10_gram109_run0_eq : (box30328_10_gram101_right.bind (run row30328Orientation.signs 13 0x72a0a07272a0a07272a071a5b052a05172b5a1b5a0b5b2a5ba75)) = box30328_10_gram109_run0 := by decide +kernel

private theorem box30328_10_gram109_run : box30328_10_gram101_right.bind (run row30328Orientation.signs 13 0x72a0a07272a0a07272a071a5b052a05172b5a1b5a0b5b2a5ba75) = box30328_10_gram109_run0 :=
  box30328_10_gram109_run0_eq

private def box30328_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram109_run0 0 0 0 7 (100724403282854) false).map Grid.toRows)
private def box30328_10_gram109_left : Option (Grid 12) := box30328_10_gram109_leftRows.map Grid.ofRows
private theorem box30328_10_gram109_left_eq : splitChild? row30328Orientation.signs box30328_10_gram109_run0 0 0 0 7 (100724403282854) false = box30328_10_gram109_left := by decide +kernel

private def box30328_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram109_run0 0 0 0 7 (100724403282854) true).map Grid.toRows)
private def box30328_10_gram109_right : Option (Grid 12) := box30328_10_gram109_rightRows.map Grid.ofRows
private theorem box30328_10_gram109_right_eq : splitChild? row30328Orientation.signs box30328_10_gram109_run0 0 0 0 7 (100724403282854) true = box30328_10_gram109_right := by decide +kernel

private def box30328_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram109_left.bind (run row30328Orientation.signs 32 0x327672b56385b265658386536372653272a05320321063b853b7867587b365b0b37031703172a0726072b052b271b071a05171b0b3a072b571a5b073b3a2a372a172b052b271327071207210))).map Grid.toRows)
private def box30328_10_gram110_run0 : Option (Grid 12) := box30328_10_gram110_run0Rows.map Grid.ofRows
private theorem box30328_10_gram110_run0_eq : (box30328_10_gram109_left.bind (run row30328Orientation.signs 32 0x327672b56385b265658386536372653272a05320321063b853b7867587b365b0b37031703172a0726072b052b271b071a05171b0b3a072b571a5b073b3a2a372a172b052b271327071207210)) = box30328_10_gram110_run0 := by decide +kernel

private def box30328_10_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram110_run0.bind (run row30328Orientation.signs 6 0x327672b56385b26565838653))).map Grid.toRows)
private def box30328_10_gram110_run32 : Option (Grid 12) := box30328_10_gram110_run32Rows.map Grid.ofRows
private theorem box30328_10_gram110_run32_eq : (box30328_10_gram110_run0.bind (run row30328Orientation.signs 6 0x327672b56385b26565838653)) = box30328_10_gram110_run32 := by decide +kernel

private theorem box30328_10_gram110_run : box30328_10_gram109_left.bind (run row30328Orientation.signs 38 0x327672b56385b265658386536372653272a05320321063b853b7867587b365b0b37031703172a0726072b052b271b071a05171b0b3a072b571a5b073b3a2a372a172b052b271327071207210) = box30328_10_gram110_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x327672b56385b265658386536372653272a05320321063b853b7867587b365b0b37031703172a0726072b052b271b071a05171b0b3a072b571a5b073b3a2a372a172b052b271327071207210 box30328_10_gram110_run0_eq (box30328_10_gram110_run32_eq)

def box30328_10_gram110 : Tree 12 := .close 38 0x327672b56385b265658386536372653272a05320321063b853b7867587b365b0b37031703172a0726072b052b271b071a05171b0b3a072b571a5b073b3a2a372a172b052b271327071207210
private theorem box30328_10_gram110_checked : box30328_10_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram109_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram110_run (by decide +kernel)

private def box30328_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram109_right.bind (run row30328Orientation.signs 32 0x60b880b6867380736072876286a072a063b882b686738073a8538753a2538253a672a3726372a0726072823053203210a8b753b787b372a0b3703170712031b772b571a5b073b052a051a1b071b0b3a0b210b0738073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_10_gram111_run0 : Option (Grid 12) := box30328_10_gram111_run0Rows.map Grid.ofRows
private theorem box30328_10_gram111_run0_eq : (box30328_10_gram109_right.bind (run row30328Orientation.signs 32 0x60b880b6867380736072876286a072a063b882b686738073a8538753a2538253a672a3726372a0726072823053203210a8b753b787b372a0b3703170712031b772b571a5b073b052a051a1b071b0b3a0b210b0738073b3a2a372a07232707230)) = box30328_10_gram111_run0 := by decide +kernel

private def box30328_10_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram111_run0.bind (run row30328Orientation.signs 16 0x60b880b6867380736072876286a072a063b882b686738073a8538753a2538253))).map Grid.toRows)
private def box30328_10_gram111_run32 : Option (Grid 12) := box30328_10_gram111_run32Rows.map Grid.ofRows
private theorem box30328_10_gram111_run32_eq : (box30328_10_gram111_run0.bind (run row30328Orientation.signs 16 0x60b880b6867380736072876286a072a063b882b686738073a8538753a2538253)) = box30328_10_gram111_run32 := by decide +kernel

private theorem box30328_10_gram111_run : box30328_10_gram109_right.bind (run row30328Orientation.signs 48 0x60b880b6867380736072876286a072a063b882b686738073a8538753a2538253a672a3726372a0726072823053203210a8b753b787b372a0b3703170712031b772b571a5b073b052a051a1b071b0b3a0b210b0738073b3a2a372a07232707230) = box30328_10_gram111_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x60b880b6867380736072876286a072a063b882b686738073a8538753a2538253a672a3726372a0726072823053203210a8b753b787b372a0b3703170712031b772b571a5b073b052a051a1b071b0b3a0b210b0738073b3a2a372a07232707230 box30328_10_gram111_run0_eq (box30328_10_gram111_run32_eq)

def box30328_10_gram111 : Tree 12 := .close 48 0x60b880b6867380736072876286a072a063b882b686738073a8538753a2538253a672a3726372a0726072823053203210a8b753b787b372a0b3703170712031b772b571a5b073b052a051a1b071b0b3a0b210b0738073b3a2a372a07232707230
private theorem box30328_10_gram111_checked : box30328_10_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram109_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram111_run (by decide +kernel)

def box30328_10_gram109 : Tree 12 := .split 13 0x72a0a07272a0a07272a071a5b052a05172b5a1b5a0b5b2a5ba75 0 7 (100724403282854) box30328_10_gram110 box30328_10_gram111
private theorem box30328_10_gram109_checked : box30328_10_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram101_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram109_run box30328_10_gram109_left_eq box30328_10_gram109_right_eq box30328_10_gram110_checked box30328_10_gram111_checked

def box30328_10_gram101 : Tree 12 := .split 1 0x8073 5 7 (-183565563210422) box30328_10_gram102 box30328_10_gram109
private theorem box30328_10_gram101_checked : box30328_10_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram97_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram101_run box30328_10_gram101_left_eq box30328_10_gram101_right_eq box30328_10_gram102_checked box30328_10_gram109_checked

def box30328_10_gram97 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (89047139133544) box30328_10_gram98 box30328_10_gram101
theorem box30328_10_gram97_checked : box30328_10_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram96_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram97_run box30328_10_gram97_left_eq box30328_10_gram97_right_eq box30328_10_gram98_checked box30328_10_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
