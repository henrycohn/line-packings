module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram219_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_20_gram220_run0 : Option (Grid 12) := box30328_20_gram220_run0Rows.map Grid.ofRows
private theorem box30328_20_gram220_run0_eq : (box30328_20_gram219_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_20_gram220_run0 := by decide +kernel

private theorem box30328_20_gram220_run : box30328_20_gram219_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_20_gram220_run0 :=
  box30328_20_gram220_run0_eq

private def box30328_20_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram220_run0 0 0 0 7 (93128684350646) false).map Grid.toRows)
private def box30328_20_gram220_left : Option (Grid 12) := box30328_20_gram220_leftRows.map Grid.ofRows
private theorem box30328_20_gram220_left_eq : splitChild? row30328Orientation.signs box30328_20_gram220_run0 0 0 0 7 (93128684350646) false = box30328_20_gram220_left := by decide +kernel

private def box30328_20_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram220_run0 0 0 0 7 (93128684350646) true).map Grid.toRows)
private def box30328_20_gram220_right : Option (Grid 12) := box30328_20_gram220_rightRows.map Grid.ofRows
private theorem box30328_20_gram220_right_eq : splitChild? row30328Orientation.signs box30328_20_gram220_run0 0 0 0 7 (93128684350646) true = box30328_20_gram220_right := by decide +kernel

private theorem box30328_20_gram221_run : box30328_20_gram220_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram220_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram220_left

private def box30328_20_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram220_left 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram221_left : Option (Grid 12) := box30328_20_gram221_leftRows.map Grid.ofRows
private theorem box30328_20_gram221_left_eq : splitChild? row30328Orientation.signs box30328_20_gram220_left 0 0 5 7 (-144259190227577) false = box30328_20_gram221_left := by decide +kernel

private def box30328_20_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram220_left 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram221_right : Option (Grid 12) := box30328_20_gram221_rightRows.map Grid.ofRows
private theorem box30328_20_gram221_right_eq : splitChild? row30328Orientation.signs box30328_20_gram220_left 0 0 5 7 (-144259190227577) true = box30328_20_gram221_right := by decide +kernel

private def box30328_20_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram221_left.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram222_run0 : Option (Grid 12) := box30328_20_gram222_run0Rows.map Grid.ofRows
private theorem box30328_20_gram222_run0_eq : (box30328_20_gram221_left.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_20_gram222_run0 := by decide +kernel

private theorem box30328_20_gram222_run : box30328_20_gram221_left.bind (run row30328Orientation.signs 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_20_gram222_run0 :=
  box30328_20_gram222_run0_eq

def box30328_20_gram222 : Tree 12 := .close 13 0xb0a7b075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_20_gram222_checked : box30328_20_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram221_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram222_run (by decide +kernel)

private def box30328_20_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram221_right.bind (run row30328Orientation.signs 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram223_run0 : Option (Grid 12) := box30328_20_gram223_run0Rows.map Grid.ofRows
private theorem box30328_20_gram223_run0_eq : (box30328_20_gram221_right.bind (run row30328Orientation.signs 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_20_gram223_run0 := by decide +kernel

private theorem box30328_20_gram223_run : box30328_20_gram221_right.bind (run row30328Orientation.signs 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75) = box30328_20_gram223_run0 :=
  box30328_20_gram223_run0_eq

def box30328_20_gram223 : Tree 12 := .close 10 0xa075a051a120a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_20_gram223_checked : box30328_20_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram221_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram223_run (by decide +kernel)

def box30328_20_gram221 : Tree 12 := .split 0 0x0 5 7 (-144259190227577) box30328_20_gram222 box30328_20_gram223
private theorem box30328_20_gram221_checked : box30328_20_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram220_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram221_run box30328_20_gram221_left_eq box30328_20_gram221_right_eq box30328_20_gram222_checked box30328_20_gram223_checked

private def box30328_20_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram220_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_20_gram224_run0 : Option (Grid 12) := box30328_20_gram224_run0Rows.map Grid.ofRows
private theorem box30328_20_gram224_run0_eq : (box30328_20_gram220_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_20_gram224_run0 := by decide +kernel

private theorem box30328_20_gram224_run : box30328_20_gram220_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_20_gram224_run0 :=
  box30328_20_gram224_run0_eq

private def box30328_20_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram224_run0 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram224_left : Option (Grid 12) := box30328_20_gram224_leftRows.map Grid.ofRows
private theorem box30328_20_gram224_left_eq : splitChild? row30328Orientation.signs box30328_20_gram224_run0 0 0 5 7 (-144259190227577) false = box30328_20_gram224_left := by decide +kernel

private def box30328_20_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram224_run0 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram224_right : Option (Grid 12) := box30328_20_gram224_rightRows.map Grid.ofRows
private theorem box30328_20_gram224_right_eq : splitChild? row30328Orientation.signs box30328_20_gram224_run0 0 0 5 7 (-144259190227577) true = box30328_20_gram224_right := by decide +kernel

private def box30328_20_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram224_left.bind (run row30328Orientation.signs 4 0x71a572b5a1b5ba75))).map Grid.toRows)
private def box30328_20_gram225_run0 : Option (Grid 12) := box30328_20_gram225_run0Rows.map Grid.ofRows
private theorem box30328_20_gram225_run0_eq : (box30328_20_gram224_left.bind (run row30328Orientation.signs 4 0x71a572b5a1b5ba75)) = box30328_20_gram225_run0 := by decide +kernel

private theorem box30328_20_gram225_run : box30328_20_gram224_left.bind (run row30328Orientation.signs 4 0x71a572b5a1b5ba75) = box30328_20_gram225_run0 :=
  box30328_20_gram225_run0_eq

private def box30328_20_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram225_run0 0 0 0 5 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram225_left : Option (Grid 12) := box30328_20_gram225_leftRows.map Grid.ofRows
private theorem box30328_20_gram225_left_eq : splitChild? row30328Orientation.signs box30328_20_gram225_run0 0 0 0 5 (127490167093844) false = box30328_20_gram225_left := by decide +kernel

private def box30328_20_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram225_run0 0 0 0 5 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram225_right : Option (Grid 12) := box30328_20_gram225_rightRows.map Grid.ofRows
private theorem box30328_20_gram225_right_eq : splitChild? row30328Orientation.signs box30328_20_gram225_run0 0 0 0 5 (127490167093844) true = box30328_20_gram225_right := by decide +kernel

private def box30328_20_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram225_left.bind (run row30328Orientation.signs 3 0x712072102150))).map Grid.toRows)
private def box30328_20_gram226_run0 : Option (Grid 12) := box30328_20_gram226_run0Rows.map Grid.ofRows
private theorem box30328_20_gram226_run0_eq : (box30328_20_gram225_left.bind (run row30328Orientation.signs 3 0x712072102150)) = box30328_20_gram226_run0 := by decide +kernel

private theorem box30328_20_gram226_run : box30328_20_gram225_left.bind (run row30328Orientation.signs 3 0x712072102150) = box30328_20_gram226_run0 :=
  box30328_20_gram226_run0_eq

private def box30328_20_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram226_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram226_left : Option (Grid 12) := box30328_20_gram226_leftRows.map Grid.ofRows
private theorem box30328_20_gram226_left_eq : splitChild? row30328Orientation.signs box30328_20_gram226_run0 0 0 0 7 (104582511931712) false = box30328_20_gram226_left := by decide +kernel

private def box30328_20_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram226_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram226_right : Option (Grid 12) := box30328_20_gram226_rightRows.map Grid.ofRows
private theorem box30328_20_gram226_right_eq : splitChild? row30328Orientation.signs box30328_20_gram226_run0 0 0 0 7 (104582511931712) true = box30328_20_gram226_right := by decide +kernel

private def box30328_20_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram226_left.bind (run row30328Orientation.signs 14 0x10b7b1a571a5a175b075b073b3a2a372a172b052b271327071207210))).map Grid.toRows)
private def box30328_20_gram227_run0 : Option (Grid 12) := box30328_20_gram227_run0Rows.map Grid.ofRows
private theorem box30328_20_gram227_run0_eq : (box30328_20_gram226_left.bind (run row30328Orientation.signs 14 0x10b7b1a571a5a175b075b073b3a2a372a172b052b271327071207210)) = box30328_20_gram227_run0 := by decide +kernel

private theorem box30328_20_gram227_run : box30328_20_gram226_left.bind (run row30328Orientation.signs 14 0x10b7b1a571a5a175b075b073b3a2a372a172b052b271327071207210) = box30328_20_gram227_run0 :=
  box30328_20_gram227_run0_eq

def box30328_20_gram227 : Tree 12 := .close 14 0x10b7b1a571a5a175b075b073b3a2a372a172b052b271327071207210
private theorem box30328_20_gram227_checked : box30328_20_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram226_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram227_run (by decide +kernel)

private def box30328_20_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram226_right.bind (run row30328Orientation.signs 32 0x875387628652657172515370865071507130531082b6867580a3a8738073a853875382536572a37265b0317082305320321053b7617231726072b052b271b071b3a032707210a0b7b0a772b5b1a571a5a175b052b271a051a12071203120721071a58073a372a172a07232707230))).map Grid.toRows)
private def box30328_20_gram228_run0 : Option (Grid 12) := box30328_20_gram228_run0Rows.map Grid.ofRows
private theorem box30328_20_gram228_run0_eq : (box30328_20_gram226_right.bind (run row30328Orientation.signs 32 0x875387628652657172515370865071507130531082b6867580a3a8738073a853875382536572a37265b0317082305320321053b7617231726072b052b271b071b3a032707210a0b7b0a772b5b1a571a5a175b052b271a051a12071203120721071a58073a372a172a07232707230)) = box30328_20_gram228_run0 := by decide +kernel

private def box30328_20_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram228_run0.bind (run row30328Orientation.signs 23 0x875387628652657172515370865071507130531082b6867580a3a8738073a853875382536572a37265b031708230))).map Grid.toRows)
private def box30328_20_gram228_run32 : Option (Grid 12) := box30328_20_gram228_run32Rows.map Grid.ofRows
private theorem box30328_20_gram228_run32_eq : (box30328_20_gram228_run0.bind (run row30328Orientation.signs 23 0x875387628652657172515370865071507130531082b6867580a3a8738073a853875382536572a37265b031708230)) = box30328_20_gram228_run32 := by decide +kernel

private theorem box30328_20_gram228_run : box30328_20_gram226_right.bind (run row30328Orientation.signs 55 0x875387628652657172515370865071507130531082b6867580a3a8738073a853875382536572a37265b0317082305320321053b7617231726072b052b271b071b3a032707210a0b7b0a772b5b1a571a5a175b052b271a051a12071203120721071a58073a372a172a07232707230) = box30328_20_gram228_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x875387628652657172515370865071507130531082b6867580a3a8738073a853875382536572a37265b0317082305320321053b7617231726072b052b271b071b3a032707210a0b7b0a772b5b1a571a5a175b052b271a051a12071203120721071a58073a372a172a07232707230 box30328_20_gram228_run0_eq (box30328_20_gram228_run32_eq)

def box30328_20_gram228 : Tree 12 := .close 55 0x875387628652657172515370865071507130531082b6867580a3a8738073a853875382536572a37265b0317082305320321053b7617231726072b052b271b071b3a032707210a0b7b0a772b5b1a571a5a175b052b271a051a12071203120721071a58073a372a172a07232707230
private theorem box30328_20_gram228_checked : box30328_20_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram226_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram228_run (by decide +kernel)

def box30328_20_gram226 : Tree 12 := .split 3 0x712072102150 0 7 (104582511931712) box30328_20_gram227 box30328_20_gram228
private theorem box30328_20_gram226_checked : box30328_20_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram225_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram226_run box30328_20_gram226_left_eq box30328_20_gram226_right_eq box30328_20_gram227_checked box30328_20_gram228_checked

private def box30328_20_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram225_right.bind (run row30328Orientation.signs 2 0x72102150))).map Grid.toRows)
private def box30328_20_gram229_run0 : Option (Grid 12) := box30328_20_gram229_run0Rows.map Grid.ofRows
private theorem box30328_20_gram229_run0_eq : (box30328_20_gram225_right.bind (run row30328Orientation.signs 2 0x72102150)) = box30328_20_gram229_run0 := by decide +kernel

private theorem box30328_20_gram229_run : box30328_20_gram225_right.bind (run row30328Orientation.signs 2 0x72102150) = box30328_20_gram229_run0 :=
  box30328_20_gram229_run0_eq

private def box30328_20_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram229_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram229_left : Option (Grid 12) := box30328_20_gram229_leftRows.map Grid.ofRows
private theorem box30328_20_gram229_left_eq : splitChild? row30328Orientation.signs box30328_20_gram229_run0 0 0 0 7 (104582511931712) false = box30328_20_gram229_left := by decide +kernel

private def box30328_20_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram229_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram229_right : Option (Grid 12) := box30328_20_gram229_rightRows.map Grid.ofRows
private theorem box30328_20_gram229_right_eq : splitChild? row30328Orientation.signs box30328_20_gram229_run0 0 0 0 7 (104582511931712) true = box30328_20_gram229_right := by decide +kernel

private def box30328_20_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram229_left.bind (run row30328Orientation.signs 15 0xb0a7b075a075b052b271a051a1207210a0b771a5a172b052b27171207210))).map Grid.toRows)
private def box30328_20_gram230_run0 : Option (Grid 12) := box30328_20_gram230_run0Rows.map Grid.ofRows
private theorem box30328_20_gram230_run0_eq : (box30328_20_gram229_left.bind (run row30328Orientation.signs 15 0xb0a7b075a075b052b271a051a1207210a0b771a5a172b052b27171207210)) = box30328_20_gram230_run0 := by decide +kernel

private theorem box30328_20_gram230_run : box30328_20_gram229_left.bind (run row30328Orientation.signs 15 0xb0a7b075a075b052b271a051a1207210a0b771a5a172b052b27171207210) = box30328_20_gram230_run0 :=
  box30328_20_gram230_run0_eq

def box30328_20_gram230 : Tree 12 := .close 15 0xb0a7b075a075b052b271a051a1207210a0b771a5a172b052b27171207210
private theorem box30328_20_gram230_checked : box30328_20_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram229_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram230_run (by decide +kernel)

private def box30328_20_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram229_right.bind (run row30328Orientation.signs 32 0x8076608576836583867380738753657263726072876287b086a072a063b882b687a38673a853a253805365a2a672a3726372a07260728052b07172a063b8a8b7b1a5a17586738753a2538253a3726372823071305320321053b7a051b3a03170a0b772b571a5a372a1723172b052b271b071a0513270721071a5b0a5a17272a071203120a0738073a0727230))).map Grid.toRows)
private def box30328_20_gram231_run0 : Option (Grid 12) := box30328_20_gram231_run0Rows.map Grid.ofRows
private theorem box30328_20_gram231_run0_eq : (box30328_20_gram229_right.bind (run row30328Orientation.signs 32 0x8076608576836583867380738753657263726072876287b086a072a063b882b687a38673a853a253805365a2a672a3726372a07260728052b07172a063b8a8b7b1a5a17586738753a2538253a3726372823071305320321053b7a051b3a03170a0b772b571a5a372a1723172b052b271b071a0513270721071a5b0a5a17272a071203120a0738073a0727230)) = box30328_20_gram231_run0 := by decide +kernel

private def box30328_20_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram231_run0.bind (run row30328Orientation.signs 32 0x8076608576836583867380738753657263726072876287b086a072a063b882b687a38673a853a253805365a2a672a3726372a07260728052b07172a063b8a8b7b1a5a17586738753a2538253))).map Grid.toRows)
private def box30328_20_gram231_run32 : Option (Grid 12) := box30328_20_gram231_run32Rows.map Grid.ofRows
private theorem box30328_20_gram231_run32_eq : (box30328_20_gram231_run0.bind (run row30328Orientation.signs 32 0x8076608576836583867380738753657263726072876287b086a072a063b882b687a38673a853a253805365a2a672a3726372a07260728052b07172a063b8a8b7b1a5a17586738753a2538253)) = box30328_20_gram231_run32 := by decide +kernel

private def box30328_20_gram231_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram231_run32.bind (run row30328Orientation.signs 6 0x807660857683658386738073))).map Grid.toRows)
private def box30328_20_gram231_run64 : Option (Grid 12) := box30328_20_gram231_run64Rows.map Grid.ofRows
private theorem box30328_20_gram231_run64_eq : (box30328_20_gram231_run32.bind (run row30328Orientation.signs 6 0x807660857683658386738073)) = box30328_20_gram231_run64 := by decide +kernel

private theorem box30328_20_gram231_run : box30328_20_gram229_right.bind (run row30328Orientation.signs 70 0x8076608576836583867380738753657263726072876287b086a072a063b882b687a38673a853a253805365a2a672a3726372a07260728052b07172a063b8a8b7b1a5a17586738753a2538253a3726372823071305320321053b7a051b3a03170a0b772b571a5a372a1723172b052b271b071a0513270721071a5b0a5a17272a071203120a0738073a0727230) = box30328_20_gram231_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x8076608576836583867380738753657263726072876287b086a072a063b882b687a38673a853a253805365a2a672a3726372a07260728052b07172a063b8a8b7b1a5a17586738753a2538253a3726372823071305320321053b7a051b3a03170a0b772b571a5a372a1723172b052b271b071a0513270721071a5b0a5a17272a071203120a0738073a0727230 box30328_20_gram231_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x8076608576836583867380738753657263726072876287b086a072a063b882b687a38673a853a253805365a2a672a3726372a07260728052b07172a063b8a8b7b1a5a17586738753a2538253 box30328_20_gram231_run32_eq (box30328_20_gram231_run64_eq))

def box30328_20_gram231 : Tree 12 := .close 70 0x8076608576836583867380738753657263726072876287b086a072a063b882b687a38673a853a253805365a2a672a3726372a07260728052b07172a063b8a8b7b1a5a17586738753a2538253a3726372823071305320321053b7a051b3a03170a0b772b571a5a372a1723172b052b271b071a0513270721071a5b0a5a17272a071203120a0738073a0727230
private theorem box30328_20_gram231_checked : box30328_20_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram229_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram231_run (by decide +kernel)

def box30328_20_gram229 : Tree 12 := .split 2 0x72102150 0 7 (104582511931712) box30328_20_gram230 box30328_20_gram231
private theorem box30328_20_gram229_checked : box30328_20_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram225_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram229_run box30328_20_gram229_left_eq box30328_20_gram229_right_eq box30328_20_gram230_checked box30328_20_gram231_checked

def box30328_20_gram225 : Tree 12 := .split 4 0x71a572b5a1b5ba75 0 5 (127490167093844) box30328_20_gram226 box30328_20_gram229
private theorem box30328_20_gram225_checked : box30328_20_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram224_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram225_run box30328_20_gram225_left_eq box30328_20_gram225_right_eq box30328_20_gram226_checked box30328_20_gram229_checked

private def box30328_20_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram224_right.bind (run row30328Orientation.signs 29 0xa07575a0a0b7a0b5b052b210b0a7a051a120a0b7b052b210b0a7a051a120a0b7b052b210b0a7a051a120a0b7b052b2a6a0b5b052a6b7b0a5ba75))).map Grid.toRows)
private def box30328_20_gram232_run0 : Option (Grid 12) := box30328_20_gram232_run0Rows.map Grid.ofRows
private theorem box30328_20_gram232_run0_eq : (box30328_20_gram224_right.bind (run row30328Orientation.signs 29 0xa07575a0a0b7a0b5b052b210b0a7a051a120a0b7b052b210b0a7a051a120a0b7b052b210b0a7a051a120a0b7b052b2a6a0b5b052a6b7b0a5ba75)) = box30328_20_gram232_run0 := by decide +kernel

private theorem box30328_20_gram232_run : box30328_20_gram224_right.bind (run row30328Orientation.signs 29 0xa07575a0a0b7a0b5b052b210b0a7a051a120a0b7b052b210b0a7a051a120a0b7b052b210b0a7a051a120a0b7b052b2a6a0b5b052a6b7b0a5ba75) = box30328_20_gram232_run0 :=
  box30328_20_gram232_run0_eq

def box30328_20_gram232 : Tree 12 := .close 29 0xa07575a0a0b7a0b5b052b210b0a7a051a120a0b7b052b210b0a7a051a120a0b7b052b210b0a7a051a120a0b7b052b2a6a0b5b052a6b7b0a5ba75
private theorem box30328_20_gram232_checked : box30328_20_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram224_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram232_run (by decide +kernel)

def box30328_20_gram224 : Tree 12 := .split 1 0x7230 5 7 (-144259190227577) box30328_20_gram225 box30328_20_gram232
private theorem box30328_20_gram224_checked : box30328_20_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram220_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram224_run box30328_20_gram224_left_eq box30328_20_gram224_right_eq box30328_20_gram225_checked box30328_20_gram232_checked

def box30328_20_gram220 : Tree 12 := .split 1 0x2150 0 7 (93128684350646) box30328_20_gram221 box30328_20_gram224
theorem box30328_20_gram220_checked : box30328_20_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram219_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram220_run box30328_20_gram220_left_eq box30328_20_gram220_right_eq box30328_20_gram221_checked box30328_20_gram224_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
