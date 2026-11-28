module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_12_gram100_run : box30328_12_gram99_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram99_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram99_left

private def box30328_12_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram99_left 0 0 5 7 (-162099482761146) false).map Grid.toRows)
private def box30328_12_gram100_left : Option (Grid 12) := box30328_12_gram100_leftRows.map Grid.ofRows
private theorem box30328_12_gram100_left_eq : splitChild? row30328Orientation.signs box30328_12_gram99_left 0 0 5 7 (-162099482761146) false = box30328_12_gram100_left := by decide +kernel

private def box30328_12_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram99_left 0 0 5 7 (-162099482761146) true).map Grid.toRows)
private def box30328_12_gram100_right : Option (Grid 12) := box30328_12_gram100_rightRows.map Grid.ofRows
private theorem box30328_12_gram100_right_eq : splitChild? row30328Orientation.signs box30328_12_gram99_left 0 0 5 7 (-162099482761146) true = box30328_12_gram100_right := by decide +kernel

private def box30328_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram100_left.bind (run row30328Orientation.signs 32 0x71a5b0a5a0726072b052a05172b5a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70a072b052a05172a0a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_12_gram101_run0 : Option (Grid 12) := box30328_12_gram101_run0Rows.map Grid.ofRows
private theorem box30328_12_gram101_run0_eq : (box30328_12_gram100_left.bind (run row30328Orientation.signs 32 0x71a5b0a5a0726072b052a05172b5a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70a072b052a05172a0a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75)) = box30328_12_gram101_run0 := by decide +kernel

private def box30328_12_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram101_run0.bind (run row30328Orientation.signs 9 0x71a5b0a5a0726072b052a05172b5a1b5b2a5))).map Grid.toRows)
private def box30328_12_gram101_run32 : Option (Grid 12) := box30328_12_gram101_run32Rows.map Grid.ofRows
private theorem box30328_12_gram101_run32_eq : (box30328_12_gram101_run0.bind (run row30328Orientation.signs 9 0x71a5b0a5a0726072b052a05172b5a1b5b2a5)) = box30328_12_gram101_run32 := by decide +kernel

private theorem box30328_12_gram101_run : box30328_12_gram100_left.bind (run row30328Orientation.signs 41 0x71a5b0a5a0726072b052a05172b5a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70a072b052a05172a0a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75) = box30328_12_gram101_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x71a5b0a5a0726072b052a05172b5a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70a072b052a05172a0a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75 box30328_12_gram101_run0_eq (box30328_12_gram101_run32_eq)

private def box30328_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram101_run32 0 0 0 5 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram101_left : Option (Grid 12) := box30328_12_gram101_leftRows.map Grid.ofRows
private theorem box30328_12_gram101_left_eq : splitChild? row30328Orientation.signs box30328_12_gram101_run32 0 0 0 5 (136392300865726) false = box30328_12_gram101_left := by decide +kernel

private def box30328_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram101_run32 0 0 0 5 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram101_right : Option (Grid 12) := box30328_12_gram101_rightRows.map Grid.ofRows
private theorem box30328_12_gram101_right_eq : splitChild? row30328Orientation.signs box30328_12_gram101_run32 0 0 0 5 (136392300865726) true = box30328_12_gram101_right := by decide +kernel

private def box30328_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram101_left.bind (run row30328Orientation.signs 32 0x9762927176b071b097a072a0a270b1702170215090a750a79276907672b571a570a597a290a29172a07260725072b07171b097a075a072a0a270b170217092a672b571a5b0a570a590a2a672a072b052b271a05175a072a0ba70a670a120712092a672b5a672a0726072b052b271a051a1b072a0ba70a67021507120))).map Grid.toRows)
private def box30328_12_gram102_run0 : Option (Grid 12) := box30328_12_gram102_run0Rows.map Grid.ofRows
private theorem box30328_12_gram102_run0_eq : (box30328_12_gram101_left.bind (run row30328Orientation.signs 32 0x9762927176b071b097a072a0a270b1702170215090a750a79276907672b571a570a597a290a29172a07260725072b07171b097a075a072a0a270b170217092a672b571a5b0a570a590a2a672a072b052b271a05175a072a0ba70a670a120712092a672b5a672a0726072b052b271a051a1b072a0ba70a67021507120)) = box30328_12_gram102_run0 := by decide +kernel

private def box30328_12_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram102_run0.bind (run row30328Orientation.signs 30 0x9762927176b071b097a072a0a270b1702170215090a750a79276907672b571a570a597a290a29172a07260725072b07171b097a075a072a0a270b170))).map Grid.toRows)
private def box30328_12_gram102_run32 : Option (Grid 12) := box30328_12_gram102_run32Rows.map Grid.ofRows
private theorem box30328_12_gram102_run32_eq : (box30328_12_gram102_run0.bind (run row30328Orientation.signs 30 0x9762927176b071b097a072a0a270b1702170215090a750a79276907672b571a570a597a290a29172a07260725072b07171b097a075a072a0a270b170)) = box30328_12_gram102_run32 := by decide +kernel

private theorem box30328_12_gram102_run : box30328_12_gram101_left.bind (run row30328Orientation.signs 62 0x9762927176b071b097a072a0a270b1702170215090a750a79276907672b571a570a597a290a29172a07260725072b07171b097a075a072a0a270b170217092a672b571a5b0a570a590a2a672a072b052b271a05175a072a0ba70a670a120712092a672b5a672a0726072b052b271a051a1b072a0ba70a67021507120) = box30328_12_gram102_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x9762927176b071b097a072a0a270b1702170215090a750a79276907672b571a570a597a290a29172a07260725072b07171b097a075a072a0a270b170217092a672b571a5b0a570a590a2a672a072b052b271a05175a072a0ba70a670a120712092a672b5a672a0726072b052b271a051a1b072a0ba70a67021507120 box30328_12_gram102_run0_eq (box30328_12_gram102_run32_eq)

def box30328_12_gram102 : Tree 12 := .close 62 0x9762927176b071b097a072a0a270b1702170215090a750a79276907672b571a570a597a290a29172a07260725072b07171b097a075a072a0a270b170217092a672b571a5b0a570a590a2a672a072b052b271a05175a072a0ba70a670a120712092a672b5a672a0726072b052b271a051a1b072a0ba70a67021507120
private theorem box30328_12_gram102_checked : box30328_12_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram101_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram102_run (by decide +kernel)

private def box30328_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram101_right.bind (run row30328Orientation.signs 32 0x5041546064a940a990a7907697a290a260a2a6726572a451a051a6b076b065b0a1b072a0ba70a270927697a270a2a0726072b052b071a05176b0a1b071b0b2a072a0ba70a270b17092a672b571a565a270a2a672a0726072b052b271b071a051a1b071b0a670712072b571a5b0a56072b052b271a0514051a1b072a0ba7021507120))).map Grid.toRows)
private def box30328_12_gram103_run0 : Option (Grid 12) := box30328_12_gram103_run0Rows.map Grid.ofRows
private theorem box30328_12_gram103_run0_eq : (box30328_12_gram101_right.bind (run row30328Orientation.signs 32 0x5041546064a940a990a7907697a290a260a2a6726572a451a051a6b076b065b0a1b072a0ba70a270927697a270a2a0726072b052b071a05176b0a1b071b0b2a072a0ba70a270b17092a672b571a565a270a2a672a0726072b052b271b071a051a1b071b0a670712072b571a5b0a56072b052b271a0514051a1b072a0ba7021507120)) = box30328_12_gram103_run0 := by decide +kernel

private def box30328_12_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram103_run0.bind (run row30328Orientation.signs 32 0x5041546064a940a990a7907697a290a260a2a6726572a451a051a6b076b065b0a1b072a0ba70a270927697a270a2a0726072b052b071a05176b0a1b071b0b2a072a0))).map Grid.toRows)
private def box30328_12_gram103_run32 : Option (Grid 12) := box30328_12_gram103_run32Rows.map Grid.ofRows
private theorem box30328_12_gram103_run32_eq : (box30328_12_gram103_run0.bind (run row30328Orientation.signs 32 0x5041546064a940a990a7907697a290a260a2a6726572a451a051a6b076b065b0a1b072a0ba70a270927697a270a2a0726072b052b071a05176b0a1b071b0b2a072a0)) = box30328_12_gram103_run32 := by decide +kernel

private def box30328_12_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram103_run32.bind (run row30328Orientation.signs 1 0x5041))).map Grid.toRows)
private def box30328_12_gram103_run64 : Option (Grid 12) := box30328_12_gram103_run64Rows.map Grid.ofRows
private theorem box30328_12_gram103_run64_eq : (box30328_12_gram103_run32.bind (run row30328Orientation.signs 1 0x5041)) = box30328_12_gram103_run64 := by decide +kernel

private theorem box30328_12_gram103_run : box30328_12_gram101_right.bind (run row30328Orientation.signs 65 0x5041546064a940a990a7907697a290a260a2a6726572a451a051a6b076b065b0a1b072a0ba70a270927697a270a2a0726072b052b071a05176b0a1b071b0b2a072a0ba70a270b17092a672b571a565a270a2a672a0726072b052b271b071a051a1b071b0a670712072b571a5b0a56072b052b271a0514051a1b072a0ba7021507120) = box30328_12_gram103_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x5041546064a940a990a7907697a290a260a2a6726572a451a051a6b076b065b0a1b072a0ba70a270927697a270a2a0726072b052b071a05176b0a1b071b0b2a072a0ba70a270b17092a672b571a565a270a2a672a0726072b052b271b071a051a1b071b0a670712072b571a5b0a56072b052b271a0514051a1b072a0ba7021507120 box30328_12_gram103_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x5041546064a940a990a7907697a290a260a2a6726572a451a051a6b076b065b0a1b072a0ba70a270927697a270a2a0726072b052b071a05176b0a1b071b0b2a072a0 box30328_12_gram103_run32_eq (box30328_12_gram103_run64_eq))

def box30328_12_gram103 : Tree 12 := .close 65 0x5041546064a940a990a7907697a290a260a2a6726572a451a051a6b076b065b0a1b072a0ba70a270927697a270a2a0726072b052b071a05176b0a1b071b0b2a072a0ba70a270b17092a672b571a565a270a2a672a0726072b052b271b071a051a1b071b0a670712072b571a5b0a56072b052b271a0514051a1b072a0ba7021507120
private theorem box30328_12_gram103_checked : box30328_12_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram101_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram103_run (by decide +kernel)

def box30328_12_gram101 : Tree 12 := .split 41 0x71a5b0a5a0726072b052a05172b5a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70a072b052a05172a0a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75 0 5 (136392300865726) box30328_12_gram102 box30328_12_gram103
private theorem box30328_12_gram101_checked : box30328_12_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram100_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram101_run box30328_12_gram101_left_eq box30328_12_gram101_right_eq box30328_12_gram102_checked box30328_12_gram103_checked

private def box30328_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram100_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_12_gram104_run0 : Option (Grid 12) := box30328_12_gram104_run0Rows.map Grid.ofRows
private theorem box30328_12_gram104_run0_eq : (box30328_12_gram100_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_12_gram104_run0 := by decide +kernel

private theorem box30328_12_gram104_run : box30328_12_gram100_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_12_gram104_run0 :=
  box30328_12_gram104_run0_eq

private def box30328_12_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram104_run0 0 0 0 5 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram104_left : Option (Grid 12) := box30328_12_gram104_leftRows.map Grid.ofRows
private theorem box30328_12_gram104_left_eq : splitChild? row30328Orientation.signs box30328_12_gram104_run0 0 0 0 5 (136392300865726) false = box30328_12_gram104_left := by decide +kernel

private def box30328_12_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram104_run0 0 0 0 5 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram104_right : Option (Grid 12) := box30328_12_gram104_rightRows.map Grid.ofRows
private theorem box30328_12_gram104_right_eq : splitChild? row30328Orientation.signs box30328_12_gram104_run0 0 0 0 5 (136392300865726) true = box30328_12_gram104_right := by decide +kernel

private def box30328_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram104_left.bind (run row30328Orientation.signs 11 0xa051a120a0b7a0b5b075b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_12_gram105_run0 : Option (Grid 12) := box30328_12_gram105_run0Rows.map Grid.ofRows
private theorem box30328_12_gram105_run0_eq : (box30328_12_gram104_left.bind (run row30328Orientation.signs 11 0xa051a120a0b7a0b5b075b052b210b0a7b052a0512150)) = box30328_12_gram105_run0 := by decide +kernel

private theorem box30328_12_gram105_run : box30328_12_gram104_left.bind (run row30328Orientation.signs 11 0xa051a120a0b7a0b5b075b052b210b0a7b052a0512150) = box30328_12_gram105_run0 :=
  box30328_12_gram105_run0_eq

def box30328_12_gram105 : Tree 12 := .close 11 0xa051a120a0b7a0b5b075b052b210b0a7b052a0512150
private theorem box30328_12_gram105_checked : box30328_12_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram104_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram105_run (by decide +kernel)

private def box30328_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram104_right.bind (run row30328Orientation.signs 9 0x72a0a051712072b571a5a152a052b2512150))).map Grid.toRows)
private def box30328_12_gram106_run0 : Option (Grid 12) := box30328_12_gram106_run0Rows.map Grid.ofRows
private theorem box30328_12_gram106_run0_eq : (box30328_12_gram104_right.bind (run row30328Orientation.signs 9 0x72a0a051712072b571a5a152a052b2512150)) = box30328_12_gram106_run0 := by decide +kernel

private theorem box30328_12_gram106_run : box30328_12_gram104_right.bind (run row30328Orientation.signs 9 0x72a0a051712072b571a5a152a052b2512150) = box30328_12_gram106_run0 :=
  box30328_12_gram106_run0_eq

private def box30328_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram106_run0 0 0 0 7 (43329746641927) false).map Grid.toRows)
private def box30328_12_gram106_left : Option (Grid 12) := box30328_12_gram106_leftRows.map Grid.ofRows
private theorem box30328_12_gram106_left_eq : splitChild? row30328Orientation.signs box30328_12_gram106_run0 0 0 0 7 (43329746641927) false = box30328_12_gram106_left := by decide +kernel

private def box30328_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram106_run0 0 0 0 7 (43329746641927) true).map Grid.toRows)
private def box30328_12_gram106_right : Option (Grid 12) := box30328_12_gram106_rightRows.map Grid.ofRows
private theorem box30328_12_gram106_right_eq : splitChild? row30328Orientation.signs box30328_12_gram106_run0 0 0 0 7 (43329746641927) true = box30328_12_gram106_right := by decide +kernel

private def box30328_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram106_left.bind (run row30328Orientation.signs 10 0xa076a6b5a0756052a0516570a120a07260727210))).map Grid.toRows)
private def box30328_12_gram107_run0 : Option (Grid 12) := box30328_12_gram107_run0Rows.map Grid.ofRows
private theorem box30328_12_gram107_run0_eq : (box30328_12_gram106_left.bind (run row30328Orientation.signs 10 0xa076a6b5a0756052a0516570a120a07260727210)) = box30328_12_gram107_run0 := by decide +kernel

private theorem box30328_12_gram107_run : box30328_12_gram106_left.bind (run row30328Orientation.signs 10 0xa076a6b5a0756052a0516570a120a07260727210) = box30328_12_gram107_run0 :=
  box30328_12_gram107_run0_eq

def box30328_12_gram107 : Tree 12 := .close 10 0xa076a6b5a0756052a0516570a120a07260727210
private theorem box30328_12_gram107_checked : box30328_12_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram106_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram107_run (by decide +kernel)

private theorem box30328_12_gram108_run : box30328_12_gram106_right.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram106_right :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram106_right

private def box30328_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram106_right 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram108_left : Option (Grid 12) := box30328_12_gram108_leftRows.map Grid.ofRows
private theorem box30328_12_gram108_left_eq : splitChild? row30328Orientation.signs box30328_12_gram106_right 0 0 5 7 (-140054615874931) false = box30328_12_gram108_left := by decide +kernel

private def box30328_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram106_right 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram108_right : Option (Grid 12) := box30328_12_gram108_rightRows.map Grid.ofRows
private theorem box30328_12_gram108_right_eq : splitChild? row30328Orientation.signs box30328_12_gram106_right 0 0 5 7 (-140054615874931) true = box30328_12_gram108_right := by decide +kernel

private def box30328_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram108_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram109_run0 : Option (Grid 12) := box30328_12_gram109_run0Rows.map Grid.ofRows
private theorem box30328_12_gram109_run0_eq : (box30328_12_gram108_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_12_gram109_run0 := by decide +kernel

private theorem box30328_12_gram109_run : box30328_12_gram108_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_12_gram109_run0 :=
  box30328_12_gram109_run0_eq

def box30328_12_gram109 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_12_gram109_checked : box30328_12_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram108_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram109_run (by decide +kernel)

private def box30328_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram108_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_12_gram110_run0 : Option (Grid 12) := box30328_12_gram110_run0Rows.map Grid.ofRows
private theorem box30328_12_gram110_run0_eq : (box30328_12_gram108_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75)) = box30328_12_gram110_run0 := by decide +kernel

private theorem box30328_12_gram110_run : box30328_12_gram108_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75) = box30328_12_gram110_run0 :=
  box30328_12_gram110_run0_eq

def box30328_12_gram110 : Tree 12 := .close 7 0x51707150712072b5b2a571a5ba75
private theorem box30328_12_gram110_checked : box30328_12_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram108_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram110_run (by decide +kernel)

def box30328_12_gram108 : Tree 12 := .split 0 0x0 5 7 (-140054615874931) box30328_12_gram109 box30328_12_gram110
private theorem box30328_12_gram108_checked : box30328_12_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram106_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram108_run box30328_12_gram108_left_eq box30328_12_gram108_right_eq box30328_12_gram109_checked box30328_12_gram110_checked

def box30328_12_gram106 : Tree 12 := .split 9 0x72a0a051712072b571a5a152a052b2512150 0 7 (43329746641927) box30328_12_gram107 box30328_12_gram108
private theorem box30328_12_gram106_checked : box30328_12_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram104_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram106_run box30328_12_gram106_left_eq box30328_12_gram106_right_eq box30328_12_gram107_checked box30328_12_gram108_checked

def box30328_12_gram104 : Tree 12 := .split 2 0xa1b5ba75 0 5 (136392300865726) box30328_12_gram105 box30328_12_gram106
private theorem box30328_12_gram104_checked : box30328_12_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram100_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram104_run box30328_12_gram104_left_eq box30328_12_gram104_right_eq box30328_12_gram105_checked box30328_12_gram106_checked

def box30328_12_gram100 : Tree 12 := .split 0 0x0 5 7 (-162099482761146) box30328_12_gram101 box30328_12_gram104
theorem box30328_12_gram100_checked : box30328_12_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram99_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram100_run box30328_12_gram100_left_eq box30328_12_gram100_right_eq box30328_12_gram101_checked box30328_12_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
