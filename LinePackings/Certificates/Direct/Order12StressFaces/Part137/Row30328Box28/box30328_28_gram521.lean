module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_28_gram521_run : box30328_28_gram520_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram520_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram520_left

private def box30328_28_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram520_left 0 0 0 5 (186598911097747) false).map Grid.toRows)
private def box30328_28_gram521_left : Option (Grid 12) := box30328_28_gram521_leftRows.map Grid.ofRows
private theorem box30328_28_gram521_left_eq : splitChild? row30328Orientation.signs box30328_28_gram520_left 0 0 0 5 (186598911097747) false = box30328_28_gram521_left := by decide +kernel

private def box30328_28_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram520_left 0 0 0 5 (186598911097747) true).map Grid.toRows)
private def box30328_28_gram521_right : Option (Grid 12) := box30328_28_gram521_rightRows.map Grid.ofRows
private theorem box30328_28_gram521_right_eq : splitChild? row30328Orientation.signs box30328_28_gram520_left 0 0 0 5 (186598911097747) true = box30328_28_gram521_right := by decide +kernel

private theorem box30328_28_gram522_run : box30328_28_gram521_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram521_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram521_left

private def box30328_28_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram521_left 0 0 0 7 (96415740332583) false).map Grid.toRows)
private def box30328_28_gram522_left : Option (Grid 12) := box30328_28_gram522_leftRows.map Grid.ofRows
private theorem box30328_28_gram522_left_eq : splitChild? row30328Orientation.signs box30328_28_gram521_left 0 0 0 7 (96415740332583) false = box30328_28_gram522_left := by decide +kernel

private def box30328_28_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram521_left 0 0 0 7 (96415740332583) true).map Grid.toRows)
private def box30328_28_gram522_right : Option (Grid 12) := box30328_28_gram522_rightRows.map Grid.ofRows
private theorem box30328_28_gram522_right_eq : splitChild? row30328Orientation.signs box30328_28_gram521_left 0 0 0 7 (96415740332583) true = box30328_28_gram522_right := by decide +kernel

private theorem box30328_28_gram523_run : box30328_28_gram522_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram522_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram522_left

private def box30328_28_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram522_left 0 0 5 7 (-189036698875532) false).map Grid.toRows)
private def box30328_28_gram523_left : Option (Grid 12) := box30328_28_gram523_leftRows.map Grid.ofRows
private theorem box30328_28_gram523_left_eq : splitChild? row30328Orientation.signs box30328_28_gram522_left 0 0 5 7 (-189036698875532) false = box30328_28_gram523_left := by decide +kernel

private def box30328_28_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram522_left 0 0 5 7 (-189036698875532) true).map Grid.toRows)
private def box30328_28_gram523_right : Option (Grid 12) := box30328_28_gram523_rightRows.map Grid.ofRows
private theorem box30328_28_gram523_right_eq : splitChild? row30328Orientation.signs box30328_28_gram522_left 0 0 5 7 (-189036698875532) true = box30328_28_gram523_right := by decide +kernel

private def box30328_28_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram523_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram524_run0 : Option (Grid 12) := box30328_28_gram524_run0Rows.map Grid.ofRows
private theorem box30328_28_gram524_run0_eq : (box30328_28_gram523_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram524_run0 := by decide +kernel

private theorem box30328_28_gram524_run : box30328_28_gram523_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram524_run0 :=
  box30328_28_gram524_run0_eq

def box30328_28_gram524 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram524_checked : box30328_28_gram524.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram523_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram524_run (by decide +kernel)

private def box30328_28_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram523_right.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_28_gram525_run0 : Option (Grid 12) := box30328_28_gram525_run0Rows.map Grid.ofRows
private theorem box30328_28_gram525_run0_eq : (box30328_28_gram523_right.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_28_gram525_run0 := by decide +kernel

private theorem box30328_28_gram525_run : box30328_28_gram523_right.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_28_gram525_run0 :=
  box30328_28_gram525_run0_eq

private def box30328_28_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram525_run0 0 0 0 5 (175326014752101) false).map Grid.toRows)
private def box30328_28_gram525_left : Option (Grid 12) := box30328_28_gram525_leftRows.map Grid.ofRows
private theorem box30328_28_gram525_left_eq : splitChild? row30328Orientation.signs box30328_28_gram525_run0 0 0 0 5 (175326014752101) false = box30328_28_gram525_left := by decide +kernel

private def box30328_28_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram525_run0 0 0 0 5 (175326014752101) true).map Grid.toRows)
private def box30328_28_gram525_right : Option (Grid 12) := box30328_28_gram525_rightRows.map Grid.ofRows
private theorem box30328_28_gram525_right_eq : splitChild? row30328Orientation.signs box30328_28_gram525_run0 0 0 0 5 (175326014752101) true = box30328_28_gram525_right := by decide +kernel

private def box30328_28_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram525_left.bind (run row30328Orientation.signs 24 0x6372b052a051a1b0b2a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_28_gram526_run0 : Option (Grid 12) := box30328_28_gram526_run0Rows.map Grid.ofRows
private theorem box30328_28_gram526_run0_eq : (box30328_28_gram525_left.bind (run row30328Orientation.signs 24 0x6372b052a051a1b0b2a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150)) = box30328_28_gram526_run0 := by decide +kernel

private theorem box30328_28_gram526_run : box30328_28_gram525_left.bind (run row30328Orientation.signs 24 0x6372b052a051a1b0b2a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150) = box30328_28_gram526_run0 :=
  box30328_28_gram526_run0_eq

private def box30328_28_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram526_run0 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram526_left : Option (Grid 12) := box30328_28_gram526_leftRows.map Grid.ofRows
private theorem box30328_28_gram526_left_eq : splitChild? row30328Orientation.signs box30328_28_gram526_run0 0 0 0 7 (85142843986937) false = box30328_28_gram526_left := by decide +kernel

private def box30328_28_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram526_run0 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram526_right : Option (Grid 12) := box30328_28_gram526_rightRows.map Grid.ofRows
private theorem box30328_28_gram526_right_eq : splitChild? row30328Orientation.signs box30328_28_gram526_run0 0 0 0 7 (85142843986937) true = box30328_28_gram526_right := by decide +kernel

private def box30328_28_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram526_left.bind (run row30328Orientation.signs 5 0x63703170607271b072a0))).map Grid.toRows)
private def box30328_28_gram527_run0 : Option (Grid 12) := box30328_28_gram527_run0Rows.map Grid.ofRows
private theorem box30328_28_gram527_run0_eq : (box30328_28_gram526_left.bind (run row30328Orientation.signs 5 0x63703170607271b072a0)) = box30328_28_gram527_run0 := by decide +kernel

private theorem box30328_28_gram527_run : box30328_28_gram526_left.bind (run row30328Orientation.signs 5 0x63703170607271b072a0) = box30328_28_gram527_run0 :=
  box30328_28_gram527_run0_eq

private def box30328_28_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram527_run0 0 0 5 7 (-178982696418779) false).map Grid.toRows)
private def box30328_28_gram527_left : Option (Grid 12) := box30328_28_gram527_leftRows.map Grid.ofRows
private theorem box30328_28_gram527_left_eq : splitChild? row30328Orientation.signs box30328_28_gram527_run0 0 0 5 7 (-178982696418779) false = box30328_28_gram527_left := by decide +kernel

private def box30328_28_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram527_run0 0 0 5 7 (-178982696418779) true).map Grid.toRows)
private def box30328_28_gram527_right : Option (Grid 12) := box30328_28_gram527_rightRows.map Grid.ofRows
private theorem box30328_28_gram527_right_eq : splitChild? row30328Orientation.signs box30328_28_gram527_run0 0 0 5 7 (-178982696418779) true = box30328_28_gram527_right := by decide +kernel

private def box30328_28_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram527_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram528_run0 : Option (Grid 12) := box30328_28_gram528_run0Rows.map Grid.ofRows
private theorem box30328_28_gram528_run0_eq : (box30328_28_gram527_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram528_run0 := by decide +kernel

private theorem box30328_28_gram528_run : box30328_28_gram527_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram528_run0 :=
  box30328_28_gram528_run0_eq

def box30328_28_gram528 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram528_checked : box30328_28_gram528.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram527_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram528_run (by decide +kernel)

private def box30328_28_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram527_right.bind (run row30328Orientation.signs 32 0x65838563865353828532653263707630321063b882b6b3a5865382536072653272a0637031705310321063b853b78653867265726072a051a1b071b072a0b370637031706520b31063b8b3a7a2b5a0b5b1a5b0a58253a37231726072b052a051a1b0b2a082a072a0b3703270a8b782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370))).map Grid.toRows)
private def box30328_28_gram529_run0 : Option (Grid 12) := box30328_28_gram529_run0Rows.map Grid.ofRows
private theorem box30328_28_gram529_run0_eq : (box30328_28_gram527_right.bind (run row30328Orientation.signs 32 0x65838563865353828532653263707630321063b882b6b3a5865382536072653272a0637031705310321063b853b78653867265726072a051a1b071b072a0b370637031706520b31063b8b3a7a2b5a0b5b1a5b0a58253a37231726072b052a051a1b0b2a082a072a0b3703270a8b782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370)) = box30328_28_gram529_run0 := by decide +kernel

private def box30328_28_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram529_run0.bind (run row30328Orientation.signs 32 0x65838563865353828532653263707630321063b882b6b3a5865382536072653272a0637031705310321063b853b78653867265726072a051a1b071b072a0b370637031706520b310))).map Grid.toRows)
private def box30328_28_gram529_run32 : Option (Grid 12) := box30328_28_gram529_run32Rows.map Grid.ofRows
private theorem box30328_28_gram529_run32_eq : (box30328_28_gram529_run0.bind (run row30328Orientation.signs 32 0x65838563865353828532653263707630321063b882b6b3a5865382536072653272a0637031705310321063b853b78653867265726072a051a1b071b072a0b370637031706520b310)) = box30328_28_gram529_run32 := by decide +kernel

private def box30328_28_gram529_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram529_run32.bind (run row30328Orientation.signs 4 0x6583856386535382))).map Grid.toRows)
private def box30328_28_gram529_run64 : Option (Grid 12) := box30328_28_gram529_run64Rows.map Grid.ofRows
private theorem box30328_28_gram529_run64_eq : (box30328_28_gram529_run32.bind (run row30328Orientation.signs 4 0x6583856386535382)) = box30328_28_gram529_run64 := by decide +kernel

private theorem box30328_28_gram529_run : box30328_28_gram527_right.bind (run row30328Orientation.signs 68 0x65838563865353828532653263707630321063b882b6b3a5865382536072653272a0637031705310321063b853b78653867265726072a051a1b071b072a0b370637031706520b31063b8b3a7a2b5a0b5b1a5b0a58253a37231726072b052a051a1b0b2a082a072a0b3703270a8b782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370) = box30328_28_gram529_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x65838563865353828532653263707630321063b882b6b3a5865382536072653272a0637031705310321063b853b78653867265726072a051a1b071b072a0b370637031706520b31063b8b3a7a2b5a0b5b1a5b0a58253a37231726072b052a051a1b0b2a082a072a0b3703270a8b782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370 box30328_28_gram529_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x65838563865353828532653263707630321063b882b6b3a5865382536072653272a0637031705310321063b853b78653867265726072a051a1b071b072a0b370637031706520b310 box30328_28_gram529_run32_eq (box30328_28_gram529_run64_eq))

def box30328_28_gram529 : Tree 12 := .close 68 0x65838563865353828532653263707630321063b882b6b3a5865382536072653272a0637031705310321063b853b78653867265726072a051a1b071b072a0b370637031706520b31063b8b3a7a2b5a0b5b1a5b0a58253a37231726072b052a051a1b0b2a082a072a0b3703270a8b782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370
private theorem box30328_28_gram529_checked : box30328_28_gram529.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram527_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram529_run (by decide +kernel)

def box30328_28_gram527 : Tree 12 := .split 5 0x63703170607271b072a0 5 7 (-178982696418779) box30328_28_gram528 box30328_28_gram529
private theorem box30328_28_gram527_checked : box30328_28_gram527.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram526_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram527_run box30328_28_gram527_left_eq box30328_28_gram527_right_eq box30328_28_gram528_checked box30328_28_gram529_checked

private def box30328_28_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram526_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram530_run0 : Option (Grid 12) := box30328_28_gram530_run0Rows.map Grid.ofRows
private theorem box30328_28_gram530_run0_eq : (box30328_28_gram526_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram530_run0 := by decide +kernel

private theorem box30328_28_gram530_run : box30328_28_gram526_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram530_run0 :=
  box30328_28_gram530_run0_eq

def box30328_28_gram530 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram530_checked : box30328_28_gram530.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram526_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram530_run (by decide +kernel)

def box30328_28_gram526 : Tree 12 := .split 24 0x6372b052a051a1b0b2a0327072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150 0 7 (85142843986937) box30328_28_gram527 box30328_28_gram530
private theorem box30328_28_gram526_checked : box30328_28_gram526.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram525_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram526_run box30328_28_gram526_left_eq box30328_28_gram526_right_eq box30328_28_gram527_checked box30328_28_gram530_checked

private def box30328_28_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram525_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram531_run0 : Option (Grid 12) := box30328_28_gram531_run0Rows.map Grid.ofRows
private theorem box30328_28_gram531_run0_eq : (box30328_28_gram525_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram531_run0 := by decide +kernel

private theorem box30328_28_gram531_run : box30328_28_gram525_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram531_run0 :=
  box30328_28_gram531_run0_eq

def box30328_28_gram531 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram531_checked : box30328_28_gram531.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram525_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram531_run (by decide +kernel)

def box30328_28_gram525 : Tree 12 := .split 2 0xb2a5ba75 0 5 (175326014752101) box30328_28_gram526 box30328_28_gram531
private theorem box30328_28_gram525_checked : box30328_28_gram525.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram523_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram525_run box30328_28_gram525_left_eq box30328_28_gram525_right_eq box30328_28_gram526_checked box30328_28_gram531_checked

def box30328_28_gram523 : Tree 12 := .split 0 0x0 5 7 (-189036698875532) box30328_28_gram524 box30328_28_gram525
private theorem box30328_28_gram523_checked : box30328_28_gram523.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram522_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram523_run box30328_28_gram523_left_eq box30328_28_gram523_right_eq box30328_28_gram524_checked box30328_28_gram525_checked

private def box30328_28_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram522_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram532_run0 : Option (Grid 12) := box30328_28_gram532_run0Rows.map Grid.ofRows
private theorem box30328_28_gram532_run0_eq : (box30328_28_gram522_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram532_run0 := by decide +kernel

private theorem box30328_28_gram532_run : box30328_28_gram522_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram532_run0 :=
  box30328_28_gram532_run0_eq

def box30328_28_gram532 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram532_checked : box30328_28_gram532.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram522_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram532_run (by decide +kernel)

def box30328_28_gram522 : Tree 12 := .split 0 0x0 0 7 (96415740332583) box30328_28_gram523 box30328_28_gram532
private theorem box30328_28_gram522_checked : box30328_28_gram522.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram521_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram522_run box30328_28_gram522_left_eq box30328_28_gram522_right_eq box30328_28_gram523_checked box30328_28_gram532_checked

private def box30328_28_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram521_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram533_run0 : Option (Grid 12) := box30328_28_gram533_run0Rows.map Grid.ofRows
private theorem box30328_28_gram533_run0_eq : (box30328_28_gram521_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram533_run0 := by decide +kernel

private theorem box30328_28_gram533_run : box30328_28_gram521_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram533_run0 :=
  box30328_28_gram533_run0_eq

def box30328_28_gram533 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram533_checked : box30328_28_gram533.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram521_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram533_run (by decide +kernel)

def box30328_28_gram521 : Tree 12 := .split 0 0x0 0 5 (186598911097747) box30328_28_gram522 box30328_28_gram533
theorem box30328_28_gram521_checked : box30328_28_gram521.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram520_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram521_run box30328_28_gram521_left_eq box30328_28_gram521_right_eq box30328_28_gram522_checked box30328_28_gram533_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
