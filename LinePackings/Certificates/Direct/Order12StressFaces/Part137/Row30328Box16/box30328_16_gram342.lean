module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_16_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram341_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_16_gram342_run0 : Option (Grid 12) := box30328_16_gram342_run0Rows.map Grid.ofRows
private theorem box30328_16_gram342_run0_eq : (box30328_16_gram341_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_16_gram342_run0 := by decide +kernel

private theorem box30328_16_gram342_run : box30328_16_gram341_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_16_gram342_run0 :=
  box30328_16_gram342_run0_eq

private def box30328_16_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram342_run0 0 0 0 5 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram342_left : Option (Grid 12) := box30328_16_gram342_leftRows.map Grid.ofRows
private theorem box30328_16_gram342_left_eq : splitChild? row30328Orientation.signs box30328_16_gram342_run0 0 0 0 5 (137666693116435) false = box30328_16_gram342_left := by decide +kernel

private def box30328_16_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram342_run0 0 0 0 5 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram342_right : Option (Grid 12) := box30328_16_gram342_rightRows.map Grid.ofRows
private theorem box30328_16_gram342_right_eq : splitChild? row30328Orientation.signs box30328_16_gram342_run0 0 0 0 5 (137666693116435) true = box30328_16_gram342_right := by decide +kernel

private def box30328_16_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram342_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_16_gram343_run0 : Option (Grid 12) := box30328_16_gram343_run0Rows.map Grid.ofRows
private theorem box30328_16_gram343_run0_eq : (box30328_16_gram342_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_16_gram343_run0 := by decide +kernel

private theorem box30328_16_gram343_run : box30328_16_gram342_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_16_gram343_run0 :=
  box30328_16_gram343_run0_eq

private def box30328_16_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram343_run0 0 0 0 7 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram343_left : Option (Grid 12) := box30328_16_gram343_leftRows.map Grid.ofRows
private theorem box30328_16_gram343_left_eq : splitChild? row30328Orientation.signs box30328_16_gram343_run0 0 0 0 7 (137666693116435) false = box30328_16_gram343_left := by decide +kernel

private def box30328_16_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram343_run0 0 0 0 7 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram343_right : Option (Grid 12) := box30328_16_gram343_rightRows.map Grid.ofRows
private theorem box30328_16_gram343_right_eq : splitChild? row30328Orientation.signs box30328_16_gram343_run0 0 0 0 7 (137666693116435) true = box30328_16_gram343_right := by decide +kernel

private theorem box30328_16_gram344_run : box30328_16_gram343_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram343_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram343_left

private def box30328_16_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram343_left 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram344_left : Option (Grid 12) := box30328_16_gram344_leftRows.map Grid.ofRows
private theorem box30328_16_gram344_left_eq : splitChild? row30328Orientation.signs box30328_16_gram343_left 0 0 5 7 (-185323202973695) false = box30328_16_gram344_left := by decide +kernel

private def box30328_16_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram343_left 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram344_right : Option (Grid 12) := box30328_16_gram344_rightRows.map Grid.ofRows
private theorem box30328_16_gram344_right_eq : splitChild? row30328Orientation.signs box30328_16_gram343_left 0 0 5 7 (-185323202973695) true = box30328_16_gram344_right := by decide +kernel

private def box30328_16_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram344_left.bind (run row30328Orientation.signs 32 0x8520821080b6827680736073876387b063708730763063b882b680b68653865063b865b065a2a6b08650b07365a25372b052a6b0b3a06370b21053b7b073b0526052a051b3a032a0b2a5b0a5ba756572a3726372a172a072b052b271327072507150))).map Grid.toRows)
private def box30328_16_gram345_run0 : Option (Grid 12) := box30328_16_gram345_run0Rows.map Grid.ofRows
private theorem box30328_16_gram345_run0_eq : (box30328_16_gram344_left.bind (run row30328Orientation.signs 32 0x8520821080b6827680736073876387b063708730763063b882b680b68653865063b865b065a2a6b08650b07365a25372b052a6b0b3a06370b21053b7b073b0526052a051b3a032a0b2a5b0a5ba756572a3726372a172a072b052b271327072507150)) = box30328_16_gram345_run0 := by decide +kernel

private def box30328_16_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram345_run0.bind (run row30328Orientation.signs 17 0x8520821080b6827680736073876387b063708730763063b882b680b68653865063b8))).map Grid.toRows)
private def box30328_16_gram345_run32 : Option (Grid 12) := box30328_16_gram345_run32Rows.map Grid.ofRows
private theorem box30328_16_gram345_run32_eq : (box30328_16_gram345_run0.bind (run row30328Orientation.signs 17 0x8520821080b6827680736073876387b063708730763063b882b680b68653865063b8)) = box30328_16_gram345_run32 := by decide +kernel

private theorem box30328_16_gram345_run : box30328_16_gram344_left.bind (run row30328Orientation.signs 49 0x8520821080b6827680736073876387b063708730763063b882b680b68653865063b865b065a2a6b08650b07365a25372b052a6b0b3a06370b21053b7b073b0526052a051b3a032a0b2a5b0a5ba756572a3726372a172a072b052b271327072507150) = box30328_16_gram345_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x8520821080b6827680736073876387b063708730763063b882b680b68653865063b865b065a2a6b08650b07365a25372b052a6b0b3a06370b21053b7b073b0526052a051b3a032a0b2a5b0a5ba756572a3726372a172a072b052b271327072507150 box30328_16_gram345_run0_eq (box30328_16_gram345_run32_eq)

def box30328_16_gram345 : Tree 12 := .close 49 0x8520821080b6827680736073876387b063708730763063b882b680b68653865063b865b065a2a6b08650b07365a25372b052a6b0b3a06370b21053b7b073b0526052a051b3a032a0b2a5b0a5ba756572a3726372a172a072b052b271327072507150
private theorem box30328_16_gram345_checked : box30328_16_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram344_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram345_run (by decide +kernel)

private def box30328_16_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram344_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75))).map Grid.toRows)
private def box30328_16_gram346_run0 : Option (Grid 12) := box30328_16_gram346_run0Rows.map Grid.ofRows
private theorem box30328_16_gram346_run0_eq : (box30328_16_gram344_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75)) = box30328_16_gram346_run0 := by decide +kernel

private theorem box30328_16_gram346_run : box30328_16_gram344_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75) = box30328_16_gram346_run0 :=
  box30328_16_gram346_run0_eq

private def box30328_16_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram346_run0 0 0 0 5 (126123127244601) false).map Grid.toRows)
private def box30328_16_gram346_left : Option (Grid 12) := box30328_16_gram346_leftRows.map Grid.ofRows
private theorem box30328_16_gram346_left_eq : splitChild? row30328Orientation.signs box30328_16_gram346_run0 0 0 0 5 (126123127244601) false = box30328_16_gram346_left := by decide +kernel

private def box30328_16_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram346_run0 0 0 0 5 (126123127244601) true).map Grid.toRows)
private def box30328_16_gram346_right : Option (Grid 12) := box30328_16_gram346_rightRows.map Grid.ofRows
private theorem box30328_16_gram346_right_eq : splitChild? row30328Orientation.signs box30328_16_gram346_run0 0 0 0 5 (126123127244601) true = box30328_16_gram346_right := by decide +kernel

private def box30328_16_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram346_left.bind (run row30328Orientation.signs 32 0x826565838563865382536372763265325320321063b86372865031505310805331725310321072b58073875331726052b25082305310321053b772b571a5b0736572a1723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a032a0b25072b571a5b073a372a051a1b0b3a03270b25072b5a0b5b073a372b052b3a03270b21072b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150))).map Grid.toRows)
private def box30328_16_gram347_run0 : Option (Grid 12) := box30328_16_gram347_run0Rows.map Grid.ofRows
private theorem box30328_16_gram347_run0_eq : (box30328_16_gram346_left.bind (run row30328Orientation.signs 32 0x826565838563865382536372763265325320321063b86372865031505310805331725310321072b58073875331726052b25082305310321053b772b571a5b0736572a1723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a032a0b25072b571a5b073a372a051a1b0b3a03270b25072b5a0b5b073a372b052b3a03270b21072b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150)) = box30328_16_gram347_run0 := by decide +kernel

private def box30328_16_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram347_run0.bind (run row30328Orientation.signs 32 0x826565838563865382536372763265325320321063b86372865031505310805331725310321072b58073875331726052b25082305310321053b772b571a5b0736572a1723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a032a0b25072b571a5b073a372a051a1b0b3a03270))).map Grid.toRows)
private def box30328_16_gram347_run32 : Option (Grid 12) := box30328_16_gram347_run32Rows.map Grid.ofRows
private theorem box30328_16_gram347_run32_eq : (box30328_16_gram347_run0.bind (run row30328Orientation.signs 32 0x826565838563865382536372763265325320321063b86372865031505310805331725310321072b58073875331726052b25082305310321053b772b571a5b0736572a1723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a032a0b25072b571a5b073a372a051a1b0b3a03270)) = box30328_16_gram347_run32 := by decide +kernel

private def box30328_16_gram347_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram347_run32.bind (run row30328Orientation.signs 26 0x826565838563865382536372763265325320321063b86372865031505310805331725310321072b58073875331726052b2508230))).map Grid.toRows)
private def box30328_16_gram347_run64 : Option (Grid 12) := box30328_16_gram347_run64Rows.map Grid.ofRows
private theorem box30328_16_gram347_run64_eq : (box30328_16_gram347_run32.bind (run row30328Orientation.signs 26 0x826565838563865382536372763265325320321063b86372865031505310805331725310321072b58073875331726052b2508230)) = box30328_16_gram347_run64 := by decide +kernel

private theorem box30328_16_gram347_run : box30328_16_gram346_left.bind (run row30328Orientation.signs 90 0x826565838563865382536372763265325320321063b86372865031505310805331725310321072b58073875331726052b25082305310321053b772b571a5b0736572a1723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a032a0b25072b571a5b073a372a051a1b0b3a03270b25072b5a0b5b073a372b052b3a03270b21072b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150) = box30328_16_gram347_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x826565838563865382536372763265325320321063b86372865031505310805331725310321072b58073875331726052b25082305310321053b772b571a5b0736572a1723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a032a0b25072b571a5b073a372a051a1b0b3a03270b25072b5a0b5b073a372b052b3a03270b21072b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150 box30328_16_gram347_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x826565838563865382536372763265325320321063b86372865031505310805331725310321072b58073875331726052b25082305310321053b772b571a5b0736572a1723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a032a0b25072b571a5b073a372a051a1b0b3a03270 box30328_16_gram347_run32_eq (box30328_16_gram347_run64_eq))

def box30328_16_gram347 : Tree 12 := .close 90 0x826565838563865382536372763265325320321063b86372865031505310805331725310321072b58073875331726052b25082305310321053b772b571a5b0736572a1723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a032a0b25072b571a5b073a372a051a1b0b3a03270b25072b5a0b5b073a372b052b3a03270b21072b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150
private theorem box30328_16_gram347_checked : box30328_16_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram346_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram347_run (by decide +kernel)

private def box30328_16_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram346_right.bind (run row30328Orientation.signs 32 0x3172321080738753317260525310321072b56572317232a0b25053b772b5a0b571a5b073b052a051a1b0b3a0b250b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a032a03120a0b5b0a5a372b052327072502150))).map Grid.toRows)
private def box30328_16_gram348_run0 : Option (Grid 12) := box30328_16_gram348_run0Rows.map Grid.ofRows
private theorem box30328_16_gram348_run0_eq : (box30328_16_gram346_right.bind (run row30328Orientation.signs 32 0x3172321080738753317260525310321072b56572317232a0b25053b772b5a0b571a5b073b052a051a1b0b3a0b250b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a032a03120a0b5b0a5a372b052327072502150)) = box30328_16_gram348_run0 := by decide +kernel

private def box30328_16_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram348_run0.bind (run row30328Orientation.signs 12 0x3172321080738753317260525310321072b56572317232a0))).map Grid.toRows)
private def box30328_16_gram348_run32 : Option (Grid 12) := box30328_16_gram348_run32Rows.map Grid.ofRows
private theorem box30328_16_gram348_run32_eq : (box30328_16_gram348_run0.bind (run row30328Orientation.signs 12 0x3172321080738753317260525310321072b56572317232a0)) = box30328_16_gram348_run32 := by decide +kernel

private theorem box30328_16_gram348_run : box30328_16_gram346_right.bind (run row30328Orientation.signs 44 0x3172321080738753317260525310321072b56572317232a0b25053b772b5a0b571a5b073b052a051a1b0b3a0b250b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a032a03120a0b5b0a5a372b052327072502150) = box30328_16_gram348_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x3172321080738753317260525310321072b56572317232a0b25053b772b5a0b571a5b073b052a051a1b0b3a0b250b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a032a03120a0b5b0a5a372b052327072502150 box30328_16_gram348_run0_eq (box30328_16_gram348_run32_eq)

private def box30328_16_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram348_run32 0 0 0 7 (126123127244601) false).map Grid.toRows)
private def box30328_16_gram348_left : Option (Grid 12) := box30328_16_gram348_leftRows.map Grid.ofRows
private theorem box30328_16_gram348_left_eq : splitChild? row30328Orientation.signs box30328_16_gram348_run32 0 0 0 7 (126123127244601) false = box30328_16_gram348_left := by decide +kernel

private def box30328_16_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram348_run32 0 0 0 7 (126123127244601) true).map Grid.toRows)
private def box30328_16_gram348_right : Option (Grid 12) := box30328_16_gram348_rightRows.map Grid.ofRows
private theorem box30328_16_gram348_right_eq : splitChild? row30328Orientation.signs box30328_16_gram348_run32 0 0 0 7 (126123127244601) true = box30328_16_gram348_right := by decide +kernel

private def box30328_16_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram348_left.bind (run row30328Orientation.signs 28 0x7063605263b865838653637265b065a086505310321063b880738753a6b065a03170865071305310b073807387533172a07272a053103210))).map Grid.toRows)
private def box30328_16_gram349_run0 : Option (Grid 12) := box30328_16_gram349_run0Rows.map Grid.ofRows
private theorem box30328_16_gram349_run0_eq : (box30328_16_gram348_left.bind (run row30328Orientation.signs 28 0x7063605263b865838653637265b065a086505310321063b880738753a6b065a03170865071305310b073807387533172a07272a053103210)) = box30328_16_gram349_run0 := by decide +kernel

private theorem box30328_16_gram349_run : box30328_16_gram348_left.bind (run row30328Orientation.signs 28 0x7063605263b865838653637265b065a086505310321063b880738753a6b065a03170865071305310b073807387533172a07272a053103210) = box30328_16_gram349_run0 :=
  box30328_16_gram349_run0_eq

def box30328_16_gram349 : Tree 12 := .close 28 0x7063605263b865838653637265b065a086505310321063b880738753a6b065a03170865071305310b073807387533172a07272a053103210
private theorem box30328_16_gram349_checked : box30328_16_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram348_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram349_run (by decide +kernel)

private def box30328_16_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram348_right.bind (run row30328Orientation.signs 19 0x763063b8865363725372605265b065a032a0865063b8a07380736572a372a072607286507230))).map Grid.toRows)
private def box30328_16_gram350_run0 : Option (Grid 12) := box30328_16_gram350_run0Rows.map Grid.ofRows
private theorem box30328_16_gram350_run0_eq : (box30328_16_gram348_right.bind (run row30328Orientation.signs 19 0x763063b8865363725372605265b065a032a0865063b8a07380736572a372a072607286507230)) = box30328_16_gram350_run0 := by decide +kernel

private theorem box30328_16_gram350_run : box30328_16_gram348_right.bind (run row30328Orientation.signs 19 0x763063b8865363725372605265b065a032a0865063b8a07380736572a372a072607286507230) = box30328_16_gram350_run0 :=
  box30328_16_gram350_run0_eq

def box30328_16_gram350 : Tree 12 := .close 19 0x763063b8865363725372605265b065a032a0865063b8a07380736572a372a072607286507230
private theorem box30328_16_gram350_checked : box30328_16_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram348_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram350_run (by decide +kernel)

def box30328_16_gram348 : Tree 12 := .split 44 0x3172321080738753317260525310321072b56572317232a0b25053b772b5a0b571a5b073b052a051a1b0b3a0b250b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a032a03120a0b5b0a5a372b052327072502150 0 7 (126123127244601) box30328_16_gram349 box30328_16_gram350
private theorem box30328_16_gram348_checked : box30328_16_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram346_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram348_run box30328_16_gram348_left_eq box30328_16_gram348_right_eq box30328_16_gram349_checked box30328_16_gram350_checked

def box30328_16_gram346 : Tree 12 := .split 3 0xb2a5b0a5ba75 0 5 (126123127244601) box30328_16_gram347 box30328_16_gram348
private theorem box30328_16_gram346_checked : box30328_16_gram346.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram344_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram346_run box30328_16_gram346_left_eq box30328_16_gram346_right_eq box30328_16_gram347_checked box30328_16_gram348_checked

def box30328_16_gram344 : Tree 12 := .split 0 0x0 5 7 (-185323202973695) box30328_16_gram345 box30328_16_gram346
private theorem box30328_16_gram344_checked : box30328_16_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram343_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram344_run box30328_16_gram344_left_eq box30328_16_gram344_right_eq box30328_16_gram345_checked box30328_16_gram346_checked

private def box30328_16_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram343_right.bind (run row30328Orientation.signs 25 0x763063b88653537265a053a032a06370865063b863726052b3a08650b0a7b0a5a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_16_gram351_run0 : Option (Grid 12) := box30328_16_gram351_run0Rows.map Grid.ofRows
private theorem box30328_16_gram351_run0_eq : (box30328_16_gram343_right.bind (run row30328Orientation.signs 25 0x763063b88653537265a053a032a06370865063b863726052b3a08650b0a7b0a5a07380736572a372a0726072327072507230)) = box30328_16_gram351_run0 := by decide +kernel

private theorem box30328_16_gram351_run : box30328_16_gram343_right.bind (run row30328Orientation.signs 25 0x763063b88653537265a053a032a06370865063b863726052b3a08650b0a7b0a5a07380736572a372a0726072327072507230) = box30328_16_gram351_run0 :=
  box30328_16_gram351_run0_eq

def box30328_16_gram351 : Tree 12 := .close 25 0x763063b88653537265a053a032a06370865063b863726052b3a08650b0a7b0a5a07380736572a372a0726072327072507230
private theorem box30328_16_gram351_checked : box30328_16_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram343_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram351_run (by decide +kernel)

def box30328_16_gram343 : Tree 12 := .split 1 0x2150 0 7 (137666693116435) box30328_16_gram344 box30328_16_gram351
private theorem box30328_16_gram343_checked : box30328_16_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram342_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram343_run box30328_16_gram343_left_eq box30328_16_gram343_right_eq box30328_16_gram344_checked box30328_16_gram351_checked

private def box30328_16_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram342_right.bind (run row30328Orientation.signs 3 0x637232707250))).map Grid.toRows)
private def box30328_16_gram352_run0 : Option (Grid 12) := box30328_16_gram352_run0Rows.map Grid.ofRows
private theorem box30328_16_gram352_run0_eq : (box30328_16_gram342_right.bind (run row30328Orientation.signs 3 0x637232707250)) = box30328_16_gram352_run0 := by decide +kernel

private theorem box30328_16_gram352_run : box30328_16_gram342_right.bind (run row30328Orientation.signs 3 0x637232707250) = box30328_16_gram352_run0 :=
  box30328_16_gram352_run0_eq

private def box30328_16_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram352_run0 0 0 0 7 (137666693116435) false).map Grid.toRows)
private def box30328_16_gram352_left : Option (Grid 12) := box30328_16_gram352_leftRows.map Grid.ofRows
private theorem box30328_16_gram352_left_eq : splitChild? row30328Orientation.signs box30328_16_gram352_run0 0 0 0 7 (137666693116435) false = box30328_16_gram352_left := by decide +kernel

private def box30328_16_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram352_run0 0 0 0 7 (137666693116435) true).map Grid.toRows)
private def box30328_16_gram352_right : Option (Grid 12) := box30328_16_gram352_rightRows.map Grid.ofRows
private theorem box30328_16_gram352_right_eq : splitChild? row30328Orientation.signs box30328_16_gram352_run0 0 0 0 7 (137666693116435) true = box30328_16_gram352_right := by decide +kernel

private theorem box30328_16_gram353_run : box30328_16_gram352_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram352_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram352_left

private def box30328_16_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram352_left 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram353_left : Option (Grid 12) := box30328_16_gram353_leftRows.map Grid.ofRows
private theorem box30328_16_gram353_left_eq : splitChild? row30328Orientation.signs box30328_16_gram352_left 0 0 5 7 (-185323202973695) false = box30328_16_gram353_left := by decide +kernel

private def box30328_16_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram352_left 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram353_right : Option (Grid 12) := box30328_16_gram353_rightRows.map Grid.ofRows
private theorem box30328_16_gram353_right_eq : splitChild? row30328Orientation.signs box30328_16_gram352_left 0 0 5 7 (-185323202973695) true = box30328_16_gram353_right := by decide +kernel

private def box30328_16_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram353_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram354_run0 : Option (Grid 12) := box30328_16_gram354_run0Rows.map Grid.ofRows
private theorem box30328_16_gram354_run0_eq : (box30328_16_gram353_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram354_run0 := by decide +kernel

private theorem box30328_16_gram354_run : box30328_16_gram353_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram354_run0 :=
  box30328_16_gram354_run0_eq

def box30328_16_gram354 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram354_checked : box30328_16_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram353_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram354_run (by decide +kernel)

private def box30328_16_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram353_right.bind (run row30328Orientation.signs 27 0x86a08073a853875353b7b3a0a372605272b5a6726572b052a1b0b2a032a072b5a0b5a372b052b2a032a0a0b5a372b052a8b5b0a5ba75))).map Grid.toRows)
private def box30328_16_gram355_run0 : Option (Grid 12) := box30328_16_gram355_run0Rows.map Grid.ofRows
private theorem box30328_16_gram355_run0_eq : (box30328_16_gram353_right.bind (run row30328Orientation.signs 27 0x86a08073a853875353b7b3a0a372605272b5a6726572b052a1b0b2a032a072b5a0b5a372b052b2a032a0a0b5a372b052a8b5b0a5ba75)) = box30328_16_gram355_run0 := by decide +kernel

private theorem box30328_16_gram355_run : box30328_16_gram353_right.bind (run row30328Orientation.signs 27 0x86a08073a853875353b7b3a0a372605272b5a6726572b052a1b0b2a032a072b5a0b5a372b052b2a032a0a0b5a372b052a8b5b0a5ba75) = box30328_16_gram355_run0 :=
  box30328_16_gram355_run0_eq

private def box30328_16_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram355_run0 0 0 0 5 (149210258988269) false).map Grid.toRows)
private def box30328_16_gram355_left : Option (Grid 12) := box30328_16_gram355_leftRows.map Grid.ofRows
private theorem box30328_16_gram355_left_eq : splitChild? row30328Orientation.signs box30328_16_gram355_run0 0 0 0 5 (149210258988269) false = box30328_16_gram355_left := by decide +kernel

private def box30328_16_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram355_run0 0 0 0 5 (149210258988269) true).map Grid.toRows)
private def box30328_16_gram355_right : Option (Grid 12) := box30328_16_gram355_rightRows.map Grid.ofRows
private theorem box30328_16_gram355_right_eq : splitChild? row30328Orientation.signs box30328_16_gram355_run0 0 0 0 5 (149210258988269) true = box30328_16_gram355_right := by decide +kernel

private def box30328_16_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram355_left.bind (run row30328Orientation.signs 32 0x763063b8607386536052653232a063b86583865063b853b780738753a37265b065a0b3a032a06370865053b78073875363a2a37253726052a6b065a0b3a032a0a0b5b0a56572a372b052a0517250))).map Grid.toRows)
private def box30328_16_gram356_run0 : Option (Grid 12) := box30328_16_gram356_run0Rows.map Grid.ofRows
private theorem box30328_16_gram356_run0_eq : (box30328_16_gram355_left.bind (run row30328Orientation.signs 32 0x763063b8607386536052653232a063b86583865063b853b780738753a37265b065a0b3a032a06370865053b78073875363a2a37253726052a6b065a0b3a032a0a0b5b0a56572a372b052a0517250)) = box30328_16_gram356_run0 := by decide +kernel

private def box30328_16_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram356_run0.bind (run row30328Orientation.signs 7 0x763063b8607386536052653232a0))).map Grid.toRows)
private def box30328_16_gram356_run32 : Option (Grid 12) := box30328_16_gram356_run32Rows.map Grid.ofRows
private theorem box30328_16_gram356_run32_eq : (box30328_16_gram356_run0.bind (run row30328Orientation.signs 7 0x763063b8607386536052653232a0)) = box30328_16_gram356_run32 := by decide +kernel

private theorem box30328_16_gram356_run : box30328_16_gram355_left.bind (run row30328Orientation.signs 39 0x763063b8607386536052653232a063b86583865063b853b780738753a37265b065a0b3a032a06370865053b78073875363a2a37253726052a6b065a0b3a032a0a0b5b0a56572a372b052a0517250) = box30328_16_gram356_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x763063b8607386536052653232a063b86583865063b853b780738753a37265b065a0b3a032a06370865053b78073875363a2a37253726052a6b065a0b3a032a0a0b5b0a56572a372b052a0517250 box30328_16_gram356_run0_eq (box30328_16_gram356_run32_eq)

def box30328_16_gram356 : Tree 12 := .close 39 0x763063b8607386536052653232a063b86583865063b853b780738753a37265b065a0b3a032a06370865053b78073875363a2a37253726052a6b065a0b3a032a0a0b5b0a56572a372b052a0517250
private theorem box30328_16_gram356_checked : box30328_16_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram355_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram356_run (by decide +kernel)

private def box30328_16_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram355_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram357_run0 : Option (Grid 12) := box30328_16_gram357_run0Rows.map Grid.ofRows
private theorem box30328_16_gram357_run0_eq : (box30328_16_gram355_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram357_run0 := by decide +kernel

private theorem box30328_16_gram357_run : box30328_16_gram355_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram357_run0 :=
  box30328_16_gram357_run0_eq

def box30328_16_gram357 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram357_checked : box30328_16_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram355_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram357_run (by decide +kernel)

def box30328_16_gram355 : Tree 12 := .split 27 0x86a08073a853875353b7b3a0a372605272b5a6726572b052a1b0b2a032a072b5a0b5a372b052b2a032a0a0b5a372b052a8b5b0a5ba75 0 5 (149210258988269) box30328_16_gram356 box30328_16_gram357
private theorem box30328_16_gram355_checked : box30328_16_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram353_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram355_run box30328_16_gram355_left_eq box30328_16_gram355_right_eq box30328_16_gram356_checked box30328_16_gram357_checked

def box30328_16_gram353 : Tree 12 := .split 0 0x0 5 7 (-185323202973695) box30328_16_gram354 box30328_16_gram355
private theorem box30328_16_gram353_checked : box30328_16_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram352_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram353_run box30328_16_gram353_left_eq box30328_16_gram353_right_eq box30328_16_gram354_checked box30328_16_gram355_checked

private def box30328_16_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram352_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram358_run0 : Option (Grid 12) := box30328_16_gram358_run0Rows.map Grid.ofRows
private theorem box30328_16_gram358_run0_eq : (box30328_16_gram352_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram358_run0 := by decide +kernel

private theorem box30328_16_gram358_run : box30328_16_gram352_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram358_run0 :=
  box30328_16_gram358_run0_eq

def box30328_16_gram358 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram358_checked : box30328_16_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram352_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram358_run (by decide +kernel)

def box30328_16_gram352 : Tree 12 := .split 3 0x637232707250 0 7 (137666693116435) box30328_16_gram353 box30328_16_gram358
private theorem box30328_16_gram352_checked : box30328_16_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram342_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram352_run box30328_16_gram352_left_eq box30328_16_gram352_right_eq box30328_16_gram353_checked box30328_16_gram358_checked

def box30328_16_gram342 : Tree 12 := .split 2 0xb2a5ba75 0 5 (137666693116435) box30328_16_gram343 box30328_16_gram352
theorem box30328_16_gram342_checked : box30328_16_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram341_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram342_run box30328_16_gram342_left_eq box30328_16_gram342_right_eq box30328_16_gram343_checked box30328_16_gram352_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
