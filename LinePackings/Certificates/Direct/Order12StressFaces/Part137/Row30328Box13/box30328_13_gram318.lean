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
private def box30328_13_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram317_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_13_gram318_run0 : Option (Grid 12) := box30328_13_gram318_run0Rows.map Grid.ofRows
private theorem box30328_13_gram318_run0_eq : (box30328_13_gram317_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_13_gram318_run0 := by decide +kernel

private theorem box30328_13_gram318_run : box30328_13_gram317_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_13_gram318_run0 :=
  box30328_13_gram318_run0_eq

private def box30328_13_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram318_run0 0 0 0 5 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram318_left : Option (Grid 12) := box30328_13_gram318_leftRows.map Grid.ofRows
private theorem box30328_13_gram318_left_eq : splitChild? row30328Orientation.signs box30328_13_gram318_run0 0 0 0 5 (136710626180799) false = box30328_13_gram318_left := by decide +kernel

private def box30328_13_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram318_run0 0 0 0 5 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram318_right : Option (Grid 12) := box30328_13_gram318_rightRows.map Grid.ofRows
private theorem box30328_13_gram318_right_eq : splitChild? row30328Orientation.signs box30328_13_gram318_run0 0 0 0 5 (136710626180799) true = box30328_13_gram318_right := by decide +kernel

private def box30328_13_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram318_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_13_gram319_run0 : Option (Grid 12) := box30328_13_gram319_run0Rows.map Grid.ofRows
private theorem box30328_13_gram319_run0_eq : (box30328_13_gram318_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_13_gram319_run0 := by decide +kernel

private theorem box30328_13_gram319_run : box30328_13_gram318_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_13_gram319_run0 :=
  box30328_13_gram319_run0_eq

private def box30328_13_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram319_run0 0 0 0 7 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram319_left : Option (Grid 12) := box30328_13_gram319_leftRows.map Grid.ofRows
private theorem box30328_13_gram319_left_eq : splitChild? row30328Orientation.signs box30328_13_gram319_run0 0 0 0 7 (136710626180799) false = box30328_13_gram319_left := by decide +kernel

private def box30328_13_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram319_run0 0 0 0 7 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram319_right : Option (Grid 12) := box30328_13_gram319_rightRows.map Grid.ofRows
private theorem box30328_13_gram319_right_eq : splitChild? row30328Orientation.signs box30328_13_gram319_run0 0 0 0 7 (136710626180799) true = box30328_13_gram319_right := by decide +kernel

private theorem box30328_13_gram320_run : box30328_13_gram319_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram319_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram319_left

private def box30328_13_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram319_left 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram320_left : Option (Grid 12) := box30328_13_gram320_leftRows.map Grid.ofRows
private theorem box30328_13_gram320_left_eq : splitChild? row30328Orientation.signs box30328_13_gram319_left 0 0 5 7 (-184436386170806) false = box30328_13_gram320_left := by decide +kernel

private def box30328_13_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram319_left 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram320_right : Option (Grid 12) := box30328_13_gram320_rightRows.map Grid.ofRows
private theorem box30328_13_gram320_right_eq : splitChild? row30328Orientation.signs box30328_13_gram319_left 0 0 5 7 (-184436386170806) true = box30328_13_gram320_right := by decide +kernel

private def box30328_13_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram320_left.bind (run row30328Orientation.signs 32 0x8520821080b6827680736073876387b063708730763063b882b680b6865365b063b853b7865065a2a6b0b370b073b052b3a0b2a06370b073b0526052a051b3a0b2a5b0a5ba756572a3726372a172a072327072507150))).map Grid.toRows)
private def box30328_13_gram321_run0 : Option (Grid 12) := box30328_13_gram321_run0Rows.map Grid.ofRows
private theorem box30328_13_gram321_run0_eq : (box30328_13_gram320_left.bind (run row30328Orientation.signs 32 0x8520821080b6827680736073876387b063708730763063b882b680b6865365b063b853b7865065a2a6b0b370b073b052b3a0b2a06370b073b0526052a051b3a0b2a5b0a5ba756572a3726372a172a072327072507150)) = box30328_13_gram321_run0 := by decide +kernel

private def box30328_13_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram321_run0.bind (run row30328Orientation.signs 11 0x8520821080b6827680736073876387b0637087307630))).map Grid.toRows)
private def box30328_13_gram321_run32 : Option (Grid 12) := box30328_13_gram321_run32Rows.map Grid.ofRows
private theorem box30328_13_gram321_run32_eq : (box30328_13_gram321_run0.bind (run row30328Orientation.signs 11 0x8520821080b6827680736073876387b0637087307630)) = box30328_13_gram321_run32 := by decide +kernel

private theorem box30328_13_gram321_run : box30328_13_gram320_left.bind (run row30328Orientation.signs 43 0x8520821080b6827680736073876387b063708730763063b882b680b6865365b063b853b7865065a2a6b0b370b073b052b3a0b2a06370b073b0526052a051b3a0b2a5b0a5ba756572a3726372a172a072327072507150) = box30328_13_gram321_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x8520821080b6827680736073876387b063708730763063b882b680b6865365b063b853b7865065a2a6b0b370b073b052b3a0b2a06370b073b0526052a051b3a0b2a5b0a5ba756572a3726372a172a072327072507150 box30328_13_gram321_run0_eq (box30328_13_gram321_run32_eq)

def box30328_13_gram321 : Tree 12 := .close 43 0x8520821080b6827680736073876387b063708730763063b882b680b6865365b063b853b7865065a2a6b0b370b073b052b3a0b2a06370b073b0526052a051b3a0b2a5b0a5ba756572a3726372a172a072327072507150
private theorem box30328_13_gram321_checked : box30328_13_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram320_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram321_run (by decide +kernel)

private def box30328_13_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram320_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75))).map Grid.toRows)
private def box30328_13_gram322_run0 : Option (Grid 12) := box30328_13_gram322_run0Rows.map Grid.ofRows
private theorem box30328_13_gram322_run0_eq : (box30328_13_gram320_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75)) = box30328_13_gram322_run0 := by decide +kernel

private theorem box30328_13_gram322_run : box30328_13_gram320_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75) = box30328_13_gram322_run0 :=
  box30328_13_gram322_run0_eq

private def box30328_13_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram322_run0 0 0 0 5 (125100074796425) false).map Grid.toRows)
private def box30328_13_gram322_left : Option (Grid 12) := box30328_13_gram322_leftRows.map Grid.ofRows
private theorem box30328_13_gram322_left_eq : splitChild? row30328Orientation.signs box30328_13_gram322_run0 0 0 0 5 (125100074796425) false = box30328_13_gram322_left := by decide +kernel

private def box30328_13_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram322_run0 0 0 0 5 (125100074796425) true).map Grid.toRows)
private def box30328_13_gram322_right : Option (Grid 12) := box30328_13_gram322_rightRows.map Grid.ofRows
private theorem box30328_13_gram322_right_eq : splitChild? row30328Orientation.signs box30328_13_gram322_run0 0 0 0 5 (125100074796425) true = box30328_13_gram322_right := by decide +kernel

private def box30328_13_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram322_left.bind (run row30328Orientation.signs 32 0xb286b265658386538253637265325320321063b88650315072b531a5807387536072a132b250531053b772b5b0736572a37263723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a0b250823072b5a0b571a5b073a372b052a051a1b0b3a032a0b250b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150))).map Grid.toRows)
private def box30328_13_gram323_run0 : Option (Grid 12) := box30328_13_gram323_run0Rows.map Grid.ofRows
private theorem box30328_13_gram323_run0_eq : (box30328_13_gram322_left.bind (run row30328Orientation.signs 32 0xb286b265658386538253637265325320321063b88650315072b531a5807387536072a132b250531053b772b5b0736572a37263723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a0b250823072b5a0b571a5b073a372b052a051a1b0b3a032a0b250b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150)) = box30328_13_gram323_run0 := by decide +kernel

private def box30328_13_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram323_run0.bind (run row30328Orientation.signs 32 0xb286b265658386538253637265325320321063b88650315072b531a5807387536072a132b250531053b772b5b0736572a37263723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a0b250823072b5a0b571a5b073))).map Grid.toRows)
private def box30328_13_gram323_run32 : Option (Grid 12) := box30328_13_gram323_run32Rows.map Grid.ofRows
private theorem box30328_13_gram323_run32_eq : (box30328_13_gram323_run0.bind (run row30328Orientation.signs 32 0xb286b265658386538253637265325320321063b88650315072b531a5807387536072a132b250531053b772b5b0736572a37263723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a0b250823072b5a0b571a5b073)) = box30328_13_gram323_run32 := by decide +kernel

private def box30328_13_gram323_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram323_run32.bind (run row30328Orientation.signs 14 0xb286b265658386538253637265325320321063b88650315072b531a5))).map Grid.toRows)
private def box30328_13_gram323_run64 : Option (Grid 12) := box30328_13_gram323_run64Rows.map Grid.ofRows
private theorem box30328_13_gram323_run64_eq : (box30328_13_gram323_run32.bind (run row30328Orientation.signs 14 0xb286b265658386538253637265325320321063b88650315072b531a5)) = box30328_13_gram323_run64 := by decide +kernel

private theorem box30328_13_gram323_run : box30328_13_gram322_left.bind (run row30328Orientation.signs 78 0xb286b265658386538253637265325320321063b88650315072b531a5807387536072a132b250531053b772b5b0736572a37263723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a0b250823072b5a0b571a5b073a372b052a051a1b0b3a032a0b250b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150) = box30328_13_gram323_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0xb286b265658386538253637265325320321063b88650315072b531a5807387536072a132b250531053b772b5b0736572a37263723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a0b250823072b5a0b571a5b073a372b052a051a1b0b3a032a0b250b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150 box30328_13_gram323_run0_eq (run_from_eq row30328Orientation.signs 32 14 0xb286b265658386538253637265325320321063b88650315072b531a5807387536072a132b250531053b772b5b0736572a37263723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a0b250823072b5a0b571a5b073 box30328_13_gram323_run32_eq (box30328_13_gram323_run64_eq))

def box30328_13_gram323 : Tree 12 := .close 78 0xb286b265658386538253637265325320321063b88650315072b531a5807387536072a132b250531053b772b5b0736572a37263723172b3a0b250321031b772b571a5b073a372a172a072a051a1b0b3a0b250823072b5a0b571a5b073a372b052a051a1b0b3a032a0b250b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150
private theorem box30328_13_gram323_checked : box30328_13_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram322_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram323_run (by decide +kernel)

private def box30328_13_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram322_right.bind (run row30328Orientation.signs 32 0x63b88653605265b065a06370531063b8658363726052a6b08650321063b865833172605286505310321063b865838073875331726052865063b8658386505310321063b880738753637231726052865053103210807387536572317260525310321072b56572317232a0b25053b772b5a0b571a5b073a372b052a051a1b0b3a072a032a0b250b073b052a051a1b0b3a0b210a0b5b073a372b052b3a0b2a032a03120a0b5b0a5a372b052327072502150))).map Grid.toRows)
private def box30328_13_gram324_run0 : Option (Grid 12) := box30328_13_gram324_run0Rows.map Grid.ofRows
private theorem box30328_13_gram324_run0_eq : (box30328_13_gram322_right.bind (run row30328Orientation.signs 32 0x63b88653605265b065a06370531063b8658363726052a6b08650321063b865833172605286505310321063b865838073875331726052865063b8658386505310321063b880738753637231726052865053103210807387536572317260525310321072b56572317232a0b25053b772b5a0b571a5b073a372b052a051a1b0b3a072a032a0b250b073b052a051a1b0b3a0b210a0b5b073a372b052b3a0b2a032a03120a0b5b0a5a372b052327072502150)) = box30328_13_gram324_run0 := by decide +kernel

private def box30328_13_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram324_run0.bind (run row30328Orientation.signs 32 0x63b88653605265b065a06370531063b8658363726052a6b08650321063b865833172605286505310321063b865838073875331726052865063b8658386505310321063b880738753637231726052865053103210807387536572317260525310321072b56572317232a0b25053b772b5))).map Grid.toRows)
private def box30328_13_gram324_run32 : Option (Grid 12) := box30328_13_gram324_run32Rows.map Grid.ofRows
private theorem box30328_13_gram324_run32_eq : (box30328_13_gram324_run0.bind (run row30328Orientation.signs 32 0x63b88653605265b065a06370531063b8658363726052a6b08650321063b865833172605286505310321063b865838073875331726052865063b8658386505310321063b880738753637231726052865053103210807387536572317260525310321072b56572317232a0b25053b772b5)) = box30328_13_gram324_run32 := by decide +kernel

private def box30328_13_gram324_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram324_run32.bind (run row30328Orientation.signs 24 0x63b88653605265b065a06370531063b8658363726052a6b08650321063b865833172605286505310321063b865838073))).map Grid.toRows)
private def box30328_13_gram324_run64 : Option (Grid 12) := box30328_13_gram324_run64Rows.map Grid.ofRows
private theorem box30328_13_gram324_run64_eq : (box30328_13_gram324_run32.bind (run row30328Orientation.signs 24 0x63b88653605265b065a06370531063b8658363726052a6b08650321063b865833172605286505310321063b865838073)) = box30328_13_gram324_run64 := by decide +kernel

private theorem box30328_13_gram324_run : box30328_13_gram322_right.bind (run row30328Orientation.signs 88 0x63b88653605265b065a06370531063b8658363726052a6b08650321063b865833172605286505310321063b865838073875331726052865063b8658386505310321063b880738753637231726052865053103210807387536572317260525310321072b56572317232a0b25053b772b5a0b571a5b073a372b052a051a1b0b3a072a032a0b250b073b052a051a1b0b3a0b210a0b5b073a372b052b3a0b2a032a03120a0b5b0a5a372b052327072502150) = box30328_13_gram324_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x63b88653605265b065a06370531063b8658363726052a6b08650321063b865833172605286505310321063b865838073875331726052865063b8658386505310321063b880738753637231726052865053103210807387536572317260525310321072b56572317232a0b25053b772b5a0b571a5b073a372b052a051a1b0b3a072a032a0b250b073b052a051a1b0b3a0b210a0b5b073a372b052b3a0b2a032a03120a0b5b0a5a372b052327072502150 box30328_13_gram324_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x63b88653605265b065a06370531063b8658363726052a6b08650321063b865833172605286505310321063b865838073875331726052865063b8658386505310321063b880738753637231726052865053103210807387536572317260525310321072b56572317232a0b25053b772b5 box30328_13_gram324_run32_eq (box30328_13_gram324_run64_eq))

private def box30328_13_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram324_run64 0 0 0 7 (125100074796425) false).map Grid.toRows)
private def box30328_13_gram324_left : Option (Grid 12) := box30328_13_gram324_leftRows.map Grid.ofRows
private theorem box30328_13_gram324_left_eq : splitChild? row30328Orientation.signs box30328_13_gram324_run64 0 0 0 7 (125100074796425) false = box30328_13_gram324_left := by decide +kernel

private def box30328_13_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram324_run64 0 0 0 7 (125100074796425) true).map Grid.toRows)
private def box30328_13_gram324_right : Option (Grid 12) := box30328_13_gram324_rightRows.map Grid.ofRows
private theorem box30328_13_gram324_right_eq : splitChild? row30328Orientation.signs box30328_13_gram324_run64 0 0 0 7 (125100074796425) true = box30328_13_gram324_right := by decide +kernel

private def box30328_13_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram324_left.bind (run row30328Orientation.signs 1 0x7630))).map Grid.toRows)
private def box30328_13_gram325_run0 : Option (Grid 12) := box30328_13_gram325_run0Rows.map Grid.ofRows
private theorem box30328_13_gram325_run0_eq : (box30328_13_gram324_left.bind (run row30328Orientation.signs 1 0x7630)) = box30328_13_gram325_run0 := by decide +kernel

private theorem box30328_13_gram325_run : box30328_13_gram324_left.bind (run row30328Orientation.signs 1 0x7630) = box30328_13_gram325_run0 :=
  box30328_13_gram325_run0_eq

def box30328_13_gram325 : Tree 12 := .close 1 0x7630
private theorem box30328_13_gram325_checked : box30328_13_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram324_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram325_run (by decide +kernel)

private def box30328_13_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram324_right.bind (run row30328Orientation.signs 1 0x7630))).map Grid.toRows)
private def box30328_13_gram326_run0 : Option (Grid 12) := box30328_13_gram326_run0Rows.map Grid.ofRows
private theorem box30328_13_gram326_run0_eq : (box30328_13_gram324_right.bind (run row30328Orientation.signs 1 0x7630)) = box30328_13_gram326_run0 := by decide +kernel

private theorem box30328_13_gram326_run : box30328_13_gram324_right.bind (run row30328Orientation.signs 1 0x7630) = box30328_13_gram326_run0 :=
  box30328_13_gram326_run0_eq

def box30328_13_gram326 : Tree 12 := .close 1 0x7630
private theorem box30328_13_gram326_checked : box30328_13_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram324_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram326_run (by decide +kernel)

def box30328_13_gram324 : Tree 12 := .split 88 0x63b88653605265b065a06370531063b8658363726052a6b08650321063b865833172605286505310321063b865838073875331726052865063b8658386505310321063b880738753637231726052865053103210807387536572317260525310321072b56572317232a0b25053b772b5a0b571a5b073a372b052a051a1b0b3a072a032a0b250b073b052a051a1b0b3a0b210a0b5b073a372b052b3a0b2a032a03120a0b5b0a5a372b052327072502150 0 7 (125100074796425) box30328_13_gram325 box30328_13_gram326
private theorem box30328_13_gram324_checked : box30328_13_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram322_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram324_run box30328_13_gram324_left_eq box30328_13_gram324_right_eq box30328_13_gram325_checked box30328_13_gram326_checked

def box30328_13_gram322 : Tree 12 := .split 3 0xb2a5b0a5ba75 0 5 (125100074796425) box30328_13_gram323 box30328_13_gram324
private theorem box30328_13_gram322_checked : box30328_13_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram320_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram322_run box30328_13_gram322_left_eq box30328_13_gram322_right_eq box30328_13_gram323_checked box30328_13_gram324_checked

def box30328_13_gram320 : Tree 12 := .split 0 0x0 5 7 (-184436386170806) box30328_13_gram321 box30328_13_gram322
private theorem box30328_13_gram320_checked : box30328_13_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram319_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram320_run box30328_13_gram320_left_eq box30328_13_gram320_right_eq box30328_13_gram321_checked box30328_13_gram322_checked

private def box30328_13_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram319_right.bind (run row30328Orientation.signs 23 0x607363b8b3a0865080b6b0736372b0526052b3a0b2a08650b2a7b0a5a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_13_gram327_run0 : Option (Grid 12) := box30328_13_gram327_run0Rows.map Grid.ofRows
private theorem box30328_13_gram327_run0_eq : (box30328_13_gram319_right.bind (run row30328Orientation.signs 23 0x607363b8b3a0865080b6b0736372b0526052b3a0b2a08650b2a7b0a5a07380736572a372a0726072327072507230)) = box30328_13_gram327_run0 := by decide +kernel

private theorem box30328_13_gram327_run : box30328_13_gram319_right.bind (run row30328Orientation.signs 23 0x607363b8b3a0865080b6b0736372b0526052b3a0b2a08650b2a7b0a5a07380736572a372a0726072327072507230) = box30328_13_gram327_run0 :=
  box30328_13_gram327_run0_eq

def box30328_13_gram327 : Tree 12 := .close 23 0x607363b8b3a0865080b6b0736372b0526052b3a0b2a08650b2a7b0a5a07380736572a372a0726072327072507230
private theorem box30328_13_gram327_checked : box30328_13_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram319_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram327_run (by decide +kernel)

def box30328_13_gram319 : Tree 12 := .split 2 0xb0522150 0 7 (136710626180799) box30328_13_gram320 box30328_13_gram327
private theorem box30328_13_gram319_checked : box30328_13_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram318_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram319_run box30328_13_gram319_left_eq box30328_13_gram319_right_eq box30328_13_gram320_checked box30328_13_gram327_checked

private def box30328_13_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram318_right.bind (run row30328Orientation.signs 2 0x32707250))).map Grid.toRows)
private def box30328_13_gram328_run0 : Option (Grid 12) := box30328_13_gram328_run0Rows.map Grid.ofRows
private theorem box30328_13_gram328_run0_eq : (box30328_13_gram318_right.bind (run row30328Orientation.signs 2 0x32707250)) = box30328_13_gram328_run0 := by decide +kernel

private theorem box30328_13_gram328_run : box30328_13_gram318_right.bind (run row30328Orientation.signs 2 0x32707250) = box30328_13_gram328_run0 :=
  box30328_13_gram328_run0_eq

private def box30328_13_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram328_run0 0 0 0 7 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram328_left : Option (Grid 12) := box30328_13_gram328_leftRows.map Grid.ofRows
private theorem box30328_13_gram328_left_eq : splitChild? row30328Orientation.signs box30328_13_gram328_run0 0 0 0 7 (136710626180799) false = box30328_13_gram328_left := by decide +kernel

private def box30328_13_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram328_run0 0 0 0 7 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram328_right : Option (Grid 12) := box30328_13_gram328_rightRows.map Grid.ofRows
private theorem box30328_13_gram328_right_eq : splitChild? row30328Orientation.signs box30328_13_gram328_run0 0 0 0 7 (136710626180799) true = box30328_13_gram328_right := by decide +kernel

private def box30328_13_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram328_left.bind (run row30328Orientation.signs 10 0xa37232a0a37232a0a37232a0a0b5a372b0527250))).map Grid.toRows)
private def box30328_13_gram329_run0 : Option (Grid 12) := box30328_13_gram329_run0Rows.map Grid.ofRows
private theorem box30328_13_gram329_run0_eq : (box30328_13_gram328_left.bind (run row30328Orientation.signs 10 0xa37232a0a37232a0a37232a0a0b5a372b0527250)) = box30328_13_gram329_run0 := by decide +kernel

private theorem box30328_13_gram329_run : box30328_13_gram328_left.bind (run row30328Orientation.signs 10 0xa37232a0a37232a0a37232a0a0b5a372b0527250) = box30328_13_gram329_run0 :=
  box30328_13_gram329_run0_eq

private def box30328_13_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram329_run0 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram329_left : Option (Grid 12) := box30328_13_gram329_leftRows.map Grid.ofRows
private theorem box30328_13_gram329_left_eq : splitChild? row30328Orientation.signs box30328_13_gram329_run0 0 0 5 7 (-184436386170806) false = box30328_13_gram329_left := by decide +kernel

private def box30328_13_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram329_run0 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram329_right : Option (Grid 12) := box30328_13_gram329_rightRows.map Grid.ofRows
private theorem box30328_13_gram329_right_eq : splitChild? row30328Orientation.signs box30328_13_gram329_run0 0 0 5 7 (-184436386170806) true = box30328_13_gram329_right := by decide +kernel

private def box30328_13_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram329_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram330_run0 : Option (Grid 12) := box30328_13_gram330_run0Rows.map Grid.ofRows
private theorem box30328_13_gram330_run0_eq : (box30328_13_gram329_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram330_run0 := by decide +kernel

private theorem box30328_13_gram330_run : box30328_13_gram329_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram330_run0 :=
  box30328_13_gram330_run0_eq

def box30328_13_gram330 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram330_checked : box30328_13_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram329_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram330_run (by decide +kernel)

private def box30328_13_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram329_right.bind (run row30328Orientation.signs 32 0x53b76052a6b0b3a0a6726572a372605272b5a0b571a56572b052a1b0b2a032a072b5a0b5b073a372b052b3a0b2a032a0a0b5a372b052b2a032a0a8b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_13_gram331_run0 : Option (Grid 12) := box30328_13_gram331_run0Rows.map Grid.ofRows
private theorem box30328_13_gram331_run0_eq : (box30328_13_gram329_right.bind (run row30328Orientation.signs 32 0x53b76052a6b0b3a0a6726572a372605272b5a0b571a56572b052a1b0b2a032a072b5a0b5b073a372b052b3a0b2a032a0a0b5a372b052b2a032a0a8b5a0b5b0a5ba75)) = box30328_13_gram331_run0 := by decide +kernel

private def box30328_13_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram331_run0.bind (run row30328Orientation.signs 1 0x53b7))).map Grid.toRows)
private def box30328_13_gram331_run32 : Option (Grid 12) := box30328_13_gram331_run32Rows.map Grid.ofRows
private theorem box30328_13_gram331_run32_eq : (box30328_13_gram331_run0.bind (run row30328Orientation.signs 1 0x53b7)) = box30328_13_gram331_run32 := by decide +kernel

private theorem box30328_13_gram331_run : box30328_13_gram329_right.bind (run row30328Orientation.signs 33 0x53b76052a6b0b3a0a6726572a372605272b5a0b571a56572b052a1b0b2a032a072b5a0b5b073a372b052b3a0b2a032a0a0b5a372b052b2a032a0a8b5a0b5b0a5ba75) = box30328_13_gram331_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x53b76052a6b0b3a0a6726572a372605272b5a0b571a56572b052a1b0b2a032a072b5a0b5b073a372b052b3a0b2a032a0a0b5a372b052b2a032a0a8b5a0b5b0a5ba75 box30328_13_gram331_run0_eq (box30328_13_gram331_run32_eq)

private def box30328_13_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram331_run32 0 0 0 5 (148321177565173) false).map Grid.toRows)
private def box30328_13_gram331_left : Option (Grid 12) := box30328_13_gram331_leftRows.map Grid.ofRows
private theorem box30328_13_gram331_left_eq : splitChild? row30328Orientation.signs box30328_13_gram331_run32 0 0 0 5 (148321177565173) false = box30328_13_gram331_left := by decide +kernel

private def box30328_13_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram331_run32 0 0 0 5 (148321177565173) true).map Grid.toRows)
private def box30328_13_gram331_right : Option (Grid 12) := box30328_13_gram331_rightRows.map Grid.ofRows
private theorem box30328_13_gram331_right_eq : splitChild? row30328Orientation.signs box30328_13_gram331_run32 0 0 0 5 (148321177565173) true = box30328_13_gram331_right := by decide +kernel

private def box30328_13_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram331_left.bind (run row30328Orientation.signs 32 0x7063605263b865838652865082b680b665838073875382536372605232a086508230531063b8807387536572a372317265a032a08650531072b580738753a37253723172a6b086a065a0b2a032a03120a0b58073a8538753b052a0512150))).map Grid.toRows)
private def box30328_13_gram332_run0 : Option (Grid 12) := box30328_13_gram332_run0Rows.map Grid.ofRows
private theorem box30328_13_gram332_run0_eq : (box30328_13_gram331_left.bind (run row30328Orientation.signs 32 0x7063605263b865838652865082b680b665838073875382536372605232a086508230531063b8807387536572a372317265a032a08650531072b580738753a37253723172a6b086a065a0b2a032a03120a0b58073a8538753b052a0512150)) = box30328_13_gram332_run0 := by decide +kernel

private def box30328_13_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram332_run0.bind (run row30328Orientation.signs 15 0x7063605263b865838652865082b680b665838073875382536372605232a0))).map Grid.toRows)
private def box30328_13_gram332_run32 : Option (Grid 12) := box30328_13_gram332_run32Rows.map Grid.ofRows
private theorem box30328_13_gram332_run32_eq : (box30328_13_gram332_run0.bind (run row30328Orientation.signs 15 0x7063605263b865838652865082b680b665838073875382536372605232a0)) = box30328_13_gram332_run32 := by decide +kernel

private theorem box30328_13_gram332_run : box30328_13_gram331_left.bind (run row30328Orientation.signs 47 0x7063605263b865838652865082b680b665838073875382536372605232a086508230531063b8807387536572a372317265a032a08650531072b580738753a37253723172a6b086a065a0b2a032a03120a0b58073a8538753b052a0512150) = box30328_13_gram332_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x7063605263b865838652865082b680b665838073875382536372605232a086508230531063b8807387536572a372317265a032a08650531072b580738753a37253723172a6b086a065a0b2a032a03120a0b58073a8538753b052a0512150 box30328_13_gram332_run0_eq (box30328_13_gram332_run32_eq)

def box30328_13_gram332 : Tree 12 := .close 47 0x7063605263b865838652865082b680b665838073875382536372605232a086508230531063b8807387536572a372317265a032a08650531072b580738753a37253723172a6b086a065a0b2a032a03120a0b58073a8538753b052a0512150
private theorem box30328_13_gram332_checked : box30328_13_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram331_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram332_run (by decide +kernel)

private def box30328_13_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram331_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram333_run0 : Option (Grid 12) := box30328_13_gram333_run0Rows.map Grid.ofRows
private theorem box30328_13_gram333_run0_eq : (box30328_13_gram331_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram333_run0 := by decide +kernel

private theorem box30328_13_gram333_run : box30328_13_gram331_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram333_run0 :=
  box30328_13_gram333_run0_eq

def box30328_13_gram333 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram333_checked : box30328_13_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram331_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram333_run (by decide +kernel)

def box30328_13_gram331 : Tree 12 := .split 33 0x53b76052a6b0b3a0a6726572a372605272b5a0b571a56572b052a1b0b2a032a072b5a0b5b073a372b052b3a0b2a032a0a0b5a372b052b2a032a0a8b5a0b5b0a5ba75 0 5 (148321177565173) box30328_13_gram332 box30328_13_gram333
private theorem box30328_13_gram331_checked : box30328_13_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram329_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram331_run box30328_13_gram331_left_eq box30328_13_gram331_right_eq box30328_13_gram332_checked box30328_13_gram333_checked

def box30328_13_gram329 : Tree 12 := .split 10 0xa37232a0a37232a0a37232a0a0b5a372b0527250 5 7 (-184436386170806) box30328_13_gram330 box30328_13_gram331
private theorem box30328_13_gram329_checked : box30328_13_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram328_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram329_run box30328_13_gram329_left_eq box30328_13_gram329_right_eq box30328_13_gram330_checked box30328_13_gram331_checked

private def box30328_13_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram328_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram334_run0 : Option (Grid 12) := box30328_13_gram334_run0Rows.map Grid.ofRows
private theorem box30328_13_gram334_run0_eq : (box30328_13_gram328_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram334_run0 := by decide +kernel

private theorem box30328_13_gram334_run : box30328_13_gram328_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram334_run0 :=
  box30328_13_gram334_run0_eq

def box30328_13_gram334 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram334_checked : box30328_13_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram328_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram334_run (by decide +kernel)

def box30328_13_gram328 : Tree 12 := .split 2 0x32707250 0 7 (136710626180799) box30328_13_gram329 box30328_13_gram334
private theorem box30328_13_gram328_checked : box30328_13_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram318_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram328_run box30328_13_gram328_left_eq box30328_13_gram328_right_eq box30328_13_gram329_checked box30328_13_gram334_checked

def box30328_13_gram318 : Tree 12 := .split 2 0xb2a5ba75 0 5 (136710626180799) box30328_13_gram319 box30328_13_gram328
theorem box30328_13_gram318_checked : box30328_13_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram317_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram318_run box30328_13_gram318_left_eq box30328_13_gram318_right_eq box30328_13_gram319_checked box30328_13_gram328_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
