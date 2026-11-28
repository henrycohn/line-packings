module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_14_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram329_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_14_gram330_run0 : Option (Grid 12) := box30328_14_gram330_run0Rows.map Grid.ofRows
private theorem box30328_14_gram330_run0_eq : (box30328_14_gram329_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_14_gram330_run0 := by decide +kernel

private theorem box30328_14_gram330_run : box30328_14_gram329_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_14_gram330_run0 :=
  box30328_14_gram330_run0_eq

private def box30328_14_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram330_run0 0 0 0 5 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram330_left : Option (Grid 12) := box30328_14_gram330_leftRows.map Grid.ofRows
private theorem box30328_14_gram330_left_eq : splitChild? row30328Orientation.signs box30328_14_gram330_run0 0 0 0 5 (137029133327610) false = box30328_14_gram330_left := by decide +kernel

private def box30328_14_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram330_run0 0 0 0 5 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram330_right : Option (Grid 12) := box30328_14_gram330_rightRows.map Grid.ofRows
private theorem box30328_14_gram330_right_eq : splitChild? row30328Orientation.signs box30328_14_gram330_run0 0 0 0 5 (137029133327610) true = box30328_14_gram330_right := by decide +kernel

private def box30328_14_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram330_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_14_gram331_run0 : Option (Grid 12) := box30328_14_gram331_run0Rows.map Grid.ofRows
private theorem box30328_14_gram331_run0_eq : (box30328_14_gram330_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_14_gram331_run0 := by decide +kernel

private theorem box30328_14_gram331_run : box30328_14_gram330_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_14_gram331_run0 :=
  box30328_14_gram331_run0_eq

private def box30328_14_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram331_run0 0 0 0 7 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram331_left : Option (Grid 12) := box30328_14_gram331_leftRows.map Grid.ofRows
private theorem box30328_14_gram331_left_eq : splitChild? row30328Orientation.signs box30328_14_gram331_run0 0 0 0 7 (137029133327610) false = box30328_14_gram331_left := by decide +kernel

private def box30328_14_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram331_run0 0 0 0 7 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram331_right : Option (Grid 12) := box30328_14_gram331_rightRows.map Grid.ofRows
private theorem box30328_14_gram331_right_eq : splitChild? row30328Orientation.signs box30328_14_gram331_run0 0 0 0 7 (137029133327610) true = box30328_14_gram331_right := by decide +kernel

private theorem box30328_14_gram332_run : box30328_14_gram331_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram331_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram331_left

private def box30328_14_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram331_left 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram332_left : Option (Grid 12) := box30328_14_gram332_leftRows.map Grid.ofRows
private theorem box30328_14_gram332_left_eq : splitChild? row30328Orientation.signs box30328_14_gram331_left 0 0 5 7 (-184730199710416) false = box30328_14_gram332_left := by decide +kernel

private def box30328_14_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram331_left 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram332_right : Option (Grid 12) := box30328_14_gram332_rightRows.map Grid.ofRows
private theorem box30328_14_gram332_right_eq : splitChild? row30328Orientation.signs box30328_14_gram331_left 0 0 5 7 (-184730199710416) true = box30328_14_gram332_right := by decide +kernel

private def box30328_14_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram332_left.bind (run row30328Orientation.signs 32 0x8520821080b68276b0738073607387637063865387b08730763063b882b680b6865363b853b765b0b3a0865065a2a372a6b0b073b052a051b3a0b2a032a06370b073b0526052b3a7b2a5ba756572a3726372a172a0727152327072507150))).map Grid.toRows)
private def box30328_14_gram333_run0 : Option (Grid 12) := box30328_14_gram333_run0Rows.map Grid.ofRows
private theorem box30328_14_gram333_run0_eq : (box30328_14_gram332_left.bind (run row30328Orientation.signs 32 0x8520821080b68276b0738073607387637063865387b08730763063b882b680b6865363b853b765b0b3a0865065a2a372a6b0b073b052a051b3a0b2a032a06370b073b0526052b3a7b2a5ba756572a3726372a172a0727152327072507150)) = box30328_14_gram333_run0 := by decide +kernel

private def box30328_14_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram333_run0.bind (run row30328Orientation.signs 15 0x8520821080b68276b0738073607387637063865387b08730763063b882b6))).map Grid.toRows)
private def box30328_14_gram333_run32 : Option (Grid 12) := box30328_14_gram333_run32Rows.map Grid.ofRows
private theorem box30328_14_gram333_run32_eq : (box30328_14_gram333_run0.bind (run row30328Orientation.signs 15 0x8520821080b68276b0738073607387637063865387b08730763063b882b6)) = box30328_14_gram333_run32 := by decide +kernel

private theorem box30328_14_gram333_run : box30328_14_gram332_left.bind (run row30328Orientation.signs 47 0x8520821080b68276b0738073607387637063865387b08730763063b882b680b6865363b853b765b0b3a0865065a2a372a6b0b073b052a051b3a0b2a032a06370b073b0526052b3a7b2a5ba756572a3726372a172a0727152327072507150) = box30328_14_gram333_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x8520821080b68276b0738073607387637063865387b08730763063b882b680b6865363b853b765b0b3a0865065a2a372a6b0b073b052a051b3a0b2a032a06370b073b0526052b3a7b2a5ba756572a3726372a172a0727152327072507150 box30328_14_gram333_run0_eq (box30328_14_gram333_run32_eq)

def box30328_14_gram333 : Tree 12 := .close 47 0x8520821080b68276b0738073607387637063865387b08730763063b882b680b6865363b853b765b0b3a0865065a2a372a6b0b073b052a051b3a0b2a032a06370b073b0526052b3a7b2a5ba756572a3726372a172a0727152327072507150
private theorem box30328_14_gram333_checked : box30328_14_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram332_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram333_run (by decide +kernel)

private def box30328_14_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram332_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75))).map Grid.toRows)
private def box30328_14_gram334_run0 : Option (Grid 12) := box30328_14_gram334_run0Rows.map Grid.ofRows
private theorem box30328_14_gram334_run0_eq : (box30328_14_gram332_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75)) = box30328_14_gram334_run0 := by decide +kernel

private theorem box30328_14_gram334_run : box30328_14_gram332_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75) = box30328_14_gram334_run0 :=
  box30328_14_gram334_run0_eq

private def box30328_14_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram334_run0 0 0 0 5 (125440880142127) false).map Grid.toRows)
private def box30328_14_gram334_left : Option (Grid 12) := box30328_14_gram334_leftRows.map Grid.ofRows
private theorem box30328_14_gram334_left_eq : splitChild? row30328Orientation.signs box30328_14_gram334_run0 0 0 0 5 (125440880142127) false = box30328_14_gram334_left := by decide +kernel

private def box30328_14_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram334_run0 0 0 0 5 (125440880142127) true).map Grid.toRows)
private def box30328_14_gram334_right : Option (Grid 12) := box30328_14_gram334_rightRows.map Grid.ofRows
private theorem box30328_14_gram334_right_eq : splitChild? row30328Orientation.signs box30328_14_gram334_run0 0 0 0 5 (125440880142127) true = box30328_14_gram334_right := by decide +kernel

private def box30328_14_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram334_left.bind (run row30328Orientation.signs 32 0x653263b865838653637286505320321063b88053607286503150531072b531a5807387536572a372a172b2505310321053b731b772b571a5b073a1b0b3a0b250b073a372a0726072a051a1b0b3a0327072b5a0b5b073a372b052a051a1b0b3a03270b250b21072b5b073a372b052b3a0b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150))).map Grid.toRows)
private def box30328_14_gram335_run0 : Option (Grid 12) := box30328_14_gram335_run0Rows.map Grid.ofRows
private theorem box30328_14_gram335_run0_eq : (box30328_14_gram334_left.bind (run row30328Orientation.signs 32 0x653263b865838653637286505320321063b88053607286503150531072b531a5807387536572a372a172b2505310321053b731b772b571a5b073a1b0b3a0b250b073a372a0726072a051a1b0b3a0327072b5a0b5b073a372b052a051a1b0b3a03270b250b21072b5b073a372b052b3a0b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150)) = box30328_14_gram335_run0 := by decide +kernel

private def box30328_14_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram335_run0.bind (run row30328Orientation.signs 32 0x653263b865838653637286505320321063b88053607286503150531072b531a5807387536572a372a172b2505310321053b731b772b571a5b073a1b0b3a0b250b073a372a0726072a051a1b0b3a0327072b5))).map Grid.toRows)
private def box30328_14_gram335_run32 : Option (Grid 12) := box30328_14_gram335_run32Rows.map Grid.ofRows
private theorem box30328_14_gram335_run32_eq : (box30328_14_gram335_run0.bind (run row30328Orientation.signs 32 0x653263b865838653637286505320321063b88053607286503150531072b531a5807387536572a372a172b2505310321053b731b772b571a5b073a1b0b3a0b250b073a372a0726072a051a1b0b3a0327072b5)) = box30328_14_gram335_run32 := by decide +kernel

private def box30328_14_gram335_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram335_run32.bind (run row30328Orientation.signs 9 0x653263b865838653637286505320321063b8))).map Grid.toRows)
private def box30328_14_gram335_run64 : Option (Grid 12) := box30328_14_gram335_run64Rows.map Grid.ofRows
private theorem box30328_14_gram335_run64_eq : (box30328_14_gram335_run32.bind (run row30328Orientation.signs 9 0x653263b865838653637286505320321063b8)) = box30328_14_gram335_run64 := by decide +kernel

private theorem box30328_14_gram335_run : box30328_14_gram334_left.bind (run row30328Orientation.signs 73 0x653263b865838653637286505320321063b88053607286503150531072b531a5807387536572a372a172b2505310321053b731b772b571a5b073a1b0b3a0b250b073a372a0726072a051a1b0b3a0327072b5a0b5b073a372b052a051a1b0b3a03270b250b21072b5b073a372b052b3a0b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150) = box30328_14_gram335_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x653263b865838653637286505320321063b88053607286503150531072b531a5807387536572a372a172b2505310321053b731b772b571a5b073a1b0b3a0b250b073a372a0726072a051a1b0b3a0327072b5a0b5b073a372b052a051a1b0b3a03270b250b21072b5b073a372b052b3a0b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150 box30328_14_gram335_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x653263b865838653637286505320321063b88053607286503150531072b531a5807387536572a372a172b2505310321053b731b772b571a5b073a1b0b3a0b250b073a372a0726072a051a1b0b3a0327072b5 box30328_14_gram335_run32_eq (box30328_14_gram335_run64_eq))

def box30328_14_gram335 : Tree 12 := .close 73 0x653263b865838653637286505320321063b88053607286503150531072b531a5807387536572a372a172b2505310321053b731b772b571a5b073a1b0b3a0b250b073a372a0726072a051a1b0b3a0327072b5a0b5b073a372b052a051a1b0b3a03270b250b21072b5b073a372b052b3a0b21072b5a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150
private theorem box30328_14_gram335_checked : box30328_14_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram334_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram335_run (by decide +kernel)

private def box30328_14_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram334_right.bind (run row30328Orientation.signs 32 0x807387538230531031726052321065723172321072b5317232a0b25053b772b5a0b571a5b073b052a051a1b0b3a0b250b210a0b5b073a372b052a051a1b0b3a032a0b210b073a372b3a032a03120a0b5a372b052327072502150))).map Grid.toRows)
private def box30328_14_gram336_run0 : Option (Grid 12) := box30328_14_gram336_run0Rows.map Grid.ofRows
private theorem box30328_14_gram336_run0_eq : (box30328_14_gram334_right.bind (run row30328Orientation.signs 32 0x807387538230531031726052321065723172321072b5317232a0b25053b772b5a0b571a5b073b052a051a1b0b3a0b250b210a0b5b073a372b052a051a1b0b3a032a0b210b073a372b3a032a03120a0b5a372b052327072502150)) = box30328_14_gram336_run0 := by decide +kernel

private def box30328_14_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram336_run0.bind (run row30328Orientation.signs 13 0x807387538230531031726052321065723172321072b5317232a0))).map Grid.toRows)
private def box30328_14_gram336_run32 : Option (Grid 12) := box30328_14_gram336_run32Rows.map Grid.ofRows
private theorem box30328_14_gram336_run32_eq : (box30328_14_gram336_run0.bind (run row30328Orientation.signs 13 0x807387538230531031726052321065723172321072b5317232a0)) = box30328_14_gram336_run32 := by decide +kernel

private theorem box30328_14_gram336_run : box30328_14_gram334_right.bind (run row30328Orientation.signs 45 0x807387538230531031726052321065723172321072b5317232a0b25053b772b5a0b571a5b073b052a051a1b0b3a0b250b210a0b5b073a372b052a051a1b0b3a032a0b210b073a372b3a032a03120a0b5a372b052327072502150) = box30328_14_gram336_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x807387538230531031726052321065723172321072b5317232a0b25053b772b5a0b571a5b073b052a051a1b0b3a0b250b210a0b5b073a372b052a051a1b0b3a032a0b210b073a372b3a032a03120a0b5a372b052327072502150 box30328_14_gram336_run0_eq (box30328_14_gram336_run32_eq)

private def box30328_14_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram336_run32 0 0 0 7 (125440880142127) false).map Grid.toRows)
private def box30328_14_gram336_left : Option (Grid 12) := box30328_14_gram336_leftRows.map Grid.ofRows
private theorem box30328_14_gram336_left_eq : splitChild? row30328Orientation.signs box30328_14_gram336_run32 0 0 0 7 (125440880142127) false = box30328_14_gram336_left := by decide +kernel

private def box30328_14_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram336_run32 0 0 0 7 (125440880142127) true).map Grid.toRows)
private def box30328_14_gram336_right : Option (Grid 12) := box30328_14_gram336_rightRows.map Grid.ofRows
private theorem box30328_14_gram336_right_eq : splitChild? row30328Orientation.signs box30328_14_gram336_run32 0 0 0 7 (125440880142127) true = box30328_14_gram336_right := by decide +kernel

private def box30328_14_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram336_left.bind (run row30328Orientation.signs 32 0x6085658380738653637287628652605265b065a072a063b882b6658386738753a2538253a3726372a0726072a6b072a05310321063b8b073a07272a0317086507130))).map Grid.toRows)
private def box30328_14_gram337_run0 : Option (Grid 12) := box30328_14_gram337_run0Rows.map Grid.ofRows
private theorem box30328_14_gram337_run0_eq : (box30328_14_gram336_left.bind (run row30328Orientation.signs 32 0x6085658380738653637287628652605265b065a072a063b882b6658386738753a2538253a3726372a0726072a6b072a05310321063b8b073a07272a0317086507130)) = box30328_14_gram337_run0 := by decide +kernel

private def box30328_14_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram337_run0.bind (run row30328Orientation.signs 1 0x6085))).map Grid.toRows)
private def box30328_14_gram337_run32 : Option (Grid 12) := box30328_14_gram337_run32Rows.map Grid.ofRows
private theorem box30328_14_gram337_run32_eq : (box30328_14_gram337_run0.bind (run row30328Orientation.signs 1 0x6085)) = box30328_14_gram337_run32 := by decide +kernel

private theorem box30328_14_gram337_run : box30328_14_gram336_left.bind (run row30328Orientation.signs 33 0x6085658380738653637287628652605265b065a072a063b882b6658386738753a2538253a3726372a0726072a6b072a05310321063b8b073a07272a0317086507130) = box30328_14_gram337_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x6085658380738653637287628652605265b065a072a063b882b6658386738753a2538253a3726372a0726072a6b072a05310321063b8b073a07272a0317086507130 box30328_14_gram337_run0_eq (box30328_14_gram337_run32_eq)

def box30328_14_gram337 : Tree 12 := .close 33 0x6085658380738653637287628652605265b065a072a063b882b6658386738753a2538253a3726372a0726072a6b072a05310321063b8b073a07272a0317086507130
private theorem box30328_14_gram337_checked : box30328_14_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram336_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram337_run (by decide +kernel)

private def box30328_14_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram336_right.bind (run row30328Orientation.signs 16 0x763063b88653605265b065a08650531063b8657263723172a072607286507230))).map Grid.toRows)
private def box30328_14_gram338_run0 : Option (Grid 12) := box30328_14_gram338_run0Rows.map Grid.ofRows
private theorem box30328_14_gram338_run0_eq : (box30328_14_gram336_right.bind (run row30328Orientation.signs 16 0x763063b88653605265b065a08650531063b8657263723172a072607286507230)) = box30328_14_gram338_run0 := by decide +kernel

private theorem box30328_14_gram338_run : box30328_14_gram336_right.bind (run row30328Orientation.signs 16 0x763063b88653605265b065a08650531063b8657263723172a072607286507230) = box30328_14_gram338_run0 :=
  box30328_14_gram338_run0_eq

def box30328_14_gram338 : Tree 12 := .close 16 0x763063b88653605265b065a08650531063b8657263723172a072607286507230
private theorem box30328_14_gram338_checked : box30328_14_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram336_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram338_run (by decide +kernel)

def box30328_14_gram336 : Tree 12 := .split 45 0x807387538230531031726052321065723172321072b5317232a0b25053b772b5a0b571a5b073b052a051a1b0b3a0b250b210a0b5b073a372b052a051a1b0b3a032a0b210b073a372b3a032a03120a0b5a372b052327072502150 0 7 (125440880142127) box30328_14_gram337 box30328_14_gram338
private theorem box30328_14_gram336_checked : box30328_14_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram334_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram336_run box30328_14_gram336_left_eq box30328_14_gram336_right_eq box30328_14_gram337_checked box30328_14_gram338_checked

def box30328_14_gram334 : Tree 12 := .split 3 0xb2a5b0a5ba75 0 5 (125440880142127) box30328_14_gram335 box30328_14_gram336
private theorem box30328_14_gram334_checked : box30328_14_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram332_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram334_run box30328_14_gram334_left_eq box30328_14_gram334_right_eq box30328_14_gram335_checked box30328_14_gram336_checked

def box30328_14_gram332 : Tree 12 := .split 0 0x0 5 7 (-184730199710416) box30328_14_gram333 box30328_14_gram334
private theorem box30328_14_gram332_checked : box30328_14_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram331_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram332_run box30328_14_gram332_left_eq box30328_14_gram332_right_eq box30328_14_gram333_checked box30328_14_gram334_checked

private def box30328_14_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram331_right.bind (run row30328Orientation.signs 19 0x706363b8b3a086506372b0526052b2a0b2a7b0a7b0a5a07380736572a372a072327072507230))).map Grid.toRows)
private def box30328_14_gram339_run0 : Option (Grid 12) := box30328_14_gram339_run0Rows.map Grid.ofRows
private theorem box30328_14_gram339_run0_eq : (box30328_14_gram331_right.bind (run row30328Orientation.signs 19 0x706363b8b3a086506372b0526052b2a0b2a7b0a7b0a5a07380736572a372a072327072507230)) = box30328_14_gram339_run0 := by decide +kernel

private theorem box30328_14_gram339_run : box30328_14_gram331_right.bind (run row30328Orientation.signs 19 0x706363b8b3a086506372b0526052b2a0b2a7b0a7b0a5a07380736572a372a072327072507230) = box30328_14_gram339_run0 :=
  box30328_14_gram339_run0_eq

def box30328_14_gram339 : Tree 12 := .close 19 0x706363b8b3a086506372b0526052b2a0b2a7b0a7b0a5a07380736572a372a072327072507230
private theorem box30328_14_gram339_checked : box30328_14_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram331_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram339_run (by decide +kernel)

def box30328_14_gram331 : Tree 12 := .split 1 0x2150 0 7 (137029133327610) box30328_14_gram332 box30328_14_gram339
private theorem box30328_14_gram331_checked : box30328_14_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram330_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram331_run box30328_14_gram331_left_eq box30328_14_gram331_right_eq box30328_14_gram332_checked box30328_14_gram339_checked

private def box30328_14_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram330_right.bind (run row30328Orientation.signs 2 0x32707250))).map Grid.toRows)
private def box30328_14_gram340_run0 : Option (Grid 12) := box30328_14_gram340_run0Rows.map Grid.ofRows
private theorem box30328_14_gram340_run0_eq : (box30328_14_gram330_right.bind (run row30328Orientation.signs 2 0x32707250)) = box30328_14_gram340_run0 := by decide +kernel

private theorem box30328_14_gram340_run : box30328_14_gram330_right.bind (run row30328Orientation.signs 2 0x32707250) = box30328_14_gram340_run0 :=
  box30328_14_gram340_run0_eq

private def box30328_14_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram340_run0 0 0 0 7 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram340_left : Option (Grid 12) := box30328_14_gram340_leftRows.map Grid.ofRows
private theorem box30328_14_gram340_left_eq : splitChild? row30328Orientation.signs box30328_14_gram340_run0 0 0 0 7 (137029133327610) false = box30328_14_gram340_left := by decide +kernel

private def box30328_14_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram340_run0 0 0 0 7 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram340_right : Option (Grid 12) := box30328_14_gram340_rightRows.map Grid.ofRows
private theorem box30328_14_gram340_right_eq : splitChild? row30328Orientation.signs box30328_14_gram340_run0 0 0 0 7 (137029133327610) true = box30328_14_gram340_right := by decide +kernel

private def box30328_14_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram340_left.bind (run row30328Orientation.signs 8 0xa37232a0a37232a0a0b5a372b0527250))).map Grid.toRows)
private def box30328_14_gram341_run0 : Option (Grid 12) := box30328_14_gram341_run0Rows.map Grid.ofRows
private theorem box30328_14_gram341_run0_eq : (box30328_14_gram340_left.bind (run row30328Orientation.signs 8 0xa37232a0a37232a0a0b5a372b0527250)) = box30328_14_gram341_run0 := by decide +kernel

private theorem box30328_14_gram341_run : box30328_14_gram340_left.bind (run row30328Orientation.signs 8 0xa37232a0a37232a0a0b5a372b0527250) = box30328_14_gram341_run0 :=
  box30328_14_gram341_run0_eq

private def box30328_14_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram341_run0 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram341_left : Option (Grid 12) := box30328_14_gram341_leftRows.map Grid.ofRows
private theorem box30328_14_gram341_left_eq : splitChild? row30328Orientation.signs box30328_14_gram341_run0 0 0 5 7 (-184730199710416) false = box30328_14_gram341_left := by decide +kernel

private def box30328_14_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram341_run0 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram341_right : Option (Grid 12) := box30328_14_gram341_rightRows.map Grid.ofRows
private theorem box30328_14_gram341_right_eq : splitChild? row30328Orientation.signs box30328_14_gram341_run0 0 0 5 7 (-184730199710416) true = box30328_14_gram341_right := by decide +kernel

private def box30328_14_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram341_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram342_run0 : Option (Grid 12) := box30328_14_gram342_run0Rows.map Grid.ofRows
private theorem box30328_14_gram342_run0_eq : (box30328_14_gram341_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram342_run0 := by decide +kernel

private theorem box30328_14_gram342_run : box30328_14_gram341_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram342_run0 :=
  box30328_14_gram342_run0_eq

def box30328_14_gram342 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram342_checked : box30328_14_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram341_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram342_run (by decide +kernel)

private def box30328_14_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram341_right.bind (run row30328Orientation.signs 26 0x53b7a37260526572a6b0a1b0b3a072b5a0b5b073a372b052b3a0b2a032a0a0b5a372b0526052b2a032a0a8b5a0b5b0a5ba756572))).map Grid.toRows)
private def box30328_14_gram343_run0 : Option (Grid 12) := box30328_14_gram343_run0Rows.map Grid.ofRows
private theorem box30328_14_gram343_run0_eq : (box30328_14_gram341_right.bind (run row30328Orientation.signs 26 0x53b7a37260526572a6b0a1b0b3a072b5a0b5b073a372b052b3a0b2a032a0a0b5a372b0526052b2a032a0a8b5a0b5b0a5ba756572)) = box30328_14_gram343_run0 := by decide +kernel

private theorem box30328_14_gram343_run : box30328_14_gram341_right.bind (run row30328Orientation.signs 26 0x53b7a37260526572a6b0a1b0b3a072b5a0b5b073a372b052b3a0b2a032a0a0b5a372b0526052b2a032a0a8b5a0b5b0a5ba756572) = box30328_14_gram343_run0 :=
  box30328_14_gram343_run0_eq

private def box30328_14_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram343_run0 0 0 0 5 (148617386513093) false).map Grid.toRows)
private def box30328_14_gram343_left : Option (Grid 12) := box30328_14_gram343_leftRows.map Grid.ofRows
private theorem box30328_14_gram343_left_eq : splitChild? row30328Orientation.signs box30328_14_gram343_run0 0 0 0 5 (148617386513093) false = box30328_14_gram343_left := by decide +kernel

private def box30328_14_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram343_run0 0 0 0 5 (148617386513093) true).map Grid.toRows)
private def box30328_14_gram343_right : Option (Grid 12) := box30328_14_gram343_rightRows.map Grid.ofRows
private theorem box30328_14_gram343_right_eq : splitChild? row30328Orientation.signs box30328_14_gram343_run0 0 0 0 5 (148617386513093) true = box30328_14_gram343_right := by decide +kernel

private def box30328_14_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram343_left.bind (run row30328Orientation.signs 32 0x763063b88653605265b065a0865063b853b780b6658363726052b3a032a0865063b880b6658380738753a37263726052865063b853b780738753657265a0b3a032a0865053b772b580738753a37253726052a6b086a065a0b3a0b2a032a0a0b5a853a6726572a372b052a05132a07250))).map Grid.toRows)
private def box30328_14_gram344_run0 : Option (Grid 12) := box30328_14_gram344_run0Rows.map Grid.ofRows
private theorem box30328_14_gram344_run0_eq : (box30328_14_gram343_left.bind (run row30328Orientation.signs 32 0x763063b88653605265b065a0865063b853b780b6658363726052b3a032a0865063b880b6658380738753a37263726052865063b853b780738753657265a0b3a032a0865053b772b580738753a37253726052a6b086a065a0b3a0b2a032a0a0b5a853a6726572a372b052a05132a07250)) = box30328_14_gram344_run0 := by decide +kernel

private def box30328_14_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram344_run0.bind (run row30328Orientation.signs 24 0x763063b88653605265b065a0865063b853b780b6658363726052b3a032a0865063b880b6658380738753a37263726052))).map Grid.toRows)
private def box30328_14_gram344_run32 : Option (Grid 12) := box30328_14_gram344_run32Rows.map Grid.ofRows
private theorem box30328_14_gram344_run32_eq : (box30328_14_gram344_run0.bind (run row30328Orientation.signs 24 0x763063b88653605265b065a0865063b853b780b6658363726052b3a032a0865063b880b6658380738753a37263726052)) = box30328_14_gram344_run32 := by decide +kernel

private theorem box30328_14_gram344_run : box30328_14_gram343_left.bind (run row30328Orientation.signs 56 0x763063b88653605265b065a0865063b853b780b6658363726052b3a032a0865063b880b6658380738753a37263726052865063b853b780738753657265a0b3a032a0865053b772b580738753a37253726052a6b086a065a0b3a0b2a032a0a0b5a853a6726572a372b052a05132a07250) = box30328_14_gram344_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x763063b88653605265b065a0865063b853b780b6658363726052b3a032a0865063b880b6658380738753a37263726052865063b853b780738753657265a0b3a032a0865053b772b580738753a37253726052a6b086a065a0b3a0b2a032a0a0b5a853a6726572a372b052a05132a07250 box30328_14_gram344_run0_eq (box30328_14_gram344_run32_eq)

def box30328_14_gram344 : Tree 12 := .close 56 0x763063b88653605265b065a0865063b853b780b6658363726052b3a032a0865063b880b6658380738753a37263726052865063b853b780738753657265a0b3a032a0865053b772b580738753a37253726052a6b086a065a0b3a0b2a032a0a0b5a853a6726572a372b052a05132a07250
private theorem box30328_14_gram344_checked : box30328_14_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram343_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram344_run (by decide +kernel)

private def box30328_14_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram343_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram345_run0 : Option (Grid 12) := box30328_14_gram345_run0Rows.map Grid.ofRows
private theorem box30328_14_gram345_run0_eq : (box30328_14_gram343_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram345_run0 := by decide +kernel

private theorem box30328_14_gram345_run : box30328_14_gram343_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram345_run0 :=
  box30328_14_gram345_run0_eq

def box30328_14_gram345 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram345_checked : box30328_14_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram343_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram345_run (by decide +kernel)

def box30328_14_gram343 : Tree 12 := .split 26 0x53b7a37260526572a6b0a1b0b3a072b5a0b5b073a372b052b3a0b2a032a0a0b5a372b0526052b2a032a0a8b5a0b5b0a5ba756572 0 5 (148617386513093) box30328_14_gram344 box30328_14_gram345
private theorem box30328_14_gram343_checked : box30328_14_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram341_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram343_run box30328_14_gram343_left_eq box30328_14_gram343_right_eq box30328_14_gram344_checked box30328_14_gram345_checked

def box30328_14_gram341 : Tree 12 := .split 8 0xa37232a0a37232a0a0b5a372b0527250 5 7 (-184730199710416) box30328_14_gram342 box30328_14_gram343
private theorem box30328_14_gram341_checked : box30328_14_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram340_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram341_run box30328_14_gram341_left_eq box30328_14_gram341_right_eq box30328_14_gram342_checked box30328_14_gram343_checked

private def box30328_14_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram340_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram346_run0 : Option (Grid 12) := box30328_14_gram346_run0Rows.map Grid.ofRows
private theorem box30328_14_gram346_run0_eq : (box30328_14_gram340_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram346_run0 := by decide +kernel

private theorem box30328_14_gram346_run : box30328_14_gram340_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram346_run0 :=
  box30328_14_gram346_run0_eq

def box30328_14_gram346 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram346_checked : box30328_14_gram346.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram340_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram346_run (by decide +kernel)

def box30328_14_gram340 : Tree 12 := .split 2 0x32707250 0 7 (137029133327610) box30328_14_gram341 box30328_14_gram346
private theorem box30328_14_gram340_checked : box30328_14_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram330_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram340_run box30328_14_gram340_left_eq box30328_14_gram340_right_eq box30328_14_gram341_checked box30328_14_gram346_checked

def box30328_14_gram330 : Tree 12 := .split 2 0xb2a5ba75 0 5 (137029133327610) box30328_14_gram331 box30328_14_gram340
theorem box30328_14_gram330_checked : box30328_14_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram329_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram330_run box30328_14_gram330_left_eq box30328_14_gram330_right_eq box30328_14_gram331_checked box30328_14_gram340_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
