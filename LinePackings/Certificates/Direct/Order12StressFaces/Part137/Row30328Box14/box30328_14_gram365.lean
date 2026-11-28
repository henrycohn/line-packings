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
private def box30328_14_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram347_right.bind (run row30328Orientation.signs 2 0xa0b5b0a5))).map Grid.toRows)
private def box30328_14_gram365_run0 : Option (Grid 12) := box30328_14_gram365_run0Rows.map Grid.ofRows
private theorem box30328_14_gram365_run0_eq : (box30328_14_gram347_right.bind (run row30328Orientation.signs 2 0xa0b5b0a5)) = box30328_14_gram365_run0 := by decide +kernel

private theorem box30328_14_gram365_run : box30328_14_gram347_right.bind (run row30328Orientation.signs 2 0xa0b5b0a5) = box30328_14_gram365_run0 :=
  box30328_14_gram365_run0_eq

private def box30328_14_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram365_run0 0 0 0 7 (137029133327610) false).map Grid.toRows)
private def box30328_14_gram365_left : Option (Grid 12) := box30328_14_gram365_leftRows.map Grid.ofRows
private theorem box30328_14_gram365_left_eq : splitChild? row30328Orientation.signs box30328_14_gram365_run0 0 0 0 7 (137029133327610) false = box30328_14_gram365_left := by decide +kernel

private def box30328_14_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram365_run0 0 0 0 7 (137029133327610) true).map Grid.toRows)
private def box30328_14_gram365_right : Option (Grid 12) := box30328_14_gram365_rightRows.map Grid.ofRows
private theorem box30328_14_gram365_right_eq : splitChild? row30328Orientation.signs box30328_14_gram365_run0 0 0 0 7 (137029133327610) true = box30328_14_gram365_right := by decide +kernel

private def box30328_14_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram365_left.bind (run row30328Orientation.signs 5 0x637272a03270a07272a0))).map Grid.toRows)
private def box30328_14_gram366_run0 : Option (Grid 12) := box30328_14_gram366_run0Rows.map Grid.ofRows
private theorem box30328_14_gram366_run0_eq : (box30328_14_gram365_left.bind (run row30328Orientation.signs 5 0x637272a03270a07272a0)) = box30328_14_gram366_run0 := by decide +kernel

private theorem box30328_14_gram366_run : box30328_14_gram365_left.bind (run row30328Orientation.signs 5 0x637272a03270a07272a0) = box30328_14_gram366_run0 :=
  box30328_14_gram366_run0_eq

private def box30328_14_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram366_run0 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram366_left : Option (Grid 12) := box30328_14_gram366_leftRows.map Grid.ofRows
private theorem box30328_14_gram366_left_eq : splitChild? row30328Orientation.signs box30328_14_gram366_run0 0 0 5 7 (-141073294250229) false = box30328_14_gram366_left := by decide +kernel

private def box30328_14_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram366_run0 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram366_right : Option (Grid 12) := box30328_14_gram366_rightRows.map Grid.ofRows
private theorem box30328_14_gram366_right_eq : splitChild? row30328Orientation.signs box30328_14_gram366_run0 0 0 5 7 (-141073294250229) true = box30328_14_gram366_right := by decide +kernel

private def box30328_14_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram366_left.bind (run row30328Orientation.signs 14 0xa372b052b2a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_14_gram367_run0 : Option (Grid 12) := box30328_14_gram367_run0Rows.map Grid.ofRows
private theorem box30328_14_gram367_run0_eq : (box30328_14_gram366_left.bind (run row30328Orientation.signs 14 0xa372b052b2a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_14_gram367_run0 := by decide +kernel

private theorem box30328_14_gram367_run : box30328_14_gram366_left.bind (run row30328Orientation.signs 14 0xa372b052b2a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_14_gram367_run0 :=
  box30328_14_gram367_run0_eq

private def box30328_14_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram367_run0 0 0 0 5 (148617386513093) false).map Grid.toRows)
private def box30328_14_gram367_left : Option (Grid 12) := box30328_14_gram367_leftRows.map Grid.ofRows
private theorem box30328_14_gram367_left_eq : splitChild? row30328Orientation.signs box30328_14_gram367_run0 0 0 0 5 (148617386513093) false = box30328_14_gram367_left := by decide +kernel

private def box30328_14_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram367_run0 0 0 0 5 (148617386513093) true).map Grid.toRows)
private def box30328_14_gram367_right : Option (Grid 12) := box30328_14_gram367_rightRows.map Grid.ofRows
private theorem box30328_14_gram367_right_eq : splitChild? row30328Orientation.signs box30328_14_gram367_run0 0 0 0 5 (148617386513093) true = box30328_14_gram367_right := by decide +kernel

private def box30328_14_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram367_left.bind (run row30328Orientation.signs 32 0x7063605263b8658787658653873065206073805263b882b6637286a032a08073a85387538253a8b082305310a8b7a3b78073875331726052b3a0b2a032a071305310a3b753b7a6726572b3a072a0a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0b2a032a03120a0b5a372b052b2a072a032a02150))).map Grid.toRows)
private def box30328_14_gram368_run0 : Option (Grid 12) := box30328_14_gram368_run0Rows.map Grid.ofRows
private theorem box30328_14_gram368_run0_eq : (box30328_14_gram367_left.bind (run row30328Orientation.signs 32 0x7063605263b8658787658653873065206073805263b882b6637286a032a08073a85387538253a8b082305310a8b7a3b78073875331726052b3a0b2a032a071305310a3b753b7a6726572b3a072a0a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0b2a032a03120a0b5a372b052b2a072a032a02150)) = box30328_14_gram368_run0 := by decide +kernel

private def box30328_14_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram368_run0.bind (run row30328Orientation.signs 32 0x7063605263b8658787658653873065206073805263b882b6637286a032a08073a85387538253a8b082305310a8b7a3b78073875331726052b3a0b2a032a071305310a3b753b7a6726572))).map Grid.toRows)
private def box30328_14_gram368_run32 : Option (Grid 12) := box30328_14_gram368_run32Rows.map Grid.ofRows
private theorem box30328_14_gram368_run32_eq : (box30328_14_gram368_run0.bind (run row30328Orientation.signs 32 0x7063605263b8658787658653873065206073805263b882b6637286a032a08073a85387538253a8b082305310a8b7a3b78073875331726052b3a0b2a032a071305310a3b753b7a6726572)) = box30328_14_gram368_run32 := by decide +kernel

private def box30328_14_gram368_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram368_run32.bind (run row30328Orientation.signs 5 0x7063605263b865878765))).map Grid.toRows)
private def box30328_14_gram368_run64 : Option (Grid 12) := box30328_14_gram368_run64Rows.map Grid.ofRows
private theorem box30328_14_gram368_run64_eq : (box30328_14_gram368_run32.bind (run row30328Orientation.signs 5 0x7063605263b865878765)) = box30328_14_gram368_run64 := by decide +kernel

private theorem box30328_14_gram368_run : box30328_14_gram367_left.bind (run row30328Orientation.signs 69 0x7063605263b8658787658653873065206073805263b882b6637286a032a08073a85387538253a8b082305310a8b7a3b78073875331726052b3a0b2a032a071305310a3b753b7a6726572b3a072a0a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0b2a032a03120a0b5a372b052b2a072a032a02150) = box30328_14_gram368_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x7063605263b8658787658653873065206073805263b882b6637286a032a08073a85387538253a8b082305310a8b7a3b78073875331726052b3a0b2a032a071305310a3b753b7a6726572b3a072a0a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0b2a032a03120a0b5a372b052b2a072a032a02150 box30328_14_gram368_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x7063605263b8658787658653873065206073805263b882b6637286a032a08073a85387538253a8b082305310a8b7a3b78073875331726052b3a0b2a032a071305310a3b753b7a6726572 box30328_14_gram368_run32_eq (box30328_14_gram368_run64_eq))

def box30328_14_gram368 : Tree 12 := .close 69 0x7063605263b8658787658653873065206073805263b882b6637286a032a08073a85387538253a8b082305310a8b7a3b78073875331726052b3a0b2a032a071305310a3b753b7a6726572b3a072a0a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0b2a032a03120a0b5a372b052b2a072a032a02150
private theorem box30328_14_gram368_checked : box30328_14_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram367_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram368_run (by decide +kernel)

private def box30328_14_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram367_right.bind (run row30328Orientation.signs 32 0xa8b78073a85387535310a3b753b7a67231726052b3a072a032a071306520a3b7a0b565723172b0526052b3a0b2a072a0a0b571a56572a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a02150))).map Grid.toRows)
private def box30328_14_gram369_run0 : Option (Grid 12) := box30328_14_gram369_run0Rows.map Grid.ofRows
private theorem box30328_14_gram369_run0_eq : (box30328_14_gram367_right.bind (run row30328Orientation.signs 32 0xa8b78073a85387535310a3b753b7a67231726052b3a072a032a071306520a3b7a0b565723172b0526052b3a0b2a072a0a0b571a56572a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a02150)) = box30328_14_gram369_run0 := by decide +kernel

private def box30328_14_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram369_run0.bind (run row30328Orientation.signs 9 0xa8b78073a85387535310a3b753b7a6723172))).map Grid.toRows)
private def box30328_14_gram369_run32 : Option (Grid 12) := box30328_14_gram369_run32Rows.map Grid.ofRows
private theorem box30328_14_gram369_run32_eq : (box30328_14_gram369_run0.bind (run row30328Orientation.signs 9 0xa8b78073a85387535310a3b753b7a6723172)) = box30328_14_gram369_run32 := by decide +kernel

private theorem box30328_14_gram369_run : box30328_14_gram367_right.bind (run row30328Orientation.signs 41 0xa8b78073a85387535310a3b753b7a67231726052b3a072a032a071306520a3b7a0b565723172b0526052b3a0b2a072a0a0b571a56572a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a02150) = box30328_14_gram369_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0xa8b78073a85387535310a3b753b7a67231726052b3a072a032a071306520a3b7a0b565723172b0526052b3a0b2a072a0a0b571a56572a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a02150 box30328_14_gram369_run0_eq (box30328_14_gram369_run32_eq)

private def box30328_14_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram369_run32 0 0 0 7 (125440880142127) false).map Grid.toRows)
private def box30328_14_gram369_left : Option (Grid 12) := box30328_14_gram369_leftRows.map Grid.ofRows
private theorem box30328_14_gram369_left_eq : splitChild? row30328Orientation.signs box30328_14_gram369_run32 0 0 0 7 (125440880142127) false = box30328_14_gram369_left := by decide +kernel

private def box30328_14_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram369_run32 0 0 0 7 (125440880142127) true).map Grid.toRows)
private def box30328_14_gram369_right : Option (Grid 12) := box30328_14_gram369_rightRows.map Grid.ofRows
private theorem box30328_14_gram369_right_eq : splitChild? row30328Orientation.signs box30328_14_gram369_run32 0 0 0 7 (125440880142127) true = box30328_14_gram369_right := by decide +kernel

private def box30328_14_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram369_left.bind (run row30328Orientation.signs 32 0x852082b680b6867380738762b05286a0b2a072a0637063b8a8b782b6a0b586738073a8538753a2538253a372b0526052b2a06370823065205310321063b8b073a6726572607286a072a0b3703170))).map Grid.toRows)
private def box30328_14_gram370_run0 : Option (Grid 12) := box30328_14_gram370_run0Rows.map Grid.ofRows
private theorem box30328_14_gram370_run0_eq : (box30328_14_gram369_left.bind (run row30328Orientation.signs 32 0x852082b680b6867380738762b05286a0b2a072a0637063b8a8b782b6a0b586738073a8538753a2538253a372b0526052b2a06370823065205310321063b8b073a6726572607286a072a0b3703170)) = box30328_14_gram370_run0 := by decide +kernel

private def box30328_14_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram370_run0.bind (run row30328Orientation.signs 7 0x852082b680b6867380738762b052))).map Grid.toRows)
private def box30328_14_gram370_run32 : Option (Grid 12) := box30328_14_gram370_run32Rows.map Grid.ofRows
private theorem box30328_14_gram370_run32_eq : (box30328_14_gram370_run0.bind (run row30328Orientation.signs 7 0x852082b680b6867380738762b052)) = box30328_14_gram370_run32 := by decide +kernel

private theorem box30328_14_gram370_run : box30328_14_gram369_left.bind (run row30328Orientation.signs 39 0x852082b680b6867380738762b05286a0b2a072a0637063b8a8b782b6a0b586738073a8538753a2538253a372b0526052b2a06370823065205310321063b8b073a6726572607286a072a0b3703170) = box30328_14_gram370_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x852082b680b6867380738762b05286a0b2a072a0637063b8a8b782b6a0b586738073a8538753a2538253a372b0526052b2a06370823065205310321063b8b073a6726572607286a072a0b3703170 box30328_14_gram370_run0_eq (box30328_14_gram370_run32_eq)

def box30328_14_gram370 : Tree 12 := .close 39 0x852082b680b6867380738762b05286a0b2a072a0637063b8a8b782b6a0b586738073a8538753a2538253a372b0526052b2a06370823065205310321063b8b073a6726572607286a072a0b3703170
private theorem box30328_14_gram370_checked : box30328_14_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram369_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram370_run (by decide +kernel)

private def box30328_14_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram369_right.bind (run row30328Orientation.signs 19 0x87b087608730763063b860b880b68073605287b086a0b0a5a0738073a6726572607272507230))).map Grid.toRows)
private def box30328_14_gram371_run0 : Option (Grid 12) := box30328_14_gram371_run0Rows.map Grid.ofRows
private theorem box30328_14_gram371_run0_eq : (box30328_14_gram369_right.bind (run row30328Orientation.signs 19 0x87b087608730763063b860b880b68073605287b086a0b0a5a0738073a6726572607272507230)) = box30328_14_gram371_run0 := by decide +kernel

private theorem box30328_14_gram371_run : box30328_14_gram369_right.bind (run row30328Orientation.signs 19 0x87b087608730763063b860b880b68073605287b086a0b0a5a0738073a6726572607272507230) = box30328_14_gram371_run0 :=
  box30328_14_gram371_run0_eq

def box30328_14_gram371 : Tree 12 := .close 19 0x87b087608730763063b860b880b68073605287b086a0b0a5a0738073a6726572607272507230
private theorem box30328_14_gram371_checked : box30328_14_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram369_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram371_run (by decide +kernel)

def box30328_14_gram369 : Tree 12 := .split 41 0xa8b78073a85387535310a3b753b7a67231726052b3a072a032a071306520a3b7a0b565723172b0526052b3a0b2a072a0a0b571a56572a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a02150 0 7 (125440880142127) box30328_14_gram370 box30328_14_gram371
private theorem box30328_14_gram369_checked : box30328_14_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram367_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram369_run box30328_14_gram369_left_eq box30328_14_gram369_right_eq box30328_14_gram370_checked box30328_14_gram371_checked

def box30328_14_gram367 : Tree 12 := .split 14 0xa372b052b2a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (148617386513093) box30328_14_gram368 box30328_14_gram369
private theorem box30328_14_gram367_checked : box30328_14_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram366_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram367_run box30328_14_gram367_left_eq box30328_14_gram367_right_eq box30328_14_gram368_checked box30328_14_gram369_checked

private def box30328_14_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram366_right.bind (run row30328Orientation.signs 7 0x807365b765a7b3a7b0a787b5ba75))).map Grid.toRows)
private def box30328_14_gram372_run0 : Option (Grid 12) := box30328_14_gram372_run0Rows.map Grid.ofRows
private theorem box30328_14_gram372_run0_eq : (box30328_14_gram366_right.bind (run row30328Orientation.signs 7 0x807365b765a7b3a7b0a787b5ba75)) = box30328_14_gram372_run0 := by decide +kernel

private theorem box30328_14_gram372_run : box30328_14_gram366_right.bind (run row30328Orientation.signs 7 0x807365b765a7b3a7b0a787b5ba75) = box30328_14_gram372_run0 :=
  box30328_14_gram372_run0_eq

private def box30328_14_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram372_run0 0 0 0 5 (148617386513093) false).map Grid.toRows)
private def box30328_14_gram372_left : Option (Grid 12) := box30328_14_gram372_leftRows.map Grid.ofRows
private theorem box30328_14_gram372_left_eq : splitChild? row30328Orientation.signs box30328_14_gram372_run0 0 0 0 5 (148617386513093) false = box30328_14_gram372_left := by decide +kernel

private def box30328_14_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram372_run0 0 0 0 5 (148617386513093) true).map Grid.toRows)
private def box30328_14_gram372_right : Option (Grid 12) := box30328_14_gram372_rightRows.map Grid.ofRows
private theorem box30328_14_gram372_right_eq : splitChild? row30328Orientation.signs box30328_14_gram372_run0 0 0 0 5 (148617386513093) true = box30328_14_gram372_right := by decide +kernel

private def box30328_14_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram372_left.bind (run row30328Orientation.signs 11 0x71a5a17271a572a0a1b7a0b5b05271203120b2102150))).map Grid.toRows)
private def box30328_14_gram373_run0 : Option (Grid 12) := box30328_14_gram373_run0Rows.map Grid.ofRows
private theorem box30328_14_gram373_run0_eq : (box30328_14_gram372_left.bind (run row30328Orientation.signs 11 0x71a5a17271a572a0a1b7a0b5b05271203120b2102150)) = box30328_14_gram373_run0 := by decide +kernel

private theorem box30328_14_gram373_run : box30328_14_gram372_left.bind (run row30328Orientation.signs 11 0x71a5a17271a572a0a1b7a0b5b05271203120b2102150) = box30328_14_gram373_run0 :=
  box30328_14_gram373_run0_eq

private def box30328_14_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram373_run0 0 0 0 7 (125440880142127) false).map Grid.toRows)
private def box30328_14_gram373_left : Option (Grid 12) := box30328_14_gram373_leftRows.map Grid.ofRows
private theorem box30328_14_gram373_left_eq : splitChild? row30328Orientation.signs box30328_14_gram373_run0 0 0 0 7 (125440880142127) false = box30328_14_gram373_left := by decide +kernel

private def box30328_14_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram373_run0 0 0 0 7 (125440880142127) true).map Grid.toRows)
private def box30328_14_gram373_right : Option (Grid 12) := box30328_14_gram373_rightRows.map Grid.ofRows
private theorem box30328_14_gram373_right_eq : splitChild? row30328Orientation.signs box30328_14_gram373_run0 0 0 0 7 (125440880142127) true = box30328_14_gram373_right := by decide +kernel

private def box30328_14_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram373_left.bind (run row30328Orientation.signs 32 0x7286827672b58765b2656583876386538253637253728732653272a032a0825087308230531063b8a0b753a782b680b6a2b58675b275b0736572a37231726072b052b271a051b3a072a032a0a1b7a0b7b0a771a5a372a172b052b27172a032707120))).map Grid.toRows)
private def box30328_14_gram374_run0 : Option (Grid 12) := box30328_14_gram374_run0Rows.map Grid.ofRows
private theorem box30328_14_gram374_run0_eq : (box30328_14_gram373_left.bind (run row30328Orientation.signs 32 0x7286827672b58765b2656583876386538253637253728732653272a032a0825087308230531063b8a0b753a782b680b6a2b58675b275b0736572a37231726072b052b271a051b3a072a032a0a1b7a0b7b0a771a5a372a172b052b27172a032707120)) = box30328_14_gram374_run0 := by decide +kernel

private def box30328_14_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram374_run0.bind (run row30328Orientation.signs 17 0x7286827672b58765b2656583876386538253637253728732653272a032a082508730))).map Grid.toRows)
private def box30328_14_gram374_run32 : Option (Grid 12) := box30328_14_gram374_run32Rows.map Grid.ofRows
private theorem box30328_14_gram374_run32_eq : (box30328_14_gram374_run0.bind (run row30328Orientation.signs 17 0x7286827672b58765b2656583876386538253637253728732653272a032a082508730)) = box30328_14_gram374_run32 := by decide +kernel

private theorem box30328_14_gram374_run : box30328_14_gram373_left.bind (run row30328Orientation.signs 49 0x7286827672b58765b2656583876386538253637253728732653272a032a0825087308230531063b8a0b753a782b680b6a2b58675b275b0736572a37231726072b052b271a051b3a072a032a0a1b7a0b7b0a771a5a372a172b052b27172a032707120) = box30328_14_gram374_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x7286827672b58765b2656583876386538253637253728732653272a032a0825087308230531063b8a0b753a782b680b6a2b58675b275b0736572a37231726072b052b271a051b3a072a032a0a1b7a0b7b0a771a5a372a172b052b27172a032707120 box30328_14_gram374_run0_eq (box30328_14_gram374_run32_eq)

def box30328_14_gram374 : Tree 12 := .close 49 0x7286827672b58765b2656583876386538253637253728732653272a032a0825087308230531063b8a0b753a782b680b6a2b58675b275b0736572a37231726072b052b271a051b3a072a032a0a1b7a0b7b0a771a5a372a172b052b27172a032707120
private theorem box30328_14_gram374_checked : box30328_14_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram373_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram374_run (by decide +kernel)

private def box30328_14_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram373_right.bind (run row30328Orientation.signs 32 0x72868276768586758765658387638653825365726372873272a032a08730531063b853a782b680b6a2b5b3a5b275a3723172a0726072b05272a032a0865082305310b210b0a7a07380736572a3723172a072607232707230))).map Grid.toRows)
private def box30328_14_gram375_run0 : Option (Grid 12) := box30328_14_gram375_run0Rows.map Grid.ofRows
private theorem box30328_14_gram375_run0_eq : (box30328_14_gram373_right.bind (run row30328Orientation.signs 32 0x72868276768586758765658387638653825365726372873272a032a08730531063b853a782b680b6a2b5b3a5b275a3723172a0726072b05272a032a0865082305310b210b0a7a07380736572a3723172a072607232707230)) = box30328_14_gram375_run0 := by decide +kernel

private def box30328_14_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram375_run0.bind (run row30328Orientation.signs 12 0x728682767685867587656583876386538253657263728732))).map Grid.toRows)
private def box30328_14_gram375_run32 : Option (Grid 12) := box30328_14_gram375_run32Rows.map Grid.ofRows
private theorem box30328_14_gram375_run32_eq : (box30328_14_gram375_run0.bind (run row30328Orientation.signs 12 0x728682767685867587656583876386538253657263728732)) = box30328_14_gram375_run32 := by decide +kernel

private theorem box30328_14_gram375_run : box30328_14_gram373_right.bind (run row30328Orientation.signs 44 0x72868276768586758765658387638653825365726372873272a032a08730531063b853a782b680b6a2b5b3a5b275a3723172a0726072b05272a032a0865082305310b210b0a7a07380736572a3723172a072607232707230) = box30328_14_gram375_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x72868276768586758765658387638653825365726372873272a032a08730531063b853a782b680b6a2b5b3a5b275a3723172a0726072b05272a032a0865082305310b210b0a7a07380736572a3723172a072607232707230 box30328_14_gram375_run0_eq (box30328_14_gram375_run32_eq)

def box30328_14_gram375 : Tree 12 := .close 44 0x72868276768586758765658387638653825365726372873272a032a08730531063b853a782b680b6a2b5b3a5b275a3723172a0726072b05272a032a0865082305310b210b0a7a07380736572a3723172a072607232707230
private theorem box30328_14_gram375_checked : box30328_14_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram373_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram375_run (by decide +kernel)

def box30328_14_gram373 : Tree 12 := .split 11 0x71a5a17271a572a0a1b7a0b5b05271203120b2102150 0 7 (125440880142127) box30328_14_gram374 box30328_14_gram375
private theorem box30328_14_gram373_checked : box30328_14_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram372_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram373_run box30328_14_gram373_left_eq box30328_14_gram373_right_eq box30328_14_gram374_checked box30328_14_gram375_checked

private def box30328_14_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram372_right.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a07130a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b05272a03120b210a0b5b0a52150))).map Grid.toRows)
private def box30328_14_gram376_run0 : Option (Grid 12) := box30328_14_gram376_run0Rows.map Grid.ofRows
private theorem box30328_14_gram376_run0_eq : (box30328_14_gram372_right.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a07130a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b05272a03120b210a0b5b0a52150)) = box30328_14_gram376_run0 := by decide +kernel

private def box30328_14_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram376_run0.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a07130a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172))).map Grid.toRows)
private def box30328_14_gram376_run32 : Option (Grid 12) := box30328_14_gram376_run32Rows.map Grid.ofRows
private theorem box30328_14_gram376_run32_eq : (box30328_14_gram376_run0.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a07130a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172)) = box30328_14_gram376_run32 := by decide +kernel

private def box30328_14_gram376_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram376_run32.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073))).map Grid.toRows)
private def box30328_14_gram376_run64 : Option (Grid 12) := box30328_14_gram376_run64Rows.map Grid.ofRows
private theorem box30328_14_gram376_run64_eq : (box30328_14_gram376_run32.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073)) = box30328_14_gram376_run64 := by decide +kernel

private def box30328_14_gram376_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram376_run64.bind (run row30328Orientation.signs 15 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a172))).map Grid.toRows)
private def box30328_14_gram376_run96 : Option (Grid 12) := box30328_14_gram376_run96Rows.map Grid.ofRows
private theorem box30328_14_gram376_run96_eq : (box30328_14_gram376_run64.bind (run row30328Orientation.signs 15 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a172)) = box30328_14_gram376_run96 := by decide +kernel

private theorem box30328_14_gram376_run : box30328_14_gram372_right.bind (run row30328Orientation.signs 111 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a07130a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b05272a03120b210a0b5b0a52150) = box30328_14_gram376_run96 :=
  run_from_eq row30328Orientation.signs 32 79 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a07130a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b05272a03120b210a0b5b0a52150 box30328_14_gram376_run0_eq (run_from_eq row30328Orientation.signs 32 47 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a07130a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172 box30328_14_gram376_run32_eq (run_from_eq row30328Orientation.signs 32 15 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073 box30328_14_gram376_run64_eq (box30328_14_gram376_run96_eq)))

private def box30328_14_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram376_run96 0 0 0 7 (125440880142127) false).map Grid.toRows)
private def box30328_14_gram376_left : Option (Grid 12) := box30328_14_gram376_leftRows.map Grid.ofRows
private theorem box30328_14_gram376_left_eq : splitChild? row30328Orientation.signs box30328_14_gram376_run96 0 0 0 7 (125440880142127) false = box30328_14_gram376_left := by decide +kernel

private def box30328_14_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram376_run96 0 0 0 7 (125440880142127) true).map Grid.toRows)
private def box30328_14_gram376_right : Option (Grid 12) := box30328_14_gram376_rightRows.map Grid.ofRows
private theorem box30328_14_gram376_right_eq : splitChild? row30328Orientation.signs box30328_14_gram376_run96 0 0 0 7 (125440880142127) true = box30328_14_gram376_right := by decide +kernel

private def box30328_14_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram376_left.bind (run row30328Orientation.signs 32 0x5082825082b680b6b07380736073865365726072b052b3a072a06370531063b8a0b753a7a2b58675b27587656572a37231726072b052b271b3a072a032a07130))).map Grid.toRows)
private def box30328_14_gram377_run0 : Option (Grid 12) := box30328_14_gram377_run0Rows.map Grid.ofRows
private theorem box30328_14_gram377_run0_eq : (box30328_14_gram376_left.bind (run row30328Orientation.signs 32 0x5082825082b680b6b07380736073865365726072b052b3a072a06370531063b8a0b753a7a2b58675b27587656572a37231726072b052b271b3a072a032a07130)) = box30328_14_gram377_run0 := by decide +kernel

private theorem box30328_14_gram377_run : box30328_14_gram376_left.bind (run row30328Orientation.signs 32 0x5082825082b680b6b07380736073865365726072b052b3a072a06370531063b8a0b753a7a2b58675b27587656572a37231726072b052b271b3a072a032a07130) = box30328_14_gram377_run0 :=
  box30328_14_gram377_run0_eq

def box30328_14_gram377 : Tree 12 := .close 32 0x5082825082b680b6b07380736073865365726072b052b3a072a06370531063b8a0b753a7a2b58675b27587656572a37231726072b052b271b3a072a032a07130
private theorem box30328_14_gram377_checked : box30328_14_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram376_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram377_run (by decide +kernel)

private def box30328_14_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram376_right.bind (run row30328Orientation.signs 31 0x2065658360738653637260727632653232a0531063b853a7a2b5b3a58675b2756572a372a07272a032a031707130531071a5a073a372a172317232707230))).map Grid.toRows)
private def box30328_14_gram378_run0 : Option (Grid 12) := box30328_14_gram378_run0Rows.map Grid.ofRows
private theorem box30328_14_gram378_run0_eq : (box30328_14_gram376_right.bind (run row30328Orientation.signs 31 0x2065658360738653637260727632653232a0531063b853a7a2b5b3a58675b2756572a372a07272a032a031707130531071a5a073a372a172317232707230)) = box30328_14_gram378_run0 := by decide +kernel

private theorem box30328_14_gram378_run : box30328_14_gram376_right.bind (run row30328Orientation.signs 31 0x2065658360738653637260727632653232a0531063b853a7a2b5b3a58675b2756572a372a07272a032a031707130531071a5a073a372a172317232707230) = box30328_14_gram378_run0 :=
  box30328_14_gram378_run0_eq

def box30328_14_gram378 : Tree 12 := .close 31 0x2065658360738653637260727632653232a0531063b853a7a2b5b3a58675b2756572a372a07272a032a031707130531071a5a073a372a172317232707230
private theorem box30328_14_gram378_checked : box30328_14_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram376_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram378_run (by decide +kernel)

def box30328_14_gram376 : Tree 12 := .split 111 0xa3b7a0b571a5b073a172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a072a07130a3b7a0b571a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5b073a1723172b052b3a0b2a07130a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a3723172b052a1b0b2a072a032a07130a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b05272a03120b210a0b5b0a52150 0 7 (125440880142127) box30328_14_gram377 box30328_14_gram378
private theorem box30328_14_gram376_checked : box30328_14_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram372_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram376_run box30328_14_gram376_left_eq box30328_14_gram376_right_eq box30328_14_gram377_checked box30328_14_gram378_checked

def box30328_14_gram372 : Tree 12 := .split 7 0x807365b765a7b3a7b0a787b5ba75 0 5 (148617386513093) box30328_14_gram373 box30328_14_gram376
private theorem box30328_14_gram372_checked : box30328_14_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram366_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram372_run box30328_14_gram372_left_eq box30328_14_gram372_right_eq box30328_14_gram373_checked box30328_14_gram376_checked

def box30328_14_gram366 : Tree 12 := .split 5 0x637272a03270a07272a0 5 7 (-141073294250229) box30328_14_gram367 box30328_14_gram372
private theorem box30328_14_gram366_checked : box30328_14_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram365_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram366_run box30328_14_gram366_left_eq box30328_14_gram366_right_eq box30328_14_gram367_checked box30328_14_gram372_checked

private def box30328_14_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram365_right.bind (run row30328Orientation.signs 19 0xb076a072605272a06572a07272a0a07272a0a07272a06372a07272a03270a850a07380737230))).map Grid.toRows)
private def box30328_14_gram379_run0 : Option (Grid 12) := box30328_14_gram379_run0Rows.map Grid.ofRows
private theorem box30328_14_gram379_run0_eq : (box30328_14_gram365_right.bind (run row30328Orientation.signs 19 0xb076a072605272a06572a07272a0a07272a0a07272a06372a07272a03270a850a07380737230)) = box30328_14_gram379_run0 := by decide +kernel

private theorem box30328_14_gram379_run : box30328_14_gram365_right.bind (run row30328Orientation.signs 19 0xb076a072605272a06572a07272a0a07272a0a07272a06372a07272a03270a850a07380737230) = box30328_14_gram379_run0 :=
  box30328_14_gram379_run0_eq

private def box30328_14_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram379_run0 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram379_left : Option (Grid 12) := box30328_14_gram379_leftRows.map Grid.ofRows
private theorem box30328_14_gram379_left_eq : splitChild? row30328Orientation.signs box30328_14_gram379_run0 0 0 5 7 (-141073294250229) false = box30328_14_gram379_left := by decide +kernel

private def box30328_14_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram379_run0 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram379_right : Option (Grid 12) := box30328_14_gram379_rightRows.map Grid.ofRows
private theorem box30328_14_gram379_right_eq : splitChild? row30328Orientation.signs box30328_14_gram379_run0 0 0 5 7 (-141073294250229) true = box30328_14_gram379_right := by decide +kernel

private def box30328_14_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram379_left.bind (run row30328Orientation.signs 28 0xa0868073a6726052a8b087b0a6b086b086a080b6a0b580736572b052605287b086a0b2a072a0a8b7b2a7b0a7a0b5b0a5ba75b075a6726572))).map Grid.toRows)
private def box30328_14_gram380_run0 : Option (Grid 12) := box30328_14_gram380_run0Rows.map Grid.ofRows
private theorem box30328_14_gram380_run0_eq : (box30328_14_gram379_left.bind (run row30328Orientation.signs 28 0xa0868073a6726052a8b087b0a6b086b086a080b6a0b580736572b052605287b086a0b2a072a0a8b7b2a7b0a7a0b5b0a5ba75b075a6726572)) = box30328_14_gram380_run0 := by decide +kernel

private theorem box30328_14_gram380_run : box30328_14_gram379_left.bind (run row30328Orientation.signs 28 0xa0868073a6726052a8b087b0a6b086b086a080b6a0b580736572b052605287b086a0b2a072a0a8b7b2a7b0a7a0b5b0a5ba75b075a6726572) = box30328_14_gram380_run0 :=
  box30328_14_gram380_run0_eq

def box30328_14_gram380 : Tree 12 := .close 28 0xa0868073a6726052a8b087b0a6b086b086a080b6a0b580736572b052605287b086a0b2a072a0a8b7b2a7b0a7a0b5b0a5ba75b075a6726572
private theorem box30328_14_gram380_checked : box30328_14_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram379_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram380_run (by decide +kernel)

private def box30328_14_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram379_right.bind (run row30328Orientation.signs 32 0x8752726082508730763063b882b660738052605286a0b3a0b2a063b8b2a782b6a0b5b0a56572a372b0526052a8b086a0b3a0b2a072a032a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a06370))).map Grid.toRows)
private def box30328_14_gram381_run0 : Option (Grid 12) := box30328_14_gram381_run0Rows.map Grid.ofRows
private theorem box30328_14_gram381_run0_eq : (box30328_14_gram379_right.bind (run row30328Orientation.signs 32 0x8752726082508730763063b882b660738052605286a0b3a0b2a063b8b2a782b6a0b5b0a56572a372b0526052a8b086a0b3a0b2a072a032a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a06370)) = box30328_14_gram381_run0 := by decide +kernel

private def box30328_14_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram381_run0.bind (run row30328Orientation.signs 22 0x8752726082508730763063b882b660738052605286a0b3a0b2a063b8b2a782b6a0b5b0a56572a372b0526052))).map Grid.toRows)
private def box30328_14_gram381_run32 : Option (Grid 12) := box30328_14_gram381_run32Rows.map Grid.ofRows
private theorem box30328_14_gram381_run32_eq : (box30328_14_gram381_run0.bind (run row30328Orientation.signs 22 0x8752726082508730763063b882b660738052605286a0b3a0b2a063b8b2a782b6a0b5b0a56572a372b0526052)) = box30328_14_gram381_run32 := by decide +kernel

private theorem box30328_14_gram381_run : box30328_14_gram379_right.bind (run row30328Orientation.signs 54 0x8752726082508730763063b882b660738052605286a0b3a0b2a063b8b2a782b6a0b5b0a56572a372b0526052a8b086a0b3a0b2a072a032a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a06370) = box30328_14_gram381_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x8752726082508730763063b882b660738052605286a0b3a0b2a063b8b2a782b6a0b5b0a56572a372b0526052a8b086a0b3a0b2a072a032a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a06370 box30328_14_gram381_run0_eq (box30328_14_gram381_run32_eq)

def box30328_14_gram381 : Tree 12 := .close 54 0x8752726082508730763063b882b660738052605286a0b3a0b2a063b8b2a782b6a0b5b0a56572a372b0526052a8b086a0b3a0b2a072a032a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a06370
private theorem box30328_14_gram381_checked : box30328_14_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram379_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram381_run (by decide +kernel)

def box30328_14_gram379 : Tree 12 := .split 19 0xb076a072605272a06572a07272a0a07272a0a07272a06372a07272a03270a850a07380737230 5 7 (-141073294250229) box30328_14_gram380 box30328_14_gram381
private theorem box30328_14_gram379_checked : box30328_14_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram365_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram379_run box30328_14_gram379_left_eq box30328_14_gram379_right_eq box30328_14_gram380_checked box30328_14_gram381_checked

def box30328_14_gram365 : Tree 12 := .split 2 0xa0b5b0a5 0 7 (137029133327610) box30328_14_gram366 box30328_14_gram379
theorem box30328_14_gram365_checked : box30328_14_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram347_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram365_run box30328_14_gram365_left_eq box30328_14_gram365_right_eq box30328_14_gram366_checked box30328_14_gram379_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
