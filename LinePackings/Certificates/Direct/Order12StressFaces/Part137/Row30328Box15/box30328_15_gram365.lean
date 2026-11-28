module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_15_gram365_run : box30328_15_gram347_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram347_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram347_right

private def box30328_15_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram347_right 0 0 0 7 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram365_left : Option (Grid 12) := box30328_15_gram365_leftRows.map Grid.ofRows
private theorem box30328_15_gram365_left_eq : splitChild? row30328Orientation.signs box30328_15_gram347_right 0 0 0 7 (137347822306155) false = box30328_15_gram365_left := by decide +kernel

private def box30328_15_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram347_right 0 0 0 7 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram365_right : Option (Grid 12) := box30328_15_gram365_rightRows.map Grid.ofRows
private theorem box30328_15_gram365_right_eq : splitChild? row30328Orientation.signs box30328_15_gram347_right 0 0 0 7 (137347822306155) true = box30328_15_gram365_right := by decide +kernel

private def box30328_15_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram365_left.bind (run row30328Orientation.signs 5 0x637272a03270a07272a0))).map Grid.toRows)
private def box30328_15_gram366_run0 : Option (Grid 12) := box30328_15_gram366_run0Rows.map Grid.ofRows
private theorem box30328_15_gram366_run0_eq : (box30328_15_gram365_left.bind (run row30328Orientation.signs 5 0x637272a03270a07272a0)) = box30328_15_gram366_run0 := by decide +kernel

private theorem box30328_15_gram366_run : box30328_15_gram365_left.bind (run row30328Orientation.signs 5 0x637272a03270a07272a0) = box30328_15_gram366_run0 :=
  box30328_15_gram366_run0_eq

private def box30328_15_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram366_run0 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram366_left : Option (Grid 12) := box30328_15_gram366_leftRows.map Grid.ofRows
private theorem box30328_15_gram366_left_eq : splitChild? row30328Orientation.signs box30328_15_gram366_run0 0 0 5 7 (-141590663774112) false = box30328_15_gram366_left := by decide +kernel

private def box30328_15_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram366_run0 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram366_right : Option (Grid 12) := box30328_15_gram366_rightRows.map Grid.ofRows
private theorem box30328_15_gram366_right_eq : splitChild? row30328Orientation.signs box30328_15_gram366_run0 0 0 5 7 (-141590663774112) true = box30328_15_gram366_right := by decide +kernel

private def box30328_15_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram366_left.bind (run row30328Orientation.signs 16 0xa0b5a372b052b2a032a0a0b5a372b052b2a072a03270a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_15_gram367_run0 : Option (Grid 12) := box30328_15_gram367_run0Rows.map Grid.ofRows
private theorem box30328_15_gram367_run0_eq : (box30328_15_gram366_left.bind (run row30328Orientation.signs 16 0xa0b5a372b052b2a032a0a0b5a372b052b2a072a03270a0b5b052b2a5b0a5ba75)) = box30328_15_gram367_run0 := by decide +kernel

private theorem box30328_15_gram367_run : box30328_15_gram366_left.bind (run row30328Orientation.signs 16 0xa0b5a372b052b2a032a0a0b5a372b052b2a072a03270a0b5b052b2a5b0a5ba75) = box30328_15_gram367_run0 :=
  box30328_15_gram367_run0_eq

private def box30328_15_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram367_run0 0 0 0 5 (148913746987458) false).map Grid.toRows)
private def box30328_15_gram367_left : Option (Grid 12) := box30328_15_gram367_leftRows.map Grid.ofRows
private theorem box30328_15_gram367_left_eq : splitChild? row30328Orientation.signs box30328_15_gram367_run0 0 0 0 5 (148913746987458) false = box30328_15_gram367_left := by decide +kernel

private def box30328_15_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram367_run0 0 0 0 5 (148913746987458) true).map Grid.toRows)
private def box30328_15_gram367_right : Option (Grid 12) := box30328_15_gram367_rightRows.map Grid.ofRows
private theorem box30328_15_gram367_right_eq : splitChild? row30328Orientation.signs box30328_15_gram367_run0 0 0 0 5 (148913746987458) true = box30328_15_gram367_right := by decide +kernel

private def box30328_15_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram367_left.bind (run row30328Orientation.signs 32 0x70636052637063b8658787658653605265b087306520531080736073875363723172805232a0531063b8a3b782b686a0b3708073a853875382533172a8b0b3a032a082305310a8b7a3b78073875331726052b3a032a071305310a3b753b7b073a67265723172b3a072a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a072a032a02150))).map Grid.toRows)
private def box30328_15_gram368_run0 : Option (Grid 12) := box30328_15_gram368_run0Rows.map Grid.ofRows
private theorem box30328_15_gram368_run0_eq : (box30328_15_gram367_left.bind (run row30328Orientation.signs 32 0x70636052637063b8658787658653605265b087306520531080736073875363723172805232a0531063b8a3b782b686a0b3708073a853875382533172a8b0b3a032a082305310a8b7a3b78073875331726052b3a032a071305310a3b753b7b073a67265723172b3a072a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a072a032a02150)) = box30328_15_gram368_run0 := by decide +kernel

private def box30328_15_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram368_run0.bind (run row30328Orientation.signs 32 0x70636052637063b8658787658653605265b087306520531080736073875363723172805232a0531063b8a3b782b686a0b3708073a853875382533172a8b0b3a032a082305310a8b7a3b78073875331726052b3a032a071305310a3b753b7b073a6726572))).map Grid.toRows)
private def box30328_15_gram368_run32 : Option (Grid 12) := box30328_15_gram368_run32Rows.map Grid.ofRows
private theorem box30328_15_gram368_run32_eq : (box30328_15_gram368_run0.bind (run row30328Orientation.signs 32 0x70636052637063b8658787658653605265b087306520531080736073875363723172805232a0531063b8a3b782b686a0b3708073a853875382533172a8b0b3a032a082305310a8b7a3b78073875331726052b3a032a071305310a3b753b7b073a6726572)) = box30328_15_gram368_run32 := by decide +kernel

private def box30328_15_gram368_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram368_run32.bind (run row30328Orientation.signs 18 0x70636052637063b8658787658653605265b0873065205310807360738753637231728052))).map Grid.toRows)
private def box30328_15_gram368_run64 : Option (Grid 12) := box30328_15_gram368_run64Rows.map Grid.ofRows
private theorem box30328_15_gram368_run64_eq : (box30328_15_gram368_run32.bind (run row30328Orientation.signs 18 0x70636052637063b8658787658653605265b0873065205310807360738753637231728052)) = box30328_15_gram368_run64 := by decide +kernel

private theorem box30328_15_gram368_run : box30328_15_gram367_left.bind (run row30328Orientation.signs 82 0x70636052637063b8658787658653605265b087306520531080736073875363723172805232a0531063b8a3b782b686a0b3708073a853875382533172a8b0b3a032a082305310a8b7a3b78073875331726052b3a032a071305310a3b753b7b073a67265723172b3a072a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a072a032a02150) = box30328_15_gram368_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x70636052637063b8658787658653605265b087306520531080736073875363723172805232a0531063b8a3b782b686a0b3708073a853875382533172a8b0b3a032a082305310a8b7a3b78073875331726052b3a032a071305310a3b753b7b073a67265723172b3a072a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a072a032a02150 box30328_15_gram368_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x70636052637063b8658787658653605265b087306520531080736073875363723172805232a0531063b8a3b782b686a0b3708073a853875382533172a8b0b3a032a082305310a8b7a3b78073875331726052b3a032a071305310a3b753b7b073a6726572 box30328_15_gram368_run32_eq (box30328_15_gram368_run64_eq))

def box30328_15_gram368 : Tree 12 := .close 82 0x70636052637063b8658787658653605265b087306520531080736073875363723172805232a0531063b8a3b782b686a0b3708073a853875382533172a8b0b3a032a082305310a8b7a3b78073875331726052b3a032a071305310a3b753b7b073a67265723172b3a072a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5a372b052b2a072a032a02150
private theorem box30328_15_gram368_checked : box30328_15_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram367_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram368_run (by decide +kernel)

private def box30328_15_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram367_right.bind (run row30328Orientation.signs 32 0x8073a853a8b787536052531053b7a67265723172b3a072a0a3b7b3a032a0a3b7b052b3a0b2a0a0b571a5a372b052a1b0b2a072a032a0a0b5b0a5a37272a032a02150))).map Grid.toRows)
private def box30328_15_gram369_run0 : Option (Grid 12) := box30328_15_gram369_run0Rows.map Grid.ofRows
private theorem box30328_15_gram369_run0_eq : (box30328_15_gram367_right.bind (run row30328Orientation.signs 32 0x8073a853a8b787536052531053b7a67265723172b3a072a0a3b7b3a032a0a3b7b052b3a0b2a0a0b571a5a372b052a1b0b2a072a032a0a0b5b0a5a37272a032a02150)) = box30328_15_gram369_run0 := by decide +kernel

private def box30328_15_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram369_run0.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_15_gram369_run32 : Option (Grid 12) := box30328_15_gram369_run32Rows.map Grid.ofRows
private theorem box30328_15_gram369_run32_eq : (box30328_15_gram369_run0.bind (run row30328Orientation.signs 1 0x8073)) = box30328_15_gram369_run32 := by decide +kernel

private theorem box30328_15_gram369_run : box30328_15_gram367_right.bind (run row30328Orientation.signs 33 0x8073a853a8b787536052531053b7a67265723172b3a072a0a3b7b3a032a0a3b7b052b3a0b2a0a0b571a5a372b052a1b0b2a072a032a0a0b5b0a5a37272a032a02150) = box30328_15_gram369_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x8073a853a8b787536052531053b7a67265723172b3a072a0a3b7b3a032a0a3b7b052b3a0b2a0a0b571a5a372b052a1b0b2a072a032a0a0b5b0a5a37272a032a02150 box30328_15_gram369_run0_eq (box30328_15_gram369_run32_eq)

private def box30328_15_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram369_run32 0 0 0 7 (125781897624851) false).map Grid.toRows)
private def box30328_15_gram369_left : Option (Grid 12) := box30328_15_gram369_leftRows.map Grid.ofRows
private theorem box30328_15_gram369_left_eq : splitChild? row30328Orientation.signs box30328_15_gram369_run32 0 0 0 7 (125781897624851) false = box30328_15_gram369_left := by decide +kernel

private def box30328_15_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram369_run32 0 0 0 7 (125781897624851) true).map Grid.toRows)
private def box30328_15_gram369_right : Option (Grid 12) := box30328_15_gram369_rightRows.map Grid.ofRows
private theorem box30328_15_gram369_right_eq : splitChild? row30328Orientation.signs box30328_15_gram369_run32 0 0 0 7 (125781897624851) true = box30328_15_gram369_right := by decide +kernel

private def box30328_15_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram369_left.bind (run row30328Orientation.signs 26 0x6052652065836073538263b882b68673637063b886738753825360526370823065205310321063b86572607286a072a031707130))).map Grid.toRows)
private def box30328_15_gram370_run0 : Option (Grid 12) := box30328_15_gram370_run0Rows.map Grid.ofRows
private theorem box30328_15_gram370_run0_eq : (box30328_15_gram369_left.bind (run row30328Orientation.signs 26 0x6052652065836073538263b882b68673637063b886738753825360526370823065205310321063b86572607286a072a031707130)) = box30328_15_gram370_run0 := by decide +kernel

private theorem box30328_15_gram370_run : box30328_15_gram369_left.bind (run row30328Orientation.signs 26 0x6052652065836073538263b882b68673637063b886738753825360526370823065205310321063b86572607286a072a031707130) = box30328_15_gram370_run0 :=
  box30328_15_gram370_run0_eq

def box30328_15_gram370 : Tree 12 := .close 26 0x6052652065836073538263b882b68673637063b886738753825360526370823065205310321063b86572607286a072a031707130
private theorem box30328_15_gram370_checked : box30328_15_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram369_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram370_run (by decide +kernel)

private def box30328_15_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram369_right.bind (run row30328Orientation.signs 18 0x87608730763063b860b880b68073605287b086a0b0a5a0738073a6726572607272507230))).map Grid.toRows)
private def box30328_15_gram371_run0 : Option (Grid 12) := box30328_15_gram371_run0Rows.map Grid.ofRows
private theorem box30328_15_gram371_run0_eq : (box30328_15_gram369_right.bind (run row30328Orientation.signs 18 0x87608730763063b860b880b68073605287b086a0b0a5a0738073a6726572607272507230)) = box30328_15_gram371_run0 := by decide +kernel

private theorem box30328_15_gram371_run : box30328_15_gram369_right.bind (run row30328Orientation.signs 18 0x87608730763063b860b880b68073605287b086a0b0a5a0738073a6726572607272507230) = box30328_15_gram371_run0 :=
  box30328_15_gram371_run0_eq

def box30328_15_gram371 : Tree 12 := .close 18 0x87608730763063b860b880b68073605287b086a0b0a5a0738073a6726572607272507230
private theorem box30328_15_gram371_checked : box30328_15_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram369_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram371_run (by decide +kernel)

def box30328_15_gram369 : Tree 12 := .split 33 0x8073a853a8b787536052531053b7a67265723172b3a072a0a3b7b3a032a0a3b7b052b3a0b2a0a0b571a5a372b052a1b0b2a072a032a0a0b5b0a5a37272a032a02150 0 7 (125781897624851) box30328_15_gram370 box30328_15_gram371
private theorem box30328_15_gram369_checked : box30328_15_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram367_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram369_run box30328_15_gram369_left_eq box30328_15_gram369_right_eq box30328_15_gram370_checked box30328_15_gram371_checked

def box30328_15_gram367 : Tree 12 := .split 16 0xa0b5a372b052b2a032a0a0b5a372b052b2a072a03270a0b5b052b2a5b0a5ba75 0 5 (148913746987458) box30328_15_gram368 box30328_15_gram369
private theorem box30328_15_gram367_checked : box30328_15_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram366_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram367_run box30328_15_gram367_left_eq box30328_15_gram367_right_eq box30328_15_gram368_checked box30328_15_gram369_checked

private def box30328_15_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram366_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75))).map Grid.toRows)
private def box30328_15_gram372_run0 : Option (Grid 12) := box30328_15_gram372_run0Rows.map Grid.ofRows
private theorem box30328_15_gram372_run0_eq : (box30328_15_gram366_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75)) = box30328_15_gram372_run0 := by decide +kernel

private theorem box30328_15_gram372_run : box30328_15_gram366_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75) = box30328_15_gram372_run0 :=
  box30328_15_gram372_run0_eq

private def box30328_15_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram372_run0 0 0 0 5 (148913746987458) false).map Grid.toRows)
private def box30328_15_gram372_left : Option (Grid 12) := box30328_15_gram372_leftRows.map Grid.ofRows
private theorem box30328_15_gram372_left_eq : splitChild? row30328Orientation.signs box30328_15_gram372_run0 0 0 0 5 (148913746987458) false = box30328_15_gram372_left := by decide +kernel

private def box30328_15_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram372_run0 0 0 0 5 (148913746987458) true).map Grid.toRows)
private def box30328_15_gram372_right : Option (Grid 12) := box30328_15_gram372_rightRows.map Grid.ofRows
private theorem box30328_15_gram372_right_eq : splitChild? row30328Orientation.signs box30328_15_gram372_run0 0 0 0 5 (148913746987458) true = box30328_15_gram372_right := by decide +kernel

private def box30328_15_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram372_left.bind (run row30328Orientation.signs 12 0x72a0a0b571a5b052b210a1b7b0a571203120a0b5b0522150))).map Grid.toRows)
private def box30328_15_gram373_run0 : Option (Grid 12) := box30328_15_gram373_run0Rows.map Grid.ofRows
private theorem box30328_15_gram373_run0_eq : (box30328_15_gram372_left.bind (run row30328Orientation.signs 12 0x72a0a0b571a5b052b210a1b7b0a571203120a0b5b0522150)) = box30328_15_gram373_run0 := by decide +kernel

private theorem box30328_15_gram373_run : box30328_15_gram372_left.bind (run row30328Orientation.signs 12 0x72a0a0b571a5b052b210a1b7b0a571203120a0b5b0522150) = box30328_15_gram373_run0 :=
  box30328_15_gram373_run0_eq

private def box30328_15_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram373_run0 0 0 0 7 (125781897624851) false).map Grid.toRows)
private def box30328_15_gram373_left : Option (Grid 12) := box30328_15_gram373_leftRows.map Grid.ofRows
private theorem box30328_15_gram373_left_eq : splitChild? row30328Orientation.signs box30328_15_gram373_run0 0 0 0 7 (125781897624851) false = box30328_15_gram373_left := by decide +kernel

private def box30328_15_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram373_run0 0 0 0 7 (125781897624851) true).map Grid.toRows)
private def box30328_15_gram373_right : Option (Grid 12) := box30328_15_gram373_rightRows.map Grid.ofRows
private theorem box30328_15_gram373_right_eq : splitChild? row30328Orientation.signs box30328_15_gram373_run0 0 0 0 7 (125781897624851) true = box30328_15_gram373_right := by decide +kernel

private def box30328_15_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram373_left.bind (run row30328Orientation.signs 32 0x652060b880b66583b07380736073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b58675b27587656572a3723172b052b271a051b3a072a032a0a1b771a5a372a172a072b052b27172a032707120))).map Grid.toRows)
private def box30328_15_gram374_run0 : Option (Grid 12) := box30328_15_gram374_run0Rows.map Grid.ofRows
private theorem box30328_15_gram374_run0_eq : (box30328_15_gram373_left.bind (run row30328Orientation.signs 32 0x652060b880b66583b07380736073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b58675b27587656572a3723172b052b271a051b3a072a032a0a1b771a5a372a172a072b052b27172a032707120)) = box30328_15_gram374_run0 := by decide +kernel

private def box30328_15_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram374_run0.bind (run row30328Orientation.signs 11 0x652060b880b66583b073807360738653657263726072))).map Grid.toRows)
private def box30328_15_gram374_run32 : Option (Grid 12) := box30328_15_gram374_run32Rows.map Grid.ofRows
private theorem box30328_15_gram374_run32_eq : (box30328_15_gram374_run0.bind (run row30328Orientation.signs 11 0x652060b880b66583b073807360738653657263726072)) = box30328_15_gram374_run32 := by decide +kernel

private theorem box30328_15_gram374_run : box30328_15_gram373_left.bind (run row30328Orientation.signs 43 0x652060b880b66583b07380736073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b58675b27587656572a3723172b052b271a051b3a072a032a0a1b771a5a372a172a072b052b27172a032707120) = box30328_15_gram374_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x652060b880b66583b07380736073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b58675b27587656572a3723172b052b271a051b3a072a032a0a1b771a5a372a172a072b052b27172a032707120 box30328_15_gram374_run0_eq (box30328_15_gram374_run32_eq)

def box30328_15_gram374 : Tree 12 := .close 43 0x652060b880b66583b07380736073865365726372607272a032a0b370b310531063b8a0b753a7b0a7a2b58675b27587656572a3723172b052b271a051b3a072a032a0a1b771a5a372a172a072b052b27172a032707120
private theorem box30328_15_gram374_checked : box30328_15_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram373_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram374_run (by decide +kernel)

private def box30328_15_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram373_right.bind (run row30328Orientation.signs 32 0x32a77286827676858675876565838763865382536572a3726372873272a032a082508730531063b853a782b680b6a2b5b3a5b275a3723172a0726072b05272a032a0865082305320b210b0a7a07380736572a372a0726072327072307120))).map Grid.toRows)
private def box30328_15_gram375_run0 : Option (Grid 12) := box30328_15_gram375_run0Rows.map Grid.ofRows
private theorem box30328_15_gram375_run0_eq : (box30328_15_gram373_right.bind (run row30328Orientation.signs 32 0x32a77286827676858675876565838763865382536572a3726372873272a032a082508730531063b853a782b680b6a2b5b3a5b275a3723172a0726072b05272a032a0865082305320b210b0a7a07380736572a372a0726072327072307120)) = box30328_15_gram375_run0 := by decide +kernel

private def box30328_15_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram375_run0.bind (run row30328Orientation.signs 15 0x32a77286827676858675876565838763865382536572a3726372873272a0))).map Grid.toRows)
private def box30328_15_gram375_run32 : Option (Grid 12) := box30328_15_gram375_run32Rows.map Grid.ofRows
private theorem box30328_15_gram375_run32_eq : (box30328_15_gram375_run0.bind (run row30328Orientation.signs 15 0x32a77286827676858675876565838763865382536572a3726372873272a0)) = box30328_15_gram375_run32 := by decide +kernel

private theorem box30328_15_gram375_run : box30328_15_gram373_right.bind (run row30328Orientation.signs 47 0x32a77286827676858675876565838763865382536572a3726372873272a032a082508730531063b853a782b680b6a2b5b3a5b275a3723172a0726072b05272a032a0865082305320b210b0a7a07380736572a372a0726072327072307120) = box30328_15_gram375_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x32a77286827676858675876565838763865382536572a3726372873272a032a082508730531063b853a782b680b6a2b5b3a5b275a3723172a0726072b05272a032a0865082305320b210b0a7a07380736572a372a0726072327072307120 box30328_15_gram375_run0_eq (box30328_15_gram375_run32_eq)

def box30328_15_gram375 : Tree 12 := .close 47 0x32a77286827676858675876565838763865382536572a3726372873272a032a082508730531063b853a782b680b6a2b5b3a5b275a3723172a0726072b05272a032a0865082305320b210b0a7a07380736572a372a0726072327072307120
private theorem box30328_15_gram375_checked : box30328_15_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram373_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram375_run (by decide +kernel)

def box30328_15_gram373 : Tree 12 := .split 12 0x72a0a0b571a5b052b210a1b7b0a571203120a0b5b0522150 0 7 (125781897624851) box30328_15_gram374 box30328_15_gram375
private theorem box30328_15_gram373_checked : box30328_15_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram372_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram373_run box30328_15_gram373_left_eq box30328_15_gram373_right_eq box30328_15_gram374_checked box30328_15_gram375_checked

private def box30328_15_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram372_right.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b771a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b53172b052b3a0b2a032a0a0b571a5b0a5a372b052a1b0b2a072a032a07130a0b5b0a5a3723172b052b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0527120b210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_15_gram376_run0 : Option (Grid 12) := box30328_15_gram376_run0Rows.map Grid.ofRows
private theorem box30328_15_gram376_run0_eq : (box30328_15_gram372_right.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b771a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b53172b052b3a0b2a032a0a0b571a5b0a5a372b052a1b0b2a072a032a07130a0b5b0a5a3723172b052b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0527120b210a0b5b0a5b0522150)) = box30328_15_gram376_run0 := by decide +kernel

private def box30328_15_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram376_run0.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b771a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b53172b052b3a0b2a032a0a0b571a5b0a5a372b052a1b0b2a072a032a07130))).map Grid.toRows)
private def box30328_15_gram376_run32 : Option (Grid 12) := box30328_15_gram376_run32Rows.map Grid.ofRows
private theorem box30328_15_gram376_run32_eq : (box30328_15_gram376_run0.bind (run row30328Orientation.signs 32 0xa3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b771a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b53172b052b3a0b2a032a0a0b571a5b0a5a372b052a1b0b2a072a032a07130)) = box30328_15_gram376_run32 := by decide +kernel

private def box30328_15_gram376_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram376_run32.bind (run row30328Orientation.signs 29 0xa3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b771a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5a1723172b052b3a0))).map Grid.toRows)
private def box30328_15_gram376_run64 : Option (Grid 12) := box30328_15_gram376_run64Rows.map Grid.ofRows
private theorem box30328_15_gram376_run64_eq : (box30328_15_gram376_run32.bind (run row30328Orientation.signs 29 0xa3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b771a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5a1723172b052b3a0)) = box30328_15_gram376_run64 := by decide +kernel

private theorem box30328_15_gram376_run : box30328_15_gram372_right.bind (run row30328Orientation.signs 93 0xa3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b771a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b53172b052b3a0b2a032a0a0b571a5b0a5a372b052a1b0b2a072a032a07130a0b5b0a5a3723172b052b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0527120b210a0b5b0a5b0522150) = box30328_15_gram376_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0xa3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b771a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b53172b052b3a0b2a032a0a0b571a5b0a5a372b052a1b0b2a072a032a07130a0b5b0a5a3723172b052b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0527120b210a0b5b0a5b0522150 box30328_15_gram376_run0_eq (run_from_eq row30328Orientation.signs 32 29 0xa3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b771a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b53172b052b3a0b2a032a0a0b571a5b0a5a372b052a1b0b2a072a032a07130 box30328_15_gram376_run32_eq (box30328_15_gram376_run64_eq))

private def box30328_15_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram376_run64 0 0 0 7 (125781897624851) false).map Grid.toRows)
private def box30328_15_gram376_left : Option (Grid 12) := box30328_15_gram376_leftRows.map Grid.ofRows
private theorem box30328_15_gram376_left_eq : splitChild? row30328Orientation.signs box30328_15_gram376_run64 0 0 0 7 (125781897624851) false = box30328_15_gram376_left := by decide +kernel

private def box30328_15_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram376_run64 0 0 0 7 (125781897624851) true).map Grid.toRows)
private def box30328_15_gram376_right : Option (Grid 12) := box30328_15_gram376_rightRows.map Grid.ofRows
private theorem box30328_15_gram376_right_eq : splitChild? row30328Orientation.signs box30328_15_gram376_run64 0 0 0 7 (125781897624851) true = box30328_15_gram376_right := by decide +kernel

private def box30328_15_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram376_left.bind (run row30328Orientation.signs 32 0x76535382653232a0825063b853a782b680b6b073807386536572a372b05272a032a06370531063b853a7a2b58675b27587656572a3723172a0726072b27172a0))).map Grid.toRows)
private def box30328_15_gram377_run0 : Option (Grid 12) := box30328_15_gram377_run0Rows.map Grid.ofRows
private theorem box30328_15_gram377_run0_eq : (box30328_15_gram376_left.bind (run row30328Orientation.signs 32 0x76535382653232a0825063b853a782b680b6b073807386536572a372b05272a032a06370531063b853a7a2b58675b27587656572a3723172a0726072b27172a0)) = box30328_15_gram377_run0 := by decide +kernel

private theorem box30328_15_gram377_run : box30328_15_gram376_left.bind (run row30328Orientation.signs 32 0x76535382653232a0825063b853a782b680b6b073807386536572a372b05272a032a06370531063b853a7a2b58675b27587656572a3723172a0726072b27172a0) = box30328_15_gram377_run0 :=
  box30328_15_gram377_run0_eq

def box30328_15_gram377 : Tree 12 := .close 32 0x76535382653232a0825063b853a782b680b6b073807386536572a372b05272a032a06370531063b853a7a2b58675b27587656572a3723172a0726072b27172a0
private theorem box30328_15_gram377_checked : box30328_15_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram376_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram377_run (by decide +kernel)

private def box30328_15_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram376_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565837263865363727632653272a032a0531063b853a7a2b5b3a58675b2756572a372a07272a032a0317071305310a0b571a5b0a5a073a372a172317272a032a072307130))).map Grid.toRows)
private def box30328_15_gram378_run0 : Option (Grid 12) := box30328_15_gram378_run0Rows.map Grid.ofRows
private theorem box30328_15_gram378_run0_eq : (box30328_15_gram376_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565837263865363727632653272a032a0531063b853a7a2b5b3a58675b2756572a372a07272a032a0317071305310a0b571a5b0a5a073a372a172317272a032a072307130)) = box30328_15_gram378_run0 := by decide +kernel

private def box30328_15_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram378_run0.bind (run row30328Orientation.signs 7 0x327676b572b56385b26565837263))).map Grid.toRows)
private def box30328_15_gram378_run32 : Option (Grid 12) := box30328_15_gram378_run32Rows.map Grid.ofRows
private theorem box30328_15_gram378_run32_eq : (box30328_15_gram378_run0.bind (run row30328Orientation.signs 7 0x327676b572b56385b26565837263)) = box30328_15_gram378_run32 := by decide +kernel

private theorem box30328_15_gram378_run : box30328_15_gram376_right.bind (run row30328Orientation.signs 39 0x327676b572b56385b26565837263865363727632653272a032a0531063b853a7a2b5b3a58675b2756572a372a07272a032a0317071305310a0b571a5b0a5a073a372a172317272a032a072307130) = box30328_15_gram378_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x327676b572b56385b26565837263865363727632653272a032a0531063b853a7a2b5b3a58675b2756572a372a07272a032a0317071305310a0b571a5b0a5a073a372a172317272a032a072307130 box30328_15_gram378_run0_eq (box30328_15_gram378_run32_eq)

def box30328_15_gram378 : Tree 12 := .close 39 0x327676b572b56385b26565837263865363727632653272a032a0531063b853a7a2b5b3a58675b2756572a372a07272a032a0317071305310a0b571a5b0a5a073a372a172317272a032a072307130
private theorem box30328_15_gram378_checked : box30328_15_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram376_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram378_run (by decide +kernel)

def box30328_15_gram376 : Tree 12 := .split 93 0xa3b7a0b571a5b073a1723172b052b3a0b2a072a032a07130a3b771a5b073a1723172b052b3a0b2a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b571a5a1723172b052b3a0b2a072a032a07130a3b7a0b53172b052b3a0b2a032a0a0b571a5b0a5a372b052a1b0b2a072a032a07130a0b5b0a5a3723172b052b2a072a032a0a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0527120b210a0b5b0a5b0522150 0 7 (125781897624851) box30328_15_gram377 box30328_15_gram378
private theorem box30328_15_gram376_checked : box30328_15_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram372_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram376_run box30328_15_gram376_left_eq box30328_15_gram376_right_eq box30328_15_gram377_checked box30328_15_gram378_checked

def box30328_15_gram372 : Tree 12 := .split 4 0x65a7b3a787b5ba75 0 5 (148913746987458) box30328_15_gram373 box30328_15_gram376
private theorem box30328_15_gram372_checked : box30328_15_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram366_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram372_run box30328_15_gram372_left_eq box30328_15_gram372_right_eq box30328_15_gram373_checked box30328_15_gram376_checked

def box30328_15_gram366 : Tree 12 := .split 5 0x637272a03270a07272a0 5 7 (-141590663774112) box30328_15_gram367 box30328_15_gram372
private theorem box30328_15_gram366_checked : box30328_15_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram365_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram366_run box30328_15_gram366_left_eq box30328_15_gram366_right_eq box30328_15_gram367_checked box30328_15_gram372_checked

private def box30328_15_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram365_right.bind (run row30328Orientation.signs 15 0xb0766572a07272a0a072605272a0a072a850a07380736372327072507230))).map Grid.toRows)
private def box30328_15_gram379_run0 : Option (Grid 12) := box30328_15_gram379_run0Rows.map Grid.ofRows
private theorem box30328_15_gram379_run0_eq : (box30328_15_gram365_right.bind (run row30328Orientation.signs 15 0xb0766572a07272a0a072605272a0a072a850a07380736372327072507230)) = box30328_15_gram379_run0 := by decide +kernel

private theorem box30328_15_gram379_run : box30328_15_gram365_right.bind (run row30328Orientation.signs 15 0xb0766572a07272a0a072605272a0a072a850a07380736372327072507230) = box30328_15_gram379_run0 :=
  box30328_15_gram379_run0_eq

private def box30328_15_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram379_run0 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram379_left : Option (Grid 12) := box30328_15_gram379_leftRows.map Grid.ofRows
private theorem box30328_15_gram379_left_eq : splitChild? row30328Orientation.signs box30328_15_gram379_run0 0 0 5 7 (-141590663774112) false = box30328_15_gram379_left := by decide +kernel

private def box30328_15_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram379_run0 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram379_right : Option (Grid 12) := box30328_15_gram379_rightRows.map Grid.ofRows
private theorem box30328_15_gram379_right_eq : splitChild? row30328Orientation.signs box30328_15_gram379_run0 0 0 5 7 (-141590663774112) true = box30328_15_gram379_right := by decide +kernel

private def box30328_15_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram379_left.bind (run row30328Orientation.signs 30 0x85a0a86085608650a830652060b880b6a0b58073a372b052605287b086a0b2a072a032a0a8b7b2a7b0a7a0b5b0a5ba75b075a6726572a37260527250))).map Grid.toRows)
private def box30328_15_gram380_run0 : Option (Grid 12) := box30328_15_gram380_run0Rows.map Grid.ofRows
private theorem box30328_15_gram380_run0_eq : (box30328_15_gram379_left.bind (run row30328Orientation.signs 30 0x85a0a86085608650a830652060b880b6a0b58073a372b052605287b086a0b2a072a032a0a8b7b2a7b0a7a0b5b0a5ba75b075a6726572a37260527250)) = box30328_15_gram380_run0 := by decide +kernel

private theorem box30328_15_gram380_run : box30328_15_gram379_left.bind (run row30328Orientation.signs 30 0x85a0a86085608650a830652060b880b6a0b58073a372b052605287b086a0b2a072a032a0a8b7b2a7b0a7a0b5b0a5ba75b075a6726572a37260527250) = box30328_15_gram380_run0 :=
  box30328_15_gram380_run0_eq

def box30328_15_gram380 : Tree 12 := .close 30 0x85a0a86085608650a830652060b880b6a0b58073a372b052605287b086a0b2a072a032a0a8b7b2a7b0a7a0b5b0a5ba75b075a6726572a37260527250
private theorem box30328_15_gram380_checked : box30328_15_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram379_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram380_run (by decide +kernel)

private def box30328_15_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram379_right.bind (run row30328Orientation.signs 32 0x652065876073873232a06370873063b882b680b6a0b5b052605286a0b3a0b2a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a0))).map Grid.toRows)
private def box30328_15_gram381_run0 : Option (Grid 12) := box30328_15_gram381_run0Rows.map Grid.ofRows
private theorem box30328_15_gram381_run0_eq : (box30328_15_gram379_right.bind (run row30328Orientation.signs 32 0x652065876073873232a06370873063b882b680b6a0b5b052605286a0b3a0b2a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a0)) = box30328_15_gram381_run0 := by decide +kernel

private def box30328_15_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram381_run0.bind (run row30328Orientation.signs 9 0x652065876073873232a06370873063b882b6))).map Grid.toRows)
private def box30328_15_gram381_run32 : Option (Grid 12) := box30328_15_gram381_run32Rows.map Grid.ofRows
private theorem box30328_15_gram381_run32_eq : (box30328_15_gram381_run0.bind (run row30328Orientation.signs 9 0x652065876073873232a06370873063b882b6)) = box30328_15_gram381_run32 := by decide +kernel

private theorem box30328_15_gram381_run : box30328_15_gram379_right.bind (run row30328Orientation.signs 41 0x652065876073873232a06370873063b882b680b6a0b5b052605286a0b3a0b2a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a0) = box30328_15_gram381_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x652065876073873232a06370873063b882b680b6a0b5b052605286a0b3a0b2a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a0 box30328_15_gram381_run0_eq (box30328_15_gram381_run32_eq)

def box30328_15_gram381 : Tree 12 := .close 41 0x652065876073873232a06370873063b882b680b6a0b5b052605286a0b3a0b2a082508230b2a7a0b5b0a58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b0a5ba75657272a0
private theorem box30328_15_gram381_checked : box30328_15_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram379_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram381_run (by decide +kernel)

def box30328_15_gram379 : Tree 12 := .split 15 0xb0766572a07272a0a072605272a0a072a850a07380736372327072507230 5 7 (-141590663774112) box30328_15_gram380 box30328_15_gram381
private theorem box30328_15_gram379_checked : box30328_15_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram365_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram379_run box30328_15_gram379_left_eq box30328_15_gram379_right_eq box30328_15_gram380_checked box30328_15_gram381_checked

def box30328_15_gram365 : Tree 12 := .split 0 0x0 0 7 (137347822306155) box30328_15_gram366 box30328_15_gram379
theorem box30328_15_gram365_checked : box30328_15_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram347_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram365_run box30328_15_gram365_left_eq box30328_15_gram365_right_eq box30328_15_gram366_checked box30328_15_gram379_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
