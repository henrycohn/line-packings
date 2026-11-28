module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram365_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram366_run0 : Option (Grid 12) := box30328_27_gram366_run0Rows.map Grid.ofRows
private theorem box30328_27_gram366_run0_eq : (box30328_27_gram365_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_27_gram366_run0 := by decide +kernel

private theorem box30328_27_gram366_run : box30328_27_gram365_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_27_gram366_run0 :=
  box30328_27_gram366_run0_eq

private def box30328_27_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram366_run0 0 0 0 5 (152481891742644) false).map Grid.toRows)
private def box30328_27_gram366_left : Option (Grid 12) := box30328_27_gram366_leftRows.map Grid.ofRows
private theorem box30328_27_gram366_left_eq : splitChild? row30328Orientation.signs box30328_27_gram366_run0 0 0 0 5 (152481891742644) false = box30328_27_gram366_left := by decide +kernel

private def box30328_27_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram366_run0 0 0 0 5 (152481891742644) true).map Grid.toRows)
private def box30328_27_gram366_right : Option (Grid 12) := box30328_27_gram366_rightRows.map Grid.ofRows
private theorem box30328_27_gram366_right_eq : splitChild? row30328Orientation.signs box30328_27_gram366_run0 0 0 0 5 (152481891742644) true = box30328_27_gram366_right := by decide +kernel

private def box30328_27_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram366_left.bind (run row30328Orientation.signs 32 0x72b571a5a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_27_gram367_run0 : Option (Grid 12) := box30328_27_gram367_run0Rows.map Grid.ofRows
private theorem box30328_27_gram367_run0_eq : (box30328_27_gram366_left.bind (run row30328Orientation.signs 32 0x72b571a5a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_27_gram367_run0 := by decide +kernel

private def box30328_27_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram367_run0.bind (run row30328Orientation.signs 32 0x72b571a5a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5))).map Grid.toRows)
private def box30328_27_gram367_run32 : Option (Grid 12) := box30328_27_gram367_run32Rows.map Grid.ofRows
private theorem box30328_27_gram367_run32_eq : (box30328_27_gram367_run0.bind (run row30328Orientation.signs 32 0x72b571a5a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5)) = box30328_27_gram367_run32 := by decide +kernel

private def box30328_27_gram367_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram367_run32.bind (run row30328Orientation.signs 6 0x72b571a5a051a1b0b2a0a0b5))).map Grid.toRows)
private def box30328_27_gram367_run64 : Option (Grid 12) := box30328_27_gram367_run64Rows.map Grid.ofRows
private theorem box30328_27_gram367_run64_eq : (box30328_27_gram367_run32.bind (run row30328Orientation.signs 6 0x72b571a5a051a1b0b2a0a0b5)) = box30328_27_gram367_run64 := by decide +kernel

private theorem box30328_27_gram367_run : box30328_27_gram366_left.bind (run row30328Orientation.signs 70 0x72b571a5a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_27_gram367_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x72b571a5a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_27_gram367_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x72b571a5a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5 box30328_27_gram367_run32_eq (box30328_27_gram367_run64_eq))

private def box30328_27_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram367_run64 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram367_left : Option (Grid 12) := box30328_27_gram367_leftRows.map Grid.ofRows
private theorem box30328_27_gram367_left_eq : splitChild? row30328Orientation.signs box30328_27_gram367_run64 0 0 0 7 (107299416468302) false = box30328_27_gram367_left := by decide +kernel

private def box30328_27_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram367_run64 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram367_right : Option (Grid 12) := box30328_27_gram367_rightRows.map Grid.ofRows
private theorem box30328_27_gram367_right_eq : splitChild? row30328Orientation.signs box30328_27_gram367_run64 0 0 0 7 (107299416468302) true = box30328_27_gram367_right := by decide +kernel

private def box30328_27_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram367_left.bind (run row30328Orientation.signs 32 0x852082767685658380735382876280528732653286b065b072a063b860b882b680b686738073a253a3726372876286a072a063b882b68673a853a253825363b8a8b7867382738073875363a2a672a3726372a07272a0b37053103210a2b5b2756072b071b3a072a03170a3723172a07271b072a0327071207210))).map Grid.toRows)
private def box30328_27_gram368_run0 : Option (Grid 12) := box30328_27_gram368_run0Rows.map Grid.ofRows
private theorem box30328_27_gram368_run0_eq : (box30328_27_gram367_left.bind (run row30328Orientation.signs 32 0x852082767685658380735382876280528732653286b065b072a063b860b882b680b686738073a253a3726372876286a072a063b882b68673a853a253825363b8a8b7867382738073875363a2a672a3726372a07272a0b37053103210a2b5b2756072b071b3a072a03170a3723172a07271b072a0327071207210)) = box30328_27_gram368_run0 := by decide +kernel

private def box30328_27_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram368_run0.bind (run row30328Orientation.signs 29 0x852082767685658380735382876280528732653286b065b072a063b860b882b680b686738073a253a3726372876286a072a063b882b68673a853))).map Grid.toRows)
private def box30328_27_gram368_run32 : Option (Grid 12) := box30328_27_gram368_run32Rows.map Grid.ofRows
private theorem box30328_27_gram368_run32_eq : (box30328_27_gram368_run0.bind (run row30328Orientation.signs 29 0x852082767685658380735382876280528732653286b065b072a063b860b882b680b686738073a253a3726372876286a072a063b882b68673a853)) = box30328_27_gram368_run32 := by decide +kernel

private theorem box30328_27_gram368_run : box30328_27_gram367_left.bind (run row30328Orientation.signs 61 0x852082767685658380735382876280528732653286b065b072a063b860b882b680b686738073a253a3726372876286a072a063b882b68673a853a253825363b8a8b7867382738073875363a2a672a3726372a07272a0b37053103210a2b5b2756072b071b3a072a03170a3723172a07271b072a0327071207210) = box30328_27_gram368_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x852082767685658380735382876280528732653286b065b072a063b860b882b680b686738073a253a3726372876286a072a063b882b68673a853a253825363b8a8b7867382738073875363a2a672a3726372a07272a0b37053103210a2b5b2756072b071b3a072a03170a3723172a07271b072a0327071207210 box30328_27_gram368_run0_eq (box30328_27_gram368_run32_eq)

def box30328_27_gram368 : Tree 12 := .close 61 0x852082767685658380735382876280528732653286b065b072a063b860b882b680b686738073a253a3726372876286a072a063b882b68673a853a253825363b8a8b7867382738073875363a2a672a3726372a07272a0b37053103210a2b5b2756072b071b3a072a03170a3723172a07271b072a0327071207210
private theorem box30328_27_gram368_checked : box30328_27_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram367_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram368_run (by decide +kernel)

private def box30328_27_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram367_right.bind (run row30328Orientation.signs 9 0xa372317232a0a37232a0a37272a032a07230))).map Grid.toRows)
private def box30328_27_gram369_run0 : Option (Grid 12) := box30328_27_gram369_run0Rows.map Grid.ofRows
private theorem box30328_27_gram369_run0_eq : (box30328_27_gram367_right.bind (run row30328Orientation.signs 9 0xa372317232a0a37232a0a37272a032a07230)) = box30328_27_gram369_run0 := by decide +kernel

private theorem box30328_27_gram369_run : box30328_27_gram367_right.bind (run row30328Orientation.signs 9 0xa372317232a0a37232a0a37272a032a07230) = box30328_27_gram369_run0 :=
  box30328_27_gram369_run0_eq

private def box30328_27_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram369_run0 0 0 5 7 (-158351945938245) false).map Grid.toRows)
private def box30328_27_gram369_left : Option (Grid 12) := box30328_27_gram369_leftRows.map Grid.ofRows
private theorem box30328_27_gram369_left_eq : splitChild? row30328Orientation.signs box30328_27_gram369_run0 0 0 5 7 (-158351945938245) false = box30328_27_gram369_left := by decide +kernel

private def box30328_27_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram369_run0 0 0 5 7 (-158351945938245) true).map Grid.toRows)
private def box30328_27_gram369_right : Option (Grid 12) := box30328_27_gram369_rightRows.map Grid.ofRows
private theorem box30328_27_gram369_right_eq : splitChild? row30328Orientation.signs box30328_27_gram369_run0 0 0 5 7 (-158351945938245) true = box30328_27_gram369_right := by decide +kernel

private def box30328_27_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram369_left.bind (run row30328Orientation.signs 32 0x70636372605263b8658786758732653272a0873063b882b680b6a2b586a08073a853875360528250823053103210a8b7a3b780738753a672657272a0b370317053b7317271b0b3a0b2a032a0a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_27_gram370_run0 : Option (Grid 12) := box30328_27_gram370_run0Rows.map Grid.ofRows
private theorem box30328_27_gram370_run0_eq : (box30328_27_gram369_left.bind (run row30328Orientation.signs 32 0x70636372605263b8658786758732653272a0873063b882b680b6a2b586a08073a853875360528250823053103210a8b7a3b780738753a672657272a0b370317053b7317271b0b3a0b2a032a0a0b571a5b0a5ba75)) = box30328_27_gram370_run0 := by decide +kernel

private def box30328_27_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram370_run0.bind (run row30328Orientation.signs 10 0x70636372605263b8658786758732653272a08730))).map Grid.toRows)
private def box30328_27_gram370_run32 : Option (Grid 12) := box30328_27_gram370_run32Rows.map Grid.ofRows
private theorem box30328_27_gram370_run32_eq : (box30328_27_gram370_run0.bind (run row30328Orientation.signs 10 0x70636372605263b8658786758732653272a08730)) = box30328_27_gram370_run32 := by decide +kernel

private theorem box30328_27_gram370_run : box30328_27_gram369_left.bind (run row30328Orientation.signs 42 0x70636372605263b8658786758732653272a0873063b882b680b6a2b586a08073a853875360528250823053103210a8b7a3b780738753a672657272a0b370317053b7317271b0b3a0b2a032a0a0b571a5b0a5ba75) = box30328_27_gram370_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x70636372605263b8658786758732653272a0873063b882b680b6a2b586a08073a853875360528250823053103210a8b7a3b780738753a672657272a0b370317053b7317271b0b3a0b2a032a0a0b571a5b0a5ba75 box30328_27_gram370_run0_eq (box30328_27_gram370_run32_eq)

def box30328_27_gram370 : Tree 12 := .close 42 0x70636372605263b8658786758732653272a0873063b882b680b6a2b586a08073a853875360528250823053103210a8b7a3b780738753a672657272a0b370317053b7317271b0b3a0b2a032a0a0b571a5b0a5ba75
private theorem box30328_27_gram370_checked : box30328_27_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram369_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram370_run (by decide +kernel)

private def box30328_27_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram369_right.bind (run row30328Orientation.signs 32 0x807387628052763263b882b686538253637286a072a05310321063b853b78073a853875386a0b370317082305310a8b7a3b753b7b0738073a8538753a6723172607271b0b3a0a3b753b765a7b3a772b5a0b5b1a571a5ba75b3a05310))).map Grid.toRows)
private def box30328_27_gram371_run0 : Option (Grid 12) := box30328_27_gram371_run0Rows.map Grid.ofRows
private theorem box30328_27_gram371_run0_eq : (box30328_27_gram369_right.bind (run row30328Orientation.signs 32 0x807387628052763263b882b686538253637286a072a05310321063b853b78073a853875386a0b370317082305310a8b7a3b753b7b0738073a8538753a6723172607271b0b3a0a3b753b765a7b3a772b5a0b5b1a571a5ba75b3a05310)) = box30328_27_gram371_run0 := by decide +kernel

private def box30328_27_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram371_run0.bind (run row30328Orientation.signs 14 0x807387628052763263b882b686538253637286a072a05310321063b8))).map Grid.toRows)
private def box30328_27_gram371_run32 : Option (Grid 12) := box30328_27_gram371_run32Rows.map Grid.ofRows
private theorem box30328_27_gram371_run32_eq : (box30328_27_gram371_run0.bind (run row30328Orientation.signs 14 0x807387628052763263b882b686538253637286a072a05310321063b8)) = box30328_27_gram371_run32 := by decide +kernel

private theorem box30328_27_gram371_run : box30328_27_gram369_right.bind (run row30328Orientation.signs 46 0x807387628052763263b882b686538253637286a072a05310321063b853b78073a853875386a0b370317082305310a8b7a3b753b7b0738073a8538753a6723172607271b0b3a0a3b753b765a7b3a772b5a0b5b1a571a5ba75b3a05310) = box30328_27_gram371_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x807387628052763263b882b686538253637286a072a05310321063b853b78073a853875386a0b370317082305310a8b7a3b753b7b0738073a8538753a6723172607271b0b3a0a3b753b765a7b3a772b5a0b5b1a571a5ba75b3a05310 box30328_27_gram371_run0_eq (box30328_27_gram371_run32_eq)

def box30328_27_gram371 : Tree 12 := .close 46 0x807387628052763263b882b686538253637286a072a05310321063b853b78073a853875386a0b370317082305310a8b7a3b753b7b0738073a8538753a6723172607271b0b3a0a3b753b765a7b3a772b5a0b5b1a571a5ba75b3a05310
private theorem box30328_27_gram371_checked : box30328_27_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram369_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram371_run (by decide +kernel)

def box30328_27_gram369 : Tree 12 := .split 9 0xa372317232a0a37232a0a37272a032a07230 5 7 (-158351945938245) box30328_27_gram370 box30328_27_gram371
private theorem box30328_27_gram369_checked : box30328_27_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram367_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram369_run box30328_27_gram369_left_eq box30328_27_gram369_right_eq box30328_27_gram370_checked box30328_27_gram371_checked

def box30328_27_gram367 : Tree 12 := .split 70 0x72b571a5a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03120a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (107299416468302) box30328_27_gram368 box30328_27_gram369
private theorem box30328_27_gram367_checked : box30328_27_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram366_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram367_run box30328_27_gram367_left_eq box30328_27_gram367_right_eq box30328_27_gram368_checked box30328_27_gram369_checked

private def box30328_27_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram366_right.bind (run row30328Orientation.signs 21 0x71a56372a1b032a072b5b052b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b052b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_27_gram372_run0 : Option (Grid 12) := box30328_27_gram372_run0Rows.map Grid.ofRows
private theorem box30328_27_gram372_run0_eq : (box30328_27_gram366_right.bind (run row30328Orientation.signs 21 0x71a56372a1b032a072b5b052b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b052b2a0a0b5b0a5b0522150)) = box30328_27_gram372_run0 := by decide +kernel

private theorem box30328_27_gram372_run : box30328_27_gram366_right.bind (run row30328Orientation.signs 21 0x71a56372a1b032a072b5b052b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b052b2a0a0b5b0a5b0522150) = box30328_27_gram372_run0 :=
  box30328_27_gram372_run0_eq

private def box30328_27_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram372_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram372_left : Option (Grid 12) := box30328_27_gram372_leftRows.map Grid.ofRows
private theorem box30328_27_gram372_left_eq : splitChild? row30328Orientation.signs box30328_27_gram372_run0 0 0 0 7 (107299416468302) false = box30328_27_gram372_left := by decide +kernel

private def box30328_27_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram372_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram372_right : Option (Grid 12) := box30328_27_gram372_rightRows.map Grid.ofRows
private theorem box30328_27_gram372_right_eq : splitChild? row30328Orientation.signs box30328_27_gram372_run0 0 0 0 7 (107299416468302) true = box30328_27_gram372_right := by decide +kernel

private def box30328_27_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram372_left.bind (run row30328Orientation.signs 14 0x3172327072a0a05171b0a0b5b0a5a172b052b27172a0a05171b0a0b5))).map Grid.toRows)
private def box30328_27_gram373_run0 : Option (Grid 12) := box30328_27_gram373_run0Rows.map Grid.ofRows
private theorem box30328_27_gram373_run0_eq : (box30328_27_gram372_left.bind (run row30328Orientation.signs 14 0x3172327072a0a05171b0a0b5b0a5a172b052b27172a0a05171b0a0b5)) = box30328_27_gram373_run0 := by decide +kernel

private theorem box30328_27_gram373_run : box30328_27_gram372_left.bind (run row30328Orientation.signs 14 0x3172327072a0a05171b0a0b5b0a5a172b052b27172a0a05171b0a0b5) = box30328_27_gram373_run0 :=
  box30328_27_gram373_run0_eq

private def box30328_27_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram373_run0 0 0 5 7 (-158351945938245) false).map Grid.toRows)
private def box30328_27_gram373_left : Option (Grid 12) := box30328_27_gram373_leftRows.map Grid.ofRows
private theorem box30328_27_gram373_left_eq : splitChild? row30328Orientation.signs box30328_27_gram373_run0 0 0 5 7 (-158351945938245) false = box30328_27_gram373_left := by decide +kernel

private def box30328_27_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram373_run0 0 0 5 7 (-158351945938245) true).map Grid.toRows)
private def box30328_27_gram373_right : Option (Grid 12) := box30328_27_gram373_rightRows.map Grid.ofRows
private theorem box30328_27_gram373_right_eq : splitChild? row30328Orientation.signs box30328_27_gram373_run0 0 0 5 7 (-158351945938245) true = box30328_27_gram373_right := by decide +kernel

private def box30328_27_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram373_left.bind (run row30328Orientation.signs 32 0x65206583607386535382637063b882b6865382536052653263b853b7b3a5867382738753b37063705310321063a2a6726572a372b05265a0b3a0b2a03170a2b5a0b5b0a531726072b052a051a1b0b2a0a3703270a2b572b5a0b5b1a571a5b0a5ba75))).map Grid.toRows)
private def box30328_27_gram374_run0 : Option (Grid 12) := box30328_27_gram374_run0Rows.map Grid.ofRows
private theorem box30328_27_gram374_run0_eq : (box30328_27_gram373_left.bind (run row30328Orientation.signs 32 0x65206583607386535382637063b882b6865382536052653263b853b7b3a5867382738753b37063705310321063a2a6726572a372b05265a0b3a0b2a03170a2b5a0b5b0a531726072b052a051a1b0b2a0a3703270a2b572b5a0b5b1a571a5b0a5ba75)) = box30328_27_gram374_run0 := by decide +kernel

private def box30328_27_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram374_run0.bind (run row30328Orientation.signs 17 0x65206583607386535382637063b882b6865382536052653263b853b7b3a586738273))).map Grid.toRows)
private def box30328_27_gram374_run32 : Option (Grid 12) := box30328_27_gram374_run32Rows.map Grid.ofRows
private theorem box30328_27_gram374_run32_eq : (box30328_27_gram374_run0.bind (run row30328Orientation.signs 17 0x65206583607386535382637063b882b6865382536052653263b853b7b3a586738273)) = box30328_27_gram374_run32 := by decide +kernel

private theorem box30328_27_gram374_run : box30328_27_gram373_left.bind (run row30328Orientation.signs 49 0x65206583607386535382637063b882b6865382536052653263b853b7b3a5867382738753b37063705310321063a2a6726572a372b05265a0b3a0b2a03170a2b5a0b5b0a531726072b052a051a1b0b2a0a3703270a2b572b5a0b5b1a571a5b0a5ba75) = box30328_27_gram374_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x65206583607386535382637063b882b6865382536052653263b853b7b3a5867382738753b37063705310321063a2a6726572a372b05265a0b3a0b2a03170a2b5a0b5b0a531726072b052a051a1b0b2a0a3703270a2b572b5a0b5b1a571a5b0a5ba75 box30328_27_gram374_run0_eq (box30328_27_gram374_run32_eq)

def box30328_27_gram374 : Tree 12 := .close 49 0x65206583607386535382637063b882b6865382536052653263b853b7b3a5867382738753b37063705310321063a2a6726572a372b05265a0b3a0b2a03170a2b5a0b5b0a531726072b052a051a1b0b2a0a3703270a2b572b5a0b5b1a571a5b0a5ba75
private theorem box30328_27_gram374_checked : box30328_27_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram373_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram374_run (by decide +kernel)

private def box30328_27_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram373_right.bind (run row30328Orientation.signs 32 0x8073876280527632853263b882b686538253653263b853b786738273875372a0b3706370b3105310321063a2a672a3726072b052b0713170b3a7a2b572b5b1a571a5ba75b275a175))).map Grid.toRows)
private def box30328_27_gram375_run0 : Option (Grid 12) := box30328_27_gram375_run0Rows.map Grid.ofRows
private theorem box30328_27_gram375_run0_eq : (box30328_27_gram373_right.bind (run row30328Orientation.signs 32 0x8073876280527632853263b882b686538253653263b853b786738273875372a0b3706370b3105310321063a2a672a3726072b052b0713170b3a7a2b572b5b1a571a5ba75b275a175)) = box30328_27_gram375_run0 := by decide +kernel

private def box30328_27_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram375_run0.bind (run row30328Orientation.signs 4 0x8073876280527632))).map Grid.toRows)
private def box30328_27_gram375_run32 : Option (Grid 12) := box30328_27_gram375_run32Rows.map Grid.ofRows
private theorem box30328_27_gram375_run32_eq : (box30328_27_gram375_run0.bind (run row30328Orientation.signs 4 0x8073876280527632)) = box30328_27_gram375_run32 := by decide +kernel

private theorem box30328_27_gram375_run : box30328_27_gram373_right.bind (run row30328Orientation.signs 36 0x8073876280527632853263b882b686538253653263b853b786738273875372a0b3706370b3105310321063a2a672a3726072b052b0713170b3a7a2b572b5b1a571a5ba75b275a175) = box30328_27_gram375_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x8073876280527632853263b882b686538253653263b853b786738273875372a0b3706370b3105310321063a2a672a3726072b052b0713170b3a7a2b572b5b1a571a5ba75b275a175 box30328_27_gram375_run0_eq (box30328_27_gram375_run32_eq)

def box30328_27_gram375 : Tree 12 := .close 36 0x8073876280527632853263b882b686538253653263b853b786738273875372a0b3706370b3105310321063a2a672a3726072b052b0713170b3a7a2b572b5b1a571a5ba75b275a175
private theorem box30328_27_gram375_checked : box30328_27_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram373_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram375_run (by decide +kernel)

def box30328_27_gram373 : Tree 12 := .split 14 0x3172327072a0a05171b0a0b5b0a5a172b052b27172a0a05171b0a0b5 5 7 (-158351945938245) box30328_27_gram374 box30328_27_gram375
private theorem box30328_27_gram373_checked : box30328_27_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram372_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram373_run box30328_27_gram373_left_eq box30328_27_gram373_right_eq box30328_27_gram374_checked box30328_27_gram375_checked

private def box30328_27_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram372_right.bind (run row30328Orientation.signs 13 0x6052a1b0b2a08230a0b580736572b052b2a072a0b0a5a0737230))).map Grid.toRows)
private def box30328_27_gram376_run0 : Option (Grid 12) := box30328_27_gram376_run0Rows.map Grid.ofRows
private theorem box30328_27_gram376_run0_eq : (box30328_27_gram372_right.bind (run row30328Orientation.signs 13 0x6052a1b0b2a08230a0b580736572b052b2a072a0b0a5a0737230)) = box30328_27_gram376_run0 := by decide +kernel

private theorem box30328_27_gram376_run : box30328_27_gram372_right.bind (run row30328Orientation.signs 13 0x6052a1b0b2a08230a0b580736572b052b2a072a0b0a5a0737230) = box30328_27_gram376_run0 :=
  box30328_27_gram376_run0_eq

private def box30328_27_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram376_run0 0 0 5 7 (-158351945938245) false).map Grid.toRows)
private def box30328_27_gram376_left : Option (Grid 12) := box30328_27_gram376_leftRows.map Grid.ofRows
private theorem box30328_27_gram376_left_eq : splitChild? row30328Orientation.signs box30328_27_gram376_run0 0 0 5 7 (-158351945938245) false = box30328_27_gram376_left := by decide +kernel

private def box30328_27_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram376_run0 0 0 5 7 (-158351945938245) true).map Grid.toRows)
private def box30328_27_gram376_right : Option (Grid 12) := box30328_27_gram376_rightRows.map Grid.ofRows
private theorem box30328_27_gram376_right_eq : splitChild? row30328Orientation.signs box30328_27_gram376_run0 0 0 5 7 (-158351945938245) true = box30328_27_gram376_right := by decide +kernel

private def box30328_27_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram376_left.bind (run row30328Orientation.signs 22 0x8073805287b082b6805286b086708250873082b680b660528670b0a5ba758273807387536572537032707250))).map Grid.toRows)
private def box30328_27_gram377_run0 : Option (Grid 12) := box30328_27_gram377_run0Rows.map Grid.ofRows
private theorem box30328_27_gram377_run0_eq : (box30328_27_gram376_left.bind (run row30328Orientation.signs 22 0x8073805287b082b6805286b086708250873082b680b660528670b0a5ba758273807387536572537032707250)) = box30328_27_gram377_run0 := by decide +kernel

private theorem box30328_27_gram377_run : box30328_27_gram376_left.bind (run row30328Orientation.signs 22 0x8073805287b082b6805286b086708250873082b680b660528670b0a5ba758273807387536572537032707250) = box30328_27_gram377_run0 :=
  box30328_27_gram377_run0_eq

def box30328_27_gram377 : Tree 12 := .close 22 0x8073805287b082b6805286b086708250873082b680b660528670b0a5ba758273807387536572537032707250
private theorem box30328_27_gram377_checked : box30328_27_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram376_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram377_run (by decide +kernel)

private def box30328_27_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram376_right.bind (run row30328Orientation.signs 32 0x506265878765607387326532873063b882b686738052b3a0637063b882b68673875363a2a372b0526052a051a1b0b3a0b2a082a072a0637053103210a2b5a0b5b1a5b0a5a8758073a85363a2a6726572a372b0526052a051a1b0b2a072a032a03170a8b7a2b5a0b5b1a56572a3723172b052a05187b0a1b071b0b2a072a032a0a37065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370))).map Grid.toRows)
private def box30328_27_gram378_run0 : Option (Grid 12) := box30328_27_gram378_run0Rows.map Grid.ofRows
private theorem box30328_27_gram378_run0_eq : (box30328_27_gram376_right.bind (run row30328Orientation.signs 32 0x506265878765607387326532873063b882b686738052b3a0637063b882b68673875363a2a372b0526052a051a1b0b3a0b2a082a072a0637053103210a2b5a0b5b1a5b0a5a8758073a85363a2a6726572a372b0526052a051a1b0b2a072a032a03170a8b7a2b5a0b5b1a56572a3723172b052a05187b0a1b071b0b2a072a032a0a37065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370)) = box30328_27_gram378_run0 := by decide +kernel

private def box30328_27_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram378_run0.bind (run row30328Orientation.signs 32 0x506265878765607387326532873063b882b686738052b3a0637063b882b68673875363a2a372b0526052a051a1b0b3a0b2a082a072a0637053103210a2b5a0b5b1a5b0a5a8758073a85363a2a6726572a372b0526052a051a1b0))).map Grid.toRows)
private def box30328_27_gram378_run32 : Option (Grid 12) := box30328_27_gram378_run32Rows.map Grid.ofRows
private theorem box30328_27_gram378_run32_eq : (box30328_27_gram378_run0.bind (run row30328Orientation.signs 32 0x506265878765607387326532873063b882b686738052b3a0637063b882b68673875363a2a372b0526052a051a1b0b3a0b2a082a072a0637053103210a2b5a0b5b1a5b0a5a8758073a85363a2a6726572a372b0526052a051a1b0)) = box30328_27_gram378_run32 := by decide +kernel

private def box30328_27_gram378_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram378_run32.bind (run row30328Orientation.signs 13 0x506265878765607387326532873063b882b686738052b3a06370))).map Grid.toRows)
private def box30328_27_gram378_run64 : Option (Grid 12) := box30328_27_gram378_run64Rows.map Grid.ofRows
private theorem box30328_27_gram378_run64_eq : (box30328_27_gram378_run32.bind (run row30328Orientation.signs 13 0x506265878765607387326532873063b882b686738052b3a06370)) = box30328_27_gram378_run64 := by decide +kernel

private theorem box30328_27_gram378_run : box30328_27_gram376_right.bind (run row30328Orientation.signs 77 0x506265878765607387326532873063b882b686738052b3a0637063b882b68673875363a2a372b0526052a051a1b0b3a0b2a082a072a0637053103210a2b5a0b5b1a5b0a5a8758073a85363a2a6726572a372b0526052a051a1b0b2a072a032a03170a8b7a2b5a0b5b1a56572a3723172b052a05187b0a1b071b0b2a072a032a0a37065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370) = box30328_27_gram378_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x506265878765607387326532873063b882b686738052b3a0637063b882b68673875363a2a372b0526052a051a1b0b3a0b2a082a072a0637053103210a2b5a0b5b1a5b0a5a8758073a85363a2a6726572a372b0526052a051a1b0b2a072a032a03170a8b7a2b5a0b5b1a56572a3723172b052a05187b0a1b071b0b2a072a032a0a37065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370 box30328_27_gram378_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x506265878765607387326532873063b882b686738052b3a0637063b882b68673875363a2a372b0526052a051a1b0b3a0b2a082a072a0637053103210a2b5a0b5b1a5b0a5a8758073a85363a2a6726572a372b0526052a051a1b0 box30328_27_gram378_run32_eq (box30328_27_gram378_run64_eq))

def box30328_27_gram378 : Tree 12 := .close 77 0x506265878765607387326532873063b882b686738052b3a0637063b882b68673875363a2a372b0526052a051a1b0b3a0b2a082a072a0637053103210a2b5a0b5b1a5b0a5a8758073a85363a2a6726572a372b0526052a051a1b0b2a072a032a03170a8b7a2b5a0b5b1a56572a3723172b052a05187b0a1b071b0b2a072a032a0a37065a7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370
private theorem box30328_27_gram378_checked : box30328_27_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram376_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram378_run (by decide +kernel)

def box30328_27_gram376 : Tree 12 := .split 13 0x6052a1b0b2a08230a0b580736572b052b2a072a0b0a5a0737230 5 7 (-158351945938245) box30328_27_gram377 box30328_27_gram378
private theorem box30328_27_gram376_checked : box30328_27_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram372_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram376_run box30328_27_gram376_left_eq box30328_27_gram376_right_eq box30328_27_gram377_checked box30328_27_gram378_checked

def box30328_27_gram372 : Tree 12 := .split 21 0x71a56372a1b032a072b5b052b2a0a0b5b0a5b052a051a1b0b2a0a370a0b5b052b2a0a0b5b0a5b0522150 0 7 (107299416468302) box30328_27_gram373 box30328_27_gram376
private theorem box30328_27_gram372_checked : box30328_27_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram366_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram372_run box30328_27_gram372_left_eq box30328_27_gram372_right_eq box30328_27_gram373_checked box30328_27_gram376_checked

def box30328_27_gram366 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (152481891742644) box30328_27_gram367 box30328_27_gram372
theorem box30328_27_gram366_checked : box30328_27_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram365_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram366_run box30328_27_gram366_left_eq box30328_27_gram366_right_eq box30328_27_gram367_checked box30328_27_gram372_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
