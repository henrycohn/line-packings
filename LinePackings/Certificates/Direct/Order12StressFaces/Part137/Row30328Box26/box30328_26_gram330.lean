module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram329_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_26_gram330_run0 : Option (Grid 12) := box30328_26_gram330_run0Rows.map Grid.ofRows
private theorem box30328_26_gram330_run0_eq : (box30328_26_gram329_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_26_gram330_run0 := by decide +kernel

private theorem box30328_26_gram330_run : box30328_26_gram329_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_26_gram330_run0 :=
  box30328_26_gram330_run0_eq

private def box30328_26_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram330_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram330_left : Option (Grid 12) := box30328_26_gram330_leftRows.map Grid.ofRows
private theorem box30328_26_gram330_left_eq : splitChild? row30328Orientation.signs box30328_26_gram330_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram330_left := by decide +kernel

private def box30328_26_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram330_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram330_right : Option (Grid 12) := box30328_26_gram330_rightRows.map Grid.ofRows
private theorem box30328_26_gram330_right_eq : splitChild? row30328Orientation.signs box30328_26_gram330_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram330_right := by decide +kernel

private def box30328_26_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram330_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75))).map Grid.toRows)
private def box30328_26_gram331_run0 : Option (Grid 12) := box30328_26_gram331_run0Rows.map Grid.ofRows
private theorem box30328_26_gram331_run0_eq : (box30328_26_gram330_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75)) = box30328_26_gram331_run0 := by decide +kernel

private theorem box30328_26_gram331_run : box30328_26_gram330_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75) = box30328_26_gram331_run0 :=
  box30328_26_gram331_run0_eq

private def box30328_26_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram331_run0 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram331_left : Option (Grid 12) := box30328_26_gram331_leftRows.map Grid.ofRows
private theorem box30328_26_gram331_left_eq : splitChild? row30328Orientation.signs box30328_26_gram331_run0 0 0 0 7 (106910469005980) false = box30328_26_gram331_left := by decide +kernel

private def box30328_26_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram331_run0 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram331_right : Option (Grid 12) := box30328_26_gram331_rightRows.map Grid.ofRows
private theorem box30328_26_gram331_right_eq : splitChild? row30328Orientation.signs box30328_26_gram331_run0 0 0 0 7 (106910469005980) true = box30328_26_gram331_right := by decide +kernel

private def box30328_26_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram331_left.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07120))).map Grid.toRows)
private def box30328_26_gram332_run0 : Option (Grid 12) := box30328_26_gram332_run0Rows.map Grid.ofRows
private theorem box30328_26_gram332_run0_eq : (box30328_26_gram331_left.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07120)) = box30328_26_gram332_run0 := by decide +kernel

private theorem box30328_26_gram332_run : box30328_26_gram331_left.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07120) = box30328_26_gram332_run0 :=
  box30328_26_gram332_run0_eq

private def box30328_26_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram332_run0 0 0 0 5 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram332_left : Option (Grid 12) := box30328_26_gram332_leftRows.map Grid.ofRows
private theorem box30328_26_gram332_left_eq : splitChild? row30328Orientation.signs box30328_26_gram332_run0 0 0 0 5 (129547090978453) false = box30328_26_gram332_left := by decide +kernel

private def box30328_26_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram332_run0 0 0 0 5 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram332_right : Option (Grid 12) := box30328_26_gram332_rightRows.map Grid.ofRows
private theorem box30328_26_gram332_right_eq : splitChild? row30328Orientation.signs box30328_26_gram332_run0 0 0 0 5 (129547090978453) true = box30328_26_gram332_right := by decide +kernel

private def box30328_26_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram332_left.bind (run row30328Orientation.signs 8 0x52707250721071a5a172712072102150))).map Grid.toRows)
private def box30328_26_gram333_run0 : Option (Grid 12) := box30328_26_gram333_run0Rows.map Grid.ofRows
private theorem box30328_26_gram333_run0_eq : (box30328_26_gram332_left.bind (run row30328Orientation.signs 8 0x52707250721071a5a172712072102150)) = box30328_26_gram333_run0 := by decide +kernel

private theorem box30328_26_gram333_run : box30328_26_gram332_left.bind (run row30328Orientation.signs 8 0x52707250721071a5a172712072102150) = box30328_26_gram333_run0 :=
  box30328_26_gram333_run0_eq

def box30328_26_gram333 : Tree 12 := .close 8 0x52707250721071a5a172712072102150
private theorem box30328_26_gram333_checked : box30328_26_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram332_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram333_run (by decide +kernel)

private def box30328_26_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram332_right.bind (run row30328Orientation.signs 32 0x60b880b6608565838673807363728762605287326532b07171b072a063b882b665838673a25382536532b07163b8b1a5a175876586738273875363a26572a3726372a07271b065a072a0b31053103210a2b5b275a072607231707210a2b572b571a5b2753172b052b271b071a0513270a120712031207210a0b772b571a5a172b052b271721071a5a17271207210b0a771a5a1722150))).map Grid.toRows)
private def box30328_26_gram334_run0 : Option (Grid 12) := box30328_26_gram334_run0Rows.map Grid.ofRows
private theorem box30328_26_gram334_run0_eq : (box30328_26_gram332_right.bind (run row30328Orientation.signs 32 0x60b880b6608565838673807363728762605287326532b07171b072a063b882b665838673a25382536532b07163b8b1a5a175876586738273875363a26572a3726372a07271b065a072a0b31053103210a2b5b275a072607231707210a2b572b571a5b2753172b052b271b071a0513270a120712031207210a0b772b571a5a172b052b271721071a5a17271207210b0a771a5a1722150)) = box30328_26_gram334_run0 := by decide +kernel

private def box30328_26_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram334_run0.bind (run row30328Orientation.signs 32 0x60b880b6608565838673807363728762605287326532b07171b072a063b882b665838673a25382536532b07163b8b1a5a175876586738273875363a26572a3726372a07271b065a072a0b31053103210a2b5b275a072))).map Grid.toRows)
private def box30328_26_gram334_run32 : Option (Grid 12) := box30328_26_gram334_run32Rows.map Grid.ofRows
private theorem box30328_26_gram334_run32_eq : (box30328_26_gram334_run0.bind (run row30328Orientation.signs 32 0x60b880b6608565838673807363728762605287326532b07171b072a063b882b665838673a25382536532b07163b8b1a5a175876586738273875363a26572a3726372a07271b065a072a0b31053103210a2b5b275a072)) = box30328_26_gram334_run32 := by decide +kernel

private def box30328_26_gram334_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram334_run32.bind (run row30328Orientation.signs 11 0x60b880b6608565838673807363728762605287326532))).map Grid.toRows)
private def box30328_26_gram334_run64 : Option (Grid 12) := box30328_26_gram334_run64Rows.map Grid.ofRows
private theorem box30328_26_gram334_run64_eq : (box30328_26_gram334_run32.bind (run row30328Orientation.signs 11 0x60b880b6608565838673807363728762605287326532)) = box30328_26_gram334_run64 := by decide +kernel

private theorem box30328_26_gram334_run : box30328_26_gram332_right.bind (run row30328Orientation.signs 75 0x60b880b6608565838673807363728762605287326532b07171b072a063b882b665838673a25382536532b07163b8b1a5a175876586738273875363a26572a3726372a07271b065a072a0b31053103210a2b5b275a072607231707210a2b572b571a5b2753172b052b271b071a0513270a120712031207210a0b772b571a5a172b052b271721071a5a17271207210b0a771a5a1722150) = box30328_26_gram334_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x60b880b6608565838673807363728762605287326532b07171b072a063b882b665838673a25382536532b07163b8b1a5a175876586738273875363a26572a3726372a07271b065a072a0b31053103210a2b5b275a072607231707210a2b572b571a5b2753172b052b271b071a0513270a120712031207210a0b772b571a5a172b052b271721071a5a17271207210b0a771a5a1722150 box30328_26_gram334_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x60b880b6608565838673807363728762605287326532b07171b072a063b882b665838673a25382536532b07163b8b1a5a175876586738273875363a26572a3726372a07271b065a072a0b31053103210a2b5b275a072 box30328_26_gram334_run32_eq (box30328_26_gram334_run64_eq))

def box30328_26_gram334 : Tree 12 := .close 75 0x60b880b6608565838673807363728762605287326532b07171b072a063b882b665838673a25382536532b07163b8b1a5a175876586738273875363a26572a3726372a07271b065a072a0b31053103210a2b5b275a072607231707210a2b572b571a5b2753172b052b271b071a0513270a120712031207210a0b772b571a5a172b052b271721071a5a17271207210b0a771a5a1722150
private theorem box30328_26_gram334_checked : box30328_26_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram332_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram334_run (by decide +kernel)

def box30328_26_gram332 : Tree 12 := .split 6 0x72a0a07272a0a07272a07120 0 5 (129547090978453) box30328_26_gram333 box30328_26_gram334
private theorem box30328_26_gram332_checked : box30328_26_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram331_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram332_run box30328_26_gram332_left_eq box30328_26_gram332_right_eq box30328_26_gram333_checked box30328_26_gram334_checked

private def box30328_26_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram331_right.bind (run row30328Orientation.signs 13 0x71a5a12072a0a07272a0a07272a0a07272a07120a07380737230))).map Grid.toRows)
private def box30328_26_gram335_run0 : Option (Grid 12) := box30328_26_gram335_run0Rows.map Grid.ofRows
private theorem box30328_26_gram335_run0_eq : (box30328_26_gram331_right.bind (run row30328Orientation.signs 13 0x71a5a12072a0a07272a0a07272a0a07272a07120a07380737230)) = box30328_26_gram335_run0 := by decide +kernel

private theorem box30328_26_gram335_run : box30328_26_gram331_right.bind (run row30328Orientation.signs 13 0x71a5a12072a0a07272a0a07272a0a07272a07120a07380737230) = box30328_26_gram335_run0 :=
  box30328_26_gram335_run0_eq

private def box30328_26_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram335_run0 0 0 0 5 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram335_left : Option (Grid 12) := box30328_26_gram335_leftRows.map Grid.ofRows
private theorem box30328_26_gram335_left_eq : splitChild? row30328Orientation.signs box30328_26_gram335_run0 0 0 0 5 (129547090978453) false = box30328_26_gram335_left := by decide +kernel

private def box30328_26_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram335_run0 0 0 0 5 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram335_right : Option (Grid 12) := box30328_26_gram335_rightRows.map Grid.ofRows
private theorem box30328_26_gram335_right_eq : splitChild? row30328Orientation.signs box30328_26_gram335_run0 0 0 0 5 (129547090978453) true = box30328_26_gram335_right := by decide +kernel

private def box30328_26_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram335_left.bind (run row30328Orientation.signs 32 0x82767683867382738753876286ba63b882b687a3a853a3728650a8b780738753a2538253637265b082305320321053b7b073b3a031706572a3723172a0726072b052b271b071a05132707210b0a7b1a571a5a175a17271203120721071a5a1722150))).map Grid.toRows)
private def box30328_26_gram336_run0 : Option (Grid 12) := box30328_26_gram336_run0Rows.map Grid.ofRows
private theorem box30328_26_gram336_run0_eq : (box30328_26_gram335_left.bind (run row30328Orientation.signs 32 0x82767683867382738753876286ba63b882b687a3a853a3728650a8b780738753a2538253637265b082305320321053b7b073b3a031706572a3723172a0726072b052b271b071a05132707210b0a7b1a571a5a175a17271203120721071a5a1722150)) = box30328_26_gram336_run0 := by decide +kernel

private def box30328_26_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram336_run0.bind (run row30328Orientation.signs 17 0x82767683867382738753876286ba63b882b687a3a853a3728650a8b780738753a253))).map Grid.toRows)
private def box30328_26_gram336_run32 : Option (Grid 12) := box30328_26_gram336_run32Rows.map Grid.ofRows
private theorem box30328_26_gram336_run32_eq : (box30328_26_gram336_run0.bind (run row30328Orientation.signs 17 0x82767683867382738753876286ba63b882b687a3a853a3728650a8b780738753a253)) = box30328_26_gram336_run32 := by decide +kernel

private theorem box30328_26_gram336_run : box30328_26_gram335_left.bind (run row30328Orientation.signs 49 0x82767683867382738753876286ba63b882b687a3a853a3728650a8b780738753a2538253637265b082305320321053b7b073b3a031706572a3723172a0726072b052b271b071a05132707210b0a7b1a571a5a175a17271203120721071a5a1722150) = box30328_26_gram336_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x82767683867382738753876286ba63b882b687a3a853a3728650a8b780738753a2538253637265b082305320321053b7b073b3a031706572a3723172a0726072b052b271b071a05132707210b0a7b1a571a5a175a17271203120721071a5a1722150 box30328_26_gram336_run0_eq (box30328_26_gram336_run32_eq)

def box30328_26_gram336 : Tree 12 := .close 49 0x82767683867382738753876286ba63b882b687a3a853a3728650a8b780738753a2538253637265b082305320321053b7b073b3a031706572a3723172a0726072b052b271b071a05132707210b0a7b1a571a5a175a17271203120721071a5a1722150
private theorem box30328_26_gram336_checked : box30328_26_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram335_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram336_run (by decide +kernel)

private def box30328_26_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram335_right.bind (run row30328Orientation.signs 32 0xb073a372a072b3a072a032a0a372b052b271a05172a032a071a5a372a172a07272a032a0a051a372a172a07272a0327071a5a172a072a051721071a5b0a5a1727120312071a5a1722150))).map Grid.toRows)
private def box30328_26_gram337_run0 : Option (Grid 12) := box30328_26_gram337_run0Rows.map Grid.ofRows
private theorem box30328_26_gram337_run0_eq : (box30328_26_gram335_right.bind (run row30328Orientation.signs 32 0xb073a372a072b3a072a032a0a372b052b271a05172a032a071a5a372a172a07272a032a0a051a372a172a07272a0327071a5a172a072a051721071a5b0a5a1727120312071a5a1722150)) = box30328_26_gram337_run0 := by decide +kernel

private def box30328_26_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram337_run0.bind (run row30328Orientation.signs 5 0xb073a372a072b3a072a0))).map Grid.toRows)
private def box30328_26_gram337_run32 : Option (Grid 12) := box30328_26_gram337_run32Rows.map Grid.ofRows
private theorem box30328_26_gram337_run32_eq : (box30328_26_gram337_run0.bind (run row30328Orientation.signs 5 0xb073a372a072b3a072a0)) = box30328_26_gram337_run32 := by decide +kernel

private theorem box30328_26_gram337_run : box30328_26_gram335_right.bind (run row30328Orientation.signs 37 0xb073a372a072b3a072a032a0a372b052b271a05172a032a071a5a372a172a07272a032a0a051a372a172a07272a0327071a5a172a072a051721071a5b0a5a1727120312071a5a1722150) = box30328_26_gram337_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xb073a372a072b3a072a032a0a372b052b271a05172a032a071a5a372a172a07272a032a0a051a372a172a07272a0327071a5a172a072a051721071a5b0a5a1727120312071a5a1722150 box30328_26_gram337_run0_eq (box30328_26_gram337_run32_eq)

private def box30328_26_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram337_run32 0 0 5 7 (-157834064921689) false).map Grid.toRows)
private def box30328_26_gram337_left : Option (Grid 12) := box30328_26_gram337_leftRows.map Grid.ofRows
private theorem box30328_26_gram337_left_eq : splitChild? row30328Orientation.signs box30328_26_gram337_run32 0 0 5 7 (-157834064921689) false = box30328_26_gram337_left := by decide +kernel

private def box30328_26_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram337_run32 0 0 5 7 (-157834064921689) true).map Grid.toRows)
private def box30328_26_gram337_right : Option (Grid 12) := box30328_26_gram337_rightRows.map Grid.ofRows
private theorem box30328_26_gram337_right_eq : splitChild? row30328Orientation.signs box30328_26_gram337_run32 0 0 5 7 (-157834064921689) true = box30328_26_gram337_right := by decide +kernel

private def box30328_26_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram337_left.bind (run row30328Orientation.signs 32 0x80b66085658380738653637287626052653272a063b882b66583a2538253637286a05310321063b8a3b78073a8538753b3703170865082305310a8b7a3b753b7b07380738753a672657231726072b3a032a053107210a3b753b7a0b765a772b571a5ba753172b271b3a032a0))).map Grid.toRows)
private def box30328_26_gram338_run0 : Option (Grid 12) := box30328_26_gram338_run0Rows.map Grid.ofRows
private theorem box30328_26_gram338_run0_eq : (box30328_26_gram337_left.bind (run row30328Orientation.signs 32 0x80b66085658380738653637287626052653272a063b882b66583a2538253637286a05310321063b8a3b78073a8538753b3703170865082305310a8b7a3b753b7b07380738753a672657231726072b3a032a053107210a3b753b7a0b765a772b571a5ba753172b271b3a032a0)) = box30328_26_gram338_run0 := by decide +kernel

private def box30328_26_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram338_run0.bind (run row30328Orientation.signs 22 0x80b66085658380738653637287626052653272a063b882b66583a2538253637286a05310321063b8a3b78073))).map Grid.toRows)
private def box30328_26_gram338_run32 : Option (Grid 12) := box30328_26_gram338_run32Rows.map Grid.ofRows
private theorem box30328_26_gram338_run32_eq : (box30328_26_gram338_run0.bind (run row30328Orientation.signs 22 0x80b66085658380738653637287626052653272a063b882b66583a2538253637286a05310321063b8a3b78073)) = box30328_26_gram338_run32 := by decide +kernel

private theorem box30328_26_gram338_run : box30328_26_gram337_left.bind (run row30328Orientation.signs 54 0x80b66085658380738653637287626052653272a063b882b66583a2538253637286a05310321063b8a3b78073a8538753b3703170865082305310a8b7a3b753b7b07380738753a672657231726072b3a032a053107210a3b753b7a0b765a772b571a5ba753172b271b3a032a0) = box30328_26_gram338_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x80b66085658380738653637287626052653272a063b882b66583a2538253637286a05310321063b8a3b78073a8538753b3703170865082305310a8b7a3b753b7b07380738753a672657231726072b3a032a053107210a3b753b7a0b765a772b571a5ba753172b271b3a032a0 box30328_26_gram338_run0_eq (box30328_26_gram338_run32_eq)

def box30328_26_gram338 : Tree 12 := .close 54 0x80b66085658380738653637287626052653272a063b882b66583a2538253637286a05310321063b8a3b78073a8538753b3703170865082305310a8b7a3b753b7b07380738753a672657231726072b3a032a053107210a3b753b7a0b765a772b571a5ba753172b271b3a032a0
private theorem box30328_26_gram338_checked : box30328_26_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram337_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram338_run (by decide +kernel)

private def box30328_26_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram337_right.bind (run row30328Orientation.signs 32 0x82b6b2656583865382536372653282305320321063b853b78673875363a2637232a0b370317053107210a3b753b731b7a0b7b3a7b0a7a2b572b5b1a571a5ba75b275b3a0))).map Grid.toRows)
private def box30328_26_gram339_run0 : Option (Grid 12) := box30328_26_gram339_run0Rows.map Grid.ofRows
private theorem box30328_26_gram339_run0_eq : (box30328_26_gram337_right.bind (run row30328Orientation.signs 32 0x82b6b2656583865382536372653282305320321063b853b78673875363a2637232a0b370317053107210a3b753b731b7a0b7b3a7b0a7a2b572b5b1a571a5ba75b275b3a0)) = box30328_26_gram339_run0 := by decide +kernel

private def box30328_26_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram339_run0.bind (run row30328Orientation.signs 2 0x82b6b265))).map Grid.toRows)
private def box30328_26_gram339_run32 : Option (Grid 12) := box30328_26_gram339_run32Rows.map Grid.ofRows
private theorem box30328_26_gram339_run32_eq : (box30328_26_gram339_run0.bind (run row30328Orientation.signs 2 0x82b6b265)) = box30328_26_gram339_run32 := by decide +kernel

private theorem box30328_26_gram339_run : box30328_26_gram337_right.bind (run row30328Orientation.signs 34 0x82b6b2656583865382536372653282305320321063b853b78673875363a2637232a0b370317053107210a3b753b731b7a0b7b3a7b0a7a2b572b5b1a571a5ba75b275b3a0) = box30328_26_gram339_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x82b6b2656583865382536372653282305320321063b853b78673875363a2637232a0b370317053107210a3b753b731b7a0b7b3a7b0a7a2b572b5b1a571a5ba75b275b3a0 box30328_26_gram339_run0_eq (box30328_26_gram339_run32_eq)

def box30328_26_gram339 : Tree 12 := .close 34 0x82b6b2656583865382536372653282305320321063b853b78673875363a2637232a0b370317053107210a3b753b731b7a0b7b3a7b0a7a2b572b5b1a571a5ba75b275b3a0
private theorem box30328_26_gram339_checked : box30328_26_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram337_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram339_run (by decide +kernel)

def box30328_26_gram337 : Tree 12 := .split 37 0xb073a372a072b3a072a032a0a372b052b271a05172a032a071a5a372a172a07272a032a0a051a372a172a07272a0327071a5a172a072a051721071a5b0a5a1727120312071a5a1722150 5 7 (-157834064921689) box30328_26_gram338 box30328_26_gram339
private theorem box30328_26_gram337_checked : box30328_26_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram335_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram337_run box30328_26_gram337_left_eq box30328_26_gram337_right_eq box30328_26_gram338_checked box30328_26_gram339_checked

def box30328_26_gram335 : Tree 12 := .split 13 0x71a5a12072a0a07272a0a07272a0a07272a07120a07380737230 0 5 (129547090978453) box30328_26_gram336 box30328_26_gram337
private theorem box30328_26_gram335_checked : box30328_26_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram331_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram335_run box30328_26_gram335_left_eq box30328_26_gram335_right_eq box30328_26_gram336_checked box30328_26_gram337_checked

def box30328_26_gram331 : Tree 12 := .split 4 0x71a5a051a1b5ba75 0 7 (106910469005980) box30328_26_gram332 box30328_26_gram335
private theorem box30328_26_gram331_checked : box30328_26_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram330_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram331_run box30328_26_gram331_left_eq box30328_26_gram331_right_eq box30328_26_gram332_checked box30328_26_gram335_checked

private def box30328_26_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram330_right.bind (run row30328Orientation.signs 32 0x72b571a5a120a0b7b2a6a672b052b2a672b5a67272a0b2a672b5a672a05172a0a120a0b7b2a6a672b05272a072b5a0b7b2a6a672b05272a0b2a6a0b5a672b05272a0a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_26_gram340_run0 : Option (Grid 12) := box30328_26_gram340_run0Rows.map Grid.ofRows
private theorem box30328_26_gram340_run0_eq : (box30328_26_gram330_right.bind (run row30328Orientation.signs 32 0x72b571a5a120a0b7b2a6a672b052b2a672b5a67272a0b2a672b5a672a05172a0a120a0b7b2a6a672b05272a072b5a0b7b2a6a672b05272a0b2a6a0b5a672b05272a0a0b5b2a5b0a5ba75)) = box30328_26_gram340_run0 := by decide +kernel

private def box30328_26_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram340_run0.bind (run row30328Orientation.signs 5 0x72b571a5a120a0b7b2a6))).map Grid.toRows)
private def box30328_26_gram340_run32 : Option (Grid 12) := box30328_26_gram340_run32Rows.map Grid.ofRows
private theorem box30328_26_gram340_run32_eq : (box30328_26_gram340_run0.bind (run row30328Orientation.signs 5 0x72b571a5a120a0b7b2a6)) = box30328_26_gram340_run32 := by decide +kernel

private theorem box30328_26_gram340_run : box30328_26_gram330_right.bind (run row30328Orientation.signs 37 0x72b571a5a120a0b7b2a6a672b052b2a672b5a67272a0b2a672b5a672a05172a0a120a0b7b2a6a672b05272a072b5a0b7b2a6a672b05272a0b2a6a0b5a672b05272a0a0b5b2a5b0a5ba75) = box30328_26_gram340_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x72b571a5a120a0b7b2a6a672b052b2a672b5a67272a0b2a672b5a672a05172a0a120a0b7b2a6a672b05272a072b5a0b7b2a6a672b05272a0b2a6a0b5a672b05272a0a0b5b2a5b0a5ba75 box30328_26_gram340_run0_eq (box30328_26_gram340_run32_eq)

private def box30328_26_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram340_run32 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram340_left : Option (Grid 12) := box30328_26_gram340_leftRows.map Grid.ofRows
private theorem box30328_26_gram340_left_eq : splitChild? row30328Orientation.signs box30328_26_gram340_run32 0 0 0 7 (106910469005980) false = box30328_26_gram340_left := by decide +kernel

private def box30328_26_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram340_run32 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram340_right : Option (Grid 12) := box30328_26_gram340_rightRows.map Grid.ofRows
private theorem box30328_26_gram340_right_eq : splitChild? row30328Orientation.signs box30328_26_gram340_run32 0 0 0 7 (106910469005980) true = box30328_26_gram340_right := by decide +kernel

private def box30328_26_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram340_left.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7b052b27171207210))).map Grid.toRows)
private def box30328_26_gram341_run0 : Option (Grid 12) := box30328_26_gram341_run0Rows.map Grid.ofRows
private theorem box30328_26_gram341_run0_eq : (box30328_26_gram340_left.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7b052b27171207210)) = box30328_26_gram341_run0 := by decide +kernel

private theorem box30328_26_gram341_run : box30328_26_gram340_left.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7b052b27171207210) = box30328_26_gram341_run0 :=
  box30328_26_gram341_run0_eq

def box30328_26_gram341 : Tree 12 := .close 9 0x70a5a075a051a120a0b7b052b27171207210
private theorem box30328_26_gram341_checked : box30328_26_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram340_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram341_run (by decide +kernel)

private def box30328_26_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram340_right.bind (run row30328Orientation.signs 32 0x765353826532321063b882b686538253657272a032a0b3706370317082305320b31063b853b731b7a2b5b1a58675b275a17580736572a37271b0b3a072a032a087656572a372b052a051a1b072a032a0b210b0a7b1a571a5a3726072a0513270a120a0b7b05272a03120b210b3a7b0a7a0736372327072307120))).map Grid.toRows)
private def box30328_26_gram342_run0 : Option (Grid 12) := box30328_26_gram342_run0Rows.map Grid.ofRows
private theorem box30328_26_gram342_run0_eq : (box30328_26_gram340_right.bind (run row30328Orientation.signs 32 0x765353826532321063b882b686538253657272a032a0b3706370317082305320b31063b853b731b7a2b5b1a58675b275a17580736572a37271b0b3a072a032a087656572a372b052a051a1b072a032a0b210b0a7b1a571a5a3726072a0513270a120a0b7b05272a03120b210b3a7b0a7a0736372327072307120)) = box30328_26_gram342_run0 := by decide +kernel

private def box30328_26_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram342_run0.bind (run row30328Orientation.signs 29 0x765353826532321063b882b686538253657272a032a0b3706370317082305320b31063b853b731b7a2b5b1a58675b275a17580736572a37271b0))).map Grid.toRows)
private def box30328_26_gram342_run32 : Option (Grid 12) := box30328_26_gram342_run32Rows.map Grid.ofRows
private theorem box30328_26_gram342_run32_eq : (box30328_26_gram342_run0.bind (run row30328Orientation.signs 29 0x765353826532321063b882b686538253657272a032a0b3706370317082305320b31063b853b731b7a2b5b1a58675b275a17580736572a37271b0)) = box30328_26_gram342_run32 := by decide +kernel

private theorem box30328_26_gram342_run : box30328_26_gram340_right.bind (run row30328Orientation.signs 61 0x765353826532321063b882b686538253657272a032a0b3706370317082305320b31063b853b731b7a2b5b1a58675b275a17580736572a37271b0b3a072a032a087656572a372b052a051a1b072a032a0b210b0a7b1a571a5a3726072a0513270a120a0b7b05272a03120b210b3a7b0a7a0736372327072307120) = box30328_26_gram342_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x765353826532321063b882b686538253657272a032a0b3706370317082305320b31063b853b731b7a2b5b1a58675b275a17580736572a37271b0b3a072a032a087656572a372b052a051a1b072a032a0b210b0a7b1a571a5a3726072a0513270a120a0b7b05272a03120b210b3a7b0a7a0736372327072307120 box30328_26_gram342_run0_eq (box30328_26_gram342_run32_eq)

def box30328_26_gram342 : Tree 12 := .close 61 0x765353826532321063b882b686538253657272a032a0b3706370317082305320b31063b853b731b7a2b5b1a58675b275a17580736572a37271b0b3a072a032a087656572a372b052a051a1b072a032a0b210b0a7b1a571a5a3726072a0513270a120a0b7b05272a03120b210b3a7b0a7a0736372327072307120
private theorem box30328_26_gram342_checked : box30328_26_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram340_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram342_run (by decide +kernel)

def box30328_26_gram340 : Tree 12 := .split 37 0x72b571a5a120a0b7b2a6a672b052b2a672b5a67272a0b2a672b5a672a05172a0a120a0b7b2a6a672b05272a072b5a0b7b2a6a672b05272a0b2a6a0b5a672b05272a0a0b5b2a5b0a5ba75 0 7 (106910469005980) box30328_26_gram341 box30328_26_gram342
private theorem box30328_26_gram340_checked : box30328_26_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram330_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram340_run box30328_26_gram340_left_eq box30328_26_gram340_right_eq box30328_26_gram341_checked box30328_26_gram342_checked

def box30328_26_gram330 : Tree 12 := .split 1 0x2150 5 7 (-147645824329605) box30328_26_gram331 box30328_26_gram340
theorem box30328_26_gram330_checked : box30328_26_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram329_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram330_run box30328_26_gram330_left_eq box30328_26_gram330_right_eq box30328_26_gram331_checked box30328_26_gram340_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
