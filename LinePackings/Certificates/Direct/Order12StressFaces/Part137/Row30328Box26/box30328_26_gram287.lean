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
private def box30328_26_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram267_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram287_run0 : Option (Grid 12) := box30328_26_gram287_run0Rows.map Grid.ofRows
private theorem box30328_26_gram287_run0_eq : (box30328_26_gram267_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_26_gram287_run0 := by decide +kernel

private theorem box30328_26_gram287_run : box30328_26_gram267_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_26_gram287_run0 :=
  box30328_26_gram287_run0_eq

private def box30328_26_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram287_run0 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram287_left : Option (Grid 12) := box30328_26_gram287_leftRows.map Grid.ofRows
private theorem box30328_26_gram287_left_eq : splitChild? row30328Orientation.signs box30328_26_gram287_run0 0 0 0 7 (106910469005980) false = box30328_26_gram287_left := by decide +kernel

private def box30328_26_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram287_run0 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram287_right : Option (Grid 12) := box30328_26_gram287_rightRows.map Grid.ofRows
private theorem box30328_26_gram287_right_eq : splitChild? row30328Orientation.signs box30328_26_gram287_run0 0 0 0 7 (106910469005980) true = box30328_26_gram287_right := by decide +kernel

private def box30328_26_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram287_left.bind (run row30328Orientation.signs 3 0x6372a0723270))).map Grid.toRows)
private def box30328_26_gram288_run0 : Option (Grid 12) := box30328_26_gram288_run0Rows.map Grid.ofRows
private theorem box30328_26_gram288_run0_eq : (box30328_26_gram287_left.bind (run row30328Orientation.signs 3 0x6372a0723270)) = box30328_26_gram288_run0 := by decide +kernel

private theorem box30328_26_gram288_run : box30328_26_gram287_left.bind (run row30328Orientation.signs 3 0x6372a0723270) = box30328_26_gram288_run0 :=
  box30328_26_gram288_run0_eq

private def box30328_26_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram288_run0 0 0 0 5 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram288_left : Option (Grid 12) := box30328_26_gram288_leftRows.map Grid.ofRows
private theorem box30328_26_gram288_left_eq : splitChild? row30328Orientation.signs box30328_26_gram288_run0 0 0 0 5 (129547090978453) false = box30328_26_gram288_left := by decide +kernel

private def box30328_26_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram288_run0 0 0 0 5 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram288_right : Option (Grid 12) := box30328_26_gram288_rightRows.map Grid.ofRows
private theorem box30328_26_gram288_right_eq : splitChild? row30328Orientation.signs box30328_26_gram288_run0 0 0 0 5 (129547090978453) true = box30328_26_gram288_right := by decide +kernel

private def box30328_26_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram288_left.bind (run row30328Orientation.signs 27 0x71b0b370b073b3a0b073a372a072b3a0327072b5b052b271a051721071a5a372a1723270721071a5a172a07272a071203120a0512150))).map Grid.toRows)
private def box30328_26_gram289_run0 : Option (Grid 12) := box30328_26_gram289_run0Rows.map Grid.ofRows
private theorem box30328_26_gram289_run0_eq : (box30328_26_gram288_left.bind (run row30328Orientation.signs 27 0x71b0b370b073b3a0b073a372a072b3a0327072b5b052b271a051721071a5a372a1723270721071a5a172a07272a071203120a0512150)) = box30328_26_gram289_run0 := by decide +kernel

private theorem box30328_26_gram289_run : box30328_26_gram288_left.bind (run row30328Orientation.signs 27 0x71b0b370b073b3a0b073a372a072b3a0327072b5b052b271a051721071a5a372a1723270721071a5a172a07272a071203120a0512150) = box30328_26_gram289_run0 :=
  box30328_26_gram289_run0_eq

private def box30328_26_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram289_run0 0 0 5 7 (-178210546105856) false).map Grid.toRows)
private def box30328_26_gram289_left : Option (Grid 12) := box30328_26_gram289_leftRows.map Grid.ofRows
private theorem box30328_26_gram289_left_eq : splitChild? row30328Orientation.signs box30328_26_gram289_run0 0 0 5 7 (-178210546105856) false = box30328_26_gram289_left := by decide +kernel

private def box30328_26_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram289_run0 0 0 5 7 (-178210546105856) true).map Grid.toRows)
private def box30328_26_gram289_right : Option (Grid 12) := box30328_26_gram289_rightRows.map Grid.ofRows
private theorem box30328_26_gram289_right_eq : splitChild? row30328Orientation.signs box30328_26_gram289_run0 0 0 5 7 (-178210546105856) true = box30328_26_gram289_right := by decide +kernel

private def box30328_26_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram289_left.bind (run row30328Orientation.signs 32 0x70868076768587656583807360738653538287626052873276328532653263b882b665838653653263b88253637286a08230532032108073a8538753a672a0726072317071207210a3b753b731b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_26_gram290_run0 : Option (Grid 12) := box30328_26_gram290_run0Rows.map Grid.ofRows
private theorem box30328_26_gram290_run0_eq : (box30328_26_gram289_left.bind (run row30328Orientation.signs 32 0x70868076768587656583807360738653538287626052873276328532653263b882b665838653653263b88253637286a08230532032108073a8538753a672a0726072317071207210a3b753b731b7a8b572b571a5ba75)) = box30328_26_gram290_run0 := by decide +kernel

private def box30328_26_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram290_run0.bind (run row30328Orientation.signs 11 0x70868076768587656583807360738653538287626052))).map Grid.toRows)
private def box30328_26_gram290_run32 : Option (Grid 12) := box30328_26_gram290_run32Rows.map Grid.ofRows
private theorem box30328_26_gram290_run32_eq : (box30328_26_gram290_run0.bind (run row30328Orientation.signs 11 0x70868076768587656583807360738653538287626052)) = box30328_26_gram290_run32 := by decide +kernel

private theorem box30328_26_gram290_run : box30328_26_gram289_left.bind (run row30328Orientation.signs 43 0x70868076768587656583807360738653538287626052873276328532653263b882b665838653653263b88253637286a08230532032108073a8538753a672a0726072317071207210a3b753b731b7a8b572b571a5ba75) = box30328_26_gram290_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x70868076768587656583807360738653538287626052873276328532653263b882b665838653653263b88253637286a08230532032108073a8538753a672a0726072317071207210a3b753b731b7a8b572b571a5ba75 box30328_26_gram290_run0_eq (box30328_26_gram290_run32_eq)

def box30328_26_gram290 : Tree 12 := .close 43 0x70868076768587656583807360738653538287626052873276328532653263b882b665838653653263b88253637286a08230532032108073a8538753a672a0726072317071207210a3b753b731b7a8b572b571a5ba75
private theorem box30328_26_gram290_checked : box30328_26_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram289_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram290_run (by decide +kernel)

private def box30328_26_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram289_right.bind (run row30328Orientation.signs 28 0x635263b86583865363a26372a6b065b0865053203210a2b5b275807387536072b07131707120721053b731b7a0b772b571a5ba75a1756572))).map Grid.toRows)
private def box30328_26_gram291_run0 : Option (Grid 12) := box30328_26_gram291_run0Rows.map Grid.ofRows
private theorem box30328_26_gram291_run0_eq : (box30328_26_gram289_right.bind (run row30328Orientation.signs 28 0x635263b86583865363a26372a6b065b0865053203210a2b5b275807387536072b07131707120721053b731b7a0b772b571a5ba75a1756572)) = box30328_26_gram291_run0 := by decide +kernel

private theorem box30328_26_gram291_run : box30328_26_gram289_right.bind (run row30328Orientation.signs 28 0x635263b86583865363a26372a6b065b0865053203210a2b5b275807387536072b07131707120721053b731b7a0b772b571a5ba75a1756572) = box30328_26_gram291_run0 :=
  box30328_26_gram291_run0_eq

def box30328_26_gram291 : Tree 12 := .close 28 0x635263b86583865363a26372a6b065b0865053203210a2b5b275807387536072b07131707120721053b731b7a0b772b571a5ba75a1756572
private theorem box30328_26_gram291_checked : box30328_26_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram289_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram291_run (by decide +kernel)

def box30328_26_gram289 : Tree 12 := .split 27 0x71b0b370b073b3a0b073a372a072b3a0327072b5b052b271a051721071a5a372a1723270721071a5a172a07272a071203120a0512150 5 7 (-178210546105856) box30328_26_gram290 box30328_26_gram291
private theorem box30328_26_gram289_checked : box30328_26_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram288_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram289_run box30328_26_gram289_left_eq box30328_26_gram289_right_eq box30328_26_gram290_checked box30328_26_gram291_checked

private def box30328_26_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram288_right.bind (run row30328Orientation.signs 32 0xb073a372a072b3a072a032a0a372a05172a03270312072b5a0b5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a051a1b071b072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_26_gram292_run0 : Option (Grid 12) := box30328_26_gram292_run0Rows.map Grid.ofRows
private theorem box30328_26_gram292_run0_eq : (box30328_26_gram288_right.bind (run row30328Orientation.signs 32 0xb073a372a072b3a072a032a0a372a05172a03270312072b5a0b5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a051a1b071b072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_26_gram292_run0 := by decide +kernel

private def box30328_26_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram292_run0.bind (run row30328Orientation.signs 15 0xb073a372a072b3a072a032a0a372a05172a03270312072b5a0b5a172b052))).map Grid.toRows)
private def box30328_26_gram292_run32 : Option (Grid 12) := box30328_26_gram292_run32Rows.map Grid.ofRows
private theorem box30328_26_gram292_run32_eq : (box30328_26_gram292_run0.bind (run row30328Orientation.signs 15 0xb073a372a072b3a072a032a0a372a05172a03270312072b5a0b5a172b052)) = box30328_26_gram292_run32 := by decide +kernel

private theorem box30328_26_gram292_run : box30328_26_gram288_right.bind (run row30328Orientation.signs 47 0xb073a372a072b3a072a032a0a372a05172a03270312072b5a0b5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a051a1b071b072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_26_gram292_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0xb073a372a072b3a072a032a0a372a05172a03270312072b5a0b5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a051a1b071b072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_26_gram292_run0_eq (box30328_26_gram292_run32_eq)

private def box30328_26_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram292_run32 0 0 5 7 (-178210546105856) false).map Grid.toRows)
private def box30328_26_gram292_left : Option (Grid 12) := box30328_26_gram292_leftRows.map Grid.ofRows
private theorem box30328_26_gram292_left_eq : splitChild? row30328Orientation.signs box30328_26_gram292_run32 0 0 5 7 (-178210546105856) false = box30328_26_gram292_left := by decide +kernel

private def box30328_26_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram292_run32 0 0 5 7 (-178210546105856) true).map Grid.toRows)
private def box30328_26_gram292_right : Option (Grid 12) := box30328_26_gram292_rightRows.map Grid.ofRows
private theorem box30328_26_gram292_right_eq : splitChild? row30328Orientation.signs box30328_26_gram292_run32 0 0 5 7 (-178210546105856) true = box30328_26_gram292_right := by decide +kernel

private def box30328_26_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram292_left.bind (run row30328Orientation.signs 22 0x63b886a082308073a853875332a0a3b753b7b3706370a672607271b0b3a072a0a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_26_gram293_run0 : Option (Grid 12) := box30328_26_gram293_run0Rows.map Grid.ofRows
private theorem box30328_26_gram293_run0_eq : (box30328_26_gram292_left.bind (run row30328Orientation.signs 22 0x63b886a082308073a853875332a0a3b753b7b3706370a672607271b0b3a072a0a8b572b5a0b571a5b0a5ba75)) = box30328_26_gram293_run0 := by decide +kernel

private theorem box30328_26_gram293_run : box30328_26_gram292_left.bind (run row30328Orientation.signs 22 0x63b886a082308073a853875332a0a3b753b7b3706370a672607271b0b3a072a0a8b572b5a0b571a5b0a5ba75) = box30328_26_gram293_run0 :=
  box30328_26_gram293_run0_eq

private def box30328_26_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram293_run0 0 0 0 5 (135206246471571) false).map Grid.toRows)
private def box30328_26_gram293_left : Option (Grid 12) := box30328_26_gram293_leftRows.map Grid.ofRows
private theorem box30328_26_gram293_left_eq : splitChild? row30328Orientation.signs box30328_26_gram293_run0 0 0 0 5 (135206246471571) false = box30328_26_gram293_left := by decide +kernel

private def box30328_26_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram293_run0 0 0 0 5 (135206246471571) true).map Grid.toRows)
private def box30328_26_gram293_right : Option (Grid 12) := box30328_26_gram293_rightRows.map Grid.ofRows
private theorem box30328_26_gram293_right_eq : splitChild? row30328Orientation.signs box30328_26_gram293_run0 0 0 0 5 (135206246471571) true = box30328_26_gram293_right := by decide +kernel

private def box30328_26_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram293_left.bind (run row30328Orientation.signs 23 0x80738762805272868276726386538253637287326532321063b882b6865365b065a03170b0a53172b052a0512150))).map Grid.toRows)
private def box30328_26_gram294_run0 : Option (Grid 12) := box30328_26_gram294_run0Rows.map Grid.ofRows
private theorem box30328_26_gram294_run0_eq : (box30328_26_gram293_left.bind (run row30328Orientation.signs 23 0x80738762805272868276726386538253637287326532321063b882b6865365b065a03170b0a53172b052a0512150)) = box30328_26_gram294_run0 := by decide +kernel

private theorem box30328_26_gram294_run : box30328_26_gram293_left.bind (run row30328Orientation.signs 23 0x80738762805272868276726386538253637287326532321063b882b6865365b065a03170b0a53172b052a0512150) = box30328_26_gram294_run0 :=
  box30328_26_gram294_run0_eq

def box30328_26_gram294 : Tree 12 := .close 23 0x80738762805272868276726386538253637287326532321063b882b6865365b065a03170b0a53172b052a0512150
private theorem box30328_26_gram294_checked : box30328_26_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram293_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram294_run (by decide +kernel)

private def box30328_26_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram293_right.bind (run row30328Orientation.signs 19 0x807387628052827672638653825387325310321063b882b6865365b03170b0a5317265a02150))).map Grid.toRows)
private def box30328_26_gram295_run0 : Option (Grid 12) := box30328_26_gram295_run0Rows.map Grid.ofRows
private theorem box30328_26_gram295_run0_eq : (box30328_26_gram293_right.bind (run row30328Orientation.signs 19 0x807387628052827672638653825387325310321063b882b6865365b03170b0a5317265a02150)) = box30328_26_gram295_run0 := by decide +kernel

private theorem box30328_26_gram295_run : box30328_26_gram293_right.bind (run row30328Orientation.signs 19 0x807387628052827672638653825387325310321063b882b6865365b03170b0a5317265a02150) = box30328_26_gram295_run0 :=
  box30328_26_gram295_run0_eq

def box30328_26_gram295 : Tree 12 := .close 19 0x807387628052827672638653825387325310321063b882b6865365b03170b0a5317265a02150
private theorem box30328_26_gram295_checked : box30328_26_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram293_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram295_run (by decide +kernel)

def box30328_26_gram293 : Tree 12 := .split 22 0x63b886a082308073a853875332a0a3b753b7b3706370a672607271b0b3a072a0a8b572b5a0b571a5b0a5ba75 0 5 (135206246471571) box30328_26_gram294 box30328_26_gram295
private theorem box30328_26_gram293_checked : box30328_26_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram292_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram293_run box30328_26_gram293_left_eq box30328_26_gram293_right_eq box30328_26_gram294_checked box30328_26_gram295_checked

private def box30328_26_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram292_right.bind (run row30328Orientation.signs 32 0x7063638286726052873276328250852063b882b680b665838673807363728762873272a063b882b6a2538253b07186a08230531032108073a8538753a372a072607272a032a031705310a8b753b78753a672a3723172a072b3a0a37032705310721053b731b7a0b772b571a5b0a5ba75b27171b0b3a0))).map Grid.toRows)
private def box30328_26_gram296_run0 : Option (Grid 12) := box30328_26_gram296_run0Rows.map Grid.ofRows
private theorem box30328_26_gram296_run0_eq : (box30328_26_gram292_right.bind (run row30328Orientation.signs 32 0x7063638286726052873276328250852063b882b680b665838673807363728762873272a063b882b6a2538253b07186a08230531032108073a8538753a372a072607272a032a031705310a8b753b78753a672a3723172a072b3a0a37032705310721053b731b7a0b772b571a5b0a5ba75b27171b0b3a0)) = box30328_26_gram296_run0 := by decide +kernel

private def box30328_26_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram296_run0.bind (run row30328Orientation.signs 27 0x7063638286726052873276328250852063b882b680b665838673807363728762873272a063b882b6a2538253b07186a0823053103210))).map Grid.toRows)
private def box30328_26_gram296_run32 : Option (Grid 12) := box30328_26_gram296_run32Rows.map Grid.ofRows
private theorem box30328_26_gram296_run32_eq : (box30328_26_gram296_run0.bind (run row30328Orientation.signs 27 0x7063638286726052873276328250852063b882b680b665838673807363728762873272a063b882b6a2538253b07186a0823053103210)) = box30328_26_gram296_run32 := by decide +kernel

private theorem box30328_26_gram296_run : box30328_26_gram292_right.bind (run row30328Orientation.signs 59 0x7063638286726052873276328250852063b882b680b665838673807363728762873272a063b882b6a2538253b07186a08230531032108073a8538753a372a072607272a032a031705310a8b753b78753a672a3723172a072b3a0a37032705310721053b731b7a0b772b571a5b0a5ba75b27171b0b3a0) = box30328_26_gram296_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x7063638286726052873276328250852063b882b680b665838673807363728762873272a063b882b6a2538253b07186a08230531032108073a8538753a372a072607272a032a031705310a8b753b78753a672a3723172a072b3a0a37032705310721053b731b7a0b772b571a5b0a5ba75b27171b0b3a0 box30328_26_gram296_run0_eq (box30328_26_gram296_run32_eq)

def box30328_26_gram296 : Tree 12 := .close 59 0x7063638286726052873276328250852063b882b680b665838673807363728762873272a063b882b6a2538253b07186a08230531032108073a8538753a372a072607272a032a031705310a8b753b78753a672a3723172a072b3a0a37032705310721053b731b7a0b772b571a5b0a5ba75b27171b0b3a0
private theorem box30328_26_gram296_checked : box30328_26_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram292_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram296_run (by decide +kernel)

def box30328_26_gram292 : Tree 12 := .split 47 0xb073a372a072b3a072a032a0a372a05172a03270312072b5a0b5a172b052b271a05171b072a0a0b571a5b0a5a172b052b271a051a1b071b072a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 5 7 (-178210546105856) box30328_26_gram293 box30328_26_gram296
private theorem box30328_26_gram292_checked : box30328_26_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram288_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram292_run box30328_26_gram292_left_eq box30328_26_gram292_right_eq box30328_26_gram293_checked box30328_26_gram296_checked

def box30328_26_gram288 : Tree 12 := .split 3 0x6372a0723270 0 5 (129547090978453) box30328_26_gram289 box30328_26_gram292
private theorem box30328_26_gram288_checked : box30328_26_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram287_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram288_run box30328_26_gram288_left_eq box30328_26_gram288_right_eq box30328_26_gram289_checked box30328_26_gram292_checked

private def box30328_26_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram287_right.bind (run row30328Orientation.signs 4 0x7120637232707230))).map Grid.toRows)
private def box30328_26_gram297_run0 : Option (Grid 12) := box30328_26_gram297_run0Rows.map Grid.ofRows
private theorem box30328_26_gram297_run0_eq : (box30328_26_gram287_right.bind (run row30328Orientation.signs 4 0x7120637232707230)) = box30328_26_gram297_run0 := by decide +kernel

private theorem box30328_26_gram297_run : box30328_26_gram287_right.bind (run row30328Orientation.signs 4 0x7120637232707230) = box30328_26_gram297_run0 :=
  box30328_26_gram297_run0_eq

private def box30328_26_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram297_run0 0 0 0 5 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram297_left : Option (Grid 12) := box30328_26_gram297_leftRows.map Grid.ofRows
private theorem box30328_26_gram297_left_eq : splitChild? row30328Orientation.signs box30328_26_gram297_run0 0 0 0 5 (129547090978453) false = box30328_26_gram297_left := by decide +kernel

private def box30328_26_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram297_run0 0 0 0 5 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram297_right : Option (Grid 12) := box30328_26_gram297_rightRows.map Grid.ofRows
private theorem box30328_26_gram297_right_eq : splitChild? row30328Orientation.signs box30328_26_gram297_run0 0 0 0 5 (129547090978453) true = box30328_26_gram297_right := by decide +kernel

private def box30328_26_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram297_left.bind (run row30328Orientation.signs 32 0xb3706370b250b073b052b3a0b210b073a3726072b052b271a051b3a072a032a071a5a372a172a072b052b27172a0a051a12071203120b0a5a072a051327072502150))).map Grid.toRows)
private def box30328_26_gram298_run0 : Option (Grid 12) := box30328_26_gram298_run0Rows.map Grid.ofRows
private theorem box30328_26_gram298_run0_eq : (box30328_26_gram297_left.bind (run row30328Orientation.signs 32 0xb3706370b250b073b052b3a0b210b073a3726072b052b271a051b3a072a032a071a5a372a172a072b052b27172a0a051a12071203120b0a5a072a051327072502150)) = box30328_26_gram298_run0 := by decide +kernel

private def box30328_26_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram298_run0.bind (run row30328Orientation.signs 1 0xb370))).map Grid.toRows)
private def box30328_26_gram298_run32 : Option (Grid 12) := box30328_26_gram298_run32Rows.map Grid.ofRows
private theorem box30328_26_gram298_run32_eq : (box30328_26_gram298_run0.bind (run row30328Orientation.signs 1 0xb370)) = box30328_26_gram298_run32 := by decide +kernel

private theorem box30328_26_gram298_run : box30328_26_gram297_left.bind (run row30328Orientation.signs 33 0xb3706370b250b073b052b3a0b210b073a3726072b052b271a051b3a072a032a071a5a372a172a072b052b27172a0a051a12071203120b0a5a072a051327072502150) = box30328_26_gram298_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xb3706370b250b073b052b3a0b210b073a3726072b052b271a051b3a072a032a071a5a372a172a072b052b27172a0a051a12071203120b0a5a072a051327072502150 box30328_26_gram298_run0_eq (box30328_26_gram298_run32_eq)

private def box30328_26_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram298_run32 0 0 5 7 (-178210546105856) false).map Grid.toRows)
private def box30328_26_gram298_left : Option (Grid 12) := box30328_26_gram298_leftRows.map Grid.ofRows
private theorem box30328_26_gram298_left_eq : splitChild? row30328Orientation.signs box30328_26_gram298_run32 0 0 5 7 (-178210546105856) false = box30328_26_gram298_left := by decide +kernel

private def box30328_26_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram298_run32 0 0 5 7 (-178210546105856) true).map Grid.toRows)
private def box30328_26_gram298_right : Option (Grid 12) := box30328_26_gram298_rightRows.map Grid.ofRows
private theorem box30328_26_gram298_right_eq : splitChild? row30328Orientation.signs box30328_26_gram298_run32 0 0 5 7 (-178210546105856) true = box30328_26_gram298_right := by decide +kernel

private def box30328_26_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram298_left.bind (run row30328Orientation.signs 32 0x80738052827686758765873065206073805263b882b68653825365b032a063706520607363b886a082308073a8538753a6726572a372a0726072321053b731b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_26_gram299_run0 : Option (Grid 12) := box30328_26_gram299_run0Rows.map Grid.ofRows
private theorem box30328_26_gram299_run0_eq : (box30328_26_gram298_left.bind (run row30328Orientation.signs 32 0x80738052827686758765873065206073805263b882b68653825365b032a063706520607363b886a082308073a8538753a6726572a372a0726072321053b731b7a8b572b571a5ba75)) = box30328_26_gram299_run0 := by decide +kernel

private def box30328_26_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram299_run0.bind (run row30328Orientation.signs 4 0x8073805282768675))).map Grid.toRows)
private def box30328_26_gram299_run32 : Option (Grid 12) := box30328_26_gram299_run32Rows.map Grid.ofRows
private theorem box30328_26_gram299_run32_eq : (box30328_26_gram299_run0.bind (run row30328Orientation.signs 4 0x8073805282768675)) = box30328_26_gram299_run32 := by decide +kernel

private theorem box30328_26_gram299_run : box30328_26_gram298_left.bind (run row30328Orientation.signs 36 0x80738052827686758765873065206073805263b882b68653825365b032a063706520607363b886a082308073a8538753a6726572a372a0726072321053b731b7a8b572b571a5ba75) = box30328_26_gram299_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x80738052827686758765873065206073805263b882b68653825365b032a063706520607363b886a082308073a8538753a6726572a372a0726072321053b731b7a8b572b571a5ba75 box30328_26_gram299_run0_eq (box30328_26_gram299_run32_eq)

def box30328_26_gram299 : Tree 12 := .close 36 0x80738052827686758765873065206073805263b882b68653825365b032a063706520607363b886a082308073a8538753a6726572a372a0726072321053b731b7a8b572b571a5ba75
private theorem box30328_26_gram299_checked : box30328_26_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram298_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram299_run (by decide +kernel)

private def box30328_26_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram298_right.bind (run row30328Orientation.signs 32 0x65838563865385626352653263b882b665838253637286a082305320321063b886738073a8538753a672a0726072317053107210a3b753b731b7a8b571a5ba75))).map Grid.toRows)
private def box30328_26_gram300_run0 : Option (Grid 12) := box30328_26_gram300_run0Rows.map Grid.ofRows
private theorem box30328_26_gram300_run0_eq : (box30328_26_gram298_right.bind (run row30328Orientation.signs 32 0x65838563865385626352653263b882b665838253637286a082305320321063b886738073a8538753a672a0726072317053107210a3b753b731b7a8b571a5ba75)) = box30328_26_gram300_run0 := by decide +kernel

private theorem box30328_26_gram300_run : box30328_26_gram298_right.bind (run row30328Orientation.signs 32 0x65838563865385626352653263b882b665838253637286a082305320321063b886738073a8538753a672a0726072317053107210a3b753b731b7a8b571a5ba75) = box30328_26_gram300_run0 :=
  box30328_26_gram300_run0_eq

def box30328_26_gram300 : Tree 12 := .close 32 0x65838563865385626352653263b882b665838253637286a082305320321063b886738073a8538753a672a0726072317053107210a3b753b731b7a8b571a5ba75
private theorem box30328_26_gram300_checked : box30328_26_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram298_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram300_run (by decide +kernel)

def box30328_26_gram298 : Tree 12 := .split 33 0xb3706370b250b073b052b3a0b210b073a3726072b052b271a051b3a072a032a071a5a372a172a072b052b27172a0a051a12071203120b0a5a072a051327072502150 5 7 (-178210546105856) box30328_26_gram299 box30328_26_gram300
private theorem box30328_26_gram298_checked : box30328_26_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram297_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram298_run box30328_26_gram298_left_eq box30328_26_gram298_right_eq box30328_26_gram299_checked box30328_26_gram300_checked

private def box30328_26_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram297_right.bind (run row30328Orientation.signs 32 0xb370b073b3a0a372a072b052a051a1b0b2a072a032a0a0b5b073b052a051a1b0b3a0b2a0b073a372a072b052a051b3a0b2a072a032a0b0a5a172b052a051b2a071a5b0a5a172b052a0517120a372a172a072327072502150))).map Grid.toRows)
private def box30328_26_gram301_run0 : Option (Grid 12) := box30328_26_gram301_run0Rows.map Grid.ofRows
private theorem box30328_26_gram301_run0_eq : (box30328_26_gram297_right.bind (run row30328Orientation.signs 32 0xb370b073b3a0a372a072b052a051a1b0b2a072a032a0a0b5b073b052a051a1b0b3a0b2a0b073a372a072b052a051b3a0b2a072a032a0b0a5a172b052a051b2a071a5b0a5a172b052a0517120a372a172a072327072502150)) = box30328_26_gram301_run0 := by decide +kernel

private def box30328_26_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram301_run0.bind (run row30328Orientation.signs 12 0xb370b073b3a0a372a072b052a051a1b0b2a072a032a0a0b5))).map Grid.toRows)
private def box30328_26_gram301_run32 : Option (Grid 12) := box30328_26_gram301_run32Rows.map Grid.ofRows
private theorem box30328_26_gram301_run32_eq : (box30328_26_gram301_run0.bind (run row30328Orientation.signs 12 0xb370b073b3a0a372a072b052a051a1b0b2a072a032a0a0b5)) = box30328_26_gram301_run32 := by decide +kernel

private theorem box30328_26_gram301_run : box30328_26_gram297_right.bind (run row30328Orientation.signs 44 0xb370b073b3a0a372a072b052a051a1b0b2a072a032a0a0b5b073b052a051a1b0b3a0b2a0b073a372a072b052a051b3a0b2a072a032a0b0a5a172b052a051b2a071a5b0a5a172b052a0517120a372a172a072327072502150) = box30328_26_gram301_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0xb370b073b3a0a372a072b052a051a1b0b2a072a032a0a0b5b073b052a051a1b0b3a0b2a0b073a372a072b052a051b3a0b2a072a032a0b0a5a172b052a051b2a071a5b0a5a172b052a0517120a372a172a072327072502150 box30328_26_gram301_run0_eq (box30328_26_gram301_run32_eq)

private def box30328_26_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram301_run32 0 0 5 7 (-178210546105856) false).map Grid.toRows)
private def box30328_26_gram301_left : Option (Grid 12) := box30328_26_gram301_leftRows.map Grid.ofRows
private theorem box30328_26_gram301_left_eq : splitChild? row30328Orientation.signs box30328_26_gram301_run32 0 0 5 7 (-178210546105856) false = box30328_26_gram301_left := by decide +kernel

private def box30328_26_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram301_run32 0 0 5 7 (-178210546105856) true).map Grid.toRows)
private def box30328_26_gram301_right : Option (Grid 12) := box30328_26_gram301_rightRows.map Grid.ofRows
private theorem box30328_26_gram301_right_eq : splitChild? row30328Orientation.signs box30328_26_gram301_run32 0 0 5 7 (-178210546105856) true = box30328_26_gram301_right := by decide +kernel

private def box30328_26_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram301_left.bind (run row30328Orientation.signs 32 0x2065658360738563538263707630652063b882766073865382536052873265328730321063b882b680b66583865365b086a065a06370317063b853b7a853a3723172605232a0b37086508230a8b7a0b571a5b0a5ba7580738753a67265726072537072507150))).map Grid.toRows)
private def box30328_26_gram302_run0 : Option (Grid 12) := box30328_26_gram302_run0Rows.map Grid.ofRows
private theorem box30328_26_gram302_run0_eq : (box30328_26_gram301_left.bind (run row30328Orientation.signs 32 0x2065658360738563538263707630652063b882766073865382536052873265328730321063b882b680b66583865365b086a065a06370317063b853b7a853a3723172605232a0b37086508230a8b7a0b571a5b0a5ba7580738753a67265726072537072507150)) = box30328_26_gram302_run0 := by decide +kernel

private def box30328_26_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram302_run0.bind (run row30328Orientation.signs 19 0x2065658360738563538263707630652063b882766073865382536052873265328730321063b8))).map Grid.toRows)
private def box30328_26_gram302_run32 : Option (Grid 12) := box30328_26_gram302_run32Rows.map Grid.ofRows
private theorem box30328_26_gram302_run32_eq : (box30328_26_gram302_run0.bind (run row30328Orientation.signs 19 0x2065658360738563538263707630652063b882766073865382536052873265328730321063b8)) = box30328_26_gram302_run32 := by decide +kernel

private theorem box30328_26_gram302_run : box30328_26_gram301_left.bind (run row30328Orientation.signs 51 0x2065658360738563538263707630652063b882766073865382536052873265328730321063b882b680b66583865365b086a065a06370317063b853b7a853a3723172605232a0b37086508230a8b7a0b571a5b0a5ba7580738753a67265726072537072507150) = box30328_26_gram302_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x2065658360738563538263707630652063b882766073865382536052873265328730321063b882b680b66583865365b086a065a06370317063b853b7a853a3723172605232a0b37086508230a8b7a0b571a5b0a5ba7580738753a67265726072537072507150 box30328_26_gram302_run0_eq (box30328_26_gram302_run32_eq)

def box30328_26_gram302 : Tree 12 := .close 51 0x2065658360738563538263707630652063b882766073865382536052873265328730321063b882b680b66583865365b086a065a06370317063b853b7a853a3723172605232a0b37086508230a8b7a0b571a5b0a5ba7580738753a67265726072537072507150
private theorem box30328_26_gram302_checked : box30328_26_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram301_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram302_run (by decide +kernel)

private def box30328_26_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram301_right.bind (run row30328Orientation.signs 31 0x7063605263b8658786758765873065206073805263b882b6865363b8825386a0637082308073a8538753a672607272a032a0a3b753b765a7a8b5a0b5ba75))).map Grid.toRows)
private def box30328_26_gram303_run0 : Option (Grid 12) := box30328_26_gram303_run0Rows.map Grid.ofRows
private theorem box30328_26_gram303_run0_eq : (box30328_26_gram301_right.bind (run row30328Orientation.signs 31 0x7063605263b8658786758765873065206073805263b882b6865363b8825386a0637082308073a8538753a672607272a032a0a3b753b765a7a8b5a0b5ba75)) = box30328_26_gram303_run0 := by decide +kernel

private theorem box30328_26_gram303_run : box30328_26_gram301_right.bind (run row30328Orientation.signs 31 0x7063605263b8658786758765873065206073805263b882b6865363b8825386a0637082308073a8538753a672607272a032a0a3b753b765a7a8b5a0b5ba75) = box30328_26_gram303_run0 :=
  box30328_26_gram303_run0_eq

def box30328_26_gram303 : Tree 12 := .close 31 0x7063605263b8658786758765873065206073805263b882b6865363b8825386a0637082308073a8538753a672607272a032a0a3b753b765a7a8b5a0b5ba75
private theorem box30328_26_gram303_checked : box30328_26_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram301_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram303_run (by decide +kernel)

def box30328_26_gram301 : Tree 12 := .split 44 0xb370b073b3a0a372a072b052a051a1b0b2a072a032a0a0b5b073b052a051a1b0b3a0b2a0b073a372a072b052a051b3a0b2a072a032a0b0a5a172b052a051b2a071a5b0a5a172b052a0517120a372a172a072327072502150 5 7 (-178210546105856) box30328_26_gram302 box30328_26_gram303
private theorem box30328_26_gram301_checked : box30328_26_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram297_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram301_run box30328_26_gram301_left_eq box30328_26_gram301_right_eq box30328_26_gram302_checked box30328_26_gram303_checked

def box30328_26_gram297 : Tree 12 := .split 4 0x7120637232707230 0 5 (129547090978453) box30328_26_gram298 box30328_26_gram301
private theorem box30328_26_gram297_checked : box30328_26_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram287_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram297_run box30328_26_gram297_left_eq box30328_26_gram297_right_eq box30328_26_gram298_checked box30328_26_gram301_checked

def box30328_26_gram287 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 7 (106910469005980) box30328_26_gram288 box30328_26_gram297
theorem box30328_26_gram287_checked : box30328_26_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram267_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram287_run box30328_26_gram287_left_eq box30328_26_gram287_right_eq box30328_26_gram288_checked box30328_26_gram297_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
