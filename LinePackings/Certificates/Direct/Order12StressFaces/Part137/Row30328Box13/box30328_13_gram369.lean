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
private theorem box30328_13_gram369_run : box30328_13_gram315_right.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram315_right :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram315_right

private def box30328_13_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram315_right 0 0 0 7 (159931728949547) false).map Grid.toRows)
private def box30328_13_gram369_left : Option (Grid 12) := box30328_13_gram369_leftRows.map Grid.ofRows
private theorem box30328_13_gram369_left_eq : splitChild? row30328Orientation.signs box30328_13_gram315_right 0 0 0 7 (159931728949547) false = box30328_13_gram369_left := by decide +kernel

private def box30328_13_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram315_right 0 0 0 7 (159931728949547) true).map Grid.toRows)
private def box30328_13_gram369_right : Option (Grid 12) := box30328_13_gram369_rightRows.map Grid.ofRows
private theorem box30328_13_gram369_right_eq : splitChild? row30328Orientation.signs box30328_13_gram315_right 0 0 0 7 (159931728949547) true = box30328_13_gram369_right := by decide +kernel

private theorem box30328_13_gram370_run : box30328_13_gram369_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram369_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram369_left

private def box30328_13_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram369_left 0 0 5 7 (-162498837854569) false).map Grid.toRows)
private def box30328_13_gram370_left : Option (Grid 12) := box30328_13_gram370_leftRows.map Grid.ofRows
private theorem box30328_13_gram370_left_eq : splitChild? row30328Orientation.signs box30328_13_gram369_left 0 0 5 7 (-162498837854569) false = box30328_13_gram370_left := by decide +kernel

private def box30328_13_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram369_left 0 0 5 7 (-162498837854569) true).map Grid.toRows)
private def box30328_13_gram370_right : Option (Grid 12) := box30328_13_gram370_rightRows.map Grid.ofRows
private theorem box30328_13_gram370_right_eq : splitChild? row30328Orientation.signs box30328_13_gram369_left 0 0 5 7 (-162498837854569) true = box30328_13_gram370_right := by decide +kernel

private def box30328_13_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram370_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram371_run0 : Option (Grid 12) := box30328_13_gram371_run0Rows.map Grid.ofRows
private theorem box30328_13_gram371_run0_eq : (box30328_13_gram370_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram371_run0 := by decide +kernel

private theorem box30328_13_gram371_run : box30328_13_gram370_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram371_run0 :=
  box30328_13_gram371_run0_eq

def box30328_13_gram371 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram371_checked : box30328_13_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram370_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram371_run (by decide +kernel)

private def box30328_13_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram370_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_13_gram372_run0 : Option (Grid 12) := box30328_13_gram372_run0Rows.map Grid.ofRows
private theorem box30328_13_gram372_run0_eq : (box30328_13_gram370_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_13_gram372_run0 := by decide +kernel

private theorem box30328_13_gram372_run : box30328_13_gram370_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_13_gram372_run0 :=
  box30328_13_gram372_run0_eq

private def box30328_13_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram372_run0 0 0 0 5 (183152831718295) false).map Grid.toRows)
private def box30328_13_gram372_left : Option (Grid 12) := box30328_13_gram372_leftRows.map Grid.ofRows
private theorem box30328_13_gram372_left_eq : splitChild? row30328Orientation.signs box30328_13_gram372_run0 0 0 0 5 (183152831718295) false = box30328_13_gram372_left := by decide +kernel

private def box30328_13_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram372_run0 0 0 0 5 (183152831718295) true).map Grid.toRows)
private def box30328_13_gram372_right : Option (Grid 12) := box30328_13_gram372_rightRows.map Grid.ofRows
private theorem box30328_13_gram372_right_eq : splitChild? row30328Orientation.signs box30328_13_gram372_run0 0 0 0 5 (183152831718295) true = box30328_13_gram372_right := by decide +kernel

private def box30328_13_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram372_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0a72150))).map Grid.toRows)
private def box30328_13_gram373_run0 : Option (Grid 12) := box30328_13_gram373_run0Rows.map Grid.ofRows
private theorem box30328_13_gram373_run0_eq : (box30328_13_gram372_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0a72150)) = box30328_13_gram373_run0 := by decide +kernel

private theorem box30328_13_gram373_run : box30328_13_gram372_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0a72150) = box30328_13_gram373_run0 :=
  box30328_13_gram373_run0_eq

private def box30328_13_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram373_run0 0 0 0 7 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram373_left : Option (Grid 12) := box30328_13_gram373_leftRows.map Grid.ofRows
private theorem box30328_13_gram373_left_eq : splitChild? row30328Orientation.signs box30328_13_gram373_run0 0 0 0 7 (136710626180799) false = box30328_13_gram373_left := by decide +kernel

private def box30328_13_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram373_run0 0 0 0 7 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram373_right : Option (Grid 12) := box30328_13_gram373_rightRows.map Grid.ofRows
private theorem box30328_13_gram373_right_eq : splitChild? row30328Orientation.signs box30328_13_gram373_run0 0 0 0 7 (136710626180799) true = box30328_13_gram373_right := by decide +kernel

private def box30328_13_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram373_left.bind (run row30328Orientation.signs 4 0xa37272a03270b0a7))).map Grid.toRows)
private def box30328_13_gram374_run0 : Option (Grid 12) := box30328_13_gram374_run0Rows.map Grid.ofRows
private theorem box30328_13_gram374_run0_eq : (box30328_13_gram373_left.bind (run row30328Orientation.signs 4 0xa37272a03270b0a7)) = box30328_13_gram374_run0 := by decide +kernel

private theorem box30328_13_gram374_run : box30328_13_gram373_left.bind (run row30328Orientation.signs 4 0xa37272a03270b0a7) = box30328_13_gram374_run0 :=
  box30328_13_gram374_run0_eq

private def box30328_13_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram374_run0 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram374_left : Option (Grid 12) := box30328_13_gram374_leftRows.map Grid.ofRows
private theorem box30328_13_gram374_left_eq : splitChild? row30328Orientation.signs box30328_13_gram374_run0 0 0 5 7 (-140561289538332) false = box30328_13_gram374_left := by decide +kernel

private def box30328_13_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram374_run0 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram374_right : Option (Grid 12) := box30328_13_gram374_rightRows.map Grid.ofRows
private theorem box30328_13_gram374_right_eq : splitChild? row30328Orientation.signs box30328_13_gram374_run0 0 0 5 7 (-140561289538332) true = box30328_13_gram374_right := by decide +kernel

private def box30328_13_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram374_left.bind (run row30328Orientation.signs 32 0x853232a0852053108276a2b5807382538672a3728052873287b0b2a032a0317087307130531082b6a2b572b5a0b586738253a37263723172b052805287b0b2a032a0531063b882b6a2b572b5a0b58253b3a2a3723172b05286a0b2a032a082507130531053b7a2b572b5a0b571a58073a853b3a2a672a37231726072b052a8b087b0a1b0b2a072a032a08230a8b7a2b5a0b571a58073a372b05287b0a1b0b2a072a032a0b0a7a0b5b0a5ba75b075a3725370327072507150))).map Grid.toRows)
private def box30328_13_gram375_run0 : Option (Grid 12) := box30328_13_gram375_run0Rows.map Grid.ofRows
private theorem box30328_13_gram375_run0_eq : (box30328_13_gram374_left.bind (run row30328Orientation.signs 32 0x853232a0852053108276a2b5807382538672a3728052873287b0b2a032a0317087307130531082b6a2b572b5a0b586738253a37263723172b052805287b0b2a032a0531063b882b6a2b572b5a0b58253b3a2a3723172b05286a0b2a032a082507130531053b7a2b572b5a0b571a58073a853b3a2a672a37231726072b052a8b087b0a1b0b2a072a032a08230a8b7a2b5a0b571a58073a372b05287b0a1b0b2a072a032a0b0a7a0b5b0a5ba75b075a3725370327072507150)) = box30328_13_gram375_run0 := by decide +kernel

private def box30328_13_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram375_run0.bind (run row30328Orientation.signs 32 0x853232a0852053108276a2b5807382538672a3728052873287b0b2a032a0317087307130531082b6a2b572b5a0b586738253a37263723172b052805287b0b2a032a0531063b882b6a2b572b5a0b58253b3a2a3723172b05286a0b2a032a082507130531053b7a2b572b5a0b571a58073a853b3a2a672a372))).map Grid.toRows)
private def box30328_13_gram375_run32 : Option (Grid 12) := box30328_13_gram375_run32Rows.map Grid.ofRows
private theorem box30328_13_gram375_run32_eq : (box30328_13_gram375_run0.bind (run row30328Orientation.signs 32 0x853232a0852053108276a2b5807382538672a3728052873287b0b2a032a0317087307130531082b6a2b572b5a0b586738253a37263723172b052805287b0b2a032a0531063b882b6a2b572b5a0b58253b3a2a3723172b05286a0b2a032a082507130531053b7a2b572b5a0b571a58073a853b3a2a672a372)) = box30328_13_gram375_run32 := by decide +kernel

private def box30328_13_gram375_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram375_run32.bind (run row30328Orientation.signs 28 0x853232a0852053108276a2b5807382538672a3728052873287b0b2a032a0317087307130531082b6a2b572b5a0b586738253a37263723172))).map Grid.toRows)
private def box30328_13_gram375_run64 : Option (Grid 12) := box30328_13_gram375_run64Rows.map Grid.ofRows
private theorem box30328_13_gram375_run64_eq : (box30328_13_gram375_run32.bind (run row30328Orientation.signs 28 0x853232a0852053108276a2b5807382538672a3728052873287b0b2a032a0317087307130531082b6a2b572b5a0b586738253a37263723172)) = box30328_13_gram375_run64 := by decide +kernel

private theorem box30328_13_gram375_run : box30328_13_gram374_left.bind (run row30328Orientation.signs 92 0x853232a0852053108276a2b5807382538672a3728052873287b0b2a032a0317087307130531082b6a2b572b5a0b586738253a37263723172b052805287b0b2a032a0531063b882b6a2b572b5a0b58253b3a2a3723172b05286a0b2a032a082507130531053b7a2b572b5a0b571a58073a853b3a2a672a37231726072b052a8b087b0a1b0b2a072a032a08230a8b7a2b5a0b571a58073a372b05287b0a1b0b2a072a032a0b0a7a0b5b0a5ba75b075a3725370327072507150) = box30328_13_gram375_run64 :=
  run_from_eq row30328Orientation.signs 32 60 0x853232a0852053108276a2b5807382538672a3728052873287b0b2a032a0317087307130531082b6a2b572b5a0b586738253a37263723172b052805287b0b2a032a0531063b882b6a2b572b5a0b58253b3a2a3723172b05286a0b2a032a082507130531053b7a2b572b5a0b571a58073a853b3a2a672a37231726072b052a8b087b0a1b0b2a072a032a08230a8b7a2b5a0b571a58073a372b05287b0a1b0b2a072a032a0b0a7a0b5b0a5ba75b075a3725370327072507150 box30328_13_gram375_run0_eq (run_from_eq row30328Orientation.signs 32 28 0x853232a0852053108276a2b5807382538672a3728052873287b0b2a032a0317087307130531082b6a2b572b5a0b586738253a37263723172b052805287b0b2a032a0531063b882b6a2b572b5a0b58253b3a2a3723172b05286a0b2a032a082507130531053b7a2b572b5a0b571a58073a853b3a2a672a372 box30328_13_gram375_run32_eq (box30328_13_gram375_run64_eq))

def box30328_13_gram375 : Tree 12 := .close 92 0x853232a0852053108276a2b5807382538672a3728052873287b0b2a032a0317087307130531082b6a2b572b5a0b586738253a37263723172b052805287b0b2a032a0531063b882b6a2b572b5a0b58253b3a2a3723172b05286a0b2a032a082507130531053b7a2b572b5a0b571a58073a853b3a2a672a37231726072b052a8b087b0a1b0b2a072a032a08230a8b7a2b5a0b571a58073a372b05287b0a1b0b2a072a032a0b0a7a0b5b0a5ba75b075a3725370327072507150
private theorem box30328_13_gram375_checked : box30328_13_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram374_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram375_run (by decide +kernel)

private def box30328_13_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram374_right.bind (run row30328Orientation.signs 32 0x63b882b6a0b58673a37263b88673637272a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a1758673a3726372b052b2a072a032a031707130b31063b8a2b5a0b5b1a571a5b0a5a1758673b3a2a372637232a03170713063b871a5b3a2a372a1723172b052b2a072a032a07130a2b571a5a372a1723172b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_13_gram376_run0 : Option (Grid 12) := box30328_13_gram376_run0Rows.map Grid.ofRows
private theorem box30328_13_gram376_run0_eq : (box30328_13_gram374_right.bind (run row30328Orientation.signs 32 0x63b882b6a0b58673a37263b88673637272a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a1758673a3726372b052b2a072a032a031707130b31063b8a2b5a0b5b1a571a5b0a5a1758673b3a2a372637232a03170713063b871a5b3a2a372a1723172b052b2a072a032a07130a2b571a5a372a1723172b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75)) = box30328_13_gram376_run0 := by decide +kernel

private def box30328_13_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram376_run0.bind (run row30328Orientation.signs 32 0x63b882b6a0b58673a37263b88673637272a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a1758673a3726372b052b2a072a032a031707130b31063b8a2b5a0b5b1a571a5b0a5a1758673b3a2a372637232a03170713063b871a5b3a2a372a1723172b052b2a072a032a07130a2b571a5a372a1723172b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052a1b0))).map Grid.toRows)
private def box30328_13_gram376_run32 : Option (Grid 12) := box30328_13_gram376_run32Rows.map Grid.ofRows
private theorem box30328_13_gram376_run32_eq : (box30328_13_gram376_run0.bind (run row30328Orientation.signs 32 0x63b882b6a0b58673a37263b88673637272a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a1758673a3726372b052b2a072a032a031707130b31063b8a2b5a0b5b1a571a5b0a5a1758673b3a2a372637232a03170713063b871a5b3a2a372a1723172b052b2a072a032a07130a2b571a5a372a1723172b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052a1b0)) = box30328_13_gram376_run32 := by decide +kernel

private def box30328_13_gram376_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram376_run32.bind (run row30328Orientation.signs 32 0x63b882b6a0b58673a37263b88673637272a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a1758673a3726372b052b2a072a032a031707130b31063b8a2b5a0b5b1a571a5b0a5a1758673b3a2a3726372))).map Grid.toRows)
private def box30328_13_gram376_run64 : Option (Grid 12) := box30328_13_gram376_run64Rows.map Grid.ofRows
private theorem box30328_13_gram376_run64_eq : (box30328_13_gram376_run32.bind (run row30328Orientation.signs 32 0x63b882b6a0b58673a37263b88673637272a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a1758673a3726372b052b2a072a032a031707130b31063b8a2b5a0b5b1a571a5b0a5a1758673b3a2a3726372)) = box30328_13_gram376_run64 := by decide +kernel

private def box30328_13_gram376_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram376_run64.bind (run row30328Orientation.signs 18 0x63b882b6a0b58673a37263b88673637272a032a0b31063b8a2b58673a37263b886736372))).map Grid.toRows)
private def box30328_13_gram376_run96 : Option (Grid 12) := box30328_13_gram376_run96Rows.map Grid.ofRows
private theorem box30328_13_gram376_run96_eq : (box30328_13_gram376_run64.bind (run row30328Orientation.signs 18 0x63b882b6a0b58673a37263b88673637272a032a0b31063b8a2b58673a37263b886736372)) = box30328_13_gram376_run96 := by decide +kernel

private theorem box30328_13_gram376_run : box30328_13_gram374_right.bind (run row30328Orientation.signs 114 0x63b882b6a0b58673a37263b88673637272a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a1758673a3726372b052b2a072a032a031707130b31063b8a2b5a0b5b1a571a5b0a5a1758673b3a2a372637232a03170713063b871a5b3a2a372a1723172b052b2a072a032a07130a2b571a5a372a1723172b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75) = box30328_13_gram376_run96 :=
  run_from_eq row30328Orientation.signs 32 82 0x63b882b6a0b58673a37263b88673637272a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a1758673a3726372b052b2a072a032a031707130b31063b8a2b5a0b5b1a571a5b0a5a1758673b3a2a372637232a03170713063b871a5b3a2a372a1723172b052b2a072a032a07130a2b571a5a372a1723172b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75 box30328_13_gram376_run0_eq (run_from_eq row30328Orientation.signs 32 50 0x63b882b6a0b58673a37263b88673637272a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a1758673a3726372b052b2a072a032a031707130b31063b8a2b5a0b5b1a571a5b0a5a1758673b3a2a372637232a03170713063b871a5b3a2a372a1723172b052b2a072a032a07130a2b571a5a372a1723172b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052a1b0 box30328_13_gram376_run32_eq (run_from_eq row30328Orientation.signs 32 18 0x63b882b6a0b58673a37263b88673637272a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a1758673a3726372b052b2a072a032a031707130b31063b8a2b5a0b5b1a571a5b0a5a1758673b3a2a3726372 box30328_13_gram376_run64_eq (box30328_13_gram376_run96_eq)))

private def box30328_13_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram376_run96 0 0 0 5 (171542280333921) false).map Grid.toRows)
private def box30328_13_gram376_left : Option (Grid 12) := box30328_13_gram376_leftRows.map Grid.ofRows
private theorem box30328_13_gram376_left_eq : splitChild? row30328Orientation.signs box30328_13_gram376_run96 0 0 0 5 (171542280333921) false = box30328_13_gram376_left := by decide +kernel

private def box30328_13_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram376_run96 0 0 0 5 (171542280333921) true).map Grid.toRows)
private def box30328_13_gram376_right : Option (Grid 12) := box30328_13_gram376_rightRows.map Grid.ofRows
private theorem box30328_13_gram376_right_eq : splitChild? row30328Orientation.signs box30328_13_gram376_run96 0 0 0 5 (171542280333921) true = box30328_13_gram376_right := by decide +kernel

private def box30328_13_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram376_left.bind (run row30328Orientation.signs 32 0x8073876280527632853272a032a063b8a3b753b782b6a2b5a0b586758765b0738253b0526532b2a032a087306520b31063b8a2b5a0b5b0a586736073a3726372b352b05280526052b27172a032a08250215082305310))).map Grid.toRows)
private def box30328_13_gram377_run0 : Option (Grid 12) := box30328_13_gram377_run0Rows.map Grid.ofRows
private theorem box30328_13_gram377_run0_eq : (box30328_13_gram376_left.bind (run row30328Orientation.signs 32 0x8073876280527632853272a032a063b8a3b753b782b6a2b5a0b586758765b0738253b0526532b2a032a087306520b31063b8a2b5a0b5b0a586736073a3726372b352b05280526052b27172a032a08250215082305310)) = box30328_13_gram377_run0 := by decide +kernel

private def box30328_13_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram377_run0.bind (run row30328Orientation.signs 11 0x8073876280527632853272a032a063b8a3b753b782b6))).map Grid.toRows)
private def box30328_13_gram377_run32 : Option (Grid 12) := box30328_13_gram377_run32Rows.map Grid.ofRows
private theorem box30328_13_gram377_run32_eq : (box30328_13_gram377_run0.bind (run row30328Orientation.signs 11 0x8073876280527632853272a032a063b8a3b753b782b6)) = box30328_13_gram377_run32 := by decide +kernel

private theorem box30328_13_gram377_run : box30328_13_gram376_left.bind (run row30328Orientation.signs 43 0x8073876280527632853272a032a063b8a3b753b782b6a2b5a0b586758765b0738253b0526532b2a032a087306520b31063b8a2b5a0b5b0a586736073a3726372b352b05280526052b27172a032a08250215082305310) = box30328_13_gram377_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x8073876280527632853272a032a063b8a3b753b782b6a2b5a0b586758765b0738253b0526532b2a032a087306520b31063b8a2b5a0b5b0a586736073a3726372b352b05280526052b27172a032a08250215082305310 box30328_13_gram377_run0_eq (box30328_13_gram377_run32_eq)

def box30328_13_gram377 : Tree 12 := .close 43 0x8073876280527632853272a032a063b8a3b753b782b6a2b5a0b586758765b0738253b0526532b2a032a087306520b31063b8a2b5a0b5b0a586736073a3726372b352b05280526052b27172a032a08250215082305310
private theorem box30328_13_gram377_checked : box30328_13_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram376_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram377_run (by decide +kernel)

private def box30328_13_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram376_right.bind (run row30328Orientation.signs 20 0x853232a082b65376a2b5638586536532b2a032a0652063b8a0b5b0a5867360738753825382305310))).map Grid.toRows)
private def box30328_13_gram378_run0 : Option (Grid 12) := box30328_13_gram378_run0Rows.map Grid.ofRows
private theorem box30328_13_gram378_run0_eq : (box30328_13_gram376_right.bind (run row30328Orientation.signs 20 0x853232a082b65376a2b5638586536532b2a032a0652063b8a0b5b0a5867360738753825382305310)) = box30328_13_gram378_run0 := by decide +kernel

private theorem box30328_13_gram378_run : box30328_13_gram376_right.bind (run row30328Orientation.signs 20 0x853232a082b65376a2b5638586536532b2a032a0652063b8a0b5b0a5867360738753825382305310) = box30328_13_gram378_run0 :=
  box30328_13_gram378_run0_eq

def box30328_13_gram378 : Tree 12 := .close 20 0x853232a082b65376a2b5638586536532b2a032a0652063b8a0b5b0a5867360738753825382305310
private theorem box30328_13_gram378_checked : box30328_13_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram376_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram378_run (by decide +kernel)

def box30328_13_gram376 : Tree 12 := .split 114 0x63b882b6a0b58673a37263b88673637272a032a0b31063b8a2b58673a37263b886736372b052b2a072a032a0b31063b8a2b5a0b5b1a5b0a5a1758673a3726372b052b2a072a032a031707130b31063b8a2b5a0b5b1a571a5b0a5a1758673b3a2a372637232a03170713063b871a5b3a2a372a1723172b052b2a072a032a07130a2b571a5a372a1723172b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75 0 5 (171542280333921) box30328_13_gram377 box30328_13_gram378
private theorem box30328_13_gram376_checked : box30328_13_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram374_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram376_run box30328_13_gram376_left_eq box30328_13_gram376_right_eq box30328_13_gram377_checked box30328_13_gram378_checked

def box30328_13_gram374 : Tree 12 := .split 4 0xa37272a03270b0a7 5 7 (-140561289538332) box30328_13_gram375 box30328_13_gram376
private theorem box30328_13_gram374_checked : box30328_13_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram373_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram374_run box30328_13_gram374_left_eq box30328_13_gram374_right_eq box30328_13_gram375_checked box30328_13_gram376_checked

private def box30328_13_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram373_right.bind (run row30328Orientation.signs 32 0x652060b8658780b6b076b0a5a085a87580736073805287b086b086a0a8508250a830873063b882b6b376b07680738052605287b086a065a0b2a06370825063b8a8b782b6b376b076b0a58073605287b086a065a0b2a06370a8508230b076a0b5b0a5a8738073a6726572a37263726052b2a187b065a072a032a0a120b0a7a0b5b0a5b075a07380736572a3726072327072507230))).map Grid.toRows)
private def box30328_13_gram379_run0 : Option (Grid 12) := box30328_13_gram379_run0Rows.map Grid.ofRows
private theorem box30328_13_gram379_run0_eq : (box30328_13_gram373_right.bind (run row30328Orientation.signs 32 0x652060b8658780b6b076b0a5a085a87580736073805287b086b086a0a8508250a830873063b882b6b376b07680738052605287b086a065a0b2a06370825063b8a8b782b6b376b076b0a58073605287b086a065a0b2a06370a8508230b076a0b5b0a5a8738073a6726572a37263726052b2a187b065a072a032a0a120b0a7a0b5b0a5b075a07380736572a3726072327072507230)) = box30328_13_gram379_run0 := by decide +kernel

private def box30328_13_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram379_run0.bind (run row30328Orientation.signs 32 0x652060b8658780b6b076b0a5a085a87580736073805287b086b086a0a8508250a830873063b882b6b376b07680738052605287b086a065a0b2a06370825063b8a8b782b6b376b076b0a58073605287b086a065a0))).map Grid.toRows)
private def box30328_13_gram379_run32 : Option (Grid 12) := box30328_13_gram379_run32Rows.map Grid.ofRows
private theorem box30328_13_gram379_run32_eq : (box30328_13_gram379_run0.bind (run row30328Orientation.signs 32 0x652060b8658780b6b076b0a5a085a87580736073805287b086b086a0a8508250a830873063b882b6b376b07680738052605287b086a065a0b2a06370825063b8a8b782b6b376b076b0a58073605287b086a065a0)) = box30328_13_gram379_run32 := by decide +kernel

private def box30328_13_gram379_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram379_run32.bind (run row30328Orientation.signs 10 0x652060b8658780b6b076b0a5a085a87580736073))).map Grid.toRows)
private def box30328_13_gram379_run64 : Option (Grid 12) := box30328_13_gram379_run64Rows.map Grid.ofRows
private theorem box30328_13_gram379_run64_eq : (box30328_13_gram379_run32.bind (run row30328Orientation.signs 10 0x652060b8658780b6b076b0a5a085a87580736073)) = box30328_13_gram379_run64 := by decide +kernel

private theorem box30328_13_gram379_run : box30328_13_gram373_right.bind (run row30328Orientation.signs 74 0x652060b8658780b6b076b0a5a085a87580736073805287b086b086a0a8508250a830873063b882b6b376b07680738052605287b086a065a0b2a06370825063b8a8b782b6b376b076b0a58073605287b086a065a0b2a06370a8508230b076a0b5b0a5a8738073a6726572a37263726052b2a187b065a072a032a0a120b0a7a0b5b0a5b075a07380736572a3726072327072507230) = box30328_13_gram379_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x652060b8658780b6b076b0a5a085a87580736073805287b086b086a0a8508250a830873063b882b6b376b07680738052605287b086a065a0b2a06370825063b8a8b782b6b376b076b0a58073605287b086a065a0b2a06370a8508230b076a0b5b0a5a8738073a6726572a37263726052b2a187b065a072a032a0a120b0a7a0b5b0a5b075a07380736572a3726072327072507230 box30328_13_gram379_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x652060b8658780b6b076b0a5a085a87580736073805287b086b086a0a8508250a830873063b882b6b376b07680738052605287b086a065a0b2a06370825063b8a8b782b6b376b076b0a58073605287b086a065a0 box30328_13_gram379_run32_eq (box30328_13_gram379_run64_eq))

def box30328_13_gram379 : Tree 12 := .close 74 0x652060b8658780b6b076b0a5a085a87580736073805287b086b086a0a8508250a830873063b882b6b376b07680738052605287b086a065a0b2a06370825063b8a8b782b6b376b076b0a58073605287b086a065a0b2a06370a8508230b076a0b5b0a5a8738073a6726572a37263726052b2a187b065a072a032a0a120b0a7a0b5b0a5b075a07380736572a3726072327072507230
private theorem box30328_13_gram379_checked : box30328_13_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram373_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram379_run (by decide +kernel)

def box30328_13_gram373 : Tree 12 := .split 4 0xa0b5b0a5b0a72150 0 7 (136710626180799) box30328_13_gram374 box30328_13_gram379
private theorem box30328_13_gram373_checked : box30328_13_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram372_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram373_run box30328_13_gram373_left_eq box30328_13_gram373_right_eq box30328_13_gram374_checked box30328_13_gram379_checked

private def box30328_13_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram372_right.bind (run row30328Orientation.signs 8 0xb0a5b2a0a0b5b0a5b075a052b2512150))).map Grid.toRows)
private def box30328_13_gram380_run0 : Option (Grid 12) := box30328_13_gram380_run0Rows.map Grid.ofRows
private theorem box30328_13_gram380_run0_eq : (box30328_13_gram372_right.bind (run row30328Orientation.signs 8 0xb0a5b2a0a0b5b0a5b075a052b2512150)) = box30328_13_gram380_run0 := by decide +kernel

private theorem box30328_13_gram380_run : box30328_13_gram372_right.bind (run row30328Orientation.signs 8 0xb0a5b2a0a0b5b0a5b075a052b2512150) = box30328_13_gram380_run0 :=
  box30328_13_gram380_run0_eq

private def box30328_13_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram380_run0 0 0 0 7 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram380_left : Option (Grid 12) := box30328_13_gram380_leftRows.map Grid.ofRows
private theorem box30328_13_gram380_left_eq : splitChild? row30328Orientation.signs box30328_13_gram380_run0 0 0 0 7 (136710626180799) false = box30328_13_gram380_left := by decide +kernel

private def box30328_13_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram380_run0 0 0 0 7 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram380_right : Option (Grid 12) := box30328_13_gram380_rightRows.map Grid.ofRows
private theorem box30328_13_gram380_right_eq : splitChild? row30328Orientation.signs box30328_13_gram380_run0 0 0 0 7 (136710626180799) true = box30328_13_gram380_right := by decide +kernel

private def box30328_13_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram380_left.bind (run row30328Orientation.signs 32 0xa372a17282307130312082b6b37632a0867063b8b37671a58073a3726372a17287b032a086707130312063b8b37671a58073a3726372a17287b032a086708073a372607287b072a032a0a3707150))).map Grid.toRows)
private def box30328_13_gram381_run0 : Option (Grid 12) := box30328_13_gram381_run0Rows.map Grid.ofRows
private theorem box30328_13_gram381_run0_eq : (box30328_13_gram380_left.bind (run row30328Orientation.signs 32 0xa372a17282307130312082b6b37632a0867063b8b37671a58073a3726372a17287b032a086707130312063b8b37671a58073a3726372a17287b032a086708073a372607287b072a032a0a3707150)) = box30328_13_gram381_run0 := by decide +kernel

private def box30328_13_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram381_run0.bind (run row30328Orientation.signs 7 0xa372a17282307130312082b6b376))).map Grid.toRows)
private def box30328_13_gram381_run32 : Option (Grid 12) := box30328_13_gram381_run32Rows.map Grid.ofRows
private theorem box30328_13_gram381_run32_eq : (box30328_13_gram381_run0.bind (run row30328Orientation.signs 7 0xa372a17282307130312082b6b376)) = box30328_13_gram381_run32 := by decide +kernel

private theorem box30328_13_gram381_run : box30328_13_gram380_left.bind (run row30328Orientation.signs 39 0xa372a17282307130312082b6b37632a0867063b8b37671a58073a3726372a17287b032a086707130312063b8b37671a58073a3726372a17287b032a086708073a372607287b072a032a0a3707150) = box30328_13_gram381_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0xa372a17282307130312082b6b37632a0867063b8b37671a58073a3726372a17287b032a086707130312063b8b37671a58073a3726372a17287b032a086708073a372607287b072a032a0a3707150 box30328_13_gram381_run0_eq (box30328_13_gram381_run32_eq)

private def box30328_13_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram381_run32 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram381_left : Option (Grid 12) := box30328_13_gram381_leftRows.map Grid.ofRows
private theorem box30328_13_gram381_left_eq : splitChild? row30328Orientation.signs box30328_13_gram381_run32 0 0 5 7 (-140561289538332) false = box30328_13_gram381_left := by decide +kernel

private def box30328_13_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram381_run32 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram381_right : Option (Grid 12) := box30328_13_gram381_rightRows.map Grid.ofRows
private theorem box30328_13_gram381_right_eq : splitChild? row30328Orientation.signs box30328_13_gram381_run32 0 0 5 7 (-140561289538332) true = box30328_13_gram381_right := by decide +kernel

private def box30328_13_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram381_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram382_run0 : Option (Grid 12) := box30328_13_gram382_run0Rows.map Grid.ofRows
private theorem box30328_13_gram382_run0_eq : (box30328_13_gram381_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram382_run0 := by decide +kernel

private theorem box30328_13_gram382_run : box30328_13_gram381_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram382_run0 :=
  box30328_13_gram382_run0_eq

def box30328_13_gram382 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram382_checked : box30328_13_gram382.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram381_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram382_run (by decide +kernel)

private def box30328_13_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram381_right.bind (run row30328Orientation.signs 32 0x853282a032a08520531082b6a2b5a0b5867380738253a37263723172805287b0b2a082a072a032a063b8a8b7b3a7b0a7a2b5a0b571a5b0a5ba75b075a075a85353705310))).map Grid.toRows)
private def box30328_13_gram383_run0 : Option (Grid 12) := box30328_13_gram383_run0Rows.map Grid.ofRows
private theorem box30328_13_gram383_run0_eq : (box30328_13_gram381_right.bind (run row30328Orientation.signs 32 0x853282a032a08520531082b6a2b5a0b5867380738253a37263723172805287b0b2a082a072a032a063b8a8b7b3a7b0a7a2b5a0b571a5b0a5ba75b075a075a85353705310)) = box30328_13_gram383_run0 := by decide +kernel

private def box30328_13_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram383_run0.bind (run row30328Orientation.signs 2 0x853282a0))).map Grid.toRows)
private def box30328_13_gram383_run32 : Option (Grid 12) := box30328_13_gram383_run32Rows.map Grid.ofRows
private theorem box30328_13_gram383_run32_eq : (box30328_13_gram383_run0.bind (run row30328Orientation.signs 2 0x853282a0)) = box30328_13_gram383_run32 := by decide +kernel

private theorem box30328_13_gram383_run : box30328_13_gram381_right.bind (run row30328Orientation.signs 34 0x853282a032a08520531082b6a2b5a0b5867380738253a37263723172805287b0b2a082a072a032a063b8a8b7b3a7b0a7a2b5a0b571a5b0a5ba75b075a075a85353705310) = box30328_13_gram383_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x853282a032a08520531082b6a2b5a0b5867380738253a37263723172805287b0b2a082a072a032a063b8a8b7b3a7b0a7a2b5a0b571a5b0a5ba75b075a075a85353705310 box30328_13_gram383_run0_eq (box30328_13_gram383_run32_eq)

def box30328_13_gram383 : Tree 12 := .close 34 0x853282a032a08520531082b6a2b5a0b5867380738253a37263723172805287b0b2a082a072a032a063b8a8b7b3a7b0a7a2b5a0b571a5b0a5ba75b075a075a85353705310
private theorem box30328_13_gram383_checked : box30328_13_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram381_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram383_run (by decide +kernel)

def box30328_13_gram381 : Tree 12 := .split 39 0xa372a17282307130312082b6b37632a0867063b8b37671a58073a3726372a17287b032a086707130312063b8b37671a58073a3726372a17287b032a086708073a372607287b072a032a0a3707150 5 7 (-140561289538332) box30328_13_gram382 box30328_13_gram383
private theorem box30328_13_gram381_checked : box30328_13_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram380_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram381_run box30328_13_gram381_left_eq box30328_13_gram381_right_eq box30328_13_gram382_checked box30328_13_gram383_checked

private def box30328_13_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram380_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram384_run0 : Option (Grid 12) := box30328_13_gram384_run0Rows.map Grid.ofRows
private theorem box30328_13_gram384_run0_eq : (box30328_13_gram380_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram384_run0 := by decide +kernel

private theorem box30328_13_gram384_run : box30328_13_gram380_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram384_run0 :=
  box30328_13_gram384_run0_eq

def box30328_13_gram384 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram384_checked : box30328_13_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram380_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram384_run (by decide +kernel)

def box30328_13_gram380 : Tree 12 := .split 8 0xb0a5b2a0a0b5b0a5b075a052b2512150 0 7 (136710626180799) box30328_13_gram381 box30328_13_gram384
private theorem box30328_13_gram380_checked : box30328_13_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram372_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram380_run box30328_13_gram380_left_eq box30328_13_gram380_right_eq box30328_13_gram381_checked box30328_13_gram384_checked

def box30328_13_gram372 : Tree 12 := .split 1 0xba75 0 5 (183152831718295) box30328_13_gram373 box30328_13_gram380
private theorem box30328_13_gram372_checked : box30328_13_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram370_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram372_run box30328_13_gram372_left_eq box30328_13_gram372_right_eq box30328_13_gram373_checked box30328_13_gram380_checked

def box30328_13_gram370 : Tree 12 := .split 0 0x0 5 7 (-162498837854569) box30328_13_gram371 box30328_13_gram372
private theorem box30328_13_gram370_checked : box30328_13_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram369_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram370_run box30328_13_gram370_left_eq box30328_13_gram370_right_eq box30328_13_gram371_checked box30328_13_gram372_checked

private def box30328_13_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram369_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_13_gram385_run0 : Option (Grid 12) := box30328_13_gram385_run0Rows.map Grid.ofRows
private theorem box30328_13_gram385_run0_eq : (box30328_13_gram369_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_13_gram385_run0 := by decide +kernel

private theorem box30328_13_gram385_run : box30328_13_gram369_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_13_gram385_run0 :=
  box30328_13_gram385_run0_eq

def box30328_13_gram385 : Tree 12 := .close 1 0x7150
private theorem box30328_13_gram385_checked : box30328_13_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram369_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram385_run (by decide +kernel)

def box30328_13_gram369 : Tree 12 := .split 0 0x0 0 7 (159931728949547) box30328_13_gram370 box30328_13_gram385
theorem box30328_13_gram369_checked : box30328_13_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram315_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram369_run box30328_13_gram369_left_eq box30328_13_gram369_right_eq box30328_13_gram370_checked box30328_13_gram385_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
