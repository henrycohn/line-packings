module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_18_gram431_run : box30328_18_gram371_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram371_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram371_right

private def box30328_18_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram371_right 0 0 0 7 (161302494906259) false).map Grid.toRows)
private def box30328_18_gram431_left : Option (Grid 12) := box30328_18_gram431_leftRows.map Grid.ofRows
private theorem box30328_18_gram431_left_eq : splitChild? row30328Orientation.signs box30328_18_gram371_right 0 0 0 7 (161302494906259) false = box30328_18_gram431_left := by decide +kernel

private def box30328_18_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram371_right 0 0 0 7 (161302494906259) true).map Grid.toRows)
private def box30328_18_gram431_right : Option (Grid 12) := box30328_18_gram431_rightRows.map Grid.ofRows
private theorem box30328_18_gram431_right_eq : splitChild? row30328Orientation.signs box30328_18_gram371_right 0 0 0 7 (161302494906259) true = box30328_18_gram431_right := by decide +kernel

private theorem box30328_18_gram432_run : box30328_18_gram431_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram431_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram431_left

private def box30328_18_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram431_left 0 0 5 7 (-164549377530908) false).map Grid.toRows)
private def box30328_18_gram432_left : Option (Grid 12) := box30328_18_gram432_leftRows.map Grid.ofRows
private theorem box30328_18_gram432_left_eq : splitChild? row30328Orientation.signs box30328_18_gram431_left 0 0 5 7 (-164549377530908) false = box30328_18_gram432_left := by decide +kernel

private def box30328_18_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram431_left 0 0 5 7 (-164549377530908) true).map Grid.toRows)
private def box30328_18_gram432_right : Option (Grid 12) := box30328_18_gram432_rightRows.map Grid.ofRows
private theorem box30328_18_gram432_right_eq : splitChild? row30328Orientation.signs box30328_18_gram431_left 0 0 5 7 (-164549377530908) true = box30328_18_gram432_right := by decide +kernel

private def box30328_18_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram432_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram433_run0 : Option (Grid 12) := box30328_18_gram433_run0Rows.map Grid.ofRows
private theorem box30328_18_gram433_run0_eq : (box30328_18_gram432_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram433_run0 := by decide +kernel

private theorem box30328_18_gram433_run : box30328_18_gram432_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram433_run0 :=
  box30328_18_gram433_run0_eq

def box30328_18_gram433 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram433_checked : box30328_18_gram433.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram432_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram433_run (by decide +kernel)

private theorem box30328_18_gram434_run : box30328_18_gram432_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram432_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram432_right

private def box30328_18_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram432_right 0 0 0 5 (184300009580316) false).map Grid.toRows)
private def box30328_18_gram434_left : Option (Grid 12) := box30328_18_gram434_leftRows.map Grid.ofRows
private theorem box30328_18_gram434_left_eq : splitChild? row30328Orientation.signs box30328_18_gram432_right 0 0 0 5 (184300009580316) false = box30328_18_gram434_left := by decide +kernel

private def box30328_18_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram432_right 0 0 0 5 (184300009580316) true).map Grid.toRows)
private def box30328_18_gram434_right : Option (Grid 12) := box30328_18_gram434_rightRows.map Grid.ofRows
private theorem box30328_18_gram434_right_eq : splitChild? row30328Orientation.signs box30328_18_gram432_right 0 0 0 5 (184300009580316) true = box30328_18_gram434_right := by decide +kernel

private def box30328_18_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram434_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_18_gram435_run0 : Option (Grid 12) := box30328_18_gram435_run0Rows.map Grid.ofRows
private theorem box30328_18_gram435_run0_eq : (box30328_18_gram434_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_18_gram435_run0 := by decide +kernel

private theorem box30328_18_gram435_run : box30328_18_gram434_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_18_gram435_run0 :=
  box30328_18_gram435_run0_eq

private def box30328_18_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram435_run0 0 0 0 7 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram435_left : Option (Grid 12) := box30328_18_gram435_leftRows.map Grid.ofRows
private theorem box30328_18_gram435_left_eq : splitChild? row30328Orientation.signs box30328_18_gram435_run0 0 0 0 7 (138304980232201) false = box30328_18_gram435_left := by decide +kernel

private def box30328_18_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram435_run0 0 0 0 7 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram435_right : Option (Grid 12) := box30328_18_gram435_rightRows.map Grid.ofRows
private theorem box30328_18_gram435_right_eq : splitChild? row30328Orientation.signs box30328_18_gram435_run0 0 0 0 7 (138304980232201) true = box30328_18_gram435_right := by decide +kernel

private def box30328_18_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram435_left.bind (run row30328Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30328_18_gram436_run0 : Option (Grid 12) := box30328_18_gram436_run0Rows.map Grid.ofRows
private theorem box30328_18_gram436_run0_eq : (box30328_18_gram435_left.bind (run row30328Orientation.signs 1 0x3270)) = box30328_18_gram436_run0 := by decide +kernel

private theorem box30328_18_gram436_run : box30328_18_gram435_left.bind (run row30328Orientation.signs 1 0x3270) = box30328_18_gram436_run0 :=
  box30328_18_gram436_run0_eq

private def box30328_18_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram436_run0 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram436_left : Option (Grid 12) := box30328_18_gram436_leftRows.map Grid.ofRows
private theorem box30328_18_gram436_left_eq : splitChild? row30328Orientation.signs box30328_18_gram436_run0 0 0 5 7 (-143175304169175) false = box30328_18_gram436_left := by decide +kernel

private def box30328_18_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram436_run0 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram436_right : Option (Grid 12) := box30328_18_gram436_rightRows.map Grid.ofRows
private theorem box30328_18_gram436_right_eq : splitChild? row30328Orientation.signs box30328_18_gram436_run0 0 0 5 7 (-143175304169175) true = box30328_18_gram436_right := by decide +kernel

private def box30328_18_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram436_left.bind (run row30328Orientation.signs 32 0x632060b83287b0877286b086827672b5768586758765b2656583807360737263825353826372805260528732653287b032a063b882b6a2b5a0b58253b3a2a3726372b05286a0b2a032a0a8b7a2b5a0b58073a372b052605287b065a0b2a082a032a08230a8b7a0b5b0a5ba75b0758073a8538753a6726572a3726072537032707250))).map Grid.toRows)
private def box30328_18_gram437_run0 : Option (Grid 12) := box30328_18_gram437_run0Rows.map Grid.ofRows
private theorem box30328_18_gram437_run0_eq : (box30328_18_gram436_left.bind (run row30328Orientation.signs 32 0x632060b83287b0877286b086827672b5768586758765b2656583807360737263825353826372805260528732653287b032a063b882b6a2b5a0b58253b3a2a3726372b05286a0b2a032a0a8b7a2b5a0b58073a372b052605287b065a0b2a082a032a08230a8b7a0b5b0a5ba75b0758073a8538753a6726572a3726072537032707250)) = box30328_18_gram437_run0 := by decide +kernel

private def box30328_18_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram437_run0.bind (run row30328Orientation.signs 32 0x632060b83287b0877286b086827672b5768586758765b2656583807360737263825353826372805260528732653287b032a063b882b6a2b5a0b58253b3a2a3726372))).map Grid.toRows)
private def box30328_18_gram437_run32 : Option (Grid 12) := box30328_18_gram437_run32Rows.map Grid.ofRows
private theorem box30328_18_gram437_run32_eq : (box30328_18_gram437_run0.bind (run row30328Orientation.signs 32 0x632060b83287b0877286b086827672b5768586758765b2656583807360737263825353826372805260528732653287b032a063b882b6a2b5a0b58253b3a2a3726372)) = box30328_18_gram437_run32 := by decide +kernel

private def box30328_18_gram437_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram437_run32.bind (run row30328Orientation.signs 1 0x6320))).map Grid.toRows)
private def box30328_18_gram437_run64 : Option (Grid 12) := box30328_18_gram437_run64Rows.map Grid.ofRows
private theorem box30328_18_gram437_run64_eq : (box30328_18_gram437_run32.bind (run row30328Orientation.signs 1 0x6320)) = box30328_18_gram437_run64 := by decide +kernel

private theorem box30328_18_gram437_run : box30328_18_gram436_left.bind (run row30328Orientation.signs 65 0x632060b83287b0877286b086827672b5768586758765b2656583807360737263825353826372805260528732653287b032a063b882b6a2b5a0b58253b3a2a3726372b05286a0b2a032a0a8b7a2b5a0b58073a372b052605287b065a0b2a082a032a08230a8b7a0b5b0a5ba75b0758073a8538753a6726572a3726072537032707250) = box30328_18_gram437_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x632060b83287b0877286b086827672b5768586758765b2656583807360737263825353826372805260528732653287b032a063b882b6a2b5a0b58253b3a2a3726372b05286a0b2a032a0a8b7a2b5a0b58073a372b052605287b065a0b2a082a032a08230a8b7a0b5b0a5ba75b0758073a8538753a6726572a3726072537032707250 box30328_18_gram437_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x632060b83287b0877286b086827672b5768586758765b2656583807360737263825353826372805260528732653287b032a063b882b6a2b5a0b58253b3a2a3726372 box30328_18_gram437_run32_eq (box30328_18_gram437_run64_eq))

def box30328_18_gram437 : Tree 12 := .close 65 0x632060b83287b0877286b086827672b5768586758765b2656583807360737263825353826372805260528732653287b032a063b882b6a2b5a0b58253b3a2a3726372b05286a0b2a032a0a8b7a2b5a0b58073a372b052605287b065a0b2a082a032a08230a8b7a0b5b0a5ba75b0758073a8538753a6726572a3726072537032707250
private theorem box30328_18_gram437_checked : box30328_18_gram437.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram436_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram437_run (by decide +kernel)

private def box30328_18_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram436_right.bind (run row30328Orientation.signs 32 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0713063b8a2b5a0b571a58673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a232a063b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b086a0b2a072a032a07130a8b7a2b5a0b571a5b0a58073a672a37231726072b052a8b087b0a1b0b2a072a032a07130a2b5a0b571a5b0a58073a3723172b05287b0a1b0b2a072a032a071303120a2b5a0b571a5b052a1b0b2a032a0a0b5b0a58073a372b052b2a072a065b7b3a7b0a787b5a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_18_gram438_run0 : Option (Grid 12) := box30328_18_gram438_run0Rows.map Grid.ofRows
private theorem box30328_18_gram438_run0_eq : (box30328_18_gram436_right.bind (run row30328Orientation.signs 32 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0713063b8a2b5a0b571a58673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a232a063b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b086a0b2a072a032a07130a8b7a2b5a0b571a5b0a58073a672a37231726072b052a8b087b0a1b0b2a072a032a07130a2b5a0b571a5b0a58073a3723172b05287b0a1b0b2a072a032a071303120a2b5a0b571a5b052a1b0b2a032a0a0b5b0a58073a372b052b2a072a065b7b3a7b0a787b5a0b5b0a5ba75b075)) = box30328_18_gram438_run0 := by decide +kernel

private def box30328_18_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram438_run0.bind (run row30328Orientation.signs 32 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0713063b8a2b5a0b571a58673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a232a063b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b086a0b2a072a032a07130a8b7a2b5a0b571a5b0a58073a672a37231726072b052a8b087b0a1b0b2a072a032a07130a2b5a0b571a5b0a58073))).map Grid.toRows)
private def box30328_18_gram438_run32 : Option (Grid 12) := box30328_18_gram438_run32Rows.map Grid.ofRows
private theorem box30328_18_gram438_run32_eq : (box30328_18_gram438_run0.bind (run row30328Orientation.signs 32 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0713063b8a2b5a0b571a58673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a232a063b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b086a0b2a072a032a07130a8b7a2b5a0b571a5b0a58073a672a37231726072b052a8b087b0a1b0b2a072a032a07130a2b5a0b571a5b0a58073)) = box30328_18_gram438_run32 := by decide +kernel

private def box30328_18_gram438_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram438_run32.bind (run row30328Orientation.signs 32 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0713063b8a2b5a0b571a58673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a232a063b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372))).map Grid.toRows)
private def box30328_18_gram438_run64 : Option (Grid 12) := box30328_18_gram438_run64Rows.map Grid.ofRows
private theorem box30328_18_gram438_run64_eq : (box30328_18_gram438_run32.bind (run row30328Orientation.signs 32 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0713063b8a2b5a0b571a58673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a232a063b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372)) = box30328_18_gram438_run64 := by decide +kernel

private def box30328_18_gram438_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram438_run64.bind (run row30328Orientation.signs 32 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0713063b8a2b5a0b571a58673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a0))).map Grid.toRows)
private def box30328_18_gram438_run96 : Option (Grid 12) := box30328_18_gram438_run96Rows.map Grid.ofRows
private theorem box30328_18_gram438_run96_eq : (box30328_18_gram438_run64.bind (run row30328Orientation.signs 32 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0713063b8a2b5a0b571a58673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a0)) = box30328_18_gram438_run96 := by decide +kernel

private def box30328_18_gram438_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram438_run96.bind (run row30328Orientation.signs 24 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0))).map Grid.toRows)
private def box30328_18_gram438_run128 : Option (Grid 12) := box30328_18_gram438_run128Rows.map Grid.ofRows
private theorem box30328_18_gram438_run128_eq : (box30328_18_gram438_run96.bind (run row30328Orientation.signs 24 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0)) = box30328_18_gram438_run128 := by decide +kernel

private theorem box30328_18_gram438_run : box30328_18_gram436_right.bind (run row30328Orientation.signs 152 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0713063b8a2b5a0b571a58673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a232a063b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b086a0b2a072a032a07130a8b7a2b5a0b571a5b0a58073a672a37231726072b052a8b087b0a1b0b2a072a032a07130a2b5a0b571a5b0a58073a3723172b05287b0a1b0b2a072a032a071303120a2b5a0b571a5b052a1b0b2a032a0a0b5b0a58073a372b052b2a072a065b7b3a7b0a787b5a0b5b0a5ba75b075) = box30328_18_gram438_run128 :=
  run_from_eq row30328Orientation.signs 32 120 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0713063b8a2b5a0b571a58673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a232a063b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b086a0b2a072a032a07130a8b7a2b5a0b571a5b0a58073a672a37231726072b052a8b087b0a1b0b2a072a032a07130a2b5a0b571a5b0a58073a3723172b05287b0a1b0b2a072a032a071303120a2b5a0b571a5b052a1b0b2a032a0a0b5b0a58073a372b052b2a072a065b7b3a7b0a787b5a0b5b0a5ba75b075 box30328_18_gram438_run0_eq (run_from_eq row30328Orientation.signs 32 88 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0713063b8a2b5a0b571a58673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a232a063b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b086a0b2a072a032a07130a8b7a2b5a0b571a5b0a58073a672a37231726072b052a8b087b0a1b0b2a072a032a07130a2b5a0b571a5b0a58073 box30328_18_gram438_run32_eq (run_from_eq row30328Orientation.signs 32 56 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0713063b8a2b5a0b571a58673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a232a063b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372 box30328_18_gram438_run64_eq (run_from_eq row30328Orientation.signs 32 24 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0713063b8a2b5a0b571a58673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a0 box30328_18_gram438_run96_eq (box30328_18_gram438_run128_eq))))

private def box30328_18_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram438_run128 0 0 0 5 (172801252243287) false).map Grid.toRows)
private def box30328_18_gram438_left : Option (Grid 12) := box30328_18_gram438_leftRows.map Grid.ofRows
private theorem box30328_18_gram438_left_eq : splitChild? row30328Orientation.signs box30328_18_gram438_run128 0 0 0 5 (172801252243287) false = box30328_18_gram438_left := by decide +kernel

private def box30328_18_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram438_run128 0 0 0 5 (172801252243287) true).map Grid.toRows)
private def box30328_18_gram438_right : Option (Grid 12) := box30328_18_gram438_rightRows.map Grid.ofRows
private theorem box30328_18_gram438_right_eq : splitChild? row30328Orientation.signs box30328_18_gram438_run128 0 0 0 5 (172801252243287) true = box30328_18_gram438_right := by decide +kernel

private def box30328_18_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram438_left.bind (run row30328Orientation.signs 32 0x652065878765607360528732653232a06520531063b882b6a2b5a0b5b0a58673a3726372b05287b0b3a0b2a072a032a03170873063b8a0b571a5b0a586738253a3726372a1723172b352b052805232a08250215082305310))).map Grid.toRows)
private def box30328_18_gram439_run0 : Option (Grid 12) := box30328_18_gram439_run0Rows.map Grid.ofRows
private theorem box30328_18_gram439_run0_eq : (box30328_18_gram438_left.bind (run row30328Orientation.signs 32 0x652065878765607360528732653232a06520531063b882b6a2b5a0b5b0a58673a3726372b05287b0b3a0b2a072a032a03170873063b8a0b571a5b0a586738253a3726372a1723172b352b052805232a08250215082305310)) = box30328_18_gram439_run0 := by decide +kernel

private def box30328_18_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram439_run0.bind (run row30328Orientation.signs 12 0x652065878765607360528732653232a06520531063b882b6))).map Grid.toRows)
private def box30328_18_gram439_run32 : Option (Grid 12) := box30328_18_gram439_run32Rows.map Grid.ofRows
private theorem box30328_18_gram439_run32_eq : (box30328_18_gram439_run0.bind (run row30328Orientation.signs 12 0x652065878765607360528732653232a06520531063b882b6)) = box30328_18_gram439_run32 := by decide +kernel

private theorem box30328_18_gram439_run : box30328_18_gram438_left.bind (run row30328Orientation.signs 44 0x652065878765607360528732653232a06520531063b882b6a2b5a0b5b0a58673a3726372b05287b0b3a0b2a072a032a03170873063b8a0b571a5b0a586738253a3726372a1723172b352b052805232a08250215082305310) = box30328_18_gram439_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x652065878765607360528732653232a06520531063b882b6a2b5a0b5b0a58673a3726372b05287b0b3a0b2a072a032a03170873063b8a0b571a5b0a586738253a3726372a1723172b352b052805232a08250215082305310 box30328_18_gram439_run0_eq (box30328_18_gram439_run32_eq)

def box30328_18_gram439 : Tree 12 := .close 44 0x652065878765607360528732653232a06520531063b882b6a2b5a0b5b0a58673a3726372b05287b0b3a0b2a072a032a03170873063b8a0b571a5b0a586738253a3726372a1723172b352b052805232a08250215082305310
private theorem box30328_18_gram439_checked : box30328_18_gram439.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram438_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram439_run (by decide +kernel)

private def box30328_18_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram438_right.bind (run row30328Orientation.signs 32 0xa05353825082a372853272a032a08250531082b6a2b5a0b586738073a3726372b052805287b0b2a072a032a0317063b8a0b571a5b0a586738253a172317280528250215082305310))).map Grid.toRows)
private def box30328_18_gram440_run0 : Option (Grid 12) := box30328_18_gram440_run0Rows.map Grid.ofRows
private theorem box30328_18_gram440_run0_eq : (box30328_18_gram438_right.bind (run row30328Orientation.signs 32 0xa05353825082a372853272a032a08250531082b6a2b5a0b586738073a3726372b052805287b0b2a072a032a0317063b8a0b571a5b0a586738253a172317280528250215082305310)) = box30328_18_gram440_run0 := by decide +kernel

private def box30328_18_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram440_run0.bind (run row30328Orientation.signs 4 0xa05353825082a372))).map Grid.toRows)
private def box30328_18_gram440_run32 : Option (Grid 12) := box30328_18_gram440_run32Rows.map Grid.ofRows
private theorem box30328_18_gram440_run32_eq : (box30328_18_gram440_run0.bind (run row30328Orientation.signs 4 0xa05353825082a372)) = box30328_18_gram440_run32 := by decide +kernel

private theorem box30328_18_gram440_run : box30328_18_gram438_right.bind (run row30328Orientation.signs 36 0xa05353825082a372853272a032a08250531082b6a2b5a0b586738073a3726372b052805287b0b2a072a032a0317063b8a0b571a5b0a586738253a172317280528250215082305310) = box30328_18_gram440_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0xa05353825082a372853272a032a08250531082b6a2b5a0b586738073a3726372b052805287b0b2a072a032a0317063b8a0b571a5b0a586738253a172317280528250215082305310 box30328_18_gram440_run0_eq (box30328_18_gram440_run32_eq)

def box30328_18_gram440 : Tree 12 := .close 36 0xa05353825082a372853272a032a08250531082b6a2b5a0b586738073a3726372b052805287b0b2a072a032a0317063b8a0b571a5b0a586738253a172317280528250215082305310
private theorem box30328_18_gram440_checked : box30328_18_gram440.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram438_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram440_run (by decide +kernel)

def box30328_18_gram438 : Tree 12 := .split 152 0x63b853a782b6a2b58673b3a2a37263723172b2a072a032a063b8a2b571a586738073b3a2a3726372a172b2a072a032a0713063b8a2b5a0b571a58673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a232a063b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b086a0b2a072a032a07130a8b7a2b5a0b571a5b0a58073a672a37231726072b052a8b087b0a1b0b2a072a032a07130a2b5a0b571a5b0a58073a3723172b05287b0a1b0b2a072a032a071303120a2b5a0b571a5b052a1b0b2a032a0a0b5b0a58073a372b052b2a072a065b7b3a7b0a787b5a0b5b0a5ba75b075 0 5 (172801252243287) box30328_18_gram439 box30328_18_gram440
private theorem box30328_18_gram438_checked : box30328_18_gram438.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram436_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram438_run box30328_18_gram438_left_eq box30328_18_gram438_right_eq box30328_18_gram439_checked box30328_18_gram440_checked

def box30328_18_gram436 : Tree 12 := .split 1 0x3270 5 7 (-143175304169175) box30328_18_gram437 box30328_18_gram438
private theorem box30328_18_gram436_checked : box30328_18_gram436.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram435_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram436_run box30328_18_gram436_left_eq box30328_18_gram436_right_eq box30328_18_gram437_checked box30328_18_gram438_checked

private def box30328_18_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram435_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram441_run0 : Option (Grid 12) := box30328_18_gram441_run0Rows.map Grid.ofRows
private theorem box30328_18_gram441_run0_eq : (box30328_18_gram435_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram441_run0 := by decide +kernel

private theorem box30328_18_gram441_run : box30328_18_gram435_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram441_run0 :=
  box30328_18_gram441_run0_eq

def box30328_18_gram441 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram441_checked : box30328_18_gram441.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram435_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram441_run (by decide +kernel)

def box30328_18_gram435 : Tree 12 := .split 1 0x2150 0 7 (138304980232201) box30328_18_gram436 box30328_18_gram441
private theorem box30328_18_gram435_checked : box30328_18_gram435.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram434_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram435_run box30328_18_gram435_left_eq box30328_18_gram435_right_eq box30328_18_gram436_checked box30328_18_gram441_checked

private def box30328_18_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram434_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram442_run0 : Option (Grid 12) := box30328_18_gram442_run0Rows.map Grid.ofRows
private theorem box30328_18_gram442_run0_eq : (box30328_18_gram434_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram442_run0 := by decide +kernel

private theorem box30328_18_gram442_run : box30328_18_gram434_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram442_run0 :=
  box30328_18_gram442_run0_eq

def box30328_18_gram442 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram442_checked : box30328_18_gram442.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram434_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram442_run (by decide +kernel)

def box30328_18_gram434 : Tree 12 := .split 0 0x0 0 5 (184300009580316) box30328_18_gram435 box30328_18_gram442
private theorem box30328_18_gram434_checked : box30328_18_gram434.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram432_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram434_run box30328_18_gram434_left_eq box30328_18_gram434_right_eq box30328_18_gram435_checked box30328_18_gram442_checked

def box30328_18_gram432 : Tree 12 := .split 0 0x0 5 7 (-164549377530908) box30328_18_gram433 box30328_18_gram434
private theorem box30328_18_gram432_checked : box30328_18_gram432.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram431_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram432_run box30328_18_gram432_left_eq box30328_18_gram432_right_eq box30328_18_gram433_checked box30328_18_gram434_checked

private def box30328_18_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram431_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram443_run0 : Option (Grid 12) := box30328_18_gram443_run0Rows.map Grid.ofRows
private theorem box30328_18_gram443_run0_eq : (box30328_18_gram431_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram443_run0 := by decide +kernel

private theorem box30328_18_gram443_run : box30328_18_gram431_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram443_run0 :=
  box30328_18_gram443_run0_eq

def box30328_18_gram443 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram443_checked : box30328_18_gram443.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram431_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram443_run (by decide +kernel)

def box30328_18_gram431 : Tree 12 := .split 0 0x0 0 7 (161302494906259) box30328_18_gram432 box30328_18_gram443
theorem box30328_18_gram431_checked : box30328_18_gram431.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram371_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram431_run box30328_18_gram431_left_eq box30328_18_gram431_right_eq box30328_18_gram432_checked box30328_18_gram443_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
