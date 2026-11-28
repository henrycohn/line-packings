module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_12_gram353_run : box30328_12_gram301_right.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram301_right :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram301_right

private def box30328_12_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram301_right 0 0 0 7 (159657939421676) false).map Grid.toRows)
private def box30328_12_gram353_left : Option (Grid 12) := box30328_12_gram353_leftRows.map Grid.ofRows
private theorem box30328_12_gram353_left_eq : splitChild? row30328Orientation.signs box30328_12_gram301_right 0 0 0 7 (159657939421676) false = box30328_12_gram353_left := by decide +kernel

private def box30328_12_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram301_right 0 0 0 7 (159657939421676) true).map Grid.toRows)
private def box30328_12_gram353_right : Option (Grid 12) := box30328_12_gram353_rightRows.map Grid.ofRows
private theorem box30328_12_gram353_right_eq : splitChild? row30328Orientation.signs box30328_12_gram301_right 0 0 0 7 (159657939421676) true = box30328_12_gram353_right := by decide +kernel

private def box30328_12_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram353_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_12_gram354_run0 : Option (Grid 12) := box30328_12_gram354_run0Rows.map Grid.ofRows
private theorem box30328_12_gram354_run0_eq : (box30328_12_gram353_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_12_gram354_run0 := by decide +kernel

private theorem box30328_12_gram354_run : box30328_12_gram353_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_12_gram354_run0 :=
  box30328_12_gram354_run0_eq

private def box30328_12_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram354_run0 0 0 5 7 (-162099482761146) false).map Grid.toRows)
private def box30328_12_gram354_left : Option (Grid 12) := box30328_12_gram354_leftRows.map Grid.ofRows
private theorem box30328_12_gram354_left_eq : splitChild? row30328Orientation.signs box30328_12_gram354_run0 0 0 5 7 (-162099482761146) false = box30328_12_gram354_left := by decide +kernel

private def box30328_12_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram354_run0 0 0 5 7 (-162099482761146) true).map Grid.toRows)
private def box30328_12_gram354_right : Option (Grid 12) := box30328_12_gram354_rightRows.map Grid.ofRows
private theorem box30328_12_gram354_right_eq : splitChild? row30328Orientation.signs box30328_12_gram354_run0 0 0 5 7 (-162099482761146) true = box30328_12_gram354_right := by decide +kernel

private def box30328_12_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram354_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram355_run0 : Option (Grid 12) := box30328_12_gram355_run0Rows.map Grid.ofRows
private theorem box30328_12_gram355_run0_eq : (box30328_12_gram354_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram355_run0 := by decide +kernel

private theorem box30328_12_gram355_run : box30328_12_gram354_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram355_run0 :=
  box30328_12_gram355_run0_eq

def box30328_12_gram355 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram355_checked : box30328_12_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram354_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram355_run (by decide +kernel)

private def box30328_12_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram354_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_12_gram356_run0 : Option (Grid 12) := box30328_12_gram356_run0Rows.map Grid.ofRows
private theorem box30328_12_gram356_run0_eq : (box30328_12_gram354_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_12_gram356_run0 := by decide +kernel

private theorem box30328_12_gram356_run : box30328_12_gram354_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_12_gram356_run0 :=
  box30328_12_gram356_run0_eq

private def box30328_12_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram356_run0 0 0 0 5 (182923577977626) false).map Grid.toRows)
private def box30328_12_gram356_left : Option (Grid 12) := box30328_12_gram356_leftRows.map Grid.ofRows
private theorem box30328_12_gram356_left_eq : splitChild? row30328Orientation.signs box30328_12_gram356_run0 0 0 0 5 (182923577977626) false = box30328_12_gram356_left := by decide +kernel

private def box30328_12_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram356_run0 0 0 0 5 (182923577977626) true).map Grid.toRows)
private def box30328_12_gram356_right : Option (Grid 12) := box30328_12_gram356_rightRows.map Grid.ofRows
private theorem box30328_12_gram356_right_eq : splitChild? row30328Orientation.signs box30328_12_gram356_run0 0 0 0 5 (182923577977626) true = box30328_12_gram356_right := by decide +kernel

private def box30328_12_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram356_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0a72150))).map Grid.toRows)
private def box30328_12_gram357_run0 : Option (Grid 12) := box30328_12_gram357_run0Rows.map Grid.ofRows
private theorem box30328_12_gram357_run0_eq : (box30328_12_gram356_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0a72150)) = box30328_12_gram357_run0 := by decide +kernel

private theorem box30328_12_gram357_run : box30328_12_gram356_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0a72150) = box30328_12_gram357_run0 :=
  box30328_12_gram357_run0_eq

private def box30328_12_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram357_run0 0 0 0 7 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram357_left : Option (Grid 12) := box30328_12_gram357_leftRows.map Grid.ofRows
private theorem box30328_12_gram357_left_eq : splitChild? row30328Orientation.signs box30328_12_gram357_run0 0 0 0 7 (136392300865726) false = box30328_12_gram357_left := by decide +kernel

private def box30328_12_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram357_run0 0 0 0 7 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram357_right : Option (Grid 12) := box30328_12_gram357_rightRows.map Grid.ofRows
private theorem box30328_12_gram357_right_eq : splitChild? row30328Orientation.signs box30328_12_gram357_run0 0 0 0 7 (136392300865726) true = box30328_12_gram357_right := by decide +kernel

private def box30328_12_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram357_left.bind (run row30328Orientation.signs 3 0xa372327072a0))).map Grid.toRows)
private def box30328_12_gram358_run0 : Option (Grid 12) := box30328_12_gram358_run0Rows.map Grid.ofRows
private theorem box30328_12_gram358_run0_eq : (box30328_12_gram357_left.bind (run row30328Orientation.signs 3 0xa372327072a0)) = box30328_12_gram358_run0 := by decide +kernel

private theorem box30328_12_gram358_run : box30328_12_gram357_left.bind (run row30328Orientation.signs 3 0xa372327072a0) = box30328_12_gram358_run0 :=
  box30328_12_gram358_run0_eq

private def box30328_12_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram358_run0 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram358_left : Option (Grid 12) := box30328_12_gram358_leftRows.map Grid.ofRows
private theorem box30328_12_gram358_left_eq : splitChild? row30328Orientation.signs box30328_12_gram358_run0 0 0 5 7 (-140054615874931) false = box30328_12_gram358_left := by decide +kernel

private def box30328_12_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram358_run0 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram358_right : Option (Grid 12) := box30328_12_gram358_rightRows.map Grid.ofRows
private theorem box30328_12_gram358_right_eq : splitChild? row30328Orientation.signs box30328_12_gram358_run0 0 0 5 7 (-140054615874931) true = box30328_12_gram358_right := by decide +kernel

private def box30328_12_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram358_left.bind (run row30328Orientation.signs 32 0x652065878765607360528732653232a0652063b882b686736073b3a26572a372637287b032a0873063b853b7a2b572b5b3a2a372805286a0b2a032a082b6a2b572b5a0b5a8538253a3726072b052a8b086a0b2a032a08250531053b7a2b572b5a0b58073a853b3a2a672a37231726072b052a8b087b0b2a072a032a0823071303120a8b7a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75b0755370))).map Grid.toRows)
private def box30328_12_gram359_run0 : Option (Grid 12) := box30328_12_gram359_run0Rows.map Grid.ofRows
private theorem box30328_12_gram359_run0_eq : (box30328_12_gram358_left.bind (run row30328Orientation.signs 32 0x652065878765607360528732653232a0652063b882b686736073b3a26572a372637287b032a0873063b853b7a2b572b5b3a2a372805286a0b2a032a082b6a2b572b5a0b5a8538253a3726072b052a8b086a0b2a032a08250531053b7a2b572b5a0b58073a853b3a2a672a37231726072b052a8b087b0b2a072a032a0823071303120a8b7a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75b0755370)) = box30328_12_gram359_run0 := by decide +kernel

private def box30328_12_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram359_run0.bind (run row30328Orientation.signs 32 0x652065878765607360528732653232a0652063b882b686736073b3a26572a372637287b032a0873063b853b7a2b572b5b3a2a372805286a0b2a032a082b6a2b572b5a0b5a8538253a3726072b052a8b086a0b2a032a08250531053b7a2b572b5a0b58073a853))).map Grid.toRows)
private def box30328_12_gram359_run32 : Option (Grid 12) := box30328_12_gram359_run32Rows.map Grid.ofRows
private theorem box30328_12_gram359_run32_eq : (box30328_12_gram359_run0.bind (run row30328Orientation.signs 32 0x652065878765607360528732653232a0652063b882b686736073b3a26572a372637287b032a0873063b853b7a2b572b5b3a2a372805286a0b2a032a082b6a2b572b5a0b5a8538253a3726072b052a8b086a0b2a032a08250531053b7a2b572b5a0b58073a853)) = box30328_12_gram359_run32 := by decide +kernel

private def box30328_12_gram359_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram359_run32.bind (run row30328Orientation.signs 19 0x652065878765607360528732653232a0652063b882b686736073b3a26572a372637287b032a0))).map Grid.toRows)
private def box30328_12_gram359_run64 : Option (Grid 12) := box30328_12_gram359_run64Rows.map Grid.ofRows
private theorem box30328_12_gram359_run64_eq : (box30328_12_gram359_run32.bind (run row30328Orientation.signs 19 0x652065878765607360528732653232a0652063b882b686736073b3a26572a372637287b032a0)) = box30328_12_gram359_run64 := by decide +kernel

private theorem box30328_12_gram359_run : box30328_12_gram358_left.bind (run row30328Orientation.signs 83 0x652065878765607360528732653232a0652063b882b686736073b3a26572a372637287b032a0873063b853b7a2b572b5b3a2a372805286a0b2a032a082b6a2b572b5a0b5a8538253a3726072b052a8b086a0b2a032a08250531053b7a2b572b5a0b58073a853b3a2a672a37231726072b052a8b087b0b2a072a032a0823071303120a8b7a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75b0755370) = box30328_12_gram359_run64 :=
  run_from_eq row30328Orientation.signs 32 51 0x652065878765607360528732653232a0652063b882b686736073b3a26572a372637287b032a0873063b853b7a2b572b5b3a2a372805286a0b2a032a082b6a2b572b5a0b5a8538253a3726072b052a8b086a0b2a032a08250531053b7a2b572b5a0b58073a853b3a2a672a37231726072b052a8b087b0b2a072a032a0823071303120a8b7a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75b0755370 box30328_12_gram359_run0_eq (run_from_eq row30328Orientation.signs 32 19 0x652065878765607360528732653232a0652063b882b686736073b3a26572a372637287b032a0873063b853b7a2b572b5b3a2a372805286a0b2a032a082b6a2b572b5a0b5a8538253a3726072b052a8b086a0b2a032a08250531053b7a2b572b5a0b58073a853 box30328_12_gram359_run32_eq (box30328_12_gram359_run64_eq))

def box30328_12_gram359 : Tree 12 := .close 83 0x652065878765607360528732653232a0652063b882b686736073b3a26572a372637287b032a0873063b853b7a2b572b5b3a2a372805286a0b2a032a082b6a2b572b5a0b5a8538253a3726072b052a8b086a0b2a032a08250531053b7a2b572b5a0b58073a853b3a2a672a37231726072b052a8b087b0b2a072a032a0823071303120a8b7a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75b0755370
private theorem box30328_12_gram359_checked : box30328_12_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram358_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram359_run (by decide +kernel)

private def box30328_12_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram358_right.bind (run row30328Orientation.signs 32 0x63b882b6a2b586758765653232a087306520b31063b886736073a37263726072b0528052b2a072a032a0b31063b882b6a2b5a0b5b0a586738253a3726372b052b2a032a063b88673a372637232a0b310531063b8b1a5a1758673a372637272a032a0317082307130b31063b8b1a571a5a1758673a372637232a031707130b31063b8a2b5a0b5b1a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b5a0b571a5b0a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_12_gram360_run0 : Option (Grid 12) := box30328_12_gram360_run0Rows.map Grid.ofRows
private theorem box30328_12_gram360_run0_eq : (box30328_12_gram358_right.bind (run row30328Orientation.signs 32 0x63b882b6a2b586758765653232a087306520b31063b886736073a37263726072b0528052b2a072a032a0b31063b882b6a2b5a0b5b0a586738253a3726372b052b2a032a063b88673a372637232a0b310531063b8b1a5a1758673a372637272a032a0317082307130b31063b8b1a571a5a1758673a372637232a031707130b31063b8a2b5a0b5b1a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b5a0b571a5b0a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75)) = box30328_12_gram360_run0 := by decide +kernel

private def box30328_12_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram360_run0.bind (run row30328Orientation.signs 32 0x63b882b6a2b586758765653232a087306520b31063b886736073a37263726072b0528052b2a072a032a0b31063b882b6a2b5a0b5b0a586738253a3726372b052b2a032a063b88673a372637232a0b310531063b8b1a5a1758673a372637272a032a0317082307130b31063b8b1a571a5a1758673a372637232a031707130b31063b8a2b5a0b5b1a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b5a0b571a5b0a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052))).map Grid.toRows)
private def box30328_12_gram360_run32 : Option (Grid 12) := box30328_12_gram360_run32Rows.map Grid.ofRows
private theorem box30328_12_gram360_run32_eq : (box30328_12_gram360_run0.bind (run row30328Orientation.signs 32 0x63b882b6a2b586758765653232a087306520b31063b886736073a37263726072b0528052b2a072a032a0b31063b882b6a2b5a0b5b0a586738253a3726372b052b2a032a063b88673a372637232a0b310531063b8b1a5a1758673a372637272a032a0317082307130b31063b8b1a571a5a1758673a372637232a031707130b31063b8a2b5a0b5b1a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b5a0b571a5b0a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052)) = box30328_12_gram360_run32 := by decide +kernel

private def box30328_12_gram360_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram360_run32.bind (run row30328Orientation.signs 32 0x63b882b6a2b586758765653232a087306520b31063b886736073a37263726072b0528052b2a072a032a0b31063b882b6a2b5a0b5b0a586738253a3726372b052b2a032a063b88673a372637232a0b310531063b8b1a5a1758673a372637272a032a0317082307130b31063b8b1a571a5a1758673a372637232a031707130b31063b8a2b5a0b5b1a58673b3a2))).map Grid.toRows)
private def box30328_12_gram360_run64 : Option (Grid 12) := box30328_12_gram360_run64Rows.map Grid.ofRows
private theorem box30328_12_gram360_run64_eq : (box30328_12_gram360_run32.bind (run row30328Orientation.signs 32 0x63b882b6a2b586758765653232a087306520b31063b886736073a37263726072b0528052b2a072a032a0b31063b882b6a2b5a0b5b0a586738253a3726372b052b2a032a063b88673a372637232a0b310531063b8b1a5a1758673a372637272a032a0317082307130b31063b8b1a571a5a1758673a372637232a031707130b31063b8a2b5a0b5b1a58673b3a2)) = box30328_12_gram360_run64 := by decide +kernel

private def box30328_12_gram360_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram360_run64.bind (run row30328Orientation.signs 32 0x63b882b6a2b586758765653232a087306520b31063b886736073a37263726072b0528052b2a072a032a0b31063b882b6a2b5a0b5b0a586738253a3726372b052b2a032a063b88673a3726372))).map Grid.toRows)
private def box30328_12_gram360_run96 : Option (Grid 12) := box30328_12_gram360_run96Rows.map Grid.ofRows
private theorem box30328_12_gram360_run96_eq : (box30328_12_gram360_run64.bind (run row30328Orientation.signs 32 0x63b882b6a2b586758765653232a087306520b31063b886736073a37263726072b0528052b2a072a032a0b31063b882b6a2b5a0b5b0a586738253a3726372b052b2a032a063b88673a3726372)) = box30328_12_gram360_run96 := by decide +kernel

private def box30328_12_gram360_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram360_run96.bind (run row30328Orientation.signs 6 0x63b882b6a2b5867587656532))).map Grid.toRows)
private def box30328_12_gram360_run128 : Option (Grid 12) := box30328_12_gram360_run128Rows.map Grid.ofRows
private theorem box30328_12_gram360_run128_eq : (box30328_12_gram360_run96.bind (run row30328Orientation.signs 6 0x63b882b6a2b5867587656532)) = box30328_12_gram360_run128 := by decide +kernel

private theorem box30328_12_gram360_run : box30328_12_gram358_right.bind (run row30328Orientation.signs 134 0x63b882b6a2b586758765653232a087306520b31063b886736073a37263726072b0528052b2a072a032a0b31063b882b6a2b5a0b5b0a586738253a3726372b052b2a032a063b88673a372637232a0b310531063b8b1a5a1758673a372637272a032a0317082307130b31063b8b1a571a5a1758673a372637232a031707130b31063b8a2b5a0b5b1a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b5a0b571a5b0a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75) = box30328_12_gram360_run128 :=
  run_from_eq row30328Orientation.signs 32 102 0x63b882b6a2b586758765653232a087306520b31063b886736073a37263726072b0528052b2a072a032a0b31063b882b6a2b5a0b5b0a586738253a3726372b052b2a032a063b88673a372637232a0b310531063b8b1a5a1758673a372637272a032a0317082307130b31063b8b1a571a5a1758673a372637232a031707130b31063b8a2b5a0b5b1a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b5a0b571a5b0a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75 box30328_12_gram360_run0_eq (run_from_eq row30328Orientation.signs 32 70 0x63b882b6a2b586758765653232a087306520b31063b886736073a37263726072b0528052b2a072a032a0b31063b882b6a2b5a0b5b0a586738253a3726372b052b2a032a063b88673a372637232a0b310531063b8b1a5a1758673a372637272a032a0317082307130b31063b8b1a571a5a1758673a372637232a031707130b31063b8a2b5a0b5b1a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b5a0b571a5b0a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052 box30328_12_gram360_run32_eq (run_from_eq row30328Orientation.signs 32 38 0x63b882b6a2b586758765653232a087306520b31063b886736073a37263726072b0528052b2a072a032a0b31063b882b6a2b5a0b5b0a586738253a3726372b052b2a032a063b88673a372637232a0b310531063b8b1a5a1758673a372637272a032a0317082307130b31063b8b1a571a5a1758673a372637232a031707130b31063b8a2b5a0b5b1a58673b3a2 box30328_12_gram360_run64_eq (run_from_eq row30328Orientation.signs 32 6 0x63b882b6a2b586758765653232a087306520b31063b886736073a37263726072b0528052b2a072a032a0b31063b882b6a2b5a0b5b0a586738253a3726372b052b2a032a063b88673a3726372 box30328_12_gram360_run96_eq (box30328_12_gram360_run128_eq))))

private def box30328_12_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram360_run128 0 0 0 5 (171290758699651) false).map Grid.toRows)
private def box30328_12_gram360_left : Option (Grid 12) := box30328_12_gram360_leftRows.map Grid.ofRows
private theorem box30328_12_gram360_left_eq : splitChild? row30328Orientation.signs box30328_12_gram360_run128 0 0 0 5 (171290758699651) false = box30328_12_gram360_left := by decide +kernel

private def box30328_12_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram360_run128 0 0 0 5 (171290758699651) true).map Grid.toRows)
private def box30328_12_gram360_right : Option (Grid 12) := box30328_12_gram360_rightRows.map Grid.ofRows
private theorem box30328_12_gram360_right_eq : splitChild? row30328Orientation.signs box30328_12_gram360_run128 0 0 0 5 (171290758699651) true = box30328_12_gram360_right := by decide +kernel

private def box30328_12_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram360_left.bind (run row30328Orientation.signs 2 0x80738052))).map Grid.toRows)
private def box30328_12_gram361_run0 : Option (Grid 12) := box30328_12_gram361_run0Rows.map Grid.ofRows
private theorem box30328_12_gram361_run0_eq : (box30328_12_gram360_left.bind (run row30328Orientation.signs 2 0x80738052)) = box30328_12_gram361_run0 := by decide +kernel

private theorem box30328_12_gram361_run : box30328_12_gram360_left.bind (run row30328Orientation.signs 2 0x80738052) = box30328_12_gram361_run0 :=
  box30328_12_gram361_run0_eq

def box30328_12_gram361 : Tree 12 := .close 2 0x80738052
private theorem box30328_12_gram361_checked : box30328_12_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram360_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram361_run (by decide +kernel)

private def box30328_12_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram360_right.bind (run row30328Orientation.signs 5 0x76535382653232a05310))).map Grid.toRows)
private def box30328_12_gram362_run0 : Option (Grid 12) := box30328_12_gram362_run0Rows.map Grid.ofRows
private theorem box30328_12_gram362_run0_eq : (box30328_12_gram360_right.bind (run row30328Orientation.signs 5 0x76535382653232a05310)) = box30328_12_gram362_run0 := by decide +kernel

private theorem box30328_12_gram362_run : box30328_12_gram360_right.bind (run row30328Orientation.signs 5 0x76535382653232a05310) = box30328_12_gram362_run0 :=
  box30328_12_gram362_run0_eq

def box30328_12_gram362 : Tree 12 := .close 5 0x76535382653232a05310
private theorem box30328_12_gram362_checked : box30328_12_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram360_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram362_run (by decide +kernel)

def box30328_12_gram360 : Tree 12 := .split 134 0x63b882b6a2b586758765653232a087306520b31063b886736073a37263726072b0528052b2a072a032a0b31063b882b6a2b5a0b5b0a586738253a3726372b052b2a032a063b88673a372637232a0b310531063b8b1a5a1758673a372637272a032a0317082307130b31063b8b1a571a5a1758673a372637232a031707130b31063b8a2b5a0b5b1a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b5a0b571a5b0a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b0a787b5a0b5b0a5ba75 0 5 (171290758699651) box30328_12_gram361 box30328_12_gram362
private theorem box30328_12_gram360_checked : box30328_12_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram358_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram360_run box30328_12_gram360_left_eq box30328_12_gram360_right_eq box30328_12_gram361_checked box30328_12_gram362_checked

def box30328_12_gram358 : Tree 12 := .split 3 0xa372327072a0 5 7 (-140054615874931) box30328_12_gram359 box30328_12_gram360
private theorem box30328_12_gram358_checked : box30328_12_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram357_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram358_run box30328_12_gram358_left_eq box30328_12_gram358_right_eq box30328_12_gram359_checked box30328_12_gram360_checked

private def box30328_12_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram357_right.bind (run row30328Orientation.signs 32 0x80767685867587658073605287b087306520b0a58073607365728052605287b065a0825063b882b6b376a0b58073605287b086a065a0b2a072a06370a85063b8a8b7b376b076a0b5b0a580736052b27187b086a065a06370a85082307130a0b5b0a5a8738073a6726572a372637231727152605287b072a07120b0a7a0b5b0a5b075a07380736572327072507230))).map Grid.toRows)
private def box30328_12_gram363_run0 : Option (Grid 12) := box30328_12_gram363_run0Rows.map Grid.ofRows
private theorem box30328_12_gram363_run0_eq : (box30328_12_gram357_right.bind (run row30328Orientation.signs 32 0x80767685867587658073605287b087306520b0a58073607365728052605287b065a0825063b882b6b376a0b58073605287b086a065a0b2a072a06370a85063b8a8b7b376b076a0b5b0a580736052b27187b086a065a06370a85082307130a0b5b0a5a8738073a6726572a372637231727152605287b072a07120b0a7a0b5b0a5b075a07380736572327072507230)) = box30328_12_gram363_run0 := by decide +kernel

private def box30328_12_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram363_run0.bind (run row30328Orientation.signs 32 0x80767685867587658073605287b087306520b0a58073607365728052605287b065a0825063b882b6b376a0b58073605287b086a065a0b2a072a06370a85063b8a8b7b376b076a0b5b0a580736052))).map Grid.toRows)
private def box30328_12_gram363_run32 : Option (Grid 12) := box30328_12_gram363_run32Rows.map Grid.ofRows
private theorem box30328_12_gram363_run32_eq : (box30328_12_gram363_run0.bind (run row30328Orientation.signs 32 0x80767685867587658073605287b087306520b0a58073607365728052605287b065a0825063b882b6b376a0b58073605287b086a065a0b2a072a06370a85063b8a8b7b376b076a0b5b0a580736052)) = box30328_12_gram363_run32 := by decide +kernel

private def box30328_12_gram363_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram363_run32.bind (run row30328Orientation.signs 7 0x80767685867587658073605287b0))).map Grid.toRows)
private def box30328_12_gram363_run64 : Option (Grid 12) := box30328_12_gram363_run64Rows.map Grid.ofRows
private theorem box30328_12_gram363_run64_eq : (box30328_12_gram363_run32.bind (run row30328Orientation.signs 7 0x80767685867587658073605287b0)) = box30328_12_gram363_run64 := by decide +kernel

private theorem box30328_12_gram363_run : box30328_12_gram357_right.bind (run row30328Orientation.signs 71 0x80767685867587658073605287b087306520b0a58073607365728052605287b065a0825063b882b6b376a0b58073605287b086a065a0b2a072a06370a85063b8a8b7b376b076a0b5b0a580736052b27187b086a065a06370a85082307130a0b5b0a5a8738073a6726572a372637231727152605287b072a07120b0a7a0b5b0a5b075a07380736572327072507230) = box30328_12_gram363_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x80767685867587658073605287b087306520b0a58073607365728052605287b065a0825063b882b6b376a0b58073605287b086a065a0b2a072a06370a85063b8a8b7b376b076a0b5b0a580736052b27187b086a065a06370a85082307130a0b5b0a5a8738073a6726572a372637231727152605287b072a07120b0a7a0b5b0a5b075a07380736572327072507230 box30328_12_gram363_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x80767685867587658073605287b087306520b0a58073607365728052605287b065a0825063b882b6b376a0b58073605287b086a065a0b2a072a06370a85063b8a8b7b376b076a0b5b0a580736052 box30328_12_gram363_run32_eq (box30328_12_gram363_run64_eq))

def box30328_12_gram363 : Tree 12 := .close 71 0x80767685867587658073605287b087306520b0a58073607365728052605287b065a0825063b882b6b376a0b58073605287b086a065a0b2a072a06370a85063b8a8b7b376b076a0b5b0a580736052b27187b086a065a06370a85082307130a0b5b0a5a8738073a6726572a372637231727152605287b072a07120b0a7a0b5b0a5b075a07380736572327072507230
private theorem box30328_12_gram363_checked : box30328_12_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram357_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram363_run (by decide +kernel)

def box30328_12_gram357 : Tree 12 := .split 4 0xa0b5b0a5b0a72150 0 7 (136392300865726) box30328_12_gram358 box30328_12_gram363
private theorem box30328_12_gram357_checked : box30328_12_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram356_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram357_run box30328_12_gram357_left_eq box30328_12_gram357_right_eq box30328_12_gram358_checked box30328_12_gram363_checked

private def box30328_12_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram356_right.bind (run row30328Orientation.signs 6 0xb0a5a0b5b0a5b075a0522150))).map Grid.toRows)
private def box30328_12_gram364_run0 : Option (Grid 12) := box30328_12_gram364_run0Rows.map Grid.ofRows
private theorem box30328_12_gram364_run0_eq : (box30328_12_gram356_right.bind (run row30328Orientation.signs 6 0xb0a5a0b5b0a5b075a0522150)) = box30328_12_gram364_run0 := by decide +kernel

private theorem box30328_12_gram364_run : box30328_12_gram356_right.bind (run row30328Orientation.signs 6 0xb0a5a0b5b0a5b075a0522150) = box30328_12_gram364_run0 :=
  box30328_12_gram364_run0_eq

private def box30328_12_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram364_run0 0 0 0 7 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram364_left : Option (Grid 12) := box30328_12_gram364_leftRows.map Grid.ofRows
private theorem box30328_12_gram364_left_eq : splitChild? row30328Orientation.signs box30328_12_gram364_run0 0 0 0 7 (136392300865726) false = box30328_12_gram364_left := by decide +kernel

private def box30328_12_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram364_run0 0 0 0 7 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram364_right : Option (Grid 12) := box30328_12_gram364_rightRows.map Grid.ofRows
private theorem box30328_12_gram364_right_eq : splitChild? row30328Orientation.signs box30328_12_gram364_run0 0 0 0 7 (136392300865726) true = box30328_12_gram364_right := by decide +kernel

private def box30328_12_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram364_left.bind (run row30328Orientation.signs 29 0xb376a3726372a17232a086707130312063b8b37671a58073a3726372a17232a0867071303120a37287b032a08073a372607287b072a032a0a370))).map Grid.toRows)
private def box30328_12_gram365_run0 : Option (Grid 12) := box30328_12_gram365_run0Rows.map Grid.ofRows
private theorem box30328_12_gram365_run0_eq : (box30328_12_gram364_left.bind (run row30328Orientation.signs 29 0xb376a3726372a17232a086707130312063b8b37671a58073a3726372a17232a0867071303120a37287b032a08073a372607287b072a032a0a370)) = box30328_12_gram365_run0 := by decide +kernel

private theorem box30328_12_gram365_run : box30328_12_gram364_left.bind (run row30328Orientation.signs 29 0xb376a3726372a17232a086707130312063b8b37671a58073a3726372a17232a0867071303120a37287b032a08073a372607287b072a032a0a370) = box30328_12_gram365_run0 :=
  box30328_12_gram365_run0_eq

private def box30328_12_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram365_run0 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram365_left : Option (Grid 12) := box30328_12_gram365_leftRows.map Grid.ofRows
private theorem box30328_12_gram365_left_eq : splitChild? row30328Orientation.signs box30328_12_gram365_run0 0 0 5 7 (-140054615874931) false = box30328_12_gram365_left := by decide +kernel

private def box30328_12_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram365_run0 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram365_right : Option (Grid 12) := box30328_12_gram365_rightRows.map Grid.ofRows
private theorem box30328_12_gram365_right_eq : splitChild? row30328Orientation.signs box30328_12_gram365_run0 0 0 5 7 (-140054615874931) true = box30328_12_gram365_right := by decide +kernel

private def box30328_12_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram365_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram366_run0 : Option (Grid 12) := box30328_12_gram366_run0Rows.map Grid.ofRows
private theorem box30328_12_gram366_run0_eq : (box30328_12_gram365_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram366_run0 := by decide +kernel

private theorem box30328_12_gram366_run : box30328_12_gram365_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram366_run0 :=
  box30328_12_gram366_run0_eq

def box30328_12_gram366 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram366_checked : box30328_12_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram365_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram366_run (by decide +kernel)

private def box30328_12_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram365_right.bind (run row30328Orientation.signs 32 0x105353825082853282a032a03170a82085205310a8b782b6a2b5a0b571a5867380738253a3726372317287b0a1b0b2a082a072a032a063b8a8b7b3a7b0a7a0b571a5b0a5ba75b075a075a853537082305310))).map Grid.toRows)
private def box30328_12_gram367_run0 : Option (Grid 12) := box30328_12_gram367_run0Rows.map Grid.ofRows
private theorem box30328_12_gram367_run0_eq : (box30328_12_gram365_right.bind (run row30328Orientation.signs 32 0x105353825082853282a032a03170a82085205310a8b782b6a2b5a0b571a5867380738253a3726372317287b0a1b0b2a082a072a032a063b8a8b7b3a7b0a7a0b571a5b0a5ba75b075a075a853537082305310)) = box30328_12_gram367_run0 := by decide +kernel

private def box30328_12_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram367_run0.bind (run row30328Orientation.signs 9 0x105353825082853282a032a03170a8208520))).map Grid.toRows)
private def box30328_12_gram367_run32 : Option (Grid 12) := box30328_12_gram367_run32Rows.map Grid.ofRows
private theorem box30328_12_gram367_run32_eq : (box30328_12_gram367_run0.bind (run row30328Orientation.signs 9 0x105353825082853282a032a03170a8208520)) = box30328_12_gram367_run32 := by decide +kernel

private theorem box30328_12_gram367_run : box30328_12_gram365_right.bind (run row30328Orientation.signs 41 0x105353825082853282a032a03170a82085205310a8b782b6a2b5a0b571a5867380738253a3726372317287b0a1b0b2a082a072a032a063b8a8b7b3a7b0a7a0b571a5b0a5ba75b075a075a853537082305310) = box30328_12_gram367_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x105353825082853282a032a03170a82085205310a8b782b6a2b5a0b571a5867380738253a3726372317287b0a1b0b2a082a072a032a063b8a8b7b3a7b0a7a0b571a5b0a5ba75b075a075a853537082305310 box30328_12_gram367_run0_eq (box30328_12_gram367_run32_eq)

def box30328_12_gram367 : Tree 12 := .close 41 0x105353825082853282a032a03170a82085205310a8b782b6a2b5a0b571a5867380738253a3726372317287b0a1b0b2a082a072a032a063b8a8b7b3a7b0a7a0b571a5b0a5ba75b075a075a853537082305310
private theorem box30328_12_gram367_checked : box30328_12_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram365_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram367_run (by decide +kernel)

def box30328_12_gram365 : Tree 12 := .split 29 0xb376a3726372a17232a086707130312063b8b37671a58073a3726372a17232a0867071303120a37287b032a08073a372607287b072a032a0a370 5 7 (-140054615874931) box30328_12_gram366 box30328_12_gram367
private theorem box30328_12_gram365_checked : box30328_12_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram364_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram365_run box30328_12_gram365_left_eq box30328_12_gram365_right_eq box30328_12_gram366_checked box30328_12_gram367_checked

private def box30328_12_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram364_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram368_run0 : Option (Grid 12) := box30328_12_gram368_run0Rows.map Grid.ofRows
private theorem box30328_12_gram368_run0_eq : (box30328_12_gram364_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram368_run0 := by decide +kernel

private theorem box30328_12_gram368_run : box30328_12_gram364_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram368_run0 :=
  box30328_12_gram368_run0_eq

def box30328_12_gram368 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram368_checked : box30328_12_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram364_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram368_run (by decide +kernel)

def box30328_12_gram364 : Tree 12 := .split 6 0xb0a5a0b5b0a5b075a0522150 0 7 (136392300865726) box30328_12_gram365 box30328_12_gram368
private theorem box30328_12_gram364_checked : box30328_12_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram356_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram364_run box30328_12_gram364_left_eq box30328_12_gram364_right_eq box30328_12_gram365_checked box30328_12_gram368_checked

def box30328_12_gram356 : Tree 12 := .split 1 0xba75 0 5 (182923577977626) box30328_12_gram357 box30328_12_gram364
private theorem box30328_12_gram356_checked : box30328_12_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram354_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram356_run box30328_12_gram356_left_eq box30328_12_gram356_right_eq box30328_12_gram357_checked box30328_12_gram364_checked

def box30328_12_gram354 : Tree 12 := .split 1 0x8073 5 7 (-162099482761146) box30328_12_gram355 box30328_12_gram356
private theorem box30328_12_gram354_checked : box30328_12_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram353_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram354_run box30328_12_gram354_left_eq box30328_12_gram354_right_eq box30328_12_gram355_checked box30328_12_gram356_checked

private def box30328_12_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram353_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_12_gram369_run0 : Option (Grid 12) := box30328_12_gram369_run0Rows.map Grid.ofRows
private theorem box30328_12_gram369_run0_eq : (box30328_12_gram353_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_12_gram369_run0 := by decide +kernel

private theorem box30328_12_gram369_run : box30328_12_gram353_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_12_gram369_run0 :=
  box30328_12_gram369_run0_eq

def box30328_12_gram369 : Tree 12 := .close 1 0x7150
private theorem box30328_12_gram369_checked : box30328_12_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram353_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram369_run (by decide +kernel)

def box30328_12_gram353 : Tree 12 := .split 0 0x0 0 7 (159657939421676) box30328_12_gram354 box30328_12_gram369
theorem box30328_12_gram353_checked : box30328_12_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram301_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram353_run box30328_12_gram353_left_eq box30328_12_gram353_right_eq box30328_12_gram354_checked box30328_12_gram369_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
