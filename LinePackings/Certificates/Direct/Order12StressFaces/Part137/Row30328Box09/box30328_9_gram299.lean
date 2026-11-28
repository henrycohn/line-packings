module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box09.Bounds

/-! # Gram checks for row 30328 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_9_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram253_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_9_gram299_run0 : Option (Grid 12) := box30328_9_gram299_run0Rows.map Grid.ofRows
private theorem box30328_9_gram299_run0_eq : (box30328_9_gram253_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_9_gram299_run0 := by decide +kernel

private theorem box30328_9_gram299_run : box30328_9_gram253_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_9_gram299_run0 :=
  box30328_9_gram299_run0_eq

private def box30328_9_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram299_run0 0 0 0 7 (158837298165003) false).map Grid.toRows)
private def box30328_9_gram299_left : Option (Grid 12) := box30328_9_gram299_leftRows.map Grid.ofRows
private theorem box30328_9_gram299_left_eq : splitChild? row30328Orientation.signs box30328_9_gram299_run0 0 0 0 7 (158837298165003) false = box30328_9_gram299_left := by decide +kernel

private def box30328_9_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram299_run0 0 0 0 7 (158837298165003) true).map Grid.toRows)
private def box30328_9_gram299_right : Option (Grid 12) := box30328_9_gram299_rightRows.map Grid.ofRows
private theorem box30328_9_gram299_right_eq : splitChild? row30328Orientation.signs box30328_9_gram299_run0 0 0 0 7 (158837298165003) true = box30328_9_gram299_right := by decide +kernel

private theorem box30328_9_gram300_run : box30328_9_gram299_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram299_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram299_left

private def box30328_9_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram299_left 0 0 5 7 (-160922520053314) false).map Grid.toRows)
private def box30328_9_gram300_left : Option (Grid 12) := box30328_9_gram300_leftRows.map Grid.ofRows
private theorem box30328_9_gram300_left_eq : splitChild? row30328Orientation.signs box30328_9_gram299_left 0 0 5 7 (-160922520053314) false = box30328_9_gram300_left := by decide +kernel

private def box30328_9_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram299_left 0 0 5 7 (-160922520053314) true).map Grid.toRows)
private def box30328_9_gram300_right : Option (Grid 12) := box30328_9_gram300_rightRows.map Grid.ofRows
private theorem box30328_9_gram300_right_eq : splitChild? row30328Orientation.signs box30328_9_gram299_left 0 0 5 7 (-160922520053314) true = box30328_9_gram300_right := by decide +kernel

private def box30328_9_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram300_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_9_gram301_run0 : Option (Grid 12) := box30328_9_gram301_run0Rows.map Grid.ofRows
private theorem box30328_9_gram301_run0_eq : (box30328_9_gram300_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_9_gram301_run0 := by decide +kernel

private theorem box30328_9_gram301_run : box30328_9_gram300_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_9_gram301_run0 :=
  box30328_9_gram301_run0_eq

def box30328_9_gram301 : Tree 12 := .close 1 0x7150
private theorem box30328_9_gram301_checked : box30328_9_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram300_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram301_run (by decide +kernel)

private def box30328_9_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram300_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_9_gram302_run0 : Option (Grid 12) := box30328_9_gram302_run0Rows.map Grid.ofRows
private theorem box30328_9_gram302_run0_eq : (box30328_9_gram300_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_9_gram302_run0 := by decide +kernel

private theorem box30328_9_gram302_run : box30328_9_gram300_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_9_gram302_run0 :=
  box30328_9_gram302_run0_eq

private def box30328_9_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram302_run0 0 0 0 5 (182236180419090) false).map Grid.toRows)
private def box30328_9_gram302_left : Option (Grid 12) := box30328_9_gram302_leftRows.map Grid.ofRows
private theorem box30328_9_gram302_left_eq : splitChild? row30328Orientation.signs box30328_9_gram302_run0 0 0 0 5 (182236180419090) false = box30328_9_gram302_left := by decide +kernel

private def box30328_9_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram302_run0 0 0 0 5 (182236180419090) true).map Grid.toRows)
private def box30328_9_gram302_right : Option (Grid 12) := box30328_9_gram302_rightRows.map Grid.ofRows
private theorem box30328_9_gram302_right_eq : splitChild? row30328Orientation.signs box30328_9_gram302_run0 0 0 0 5 (182236180419090) true = box30328_9_gram302_right := by decide +kernel

private def box30328_9_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram302_left.bind (run row30328Orientation.signs 3 0xb052b2512150))).map Grid.toRows)
private def box30328_9_gram303_run0 : Option (Grid 12) := box30328_9_gram303_run0Rows.map Grid.ofRows
private theorem box30328_9_gram303_run0_eq : (box30328_9_gram302_left.bind (run row30328Orientation.signs 3 0xb052b2512150)) = box30328_9_gram303_run0 := by decide +kernel

private theorem box30328_9_gram303_run : box30328_9_gram302_left.bind (run row30328Orientation.signs 3 0xb052b2512150) = box30328_9_gram303_run0 :=
  box30328_9_gram303_run0_eq

private def box30328_9_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram303_run0 0 0 0 7 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram303_left : Option (Grid 12) := box30328_9_gram303_leftRows.map Grid.ofRows
private theorem box30328_9_gram303_left_eq : splitChild? row30328Orientation.signs box30328_9_gram303_run0 0 0 0 7 (135438415910916) false = box30328_9_gram303_left := by decide +kernel

private def box30328_9_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram303_run0 0 0 0 7 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram303_right : Option (Grid 12) := box30328_9_gram303_rightRows.map Grid.ofRows
private theorem box30328_9_gram303_right_eq : splitChild? row30328Orientation.signs box30328_9_gram303_run0 0 0 0 7 (135438415910916) true = box30328_9_gram303_right := by decide +kernel

private def box30328_9_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram303_left.bind (run row30328Orientation.signs 2 0x327072a0))).map Grid.toRows)
private def box30328_9_gram304_run0 : Option (Grid 12) := box30328_9_gram304_run0Rows.map Grid.ofRows
private theorem box30328_9_gram304_run0_eq : (box30328_9_gram303_left.bind (run row30328Orientation.signs 2 0x327072a0)) = box30328_9_gram304_run0 := by decide +kernel

private theorem box30328_9_gram304_run : box30328_9_gram303_left.bind (run row30328Orientation.signs 2 0x327072a0) = box30328_9_gram304_run0 :=
  box30328_9_gram304_run0_eq

private def box30328_9_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram304_run0 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram304_left : Option (Grid 12) := box30328_9_gram304_leftRows.map Grid.ofRows
private theorem box30328_9_gram304_left_eq : splitChild? row30328Orientation.signs box30328_9_gram304_run0 0 0 5 7 (-138566248743382) false = box30328_9_gram304_left := by decide +kernel

private def box30328_9_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram304_run0 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram304_right : Option (Grid 12) := box30328_9_gram304_rightRows.map Grid.ofRows
private theorem box30328_9_gram304_right_eq : splitChild? row30328Orientation.signs box30328_9_gram304_run0 0 0 5 7 (-138566248743382) true = box30328_9_gram304_right := by decide +kernel

private def box30328_9_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram304_left.bind (run row30328Orientation.signs 32 0x8520827680737263825386728052873287b032a063b882b6a2b586736372805287b0b2a032a0873063b882b6a372805286a032a082b6a2b5a0b58073a8538253b3a2a672a372b05287b086a0b2a032a05310a853a3726072a8b072a032a03170823071305310a8b753b7a2b5a0b58073b3a2a672a3723172b05287b0b2a072a032a07130a2b5a0b571a58073a3723172b05287b0a1b0b2a072a032a0a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_9_gram305_run0 : Option (Grid 12) := box30328_9_gram305_run0Rows.map Grid.ofRows
private theorem box30328_9_gram305_run0_eq : (box30328_9_gram304_left.bind (run row30328Orientation.signs 32 0x8520827680737263825386728052873287b032a063b882b6a2b586736372805287b0b2a032a0873063b882b6a372805286a032a082b6a2b5a0b58073a8538253b3a2a672a372b05287b086a0b2a032a05310a853a3726072a8b072a032a03170823071305310a8b753b7a2b5a0b58073b3a2a672a3723172b05287b0b2a072a032a07130a2b5a0b571a58073a3723172b05287b0a1b0b2a072a032a0a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75)) = box30328_9_gram305_run0 := by decide +kernel

private def box30328_9_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram305_run0.bind (run row30328Orientation.signs 32 0x8520827680737263825386728052873287b032a063b882b6a2b586736372805287b0b2a032a0873063b882b6a372805286a032a082b6a2b5a0b58073a8538253b3a2a672a372b05287b086a0b2a032a05310a853a3726072a8b072a032a03170823071305310a8b753b7a2b5a0b58073b3a2a672a3723172b052))).map Grid.toRows)
private def box30328_9_gram305_run32 : Option (Grid 12) := box30328_9_gram305_run32Rows.map Grid.ofRows
private theorem box30328_9_gram305_run32_eq : (box30328_9_gram305_run0.bind (run row30328Orientation.signs 32 0x8520827680737263825386728052873287b032a063b882b6a2b586736372805287b0b2a032a0873063b882b6a372805286a032a082b6a2b5a0b58073a8538253b3a2a672a372b05287b086a0b2a032a05310a853a3726072a8b072a032a03170823071305310a8b753b7a2b5a0b58073b3a2a672a3723172b052)) = box30328_9_gram305_run32 := by decide +kernel

private def box30328_9_gram305_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram305_run32.bind (run row30328Orientation.signs 29 0x8520827680737263825386728052873287b032a063b882b6a2b586736372805287b0b2a032a0873063b882b6a372805286a032a082b6a2b5a0b5))).map Grid.toRows)
private def box30328_9_gram305_run64 : Option (Grid 12) := box30328_9_gram305_run64Rows.map Grid.ofRows
private theorem box30328_9_gram305_run64_eq : (box30328_9_gram305_run32.bind (run row30328Orientation.signs 29 0x8520827680737263825386728052873287b032a063b882b6a2b586736372805287b0b2a032a0873063b882b6a372805286a032a082b6a2b5a0b5)) = box30328_9_gram305_run64 := by decide +kernel

private theorem box30328_9_gram305_run : box30328_9_gram304_left.bind (run row30328Orientation.signs 93 0x8520827680737263825386728052873287b032a063b882b6a2b586736372805287b0b2a032a0873063b882b6a372805286a032a082b6a2b5a0b58073a8538253b3a2a672a372b05287b086a0b2a032a05310a853a3726072a8b072a032a03170823071305310a8b753b7a2b5a0b58073b3a2a672a3723172b05287b0b2a072a032a07130a2b5a0b571a58073a3723172b05287b0a1b0b2a072a032a0a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75) = box30328_9_gram305_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0x8520827680737263825386728052873287b032a063b882b6a2b586736372805287b0b2a032a0873063b882b6a372805286a032a082b6a2b5a0b58073a8538253b3a2a672a372b05287b086a0b2a032a05310a853a3726072a8b072a032a03170823071305310a8b753b7a2b5a0b58073b3a2a672a3723172b05287b0b2a072a032a07130a2b5a0b571a58073a3723172b05287b0a1b0b2a072a032a0a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75 box30328_9_gram305_run0_eq (run_from_eq row30328Orientation.signs 32 29 0x8520827680737263825386728052873287b032a063b882b6a2b586736372805287b0b2a032a0873063b882b6a372805286a032a082b6a2b5a0b58073a8538253b3a2a672a372b05287b086a0b2a032a05310a853a3726072a8b072a032a03170823071305310a8b753b7a2b5a0b58073b3a2a672a3723172b052 box30328_9_gram305_run32_eq (box30328_9_gram305_run64_eq))

def box30328_9_gram305 : Tree 12 := .close 93 0x8520827680737263825386728052873287b032a063b882b6a2b586736372805287b0b2a032a0873063b882b6a372805286a032a082b6a2b5a0b58073a8538253b3a2a672a372b05287b086a0b2a032a05310a853a3726072a8b072a032a03170823071305310a8b753b7a2b5a0b58073b3a2a672a3723172b05287b0b2a072a032a07130a2b5a0b571a58073a3723172b05287b0a1b0b2a072a032a0a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75
private theorem box30328_9_gram305_checked : box30328_9_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram304_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram305_run (by decide +kernel)

private def box30328_9_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram304_right.bind (run row30328Orientation.signs 32 0x853232a0a3b782b65376a2b56385b2757263865382536372653272a032a06520b31063b8a3b753b7a2b58673b07360736372b052a051b2a032a0b31063b8b1a5a1758673b073a372637272a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5b1a571a5a175b3a2a372a1723172b052b2a072a032a086707130a2b572b5a0b571a5a372a17231726072b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a58073a372b052b2a072a0b3a7b0a787b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_9_gram306_run0 : Option (Grid 12) := box30328_9_gram306_run0Rows.map Grid.ofRows
private theorem box30328_9_gram306_run0_eq : (box30328_9_gram304_right.bind (run row30328Orientation.signs 32 0x853232a0a3b782b65376a2b56385b2757263865382536372653272a032a06520b31063b8a3b753b7a2b58673b07360736372b052a051b2a032a0b31063b8b1a5a1758673b073a372637272a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5b1a571a5a175b3a2a372a1723172b052b2a072a032a086707130a2b572b5a0b571a5a372a17231726072b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a58073a372b052b2a072a0b3a7b0a787b5a0b5b0a5ba75)) = box30328_9_gram306_run0 := by decide +kernel

private def box30328_9_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram306_run0.bind (run row30328Orientation.signs 32 0x853232a0a3b782b65376a2b56385b2757263865382536372653272a032a06520b31063b8a3b753b7a2b58673b07360736372b052a051b2a032a0b31063b8b1a5a1758673b073a372637272a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5b1a571a5a175b3a2a372a1723172b052b2a072a032a086707130a2b572b5a0b571a5a372a17231726072b052b2a072a032a07130a2b572b5a0b571a5b0a5))).map Grid.toRows)
private def box30328_9_gram306_run32 : Option (Grid 12) := box30328_9_gram306_run32Rows.map Grid.ofRows
private theorem box30328_9_gram306_run32_eq : (box30328_9_gram306_run0.bind (run row30328Orientation.signs 32 0x853232a0a3b782b65376a2b56385b2757263865382536372653272a032a06520b31063b8a3b753b7a2b58673b07360736372b052a051b2a032a0b31063b8b1a5a1758673b073a372637272a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5b1a571a5a175b3a2a372a1723172b052b2a072a032a086707130a2b572b5a0b571a5a372a17231726072b052b2a072a032a07130a2b572b5a0b571a5b0a5)) = box30328_9_gram306_run32 := by decide +kernel

private def box30328_9_gram306_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram306_run32.bind (run row30328Orientation.signs 32 0x853232a0a3b782b65376a2b56385b2757263865382536372653272a032a06520b31063b8a3b753b7a2b58673b07360736372b052a051b2a032a0b31063b8b1a5a1758673b073a372637272a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b5))).map Grid.toRows)
private def box30328_9_gram306_run64 : Option (Grid 12) := box30328_9_gram306_run64Rows.map Grid.ofRows
private theorem box30328_9_gram306_run64_eq : (box30328_9_gram306_run32.bind (run row30328Orientation.signs 32 0x853232a0a3b782b65376a2b56385b2757263865382536372653272a032a06520b31063b8a3b753b7a2b58673b07360736372b052a051b2a032a0b31063b8b1a5a1758673b073a372637272a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b5)) = box30328_9_gram306_run64 := by decide +kernel

private def box30328_9_gram306_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram306_run64.bind (run row30328Orientation.signs 30 0x853232a0a3b782b65376a2b56385b2757263865382536372653272a032a06520b31063b8a3b753b7a2b58673b07360736372b052a051b2a032a0b310))).map Grid.toRows)
private def box30328_9_gram306_run96 : Option (Grid 12) := box30328_9_gram306_run96Rows.map Grid.ofRows
private theorem box30328_9_gram306_run96_eq : (box30328_9_gram306_run64.bind (run row30328Orientation.signs 30 0x853232a0a3b782b65376a2b56385b2757263865382536372653272a032a06520b31063b8a3b753b7a2b58673b07360736372b052a051b2a032a0b310)) = box30328_9_gram306_run96 := by decide +kernel

private theorem box30328_9_gram306_run : box30328_9_gram304_right.bind (run row30328Orientation.signs 126 0x853232a0a3b782b65376a2b56385b2757263865382536372653272a032a06520b31063b8a3b753b7a2b58673b07360736372b052a051b2a032a0b31063b8b1a5a1758673b073a372637272a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5b1a571a5a175b3a2a372a1723172b052b2a072a032a086707130a2b572b5a0b571a5a372a17231726072b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a58073a372b052b2a072a0b3a7b0a787b5a0b5b0a5ba75) = box30328_9_gram306_run96 :=
  run_from_eq row30328Orientation.signs 32 94 0x853232a0a3b782b65376a2b56385b2757263865382536372653272a032a06520b31063b8a3b753b7a2b58673b07360736372b052a051b2a032a0b31063b8b1a5a1758673b073a372637272a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5b1a571a5a175b3a2a372a1723172b052b2a072a032a086707130a2b572b5a0b571a5a372a17231726072b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a58073a372b052b2a072a0b3a7b0a787b5a0b5b0a5ba75 box30328_9_gram306_run0_eq (run_from_eq row30328Orientation.signs 32 62 0x853232a0a3b782b65376a2b56385b2757263865382536372653272a032a06520b31063b8a3b753b7a2b58673b07360736372b052a051b2a032a0b31063b8b1a5a1758673b073a372637272a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5b1a571a5a175b3a2a372a1723172b052b2a072a032a086707130a2b572b5a0b571a5a372a17231726072b052b2a072a032a07130a2b572b5a0b571a5b0a5 box30328_9_gram306_run32_eq (run_from_eq row30328Orientation.signs 32 30 0x853232a0a3b782b65376a2b56385b2757263865382536372653272a032a06520b31063b8a3b753b7a2b58673b07360736372b052a051b2a032a0b31063b8b1a5a1758673b073a372637272a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b5 box30328_9_gram306_run64_eq (box30328_9_gram306_run96_eq)))

def box30328_9_gram306 : Tree 12 := .close 126 0x853232a0a3b782b65376a2b56385b2757263865382536372653272a032a06520b31063b8a3b753b7a2b58673b07360736372b052a051b2a032a0b31063b8b1a5a1758673b073a372637272a032a07130b310531063b8a2b572b5a0b5b1a5a1758673b073a3726372b052b27172a032a0317082307130b31063b8a2b572b5b1a571a5a175b3a2a372a1723172b052b2a072a032a086707130a2b572b5a0b571a5a372a17231726072b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a58073a372b052b2a072a0b3a7b0a787b5a0b5b0a5ba75
private theorem box30328_9_gram306_checked : box30328_9_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram304_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram306_run (by decide +kernel)

def box30328_9_gram304 : Tree 12 := .split 2 0x327072a0 5 7 (-138566248743382) box30328_9_gram305 box30328_9_gram306
private theorem box30328_9_gram304_checked : box30328_9_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram303_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram304_run box30328_9_gram304_left_eq box30328_9_gram304_right_eq box30328_9_gram305_checked box30328_9_gram306_checked

private def box30328_9_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram303_right.bind (run row30328Orientation.signs 32 0x852082768073825386728052873287b053a072a032a0873082b6b0a580738253a3728052b271a05187b086a053a072a032a0a850a83082b671a5a17280526052b271a05186a065a072a0a8508250823082b671a5b0a5a8738073a6726572a372a1726052b271a05187b086a065a072a032a0a850713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130531071a5b0a580736572a372a17231726052a05187b065a072a032a0713071a5b0a580736572a372a17231726052a05187b065a072a032a07130a0b571a5b0a5807331a2a372a172605287b072a032a071307120b0a7a0b5b0a531a26572a372a17272a032a0a370a1207120b0a7a0b5b0a5b075a0738073725071507230))).map Grid.toRows)
private def box30328_9_gram307_run0 : Option (Grid 12) := box30328_9_gram307_run0Rows.map Grid.ofRows
private theorem box30328_9_gram307_run0_eq : (box30328_9_gram303_right.bind (run row30328Orientation.signs 32 0x852082768073825386728052873287b053a072a032a0873082b6b0a580738253a3728052b271a05187b086a053a072a032a0a850a83082b671a5a17280526052b271a05186a065a072a0a8508250823082b671a5b0a5a8738073a6726572a372a1726052b271a05187b086a065a072a032a0a850713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130531071a5b0a580736572a372a17231726052a05187b065a072a032a0713071a5b0a580736572a372a17231726052a05187b065a072a032a07130a0b571a5b0a5807331a2a372a172605287b072a032a071307120b0a7a0b5b0a531a26572a372a17272a032a0a370a1207120b0a7a0b5b0a5b075a0738073725071507230)) = box30328_9_gram307_run0 := by decide +kernel

private def box30328_9_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram307_run0.bind (run row30328Orientation.signs 32 0x852082768073825386728052873287b053a072a032a0873082b6b0a580738253a3728052b271a05187b086a053a072a032a0a850a83082b671a5a17280526052b271a05186a065a072a0a8508250823082b671a5b0a5a8738073a6726572a372a1726052b271a05187b086a065a072a032a0a850713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130531071a5b0a580736572a372a17231726052a05187b065a072a032a0713071a5b0a580736572a372a17231726052a05187b065a072a032a07130a0b571a5))).map Grid.toRows)
private def box30328_9_gram307_run32 : Option (Grid 12) := box30328_9_gram307_run32Rows.map Grid.ofRows
private theorem box30328_9_gram307_run32_eq : (box30328_9_gram307_run0.bind (run row30328Orientation.signs 32 0x852082768073825386728052873287b053a072a032a0873082b6b0a580738253a3728052b271a05187b086a053a072a032a0a850a83082b671a5a17280526052b271a05186a065a072a0a8508250823082b671a5b0a5a8738073a6726572a372a1726052b271a05187b086a065a072a032a0a850713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130531071a5b0a580736572a372a17231726052a05187b065a072a032a0713071a5b0a580736572a372a17231726052a05187b065a072a032a07130a0b571a5)) = box30328_9_gram307_run32 := by decide +kernel

private def box30328_9_gram307_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram307_run32.bind (run row30328Orientation.signs 32 0x852082768073825386728052873287b053a072a032a0873082b6b0a580738253a3728052b271a05187b086a053a072a032a0a850a83082b671a5a17280526052b271a05186a065a072a0a8508250823082b671a5b0a5a8738073a6726572a372a1726052b271a05187b086a065a072a032a0a850713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a0))).map Grid.toRows)
private def box30328_9_gram307_run64 : Option (Grid 12) := box30328_9_gram307_run64Rows.map Grid.ofRows
private theorem box30328_9_gram307_run64_eq : (box30328_9_gram307_run32.bind (run row30328Orientation.signs 32 0x852082768073825386728052873287b053a072a032a0873082b6b0a580738253a3728052b271a05187b086a053a072a032a0a850a83082b671a5a17280526052b271a05186a065a072a0a8508250823082b671a5b0a5a8738073a6726572a372a1726052b271a05187b086a065a072a032a0a850713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a0)) = box30328_9_gram307_run64 := by decide +kernel

private def box30328_9_gram307_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram307_run64.bind (run row30328Orientation.signs 32 0x852082768073825386728052873287b053a072a032a0873082b6b0a580738253a3728052b271a05187b086a053a072a032a0a850a83082b671a5a17280526052b271a05186a065a072a0a8508250823082b671a5))).map Grid.toRows)
private def box30328_9_gram307_run96 : Option (Grid 12) := box30328_9_gram307_run96Rows.map Grid.ofRows
private theorem box30328_9_gram307_run96_eq : (box30328_9_gram307_run64.bind (run row30328Orientation.signs 32 0x852082768073825386728052873287b053a072a032a0873082b6b0a580738253a3728052b271a05187b086a053a072a032a0a850a83082b671a5a17280526052b271a05186a065a072a0a8508250823082b671a5)) = box30328_9_gram307_run96 := by decide +kernel

private def box30328_9_gram307_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram307_run96.bind (run row30328Orientation.signs 10 0x852082768073825386728052873287b053a072a0))).map Grid.toRows)
private def box30328_9_gram307_run128 : Option (Grid 12) := box30328_9_gram307_run128Rows.map Grid.ofRows
private theorem box30328_9_gram307_run128_eq : (box30328_9_gram307_run96.bind (run row30328Orientation.signs 10 0x852082768073825386728052873287b053a072a0)) = box30328_9_gram307_run128 := by decide +kernel

private theorem box30328_9_gram307_run : box30328_9_gram303_right.bind (run row30328Orientation.signs 138 0x852082768073825386728052873287b053a072a032a0873082b6b0a580738253a3728052b271a05187b086a053a072a032a0a850a83082b671a5a17280526052b271a05186a065a072a0a8508250823082b671a5b0a5a8738073a6726572a372a1726052b271a05187b086a065a072a032a0a850713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130531071a5b0a580736572a372a17231726052a05187b065a072a032a0713071a5b0a580736572a372a17231726052a05187b065a072a032a07130a0b571a5b0a5807331a2a372a172605287b072a032a071307120b0a7a0b5b0a531a26572a372a17272a032a0a370a1207120b0a7a0b5b0a5b075a0738073725071507230) = box30328_9_gram307_run128 :=
  run_from_eq row30328Orientation.signs 32 106 0x852082768073825386728052873287b053a072a032a0873082b6b0a580738253a3728052b271a05187b086a053a072a032a0a850a83082b671a5a17280526052b271a05186a065a072a0a8508250823082b671a5b0a5a8738073a6726572a372a1726052b271a05187b086a065a072a032a0a850713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130531071a5b0a580736572a372a17231726052a05187b065a072a032a0713071a5b0a580736572a372a17231726052a05187b065a072a032a07130a0b571a5b0a5807331a2a372a172605287b072a032a071307120b0a7a0b5b0a531a26572a372a17272a032a0a370a1207120b0a7a0b5b0a5b075a0738073725071507230 box30328_9_gram307_run0_eq (run_from_eq row30328Orientation.signs 32 74 0x852082768073825386728052873287b053a072a032a0873082b6b0a580738253a3728052b271a05187b086a053a072a032a0a850a83082b671a5a17280526052b271a05186a065a072a0a8508250823082b671a5b0a5a8738073a6726572a372a1726052b271a05187b086a065a072a032a0a850713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130531071a5b0a580736572a372a17231726052a05187b065a072a032a0713071a5b0a580736572a372a17231726052a05187b065a072a032a07130a0b571a5 box30328_9_gram307_run32_eq (run_from_eq row30328Orientation.signs 32 42 0x852082768073825386728052873287b053a072a032a0873082b6b0a580738253a3728052b271a05187b086a053a072a032a0a850a83082b671a5a17280526052b271a05186a065a072a0a8508250823082b671a5b0a5a8738073a6726572a372a1726052b271a05187b086a065a072a032a0a850713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a0 box30328_9_gram307_run64_eq (run_from_eq row30328Orientation.signs 32 10 0x852082768073825386728052873287b053a072a032a0873082b6b0a580738253a3728052b271a05187b086a053a072a032a0a850a83082b671a5a17280526052b271a05186a065a072a0a8508250823082b671a5 box30328_9_gram307_run96_eq (box30328_9_gram307_run128_eq))))

def box30328_9_gram307 : Tree 12 := .close 138 0x852082768073825386728052873287b053a072a032a0873082b6b0a580738253a3728052b271a05187b086a053a072a032a0a850a83082b671a5a17280526052b271a05186a065a072a0a8508250823082b671a5b0a5a8738073a6726572a372a1726052b271a05187b086a065a072a032a0a850713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130531071a5b0a580736572a372a17231726052a05187b065a072a032a0713071a5b0a580736572a372a17231726052a05187b065a072a032a07130a0b571a5b0a5807331a2a372a172605287b072a032a071307120b0a7a0b5b0a531a26572a372a17272a032a0a370a1207120b0a7a0b5b0a5b075a0738073725071507230
private theorem box30328_9_gram307_checked : box30328_9_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram303_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram307_run (by decide +kernel)

def box30328_9_gram303 : Tree 12 := .split 3 0xb052b2512150 0 7 (135438415910916) box30328_9_gram304 box30328_9_gram307
private theorem box30328_9_gram303_checked : box30328_9_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram302_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram303_run box30328_9_gram303_left_eq box30328_9_gram303_right_eq box30328_9_gram304_checked box30328_9_gram307_checked

private def box30328_9_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram302_right.bind (run row30328Orientation.signs 1 0xb075))).map Grid.toRows)
private def box30328_9_gram308_run0 : Option (Grid 12) := box30328_9_gram308_run0Rows.map Grid.ofRows
private theorem box30328_9_gram308_run0_eq : (box30328_9_gram302_right.bind (run row30328Orientation.signs 1 0xb075)) = box30328_9_gram308_run0 := by decide +kernel

private theorem box30328_9_gram308_run : box30328_9_gram302_right.bind (run row30328Orientation.signs 1 0xb075) = box30328_9_gram308_run0 :=
  box30328_9_gram308_run0_eq

private def box30328_9_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram308_run0 0 0 0 7 (135438415910916) false).map Grid.toRows)
private def box30328_9_gram308_left : Option (Grid 12) := box30328_9_gram308_leftRows.map Grid.ofRows
private theorem box30328_9_gram308_left_eq : splitChild? row30328Orientation.signs box30328_9_gram308_run0 0 0 0 7 (135438415910916) false = box30328_9_gram308_left := by decide +kernel

private def box30328_9_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram308_run0 0 0 0 7 (135438415910916) true).map Grid.toRows)
private def box30328_9_gram308_right : Option (Grid 12) := box30328_9_gram308_rightRows.map Grid.ofRows
private theorem box30328_9_gram308_right_eq : splitChild? row30328Orientation.signs box30328_9_gram308_run0 0 0 0 7 (135438415910916) true = box30328_9_gram308_right := by decide +kernel

private def box30328_9_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram308_left.bind (run row30328Orientation.signs 9 0xa372607232a0a37272a032a0a0b5b0a5a370))).map Grid.toRows)
private def box30328_9_gram309_run0 : Option (Grid 12) := box30328_9_gram309_run0Rows.map Grid.ofRows
private theorem box30328_9_gram309_run0_eq : (box30328_9_gram308_left.bind (run row30328Orientation.signs 9 0xa372607232a0a37272a032a0a0b5b0a5a370)) = box30328_9_gram309_run0 := by decide +kernel

private theorem box30328_9_gram309_run : box30328_9_gram308_left.bind (run row30328Orientation.signs 9 0xa372607232a0a37272a032a0a0b5b0a5a370) = box30328_9_gram309_run0 :=
  box30328_9_gram309_run0_eq

private def box30328_9_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram309_run0 0 0 5 7 (-138566248743382) false).map Grid.toRows)
private def box30328_9_gram309_left : Option (Grid 12) := box30328_9_gram309_leftRows.map Grid.ofRows
private theorem box30328_9_gram309_left_eq : splitChild? row30328Orientation.signs box30328_9_gram309_run0 0 0 5 7 (-138566248743382) false = box30328_9_gram309_left := by decide +kernel

private def box30328_9_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram309_run0 0 0 5 7 (-138566248743382) true).map Grid.toRows)
private def box30328_9_gram309_right : Option (Grid 12) := box30328_9_gram309_rightRows.map Grid.ofRows
private theorem box30328_9_gram309_right_eq : splitChild? row30328Orientation.signs box30328_9_gram309_run0 0 0 5 7 (-138566248743382) true = box30328_9_gram309_right := by decide +kernel

private def box30328_9_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram309_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_9_gram310_run0 : Option (Grid 12) := box30328_9_gram310_run0Rows.map Grid.ofRows
private theorem box30328_9_gram310_run0_eq : (box30328_9_gram309_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_9_gram310_run0 := by decide +kernel

private theorem box30328_9_gram310_run : box30328_9_gram309_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_9_gram310_run0 :=
  box30328_9_gram310_run0_eq

def box30328_9_gram310 : Tree 12 := .close 1 0x7150
private theorem box30328_9_gram310_checked : box30328_9_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram309_left = true :=
  Tree.checkToFrom_close_eq box30328_9_gram310_run (by decide +kernel)

private def box30328_9_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram309_right.bind (run row30328Orientation.signs 32 0x852082b68673807363728762805282a072a032a0867063b8a8b782b6a2b572b5a0b5b0a586738073b3a2637287b0b2a072a032a063b8b3a7b0a7b376a0b5b0a5ba758675b075a075a372637232a06520))).map Grid.toRows)
private def box30328_9_gram311_run0 : Option (Grid 12) := box30328_9_gram311_run0Rows.map Grid.ofRows
private theorem box30328_9_gram311_run0_eq : (box30328_9_gram309_right.bind (run row30328Orientation.signs 32 0x852082b68673807363728762805282a072a032a0867063b8a8b782b6a2b572b5a0b5b0a586738073b3a2637287b0b2a072a032a063b8b3a7b0a7b376a0b5b0a5ba758675b075a075a372637232a06520)) = box30328_9_gram311_run0 := by decide +kernel

private def box30328_9_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram311_run0.bind (run row30328Orientation.signs 8 0x852082b68673807363728762805282a0))).map Grid.toRows)
private def box30328_9_gram311_run32 : Option (Grid 12) := box30328_9_gram311_run32Rows.map Grid.ofRows
private theorem box30328_9_gram311_run32_eq : (box30328_9_gram311_run0.bind (run row30328Orientation.signs 8 0x852082b68673807363728762805282a0)) = box30328_9_gram311_run32 := by decide +kernel

private theorem box30328_9_gram311_run : box30328_9_gram309_right.bind (run row30328Orientation.signs 40 0x852082b68673807363728762805282a072a032a0867063b8a8b782b6a2b572b5a0b5b0a586738073b3a2637287b0b2a072a032a063b8b3a7b0a7b376a0b5b0a5ba758675b075a075a372637232a06520) = box30328_9_gram311_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x852082b68673807363728762805282a072a032a0867063b8a8b782b6a2b572b5a0b5b0a586738073b3a2637287b0b2a072a032a063b8b3a7b0a7b376a0b5b0a5ba758675b075a075a372637232a06520 box30328_9_gram311_run0_eq (box30328_9_gram311_run32_eq)

def box30328_9_gram311 : Tree 12 := .close 40 0x852082b68673807363728762805282a072a032a0867063b8a8b782b6a2b572b5a0b5b0a586738073b3a2637287b0b2a072a032a063b8b3a7b0a7b376a0b5b0a5ba758675b075a075a372637232a06520
private theorem box30328_9_gram311_checked : box30328_9_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram309_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram311_run (by decide +kernel)

def box30328_9_gram309 : Tree 12 := .split 9 0xa372607232a0a37272a032a0a0b5b0a5a370 5 7 (-138566248743382) box30328_9_gram310 box30328_9_gram311
private theorem box30328_9_gram309_checked : box30328_9_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram308_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram309_run box30328_9_gram309_left_eq box30328_9_gram309_right_eq box30328_9_gram310_checked box30328_9_gram311_checked

private def box30328_9_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram308_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_9_gram312_run0 : Option (Grid 12) := box30328_9_gram312_run0Rows.map Grid.ofRows
private theorem box30328_9_gram312_run0_eq : (box30328_9_gram308_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_9_gram312_run0 := by decide +kernel

private theorem box30328_9_gram312_run : box30328_9_gram308_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_9_gram312_run0 :=
  box30328_9_gram312_run0_eq

def box30328_9_gram312 : Tree 12 := .close 1 0x7150
private theorem box30328_9_gram312_checked : box30328_9_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram308_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram312_run (by decide +kernel)

def box30328_9_gram308 : Tree 12 := .split 1 0xb075 0 7 (135438415910916) box30328_9_gram309 box30328_9_gram312
private theorem box30328_9_gram308_checked : box30328_9_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram302_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram308_run box30328_9_gram308_left_eq box30328_9_gram308_right_eq box30328_9_gram309_checked box30328_9_gram312_checked

def box30328_9_gram302 : Tree 12 := .split 1 0xba75 0 5 (182236180419090) box30328_9_gram303 box30328_9_gram308
private theorem box30328_9_gram302_checked : box30328_9_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram300_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram302_run box30328_9_gram302_left_eq box30328_9_gram302_right_eq box30328_9_gram303_checked box30328_9_gram308_checked

def box30328_9_gram300 : Tree 12 := .split 0 0x0 5 7 (-160922520053314) box30328_9_gram301 box30328_9_gram302
private theorem box30328_9_gram300_checked : box30328_9_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram299_left = true :=
  Tree.checkToFrom_split_eq box30328_9_gram300_run box30328_9_gram300_left_eq box30328_9_gram300_right_eq box30328_9_gram301_checked box30328_9_gram302_checked

private def box30328_9_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram299_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_9_gram313_run0 : Option (Grid 12) := box30328_9_gram313_run0Rows.map Grid.ofRows
private theorem box30328_9_gram313_run0_eq : (box30328_9_gram299_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_9_gram313_run0 := by decide +kernel

private theorem box30328_9_gram313_run : box30328_9_gram299_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_9_gram313_run0 :=
  box30328_9_gram313_run0_eq

def box30328_9_gram313 : Tree 12 := .close 1 0x7150
private theorem box30328_9_gram313_checked : box30328_9_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram299_right = true :=
  Tree.checkToFrom_close_eq box30328_9_gram313_run (by decide +kernel)

def box30328_9_gram299 : Tree 12 := .split 1 0xa052 0 7 (158837298165003) box30328_9_gram300 box30328_9_gram313
theorem box30328_9_gram299_checked : box30328_9_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_9_gram253_right = true :=
  Tree.checkToFrom_split_eq box30328_9_gram299_run box30328_9_gram299_left_eq box30328_9_gram299_right_eq box30328_9_gram300_checked box30328_9_gram313_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
