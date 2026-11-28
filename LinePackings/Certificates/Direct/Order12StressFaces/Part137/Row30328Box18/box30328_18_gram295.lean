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
private def box30328_18_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram285_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_18_gram295_run0 : Option (Grid 12) := box30328_18_gram295_run0Rows.map Grid.ofRows
private theorem box30328_18_gram295_run0_eq : (box30328_18_gram285_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_18_gram295_run0 := by decide +kernel

private theorem box30328_18_gram295_run : box30328_18_gram285_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_18_gram295_run0 :=
  box30328_18_gram295_run0_eq

private def box30328_18_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram295_run0 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram295_left : Option (Grid 12) := box30328_18_gram295_leftRows.map Grid.ofRows
private theorem box30328_18_gram295_left_eq : splitChild? row30328Orientation.signs box30328_18_gram295_run0 0 0 5 7 (-143175304169175) false = box30328_18_gram295_left := by decide +kernel

private def box30328_18_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram295_run0 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram295_right : Option (Grid 12) := box30328_18_gram295_rightRows.map Grid.ofRows
private theorem box30328_18_gram295_right_eq : splitChild? row30328Orientation.signs box30328_18_gram295_run0 0 0 5 7 (-143175304169175) true = box30328_18_gram295_right := by decide +kernel

private def box30328_18_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram295_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_18_gram296_run0 : Option (Grid 12) := box30328_18_gram296_run0Rows.map Grid.ofRows
private theorem box30328_18_gram296_run0_eq : (box30328_18_gram295_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_18_gram296_run0 := by decide +kernel

private theorem box30328_18_gram296_run : box30328_18_gram295_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_18_gram296_run0 :=
  box30328_18_gram296_run0_eq

private def box30328_18_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram296_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram296_left : Option (Grid 12) := box30328_18_gram296_leftRows.map Grid.ofRows
private theorem box30328_18_gram296_left_eq : splitChild? row30328Orientation.signs box30328_18_gram296_run0 0 0 0 7 (103808708221115) false = box30328_18_gram296_left := by decide +kernel

private def box30328_18_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram296_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram296_right : Option (Grid 12) := box30328_18_gram296_rightRows.map Grid.ofRows
private theorem box30328_18_gram296_right_eq : splitChild? row30328Orientation.signs box30328_18_gram296_run0 0 0 0 7 (103808708221115) true = box30328_18_gram296_right := by decide +kernel

private def box30328_18_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram296_left.bind (run row30328Orientation.signs 9 0x71a5a1b072b5a0b5b052b2a0a0b5b052b2a0))).map Grid.toRows)
private def box30328_18_gram297_run0 : Option (Grid 12) := box30328_18_gram297_run0Rows.map Grid.ofRows
private theorem box30328_18_gram297_run0_eq : (box30328_18_gram296_left.bind (run row30328Orientation.signs 9 0x71a5a1b072b5a0b5b052b2a0a0b5b052b2a0)) = box30328_18_gram297_run0 := by decide +kernel

private theorem box30328_18_gram297_run : box30328_18_gram296_left.bind (run row30328Orientation.signs 9 0x71a5a1b072b5a0b5b052b2a0a0b5b052b2a0) = box30328_18_gram297_run0 :=
  box30328_18_gram297_run0_eq

private def box30328_18_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram297_run0 0 0 0 5 (172801252243287) false).map Grid.toRows)
private def box30328_18_gram297_left : Option (Grid 12) := box30328_18_gram297_leftRows.map Grid.ofRows
private theorem box30328_18_gram297_left_eq : splitChild? row30328Orientation.signs box30328_18_gram297_run0 0 0 0 5 (172801252243287) false = box30328_18_gram297_left := by decide +kernel

private def box30328_18_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram297_run0 0 0 0 5 (172801252243287) true).map Grid.toRows)
private def box30328_18_gram297_right : Option (Grid 12) := box30328_18_gram297_rightRows.map Grid.ofRows
private theorem box30328_18_gram297_right_eq : splitChild? row30328Orientation.signs box30328_18_gram297_run0 0 0 0 5 (172801252243287) true = box30328_18_gram297_right := by decide +kernel

private def box30328_18_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram297_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583865353828532653263b882b686738253b3a0652063b8b3a5867382738753a372a0726370b310531032106072b052b271b07172a03170317272b5a0b571a5b052a051a1b071b0b2a072a0327071207210a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_18_gram298_run0 : Option (Grid 12) := box30328_18_gram298_run0Rows.map Grid.ofRows
private theorem box30328_18_gram298_run0_eq : (box30328_18_gram297_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583865353828532653263b882b686738253b3a0652063b8b3a5867382738753a372a0726370b310531032106072b052b271b07172a03170317272b5a0b571a5b052a051a1b071b0b2a072a0327071207210a0b5b0a5b052a0512150)) = box30328_18_gram298_run0 := by decide +kernel

private def box30328_18_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram298_run0.bind (run row30328Orientation.signs 19 0x327676b572b56385b2656583865353828532653263b882b686738253b3a0652063b8b3a58673))).map Grid.toRows)
private def box30328_18_gram298_run32 : Option (Grid 12) := box30328_18_gram298_run32Rows.map Grid.ofRows
private theorem box30328_18_gram298_run32_eq : (box30328_18_gram298_run0.bind (run row30328Orientation.signs 19 0x327676b572b56385b2656583865353828532653263b882b686738253b3a0652063b8b3a58673)) = box30328_18_gram298_run32 := by decide +kernel

private theorem box30328_18_gram298_run : box30328_18_gram297_left.bind (run row30328Orientation.signs 51 0x327676b572b56385b2656583865353828532653263b882b686738253b3a0652063b8b3a5867382738753a372a0726370b310531032106072b052b271b07172a03170317272b5a0b571a5b052a051a1b071b0b2a072a0327071207210a0b5b0a5b052a0512150) = box30328_18_gram298_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x327676b572b56385b2656583865353828532653263b882b686738253b3a0652063b8b3a5867382738753a372a0726370b310531032106072b052b271b07172a03170317272b5a0b571a5b052a051a1b071b0b2a072a0327071207210a0b5b0a5b052a0512150 box30328_18_gram298_run0_eq (box30328_18_gram298_run32_eq)

def box30328_18_gram298 : Tree 12 := .close 51 0x327676b572b56385b2656583865353828532653263b882b686738253b3a0652063b8b3a5867382738753a372a0726370b310531032106072b052b271b07172a03170317272b5a0b571a5b052a051a1b071b0b2a072a0327071207210a0b5b0a5b052a0512150
private theorem box30328_18_gram298_checked : box30328_18_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram297_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram298_run (by decide +kernel)

private def box30328_18_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram297_right.bind (run row30328Orientation.signs 32 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a853a37231726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a0b5b0a5807331726072b052a05187b0a1b0b2a072a086703270b310a0b5b0a5807331726072b052a05187b0a1b0b2a072a0327072b5a0b571a5b0a58073b052a05187b0a1b0b2a0a0b5b0a5827380738753b052b27153703270725071502150))).map Grid.toRows)
private def box30328_18_gram299_run0 : Option (Grid 12) := box30328_18_gram299_run0Rows.map Grid.ofRows
private theorem box30328_18_gram299_run0_eq : (box30328_18_gram297_right.bind (run row30328Orientation.signs 32 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a853a37231726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a0b5b0a5807331726072b052a05187b0a1b0b2a072a086703270b310a0b5b0a5807331726072b052a05187b0a1b0b2a072a0327072b5a0b571a5b0a58073b052a05187b0a1b0b2a0a0b5b0a5827380738753b052b27153703270725071502150)) = box30328_18_gram299_run0 := by decide +kernel

private def box30328_18_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram299_run0.bind (run row30328Orientation.signs 32 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a853a37231726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a0b5b0a5807331726072b052a05187b0a1b0b2a072a086703270b310a0b5b0a5))).map Grid.toRows)
private def box30328_18_gram299_run32 : Option (Grid 12) := box30328_18_gram299_run32Rows.map Grid.ofRows
private theorem box30328_18_gram299_run32_eq : (box30328_18_gram299_run0.bind (run row30328Orientation.signs 32 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a853a37231726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a0b5b0a5807331726072b052a05187b0a1b0b2a072a086703270b310a0b5b0a5)) = box30328_18_gram299_run32 := by decide +kernel

private def box30328_18_gram299_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram299_run32.bind (run row30328Orientation.signs 32 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a853a37231726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5))).map Grid.toRows)
private def box30328_18_gram299_run64 : Option (Grid 12) := box30328_18_gram299_run64Rows.map Grid.ofRows
private theorem box30328_18_gram299_run64_eq : (box30328_18_gram299_run32.bind (run row30328Orientation.signs 32 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a853a37231726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5)) = box30328_18_gram299_run64 := by decide +kernel

private def box30328_18_gram299_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram299_run64.bind (run row30328Orientation.signs 32 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a853a37231726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a586738073))).map Grid.toRows)
private def box30328_18_gram299_run96 : Option (Grid 12) := box30328_18_gram299_run96Rows.map Grid.ofRows
private theorem box30328_18_gram299_run96_eq : (box30328_18_gram299_run64.bind (run row30328Orientation.signs 32 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a853a37231726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a586738073)) = box30328_18_gram299_run96 := by decide +kernel

private def box30328_18_gram299_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram299_run96.bind (run row30328Orientation.signs 32 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a0))).map Grid.toRows)
private def box30328_18_gram299_run128 : Option (Grid 12) := box30328_18_gram299_run128Rows.map Grid.ofRows
private theorem box30328_18_gram299_run128_eq : (box30328_18_gram299_run96.bind (run row30328Orientation.signs 32 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a0)) = box30328_18_gram299_run128 := by decide +kernel

private def box30328_18_gram299_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram299_run128.bind (run row30328Orientation.signs 32 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673))).map Grid.toRows)
private def box30328_18_gram299_run160 : Option (Grid 12) := box30328_18_gram299_run160Rows.map Grid.ofRows
private theorem box30328_18_gram299_run160_eq : (box30328_18_gram299_run128.bind (run row30328Orientation.signs 32 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673)) = box30328_18_gram299_run160 := by decide +kernel

private def box30328_18_gram299_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram299_run160.bind (run row30328Orientation.signs 8 0x82b6a2b5a0b5b1a5b0a586738073b052))).map Grid.toRows)
private def box30328_18_gram299_run192 : Option (Grid 12) := box30328_18_gram299_run192Rows.map Grid.ofRows
private theorem box30328_18_gram299_run192_eq : (box30328_18_gram299_run160.bind (run row30328Orientation.signs 8 0x82b6a2b5a0b5b1a5b0a586738073b052)) = box30328_18_gram299_run192 := by decide +kernel

private theorem box30328_18_gram299_run : box30328_18_gram297_right.bind (run row30328Orientation.signs 200 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a853a37231726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a0b5b0a5807331726072b052a05187b0a1b0b2a072a086703270b310a0b5b0a5807331726072b052a05187b0a1b0b2a072a0327072b5a0b571a5b0a58073b052a05187b0a1b0b2a0a0b5b0a5827380738753b052b27153703270725071502150) = box30328_18_gram299_run192 :=
  run_from_eq row30328Orientation.signs 32 168 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a853a37231726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a0b5b0a5807331726072b052a05187b0a1b0b2a072a086703270b310a0b5b0a5807331726072b052a05187b0a1b0b2a072a0327072b5a0b571a5b0a58073b052a05187b0a1b0b2a0a0b5b0a5827380738753b052b27153703270725071502150 box30328_18_gram299_run0_eq (run_from_eq row30328Orientation.signs 32 136 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a853a37231726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a0b5b0a5807331726072b052a05187b0a1b0b2a072a086703270b310a0b5b0a5 box30328_18_gram299_run32_eq (run_from_eq row30328Orientation.signs 32 104 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a853a37231726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5 box30328_18_gram299_run64_eq (run_from_eq row30328Orientation.signs 32 72 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a853a37231726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a586738073 box30328_18_gram299_run96_eq (run_from_eq row30328Orientation.signs 32 40 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a0 box30328_18_gram299_run128_eq (run_from_eq row30328Orientation.signs 32 8 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673 box30328_18_gram299_run160_eq (box30328_18_gram299_run192_eq))))))

private def box30328_18_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram299_run192 0 0 5 7 (-153862340850042) false).map Grid.toRows)
private def box30328_18_gram299_left : Option (Grid 12) := box30328_18_gram299_leftRows.map Grid.ofRows
private theorem box30328_18_gram299_left_eq : splitChild? row30328Orientation.signs box30328_18_gram299_run192 0 0 5 7 (-153862340850042) false = box30328_18_gram299_left := by decide +kernel

private def box30328_18_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram299_run192 0 0 5 7 (-153862340850042) true).map Grid.toRows)
private def box30328_18_gram299_right : Option (Grid 12) := box30328_18_gram299_rightRows.map Grid.ofRows
private theorem box30328_18_gram299_right_eq : splitChild? row30328Orientation.signs box30328_18_gram299_run192 0 0 5 7 (-153862340850042) true = box30328_18_gram299_right := by decide +kernel

private def box30328_18_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram299_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram300_run0 : Option (Grid 12) := box30328_18_gram300_run0Rows.map Grid.ofRows
private theorem box30328_18_gram300_run0_eq : (box30328_18_gram299_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram300_run0 := by decide +kernel

private theorem box30328_18_gram300_run : box30328_18_gram299_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram300_run0 :=
  box30328_18_gram300_run0_eq

def box30328_18_gram300 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram300_checked : box30328_18_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram299_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram300_run (by decide +kernel)

private def box30328_18_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram299_right.bind (run row30328Orientation.signs 32 0x7680867087608730763063b8b387807360736072805287b082a072a08670873063b8b3a782b6a2b572b5a0b5b0a5ba758073a85360728052a05187b0a1b072a08670537082508730b310))).map Grid.toRows)
private def box30328_18_gram301_run0 : Option (Grid 12) := box30328_18_gram301_run0Rows.map Grid.ofRows
private theorem box30328_18_gram301_run0_eq : (box30328_18_gram299_right.bind (run row30328Orientation.signs 32 0x7680867087608730763063b8b387807360736072805287b082a072a08670873063b8b3a782b6a2b572b5a0b5b0a5ba758073a85360728052a05187b0a1b072a08670537082508730b310)) = box30328_18_gram301_run0 := by decide +kernel

private def box30328_18_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram301_run0.bind (run row30328Orientation.signs 5 0x76808670876087307630))).map Grid.toRows)
private def box30328_18_gram301_run32 : Option (Grid 12) := box30328_18_gram301_run32Rows.map Grid.ofRows
private theorem box30328_18_gram301_run32_eq : (box30328_18_gram301_run0.bind (run row30328Orientation.signs 5 0x76808670876087307630)) = box30328_18_gram301_run32 := by decide +kernel

private theorem box30328_18_gram301_run : box30328_18_gram299_right.bind (run row30328Orientation.signs 37 0x7680867087608730763063b8b387807360736072805287b082a072a08670873063b8b3a782b6a2b572b5a0b5b0a5ba758073a85360728052a05187b0a1b072a08670537082508730b310) = box30328_18_gram301_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x7680867087608730763063b8b387807360736072805287b082a072a08670873063b8b3a782b6a2b572b5a0b5b0a5ba758073a85360728052a05187b0a1b072a08670537082508730b310 box30328_18_gram301_run0_eq (box30328_18_gram301_run32_eq)

def box30328_18_gram301 : Tree 12 := .close 37 0x7680867087608730763063b8b387807360736072805287b082a072a08670873063b8b3a782b6a2b572b5a0b5b0a5ba758073a85360728052a05187b0a1b072a08670537082508730b310
private theorem box30328_18_gram301_checked : box30328_18_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram299_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram301_run (by decide +kernel)

def box30328_18_gram299 : Tree 12 := .split 200 0x82b6a2b5a0b5b1a5b0a586738073b0528052a05187b0a1b0b2a082a06370873063b882b6b1a5b0a586738073317260728052a05187b0a1b082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b882b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a072a063703270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a853a37231726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a58673807331726072b052a05187b0a1b0b2a072a063703270b31063b8a0b5b0a5807331726072b052a05187b0a1b0b2a072a086703270b310a0b5b0a5807331726072b052a05187b0a1b0b2a072a0327072b5a0b571a5b0a58073b052a05187b0a1b0b2a0a0b5b0a5827380738753b052b27153703270725071502150 5 7 (-153862340850042) box30328_18_gram300 box30328_18_gram301
private theorem box30328_18_gram299_checked : box30328_18_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram297_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram299_run box30328_18_gram299_left_eq box30328_18_gram299_right_eq box30328_18_gram300_checked box30328_18_gram301_checked

def box30328_18_gram297 : Tree 12 := .split 9 0x71a5a1b072b5a0b5b052b2a0a0b5b052b2a0 0 5 (172801252243287) box30328_18_gram298 box30328_18_gram299
private theorem box30328_18_gram297_checked : box30328_18_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram296_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram297_run box30328_18_gram297_left_eq box30328_18_gram297_right_eq box30328_18_gram298_checked box30328_18_gram299_checked

private def box30328_18_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram296_right.bind (run row30328Orientation.signs 17 0x31723270713071a53172a1b072a0327072b5a0b571a5b052a1b0b2a072a0b0a5a073))).map Grid.toRows)
private def box30328_18_gram302_run0 : Option (Grid 12) := box30328_18_gram302_run0Rows.map Grid.ofRows
private theorem box30328_18_gram302_run0_eq : (box30328_18_gram296_right.bind (run row30328Orientation.signs 17 0x31723270713071a53172a1b072a0327072b5a0b571a5b052a1b0b2a072a0b0a5a073)) = box30328_18_gram302_run0 := by decide +kernel

private theorem box30328_18_gram302_run : box30328_18_gram296_right.bind (run row30328Orientation.signs 17 0x31723270713071a53172a1b072a0327072b5a0b571a5b052a1b0b2a072a0b0a5a073) = box30328_18_gram302_run0 :=
  box30328_18_gram302_run0_eq

private def box30328_18_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram302_run0 0 0 0 5 (172801252243287) false).map Grid.toRows)
private def box30328_18_gram302_left : Option (Grid 12) := box30328_18_gram302_leftRows.map Grid.ofRows
private theorem box30328_18_gram302_left_eq : splitChild? row30328Orientation.signs box30328_18_gram302_run0 0 0 0 5 (172801252243287) false = box30328_18_gram302_left := by decide +kernel

private def box30328_18_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram302_run0 0 0 0 5 (172801252243287) true).map Grid.toRows)
private def box30328_18_gram302_right : Option (Grid 12) := box30328_18_gram302_rightRows.map Grid.ofRows
private theorem box30328_18_gram302_right_eq : splitChild? row30328Orientation.signs box30328_18_gram302_run0 0 0 0 5 (172801252243287) true = box30328_18_gram302_right := by decide +kernel

private def box30328_18_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram302_left.bind (run row30328Orientation.signs 32 0x82767685658386538253538285328730652063b882b686736073805263b882b68253b3a086706370b3a5827380738753a372607253103210a0b5317071303172b05221507130))).map Grid.toRows)
private def box30328_18_gram303_run0 : Option (Grid 12) := box30328_18_gram303_run0Rows.map Grid.ofRows
private theorem box30328_18_gram303_run0_eq : (box30328_18_gram302_left.bind (run row30328Orientation.signs 32 0x82767685658386538253538285328730652063b882b686736073805263b882b68253b3a086706370b3a5827380738753a372607253103210a0b5317071303172b05221507130)) = box30328_18_gram303_run0 := by decide +kernel

private def box30328_18_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram303_run0.bind (run row30328Orientation.signs 3 0x827676856583))).map Grid.toRows)
private def box30328_18_gram303_run32 : Option (Grid 12) := box30328_18_gram303_run32Rows.map Grid.ofRows
private theorem box30328_18_gram303_run32_eq : (box30328_18_gram303_run0.bind (run row30328Orientation.signs 3 0x827676856583)) = box30328_18_gram303_run32 := by decide +kernel

private theorem box30328_18_gram303_run : box30328_18_gram302_left.bind (run row30328Orientation.signs 35 0x82767685658386538253538285328730652063b882b686736073805263b882b68253b3a086706370b3a5827380738753a372607253103210a0b5317071303172b05221507130) = box30328_18_gram303_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x82767685658386538253538285328730652063b882b686736073805263b882b68253b3a086706370b3a5827380738753a372607253103210a0b5317071303172b05221507130 box30328_18_gram303_run0_eq (box30328_18_gram303_run32_eq)

def box30328_18_gram303 : Tree 12 := .close 35 0x82767685658386538253538285328730652063b882b686736073805263b882b68253b3a086706370b3a5827380738753a372607253103210a0b5317071303172b05221507130
private theorem box30328_18_gram303_checked : box30328_18_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram302_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram303_run (by decide +kernel)

private def box30328_18_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram302_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram304_run0 : Option (Grid 12) := box30328_18_gram304_run0Rows.map Grid.ofRows
private theorem box30328_18_gram304_run0_eq : (box30328_18_gram302_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram304_run0 := by decide +kernel

private theorem box30328_18_gram304_run : box30328_18_gram302_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram304_run0 :=
  box30328_18_gram304_run0_eq

def box30328_18_gram304 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram304_checked : box30328_18_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram302_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram304_run (by decide +kernel)

def box30328_18_gram302 : Tree 12 := .split 17 0x31723270713071a53172a1b072a0327072b5a0b571a5b052a1b0b2a072a0b0a5a073 0 5 (172801252243287) box30328_18_gram303 box30328_18_gram304
private theorem box30328_18_gram302_checked : box30328_18_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram296_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram302_run box30328_18_gram302_left_eq box30328_18_gram302_right_eq box30328_18_gram303_checked box30328_18_gram304_checked

def box30328_18_gram296 : Tree 12 := .split 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75 0 7 (103808708221115) box30328_18_gram297 box30328_18_gram302
private theorem box30328_18_gram296_checked : box30328_18_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram295_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram296_run box30328_18_gram296_left_eq box30328_18_gram296_right_eq box30328_18_gram297_checked box30328_18_gram302_checked

private def box30328_18_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram295_right.bind (run row30328Orientation.signs 7 0x72a065a7b3a7b0a7a1b5a0b5ba75))).map Grid.toRows)
private def box30328_18_gram305_run0 : Option (Grid 12) := box30328_18_gram305_run0Rows.map Grid.ofRows
private theorem box30328_18_gram305_run0_eq : (box30328_18_gram295_right.bind (run row30328Orientation.signs 7 0x72a065a7b3a7b0a7a1b5a0b5ba75)) = box30328_18_gram305_run0 := by decide +kernel

private theorem box30328_18_gram305_run : box30328_18_gram295_right.bind (run row30328Orientation.signs 7 0x72a065a7b3a7b0a7a1b5a0b5ba75) = box30328_18_gram305_run0 :=
  box30328_18_gram305_run0_eq

private def box30328_18_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram305_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram305_left : Option (Grid 12) := box30328_18_gram305_leftRows.map Grid.ofRows
private theorem box30328_18_gram305_left_eq : splitChild? row30328Orientation.signs box30328_18_gram305_run0 0 0 0 7 (103808708221115) false = box30328_18_gram305_left := by decide +kernel

private def box30328_18_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram305_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram305_right : Option (Grid 12) := box30328_18_gram305_rightRows.map Grid.ofRows
private theorem box30328_18_gram305_right_eq : splitChild? row30328Orientation.signs box30328_18_gram305_run0 0 0 0 7 (103808708221115) true = box30328_18_gram305_right := by decide +kernel

private def box30328_18_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram305_left.bind (run row30328Orientation.signs 27 0xb2a771a5a172a07272a0327071a5a172a07272b571a571303120b2a772a03270a07272b5b2a772a0a0b56372b0523270b2a7b0a772a0))).map Grid.toRows)
private def box30328_18_gram306_run0 : Option (Grid 12) := box30328_18_gram306_run0Rows.map Grid.ofRows
private theorem box30328_18_gram306_run0_eq : (box30328_18_gram305_left.bind (run row30328Orientation.signs 27 0xb2a771a5a172a07272a0327071a5a172a07272b571a571303120b2a772a03270a07272b5b2a772a0a0b56372b0523270b2a7b0a772a0)) = box30328_18_gram306_run0 := by decide +kernel

private theorem box30328_18_gram306_run : box30328_18_gram305_left.bind (run row30328Orientation.signs 27 0xb2a771a5a172a07272a0327071a5a172a07272b571a571303120b2a772a03270a07272b5b2a772a0a0b56372b0523270b2a7b0a772a0) = box30328_18_gram306_run0 :=
  box30328_18_gram306_run0_eq

private def box30328_18_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram306_run0 0 0 0 5 (172801252243287) false).map Grid.toRows)
private def box30328_18_gram306_left : Option (Grid 12) := box30328_18_gram306_leftRows.map Grid.ofRows
private theorem box30328_18_gram306_left_eq : splitChild? row30328Orientation.signs box30328_18_gram306_run0 0 0 0 5 (172801252243287) false = box30328_18_gram306_left := by decide +kernel

private def box30328_18_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram306_run0 0 0 0 5 (172801252243287) true).map Grid.toRows)
private def box30328_18_gram306_right : Option (Grid 12) := box30328_18_gram306_rightRows.map Grid.ofRows
private theorem box30328_18_gram306_right_eq : splitChild? row30328Orientation.signs box30328_18_gram306_run0 0 0 0 5 (172801252243287) true = box30328_18_gram306_right := by decide +kernel

private def box30328_18_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram306_left.bind (run row30328Orientation.signs 32 0x807676858675876580736073876360728732653272a0637082505310321063b882b680b6a2b5b275876586738273807365726072a05163703170b310721063b8b37672b5b1a571a58675a17587656572a1723172a0726072b052b271b071637032707120721072b5b1a571a5a1726072b271712072b571a5a172215071303120))).map Grid.toRows)
private def box30328_18_gram307_run0 : Option (Grid 12) := box30328_18_gram307_run0Rows.map Grid.ofRows
private theorem box30328_18_gram307_run0_eq : (box30328_18_gram306_left.bind (run row30328Orientation.signs 32 0x807676858675876580736073876360728732653272a0637082505310321063b882b680b6a2b5b275876586738273807365726072a05163703170b310721063b8b37672b5b1a571a58675a17587656572a1723172a0726072b052b271b071637032707120721072b5b1a571a5a1726072b271712072b571a5a172215071303120)) = box30328_18_gram307_run0 := by decide +kernel

private def box30328_18_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram307_run0.bind (run row30328Orientation.signs 32 0x807676858675876580736073876360728732653272a0637082505310321063b882b680b6a2b5b275876586738273807365726072a05163703170b310721063b8))).map Grid.toRows)
private def box30328_18_gram307_run32 : Option (Grid 12) := box30328_18_gram307_run32Rows.map Grid.ofRows
private theorem box30328_18_gram307_run32_eq : (box30328_18_gram307_run0.bind (run row30328Orientation.signs 32 0x807676858675876580736073876360728732653272a0637082505310321063b882b680b6a2b5b275876586738273807365726072a05163703170b310721063b8)) = box30328_18_gram307_run32 := by decide +kernel

private theorem box30328_18_gram307_run : box30328_18_gram306_left.bind (run row30328Orientation.signs 64 0x807676858675876580736073876360728732653272a0637082505310321063b882b680b6a2b5b275876586738273807365726072a05163703170b310721063b8b37672b5b1a571a58675a17587656572a1723172a0726072b052b271b071637032707120721072b5b1a571a5a1726072b271712072b571a5a172215071303120) = box30328_18_gram307_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x807676858675876580736073876360728732653272a0637082505310321063b882b680b6a2b5b275876586738273807365726072a05163703170b310721063b8b37672b5b1a571a58675a17587656572a1723172a0726072b052b271b071637032707120721072b5b1a571a5a1726072b271712072b571a5a172215071303120 box30328_18_gram307_run0_eq (box30328_18_gram307_run32_eq)

def box30328_18_gram307 : Tree 12 := .close 64 0x807676858675876580736073876360728732653272a0637082505310321063b882b680b6a2b5b275876586738273807365726072a05163703170b310721063b8b37672b5b1a571a58675a17587656572a1723172a0726072b052b271b071637032707120721072b5b1a571a5a1726072b271712072b571a5a172215071303120
private theorem box30328_18_gram307_checked : box30328_18_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram306_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram307_run (by decide +kernel)

private def box30328_18_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram306_right.bind (run row30328Orientation.signs 32 0x853232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b071a05172a0317071306520b310a2b572b5b1a571a5b0a5a175a1723172a0726072b052b27172a032707130a2b572b5a0b5b1a571a5a1723172b052b27172a032707130312072b5a0b571a5a172b052b27172a032707130312072b5a0b571a5b0a5a172b05272a03270215071303120))).map Grid.toRows)
private def box30328_18_gram308_run0 : Option (Grid 12) := box30328_18_gram308_run0Rows.map Grid.ofRows
private theorem box30328_18_gram308_run0_eq : (box30328_18_gram306_right.bind (run row30328Orientation.signs 32 0x853232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b071a05172a0317071306520b310a2b572b5b1a571a5b0a5a175a1723172a0726072b052b27172a032707130a2b572b5a0b5b1a571a5a1723172b052b27172a032707130312072b5a0b571a5a172b052b27172a032707130312072b5a0b571a5b0a5a172b05272a03270215071303120)) = box30328_18_gram308_run0 := by decide +kernel

private def box30328_18_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram308_run0.bind (run row30328Orientation.signs 32 0x853232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b071a05172a0317071306520b310a2b572b5b1a571a5b0a5a175a1723172a0726072b052b27172a032707130a2b572b5))).map Grid.toRows)
private def box30328_18_gram308_run32 : Option (Grid 12) := box30328_18_gram308_run32Rows.map Grid.ofRows
private theorem box30328_18_gram308_run32_eq : (box30328_18_gram308_run0.bind (run row30328Orientation.signs 32 0x853232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b071a05172a0317071306520b310a2b572b5b1a571a5b0a5a175a1723172a0726072b052b27172a032707130a2b572b5)) = box30328_18_gram308_run32 := by decide +kernel

private def box30328_18_gram308_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram308_run32.bind (run row30328Orientation.signs 32 0x853232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8))).map Grid.toRows)
private def box30328_18_gram308_run64 : Option (Grid 12) := box30328_18_gram308_run64Rows.map Grid.ofRows
private theorem box30328_18_gram308_run64_eq : (box30328_18_gram308_run32.bind (run row30328Orientation.signs 32 0x853232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8)) = box30328_18_gram308_run64 := by decide +kernel

private def box30328_18_gram308_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram308_run64.bind (run row30328Orientation.signs 2 0x85323270))).map Grid.toRows)
private def box30328_18_gram308_run96 : Option (Grid 12) := box30328_18_gram308_run96Rows.map Grid.ofRows
private theorem box30328_18_gram308_run96_eq : (box30328_18_gram308_run64.bind (run row30328Orientation.signs 2 0x85323270)) = box30328_18_gram308_run96 := by decide +kernel

private theorem box30328_18_gram308_run : box30328_18_gram306_right.bind (run row30328Orientation.signs 98 0x853232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b071a05172a0317071306520b310a2b572b5b1a571a5b0a5a175a1723172a0726072b052b27172a032707130a2b572b5a0b5b1a571a5a1723172b052b27172a032707130312072b5a0b571a5a172b052b27172a032707130312072b5a0b571a5b0a5a172b05272a03270215071303120) = box30328_18_gram308_run96 :=
  run_from_eq row30328Orientation.signs 32 66 0x853232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b071a05172a0317071306520b310a2b572b5b1a571a5b0a5a175a1723172a0726072b052b27172a032707130a2b572b5a0b5b1a571a5a1723172b052b27172a032707130312072b5a0b571a5a172b052b27172a032707130312072b5a0b571a5b0a5a172b05272a03270215071303120 box30328_18_gram308_run0_eq (run_from_eq row30328Orientation.signs 32 34 0x853232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b071a05172a0317071306520b310a2b572b5b1a571a5b0a5a175a1723172a0726072b052b27172a032707130a2b572b5 box30328_18_gram308_run32_eq (run_from_eq row30328Orientation.signs 32 2 0x853232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8 box30328_18_gram308_run64_eq (box30328_18_gram308_run96_eq)))

def box30328_18_gram308 : Tree 12 := .close 98 0x853232707260763063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b071a05172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b071a05172a0317071306520b310a2b572b5b1a571a5b0a5a175a1723172a0726072b052b27172a032707130a2b572b5a0b5b1a571a5a1723172b052b27172a032707130312072b5a0b571a5a172b052b27172a032707130312072b5a0b571a5b0a5a172b05272a03270215071303120
private theorem box30328_18_gram308_checked : box30328_18_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram306_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram308_run (by decide +kernel)

def box30328_18_gram306 : Tree 12 := .split 27 0xb2a771a5a172a07272a0327071a5a172a07272b571a571303120b2a772a03270a07272b5b2a772a0a0b56372b0523270b2a7b0a772a0 0 5 (172801252243287) box30328_18_gram307 box30328_18_gram308
private theorem box30328_18_gram306_checked : box30328_18_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram305_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram306_run box30328_18_gram306_left_eq box30328_18_gram306_right_eq box30328_18_gram307_checked box30328_18_gram308_checked

private def box30328_18_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram305_right.bind (run row30328Orientation.signs 32 0x63b8a2b572b5b1a571a5b0a58675b275a1756572a172a0726072b052b27172a031707130b376a2b572b5b1a571a5a1723172b27172a0637032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b571a5a1723172a0726072b27172a03270713071a5a1723172a07272a0713071a5a1723172a0723270713072b571a5a172317272a0327071303120b2a772b5a0b571a5a172b05272a0327071303120b2a772b5a0b571a5b0a5a172b05272a0327071303120b2a7a0b571a5b0a5b052b2a072a032a0a370b0a7b2a6a0b5b0a5a073a672637232707230))).map Grid.toRows)
private def box30328_18_gram309_run0 : Option (Grid 12) := box30328_18_gram309_run0Rows.map Grid.ofRows
private theorem box30328_18_gram309_run0_eq : (box30328_18_gram305_right.bind (run row30328Orientation.signs 32 0x63b8a2b572b5b1a571a5b0a58675b275a1756572a172a0726072b052b27172a031707130b376a2b572b5b1a571a5a1723172b27172a0637032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b571a5a1723172a0726072b27172a03270713071a5a1723172a07272a0713071a5a1723172a0723270713072b571a5a172317272a0327071303120b2a772b5a0b571a5a172b05272a0327071303120b2a772b5a0b571a5b0a5a172b05272a0327071303120b2a7a0b571a5b0a5b052b2a072a032a0a370b0a7b2a6a0b5b0a5a073a672637232707230)) = box30328_18_gram309_run0 := by decide +kernel

private def box30328_18_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram309_run0.bind (run row30328Orientation.signs 32 0x63b8a2b572b5b1a571a5b0a58675b275a1756572a172a0726072b052b27172a031707130b376a2b572b5b1a571a5a1723172b27172a0637032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b571a5a1723172a0726072b27172a03270713071a5a1723172a07272a0713071a5a1723172a0723270713072b571a5a172317272a0327071303120b2a772b5a0b571a5a172b05272a0))).map Grid.toRows)
private def box30328_18_gram309_run32 : Option (Grid 12) := box30328_18_gram309_run32Rows.map Grid.ofRows
private theorem box30328_18_gram309_run32_eq : (box30328_18_gram309_run0.bind (run row30328Orientation.signs 32 0x63b8a2b572b5b1a571a5b0a58675b275a1756572a172a0726072b052b27172a031707130b376a2b572b5b1a571a5a1723172b27172a0637032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b571a5a1723172a0726072b27172a03270713071a5a1723172a07272a0713071a5a1723172a0723270713072b571a5a172317272a0327071303120b2a772b5a0b571a5a172b05272a0)) = box30328_18_gram309_run32 := by decide +kernel

private def box30328_18_gram309_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram309_run32.bind (run row30328Orientation.signs 32 0x63b8a2b572b5b1a571a5b0a58675b275a1756572a172a0726072b052b27172a031707130b376a2b572b5b1a571a5a1723172b27172a0637032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b571a5a1723172a072))).map Grid.toRows)
private def box30328_18_gram309_run64 : Option (Grid 12) := box30328_18_gram309_run64Rows.map Grid.ofRows
private theorem box30328_18_gram309_run64_eq : (box30328_18_gram309_run32.bind (run row30328Orientation.signs 32 0x63b8a2b572b5b1a571a5b0a58675b275a1756572a172a0726072b052b27172a031707130b376a2b572b5b1a571a5a1723172b27172a0637032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b571a5a1723172a072)) = box30328_18_gram309_run64 := by decide +kernel

private def box30328_18_gram309_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram309_run64.bind (run row30328Orientation.signs 26 0x63b8a2b572b5b1a571a5b0a58675b275a1756572a172a0726072b052b27172a031707130b376a2b572b5b1a571a5a1723172b271))).map Grid.toRows)
private def box30328_18_gram309_run96 : Option (Grid 12) := box30328_18_gram309_run96Rows.map Grid.ofRows
private theorem box30328_18_gram309_run96_eq : (box30328_18_gram309_run64.bind (run row30328Orientation.signs 26 0x63b8a2b572b5b1a571a5b0a58675b275a1756572a172a0726072b052b27172a031707130b376a2b572b5b1a571a5a1723172b271)) = box30328_18_gram309_run96 := by decide +kernel

private theorem box30328_18_gram309_run : box30328_18_gram305_right.bind (run row30328Orientation.signs 122 0x63b8a2b572b5b1a571a5b0a58675b275a1756572a172a0726072b052b27172a031707130b376a2b572b5b1a571a5a1723172b27172a0637032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b571a5a1723172a0726072b27172a03270713071a5a1723172a07272a0713071a5a1723172a0723270713072b571a5a172317272a0327071303120b2a772b5a0b571a5a172b05272a0327071303120b2a772b5a0b571a5b0a5a172b05272a0327071303120b2a7a0b571a5b0a5b052b2a072a032a0a370b0a7b2a6a0b5b0a5a073a672637232707230) = box30328_18_gram309_run96 :=
  run_from_eq row30328Orientation.signs 32 90 0x63b8a2b572b5b1a571a5b0a58675b275a1756572a172a0726072b052b27172a031707130b376a2b572b5b1a571a5a1723172b27172a0637032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b571a5a1723172a0726072b27172a03270713071a5a1723172a07272a0713071a5a1723172a0723270713072b571a5a172317272a0327071303120b2a772b5a0b571a5a172b05272a0327071303120b2a772b5a0b571a5b0a5a172b05272a0327071303120b2a7a0b571a5b0a5b052b2a072a032a0a370b0a7b2a6a0b5b0a5a073a672637232707230 box30328_18_gram309_run0_eq (run_from_eq row30328Orientation.signs 32 58 0x63b8a2b572b5b1a571a5b0a58675b275a1756572a172a0726072b052b27172a031707130b376a2b572b5b1a571a5a1723172b27172a0637032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b571a5a1723172a0726072b27172a03270713071a5a1723172a07272a0713071a5a1723172a0723270713072b571a5a172317272a0327071303120b2a772b5a0b571a5a172b05272a0 box30328_18_gram309_run32_eq (run_from_eq row30328Orientation.signs 32 26 0x63b8a2b572b5b1a571a5b0a58675b275a1756572a172a0726072b052b27172a031707130b376a2b572b5b1a571a5a1723172b27172a0637032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b571a5a1723172a072 box30328_18_gram309_run64_eq (box30328_18_gram309_run96_eq)))

private def box30328_18_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram309_run96 0 0 0 5 (172801252243287) false).map Grid.toRows)
private def box30328_18_gram309_left : Option (Grid 12) := box30328_18_gram309_leftRows.map Grid.ofRows
private theorem box30328_18_gram309_left_eq : splitChild? row30328Orientation.signs box30328_18_gram309_run96 0 0 0 5 (172801252243287) false = box30328_18_gram309_left := by decide +kernel

private def box30328_18_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram309_run96 0 0 0 5 (172801252243287) true).map Grid.toRows)
private def box30328_18_gram309_right : Option (Grid 12) := box30328_18_gram309_rightRows.map Grid.ofRows
private theorem box30328_18_gram309_right_eq : splitChild? row30328Orientation.signs box30328_18_gram309_run96 0 0 0 5 (172801252243287) true = box30328_18_gram309_right := by decide +kernel

private def box30328_18_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram309_left.bind (run row30328Orientation.signs 22 0x76535382653263b882b68653825365328230b3105310321063b8867380738753b052637031702150b3105310))).map Grid.toRows)
private def box30328_18_gram310_run0 : Option (Grid 12) := box30328_18_gram310_run0Rows.map Grid.ofRows
private theorem box30328_18_gram310_run0_eq : (box30328_18_gram309_left.bind (run row30328Orientation.signs 22 0x76535382653263b882b68653825365328230b3105310321063b8867380738753b052637031702150b3105310)) = box30328_18_gram310_run0 := by decide +kernel

private theorem box30328_18_gram310_run : box30328_18_gram309_left.bind (run row30328Orientation.signs 22 0x76535382653263b882b68653825365328230b3105310321063b8867380738753b052637031702150b3105310) = box30328_18_gram310_run0 :=
  box30328_18_gram310_run0_eq

def box30328_18_gram310 : Tree 12 := .close 22 0x76535382653263b882b68653825365328230b3105310321063b8867380738753b052637031702150b3105310
private theorem box30328_18_gram310_checked : box30328_18_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram309_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram310_run (by decide +kernel)

private def box30328_18_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram309_right.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b6a2b5a0b586538253a372b0526532b27172a063708230b3105310321063b8a2b5a0b5b1a5b0a5a17586738073875365726072b052b27172a06370317021507130b3105310))).map Grid.toRows)
private def box30328_18_gram311_run0 : Option (Grid 12) := box30328_18_gram311_run0Rows.map Grid.ofRows
private theorem box30328_18_gram311_run0_eq : (box30328_18_gram309_right.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b6a2b5a0b586538253a372b0526532b27172a063708230b3105310321063b8a2b5a0b5b1a5b0a5a17586738073875365726072b052b27172a06370317021507130b3105310)) = box30328_18_gram311_run0 := by decide +kernel

private def box30328_18_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram311_run0.bind (run row30328Orientation.signs 8 0x76535382653232a063b882b6a2b5a0b5))).map Grid.toRows)
private def box30328_18_gram311_run32 : Option (Grid 12) := box30328_18_gram311_run32Rows.map Grid.ofRows
private theorem box30328_18_gram311_run32_eq : (box30328_18_gram311_run0.bind (run row30328Orientation.signs 8 0x76535382653232a063b882b6a2b5a0b5)) = box30328_18_gram311_run32 := by decide +kernel

private theorem box30328_18_gram311_run : box30328_18_gram309_right.bind (run row30328Orientation.signs 40 0x76535382653232a063b882b6a2b5a0b586538253a372b0526532b27172a063708230b3105310321063b8a2b5a0b5b1a5b0a5a17586738073875365726072b052b27172a06370317021507130b3105310) = box30328_18_gram311_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x76535382653232a063b882b6a2b5a0b586538253a372b0526532b27172a063708230b3105310321063b8a2b5a0b5b1a5b0a5a17586738073875365726072b052b27172a06370317021507130b3105310 box30328_18_gram311_run0_eq (box30328_18_gram311_run32_eq)

def box30328_18_gram311 : Tree 12 := .close 40 0x76535382653232a063b882b6a2b5a0b586538253a372b0526532b27172a063708230b3105310321063b8a2b5a0b5b1a5b0a5a17586738073875365726072b052b27172a06370317021507130b3105310
private theorem box30328_18_gram311_checked : box30328_18_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram309_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram311_run (by decide +kernel)

def box30328_18_gram309 : Tree 12 := .split 122 0x63b8a2b572b5b1a571a5b0a58675b275a1756572a172a0726072b052b27172a031707130b376a2b572b5b1a571a5a1723172b27172a0637032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b5b1a571a5a1723172a072b27172a032707130a2b572b571a5a1723172a0726072b27172a03270713071a5a1723172a07272a0713071a5a1723172a0723270713072b571a5a172317272a0327071303120b2a772b5a0b571a5a172b05272a0327071303120b2a772b5a0b571a5b0a5a172b05272a0327071303120b2a7a0b571a5b0a5b052b2a072a032a0a370b0a7b2a6a0b5b0a5a073a672637232707230 0 5 (172801252243287) box30328_18_gram310 box30328_18_gram311
private theorem box30328_18_gram309_checked : box30328_18_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram305_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram309_run box30328_18_gram309_left_eq box30328_18_gram309_right_eq box30328_18_gram310_checked box30328_18_gram311_checked

def box30328_18_gram305 : Tree 12 := .split 7 0x72a065a7b3a7b0a7a1b5a0b5ba75 0 7 (103808708221115) box30328_18_gram306 box30328_18_gram309
private theorem box30328_18_gram305_checked : box30328_18_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram295_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram305_run box30328_18_gram305_left_eq box30328_18_gram305_right_eq box30328_18_gram306_checked box30328_18_gram309_checked

def box30328_18_gram295 : Tree 12 := .split 2 0xa0737230 5 7 (-143175304169175) box30328_18_gram296 box30328_18_gram305
theorem box30328_18_gram295_checked : box30328_18_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram285_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram295_run box30328_18_gram295_left_eq box30328_18_gram295_right_eq box30328_18_gram296_checked box30328_18_gram305_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
