module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_17_gram407_run : box30328_17_gram349_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram349_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram349_right

private def box30328_17_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram349_right 0 0 0 7 (161028099272603) false).map Grid.toRows)
private def box30328_17_gram407_left : Option (Grid 12) := box30328_17_gram407_leftRows.map Grid.ofRows
private theorem box30328_17_gram407_left_eq : splitChild? row30328Orientation.signs box30328_17_gram349_right 0 0 0 7 (161028099272603) false = box30328_17_gram407_left := by decide +kernel

private def box30328_17_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram349_right 0 0 0 7 (161028099272603) true).map Grid.toRows)
private def box30328_17_gram407_right : Option (Grid 12) := box30328_17_gram407_rightRows.map Grid.ofRows
private theorem box30328_17_gram407_right_eq : splitChild? row30328Orientation.signs box30328_17_gram349_right 0 0 0 7 (161028099272603) true = box30328_17_gram407_right := by decide +kernel

private theorem box30328_17_gram408_run : box30328_17_gram407_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram407_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram407_left

private def box30328_17_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram407_left 0 0 5 7 (-164132024820103) false).map Grid.toRows)
private def box30328_17_gram408_left : Option (Grid 12) := box30328_17_gram408_leftRows.map Grid.ofRows
private theorem box30328_17_gram408_left_eq : splitChild? row30328Orientation.signs box30328_17_gram407_left 0 0 5 7 (-164132024820103) false = box30328_17_gram408_left := by decide +kernel

private def box30328_17_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram407_left 0 0 5 7 (-164132024820103) true).map Grid.toRows)
private def box30328_17_gram408_right : Option (Grid 12) := box30328_17_gram408_rightRows.map Grid.ofRows
private theorem box30328_17_gram408_right_eq : splitChild? row30328Orientation.signs box30328_17_gram407_left 0 0 5 7 (-164132024820103) true = box30328_17_gram408_right := by decide +kernel

private def box30328_17_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram408_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_17_gram409_run0 : Option (Grid 12) := box30328_17_gram409_run0Rows.map Grid.ofRows
private theorem box30328_17_gram409_run0_eq : (box30328_17_gram408_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_17_gram409_run0 := by decide +kernel

private theorem box30328_17_gram409_run : box30328_17_gram408_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_17_gram409_run0 :=
  box30328_17_gram409_run0_eq

def box30328_17_gram409 : Tree 12 := .close 1 0x7150
private theorem box30328_17_gram409_checked : box30328_17_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram408_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram409_run (by decide +kernel)

private def box30328_17_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram408_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_17_gram410_run0 : Option (Grid 12) := box30328_17_gram410_run0Rows.map Grid.ofRows
private theorem box30328_17_gram410_run0_eq : (box30328_17_gram408_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_17_gram410_run0 := by decide +kernel

private theorem box30328_17_gram410_run : box30328_17_gram408_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_17_gram410_run0 :=
  box30328_17_gram410_run0_eq

private def box30328_17_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram410_run0 0 0 0 5 (184070452786755) false).map Grid.toRows)
private def box30328_17_gram410_left : Option (Grid 12) := box30328_17_gram410_leftRows.map Grid.ofRows
private theorem box30328_17_gram410_left_eq : splitChild? row30328Orientation.signs box30328_17_gram410_run0 0 0 0 5 (184070452786755) false = box30328_17_gram410_left := by decide +kernel

private def box30328_17_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram410_run0 0 0 0 5 (184070452786755) true).map Grid.toRows)
private def box30328_17_gram410_right : Option (Grid 12) := box30328_17_gram410_rightRows.map Grid.ofRows
private theorem box30328_17_gram410_right_eq : splitChild? row30328Orientation.signs box30328_17_gram410_run0 0 0 0 5 (184070452786755) true = box30328_17_gram410_right := by decide +kernel

private def box30328_17_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram410_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0a72150))).map Grid.toRows)
private def box30328_17_gram411_run0 : Option (Grid 12) := box30328_17_gram411_run0Rows.map Grid.ofRows
private theorem box30328_17_gram411_run0_eq : (box30328_17_gram410_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0a72150)) = box30328_17_gram411_run0 := by decide +kernel

private theorem box30328_17_gram411_run : box30328_17_gram410_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0a72150) = box30328_17_gram411_run0 :=
  box30328_17_gram411_run0_eq

private def box30328_17_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram411_run0 0 0 0 7 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram411_left : Option (Grid 12) := box30328_17_gram411_leftRows.map Grid.ofRows
private theorem box30328_17_gram411_left_eq : splitChild? row30328Orientation.signs box30328_17_gram411_run0 0 0 0 7 (137985745758451) false = box30328_17_gram411_left := by decide +kernel

private def box30328_17_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram411_run0 0 0 0 7 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram411_right : Option (Grid 12) := box30328_17_gram411_rightRows.map Grid.ofRows
private theorem box30328_17_gram411_right_eq : splitChild? row30328Orientation.signs box30328_17_gram411_run0 0 0 0 7 (137985745758451) true = box30328_17_gram411_right := by decide +kernel

private def box30328_17_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram411_left.bind (run row30328Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30328_17_gram412_run0 : Option (Grid 12) := box30328_17_gram412_run0Rows.map Grid.ofRows
private theorem box30328_17_gram412_run0_eq : (box30328_17_gram411_left.bind (run row30328Orientation.signs 1 0x3270)) = box30328_17_gram412_run0 := by decide +kernel

private theorem box30328_17_gram412_run : box30328_17_gram411_left.bind (run row30328Orientation.signs 1 0x3270) = box30328_17_gram412_run0 :=
  box30328_17_gram412_run0_eq

private def box30328_17_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram412_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram412_left : Option (Grid 12) := box30328_17_gram412_leftRows.map Grid.ofRows
private theorem box30328_17_gram412_left_eq : splitChild? row30328Orientation.signs box30328_17_gram412_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram412_left := by decide +kernel

private def box30328_17_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram412_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram412_right : Option (Grid 12) := box30328_17_gram412_rightRows.map Grid.ofRows
private theorem box30328_17_gram412_right_eq : splitChild? row30328Orientation.signs box30328_17_gram412_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram412_right := by decide +kernel

private def box30328_17_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram412_left.bind (run row30328Orientation.signs 32 0x8073805287b082b68253805286a032a082b6a2b5a0b58073a372b0526052a8b087b086a0b2a032a0825082306520a8b7a0b58073a853605287b0b0a7a0b5b0a5ba75b07580738753a6726572a372537032707250))).map Grid.toRows)
private def box30328_17_gram413_run0 : Option (Grid 12) := box30328_17_gram413_run0Rows.map Grid.ofRows
private theorem box30328_17_gram413_run0_eq : (box30328_17_gram412_left.bind (run row30328Orientation.signs 32 0x8073805287b082b68253805286a032a082b6a2b5a0b58073a372b0526052a8b087b086a0b2a032a0825082306520a8b7a0b58073a853605287b0b0a7a0b5b0a5ba75b07580738753a6726572a372537032707250)) = box30328_17_gram413_run0 := by decide +kernel

private def box30328_17_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram413_run0.bind (run row30328Orientation.signs 10 0x8073805287b082b68253805286a032a082b6a2b5))).map Grid.toRows)
private def box30328_17_gram413_run32 : Option (Grid 12) := box30328_17_gram413_run32Rows.map Grid.ofRows
private theorem box30328_17_gram413_run32_eq : (box30328_17_gram413_run0.bind (run row30328Orientation.signs 10 0x8073805287b082b68253805286a032a082b6a2b5)) = box30328_17_gram413_run32 := by decide +kernel

private theorem box30328_17_gram413_run : box30328_17_gram412_left.bind (run row30328Orientation.signs 42 0x8073805287b082b68253805286a032a082b6a2b5a0b58073a372b0526052a8b087b086a0b2a032a0825082306520a8b7a0b58073a853605287b0b0a7a0b5b0a5ba75b07580738753a6726572a372537032707250) = box30328_17_gram413_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x8073805287b082b68253805286a032a082b6a2b5a0b58073a372b0526052a8b087b086a0b2a032a0825082306520a8b7a0b58073a853605287b0b0a7a0b5b0a5ba75b07580738753a6726572a372537032707250 box30328_17_gram413_run0_eq (box30328_17_gram413_run32_eq)

def box30328_17_gram413 : Tree 12 := .close 42 0x8073805287b082b68253805286a032a082b6a2b5a0b58073a372b0526052a8b087b086a0b2a032a0825082306520a8b7a0b58073a853605287b0b0a7a0b5b0a5ba75b07580738753a6726572a372537032707250
private theorem box30328_17_gram413_checked : box30328_17_gram413.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram412_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram413_run (by decide +kernel)

private def box30328_17_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram412_right.bind (run row30328Orientation.signs 32 0x63b8a2b571a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b571a5867363b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b0b2a072a032a07130a2b5a0b5b0a58073a3723172b05287b0b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0b2a072a032a0a2b5a0b571a5b0a58073a372b05287b0a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a7b2a687b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_17_gram414_run0 : Option (Grid 12) := box30328_17_gram414_run0Rows.map Grid.ofRows
private theorem box30328_17_gram414_run0_eq : (box30328_17_gram412_right.bind (run row30328Orientation.signs 32 0x63b8a2b571a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b571a5867363b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b0b2a072a032a07130a2b5a0b5b0a58073a3723172b05287b0b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0b2a072a032a0a2b5a0b571a5b0a58073a372b05287b0a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a7b2a687b5a0b5b0a5ba75)) = box30328_17_gram414_run0 := by decide +kernel

private def box30328_17_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram414_run0.bind (run row30328Orientation.signs 32 0x63b8a2b571a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b571a5867363b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b0b2a072a032a07130a2b5a0b5b0a58073a3723172b05287b0b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0))).map Grid.toRows)
private def box30328_17_gram414_run32 : Option (Grid 12) := box30328_17_gram414_run32Rows.map Grid.ofRows
private theorem box30328_17_gram414_run32_eq : (box30328_17_gram414_run0.bind (run row30328Orientation.signs 32 0x63b8a2b571a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b571a5867363b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b0b2a072a032a07130a2b5a0b5b0a58073a3723172b05287b0b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0)) = box30328_17_gram414_run32 := by decide +kernel

private def box30328_17_gram414_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram414_run32.bind (run row30328Orientation.signs 32 0x63b8a2b571a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b571a5867363b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5))).map Grid.toRows)
private def box30328_17_gram414_run64 : Option (Grid 12) := box30328_17_gram414_run64Rows.map Grid.ofRows
private theorem box30328_17_gram414_run64_eq : (box30328_17_gram414_run32.bind (run row30328Orientation.signs 32 0x63b8a2b571a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b571a5867363b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5)) = box30328_17_gram414_run64 := by decide +kernel

private def box30328_17_gram414_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram414_run64.bind (run row30328Orientation.signs 32 0x63b8a2b571a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b571a5867363b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2))).map Grid.toRows)
private def box30328_17_gram414_run96 : Option (Grid 12) := box30328_17_gram414_run96Rows.map Grid.ofRows
private theorem box30328_17_gram414_run96_eq : (box30328_17_gram414_run64.bind (run row30328Orientation.signs 32 0x63b8a2b571a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b571a5867363b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2)) = box30328_17_gram414_run96 := by decide +kernel

private def box30328_17_gram414_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram414_run96.bind (run row30328Orientation.signs 7 0x63b8a2b571a58673b3a2a3726372))).map Grid.toRows)
private def box30328_17_gram414_run128 : Option (Grid 12) := box30328_17_gram414_run128Rows.map Grid.ofRows
private theorem box30328_17_gram414_run128_eq : (box30328_17_gram414_run96.bind (run row30328Orientation.signs 7 0x63b8a2b571a58673b3a2a3726372)) = box30328_17_gram414_run128 := by decide +kernel

private theorem box30328_17_gram414_run : box30328_17_gram412_right.bind (run row30328Orientation.signs 135 0x63b8a2b571a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b571a5867363b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b0b2a072a032a07130a2b5a0b5b0a58073a3723172b05287b0b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0b2a072a032a0a2b5a0b571a5b0a58073a372b05287b0a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a7b2a687b5a0b5b0a5ba75) = box30328_17_gram414_run128 :=
  run_from_eq row30328Orientation.signs 32 103 0x63b8a2b571a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b571a5867363b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b0b2a072a032a07130a2b5a0b5b0a58073a3723172b05287b0b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0b2a072a032a0a2b5a0b571a5b0a58073a372b05287b0a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a7b2a687b5a0b5b0a5ba75 box30328_17_gram414_run0_eq (run_from_eq row30328Orientation.signs 32 71 0x63b8a2b571a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b571a5867363b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b0b2a072a032a07130a2b5a0b5b0a58073a3723172b05287b0b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0 box30328_17_gram414_run32_eq (run_from_eq row30328Orientation.signs 32 39 0x63b8a2b571a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b571a5867363b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5 box30328_17_gram414_run64_eq (run_from_eq row30328Orientation.signs 32 7 0x63b8a2b571a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b571a5867363b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2 box30328_17_gram414_run96_eq (box30328_17_gram414_run128_eq))))

private def box30328_17_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram414_run128 0 0 0 5 (172549276029679) false).map Grid.toRows)
private def box30328_17_gram414_left : Option (Grid 12) := box30328_17_gram414_leftRows.map Grid.ofRows
private theorem box30328_17_gram414_left_eq : splitChild? row30328Orientation.signs box30328_17_gram414_run128 0 0 0 5 (172549276029679) false = box30328_17_gram414_left := by decide +kernel

private def box30328_17_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram414_run128 0 0 0 5 (172549276029679) true).map Grid.toRows)
private def box30328_17_gram414_right : Option (Grid 12) := box30328_17_gram414_rightRows.map Grid.ofRows
private theorem box30328_17_gram414_right_eq : splitChild? row30328Orientation.signs box30328_17_gram414_run128 0 0 0 5 (172549276029679) true = box30328_17_gram414_right := by decide +kernel

private def box30328_17_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram414_left.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b686538253652063b8867360736372607232a063b88673a372637287b072a032a0b310531063b8a2b5a0b5b1a5b0a5a17586738073a3726372b05287b0b2a072a032a07130b31063b8a0b5b1a5b0a5a1758673a1723172b052215082307130))).map Grid.toRows)
private def box30328_17_gram415_run0 : Option (Grid 12) := box30328_17_gram415_run0Rows.map Grid.ofRows
private theorem box30328_17_gram415_run0_eq : (box30328_17_gram414_left.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b686538253652063b8867360736372607232a063b88673a372637287b072a032a0b310531063b8a2b5a0b5b1a5b0a5a17586738073a3726372b05287b0b2a072a032a07130b31063b8a0b5b1a5b0a5a1758673a1723172b052215082307130)) = box30328_17_gram415_run0 := by decide +kernel

private def box30328_17_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram415_run0.bind (run row30328Orientation.signs 21 0x76535382653263b853b782b686538253652063b8867360736372607232a063b88673a372637287b072a0))).map Grid.toRows)
private def box30328_17_gram415_run32 : Option (Grid 12) := box30328_17_gram415_run32Rows.map Grid.ofRows
private theorem box30328_17_gram415_run32_eq : (box30328_17_gram415_run0.bind (run row30328Orientation.signs 21 0x76535382653263b853b782b686538253652063b8867360736372607232a063b88673a372637287b072a0)) = box30328_17_gram415_run32 := by decide +kernel

private theorem box30328_17_gram415_run : box30328_17_gram414_left.bind (run row30328Orientation.signs 53 0x76535382653263b853b782b686538253652063b8867360736372607232a063b88673a372637287b072a032a0b310531063b8a2b5a0b5b1a5b0a5a17586738073a3726372b05287b0b2a072a032a07130b31063b8a0b5b1a5b0a5a1758673a1723172b052215082307130) = box30328_17_gram415_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x76535382653263b853b782b686538253652063b8867360736372607232a063b88673a372637287b072a032a0b310531063b8a2b5a0b5b1a5b0a5a17586738073a3726372b05287b0b2a072a032a07130b31063b8a0b5b1a5b0a5a1758673a1723172b052215082307130 box30328_17_gram415_run0_eq (box30328_17_gram415_run32_eq)

def box30328_17_gram415 : Tree 12 := .close 53 0x76535382653263b853b782b686538253652063b8867360736372607232a063b88673a372637287b072a032a0b310531063b8a2b5a0b5b1a5b0a5a17586738073a3726372b05287b0b2a072a032a07130b31063b8a0b5b1a5b0a5a1758673a1723172b052215082307130
private theorem box30328_17_gram415_checked : box30328_17_gram415.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram414_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram415_run (by decide +kernel)

private def box30328_17_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram414_right.bind (run row30328Orientation.signs 32 0x20656583607386535382637260528532653232a0531063b882b6a2b5a0b5b0a586738253a3726372b05287b0b2a072a032a031708230b310531063b8a0b5b1a571a5b0a58673a3726372a1723172b35232a021505310))).map Grid.toRows)
private def box30328_17_gram416_run0 : Option (Grid 12) := box30328_17_gram416_run0Rows.map Grid.ofRows
private theorem box30328_17_gram416_run0_eq : (box30328_17_gram414_right.bind (run row30328Orientation.signs 32 0x20656583607386535382637260528532653232a0531063b882b6a2b5a0b5b0a586738253a3726372b05287b0b2a072a032a031708230b310531063b8a0b5b1a571a5b0a58673a3726372a1723172b35232a021505310)) = box30328_17_gram416_run0 := by decide +kernel

private def box30328_17_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram416_run0.bind (run row30328Orientation.signs 11 0x20656583607386535382637260528532653232a05310))).map Grid.toRows)
private def box30328_17_gram416_run32 : Option (Grid 12) := box30328_17_gram416_run32Rows.map Grid.ofRows
private theorem box30328_17_gram416_run32_eq : (box30328_17_gram416_run0.bind (run row30328Orientation.signs 11 0x20656583607386535382637260528532653232a05310)) = box30328_17_gram416_run32 := by decide +kernel

private theorem box30328_17_gram416_run : box30328_17_gram414_right.bind (run row30328Orientation.signs 43 0x20656583607386535382637260528532653232a0531063b882b6a2b5a0b5b0a586738253a3726372b05287b0b2a072a032a031708230b310531063b8a0b5b1a571a5b0a58673a3726372a1723172b35232a021505310) = box30328_17_gram416_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x20656583607386535382637260528532653232a0531063b882b6a2b5a0b5b0a586738253a3726372b05287b0b2a072a032a031708230b310531063b8a0b5b1a571a5b0a58673a3726372a1723172b35232a021505310 box30328_17_gram416_run0_eq (box30328_17_gram416_run32_eq)

def box30328_17_gram416 : Tree 12 := .close 43 0x20656583607386535382637260528532653232a0531063b882b6a2b5a0b5b0a586738253a3726372b05287b0b2a072a032a031708230b310531063b8a0b5b1a571a5b0a58673a3726372a1723172b35232a021505310
private theorem box30328_17_gram416_checked : box30328_17_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram414_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram416_run (by decide +kernel)

def box30328_17_gram414 : Tree 12 := .split 135 0x63b8a2b571a58673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b571a5867363b88673b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a586738073b3a2a3726372a1723172b05287b0b2a072a032a0713063b8a2b5a0b571a5b0a58073b3a2a372a1723172b05287b0b2a072a032a07130a2b5a0b5b0a58073a3723172b05287b0b2a072a032a07130a2b5a0b571a5b0a5a3723172b052a1b0b2a072a032a0a2b5a0b571a5b0a58073a372b05287b0a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a7b2a687b5a0b5b0a5ba75 0 5 (172549276029679) box30328_17_gram415 box30328_17_gram416
private theorem box30328_17_gram414_checked : box30328_17_gram414.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram412_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram414_run box30328_17_gram414_left_eq box30328_17_gram414_right_eq box30328_17_gram415_checked box30328_17_gram416_checked

def box30328_17_gram412 : Tree 12 := .split 1 0x3270 5 7 (-142641634079700) box30328_17_gram413 box30328_17_gram414
private theorem box30328_17_gram412_checked : box30328_17_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram411_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram412_run box30328_17_gram412_left_eq box30328_17_gram412_right_eq box30328_17_gram413_checked box30328_17_gram414_checked

private def box30328_17_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram411_right.bind (run row30328Orientation.signs 24 0x60b880b6b0868073605287b086b086a065a0a850a8b7b0a58073605287b0a0b5b0a5b075a0738073a672657272507230))).map Grid.toRows)
private def box30328_17_gram417_run0 : Option (Grid 12) := box30328_17_gram417_run0Rows.map Grid.ofRows
private theorem box30328_17_gram417_run0_eq : (box30328_17_gram411_right.bind (run row30328Orientation.signs 24 0x60b880b6b0868073605287b086b086a065a0a850a8b7b0a58073605287b0a0b5b0a5b075a0738073a672657272507230)) = box30328_17_gram417_run0 := by decide +kernel

private theorem box30328_17_gram417_run : box30328_17_gram411_right.bind (run row30328Orientation.signs 24 0x60b880b6b0868073605287b086b086a065a0a850a8b7b0a58073605287b0a0b5b0a5b075a0738073a672657272507230) = box30328_17_gram417_run0 :=
  box30328_17_gram417_run0_eq

def box30328_17_gram417 : Tree 12 := .close 24 0x60b880b6b0868073605287b086b086a065a0a850a8b7b0a58073605287b0a0b5b0a5b075a0738073a672657272507230
private theorem box30328_17_gram417_checked : box30328_17_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram411_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram417_run (by decide +kernel)

def box30328_17_gram411 : Tree 12 := .split 4 0xa0b5b0a5b0a72150 0 7 (137985745758451) box30328_17_gram412 box30328_17_gram417
private theorem box30328_17_gram411_checked : box30328_17_gram411.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram410_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram411_run box30328_17_gram411_left_eq box30328_17_gram411_right_eq box30328_17_gram412_checked box30328_17_gram417_checked

private def box30328_17_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram410_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_17_gram418_run0 : Option (Grid 12) := box30328_17_gram418_run0Rows.map Grid.ofRows
private theorem box30328_17_gram418_run0_eq : (box30328_17_gram410_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_17_gram418_run0 := by decide +kernel

private theorem box30328_17_gram418_run : box30328_17_gram410_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_17_gram418_run0 :=
  box30328_17_gram418_run0_eq

def box30328_17_gram418 : Tree 12 := .close 1 0x7150
private theorem box30328_17_gram418_checked : box30328_17_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram410_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram418_run (by decide +kernel)

def box30328_17_gram410 : Tree 12 := .split 1 0xba75 0 5 (184070452786755) box30328_17_gram411 box30328_17_gram418
private theorem box30328_17_gram410_checked : box30328_17_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram408_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram410_run box30328_17_gram410_left_eq box30328_17_gram410_right_eq box30328_17_gram411_checked box30328_17_gram418_checked

def box30328_17_gram408 : Tree 12 := .split 0 0x0 5 7 (-164132024820103) box30328_17_gram409 box30328_17_gram410
private theorem box30328_17_gram408_checked : box30328_17_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram407_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram408_run box30328_17_gram408_left_eq box30328_17_gram408_right_eq box30328_17_gram409_checked box30328_17_gram410_checked

private def box30328_17_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram407_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_17_gram419_run0 : Option (Grid 12) := box30328_17_gram419_run0Rows.map Grid.ofRows
private theorem box30328_17_gram419_run0_eq : (box30328_17_gram407_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_17_gram419_run0 := by decide +kernel

private theorem box30328_17_gram419_run : box30328_17_gram407_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_17_gram419_run0 :=
  box30328_17_gram419_run0_eq

def box30328_17_gram419 : Tree 12 := .close 1 0x7150
private theorem box30328_17_gram419_checked : box30328_17_gram419.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram407_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram419_run (by decide +kernel)

def box30328_17_gram407 : Tree 12 := .split 0 0x0 0 7 (161028099272603) box30328_17_gram408 box30328_17_gram419
theorem box30328_17_gram407_checked : box30328_17_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram349_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram407_run box30328_17_gram407_left_eq box30328_17_gram407_right_eq box30328_17_gram408_checked box30328_17_gram419_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
