module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram421_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_20_gram422_run0 : Option (Grid 12) := box30328_20_gram422_run0Rows.map Grid.ofRows
private theorem box30328_20_gram422_run0_eq : (box30328_20_gram421_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_20_gram422_run0 := by decide +kernel

private theorem box30328_20_gram422_run : box30328_20_gram421_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_20_gram422_run0 :=
  box30328_20_gram422_run0_eq

private def box30328_20_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram422_run0 0 0 0 5 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram422_left : Option (Grid 12) := box30328_20_gram422_leftRows.map Grid.ofRows
private theorem box30328_20_gram422_left_eq : splitChild? row30328Orientation.signs box30328_20_gram422_run0 0 0 0 5 (138943994674910) false = box30328_20_gram422_left := by decide +kernel

private def box30328_20_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram422_run0 0 0 0 5 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram422_right : Option (Grid 12) := box30328_20_gram422_rightRows.map Grid.ofRows
private theorem box30328_20_gram422_right_eq : splitChild? row30328Orientation.signs box30328_20_gram422_run0 0 0 0 5 (138943994674910) true = box30328_20_gram422_right := by decide +kernel

private theorem box30328_20_gram423_run : box30328_20_gram422_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram422_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram422_left

private def box30328_20_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram422_left 0 0 0 7 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram423_left : Option (Grid 12) := box30328_20_gram423_leftRows.map Grid.ofRows
private theorem box30328_20_gram423_left_eq : splitChild? row30328Orientation.signs box30328_20_gram422_left 0 0 0 7 (138943994674910) false = box30328_20_gram423_left := by decide +kernel

private def box30328_20_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram422_left 0 0 0 7 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram423_right : Option (Grid 12) := box30328_20_gram423_rightRows.map Grid.ofRows
private theorem box30328_20_gram423_right_eq : splitChild? row30328Orientation.signs box30328_20_gram422_left 0 0 0 7 (138943994674910) true = box30328_20_gram423_right := by decide +kernel

private def box30328_20_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram423_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_20_gram424_run0 : Option (Grid 12) := box30328_20_gram424_run0Rows.map Grid.ofRows
private theorem box30328_20_gram424_run0_eq : (box30328_20_gram423_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_20_gram424_run0 := by decide +kernel

private theorem box30328_20_gram424_run : box30328_20_gram423_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_20_gram424_run0 :=
  box30328_20_gram424_run0_eq

private def box30328_20_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram424_run0 0 0 5 7 (-186531036850064) false).map Grid.toRows)
private def box30328_20_gram424_left : Option (Grid 12) := box30328_20_gram424_leftRows.map Grid.ofRows
private theorem box30328_20_gram424_left_eq : splitChild? row30328Orientation.signs box30328_20_gram424_run0 0 0 5 7 (-186531036850064) false = box30328_20_gram424_left := by decide +kernel

private def box30328_20_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram424_run0 0 0 5 7 (-186531036850064) true).map Grid.toRows)
private def box30328_20_gram424_right : Option (Grid 12) := box30328_20_gram424_rightRows.map Grid.ofRows
private theorem box30328_20_gram424_right_eq : splitChild? row30328Orientation.signs box30328_20_gram424_run0 0 0 5 7 (-186531036850064) true = box30328_20_gram424_right := by decide +kernel

private def box30328_20_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram424_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram425_run0 : Option (Grid 12) := box30328_20_gram425_run0Rows.map Grid.ofRows
private theorem box30328_20_gram425_run0_eq : (box30328_20_gram424_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram425_run0 := by decide +kernel

private theorem box30328_20_gram425_run : box30328_20_gram424_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram425_run0 :=
  box30328_20_gram425_run0_eq

def box30328_20_gram425 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram425_checked : box30328_20_gram425.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram424_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram425_run (by decide +kernel)

private def box30328_20_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram424_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75))).map Grid.toRows)
private def box30328_20_gram426_run0 : Option (Grid 12) := box30328_20_gram426_run0Rows.map Grid.ofRows
private theorem box30328_20_gram426_run0_eq : (box30328_20_gram424_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75)) = box30328_20_gram426_run0 := by decide +kernel

private theorem box30328_20_gram426_run : box30328_20_gram424_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75) = box30328_20_gram426_run0 :=
  box30328_20_gram426_run0_eq

private def box30328_20_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram426_run0 0 0 0 5 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram426_left : Option (Grid 12) := box30328_20_gram426_leftRows.map Grid.ofRows
private theorem box30328_20_gram426_left_eq : splitChild? row30328Orientation.signs box30328_20_gram426_run0 0 0 0 5 (127490167093844) false = box30328_20_gram426_left := by decide +kernel

private def box30328_20_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram426_run0 0 0 0 5 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram426_right : Option (Grid 12) := box30328_20_gram426_rightRows.map Grid.ofRows
private theorem box30328_20_gram426_right_eq : splitChild? row30328Orientation.signs box30328_20_gram426_run0 0 0 0 5 (127490167093844) true = box30328_20_gram426_right := by decide +kernel

private def box30328_20_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram426_left.bind (run row30328Orientation.signs 32 0x53b772b580738753b3a0b250531053b7a3723172a0726052b3a0321072b571a5b0736572a372a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a032a0b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150))).map Grid.toRows)
private def box30328_20_gram427_run0 : Option (Grid 12) := box30328_20_gram427_run0Rows.map Grid.ofRows
private theorem box30328_20_gram427_run0_eq : (box30328_20_gram426_left.bind (run row30328Orientation.signs 32 0x53b772b580738753b3a0b250531053b7a3723172a0726052b3a0321072b571a5b0736572a372a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a032a0b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150)) = box30328_20_gram427_run0 := by decide +kernel

private def box30328_20_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram427_run0.bind (run row30328Orientation.signs 32 0x53b772b580738753b3a0b250531053b7a3723172a0726052b3a0321072b571a5b0736572a372a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a032a0b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5))).map Grid.toRows)
private def box30328_20_gram427_run32 : Option (Grid 12) := box30328_20_gram427_run32Rows.map Grid.ofRows
private theorem box30328_20_gram427_run32_eq : (box30328_20_gram427_run0.bind (run row30328Orientation.signs 32 0x53b772b580738753b3a0b250531053b7a3723172a0726052b3a0321072b571a5b0736572a372a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a032a0b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5)) = box30328_20_gram427_run32 := by decide +kernel

private def box30328_20_gram427_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram427_run32.bind (run row30328Orientation.signs 25 0x53b772b580738753b3a0b250531053b7a3723172a0726052b3a0321072b571a5b0736572a372a1723172a072a051a1b0b3a0))).map Grid.toRows)
private def box30328_20_gram427_run64 : Option (Grid 12) := box30328_20_gram427_run64Rows.map Grid.ofRows
private theorem box30328_20_gram427_run64_eq : (box30328_20_gram427_run32.bind (run row30328Orientation.signs 25 0x53b772b580738753b3a0b250531053b7a3723172a0726052b3a0321072b571a5b0736572a372a1723172a072a051a1b0b3a0)) = box30328_20_gram427_run64 := by decide +kernel

private theorem box30328_20_gram427_run : box30328_20_gram426_left.bind (run row30328Orientation.signs 89 0x53b772b580738753b3a0b250531053b7a3723172a0726052b3a0321072b571a5b0736572a372a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a032a0b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150) = box30328_20_gram427_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x53b772b580738753b3a0b250531053b7a3723172a0726052b3a0321072b571a5b0736572a372a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a032a0b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150 box30328_20_gram427_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x53b772b580738753b3a0b250531053b7a3723172a0726052b3a0321072b571a5b0736572a372a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a032a0b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5 box30328_20_gram427_run32_eq (box30328_20_gram427_run64_eq))

private def box30328_20_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram427_run64 0 0 0 7 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram427_left : Option (Grid 12) := box30328_20_gram427_leftRows.map Grid.ofRows
private theorem box30328_20_gram427_left_eq : splitChild? row30328Orientation.signs box30328_20_gram427_run64 0 0 0 7 (127490167093844) false = box30328_20_gram427_left := by decide +kernel

private def box30328_20_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram427_run64 0 0 0 7 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram427_right : Option (Grid 12) := box30328_20_gram427_rightRows.map Grid.ofRows
private theorem box30328_20_gram427_right_eq : splitChild? row30328Orientation.signs box30328_20_gram427_run64 0 0 0 7 (127490167093844) true = box30328_20_gram427_right := by decide +kernel

private def box30328_20_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram427_left.bind (run row30328Orientation.signs 22 0x763063b860738653605263b86583865365b063708650531063b831b771a5b07380738753a172607286507120))).map Grid.toRows)
private def box30328_20_gram428_run0 : Option (Grid 12) := box30328_20_gram428_run0Rows.map Grid.ofRows
private theorem box30328_20_gram428_run0_eq : (box30328_20_gram427_left.bind (run row30328Orientation.signs 22 0x763063b860738653605263b86583865365b063708650531063b831b771a5b07380738753a172607286507120)) = box30328_20_gram428_run0 := by decide +kernel

private theorem box30328_20_gram428_run : box30328_20_gram427_left.bind (run row30328Orientation.signs 22 0x763063b860738653605263b86583865365b063708650531063b831b771a5b07380738753a172607286507120) = box30328_20_gram428_run0 :=
  box30328_20_gram428_run0_eq

def box30328_20_gram428 : Tree 12 := .close 22 0x763063b860738653605263b86583865365b063708650531063b831b771a5b07380738753a172607286507120
private theorem box30328_20_gram428_checked : box30328_20_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram427_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram428_run (by decide +kernel)

private def box30328_20_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram427_right.bind (run row30328Orientation.signs 14 0x763063b88653605265b06370865063b8b07380736572607286507230))).map Grid.toRows)
private def box30328_20_gram429_run0 : Option (Grid 12) := box30328_20_gram429_run0Rows.map Grid.ofRows
private theorem box30328_20_gram429_run0_eq : (box30328_20_gram427_right.bind (run row30328Orientation.signs 14 0x763063b88653605265b06370865063b8b07380736572607286507230)) = box30328_20_gram429_run0 := by decide +kernel

private theorem box30328_20_gram429_run : box30328_20_gram427_right.bind (run row30328Orientation.signs 14 0x763063b88653605265b06370865063b8b07380736572607286507230) = box30328_20_gram429_run0 :=
  box30328_20_gram429_run0_eq

def box30328_20_gram429 : Tree 12 := .close 14 0x763063b88653605265b06370865063b8b07380736572607286507230
private theorem box30328_20_gram429_checked : box30328_20_gram429.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram427_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram429_run (by decide +kernel)

def box30328_20_gram427 : Tree 12 := .split 89 0x53b772b580738753b3a0b250531053b7a3723172a0726052b3a0321072b571a5b0736572a372a1723172a072a051a1b0b3a032a0b25072b571a5b073a372a172a072b3a032a0b25072b5a0b571a5b073a372b052a1b0b3a032a0b250b21072b5a0b5b073a372b052b3a032a0b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150 0 7 (127490167093844) box30328_20_gram428 box30328_20_gram429
private theorem box30328_20_gram427_checked : box30328_20_gram427.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram426_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram427_run box30328_20_gram427_left_eq box30328_20_gram427_right_eq box30328_20_gram428_checked box30328_20_gram429_checked

private def box30328_20_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram426_right.bind (run row30328Orientation.signs 32 0x63b886508073875353106572317265a032a053b772b5a0b571a5b052a051a1b0b3a0b250b210a0b5b073b052b3a0b2a0a0b5a372b0526052b2a032a03120a0b5b0a56572a372b052327072502150))).map Grid.toRows)
private def box30328_20_gram430_run0 : Option (Grid 12) := box30328_20_gram430_run0Rows.map Grid.ofRows
private theorem box30328_20_gram430_run0_eq : (box30328_20_gram426_right.bind (run row30328Orientation.signs 32 0x63b886508073875353106572317265a032a053b772b5a0b571a5b052a051a1b0b3a0b250b210a0b5b073b052b3a0b2a0a0b5a372b0526052b2a032a03120a0b5b0a56572a372b052327072502150)) = box30328_20_gram430_run0 := by decide +kernel

private def box30328_20_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram430_run0.bind (run row30328Orientation.signs 7 0x63b8865080738753531065723172))).map Grid.toRows)
private def box30328_20_gram430_run32 : Option (Grid 12) := box30328_20_gram430_run32Rows.map Grid.ofRows
private theorem box30328_20_gram430_run32_eq : (box30328_20_gram430_run0.bind (run row30328Orientation.signs 7 0x63b8865080738753531065723172)) = box30328_20_gram430_run32 := by decide +kernel

private theorem box30328_20_gram430_run : box30328_20_gram426_right.bind (run row30328Orientation.signs 39 0x63b886508073875353106572317265a032a053b772b5a0b571a5b052a051a1b0b3a0b250b210a0b5b073b052b3a0b2a0a0b5a372b0526052b2a032a03120a0b5b0a56572a372b052327072502150) = box30328_20_gram430_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x63b886508073875353106572317265a032a053b772b5a0b571a5b052a051a1b0b3a0b250b210a0b5b073b052b3a0b2a0a0b5a372b0526052b2a032a03120a0b5b0a56572a372b052327072502150 box30328_20_gram430_run0_eq (box30328_20_gram430_run32_eq)

private def box30328_20_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram430_run32 0 0 0 7 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram430_left : Option (Grid 12) := box30328_20_gram430_leftRows.map Grid.ofRows
private theorem box30328_20_gram430_left_eq : splitChild? row30328Orientation.signs box30328_20_gram430_run32 0 0 0 7 (127490167093844) false = box30328_20_gram430_left := by decide +kernel

private def box30328_20_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram430_run32 0 0 0 7 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram430_right : Option (Grid 12) := box30328_20_gram430_rightRows.map Grid.ofRows
private theorem box30328_20_gram430_right_eq : splitChild? row30328Orientation.signs box30328_20_gram430_run32 0 0 0 7 (127490167093844) true = box30328_20_gram430_right := by decide +kernel

private def box30328_20_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram430_left.bind (run row30328Orientation.signs 13 0x7063605263b8658386536370865053b765b065a0b370b073a072))).map Grid.toRows)
private def box30328_20_gram431_run0 : Option (Grid 12) := box30328_20_gram431_run0Rows.map Grid.ofRows
private theorem box30328_20_gram431_run0_eq : (box30328_20_gram430_left.bind (run row30328Orientation.signs 13 0x7063605263b8658386536370865053b765b065a0b370b073a072)) = box30328_20_gram431_run0 := by decide +kernel

private theorem box30328_20_gram431_run : box30328_20_gram430_left.bind (run row30328Orientation.signs 13 0x7063605263b8658386536370865053b765b065a0b370b073a072) = box30328_20_gram431_run0 :=
  box30328_20_gram431_run0_eq

def box30328_20_gram431 : Tree 12 := .close 13 0x7063605263b8658386536370865053b765b065a0b370b073a072
private theorem box30328_20_gram431_checked : box30328_20_gram431.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram430_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram431_run (by decide +kernel)

private def box30328_20_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram430_right.bind (run row30328Orientation.signs 17 0x6052652060b880b6607565838673b073807387536372537260725370327072507230))).map Grid.toRows)
private def box30328_20_gram432_run0 : Option (Grid 12) := box30328_20_gram432_run0Rows.map Grid.ofRows
private theorem box30328_20_gram432_run0_eq : (box30328_20_gram430_right.bind (run row30328Orientation.signs 17 0x6052652060b880b6607565838673b073807387536372537260725370327072507230)) = box30328_20_gram432_run0 := by decide +kernel

private theorem box30328_20_gram432_run : box30328_20_gram430_right.bind (run row30328Orientation.signs 17 0x6052652060b880b6607565838673b073807387536372537260725370327072507230) = box30328_20_gram432_run0 :=
  box30328_20_gram432_run0_eq

def box30328_20_gram432 : Tree 12 := .close 17 0x6052652060b880b6607565838673b073807387536372537260725370327072507230
private theorem box30328_20_gram432_checked : box30328_20_gram432.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram430_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram432_run (by decide +kernel)

def box30328_20_gram430 : Tree 12 := .split 39 0x63b886508073875353106572317265a032a053b772b5a0b571a5b052a051a1b0b3a0b250b210a0b5b073b052b3a0b2a0a0b5a372b0526052b2a032a03120a0b5b0a56572a372b052327072502150 0 7 (127490167093844) box30328_20_gram431 box30328_20_gram432
private theorem box30328_20_gram430_checked : box30328_20_gram430.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram426_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram430_run box30328_20_gram430_left_eq box30328_20_gram430_right_eq box30328_20_gram431_checked box30328_20_gram432_checked

def box30328_20_gram426 : Tree 12 := .split 3 0xb2a5b0a5ba75 0 5 (127490167093844) box30328_20_gram427 box30328_20_gram430
private theorem box30328_20_gram426_checked : box30328_20_gram426.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram424_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram426_run box30328_20_gram426_left_eq box30328_20_gram426_right_eq box30328_20_gram427_checked box30328_20_gram430_checked

def box30328_20_gram424 : Tree 12 := .split 2 0x63723270 5 7 (-186531036850064) box30328_20_gram425 box30328_20_gram426
private theorem box30328_20_gram424_checked : box30328_20_gram424.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram423_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram424_run box30328_20_gram424_left_eq box30328_20_gram424_right_eq box30328_20_gram425_checked box30328_20_gram426_checked

private def box30328_20_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram423_right.bind (run row30328Orientation.signs 2 0x20757230))).map Grid.toRows)
private def box30328_20_gram433_run0 : Option (Grid 12) := box30328_20_gram433_run0Rows.map Grid.ofRows
private theorem box30328_20_gram433_run0_eq : (box30328_20_gram423_right.bind (run row30328Orientation.signs 2 0x20757230)) = box30328_20_gram433_run0 := by decide +kernel

private theorem box30328_20_gram433_run : box30328_20_gram423_right.bind (run row30328Orientation.signs 2 0x20757230) = box30328_20_gram433_run0 :=
  box30328_20_gram433_run0_eq

def box30328_20_gram433 : Tree 12 := .close 2 0x20757230
private theorem box30328_20_gram433_checked : box30328_20_gram433.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram423_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram433_run (by decide +kernel)

def box30328_20_gram423 : Tree 12 := .split 0 0x0 0 7 (138943994674910) box30328_20_gram424 box30328_20_gram433
private theorem box30328_20_gram423_checked : box30328_20_gram423.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram422_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram423_run box30328_20_gram423_left_eq box30328_20_gram423_right_eq box30328_20_gram424_checked box30328_20_gram433_checked

private def box30328_20_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram422_right.bind (run row30328Orientation.signs 4 0x6372327072502150))).map Grid.toRows)
private def box30328_20_gram434_run0 : Option (Grid 12) := box30328_20_gram434_run0Rows.map Grid.ofRows
private theorem box30328_20_gram434_run0_eq : (box30328_20_gram422_right.bind (run row30328Orientation.signs 4 0x6372327072502150)) = box30328_20_gram434_run0 := by decide +kernel

private theorem box30328_20_gram434_run : box30328_20_gram422_right.bind (run row30328Orientation.signs 4 0x6372327072502150) = box30328_20_gram434_run0 :=
  box30328_20_gram434_run0_eq

private def box30328_20_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram434_run0 0 0 0 7 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram434_left : Option (Grid 12) := box30328_20_gram434_leftRows.map Grid.ofRows
private theorem box30328_20_gram434_left_eq : splitChild? row30328Orientation.signs box30328_20_gram434_run0 0 0 0 7 (138943994674910) false = box30328_20_gram434_left := by decide +kernel

private def box30328_20_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram434_run0 0 0 0 7 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram434_right : Option (Grid 12) := box30328_20_gram434_rightRows.map Grid.ofRows
private theorem box30328_20_gram434_right_eq : splitChild? row30328Orientation.signs box30328_20_gram434_run0 0 0 0 7 (138943994674910) true = box30328_20_gram434_right := by decide +kernel

private def box30328_20_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram434_left.bind (run row30328Orientation.signs 16 0xa37232a0a372b0526052b27132a07120a0b5a6726572a372b052b27172507150))).map Grid.toRows)
private def box30328_20_gram435_run0 : Option (Grid 12) := box30328_20_gram435_run0Rows.map Grid.ofRows
private theorem box30328_20_gram435_run0_eq : (box30328_20_gram434_left.bind (run row30328Orientation.signs 16 0xa37232a0a372b0526052b27132a07120a0b5a6726572a372b052b27172507150)) = box30328_20_gram435_run0 := by decide +kernel

private theorem box30328_20_gram435_run : box30328_20_gram434_left.bind (run row30328Orientation.signs 16 0xa37232a0a372b0526052b27132a07120a0b5a6726572a372b052b27172507150) = box30328_20_gram435_run0 :=
  box30328_20_gram435_run0_eq

private def box30328_20_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram435_run0 0 0 5 7 (-186531036850064) false).map Grid.toRows)
private def box30328_20_gram435_left : Option (Grid 12) := box30328_20_gram435_leftRows.map Grid.ofRows
private theorem box30328_20_gram435_left_eq : splitChild? row30328Orientation.signs box30328_20_gram435_run0 0 0 5 7 (-186531036850064) false = box30328_20_gram435_left := by decide +kernel

private def box30328_20_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram435_run0 0 0 5 7 (-186531036850064) true).map Grid.toRows)
private def box30328_20_gram435_right : Option (Grid 12) := box30328_20_gram435_rightRows.map Grid.ofRows
private theorem box30328_20_gram435_right_eq : splitChild? row30328Orientation.signs box30328_20_gram435_run0 0 0 5 7 (-186531036850064) true = box30328_20_gram435_right := by decide +kernel

private def box30328_20_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram435_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram436_run0 : Option (Grid 12) := box30328_20_gram436_run0Rows.map Grid.ofRows
private theorem box30328_20_gram436_run0_eq : (box30328_20_gram435_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram436_run0 := by decide +kernel

private theorem box30328_20_gram436_run : box30328_20_gram435_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram436_run0 :=
  box30328_20_gram436_run0_eq

def box30328_20_gram436 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram436_checked : box30328_20_gram436.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram435_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram436_run (by decide +kernel)

private def box30328_20_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram435_right.bind (run row30328Orientation.signs 29 0x7063605263b86583865386a065a06370a83063b880b6a0b5a372b0526052a6b086a0b3a0b2a032a0a8b7a0b5b0a5ba758073a853875365725370))).map Grid.toRows)
private def box30328_20_gram437_run0 : Option (Grid 12) := box30328_20_gram437_run0Rows.map Grid.ofRows
private theorem box30328_20_gram437_run0_eq : (box30328_20_gram435_right.bind (run row30328Orientation.signs 29 0x7063605263b86583865386a065a06370a83063b880b6a0b5a372b0526052a6b086a0b3a0b2a032a0a8b7a0b5b0a5ba758073a853875365725370)) = box30328_20_gram437_run0 := by decide +kernel

private theorem box30328_20_gram437_run : box30328_20_gram435_right.bind (run row30328Orientation.signs 29 0x7063605263b86583865386a065a06370a83063b880b6a0b5a372b0526052a6b086a0b3a0b2a032a0a8b7a0b5b0a5ba758073a853875365725370) = box30328_20_gram437_run0 :=
  box30328_20_gram437_run0_eq

def box30328_20_gram437 : Tree 12 := .close 29 0x7063605263b86583865386a065a06370a83063b880b6a0b5a372b0526052a6b086a0b3a0b2a032a0a8b7a0b5b0a5ba758073a853875365725370
private theorem box30328_20_gram437_checked : box30328_20_gram437.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram435_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram437_run (by decide +kernel)

def box30328_20_gram435 : Tree 12 := .split 16 0xa37232a0a372b0526052b27132a07120a0b5a6726572a372b052b27172507150 5 7 (-186531036850064) box30328_20_gram436 box30328_20_gram437
private theorem box30328_20_gram435_checked : box30328_20_gram435.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram434_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram435_run box30328_20_gram435_left_eq box30328_20_gram435_right_eq box30328_20_gram436_checked box30328_20_gram437_checked

private def box30328_20_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram434_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram438_run0 : Option (Grid 12) := box30328_20_gram438_run0Rows.map Grid.ofRows
private theorem box30328_20_gram438_run0_eq : (box30328_20_gram434_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram438_run0 := by decide +kernel

private theorem box30328_20_gram438_run : box30328_20_gram434_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram438_run0 :=
  box30328_20_gram438_run0_eq

def box30328_20_gram438 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram438_checked : box30328_20_gram438.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram434_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram438_run (by decide +kernel)

def box30328_20_gram434 : Tree 12 := .split 4 0x6372327072502150 0 7 (138943994674910) box30328_20_gram435 box30328_20_gram438
private theorem box30328_20_gram434_checked : box30328_20_gram434.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram422_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram434_run box30328_20_gram434_left_eq box30328_20_gram434_right_eq box30328_20_gram435_checked box30328_20_gram438_checked

def box30328_20_gram422 : Tree 12 := .split 1 0xba75 0 5 (138943994674910) box30328_20_gram423 box30328_20_gram434
theorem box30328_20_gram422_checked : box30328_20_gram422.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram421_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram422_run box30328_20_gram422_left_eq box30328_20_gram422_right_eq box30328_20_gram423_checked box30328_20_gram434_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
