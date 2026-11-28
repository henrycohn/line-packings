module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram841_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_31_gram842_run0 : Option (Grid 12) := box30328_31_gram842_run0Rows.map Grid.ofRows
private theorem box30328_31_gram842_run0_eq : (box30328_31_gram841_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_31_gram842_run0 := by decide +kernel

private theorem box30328_31_gram842_run : box30328_31_gram841_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_31_gram842_run0 :=
  box30328_31_gram842_run0_eq

private def box30328_31_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram842_run0 0 0 0 7 (142471575078895) false).map Grid.toRows)
private def box30328_31_gram842_left : Option (Grid 12) := box30328_31_gram842_leftRows.map Grid.ofRows
private theorem box30328_31_gram842_left_eq : splitChild? row30328Orientation.signs box30328_31_gram842_run0 0 0 0 7 (142471575078895) false = box30328_31_gram842_left := by decide +kernel

private def box30328_31_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram842_run0 0 0 0 7 (142471575078895) true).map Grid.toRows)
private def box30328_31_gram842_right : Option (Grid 12) := box30328_31_gram842_rightRows.map Grid.ofRows
private theorem box30328_31_gram842_right_eq : splitChild? row30328Orientation.signs box30328_31_gram842_run0 0 0 0 7 (142471575078895) true = box30328_31_gram842_right := by decide +kernel

private def box30328_31_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram842_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_31_gram843_run0 : Option (Grid 12) := box30328_31_gram843_run0Rows.map Grid.ofRows
private theorem box30328_31_gram843_run0_eq : (box30328_31_gram842_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_31_gram843_run0 := by decide +kernel

private theorem box30328_31_gram843_run : box30328_31_gram842_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_31_gram843_run0 :=
  box30328_31_gram843_run0_eq

private def box30328_31_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram843_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram843_left : Option (Grid 12) := box30328_31_gram843_leftRows.map Grid.ofRows
private theorem box30328_31_gram843_left_eq : splitChild? row30328Orientation.signs box30328_31_gram843_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram843_left := by decide +kernel

private def box30328_31_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram843_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram843_right : Option (Grid 12) := box30328_31_gram843_rightRows.map Grid.ofRows
private theorem box30328_31_gram843_right_eq : splitChild? row30328Orientation.signs box30328_31_gram843_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram843_right := by decide +kernel

private def box30328_31_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram843_left.bind (run row30328Orientation.signs 5 0xa8b7b2a7b2a6a1b5ba75))).map Grid.toRows)
private def box30328_31_gram844_run0 : Option (Grid 12) := box30328_31_gram844_run0Rows.map Grid.ofRows
private theorem box30328_31_gram844_run0_eq : (box30328_31_gram843_left.bind (run row30328Orientation.signs 5 0xa8b7b2a7b2a6a1b5ba75)) = box30328_31_gram844_run0 := by decide +kernel

private theorem box30328_31_gram844_run : box30328_31_gram843_left.bind (run row30328Orientation.signs 5 0xa8b7b2a7b2a6a1b5ba75) = box30328_31_gram844_run0 :=
  box30328_31_gram844_run0_eq

private def box30328_31_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram844_run0 0 0 0 5 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram844_left : Option (Grid 12) := box30328_31_gram844_leftRows.map Grid.ofRows
private theorem box30328_31_gram844_left_eq : splitChild? row30328Orientation.signs box30328_31_gram844_run0 0 0 0 5 (131267027983804) false = box30328_31_gram844_left := by decide +kernel

private def box30328_31_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram844_run0 0 0 0 5 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram844_right : Option (Grid 12) := box30328_31_gram844_rightRows.map Grid.ofRows
private theorem box30328_31_gram844_right_eq : splitChild? row30328Orientation.signs box30328_31_gram844_run0 0 0 0 5 (131267027983804) true = box30328_31_gram844_right := by decide +kernel

private def box30328_31_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram844_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_31_gram845_run0 : Option (Grid 12) := box30328_31_gram845_run0Rows.map Grid.ofRows
private theorem box30328_31_gram845_run0_eq : (box30328_31_gram844_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_31_gram845_run0 := by decide +kernel

private theorem box30328_31_gram845_run : box30328_31_gram844_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_31_gram845_run0 :=
  box30328_31_gram845_run0_eq

private def box30328_31_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram845_run0 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram845_left : Option (Grid 12) := box30328_31_gram845_leftRows.map Grid.ofRows
private theorem box30328_31_gram845_left_eq : splitChild? row30328Orientation.signs box30328_31_gram845_run0 0 0 0 7 (131267027983804) false = box30328_31_gram845_left := by decide +kernel

private def box30328_31_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram845_run0 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram845_right : Option (Grid 12) := box30328_31_gram845_rightRows.map Grid.ofRows
private theorem box30328_31_gram845_right_eq : splitChild? row30328Orientation.signs box30328_31_gram845_run0 0 0 0 7 (131267027983804) true = box30328_31_gram845_right := by decide +kernel

private def box30328_31_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram845_left.bind (run row30328Orientation.signs 32 0x53b7b07380738753a37265b0b3a053b7b073b052b3a0b2103210b0736572a3723172a0726072b052b3a072a05310b2103210b073b052b3a0b210b073a3723172a072b052b3a072a0b2103210b073a3723172a072b3a072a032a0b073a372a072b052b271b3a072a032a071a5a372a172a072b052b27172a032703120b3a771a5a372a172a07272a07120))).map Grid.toRows)
private def box30328_31_gram846_run0 : Option (Grid 12) := box30328_31_gram846_run0Rows.map Grid.ofRows
private theorem box30328_31_gram846_run0_eq : (box30328_31_gram845_left.bind (run row30328Orientation.signs 32 0x53b7b07380738753a37265b0b3a053b7b073b052b3a0b2103210b0736572a3723172a0726072b052b3a072a05310b2103210b073b052b3a0b210b073a3723172a072b052b3a072a0b2103210b073a3723172a072b3a072a032a0b073a372a072b052b271b3a072a032a071a5a372a172a072b052b27172a032703120b3a771a5a372a172a07272a07120)) = box30328_31_gram846_run0 := by decide +kernel

private def box30328_31_gram846_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram846_run0.bind (run row30328Orientation.signs 32 0x53b7b07380738753a37265b0b3a053b7b073b052b3a0b2103210b0736572a3723172a0726072b052b3a072a05310b2103210b073b052b3a0b210b073a3723172a072b052b3a072a0b210))).map Grid.toRows)
private def box30328_31_gram846_run32 : Option (Grid 12) := box30328_31_gram846_run32Rows.map Grid.ofRows
private theorem box30328_31_gram846_run32_eq : (box30328_31_gram846_run0.bind (run row30328Orientation.signs 32 0x53b7b07380738753a37265b0b3a053b7b073b052b3a0b2103210b0736572a3723172a0726072b052b3a072a05310b2103210b073b052b3a0b210b073a3723172a072b052b3a072a0b210)) = box30328_31_gram846_run32 := by decide +kernel

private def box30328_31_gram846_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram846_run32.bind (run row30328Orientation.signs 5 0x53b7b07380738753a372))).map Grid.toRows)
private def box30328_31_gram846_run64 : Option (Grid 12) := box30328_31_gram846_run64Rows.map Grid.ofRows
private theorem box30328_31_gram846_run64_eq : (box30328_31_gram846_run32.bind (run row30328Orientation.signs 5 0x53b7b07380738753a372)) = box30328_31_gram846_run64 := by decide +kernel

private theorem box30328_31_gram846_run : box30328_31_gram845_left.bind (run row30328Orientation.signs 69 0x53b7b07380738753a37265b0b3a053b7b073b052b3a0b2103210b0736572a3723172a0726072b052b3a072a05310b2103210b073b052b3a0b210b073a3723172a072b052b3a072a0b2103210b073a3723172a072b3a072a032a0b073a372a072b052b271b3a072a032a071a5a372a172a072b052b27172a032703120b3a771a5a372a172a07272a07120) = box30328_31_gram846_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x53b7b07380738753a37265b0b3a053b7b073b052b3a0b2103210b0736572a3723172a0726072b052b3a072a05310b2103210b073b052b3a0b210b073a3723172a072b052b3a072a0b2103210b073a3723172a072b3a072a032a0b073a372a072b052b271b3a072a032a071a5a372a172a072b052b27172a032703120b3a771a5a372a172a07272a07120 box30328_31_gram846_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x53b7b07380738753a37265b0b3a053b7b073b052b3a0b2103210b0736572a3723172a0726072b052b3a072a05310b2103210b073b052b3a0b210b073a3723172a072b052b3a072a0b210 box30328_31_gram846_run32_eq (box30328_31_gram846_run64_eq))

private def box30328_31_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram846_run64 0 0 5 7 (-160472443225627) false).map Grid.toRows)
private def box30328_31_gram846_left : Option (Grid 12) := box30328_31_gram846_leftRows.map Grid.ofRows
private theorem box30328_31_gram846_left_eq : splitChild? row30328Orientation.signs box30328_31_gram846_run64 0 0 5 7 (-160472443225627) false = box30328_31_gram846_left := by decide +kernel

private def box30328_31_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram846_run64 0 0 5 7 (-160472443225627) true).map Grid.toRows)
private def box30328_31_gram846_right : Option (Grid 12) := box30328_31_gram846_rightRows.map Grid.ofRows
private theorem box30328_31_gram846_right_eq : splitChild? row30328Orientation.signs box30328_31_gram846_run64 0 0 5 7 (-160472443225627) true = box30328_31_gram846_right := by decide +kernel

private def box30328_31_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram846_left.bind (run row30328Orientation.signs 32 0x70636052637063b865876073873286b032a063b8a3b782b6a2b5875386538053a07265b072a0b3706370b2508730531063b853b780b6a2b5b0733172b0526052b3a08650b250b2a771a5ba75807387536572))).map Grid.toRows)
private def box30328_31_gram847_run0 : Option (Grid 12) := box30328_31_gram847_run0Rows.map Grid.ofRows
private theorem box30328_31_gram847_run0_eq : (box30328_31_gram846_left.bind (run row30328Orientation.signs 32 0x70636052637063b865876073873286b032a063b8a3b782b6a2b5875386538053a07265b072a0b3706370b2508730531063b853b780b6a2b5b0733172b0526052b3a08650b250b2a771a5ba75807387536572)) = box30328_31_gram847_run0 := by decide +kernel

private def box30328_31_gram847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram847_run0.bind (run row30328Orientation.signs 9 0x70636052637063b865876073873286b032a0))).map Grid.toRows)
private def box30328_31_gram847_run32 : Option (Grid 12) := box30328_31_gram847_run32Rows.map Grid.ofRows
private theorem box30328_31_gram847_run32_eq : (box30328_31_gram847_run0.bind (run row30328Orientation.signs 9 0x70636052637063b865876073873286b032a0)) = box30328_31_gram847_run32 := by decide +kernel

private theorem box30328_31_gram847_run : box30328_31_gram846_left.bind (run row30328Orientation.signs 41 0x70636052637063b865876073873286b032a063b8a3b782b6a2b5875386538053a07265b072a0b3706370b2508730531063b853b780b6a2b5b0733172b0526052b3a08650b250b2a771a5ba75807387536572) = box30328_31_gram847_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x70636052637063b865876073873286b032a063b8a3b782b6a2b5875386538053a07265b072a0b3706370b2508730531063b853b780b6a2b5b0733172b0526052b3a08650b250b2a771a5ba75807387536572 box30328_31_gram847_run0_eq (box30328_31_gram847_run32_eq)

def box30328_31_gram847 : Tree 12 := .close 41 0x70636052637063b865876073873286b032a063b8a3b782b6a2b5875386538053a07265b072a0b3706370b2508730531063b853b780b6a2b5b0733172b0526052b3a08650b250b2a771a5ba75807387536572
private theorem box30328_31_gram847_checked : box30328_31_gram847.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram846_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram847_run (by decide +kernel)

private def box30328_31_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram846_right.bind (run row30328Orientation.signs 32 0x865353826372763285326532321063b853b782b686538253637265b0b3a072a08650315082305320321063b8a3b753b731b7b3a7a2b5b1a571a5ba75a175b0738073875365b0b3a086505310))).map Grid.toRows)
private def box30328_31_gram848_run0 : Option (Grid 12) := box30328_31_gram848_run0Rows.map Grid.ofRows
private theorem box30328_31_gram848_run0_eq : (box30328_31_gram846_right.bind (run row30328Orientation.signs 32 0x865353826372763285326532321063b853b782b686538253637265b0b3a072a08650315082305320321063b8a3b753b731b7b3a7a2b5b1a571a5ba75a175b0738073875365b0b3a086505310)) = box30328_31_gram848_run0 := by decide +kernel

private def box30328_31_gram848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram848_run0.bind (run row30328Orientation.signs 6 0x865353826372763285326532))).map Grid.toRows)
private def box30328_31_gram848_run32 : Option (Grid 12) := box30328_31_gram848_run32Rows.map Grid.ofRows
private theorem box30328_31_gram848_run32_eq : (box30328_31_gram848_run0.bind (run row30328Orientation.signs 6 0x865353826372763285326532)) = box30328_31_gram848_run32 := by decide +kernel

private theorem box30328_31_gram848_run : box30328_31_gram846_right.bind (run row30328Orientation.signs 38 0x865353826372763285326532321063b853b782b686538253637265b0b3a072a08650315082305320321063b8a3b753b731b7b3a7a2b5b1a571a5ba75a175b0738073875365b0b3a086505310) = box30328_31_gram848_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x865353826372763285326532321063b853b782b686538253637265b0b3a072a08650315082305320321063b8a3b753b731b7b3a7a2b5b1a571a5ba75a175b0738073875365b0b3a086505310 box30328_31_gram848_run0_eq (box30328_31_gram848_run32_eq)

def box30328_31_gram848 : Tree 12 := .close 38 0x865353826372763285326532321063b853b782b686538253637265b0b3a072a08650315082305320321063b8a3b753b731b7b3a7a2b5b1a571a5ba75a175b0738073875365b0b3a086505310
private theorem box30328_31_gram848_checked : box30328_31_gram848.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram846_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram848_run (by decide +kernel)

def box30328_31_gram846 : Tree 12 := .split 69 0x53b7b07380738753a37265b0b3a053b7b073b052b3a0b2103210b0736572a3723172a0726072b052b3a072a05310b2103210b073b052b3a0b210b073a3723172a072b052b3a072a0b2103210b073a3723172a072b3a072a032a0b073a372a072b052b271b3a072a032a071a5a372a172a072b052b27172a032703120b3a771a5a372a172a07272a07120 5 7 (-160472443225627) box30328_31_gram847 box30328_31_gram848
private theorem box30328_31_gram846_checked : box30328_31_gram846.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram845_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram846_run box30328_31_gram846_left_eq box30328_31_gram846_right_eq box30328_31_gram847_checked box30328_31_gram848_checked

private def box30328_31_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram845_right.bind (run row30328Orientation.signs 32 0x7063605263b86583865365b063705320321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b052605272a0a1207120b210b2a7b0a5a07380736572327072507230))).map Grid.toRows)
private def box30328_31_gram849_run0 : Option (Grid 12) := box30328_31_gram849_run0Rows.map Grid.ofRows
private theorem box30328_31_gram849_run0_eq : (box30328_31_gram845_right.bind (run row30328Orientation.signs 32 0x7063605263b86583865365b063705320321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b052605272a0a1207120b210b2a7b0a5a07380736572327072507230)) = box30328_31_gram849_run0 := by decide +kernel

private def box30328_31_gram849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram849_run0.bind (run row30328Orientation.signs 5 0x7063605263b865838653))).map Grid.toRows)
private def box30328_31_gram849_run32 : Option (Grid 12) := box30328_31_gram849_run32Rows.map Grid.ofRows
private theorem box30328_31_gram849_run32_eq : (box30328_31_gram849_run0.bind (run row30328Orientation.signs 5 0x7063605263b865838653)) = box30328_31_gram849_run32 := by decide +kernel

private theorem box30328_31_gram849_run : box30328_31_gram845_right.bind (run row30328Orientation.signs 37 0x7063605263b86583865365b063705320321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b052605272a0a1207120b210b2a7b0a5a07380736572327072507230) = box30328_31_gram849_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x7063605263b86583865365b063705320321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b052605272a0a1207120b210b2a7b0a5a07380736572327072507230 box30328_31_gram849_run0_eq (box30328_31_gram849_run32_eq)

def box30328_31_gram849 : Tree 12 := .close 37 0x7063605263b86583865365b063705320321063b853b7b07331726052b3a072a032a0865071a56572a372a172a072b052605272a0a1207120b210b2a7b0a5a07380736572327072507230
private theorem box30328_31_gram849_checked : box30328_31_gram849.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram845_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram849_run (by decide +kernel)

def box30328_31_gram845 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (131267027983804) box30328_31_gram846 box30328_31_gram849
private theorem box30328_31_gram845_checked : box30328_31_gram845.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram844_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram845_run box30328_31_gram845_left_eq box30328_31_gram845_right_eq box30328_31_gram846_checked box30328_31_gram849_checked

private def box30328_31_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram844_right.bind (run row30328Orientation.signs 5 0xb052b210b0a5b0522150))).map Grid.toRows)
private def box30328_31_gram850_run0 : Option (Grid 12) := box30328_31_gram850_run0Rows.map Grid.ofRows
private theorem box30328_31_gram850_run0_eq : (box30328_31_gram844_right.bind (run row30328Orientation.signs 5 0xb052b210b0a5b0522150)) = box30328_31_gram850_run0 := by decide +kernel

private theorem box30328_31_gram850_run : box30328_31_gram844_right.bind (run row30328Orientation.signs 5 0xb052b210b0a5b0522150) = box30328_31_gram850_run0 :=
  box30328_31_gram850_run0_eq

private def box30328_31_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram850_run0 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram850_left : Option (Grid 12) := box30328_31_gram850_leftRows.map Grid.ofRows
private theorem box30328_31_gram850_left_eq : splitChild? row30328Orientation.signs box30328_31_gram850_run0 0 0 0 7 (131267027983804) false = box30328_31_gram850_left := by decide +kernel

private def box30328_31_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram850_run0 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram850_right : Option (Grid 12) := box30328_31_gram850_rightRows.map Grid.ofRows
private theorem box30328_31_gram850_right_eq : splitChild? row30328Orientation.signs box30328_31_gram850_run0 0 0 0 7 (131267027983804) true = box30328_31_gram850_right := by decide +kernel

private def box30328_31_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram850_left.bind (run row30328Orientation.signs 32 0x53b771a5b073a372a172b0526052b3a0b2a032a06572a372a072b052b2a072a032a06370a372a072b0526052b2a072a032a06572a372a072b052b2a072a0a07272a0a07253703270725071203120))).map Grid.toRows)
private def box30328_31_gram851_run0 : Option (Grid 12) := box30328_31_gram851_run0Rows.map Grid.ofRows
private theorem box30328_31_gram851_run0_eq : (box30328_31_gram850_left.bind (run row30328Orientation.signs 32 0x53b771a5b073a372a172b0526052b3a0b2a032a06572a372a072b052b2a072a032a06370a372a072b0526052b2a072a032a06572a372a072b052b2a072a0a07272a0a07253703270725071203120)) = box30328_31_gram851_run0 := by decide +kernel

private def box30328_31_gram851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram851_run0.bind (run row30328Orientation.signs 7 0x53b771a5b073a372a172b0526052))).map Grid.toRows)
private def box30328_31_gram851_run32 : Option (Grid 12) := box30328_31_gram851_run32Rows.map Grid.ofRows
private theorem box30328_31_gram851_run32_eq : (box30328_31_gram851_run0.bind (run row30328Orientation.signs 7 0x53b771a5b073a372a172b0526052)) = box30328_31_gram851_run32 := by decide +kernel

private theorem box30328_31_gram851_run : box30328_31_gram850_left.bind (run row30328Orientation.signs 39 0x53b771a5b073a372a172b0526052b3a0b2a032a06572a372a072b052b2a072a032a06370a372a072b0526052b2a072a032a06572a372a072b052b2a072a0a07272a0a07253703270725071203120) = box30328_31_gram851_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x53b771a5b073a372a172b0526052b3a0b2a032a06572a372a072b052b2a072a032a06370a372a072b0526052b2a072a032a06572a372a072b052b2a072a0a07272a0a07253703270725071203120 box30328_31_gram851_run0_eq (box30328_31_gram851_run32_eq)

private def box30328_31_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram851_run32 0 0 5 7 (-160472443225627) false).map Grid.toRows)
private def box30328_31_gram851_left : Option (Grid 12) := box30328_31_gram851_leftRows.map Grid.ofRows
private theorem box30328_31_gram851_left_eq : splitChild? row30328Orientation.signs box30328_31_gram851_run32 0 0 5 7 (-160472443225627) false = box30328_31_gram851_left := by decide +kernel

private def box30328_31_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram851_run32 0 0 5 7 (-160472443225627) true).map Grid.toRows)
private def box30328_31_gram851_right : Option (Grid 12) := box30328_31_gram851_rightRows.map Grid.ofRows
private theorem box30328_31_gram851_right_eq : splitChild? row30328Orientation.signs box30328_31_gram851_run32 0 0 5 7 (-160472443225627) true = box30328_31_gram851_right := by decide +kernel

private def box30328_31_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram851_left.bind (run row30328Orientation.signs 32 0x763063b86073605286b08670873063b880b6658380738753b05286a0b2a0b3706370531063b8a8b753b7a0b58073a85387533172b052605286a0b3a0b2a032a0a8b753b7b2a771a5b0a5ba758073a8538753a6726572a372a172a072b052b3a0b2a053707250))).map Grid.toRows)
private def box30328_31_gram852_run0 : Option (Grid 12) := box30328_31_gram852_run0Rows.map Grid.ofRows
private theorem box30328_31_gram852_run0_eq : (box30328_31_gram851_left.bind (run row30328Orientation.signs 32 0x763063b86073605286b08670873063b880b6658380738753b05286a0b2a0b3706370531063b8a8b753b7a0b58073a85387533172b052605286a0b3a0b2a032a0a8b753b7b2a771a5b0a5ba758073a8538753a6726572a372a172a072b052b3a0b2a053707250)) = box30328_31_gram852_run0 := by decide +kernel

private def box30328_31_gram852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram852_run0.bind (run row30328Orientation.signs 19 0x763063b86073605286b08670873063b880b6658380738753b05286a0b2a0b3706370531063b8))).map Grid.toRows)
private def box30328_31_gram852_run32 : Option (Grid 12) := box30328_31_gram852_run32Rows.map Grid.ofRows
private theorem box30328_31_gram852_run32_eq : (box30328_31_gram852_run0.bind (run row30328Orientation.signs 19 0x763063b86073605286b08670873063b880b6658380738753b05286a0b2a0b3706370531063b8)) = box30328_31_gram852_run32 := by decide +kernel

private theorem box30328_31_gram852_run : box30328_31_gram851_left.bind (run row30328Orientation.signs 51 0x763063b86073605286b08670873063b880b6658380738753b05286a0b2a0b3706370531063b8a8b753b7a0b58073a85387533172b052605286a0b3a0b2a032a0a8b753b7b2a771a5b0a5ba758073a8538753a6726572a372a172a072b052b3a0b2a053707250) = box30328_31_gram852_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x763063b86073605286b08670873063b880b6658380738753b05286a0b2a0b3706370531063b8a8b753b7a0b58073a85387533172b052605286a0b3a0b2a032a0a8b753b7b2a771a5b0a5ba758073a8538753a6726572a372a172a072b052b3a0b2a053707250 box30328_31_gram852_run0_eq (box30328_31_gram852_run32_eq)

def box30328_31_gram852 : Tree 12 := .close 51 0x763063b86073605286b08670873063b880b6658380738753b05286a0b2a0b3706370531063b8a8b753b7a0b58073a85387533172b052605286a0b3a0b2a032a0a8b753b7b2a771a5b0a5ba758073a8538753a6726572a372a172a072b052b3a0b2a053707250
private theorem box30328_31_gram852_checked : box30328_31_gram852.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram851_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram852_run (by decide +kernel)

private def box30328_31_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram851_right.bind (run row30328Orientation.signs 32 0x7063605263b8658386b086a0531063b853b780b6b0738073a8538753a67265723172a072b052a8b086a0b3a0b2a072a05310a8b7a3b753b7a2b5b0738073a85387533172b052b3a0b2a0a3b753b7b3a7b2a771a5b0a5ba75b052b3a0b2a0))).map Grid.toRows)
private def box30328_31_gram853_run0 : Option (Grid 12) := box30328_31_gram853_run0Rows.map Grid.ofRows
private theorem box30328_31_gram853_run0_eq : (box30328_31_gram851_right.bind (run row30328Orientation.signs 32 0x7063605263b8658386b086a0531063b853b780b6b0738073a8538753a67265723172a072b052a8b086a0b3a0b2a072a05310a8b7a3b753b7a2b5b0738073a85387533172b052b3a0b2a0a3b753b7b3a7b2a771a5b0a5ba75b052b3a0b2a0)) = box30328_31_gram853_run0 := by decide +kernel

private def box30328_31_gram853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram853_run0.bind (run row30328Orientation.signs 15 0x7063605263b8658386b086a0531063b853b780b6b0738073a8538753a672))).map Grid.toRows)
private def box30328_31_gram853_run32 : Option (Grid 12) := box30328_31_gram853_run32Rows.map Grid.ofRows
private theorem box30328_31_gram853_run32_eq : (box30328_31_gram853_run0.bind (run row30328Orientation.signs 15 0x7063605263b8658386b086a0531063b853b780b6b0738073a8538753a672)) = box30328_31_gram853_run32 := by decide +kernel

private theorem box30328_31_gram853_run : box30328_31_gram851_right.bind (run row30328Orientation.signs 47 0x7063605263b8658386b086a0531063b853b780b6b0738073a8538753a67265723172a072b052a8b086a0b3a0b2a072a05310a8b7a3b753b7a2b5b0738073a85387533172b052b3a0b2a0a3b753b7b3a7b2a771a5b0a5ba75b052b3a0b2a0) = box30328_31_gram853_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x7063605263b8658386b086a0531063b853b780b6b0738073a8538753a67265723172a072b052a8b086a0b3a0b2a072a05310a8b7a3b753b7a2b5b0738073a85387533172b052b3a0b2a0a3b753b7b3a7b2a771a5b0a5ba75b052b3a0b2a0 box30328_31_gram853_run0_eq (box30328_31_gram853_run32_eq)

def box30328_31_gram853 : Tree 12 := .close 47 0x7063605263b8658386b086a0531063b853b780b6b0738073a8538753a67265723172a072b052a8b086a0b3a0b2a072a05310a8b7a3b753b7a2b5b0738073a85387533172b052b3a0b2a0a3b753b7b3a7b2a771a5b0a5ba75b052b3a0b2a0
private theorem box30328_31_gram853_checked : box30328_31_gram853.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram851_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram853_run (by decide +kernel)

def box30328_31_gram851 : Tree 12 := .split 39 0x53b771a5b073a372a172b0526052b3a0b2a032a06572a372a072b052b2a072a032a06370a372a072b0526052b2a072a032a06572a372a072b052b2a072a0a07272a0a07253703270725071203120 5 7 (-160472443225627) box30328_31_gram852 box30328_31_gram853
private theorem box30328_31_gram851_checked : box30328_31_gram851.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram850_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram851_run box30328_31_gram851_left_eq box30328_31_gram851_right_eq box30328_31_gram852_checked box30328_31_gram853_checked

private def box30328_31_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram850_right.bind (run row30328Orientation.signs 32 0x6073605263b8658386a0b3706370a850a830531053b780b68073a3723172a072b052605287b086a0b3a0b2a072a032a07120b2a7b0a5a0738073a853a6726572a372a072607253703270725072303120))).map Grid.toRows)
private def box30328_31_gram854_run0 : Option (Grid 12) := box30328_31_gram854_run0Rows.map Grid.ofRows
private theorem box30328_31_gram854_run0_eq : (box30328_31_gram850_right.bind (run row30328Orientation.signs 32 0x6073605263b8658386a0b3706370a850a830531053b780b68073a3723172a072b052605287b086a0b3a0b2a072a032a07120b2a7b0a5a0738073a853a6726572a372a072607253703270725072303120)) = box30328_31_gram854_run0 := by decide +kernel

private def box30328_31_gram854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram854_run0.bind (run row30328Orientation.signs 8 0x6073605263b8658386a0b3706370a850))).map Grid.toRows)
private def box30328_31_gram854_run32 : Option (Grid 12) := box30328_31_gram854_run32Rows.map Grid.ofRows
private theorem box30328_31_gram854_run32_eq : (box30328_31_gram854_run0.bind (run row30328Orientation.signs 8 0x6073605263b8658386a0b3706370a850)) = box30328_31_gram854_run32 := by decide +kernel

private theorem box30328_31_gram854_run : box30328_31_gram850_right.bind (run row30328Orientation.signs 40 0x6073605263b8658386a0b3706370a850a830531053b780b68073a3723172a072b052605287b086a0b3a0b2a072a032a07120b2a7b0a5a0738073a853a6726572a372a072607253703270725072303120) = box30328_31_gram854_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x6073605263b8658386a0b3706370a850a830531053b780b68073a3723172a072b052605287b086a0b3a0b2a072a032a07120b2a7b0a5a0738073a853a6726572a372a072607253703270725072303120 box30328_31_gram854_run0_eq (box30328_31_gram854_run32_eq)

def box30328_31_gram854 : Tree 12 := .close 40 0x6073605263b8658386a0b3706370a850a830531053b780b68073a3723172a072b052605287b086a0b3a0b2a072a032a07120b2a7b0a5a0738073a853a6726572a372a072607253703270725072303120
private theorem box30328_31_gram854_checked : box30328_31_gram854.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram850_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram854_run (by decide +kernel)

def box30328_31_gram850 : Tree 12 := .split 5 0xb052b210b0a5b0522150 0 7 (131267027983804) box30328_31_gram851 box30328_31_gram854
private theorem box30328_31_gram850_checked : box30328_31_gram850.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram844_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram850_run box30328_31_gram850_left_eq box30328_31_gram850_right_eq box30328_31_gram851_checked box30328_31_gram854_checked

def box30328_31_gram844 : Tree 12 := .split 5 0xa8b7b2a7b2a6a1b5ba75 0 5 (131267027983804) box30328_31_gram845 box30328_31_gram850
private theorem box30328_31_gram844_checked : box30328_31_gram844.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram843_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram844_run box30328_31_gram844_left_eq box30328_31_gram844_right_eq box30328_31_gram845_checked box30328_31_gram850_checked

private def box30328_31_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram843_right.bind (run row30328Orientation.signs 6 0xa8b765a7b3a7b2a687b5ba75))).map Grid.toRows)
private def box30328_31_gram855_run0 : Option (Grid 12) := box30328_31_gram855_run0Rows.map Grid.ofRows
private theorem box30328_31_gram855_run0_eq : (box30328_31_gram843_right.bind (run row30328Orientation.signs 6 0xa8b765a7b3a7b2a687b5ba75)) = box30328_31_gram855_run0 := by decide +kernel

private theorem box30328_31_gram855_run : box30328_31_gram843_right.bind (run row30328Orientation.signs 6 0xa8b765a7b3a7b2a687b5ba75) = box30328_31_gram855_run0 :=
  box30328_31_gram855_run0_eq

private def box30328_31_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram855_run0 0 0 0 5 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram855_left : Option (Grid 12) := box30328_31_gram855_leftRows.map Grid.ofRows
private theorem box30328_31_gram855_left_eq : splitChild? row30328Orientation.signs box30328_31_gram855_run0 0 0 0 5 (131267027983804) false = box30328_31_gram855_left := by decide +kernel

private def box30328_31_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram855_run0 0 0 0 5 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram855_right : Option (Grid 12) := box30328_31_gram855_rightRows.map Grid.ofRows
private theorem box30328_31_gram855_right_eq : splitChild? row30328Orientation.signs box30328_31_gram855_run0 0 0 0 5 (131267027983804) true = box30328_31_gram855_right := by decide +kernel

private def box30328_31_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram855_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_31_gram856_run0 : Option (Grid 12) := box30328_31_gram856_run0Rows.map Grid.ofRows
private theorem box30328_31_gram856_run0_eq : (box30328_31_gram855_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_31_gram856_run0 := by decide +kernel

private theorem box30328_31_gram856_run : box30328_31_gram855_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_31_gram856_run0 :=
  box30328_31_gram856_run0_eq

private def box30328_31_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram856_run0 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram856_left : Option (Grid 12) := box30328_31_gram856_leftRows.map Grid.ofRows
private theorem box30328_31_gram856_left_eq : splitChild? row30328Orientation.signs box30328_31_gram856_run0 0 0 0 7 (131267027983804) false = box30328_31_gram856_left := by decide +kernel

private def box30328_31_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram856_run0 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram856_right : Option (Grid 12) := box30328_31_gram856_rightRows.map Grid.ofRows
private theorem box30328_31_gram856_right_eq : splitChild? row30328Orientation.signs box30328_31_gram856_run0 0 0 0 7 (131267027983804) true = box30328_31_gram856_right := by decide +kernel

private def box30328_31_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram856_left.bind (run row30328Orientation.signs 32 0x827687538653825353705310321063b853b7b3a586756572a3726370317082305320321031b753a7b3a072a0a2b5b1a571a5a175a372a0726072b05272a032703120b210a1b7b0a7a07272a07120))).map Grid.toRows)
private def box30328_31_gram857_run0 : Option (Grid 12) := box30328_31_gram857_run0Rows.map Grid.ofRows
private theorem box30328_31_gram857_run0_eq : (box30328_31_gram856_left.bind (run row30328Orientation.signs 32 0x827687538653825353705310321063b853b7b3a586756572a3726370317082305320321031b753a7b3a072a0a2b5b1a571a5a175a372a0726072b05272a032703120b210a1b7b0a7a07272a07120)) = box30328_31_gram857_run0 := by decide +kernel

private def box30328_31_gram857_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram857_run0.bind (run row30328Orientation.signs 7 0x8276875386538253537053103210))).map Grid.toRows)
private def box30328_31_gram857_run32 : Option (Grid 12) := box30328_31_gram857_run32Rows.map Grid.ofRows
private theorem box30328_31_gram857_run32_eq : (box30328_31_gram857_run0.bind (run row30328Orientation.signs 7 0x8276875386538253537053103210)) = box30328_31_gram857_run32 := by decide +kernel

private theorem box30328_31_gram857_run : box30328_31_gram856_left.bind (run row30328Orientation.signs 39 0x827687538653825353705310321063b853b7b3a586756572a3726370317082305320321031b753a7b3a072a0a2b5b1a571a5a175a372a0726072b05272a032703120b210a1b7b0a7a07272a07120) = box30328_31_gram857_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x827687538653825353705310321063b853b7b3a586756572a3726370317082305320321031b753a7b3a072a0a2b5b1a571a5a175a372a0726072b05272a032703120b210a1b7b0a7a07272a07120 box30328_31_gram857_run0_eq (box30328_31_gram857_run32_eq)

def box30328_31_gram857 : Tree 12 := .close 39 0x827687538653825353705310321063b853b7b3a586756572a3726370317082305320321031b753a7b3a072a0a2b5b1a571a5a175a372a0726072b05272a032703120b210a1b7b0a7a07272a07120
private theorem box30328_31_gram857_checked : box30328_31_gram857.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram856_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram857_run (by decide +kernel)

private def box30328_31_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram856_right.bind (run row30328Orientation.signs 32 0x65838563865363727632653272a05320321063b853b7a2b5b3a5317086505320b210321031b7b3a5b1a571a5a1756572a372a172a072607272a032705320a1207120312053a7b2a7b0a772a6a0738073a672a372a07232707230))).map Grid.toRows)
private def box30328_31_gram858_run0 : Option (Grid 12) := box30328_31_gram858_run0Rows.map Grid.ofRows
private theorem box30328_31_gram858_run0_eq : (box30328_31_gram856_right.bind (run row30328Orientation.signs 32 0x65838563865363727632653272a05320321063b853b7a2b5b3a5317086505320b210321031b7b3a5b1a571a5a1756572a372a172a072607272a032705320a1207120312053a7b2a7b0a772a6a0738073a672a372a07232707230)) = box30328_31_gram858_run0 := by decide +kernel

private def box30328_31_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram858_run0.bind (run row30328Orientation.signs 13 0x65838563865363727632653272a05320321063b853b7a2b5b3a5))).map Grid.toRows)
private def box30328_31_gram858_run32 : Option (Grid 12) := box30328_31_gram858_run32Rows.map Grid.ofRows
private theorem box30328_31_gram858_run32_eq : (box30328_31_gram858_run0.bind (run row30328Orientation.signs 13 0x65838563865363727632653272a05320321063b853b7a2b5b3a5)) = box30328_31_gram858_run32 := by decide +kernel

private theorem box30328_31_gram858_run : box30328_31_gram856_right.bind (run row30328Orientation.signs 45 0x65838563865363727632653272a05320321063b853b7a2b5b3a5317086505320b210321031b7b3a5b1a571a5a1756572a372a172a072607272a032705320a1207120312053a7b2a7b0a772a6a0738073a672a372a07232707230) = box30328_31_gram858_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x65838563865363727632653272a05320321063b853b7a2b5b3a5317086505320b210321031b7b3a5b1a571a5a1756572a372a172a072607272a032705320a1207120312053a7b2a7b0a772a6a0738073a672a372a07232707230 box30328_31_gram858_run0_eq (box30328_31_gram858_run32_eq)

def box30328_31_gram858 : Tree 12 := .close 45 0x65838563865363727632653272a05320321063b853b7a2b5b3a5317086505320b210321031b7b3a5b1a571a5a1756572a372a172a072607272a032705320a1207120312053a7b2a7b0a772a6a0738073a672a372a07232707230
private theorem box30328_31_gram858_checked : box30328_31_gram858.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram856_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram858_run (by decide +kernel)

def box30328_31_gram856 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (131267027983804) box30328_31_gram857 box30328_31_gram858
private theorem box30328_31_gram856_checked : box30328_31_gram856.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram855_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram856_run box30328_31_gram856_left_eq box30328_31_gram856_right_eq box30328_31_gram857_checked box30328_31_gram858_checked

private def box30328_31_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram855_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_31_gram859_run0 : Option (Grid 12) := box30328_31_gram859_run0Rows.map Grid.ofRows
private theorem box30328_31_gram859_run0_eq : (box30328_31_gram855_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_31_gram859_run0 := by decide +kernel

private theorem box30328_31_gram859_run : box30328_31_gram855_right.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_31_gram859_run0 :=
  box30328_31_gram859_run0_eq

private def box30328_31_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram859_run0 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram859_left : Option (Grid 12) := box30328_31_gram859_leftRows.map Grid.ofRows
private theorem box30328_31_gram859_left_eq : splitChild? row30328Orientation.signs box30328_31_gram859_run0 0 0 0 7 (131267027983804) false = box30328_31_gram859_left := by decide +kernel

private def box30328_31_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram859_run0 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram859_right : Option (Grid 12) := box30328_31_gram859_rightRows.map Grid.ofRows
private theorem box30328_31_gram859_right_eq : splitChild? row30328Orientation.signs box30328_31_gram859_run0 0 0 0 7 (131267027983804) true = box30328_31_gram859_right := by decide +kernel

private def box30328_31_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram859_left.bind (run row30328Orientation.signs 32 0x76535362653263b8b3a565838653637286a05310321063b8a8b753b78073a853875386a0b3a03170a8b753b78073a8538753a672a3723172a0726072b3a072a032a053b7a2b5b275a372a072b3a072a032a05310a2b5a3723172a072b05272a0b210b1a571a5a175b073b3a032a071a5a372a172a072b05272a032703120b0a7b2a671a5a672a172a07272a07120))).map Grid.toRows)
private def box30328_31_gram860_run0 : Option (Grid 12) := box30328_31_gram860_run0Rows.map Grid.ofRows
private theorem box30328_31_gram860_run0_eq : (box30328_31_gram859_left.bind (run row30328Orientation.signs 32 0x76535362653263b8b3a565838653637286a05310321063b8a8b753b78073a853875386a0b3a03170a8b753b78073a8538753a672a3723172a0726072b3a072a032a053b7a2b5b275a372a072b3a072a032a05310a2b5a3723172a072b05272a0b210b1a571a5a175b073b3a032a071a5a372a172a072b05272a032703120b0a7b2a671a5a672a172a07272a07120)) = box30328_31_gram860_run0 := by decide +kernel

private def box30328_31_gram860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram860_run0.bind (run row30328Orientation.signs 32 0x76535362653263b8b3a565838653637286a05310321063b8a8b753b78073a853875386a0b3a03170a8b753b78073a8538753a672a3723172a0726072b3a072a032a053b7a2b5b275a372a072b3a0))).map Grid.toRows)
private def box30328_31_gram860_run32 : Option (Grid 12) := box30328_31_gram860_run32Rows.map Grid.ofRows
private theorem box30328_31_gram860_run32_eq : (box30328_31_gram860_run0.bind (run row30328Orientation.signs 32 0x76535362653263b8b3a565838653637286a05310321063b8a8b753b78073a853875386a0b3a03170a8b753b78073a8538753a672a3723172a0726072b3a072a032a053b7a2b5b275a372a072b3a0)) = box30328_31_gram860_run32 := by decide +kernel

private def box30328_31_gram860_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram860_run32.bind (run row30328Orientation.signs 7 0x76535362653263b8b3a565838653))).map Grid.toRows)
private def box30328_31_gram860_run64 : Option (Grid 12) := box30328_31_gram860_run64Rows.map Grid.ofRows
private theorem box30328_31_gram860_run64_eq : (box30328_31_gram860_run32.bind (run row30328Orientation.signs 7 0x76535362653263b8b3a565838653)) = box30328_31_gram860_run64 := by decide +kernel

private theorem box30328_31_gram860_run : box30328_31_gram859_left.bind (run row30328Orientation.signs 71 0x76535362653263b8b3a565838653637286a05310321063b8a8b753b78073a853875386a0b3a03170a8b753b78073a8538753a672a3723172a0726072b3a072a032a053b7a2b5b275a372a072b3a072a032a05310a2b5a3723172a072b05272a0b210b1a571a5a175b073b3a032a071a5a372a172a072b05272a032703120b0a7b2a671a5a672a172a07272a07120) = box30328_31_gram860_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x76535362653263b8b3a565838653637286a05310321063b8a8b753b78073a853875386a0b3a03170a8b753b78073a8538753a672a3723172a0726072b3a072a032a053b7a2b5b275a372a072b3a072a032a05310a2b5a3723172a072b05272a0b210b1a571a5a175b073b3a032a071a5a372a172a072b05272a032703120b0a7b2a671a5a672a172a07272a07120 box30328_31_gram860_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x76535362653263b8b3a565838653637286a05310321063b8a8b753b78073a853875386a0b3a03170a8b753b78073a8538753a672a3723172a0726072b3a072a032a053b7a2b5b275a372a072b3a0 box30328_31_gram860_run32_eq (box30328_31_gram860_run64_eq))

def box30328_31_gram860 : Tree 12 := .close 71 0x76535362653263b8b3a565838653637286a05310321063b8a8b753b78073a853875386a0b3a03170a8b753b78073a8538753a672a3723172a0726072b3a072a032a053b7a2b5b275a372a072b3a072a032a05310a2b5a3723172a072b05272a0b210b1a571a5a175b073b3a032a071a5a372a172a072b05272a032703120b0a7b2a671a5a672a172a07272a07120
private theorem box30328_31_gram860_checked : box30328_31_gram860.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram859_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram860_run (by decide +kernel)

private def box30328_31_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram859_right.bind (run row30328Orientation.signs 32 0x7632321063b8b3a5865386a063703170531063b8a3b753b73172605286a0b3a072a071a5a6726572a372a172a072b0526052a8b072a0a12071203120b2a7b0a5a07380736572a07232707230))).map Grid.toRows)
private def box30328_31_gram861_run0 : Option (Grid 12) := box30328_31_gram861_run0Rows.map Grid.ofRows
private theorem box30328_31_gram861_run0_eq : (box30328_31_gram859_right.bind (run row30328Orientation.signs 32 0x7632321063b8b3a5865386a063703170531063b8a3b753b73172605286a0b3a072a071a5a6726572a372a172a072b0526052a8b072a0a12071203120b2a7b0a5a07380736572a07232707230)) = box30328_31_gram861_run0 := by decide +kernel

private def box30328_31_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram861_run0.bind (run row30328Orientation.signs 6 0x7632321063b8b3a5865386a0))).map Grid.toRows)
private def box30328_31_gram861_run32 : Option (Grid 12) := box30328_31_gram861_run32Rows.map Grid.ofRows
private theorem box30328_31_gram861_run32_eq : (box30328_31_gram861_run0.bind (run row30328Orientation.signs 6 0x7632321063b8b3a5865386a0)) = box30328_31_gram861_run32 := by decide +kernel

private theorem box30328_31_gram861_run : box30328_31_gram859_right.bind (run row30328Orientation.signs 38 0x7632321063b8b3a5865386a063703170531063b8a3b753b73172605286a0b3a072a071a5a6726572a372a172a072b0526052a8b072a0a12071203120b2a7b0a5a07380736572a07232707230) = box30328_31_gram861_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x7632321063b8b3a5865386a063703170531063b8a3b753b73172605286a0b3a072a071a5a6726572a372a172a072b0526052a8b072a0a12071203120b2a7b0a5a07380736572a07232707230 box30328_31_gram861_run0_eq (box30328_31_gram861_run32_eq)

def box30328_31_gram861 : Tree 12 := .close 38 0x7632321063b8b3a5865386a063703170531063b8a3b753b73172605286a0b3a072a071a5a6726572a372a172a072b0526052a8b072a0a12071203120b2a7b0a5a07380736572a07232707230
private theorem box30328_31_gram861_checked : box30328_31_gram861.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram859_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram861_run (by decide +kernel)

def box30328_31_gram859 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (131267027983804) box30328_31_gram860 box30328_31_gram861
private theorem box30328_31_gram859_checked : box30328_31_gram859.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram855_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram859_run box30328_31_gram859_left_eq box30328_31_gram859_right_eq box30328_31_gram860_checked box30328_31_gram861_checked

def box30328_31_gram855 : Tree 12 := .split 6 0xa8b765a7b3a7b2a687b5ba75 0 5 (131267027983804) box30328_31_gram856 box30328_31_gram859
private theorem box30328_31_gram855_checked : box30328_31_gram855.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram843_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram855_run box30328_31_gram855_left_eq box30328_31_gram855_right_eq box30328_31_gram856_checked box30328_31_gram859_checked

def box30328_31_gram843 : Tree 12 := .split 2 0x63723270 5 7 (-150627160340864) box30328_31_gram844 box30328_31_gram855
private theorem box30328_31_gram843_checked : box30328_31_gram843.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram842_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram843_run box30328_31_gram843_left_eq box30328_31_gram843_right_eq box30328_31_gram844_checked box30328_31_gram855_checked

private def box30328_31_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram842_right.bind (run row30328Orientation.signs 13 0xa672a372a0726052327072a660a2a0738073a672657263727230))).map Grid.toRows)
private def box30328_31_gram862_run0 : Option (Grid 12) := box30328_31_gram862_run0Rows.map Grid.ofRows
private theorem box30328_31_gram862_run0_eq : (box30328_31_gram842_right.bind (run row30328Orientation.signs 13 0xa672a372a0726052327072a660a2a0738073a672657263727230)) = box30328_31_gram862_run0 := by decide +kernel

private theorem box30328_31_gram862_run : box30328_31_gram842_right.bind (run row30328Orientation.signs 13 0xa672a372a0726052327072a660a2a0738073a672657263727230) = box30328_31_gram862_run0 :=
  box30328_31_gram862_run0_eq

private def box30328_31_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram862_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram862_left : Option (Grid 12) := box30328_31_gram862_leftRows.map Grid.ofRows
private theorem box30328_31_gram862_left_eq : splitChild? row30328Orientation.signs box30328_31_gram862_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram862_left := by decide +kernel

private def box30328_31_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram862_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram862_right : Option (Grid 12) := box30328_31_gram862_rightRows.map Grid.ofRows
private theorem box30328_31_gram862_right_eq : splitChild? row30328Orientation.signs box30328_31_gram862_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram862_right := by decide +kernel

private def box30328_31_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram862_left.bind (run row30328Orientation.signs 22 0xb0868073b05287b086b086a0b2a0a85080b6a0b58073b052605287b08650b210a8b7b2a7b0a7b0a5ba756572))).map Grid.toRows)
private def box30328_31_gram863_run0 : Option (Grid 12) := box30328_31_gram863_run0Rows.map Grid.ofRows
private theorem box30328_31_gram863_run0_eq : (box30328_31_gram862_left.bind (run row30328Orientation.signs 22 0xb0868073b05287b086b086a0b2a0a85080b6a0b58073b052605287b08650b210a8b7b2a7b0a7b0a5ba756572)) = box30328_31_gram863_run0 := by decide +kernel

private theorem box30328_31_gram863_run : box30328_31_gram862_left.bind (run row30328Orientation.signs 22 0xb0868073b05287b086b086a0b2a0a85080b6a0b58073b052605287b08650b210a8b7b2a7b0a7b0a5ba756572) = box30328_31_gram863_run0 :=
  box30328_31_gram863_run0_eq

def box30328_31_gram863 : Tree 12 := .close 22 0xb0868073b05287b086b086a0b2a0a85080b6a0b58073b052605287b08650b210a8b7b2a7b0a7b0a5ba756572
private theorem box30328_31_gram863_checked : box30328_31_gram863.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram862_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram863_run (by decide +kernel)

private def box30328_31_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram862_right.bind (run row30328Orientation.signs 32 0x652065876073876387b063a08730763063b8a3b780b6b073607386a0b3a063a0a83063b880b6a0b58073b3a2b052a8b0865065a7b3a7b2a7b0a7b2a687b5b0a5ba75))).map Grid.toRows)
private def box30328_31_gram864_run0 : Option (Grid 12) := box30328_31_gram864_run0Rows.map Grid.ofRows
private theorem box30328_31_gram864_run0_eq : (box30328_31_gram862_right.bind (run row30328Orientation.signs 32 0x652065876073876387b063a08730763063b8a3b780b6b073607386a0b3a063a0a83063b880b6a0b58073b3a2b052a8b0865065a7b3a7b2a7b0a7b2a687b5b0a5ba75)) = box30328_31_gram864_run0 := by decide +kernel

private def box30328_31_gram864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram864_run0.bind (run row30328Orientation.signs 1 0x6520))).map Grid.toRows)
private def box30328_31_gram864_run32 : Option (Grid 12) := box30328_31_gram864_run32Rows.map Grid.ofRows
private theorem box30328_31_gram864_run32_eq : (box30328_31_gram864_run0.bind (run row30328Orientation.signs 1 0x6520)) = box30328_31_gram864_run32 := by decide +kernel

private theorem box30328_31_gram864_run : box30328_31_gram862_right.bind (run row30328Orientation.signs 33 0x652065876073876387b063a08730763063b8a3b780b6b073607386a0b3a063a0a83063b880b6a0b58073b3a2b052a8b0865065a7b3a7b2a7b0a7b2a687b5b0a5ba75) = box30328_31_gram864_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x652065876073876387b063a08730763063b8a3b780b6b073607386a0b3a063a0a83063b880b6a0b58073b3a2b052a8b0865065a7b3a7b2a7b0a7b2a687b5b0a5ba75 box30328_31_gram864_run0_eq (box30328_31_gram864_run32_eq)

def box30328_31_gram864 : Tree 12 := .close 33 0x652065876073876387b063a08730763063b8a3b780b6b073607386a0b3a063a0a83063b880b6a0b58073b3a2b052a8b0865065a7b3a7b2a7b0a7b2a687b5b0a5ba75
private theorem box30328_31_gram864_checked : box30328_31_gram864.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram862_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram864_run (by decide +kernel)

def box30328_31_gram862 : Tree 12 := .split 13 0xa672a372a0726052327072a660a2a0738073a672657263727230 5 7 (-150627160340864) box30328_31_gram863 box30328_31_gram864
private theorem box30328_31_gram862_checked : box30328_31_gram862.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram842_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram862_run box30328_31_gram862_left_eq box30328_31_gram862_right_eq box30328_31_gram863_checked box30328_31_gram864_checked

def box30328_31_gram842 : Tree 12 := .split 1 0x2150 0 7 (142471575078895) box30328_31_gram843 box30328_31_gram862
theorem box30328_31_gram842_checked : box30328_31_gram842.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram841_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram842_run box30328_31_gram842_left_eq box30328_31_gram842_right_eq box30328_31_gram843_checked box30328_31_gram862_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
