module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_11_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram198_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_11_gram199_run0 : Option (Grid 12) := box30328_11_gram199_run0Rows.map Grid.ofRows
private theorem box30328_11_gram199_run0_eq : (box30328_11_gram198_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_11_gram199_run0 := by decide +kernel

private theorem box30328_11_gram199_run : box30328_11_gram198_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_11_gram199_run0 :=
  box30328_11_gram199_run0_eq

private def box30328_11_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram199_run0 0 0 0 5 (182694384847535) false).map Grid.toRows)
private def box30328_11_gram199_left : Option (Grid 12) := box30328_11_gram199_leftRows.map Grid.ofRows
private theorem box30328_11_gram199_left_eq : splitChild? row30328Orientation.signs box30328_11_gram199_run0 0 0 0 5 (182694384847535) false = box30328_11_gram199_left := by decide +kernel

private def box30328_11_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram199_run0 0 0 0 5 (182694384847535) true).map Grid.toRows)
private def box30328_11_gram199_right : Option (Grid 12) := box30328_11_gram199_rightRows.map Grid.ofRows
private theorem box30328_11_gram199_right_eq : splitChild? row30328Orientation.signs box30328_11_gram199_run0 0 0 0 5 (182694384847535) true = box30328_11_gram199_right := by decide +kernel

private def box30328_11_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram199_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_11_gram200_run0 : Option (Grid 12) := box30328_11_gram200_run0Rows.map Grid.ofRows
private theorem box30328_11_gram200_run0_eq : (box30328_11_gram199_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_11_gram200_run0 := by decide +kernel

private theorem box30328_11_gram200_run : box30328_11_gram199_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_11_gram200_run0 :=
  box30328_11_gram200_run0_eq

private def box30328_11_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram200_run0 0 0 0 7 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram200_left : Option (Grid 12) := box30328_11_gram200_leftRows.map Grid.ofRows
private theorem box30328_11_gram200_left_eq : splitChild? row30328Orientation.signs box30328_11_gram200_run0 0 0 0 7 (89453929917238) false = box30328_11_gram200_left := by decide +kernel

private def box30328_11_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram200_run0 0 0 0 7 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram200_right : Option (Grid 12) := box30328_11_gram200_rightRows.map Grid.ofRows
private theorem box30328_11_gram200_right_eq : splitChild? row30328Orientation.signs box30328_11_gram200_run0 0 0 0 7 (89453929917238) true = box30328_11_gram200_right := by decide +kernel

private theorem box30328_11_gram201_run : box30328_11_gram200_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram200_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram200_left

private def box30328_11_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram200_left 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram201_left : Option (Grid 12) := box30328_11_gram201_leftRows.map Grid.ofRows
private theorem box30328_11_gram201_left_eq : splitChild? row30328Orientation.signs box30328_11_gram200_left 0 0 5 7 (-183854079001750) false = box30328_11_gram201_left := by decide +kernel

private def box30328_11_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram200_left 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram201_right : Option (Grid 12) := box30328_11_gram201_rightRows.map Grid.ofRows
private theorem box30328_11_gram201_right_eq : splitChild? row30328Orientation.signs box30328_11_gram200_left 0 0 5 7 (-183854079001750) true = box30328_11_gram201_right := by decide +kernel

private def box30328_11_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram201_left.bind (run row30328Orientation.signs 19 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram202_run0 : Option (Grid 12) := box30328_11_gram202_run0Rows.map Grid.ofRows
private theorem box30328_11_gram202_run0_eq : (box30328_11_gram201_left.bind (run row30328Orientation.signs 19 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_11_gram202_run0 := by decide +kernel

private theorem box30328_11_gram202_run : box30328_11_gram201_left.bind (run row30328Orientation.signs 19 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_11_gram202_run0 :=
  box30328_11_gram202_run0_eq

private def box30328_11_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram202_run0 0 0 0 5 (171039327981248) false).map Grid.toRows)
private def box30328_11_gram202_left : Option (Grid 12) := box30328_11_gram202_leftRows.map Grid.ofRows
private theorem box30328_11_gram202_left_eq : splitChild? row30328Orientation.signs box30328_11_gram202_run0 0 0 0 5 (171039327981248) false = box30328_11_gram202_left := by decide +kernel

private def box30328_11_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram202_run0 0 0 0 5 (171039327981248) true).map Grid.toRows)
private def box30328_11_gram202_right : Option (Grid 12) := box30328_11_gram202_rightRows.map Grid.ofRows
private theorem box30328_11_gram202_right_eq : splitChild? row30328Orientation.signs box30328_11_gram202_run0 0 0 0 5 (171039327981248) true = box30328_11_gram202_right := by decide +kernel

private def box30328_11_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram202_left.bind (run row30328Orientation.signs 32 0x91849872917281728762873271b072a032a082b68653a253825365b297a2a3726372b2a072a032a063b853b792a6a0b5a253a372b052a051a6b0a1b0b2a082a072a032a0b370531086ba53b782b6a2b5a0b5b1a5b0a58073a8538753a3726072b052a051ba21a6b0a1b0b2a072a032a0b37031705310a8b753b731b7a2b5a0b5b1a5b0a5a3726072b052a051ba2187b0a1b071b0b2a072a032a0b370a2b5a0b5b1a5b0a5a372b052a2b1a051ba21a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a2b1a051a1b0b2a02150))).map Grid.toRows)
private def box30328_11_gram203_run0 : Option (Grid 12) := box30328_11_gram203_run0Rows.map Grid.ofRows
private theorem box30328_11_gram203_run0_eq : (box30328_11_gram202_left.bind (run row30328Orientation.signs 32 0x91849872917281728762873271b072a032a082b68653a253825365b297a2a3726372b2a072a032a063b853b792a6a0b5a253a372b052a051a6b0a1b0b2a082a072a032a0b370531086ba53b782b6a2b5a0b5b1a5b0a58073a8538753a3726072b052a051ba21a6b0a1b0b2a072a032a0b37031705310a8b753b731b7a2b5a0b5b1a5b0a5a3726072b052a051ba2187b0a1b071b0b2a072a032a0b370a2b5a0b5b1a5b0a5a372b052a2b1a051ba21a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a2b1a051a1b0b2a02150)) = box30328_11_gram203_run0 := by decide +kernel

private def box30328_11_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram203_run0.bind (run row30328Orientation.signs 32 0x91849872917281728762873271b072a032a082b68653a253825365b297a2a3726372b2a072a032a063b853b792a6a0b5a253a372b052a051a6b0a1b0b2a082a072a032a0b370531086ba53b782b6a2b5a0b5b1a5b0a58073a8538753a3726072b052a051ba21a6b0a1b0b2a072a032a0b37031705310a8b753b731b7a2b5a0b5b1a5b0a5a3726072b052a051ba21))).map Grid.toRows)
private def box30328_11_gram203_run32 : Option (Grid 12) := box30328_11_gram203_run32Rows.map Grid.ofRows
private theorem box30328_11_gram203_run32_eq : (box30328_11_gram203_run0.bind (run row30328Orientation.signs 32 0x91849872917281728762873271b072a032a082b68653a253825365b297a2a3726372b2a072a032a063b853b792a6a0b5a253a372b052a051a6b0a1b0b2a082a072a032a0b370531086ba53b782b6a2b5a0b5b1a5b0a58073a8538753a3726072b052a051ba21a6b0a1b0b2a072a032a0b37031705310a8b753b731b7a2b5a0b5b1a5b0a5a3726072b052a051ba21)) = box30328_11_gram203_run32 := by decide +kernel

private def box30328_11_gram203_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram203_run32.bind (run row30328Orientation.signs 32 0x91849872917281728762873271b072a032a082b68653a253825365b297a2a3726372b2a072a032a063b853b792a6a0b5a253a372b052a051a6b0a1b0b2a082a072a032a0b370531086ba53b782b6))).map Grid.toRows)
private def box30328_11_gram203_run64 : Option (Grid 12) := box30328_11_gram203_run64Rows.map Grid.ofRows
private theorem box30328_11_gram203_run64_eq : (box30328_11_gram203_run32.bind (run row30328Orientation.signs 32 0x91849872917281728762873271b072a032a082b68653a253825365b297a2a3726372b2a072a032a063b853b792a6a0b5a253a372b052a051a6b0a1b0b2a082a072a032a0b370531086ba53b782b6)) = box30328_11_gram203_run64 := by decide +kernel

private def box30328_11_gram203_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram203_run64.bind (run row30328Orientation.signs 7 0x91849872917281728762873271b0))).map Grid.toRows)
private def box30328_11_gram203_run96 : Option (Grid 12) := box30328_11_gram203_run96Rows.map Grid.ofRows
private theorem box30328_11_gram203_run96_eq : (box30328_11_gram203_run64.bind (run row30328Orientation.signs 7 0x91849872917281728762873271b0)) = box30328_11_gram203_run96 := by decide +kernel

private theorem box30328_11_gram203_run : box30328_11_gram202_left.bind (run row30328Orientation.signs 103 0x91849872917281728762873271b072a032a082b68653a253825365b297a2a3726372b2a072a032a063b853b792a6a0b5a253a372b052a051a6b0a1b0b2a082a072a032a0b370531086ba53b782b6a2b5a0b5b1a5b0a58073a8538753a3726072b052a051ba21a6b0a1b0b2a072a032a0b37031705310a8b753b731b7a2b5a0b5b1a5b0a5a3726072b052a051ba2187b0a1b071b0b2a072a032a0b370a2b5a0b5b1a5b0a5a372b052a2b1a051ba21a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a2b1a051a1b0b2a02150) = box30328_11_gram203_run96 :=
  run_from_eq row30328Orientation.signs 32 71 0x91849872917281728762873271b072a032a082b68653a253825365b297a2a3726372b2a072a032a063b853b792a6a0b5a253a372b052a051a6b0a1b0b2a082a072a032a0b370531086ba53b782b6a2b5a0b5b1a5b0a58073a8538753a3726072b052a051ba21a6b0a1b0b2a072a032a0b37031705310a8b753b731b7a2b5a0b5b1a5b0a5a3726072b052a051ba2187b0a1b071b0b2a072a032a0b370a2b5a0b5b1a5b0a5a372b052a2b1a051ba21a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a2b1a051a1b0b2a02150 box30328_11_gram203_run0_eq (run_from_eq row30328Orientation.signs 32 39 0x91849872917281728762873271b072a032a082b68653a253825365b297a2a3726372b2a072a032a063b853b792a6a0b5a253a372b052a051a6b0a1b0b2a082a072a032a0b370531086ba53b782b6a2b5a0b5b1a5b0a58073a8538753a3726072b052a051ba21a6b0a1b0b2a072a032a0b37031705310a8b753b731b7a2b5a0b5b1a5b0a5a3726072b052a051ba21 box30328_11_gram203_run32_eq (run_from_eq row30328Orientation.signs 32 7 0x91849872917281728762873271b072a032a082b68653a253825365b297a2a3726372b2a072a032a063b853b792a6a0b5a253a372b052a051a6b0a1b0b2a082a072a032a0b370531086ba53b782b6 box30328_11_gram203_run64_eq (box30328_11_gram203_run96_eq)))

def box30328_11_gram203 : Tree 12 := .close 103 0x91849872917281728762873271b072a032a082b68653a253825365b297a2a3726372b2a072a032a063b853b792a6a0b5a253a372b052a051a6b0a1b0b2a082a072a032a0b370531086ba53b782b6a2b5a0b5b1a5b0a58073a8538753a3726072b052a051ba21a6b0a1b0b2a072a032a0b37031705310a8b753b731b7a2b5a0b5b1a5b0a5a3726072b052a051ba2187b0a1b071b0b2a072a032a0b370a2b5a0b5b1a5b0a5a372b052a2b1a051ba21a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a2b1a051a1b0b2a02150
private theorem box30328_11_gram203_checked : box30328_11_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram202_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram203_run (by decide +kernel)

private def box30328_11_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram202_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram204_run0 : Option (Grid 12) := box30328_11_gram204_run0Rows.map Grid.ofRows
private theorem box30328_11_gram204_run0_eq : (box30328_11_gram202_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram204_run0 := by decide +kernel

private theorem box30328_11_gram204_run : box30328_11_gram202_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram204_run0 :=
  box30328_11_gram204_run0_eq

def box30328_11_gram204 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram204_checked : box30328_11_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram202_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram204_run (by decide +kernel)

def box30328_11_gram202 : Tree 12 := .split 19 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (171039327981248) box30328_11_gram203 box30328_11_gram204
private theorem box30328_11_gram202_checked : box30328_11_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram201_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram202_run box30328_11_gram202_left_eq box30328_11_gram202_right_eq box30328_11_gram203_checked box30328_11_gram204_checked

private def box30328_11_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram201_right.bind (run row30328Orientation.signs 32 0x63b8a8b7867382738073a8538753b310531063703170317271b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a03270b052b071a051a1b071b0b2a072a0a072b052b271b071a051a1b071b072b571a5b0a56372b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram205_run0 : Option (Grid 12) := box30328_11_gram205_run0Rows.map Grid.ofRows
private theorem box30328_11_gram205_run0_eq : (box30328_11_gram201_right.bind (run row30328Orientation.signs 32 0x63b8a8b7867382738073a8538753b310531063703170317271b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a03270b052b071a051a1b071b0b2a072a0a072b052b271b071a051a1b071b072b571a5b0a56372b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_11_gram205_run0 := by decide +kernel

private def box30328_11_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram205_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7867382738073a8538753b310531063703170317271b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a03270b052b071a051a1b071b0b2a072a0))).map Grid.toRows)
private def box30328_11_gram205_run32 : Option (Grid 12) := box30328_11_gram205_run32Rows.map Grid.ofRows
private theorem box30328_11_gram205_run32_eq : (box30328_11_gram205_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7867382738073a8538753b310531063703170317271b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a03270b052b071a051a1b071b0b2a072a0)) = box30328_11_gram205_run32 := by decide +kernel

private def box30328_11_gram205_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram205_run32.bind (run row30328Orientation.signs 21 0x63b8a8b7867382738073a8538753b310531063703170317271b072a032a0a372a0726072b052b071a051))).map Grid.toRows)
private def box30328_11_gram205_run64 : Option (Grid 12) := box30328_11_gram205_run64Rows.map Grid.ofRows
private theorem box30328_11_gram205_run64_eq : (box30328_11_gram205_run32.bind (run row30328Orientation.signs 21 0x63b8a8b7867382738073a8538753b310531063703170317271b072a032a0a372a0726072b052b071a051)) = box30328_11_gram205_run64 := by decide +kernel

private theorem box30328_11_gram205_run : box30328_11_gram201_right.bind (run row30328Orientation.signs 85 0x63b8a8b7867382738073a8538753b310531063703170317271b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a03270b052b071a051a1b071b0b2a072a0a072b052b271b071a051a1b071b072b571a5b0a56372b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_11_gram205_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x63b8a8b7867382738073a8538753b310531063703170317271b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a03270b052b071a051a1b071b0b2a072a0a072b052b271b071a051a1b071b072b571a5b0a56372b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_11_gram205_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x63b8a8b7867382738073a8538753b310531063703170317271b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a03270b052b071a051a1b071b0b2a072a0 box30328_11_gram205_run32_eq (box30328_11_gram205_run64_eq))

private def box30328_11_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram205_run64 0 0 0 5 (171039327981248) false).map Grid.toRows)
private def box30328_11_gram205_left : Option (Grid 12) := box30328_11_gram205_leftRows.map Grid.ofRows
private theorem box30328_11_gram205_left_eq : splitChild? row30328Orientation.signs box30328_11_gram205_run64 0 0 0 5 (171039327981248) false = box30328_11_gram205_left := by decide +kernel

private def box30328_11_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram205_run64 0 0 0 5 (171039327981248) true).map Grid.toRows)
private def box30328_11_gram205_right : Option (Grid 12) := box30328_11_gram205_rightRows.map Grid.ofRows
private theorem box30328_11_gram205_right_eq : splitChild? row30328Orientation.signs box30328_11_gram205_run64 0 0 0 5 (171039327981248) true = box30328_11_gram205_right := by decide +kernel

private def box30328_11_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram205_left.bind (run row30328Orientation.signs 32 0x6583538263728532653272a032a063b882b6a2b58653a372a0726532b271a051ba21a1b071b065a072a032a0b31063b8867387538253a372b052a051a6b082a021505310))).map Grid.toRows)
private def box30328_11_gram206_run0 : Option (Grid 12) := box30328_11_gram206_run0Rows.map Grid.ofRows
private theorem box30328_11_gram206_run0_eq : (box30328_11_gram205_left.bind (run row30328Orientation.signs 32 0x6583538263728532653272a032a063b882b6a2b58653a372a0726532b271a051ba21a1b071b065a072a032a0b31063b8867387538253a372b052a051a6b082a021505310)) = box30328_11_gram206_run0 := by decide +kernel

private def box30328_11_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram206_run0.bind (run row30328Orientation.signs 2 0x65835382))).map Grid.toRows)
private def box30328_11_gram206_run32 : Option (Grid 12) := box30328_11_gram206_run32Rows.map Grid.ofRows
private theorem box30328_11_gram206_run32_eq : (box30328_11_gram206_run0.bind (run row30328Orientation.signs 2 0x65835382)) = box30328_11_gram206_run32 := by decide +kernel

private theorem box30328_11_gram206_run : box30328_11_gram205_left.bind (run row30328Orientation.signs 34 0x6583538263728532653272a032a063b882b6a2b58653a372a0726532b271a051ba21a1b071b065a072a032a0b31063b8867387538253a372b052a051a6b082a021505310) = box30328_11_gram206_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x6583538263728532653272a032a063b882b6a2b58653a372a0726532b271a051ba21a1b071b065a072a032a0b31063b8867387538253a372b052a051a6b082a021505310 box30328_11_gram206_run0_eq (box30328_11_gram206_run32_eq)

def box30328_11_gram206 : Tree 12 := .close 34 0x6583538263728532653272a032a063b882b6a2b58653a372a0726532b271a051ba21a1b071b065a072a032a0b31063b8867387538253a372b052a051a6b082a021505310
private theorem box30328_11_gram206_checked : box30328_11_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram205_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram206_run (by decide +kernel)

private def box30328_11_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram205_right.bind (run row30328Orientation.signs 32 0x8194987291728172873271b072a032a082b6a2b5b1a5b0a58653825397a2a3726532a051a1b0b2a072a032a063b892a6a2b5a0b5b3a5b1a5b0a586738753a672a372ba21a6b0b2a082a0215065205310))).map Grid.toRows)
private def box30328_11_gram207_run0 : Option (Grid 12) := box30328_11_gram207_run0Rows.map Grid.ofRows
private theorem box30328_11_gram207_run0_eq : (box30328_11_gram205_right.bind (run row30328Orientation.signs 32 0x8194987291728172873271b072a032a082b6a2b5b1a5b0a58653825397a2a3726532a051a1b0b2a072a032a063b892a6a2b5a0b5b3a5b1a5b0a586738753a672a372ba21a6b0b2a082a0215065205310)) = box30328_11_gram207_run0 := by decide +kernel

private def box30328_11_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram207_run0.bind (run row30328Orientation.signs 8 0x8194987291728172873271b072a032a0))).map Grid.toRows)
private def box30328_11_gram207_run32 : Option (Grid 12) := box30328_11_gram207_run32Rows.map Grid.ofRows
private theorem box30328_11_gram207_run32_eq : (box30328_11_gram207_run0.bind (run row30328Orientation.signs 8 0x8194987291728172873271b072a032a0)) = box30328_11_gram207_run32 := by decide +kernel

private theorem box30328_11_gram207_run : box30328_11_gram205_right.bind (run row30328Orientation.signs 40 0x8194987291728172873271b072a032a082b6a2b5b1a5b0a58653825397a2a3726532a051a1b0b2a072a032a063b892a6a2b5a0b5b3a5b1a5b0a586738753a672a372ba21a6b0b2a082a0215065205310) = box30328_11_gram207_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x8194987291728172873271b072a032a082b6a2b5b1a5b0a58653825397a2a3726532a051a1b0b2a072a032a063b892a6a2b5a0b5b3a5b1a5b0a586738753a672a372ba21a6b0b2a082a0215065205310 box30328_11_gram207_run0_eq (box30328_11_gram207_run32_eq)

def box30328_11_gram207 : Tree 12 := .close 40 0x8194987291728172873271b072a032a082b6a2b5b1a5b0a58653825397a2a3726532a051a1b0b2a072a032a063b892a6a2b5a0b5b3a5b1a5b0a586738753a672a372ba21a6b0b2a082a0215065205310
private theorem box30328_11_gram207_checked : box30328_11_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram205_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram207_run (by decide +kernel)

def box30328_11_gram205 : Tree 12 := .split 85 0x63b8a8b7867382738073a8538753b310531063703170317271b072a032a0a372a0726072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b071a051a1b071b0b2a072a03270b052b071a051a1b071b0b2a072a0a072b052b271b071a051a1b071b072b571a5b0a56372b052a051a1b0b2a072a0327072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (171039327981248) box30328_11_gram206 box30328_11_gram207
private theorem box30328_11_gram205_checked : box30328_11_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram201_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram205_run box30328_11_gram205_left_eq box30328_11_gram205_right_eq box30328_11_gram206_checked box30328_11_gram207_checked

def box30328_11_gram201 : Tree 12 := .split 0 0x0 5 7 (-183854079001750) box30328_11_gram202 box30328_11_gram205
private theorem box30328_11_gram201_checked : box30328_11_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram200_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram201_run box30328_11_gram201_left_eq box30328_11_gram201_right_eq box30328_11_gram202_checked box30328_11_gram205_checked

private theorem box30328_11_gram208_run : box30328_11_gram200_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram200_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram200_right

private def box30328_11_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram200_right 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram208_left : Option (Grid 12) := box30328_11_gram208_leftRows.map Grid.ofRows
private theorem box30328_11_gram208_left_eq : splitChild? row30328Orientation.signs box30328_11_gram200_right 0 0 5 7 (-183854079001750) false = box30328_11_gram208_left := by decide +kernel

private def box30328_11_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram200_right 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram208_right : Option (Grid 12) := box30328_11_gram208_rightRows.map Grid.ofRows
private theorem box30328_11_gram208_right_eq : splitChild? row30328Orientation.signs box30328_11_gram200_right 0 0 5 7 (-183854079001750) true = box30328_11_gram208_right := by decide +kernel

private def box30328_11_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram208_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram209_run0 : Option (Grid 12) := box30328_11_gram209_run0Rows.map Grid.ofRows
private theorem box30328_11_gram209_run0_eq : (box30328_11_gram208_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram209_run0 := by decide +kernel

private theorem box30328_11_gram209_run : box30328_11_gram208_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram209_run0 :=
  box30328_11_gram209_run0_eq

def box30328_11_gram209 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram209_checked : box30328_11_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram208_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram209_run (by decide +kernel)

private def box30328_11_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram208_right.bind (run row30328Orientation.signs 20 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a0a051a1b5a0b5b0a5ba75b052))).map Grid.toRows)
private def box30328_11_gram210_run0 : Option (Grid 12) := box30328_11_gram210_run0Rows.map Grid.ofRows
private theorem box30328_11_gram210_run0_eq : (box30328_11_gram208_right.bind (run row30328Orientation.signs 20 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a0a051a1b5a0b5b0a5ba75b052)) = box30328_11_gram210_run0 := by decide +kernel

private theorem box30328_11_gram210_run : box30328_11_gram208_right.bind (run row30328Orientation.signs 20 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a0a051a1b5a0b5b0a5ba75b052) = box30328_11_gram210_run0 :=
  box30328_11_gram210_run0_eq

private def box30328_11_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram210_run0 0 0 0 7 (101108986783525) false).map Grid.toRows)
private def box30328_11_gram210_left : Option (Grid 12) := box30328_11_gram210_leftRows.map Grid.ofRows
private theorem box30328_11_gram210_left_eq : splitChild? row30328Orientation.signs box30328_11_gram210_run0 0 0 0 7 (101108986783525) false = box30328_11_gram210_left := by decide +kernel

private def box30328_11_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram210_run0 0 0 0 7 (101108986783525) true).map Grid.toRows)
private def box30328_11_gram210_right : Option (Grid 12) := box30328_11_gram210_rightRows.map Grid.ofRows
private theorem box30328_11_gram210_right_eq : splitChild? row30328Orientation.signs box30328_11_gram210_run0 0 0 0 7 (101108986783525) true = box30328_11_gram210_right := by decide +kernel

private theorem box30328_11_gram211_run : box30328_11_gram210_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram210_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram210_left

private def box30328_11_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram210_left 0 0 0 5 (171039327981248) false).map Grid.toRows)
private def box30328_11_gram211_left : Option (Grid 12) := box30328_11_gram211_leftRows.map Grid.ofRows
private theorem box30328_11_gram211_left_eq : splitChild? row30328Orientation.signs box30328_11_gram210_left 0 0 0 5 (171039327981248) false = box30328_11_gram211_left := by decide +kernel

private def box30328_11_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram210_left 0 0 0 5 (171039327981248) true).map Grid.toRows)
private def box30328_11_gram211_right : Option (Grid 12) := box30328_11_gram211_rightRows.map Grid.ofRows
private theorem box30328_11_gram211_right_eq : splitChild? row30328Orientation.signs box30328_11_gram210_left 0 0 0 5 (171039327981248) true = box30328_11_gram211_right := by decide +kernel

private def box30328_11_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram211_left.bind (run row30328Orientation.signs 32 0x852082b680b680738753825386b032a08670823053b7b0a580738753a253a3726072b052a051a1b0b2a072a0b370b31053103210a0b5b0a5b052a051a1b0b2a03170a0b5b0a53172b052a05153703270725071502150))).map Grid.toRows)
private def box30328_11_gram212_run0 : Option (Grid 12) := box30328_11_gram212_run0Rows.map Grid.ofRows
private theorem box30328_11_gram212_run0_eq : (box30328_11_gram211_left.bind (run row30328Orientation.signs 32 0x852082b680b680738753825386b032a08670823053b7b0a580738753a253a3726072b052a051a1b0b2a072a0b370b31053103210a0b5b0a5b052a051a1b0b2a03170a0b5b0a53172b052a05153703270725071502150)) = box30328_11_gram212_run0 := by decide +kernel

private def box30328_11_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram212_run0.bind (run row30328Orientation.signs 11 0x852082b680b680738753825386b032a08670823053b7))).map Grid.toRows)
private def box30328_11_gram212_run32 : Option (Grid 12) := box30328_11_gram212_run32Rows.map Grid.ofRows
private theorem box30328_11_gram212_run32_eq : (box30328_11_gram212_run0.bind (run row30328Orientation.signs 11 0x852082b680b680738753825386b032a08670823053b7)) = box30328_11_gram212_run32 := by decide +kernel

private theorem box30328_11_gram212_run : box30328_11_gram211_left.bind (run row30328Orientation.signs 43 0x852082b680b680738753825386b032a08670823053b7b0a580738753a253a3726072b052a051a1b0b2a072a0b370b31053103210a0b5b0a5b052a051a1b0b2a03170a0b5b0a53172b052a05153703270725071502150) = box30328_11_gram212_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x852082b680b680738753825386b032a08670823053b7b0a580738753a253a3726072b052a051a1b0b2a072a0b370b31053103210a0b5b0a5b052a051a1b0b2a03170a0b5b0a53172b052a05153703270725071502150 box30328_11_gram212_run0_eq (box30328_11_gram212_run32_eq)

def box30328_11_gram212 : Tree 12 := .close 43 0x852082b680b680738753825386b032a08670823053b7b0a580738753a253a3726072b052a051a1b0b2a072a0b370b31053103210a0b5b0a5b052a051a1b0b2a03170a0b5b0a53172b052a05153703270725071502150
private theorem box30328_11_gram212_checked : box30328_11_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram211_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram212_run (by decide +kernel)

private def box30328_11_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram211_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram213_run0 : Option (Grid 12) := box30328_11_gram213_run0Rows.map Grid.ofRows
private theorem box30328_11_gram213_run0_eq : (box30328_11_gram211_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram213_run0 := by decide +kernel

private theorem box30328_11_gram213_run : box30328_11_gram211_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram213_run0 :=
  box30328_11_gram213_run0_eq

def box30328_11_gram213 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram213_checked : box30328_11_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram211_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram213_run (by decide +kernel)

def box30328_11_gram211 : Tree 12 := .split 0 0x0 0 5 (171039327981248) box30328_11_gram212 box30328_11_gram213
private theorem box30328_11_gram211_checked : box30328_11_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram210_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram211_run box30328_11_gram211_left_eq box30328_11_gram211_right_eq box30328_11_gram212_checked box30328_11_gram213_checked

private def box30328_11_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram210_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram214_run0 : Option (Grid 12) := box30328_11_gram214_run0Rows.map Grid.ofRows
private theorem box30328_11_gram214_run0_eq : (box30328_11_gram210_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram214_run0 := by decide +kernel

private theorem box30328_11_gram214_run : box30328_11_gram210_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram214_run0 :=
  box30328_11_gram214_run0_eq

def box30328_11_gram214 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram214_checked : box30328_11_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram210_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram214_run (by decide +kernel)

def box30328_11_gram210 : Tree 12 := .split 20 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a0a051a1b5a0b5b0a5ba75b052 0 7 (101108986783525) box30328_11_gram211 box30328_11_gram214
private theorem box30328_11_gram210_checked : box30328_11_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram208_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram210_run box30328_11_gram210_left_eq box30328_11_gram210_right_eq box30328_11_gram211_checked box30328_11_gram214_checked

def box30328_11_gram208 : Tree 12 := .split 0 0x0 5 7 (-183854079001750) box30328_11_gram209 box30328_11_gram210
private theorem box30328_11_gram208_checked : box30328_11_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram200_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram208_run box30328_11_gram208_left_eq box30328_11_gram208_right_eq box30328_11_gram209_checked box30328_11_gram210_checked

def box30328_11_gram200 : Tree 12 := .split 1 0x2150 0 7 (89453929917238) box30328_11_gram201 box30328_11_gram208
private theorem box30328_11_gram200_checked : box30328_11_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram199_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram200_run box30328_11_gram200_left_eq box30328_11_gram200_right_eq box30328_11_gram201_checked box30328_11_gram208_checked

private def box30328_11_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram199_right.bind (run row30328Orientation.signs 2 0xa1b22150))).map Grid.toRows)
private def box30328_11_gram215_run0 : Option (Grid 12) := box30328_11_gram215_run0Rows.map Grid.ofRows
private theorem box30328_11_gram215_run0_eq : (box30328_11_gram199_right.bind (run row30328Orientation.signs 2 0xa1b22150)) = box30328_11_gram215_run0 := by decide +kernel

private theorem box30328_11_gram215_run : box30328_11_gram199_right.bind (run row30328Orientation.signs 2 0xa1b22150) = box30328_11_gram215_run0 :=
  box30328_11_gram215_run0_eq

private def box30328_11_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram215_run0 0 0 0 7 (89453929917238) false).map Grid.toRows)
private def box30328_11_gram215_left : Option (Grid 12) := box30328_11_gram215_leftRows.map Grid.ofRows
private theorem box30328_11_gram215_left_eq : splitChild? row30328Orientation.signs box30328_11_gram215_run0 0 0 0 7 (89453929917238) false = box30328_11_gram215_left := by decide +kernel

private def box30328_11_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram215_run0 0 0 0 7 (89453929917238) true).map Grid.toRows)
private def box30328_11_gram215_right : Option (Grid 12) := box30328_11_gram215_rightRows.map Grid.ofRows
private theorem box30328_11_gram215_right_eq : splitChild? row30328Orientation.signs box30328_11_gram215_run0 0 0 0 7 (89453929917238) true = box30328_11_gram215_right := by decide +kernel

private def box30328_11_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram215_left.bind (run row30328Orientation.signs 6 0x71a5a17272b571a572507150))).map Grid.toRows)
private def box30328_11_gram216_run0 : Option (Grid 12) := box30328_11_gram216_run0Rows.map Grid.ofRows
private theorem box30328_11_gram216_run0_eq : (box30328_11_gram215_left.bind (run row30328Orientation.signs 6 0x71a5a17272b571a572507150)) = box30328_11_gram216_run0 := by decide +kernel

private theorem box30328_11_gram216_run : box30328_11_gram215_left.bind (run row30328Orientation.signs 6 0x71a5a17272b571a572507150) = box30328_11_gram216_run0 :=
  box30328_11_gram216_run0_eq

private def box30328_11_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram216_run0 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram216_left : Option (Grid 12) := box30328_11_gram216_leftRows.map Grid.ofRows
private theorem box30328_11_gram216_left_eq : splitChild? row30328Orientation.signs box30328_11_gram216_run0 0 0 5 7 (-183854079001750) false = box30328_11_gram216_left := by decide +kernel

private def box30328_11_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram216_run0 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram216_right : Option (Grid 12) := box30328_11_gram216_rightRows.map Grid.ofRows
private theorem box30328_11_gram216_right_eq : splitChild? row30328Orientation.signs box30328_11_gram216_run0 0 0 5 7 (-183854079001750) true = box30328_11_gram216_right := by decide +kernel

private def box30328_11_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram216_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram217_run0 : Option (Grid 12) := box30328_11_gram217_run0Rows.map Grid.ofRows
private theorem box30328_11_gram217_run0_eq : (box30328_11_gram216_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram217_run0 := by decide +kernel

private theorem box30328_11_gram217_run : box30328_11_gram216_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram217_run0 :=
  box30328_11_gram217_run0_eq

def box30328_11_gram217 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram217_checked : box30328_11_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram216_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram217_run (by decide +kernel)

private def box30328_11_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram216_right.bind (run row30328Orientation.signs 13 0x72b571a56372a172b2713270a8b772b571a5ba758753b2715370))).map Grid.toRows)
private def box30328_11_gram218_run0 : Option (Grid 12) := box30328_11_gram218_run0Rows.map Grid.ofRows
private theorem box30328_11_gram218_run0_eq : (box30328_11_gram216_right.bind (run row30328Orientation.signs 13 0x72b571a56372a172b2713270a8b772b571a5ba758753b2715370)) = box30328_11_gram218_run0 := by decide +kernel

private theorem box30328_11_gram218_run : box30328_11_gram216_right.bind (run row30328Orientation.signs 13 0x72b571a56372a172b2713270a8b772b571a5ba758753b2715370) = box30328_11_gram218_run0 :=
  box30328_11_gram218_run0_eq

private def box30328_11_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram218_run0 0 0 0 5 (194349441713822) false).map Grid.toRows)
private def box30328_11_gram218_left : Option (Grid 12) := box30328_11_gram218_leftRows.map Grid.ofRows
private theorem box30328_11_gram218_left_eq : splitChild? row30328Orientation.signs box30328_11_gram218_run0 0 0 0 5 (194349441713822) false = box30328_11_gram218_left := by decide +kernel

private def box30328_11_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram218_run0 0 0 0 5 (194349441713822) true).map Grid.toRows)
private def box30328_11_gram218_right : Option (Grid 12) := box30328_11_gram218_rightRows.map Grid.ofRows
private theorem box30328_11_gram218_right_eq : splitChild? row30328Orientation.signs box30328_11_gram218_run0 0 0 0 5 (194349441713822) true = box30328_11_gram218_right := by decide +kernel

private def box30328_11_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram218_left.bind (run row30328Orientation.signs 32 0x9184987291728172873232a08730a3b782b68653825365b297a28052b2a0b370b310531063b831b782b692a6a2b572b5a0b5b1a571a5b0a58673b052a051ba21a6b0a1b0b2a0b31063b8a2b5a0b5b1a5b0a5867382533172b052a051ba21a1b0b2a082a06370327063b8a2b5b1a5b0a58073a8538753b3a2a672a372a2b17251a051ba21a1b0b2a0867032705310a0b5b0a5827380738753317260727152b052b2717251a05153703270725071502150))).map Grid.toRows)
private def box30328_11_gram219_run0 : Option (Grid 12) := box30328_11_gram219_run0Rows.map Grid.ofRows
private theorem box30328_11_gram219_run0_eq : (box30328_11_gram218_left.bind (run row30328Orientation.signs 32 0x9184987291728172873232a08730a3b782b68653825365b297a28052b2a0b370b310531063b831b782b692a6a2b572b5a0b5b1a571a5b0a58673b052a051ba21a6b0a1b0b2a0b31063b8a2b5a0b5b1a5b0a5867382533172b052a051ba21a1b0b2a082a06370327063b8a2b5b1a5b0a58073a8538753b3a2a672a372a2b17251a051ba21a1b0b2a0867032705310a0b5b0a5827380738753317260727152b052b2717251a05153703270725071502150)) = box30328_11_gram219_run0 := by decide +kernel

private def box30328_11_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram219_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873232a08730a3b782b68653825365b297a28052b2a0b370b310531063b831b782b692a6a2b572b5a0b5b1a571a5b0a58673b052a051ba21a6b0a1b0b2a0b31063b8a2b5a0b5b1a5b0a5867382533172b052a051ba21a1b0b2a082a06370327063b8a2b5b1a5b0a5))).map Grid.toRows)
private def box30328_11_gram219_run32 : Option (Grid 12) := box30328_11_gram219_run32Rows.map Grid.ofRows
private theorem box30328_11_gram219_run32_eq : (box30328_11_gram219_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873232a08730a3b782b68653825365b297a28052b2a0b370b310531063b831b782b692a6a2b572b5a0b5b1a571a5b0a58673b052a051ba21a6b0a1b0b2a0b31063b8a2b5a0b5b1a5b0a5867382533172b052a051ba21a1b0b2a082a06370327063b8a2b5b1a5b0a5)) = box30328_11_gram219_run32 := by decide +kernel

private def box30328_11_gram219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram219_run32.bind (run row30328Orientation.signs 24 0x9184987291728172873232a08730a3b782b68653825365b297a28052b2a0b370b310531063b831b782b692a6a2b572b5))).map Grid.toRows)
private def box30328_11_gram219_run64 : Option (Grid 12) := box30328_11_gram219_run64Rows.map Grid.ofRows
private theorem box30328_11_gram219_run64_eq : (box30328_11_gram219_run32.bind (run row30328Orientation.signs 24 0x9184987291728172873232a08730a3b782b68653825365b297a28052b2a0b370b310531063b831b782b692a6a2b572b5)) = box30328_11_gram219_run64 := by decide +kernel

private theorem box30328_11_gram219_run : box30328_11_gram218_left.bind (run row30328Orientation.signs 88 0x9184987291728172873232a08730a3b782b68653825365b297a28052b2a0b370b310531063b831b782b692a6a2b572b5a0b5b1a571a5b0a58673b052a051ba21a6b0a1b0b2a0b31063b8a2b5a0b5b1a5b0a5867382533172b052a051ba21a1b0b2a082a06370327063b8a2b5b1a5b0a58073a8538753b3a2a672a372a2b17251a051ba21a1b0b2a0867032705310a0b5b0a5827380738753317260727152b052b2717251a05153703270725071502150) = box30328_11_gram219_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x9184987291728172873232a08730a3b782b68653825365b297a28052b2a0b370b310531063b831b782b692a6a2b572b5a0b5b1a571a5b0a58673b052a051ba21a6b0a1b0b2a0b31063b8a2b5a0b5b1a5b0a5867382533172b052a051ba21a1b0b2a082a06370327063b8a2b5b1a5b0a58073a8538753b3a2a672a372a2b17251a051ba21a1b0b2a0867032705310a0b5b0a5827380738753317260727152b052b2717251a05153703270725071502150 box30328_11_gram219_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x9184987291728172873232a08730a3b782b68653825365b297a28052b2a0b370b310531063b831b782b692a6a2b572b5a0b5b1a571a5b0a58673b052a051ba21a6b0a1b0b2a0b31063b8a2b5a0b5b1a5b0a5867382533172b052a051ba21a1b0b2a082a06370327063b8a2b5b1a5b0a5 box30328_11_gram219_run32_eq (box30328_11_gram219_run64_eq))

def box30328_11_gram219 : Tree 12 := .close 88 0x9184987291728172873232a08730a3b782b68653825365b297a28052b2a0b370b310531063b831b782b692a6a2b572b5a0b5b1a571a5b0a58673b052a051ba21a6b0a1b0b2a0b31063b8a2b5a0b5b1a5b0a5867382533172b052a051ba21a1b0b2a082a06370327063b8a2b5b1a5b0a58073a8538753b3a2a672a372a2b17251a051ba21a1b0b2a0867032705310a0b5b0a5827380738753317260727152b052b2717251a05153703270725071502150
private theorem box30328_11_gram219_checked : box30328_11_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram218_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram219_run (by decide +kernel)

private def box30328_11_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram218_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram220_run0 : Option (Grid 12) := box30328_11_gram220_run0Rows.map Grid.ofRows
private theorem box30328_11_gram220_run0_eq : (box30328_11_gram218_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram220_run0 := by decide +kernel

private theorem box30328_11_gram220_run : box30328_11_gram218_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram220_run0 :=
  box30328_11_gram220_run0_eq

def box30328_11_gram220 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram220_checked : box30328_11_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram218_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram220_run (by decide +kernel)

def box30328_11_gram218 : Tree 12 := .split 13 0x72b571a56372a172b2713270a8b772b571a5ba758753b2715370 0 5 (194349441713822) box30328_11_gram219 box30328_11_gram220
private theorem box30328_11_gram218_checked : box30328_11_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram216_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram218_run box30328_11_gram218_left_eq box30328_11_gram218_right_eq box30328_11_gram219_checked box30328_11_gram220_checked

def box30328_11_gram216 : Tree 12 := .split 6 0x71a5a17272b571a572507150 5 7 (-183854079001750) box30328_11_gram217 box30328_11_gram218
private theorem box30328_11_gram216_checked : box30328_11_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram215_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram216_run box30328_11_gram216_left_eq box30328_11_gram216_right_eq box30328_11_gram217_checked box30328_11_gram218_checked

private def box30328_11_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram215_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram221_run0 : Option (Grid 12) := box30328_11_gram221_run0Rows.map Grid.ofRows
private theorem box30328_11_gram221_run0_eq : (box30328_11_gram215_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram221_run0 := by decide +kernel

private theorem box30328_11_gram221_run : box30328_11_gram215_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram221_run0 :=
  box30328_11_gram221_run0_eq

def box30328_11_gram221 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram221_checked : box30328_11_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram215_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram221_run (by decide +kernel)

def box30328_11_gram215 : Tree 12 := .split 2 0xa1b22150 0 7 (89453929917238) box30328_11_gram216 box30328_11_gram221
private theorem box30328_11_gram215_checked : box30328_11_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram199_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram215_run box30328_11_gram215_left_eq box30328_11_gram215_right_eq box30328_11_gram216_checked box30328_11_gram221_checked

def box30328_11_gram199 : Tree 12 := .split 2 0xb2a5ba75 0 5 (182694384847535) box30328_11_gram200 box30328_11_gram215
theorem box30328_11_gram199_checked : box30328_11_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram198_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram199_run box30328_11_gram199_left_eq box30328_11_gram199_right_eq box30328_11_gram200_checked box30328_11_gram215_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
