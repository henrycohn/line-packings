module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram85_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram86_run0 : Option (Grid 12) := box30328_5_gram86_run0Rows.map Grid.ofRows
private theorem box30328_5_gram86_run0_eq : (box30328_5_gram85_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_5_gram86_run0 := by decide +kernel

private theorem box30328_5_gram86_run : box30328_5_gram85_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_5_gram86_run0 :=
  box30328_5_gram86_run0_eq

private def box30328_5_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram86_run0 0 0 0 5 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram86_left : Option (Grid 12) := box30328_5_gram86_leftRows.map Grid.ofRows
private theorem box30328_5_gram86_left_eq : splitChild? row30328Orientation.signs box30328_5_gram86_run0 0 0 0 5 (134169114948800) false = box30328_5_gram86_left := by decide +kernel

private def box30328_5_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram86_run0 0 0 0 5 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram86_right : Option (Grid 12) := box30328_5_gram86_rightRows.map Grid.ofRows
private theorem box30328_5_gram86_right_eq : splitChild? row30328Orientation.signs box30328_5_gram86_run0 0 0 0 5 (134169114948800) true = box30328_5_gram86_right := by decide +kernel

private def box30328_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram86_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
private def box30328_5_gram87_run0 : Option (Grid 12) := box30328_5_gram87_run0Rows.map Grid.ofRows
private theorem box30328_5_gram87_run0_eq : (box30328_5_gram86_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_5_gram87_run0 := by decide +kernel

private theorem box30328_5_gram87_run : box30328_5_gram86_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_5_gram87_run0 :=
  box30328_5_gram87_run0_eq

private def box30328_5_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram87_run0 0 0 0 7 (87017731008459) false).map Grid.toRows)
private def box30328_5_gram87_left : Option (Grid 12) := box30328_5_gram87_leftRows.map Grid.ofRows
private theorem box30328_5_gram87_left_eq : splitChild? row30328Orientation.signs box30328_5_gram87_run0 0 0 0 7 (87017731008459) false = box30328_5_gram87_left := by decide +kernel

private def box30328_5_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram87_run0 0 0 0 7 (87017731008459) true).map Grid.toRows)
private def box30328_5_gram87_right : Option (Grid 12) := box30328_5_gram87_rightRows.map Grid.ofRows
private theorem box30328_5_gram87_right_eq : splitChild? row30328Orientation.signs box30328_5_gram87_run0 0 0 0 7 (87017731008459) true = box30328_5_gram87_right := by decide +kernel

private theorem box30328_5_gram88_run : box30328_5_gram87_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram87_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram87_left

private def box30328_5_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram87_left 0 0 5 7 (-182148929108199) false).map Grid.toRows)
private def box30328_5_gram88_left : Option (Grid 12) := box30328_5_gram88_leftRows.map Grid.ofRows
private theorem box30328_5_gram88_left_eq : splitChild? row30328Orientation.signs box30328_5_gram87_left 0 0 5 7 (-182148929108199) false = box30328_5_gram88_left := by decide +kernel

private def box30328_5_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram87_left 0 0 5 7 (-182148929108199) true).map Grid.toRows)
private def box30328_5_gram88_right : Option (Grid 12) := box30328_5_gram88_rightRows.map Grid.ofRows
private theorem box30328_5_gram88_right_eq : splitChild? row30328Orientation.signs box30328_5_gram87_left 0 0 5 7 (-182148929108199) true = box30328_5_gram88_right := by decide +kernel

private def box30328_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram88_left.bind (run row30328Orientation.signs 32 0x63a993b898b68653a3726372a6b076b065b0b9a072a032a053b790a2a372a0726072b07171b072a032a0ba70b370a27090a792a672b5b052b271b071a051b3a0a670a37071a5b073b3a2a672a372a172a0726072b052a05172a03270712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_5_gram89_run0 : Option (Grid 12) := box30328_5_gram89_run0Rows.map Grid.ofRows
private theorem box30328_5_gram89_run0_eq : (box30328_5_gram88_left.bind (run row30328Orientation.signs 32 0x63a993b898b68653a3726372a6b076b065b0b9a072a032a053b790a2a372a0726072b07171b072a032a0ba70b370a27090a792a672b5b052b271b071a051b3a0a670a37071a5b073b3a2a672a372a172a0726072b052a05172a03270712072b5a1b5a0b5b2a571a5ba75)) = box30328_5_gram89_run0 := by decide +kernel

private def box30328_5_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram89_run0.bind (run row30328Orientation.signs 21 0x63a993b898b68653a3726372a6b076b065b0b9a072a032a053b790a2a372a0726072b07171b072a032a0))).map Grid.toRows)
private def box30328_5_gram89_run32 : Option (Grid 12) := box30328_5_gram89_run32Rows.map Grid.ofRows
private theorem box30328_5_gram89_run32_eq : (box30328_5_gram89_run0.bind (run row30328Orientation.signs 21 0x63a993b898b68653a3726372a6b076b065b0b9a072a032a053b790a2a372a0726072b07171b072a032a0)) = box30328_5_gram89_run32 := by decide +kernel

private theorem box30328_5_gram89_run : box30328_5_gram88_left.bind (run row30328Orientation.signs 53 0x63a993b898b68653a3726372a6b076b065b0b9a072a032a053b790a2a372a0726072b07171b072a032a0ba70b370a27090a792a672b5b052b271b071a051b3a0a670a37071a5b073b3a2a672a372a172a0726072b052a05172a03270712072b5a1b5a0b5b2a571a5ba75) = box30328_5_gram89_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x63a993b898b68653a3726372a6b076b065b0b9a072a032a053b790a2a372a0726072b07171b072a032a0ba70b370a27090a792a672b5b052b271b071a051b3a0a670a37071a5b073b3a2a672a372a172a0726072b052a05172a03270712072b5a1b5a0b5b2a571a5ba75 box30328_5_gram89_run0_eq (box30328_5_gram89_run32_eq)

def box30328_5_gram89 : Tree 12 := .close 53 0x63a993b898b68653a3726372a6b076b065b0b9a072a032a053b790a2a372a0726072b07171b072a032a0ba70b370a27090a792a672b5b052b271b071a051b3a0a670a37071a5b073b3a2a672a372a172a0726072b052a05172a03270712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_5_gram89_checked : box30328_5_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram88_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram89_run (by decide +kernel)

private def box30328_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram88_right.bind (run row30328Orientation.signs 13 0x50a770a5a075a072a051a1207210a0b7b0a772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_5_gram90_run0 : Option (Grid 12) := box30328_5_gram90_run0Rows.map Grid.ofRows
private theorem box30328_5_gram90_run0_eq : (box30328_5_gram88_right.bind (run row30328Orientation.signs 13 0x50a770a5a075a072a051a1207210a0b7b0a772b5b2a571a5ba75)) = box30328_5_gram90_run0 := by decide +kernel

private theorem box30328_5_gram90_run : box30328_5_gram88_right.bind (run row30328Orientation.signs 13 0x50a770a5a075a072a051a1207210a0b7b0a772b5b2a571a5ba75) = box30328_5_gram90_run0 :=
  box30328_5_gram90_run0_eq

def box30328_5_gram90 : Tree 12 := .close 13 0x50a770a5a075a072a051a1207210a0b7b0a772b5b2a571a5ba75
private theorem box30328_5_gram90_checked : box30328_5_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram88_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram90_run (by decide +kernel)

def box30328_5_gram88 : Tree 12 := .split 0 0x0 5 7 (-182148929108199) box30328_5_gram89 box30328_5_gram90
private theorem box30328_5_gram88_checked : box30328_5_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram87_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram88_run box30328_5_gram88_left_eq box30328_5_gram88_right_eq box30328_5_gram89_checked box30328_5_gram90_checked

private def box30328_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram87_right.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07230))).map Grid.toRows)
private def box30328_5_gram91_run0 : Option (Grid 12) := box30328_5_gram91_run0Rows.map Grid.ofRows
private theorem box30328_5_gram91_run0_eq : (box30328_5_gram87_right.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07230)) = box30328_5_gram91_run0 := by decide +kernel

private theorem box30328_5_gram91_run : box30328_5_gram87_right.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07230) = box30328_5_gram91_run0 :=
  box30328_5_gram91_run0_eq

private def box30328_5_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram91_run0 0 0 5 7 (-182148929108199) false).map Grid.toRows)
private def box30328_5_gram91_left : Option (Grid 12) := box30328_5_gram91_leftRows.map Grid.ofRows
private theorem box30328_5_gram91_left_eq : splitChild? row30328Orientation.signs box30328_5_gram91_run0 0 0 5 7 (-182148929108199) false = box30328_5_gram91_left := by decide +kernel

private def box30328_5_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram91_run0 0 0 5 7 (-182148929108199) true).map Grid.toRows)
private def box30328_5_gram91_right : Option (Grid 12) := box30328_5_gram91_rightRows.map Grid.ofRows
private theorem box30328_5_gram91_right_eq : splitChild? row30328Orientation.signs box30328_5_gram91_run0 0 0 5 7 (-182148929108199) true = box30328_5_gram91_right := by decide +kernel

private def box30328_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram91_left.bind (run row30328Orientation.signs 30 0x43b8b370b31031b772b571a5b073a051a1b071b0b3a072a0a370a0b5b052a051a1b0b2a0b073b3a0a370a0b571a5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram92_run0 : Option (Grid 12) := box30328_5_gram92_run0Rows.map Grid.ofRows
private theorem box30328_5_gram92_run0_eq : (box30328_5_gram91_left.bind (run row30328Orientation.signs 30 0x43b8b370b31031b772b571a5b073a051a1b071b0b3a072a0a370a0b5b052a051a1b0b2a0b073b3a0a370a0b571a5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_5_gram92_run0 := by decide +kernel

private theorem box30328_5_gram92_run : box30328_5_gram91_left.bind (run row30328Orientation.signs 30 0x43b8b370b31031b772b571a5b073a051a1b071b0b3a072a0a370a0b5b052a051a1b0b2a0b073b3a0a370a0b571a5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_5_gram92_run0 :=
  box30328_5_gram92_run0_eq

private def box30328_5_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram92_run0 0 0 0 7 (98805576993544) false).map Grid.toRows)
private def box30328_5_gram92_left : Option (Grid 12) := box30328_5_gram92_leftRows.map Grid.ofRows
private theorem box30328_5_gram92_left_eq : splitChild? row30328Orientation.signs box30328_5_gram92_run0 0 0 0 7 (98805576993544) false = box30328_5_gram92_left := by decide +kernel

private def box30328_5_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram92_run0 0 0 0 7 (98805576993544) true).map Grid.toRows)
private def box30328_5_gram92_right : Option (Grid 12) := box30328_5_gram92_rightRows.map Grid.ofRows
private theorem box30328_5_gram92_right_eq : splitChild? row30328Orientation.signs box30328_5_gram92_run0 0 0 0 7 (98805576993544) true = box30328_5_gram92_right := by decide +kernel

private def box30328_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram92_left.bind (run row30328Orientation.signs 32 0x634164314321421064a942a940a963b843b892769076b483865397a243a290a2a43265b072a042a963b89276a25397a2a372a0726072a43272a086ba53b792a64296a853a253a672a37263726172a072a6b065a072a0ba70a670b3704210321053b792a6b073a07260724031b3703170))).map Grid.toRows)
private def box30328_5_gram93_run0 : Option (Grid 12) := box30328_5_gram93_run0Rows.map Grid.ofRows
private theorem box30328_5_gram93_run0_eq : (box30328_5_gram92_left.bind (run row30328Orientation.signs 32 0x634164314321421064a942a940a963b843b892769076b483865397a243a290a2a43265b072a042a963b89276a25397a2a372a0726072a43272a086ba53b792a64296a853a253a672a37263726172a072a6b065a072a0ba70a670b3704210321053b792a6b073a07260724031b3703170)) = box30328_5_gram93_run0 := by decide +kernel

private def box30328_5_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram93_run0.bind (run row30328Orientation.signs 24 0x634164314321421064a942a940a963b843b892769076b483865397a243a290a2a43265b072a042a963b89276a25397a2))).map Grid.toRows)
private def box30328_5_gram93_run32 : Option (Grid 12) := box30328_5_gram93_run32Rows.map Grid.ofRows
private theorem box30328_5_gram93_run32_eq : (box30328_5_gram93_run0.bind (run row30328Orientation.signs 24 0x634164314321421064a942a940a963b843b892769076b483865397a243a290a2a43265b072a042a963b89276a25397a2)) = box30328_5_gram93_run32 := by decide +kernel

private theorem box30328_5_gram93_run : box30328_5_gram92_left.bind (run row30328Orientation.signs 56 0x634164314321421064a942a940a963b843b892769076b483865397a243a290a2a43265b072a042a963b89276a25397a2a372a0726072a43272a086ba53b792a64296a853a253a672a37263726172a072a6b065a072a0ba70a670b3704210321053b792a6b073a07260724031b3703170) = box30328_5_gram93_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x634164314321421064a942a940a963b843b892769076b483865397a243a290a2a43265b072a042a963b89276a25397a2a372a0726072a43272a086ba53b792a64296a853a253a672a37263726172a072a6b065a072a0ba70a670b3704210321053b792a6b073a07260724031b3703170 box30328_5_gram93_run0_eq (box30328_5_gram93_run32_eq)

def box30328_5_gram93 : Tree 12 := .close 56 0x634164314321421064a942a940a963b843b892769076b483865397a243a290a2a43265b072a042a963b89276a25397a2a372a0726072a43272a086ba53b792a64296a853a253a672a37263726172a072a6b065a072a0ba70a670b3704210321053b792a6b073a07260724031b3703170
private theorem box30328_5_gram93_checked : box30328_5_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram92_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram93_run (by decide +kernel)

private def box30328_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram92_right.bind (run row30328Orientation.signs 26 0x7063605263b86583865365b086ba63b88673a85365a263a2a37263726072a6b072a0321053b787b3b073a0726072b37031707230))).map Grid.toRows)
private def box30328_5_gram94_run0 : Option (Grid 12) := box30328_5_gram94_run0Rows.map Grid.ofRows
private theorem box30328_5_gram94_run0_eq : (box30328_5_gram92_right.bind (run row30328Orientation.signs 26 0x7063605263b86583865365b086ba63b88673a85365a263a2a37263726072a6b072a0321053b787b3b073a0726072b37031707230)) = box30328_5_gram94_run0 := by decide +kernel

private theorem box30328_5_gram94_run : box30328_5_gram92_right.bind (run row30328Orientation.signs 26 0x7063605263b86583865365b086ba63b88673a85365a263a2a37263726072a6b072a0321053b787b3b073a0726072b37031707230) = box30328_5_gram94_run0 :=
  box30328_5_gram94_run0_eq

def box30328_5_gram94 : Tree 12 := .close 26 0x7063605263b86583865365b086ba63b88673a85365a263a2a37263726072a6b072a0321053b787b3b073a0726072b37031707230
private theorem box30328_5_gram94_checked : box30328_5_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram92_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram94_run (by decide +kernel)

def box30328_5_gram92 : Tree 12 := .split 30 0x43b8b370b31031b772b571a5b073a051a1b071b0b3a072a0a370a0b5b052a051a1b0b2a0b073b3a0a370a0b571a5b0a5b052a051a8b5a1b5b2a5ba75 0 7 (98805576993544) box30328_5_gram93 box30328_5_gram94
private theorem box30328_5_gram92_checked : box30328_5_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram91_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram92_run box30328_5_gram92_left_eq box30328_5_gram92_right_eq box30328_5_gram93_checked box30328_5_gram94_checked

private def box30328_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram91_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b0b2a072a063b886738753a253a3726372a0726072b07171b065a072a0a6705320321053b787b3a0726072b3703170b31031b772b571a5b073b052b271a051a1b071b0b3a071a5b073b3a2a372a172a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram95_run0 : Option (Grid 12) := box30328_5_gram95_run0Rows.map Grid.ofRows
private theorem box30328_5_gram95_run0_eq : (box30328_5_gram91_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b0b2a072a063b886738753a253a3726372a0726072b07171b065a072a0a6705320321053b787b3a0726072b3703170b31031b772b571a5b073b052b271a051a1b071b0b3a071a5b073b3a2a372a172a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75)) = box30328_5_gram95_run0 := by decide +kernel

private def box30328_5_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram95_run0.bind (run row30328Orientation.signs 30 0x327676b572b56385b26565838653637265b0b2a072a063b886738753a253a3726372a0726072b07171b065a072a0a6705320321053b787b3a0726072))).map Grid.toRows)
private def box30328_5_gram95_run32 : Option (Grid 12) := box30328_5_gram95_run32Rows.map Grid.ofRows
private theorem box30328_5_gram95_run32_eq : (box30328_5_gram95_run0.bind (run row30328Orientation.signs 30 0x327676b572b56385b26565838653637265b0b2a072a063b886738753a253a3726372a0726072b07171b065a072a0a6705320321053b787b3a0726072)) = box30328_5_gram95_run32 := by decide +kernel

private theorem box30328_5_gram95_run : box30328_5_gram91_right.bind (run row30328Orientation.signs 62 0x327676b572b56385b26565838653637265b0b2a072a063b886738753a253a3726372a0726072b07171b065a072a0a6705320321053b787b3a0726072b3703170b31031b772b571a5b073b052b271a051a1b071b0b3a071a5b073b3a2a372a172a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75) = box30328_5_gram95_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x327676b572b56385b26565838653637265b0b2a072a063b886738753a253a3726372a0726072b07171b065a072a0a6705320321053b787b3a0726072b3703170b31031b772b571a5b073b052b271a051a1b071b0b3a071a5b073b3a2a372a172a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75 box30328_5_gram95_run0_eq (box30328_5_gram95_run32_eq)

def box30328_5_gram95 : Tree 12 := .close 62 0x327676b572b56385b26565838653637265b0b2a072a063b886738753a253a3726372a0726072b07171b065a072a0a6705320321053b787b3a0726072b3703170b31031b772b571a5b073b052b271a051a1b071b0b3a071a5b073b3a2a372a172a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75
private theorem box30328_5_gram95_checked : box30328_5_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram91_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram95_run (by decide +kernel)

def box30328_5_gram91 : Tree 12 := .split 6 0x72a0a07272a0a07272a07230 5 7 (-182148929108199) box30328_5_gram92 box30328_5_gram95
private theorem box30328_5_gram91_checked : box30328_5_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram87_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram91_run box30328_5_gram91_left_eq box30328_5_gram91_right_eq box30328_5_gram92_checked box30328_5_gram95_checked

def box30328_5_gram87 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (87017731008459) box30328_5_gram88 box30328_5_gram91
private theorem box30328_5_gram87_checked : box30328_5_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram86_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram87_run box30328_5_gram87_left_eq box30328_5_gram87_right_eq box30328_5_gram88_checked box30328_5_gram91_checked

private def box30328_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram86_right.bind (run row30328Orientation.signs 6 0x61204210b052a05140512150))).map Grid.toRows)
private def box30328_5_gram96_run0 : Option (Grid 12) := box30328_5_gram96_run0Rows.map Grid.ofRows
private theorem box30328_5_gram96_run0_eq : (box30328_5_gram86_right.bind (run row30328Orientation.signs 6 0x61204210b052a05140512150)) = box30328_5_gram96_run0 := by decide +kernel

private theorem box30328_5_gram96_run : box30328_5_gram86_right.bind (run row30328Orientation.signs 6 0x61204210b052a05140512150) = box30328_5_gram96_run0 :=
  box30328_5_gram96_run0_eq

private def box30328_5_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram96_run0 0 0 0 7 (87017731008459) false).map Grid.toRows)
private def box30328_5_gram96_left : Option (Grid 12) := box30328_5_gram96_leftRows.map Grid.ofRows
private theorem box30328_5_gram96_left_eq : splitChild? row30328Orientation.signs box30328_5_gram96_run0 0 0 0 7 (87017731008459) false = box30328_5_gram96_left := by decide +kernel

private def box30328_5_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram96_run0 0 0 0 7 (87017731008459) true).map Grid.toRows)
private def box30328_5_gram96_right : Option (Grid 12) := box30328_5_gram96_rightRows.map Grid.ofRows
private theorem box30328_5_gram96_right_eq : splitChild? row30328Orientation.signs box30328_5_gram96_run0 0 0 0 7 (87017731008459) true = box30328_5_gram96_right := by decide +kernel

private theorem box30328_5_gram97_run : box30328_5_gram96_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram96_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram96_left

private def box30328_5_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram96_left 0 0 5 7 (-182148929108199) false).map Grid.toRows)
private def box30328_5_gram97_left : Option (Grid 12) := box30328_5_gram97_leftRows.map Grid.ofRows
private theorem box30328_5_gram97_left_eq : splitChild? row30328Orientation.signs box30328_5_gram96_left 0 0 5 7 (-182148929108199) false = box30328_5_gram97_left := by decide +kernel

private def box30328_5_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram96_left 0 0 5 7 (-182148929108199) true).map Grid.toRows)
private def box30328_5_gram97_right : Option (Grid 12) := box30328_5_gram97_rightRows.map Grid.ofRows
private theorem box30328_5_gram97_right_eq : splitChild? row30328Orientation.signs box30328_5_gram96_left 0 0 5 7 (-182148929108199) true = box30328_5_gram97_right := by decide +kernel

private def box30328_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram97_left.bind (run row30328Orientation.signs 32 0x64b0b470b4607460743064a940a6a432a641a1b032a0ba70a46064a942a961a99276a25397a2a672a37291726172a0726072b052a432b071a051a6b0a1b071b0b2a072a032a0ba70531043b853b792a64296927697a2a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba7072b571a5a372a0726072b052b271b071a051a1b071b072a032a0a37071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_5_gram98_run0 : Option (Grid 12) := box30328_5_gram98_run0Rows.map Grid.ofRows
private theorem box30328_5_gram98_run0_eq : (box30328_5_gram97_left.bind (run row30328Orientation.signs 32 0x64b0b470b4607460743064a940a6a432a641a1b032a0ba70a46064a942a961a99276a25397a2a672a37291726172a0726072b052a432b071a051a6b0a1b071b0b2a072a032a0ba70531043b853b792a64296927697a2a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba7072b571a5a372a0726072b052b271b071a051a1b071b072a032a0a37071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75)) = box30328_5_gram98_run0 := by decide +kernel

private def box30328_5_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram98_run0.bind (run row30328Orientation.signs 32 0x64b0b470b4607460743064a940a6a432a641a1b032a0ba70a46064a942a961a99276a25397a2a672a37291726172a0726072b052a432b071a051a6b0a1b071b0b2a072a032a0ba70531043b853b792a64296927697a2a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072b052b271b071a051a6b0a1b071b0b3a072a0))).map Grid.toRows)
private def box30328_5_gram98_run32 : Option (Grid 12) := box30328_5_gram98_run32Rows.map Grid.ofRows
private theorem box30328_5_gram98_run32_eq : (box30328_5_gram98_run0.bind (run row30328Orientation.signs 32 0x64b0b470b4607460743064a940a6a432a641a1b032a0ba70a46064a942a961a99276a25397a2a672a37291726172a0726072b052a432b071a051a6b0a1b071b0b2a072a032a0ba70531043b853b792a64296927697a2a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072b052b271b071a051a6b0a1b071b0b3a072a0)) = box30328_5_gram98_run32 := by decide +kernel

private def box30328_5_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram98_run32.bind (run row30328Orientation.signs 32 0x64b0b470b4607460743064a940a6a432a641a1b032a0ba70a46064a942a961a99276a25397a2a672a37291726172a0726072b052a432b071a051a6b0a1b071b0b2a072a032a0ba70531043b853b792a64296))).map Grid.toRows)
private def box30328_5_gram98_run64 : Option (Grid 12) := box30328_5_gram98_run64Rows.map Grid.ofRows
private theorem box30328_5_gram98_run64_eq : (box30328_5_gram98_run32.bind (run row30328Orientation.signs 32 0x64b0b470b4607460743064a940a6a432a641a1b032a0ba70a46064a942a961a99276a25397a2a672a37291726172a0726072b052a432b071a051a6b0a1b071b0b2a072a032a0ba70531043b853b792a64296)) = box30328_5_gram98_run64 := by decide +kernel

private def box30328_5_gram98_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram98_run64.bind (run row30328Orientation.signs 9 0x64b0b470b4607460743064a940a6a432a641))).map Grid.toRows)
private def box30328_5_gram98_run96 : Option (Grid 12) := box30328_5_gram98_run96Rows.map Grid.ofRows
private theorem box30328_5_gram98_run96_eq : (box30328_5_gram98_run64.bind (run row30328Orientation.signs 9 0x64b0b470b4607460743064a940a6a432a641)) = box30328_5_gram98_run96 := by decide +kernel

private theorem box30328_5_gram98_run : box30328_5_gram97_left.bind (run row30328Orientation.signs 105 0x64b0b470b4607460743064a940a6a432a641a1b032a0ba70a46064a942a961a99276a25397a2a672a37291726172a0726072b052a432b071a051a6b0a1b071b0b2a072a032a0ba70531043b853b792a64296927697a2a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba7072b571a5a372a0726072b052b271b071a051a1b071b072a032a0a37071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75) = box30328_5_gram98_run96 :=
  run_from_eq row30328Orientation.signs 32 73 0x64b0b470b4607460743064a940a6a432a641a1b032a0ba70a46064a942a961a99276a25397a2a672a37291726172a0726072b052a432b071a051a6b0a1b071b0b2a072a032a0ba70531043b853b792a64296927697a2a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba7072b571a5a372a0726072b052b271b071a051a1b071b072a032a0a37071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75 box30328_5_gram98_run0_eq (run_from_eq row30328Orientation.signs 32 41 0x64b0b470b4607460743064a940a6a432a641a1b032a0ba70a46064a942a961a99276a25397a2a672a37291726172a0726072b052a432b071a051a6b0a1b071b0b2a072a032a0ba70531043b853b792a64296927697a2a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072b052b271b071a051a6b0a1b071b0b3a072a0 box30328_5_gram98_run32_eq (run_from_eq row30328Orientation.signs 32 9 0x64b0b470b4607460743064a940a6a432a641a1b032a0ba70a46064a942a961a99276a25397a2a672a37291726172a0726072b052a432b071a051a6b0a1b071b0b2a072a032a0ba70531043b853b792a64296 box30328_5_gram98_run64_eq (box30328_5_gram98_run96_eq)))

def box30328_5_gram98 : Tree 12 := .close 105 0x64b0b470b4607460743064a940a6a432a641a1b032a0ba70a46064a942a961a99276a25397a2a672a37291726172a0726072b052a432b071a051a6b0a1b071b0b2a072a032a0ba70531043b853b792a64296927697a2a372a0726072b052b071a051a6b0a1b071b0b2a072a032a0ba70b370317031b792a6a672a372a0726072b052b271b071a051a6b0a1b071b0b3a072a032a0ba7072b571a5a372a0726072b052b271b071a051a1b071b072a032a0a37071a5b0a5a172a072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75
private theorem box30328_5_gram98_checked : box30328_5_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram97_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram98_run (by decide +kernel)

private def box30328_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram97_right.bind (run row30328Orientation.signs 32 0xb2656583865365726372537286b176b065b061b0b2a072a032a0ba70a270531031b772b5b3a2a372a0726072b271b071a051a1b071b03270b1707210b0a772b571a5a1726172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_5_gram99_run0 : Option (Grid 12) := box30328_5_gram99_run0Rows.map Grid.ofRows
private theorem box30328_5_gram99_run0_eq : (box30328_5_gram97_right.bind (run row30328Orientation.signs 32 0xb2656583865365726372537286b176b065b061b0b2a072a032a0ba70a270531031b772b5b3a2a372a0726072b271b071a051a1b071b03270b1707210b0a772b571a5a1726172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_5_gram99_run0 := by decide +kernel

private def box30328_5_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram99_run0.bind (run row30328Orientation.signs 15 0xb2656583865365726372537286b176b065b061b0b2a072a032a0ba70a270))).map Grid.toRows)
private def box30328_5_gram99_run32 : Option (Grid 12) := box30328_5_gram99_run32Rows.map Grid.ofRows
private theorem box30328_5_gram99_run32_eq : (box30328_5_gram99_run0.bind (run row30328Orientation.signs 15 0xb2656583865365726372537286b176b065b061b0b2a072a032a0ba70a270)) = box30328_5_gram99_run32 := by decide +kernel

private theorem box30328_5_gram99_run : box30328_5_gram97_right.bind (run row30328Orientation.signs 47 0xb2656583865365726372537286b176b065b061b0b2a072a032a0ba70a270531031b772b5b3a2a372a0726072b271b071a051a1b071b03270b1707210b0a772b571a5a1726172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_5_gram99_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0xb2656583865365726372537286b176b065b061b0b2a072a032a0ba70a270531031b772b5b3a2a372a0726072b271b071a051a1b071b03270b1707210b0a772b571a5a1726172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_5_gram99_run0_eq (box30328_5_gram99_run32_eq)

def box30328_5_gram99 : Tree 12 := .close 47 0xb2656583865365726372537286b176b065b061b0b2a072a032a0ba70a270531031b772b5b3a2a372a0726072b271b071a051a1b071b03270b1707210b0a772b571a5a1726172a072b052b271a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_5_gram99_checked : box30328_5_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram97_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram99_run (by decide +kernel)

def box30328_5_gram97 : Tree 12 := .split 0 0x0 5 7 (-182148929108199) box30328_5_gram98 box30328_5_gram99
private theorem box30328_5_gram97_checked : box30328_5_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram96_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram97_run box30328_5_gram97_left_eq box30328_5_gram97_right_eq box30328_5_gram98_checked box30328_5_gram99_checked

private theorem box30328_5_gram100_run : box30328_5_gram96_right.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram96_right :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram96_right

private def box30328_5_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram96_right 0 0 5 7 (-182148929108199) false).map Grid.toRows)
private def box30328_5_gram100_left : Option (Grid 12) := box30328_5_gram100_leftRows.map Grid.ofRows
private theorem box30328_5_gram100_left_eq : splitChild? row30328Orientation.signs box30328_5_gram96_right 0 0 5 7 (-182148929108199) false = box30328_5_gram100_left := by decide +kernel

private def box30328_5_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram96_right 0 0 5 7 (-182148929108199) true).map Grid.toRows)
private def box30328_5_gram100_right : Option (Grid 12) := box30328_5_gram100_rightRows.map Grid.ofRows
private theorem box30328_5_gram100_right_eq : splitChild? row30328Orientation.signs box30328_5_gram96_right 0 0 5 7 (-182148929108199) true = box30328_5_gram100_right := by decide +kernel

private def box30328_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram100_left.bind (run row30328Orientation.signs 32 0xa37232a053b731b772b5a372a1b071b0b2a032a0b370a0b5b073a372b052a051a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a06072b052a051a8b572b5a1b5a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_5_gram101_run0 : Option (Grid 12) := box30328_5_gram101_run0Rows.map Grid.ofRows
private theorem box30328_5_gram101_run0_eq : (box30328_5_gram100_left.bind (run row30328Orientation.signs 32 0xa37232a053b731b772b5a372a1b071b0b2a032a0b370a0b5b073a372b052a051a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a06072b052a051a8b572b5a1b5a0b5b2a5b0a5ba75)) = box30328_5_gram101_run0 := by decide +kernel

private def box30328_5_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram101_run0.bind (run row30328Orientation.signs 8 0xa37232a053b731b772b5a372a1b071b0))).map Grid.toRows)
private def box30328_5_gram101_run32 : Option (Grid 12) := box30328_5_gram101_run32Rows.map Grid.ofRows
private theorem box30328_5_gram101_run32_eq : (box30328_5_gram101_run0.bind (run row30328Orientation.signs 8 0xa37232a053b731b772b5a372a1b071b0)) = box30328_5_gram101_run32 := by decide +kernel

private theorem box30328_5_gram101_run : box30328_5_gram100_left.bind (run row30328Orientation.signs 40 0xa37232a053b731b772b5a372a1b071b0b2a032a0b370a0b5b073a372b052a051a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a06072b052a051a8b572b5a1b5a0b5b2a5b0a5ba75) = box30328_5_gram101_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0xa37232a053b731b772b5a372a1b071b0b2a032a0b370a0b5b073a372b052a051a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a06072b052a051a8b572b5a1b5a0b5b2a5b0a5ba75 box30328_5_gram101_run0_eq (box30328_5_gram101_run32_eq)

private def box30328_5_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram101_run32 0 0 0 5 (145956960933885) false).map Grid.toRows)
private def box30328_5_gram101_left : Option (Grid 12) := box30328_5_gram101_leftRows.map Grid.ofRows
private theorem box30328_5_gram101_left_eq : splitChild? row30328Orientation.signs box30328_5_gram101_run32 0 0 0 5 (145956960933885) false = box30328_5_gram101_left := by decide +kernel

private def box30328_5_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram101_run32 0 0 0 5 (145956960933885) true).map Grid.toRows)
private def box30328_5_gram101_right : Option (Grid 12) := box30328_5_gram101_rightRows.map Grid.ofRows
private theorem box30328_5_gram101_right_eq : splitChild? row30328Orientation.signs box30328_5_gram101_run32 0 0 0 5 (145956960933885) true = box30328_5_gram101_right := by decide +kernel

private def box30328_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram101_left.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728732a63232a063b882b68653a25397a2b2a072a032a063b853b792a6a253a3726372a6b065b0b3a072a032a086ba53b7a853a253a672a3726052a6b065b0b3a072a032a053b7a253a372605265b0b3a032a053b765b2a372605265b071b0b2a072a032a0b370ba50a0b5a372b052a05132a02150))).map Grid.toRows)
private def box30328_5_gram102_run0 : Option (Grid 12) := box30328_5_gram102_run0Rows.map Grid.ofRows
private theorem box30328_5_gram102_run0_eq : (box30328_5_gram101_left.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728732a63232a063b882b68653a25397a2b2a072a032a063b853b792a6a253a3726372a6b065b0b3a072a032a086ba53b7a853a253a672a3726052a6b065b0b3a072a032a053b7a253a372605265b0b3a032a053b765b2a372605265b071b0b2a072a032a0b370ba50a0b5a372b052a05132a02150)) = box30328_5_gram102_run0 := by decide +kernel

private def box30328_5_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram102_run0.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728732a63232a063b882b68653a25397a2b2a072a032a063b853b792a6a253a3726372a6b065b0b3a072a032a086ba53b7a853a253))).map Grid.toRows)
private def box30328_5_gram102_run32 : Option (Grid 12) := box30328_5_gram102_run32Rows.map Grid.ofRows
private theorem box30328_5_gram102_run32_eq : (box30328_5_gram102_run0.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728732a63232a063b882b68653a25397a2b2a072a032a063b853b792a6a253a3726372a6b065b0b3a072a032a086ba53b7a853a253)) = box30328_5_gram102_run32 := by decide +kernel

private theorem box30328_5_gram102_run : box30328_5_gram101_left.bind (run row30328Orientation.signs 64 0x61a9918498729172817261728732a63232a063b882b68653a25397a2b2a072a032a063b853b792a6a253a3726372a6b065b0b3a072a032a086ba53b7a853a253a672a3726052a6b065b0b3a072a032a053b7a253a372605265b0b3a032a053b765b2a372605265b071b0b2a072a032a0b370ba50a0b5a372b052a05132a02150) = box30328_5_gram102_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x61a9918498729172817261728732a63232a063b882b68653a25397a2b2a072a032a063b853b792a6a253a3726372a6b065b0b3a072a032a086ba53b7a853a253a672a3726052a6b065b0b3a072a032a053b7a253a372605265b0b3a032a053b765b2a372605265b071b0b2a072a032a0b370ba50a0b5a372b052a05132a02150 box30328_5_gram102_run0_eq (box30328_5_gram102_run32_eq)

def box30328_5_gram102 : Tree 12 := .close 64 0x61a9918498729172817261728732a63232a063b882b68653a25397a2b2a072a032a063b853b792a6a253a3726372a6b065b0b3a072a032a086ba53b7a853a253a672a3726052a6b065b0b3a072a032a053b7a253a372605265b0b3a032a053b765b2a372605265b071b0b2a072a032a0b370ba50a0b5a372b052a05132a02150
private theorem box30328_5_gram102_checked : box30328_5_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram101_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram102_run (by decide +kernel)

private def box30328_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram101_right.bind (run row30328Orientation.signs 32 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b3a0b2a032a0ba50823053b772b5a0b5b0a58073a8538753a25365b2a372b05260526571a05165b0a1b061b0b2a032a0b3705310a0b5b0a5a672a3726172b0526052b271a05165b032a03170725071502150))).map Grid.toRows)
private def box30328_5_gram103_run0 : Option (Grid 12) := box30328_5_gram103_run0Rows.map Grid.ofRows
private theorem box30328_5_gram103_run0_eq : (box30328_5_gram101_right.bind (run row30328Orientation.signs 32 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b3a0b2a032a0ba50823053b772b5a0b5b0a58073a8538753a25365b2a372b05260526571a05165b0a1b061b0b2a032a0b3705310a0b5b0a5a672a3726172b0526052b271a05165b032a03170725071502150)) = box30328_5_gram103_run0 := by decide +kernel

private def box30328_5_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram103_run0.bind (run row30328Orientation.signs 32 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b3a0b2a032a0ba50823053b772b5a0b5b0a5))).map Grid.toRows)
private def box30328_5_gram103_run32 : Option (Grid 12) := box30328_5_gram103_run32Rows.map Grid.ofRows
private theorem box30328_5_gram103_run32_eq : (box30328_5_gram103_run0.bind (run row30328Orientation.signs 32 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b3a0b2a032a0ba50823053b772b5a0b5b0a5)) = box30328_5_gram103_run32 := by decide +kernel

private def box30328_5_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram103_run32.bind (run row30328Orientation.signs 8 0x652060b880b6b0a565838073865365b2))).map Grid.toRows)
private def box30328_5_gram103_run64 : Option (Grid 12) := box30328_5_gram103_run64Rows.map Grid.ofRows
private theorem box30328_5_gram103_run64_eq : (box30328_5_gram103_run32.bind (run row30328Orientation.signs 8 0x652060b880b6b0a565838073865365b2)) = box30328_5_gram103_run64 := by decide +kernel

private theorem box30328_5_gram103_run : box30328_5_gram101_right.bind (run row30328Orientation.signs 72 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b3a0b2a032a0ba50823053b772b5a0b5b0a58073a8538753a25365b2a372b05260526571a05165b0a1b061b0b2a032a0b3705310a0b5b0a5a672a3726172b0526052b271a05165b032a03170725071502150) = box30328_5_gram103_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b3a0b2a032a0ba50823053b772b5a0b5b0a58073a8538753a25365b2a372b05260526571a05165b0a1b061b0b2a032a0b3705310a0b5b0a5a672a3726172b0526052b271a05165b032a03170725071502150 box30328_5_gram103_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b3a0b2a032a0ba50823053b772b5a0b5b0a5 box30328_5_gram103_run32_eq (box30328_5_gram103_run64_eq))

def box30328_5_gram103 : Tree 12 := .close 72 0x652060b880b6b0a565838073865365b263728762b052605265b086a0b2a032a063b853b782b672b5a0b5a853a2538253a372b0526052a05165b0a1b086a0b3a0b2a032a0ba50823053b772b5a0b5b0a58073a8538753a25365b2a372b05260526571a05165b0a1b061b0b2a032a0b3705310a0b5b0a5a672a3726172b0526052b271a05165b032a03170725071502150
private theorem box30328_5_gram103_checked : box30328_5_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram101_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram103_run (by decide +kernel)

def box30328_5_gram101 : Tree 12 := .split 40 0xa37232a053b731b772b5a372a1b071b0b2a032a0b370a0b5b073a372b052a051a1b0b3a0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a06072b052a051a8b572b5a1b5a0b5b2a5b0a5ba75 0 5 (145956960933885) box30328_5_gram102 box30328_5_gram103
private theorem box30328_5_gram101_checked : box30328_5_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram100_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram101_run box30328_5_gram101_left_eq box30328_5_gram101_right_eq box30328_5_gram102_checked box30328_5_gram103_checked

private def box30328_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram100_right.bind (run row30328Orientation.signs 32 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a072a032a064a942a9a25397a2a372a0726072b052a432a051b2a072a032a042a943b853b792a6a253a372a172a072a432a051a6b0b3a072a032a043b853b74296a253a672a372a172a0726072b052a051a1b071b0b3a0b2a072a032a064a953b792a6a253a372a072b052a432a051a6b0a1b0b3a0b2a072a032a043b853b74296a253a372a0726072b052b3a0b2a072a032a053b792a6a372a072b052a051a6b0a1b0b2a072a032a0b370b073a672a372a0726072b05274b1b271a051a1b071b0b3a072a032a072b571a5a372a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram104_run0 : Option (Grid 12) := box30328_5_gram104_run0Rows.map Grid.ofRows
private theorem box30328_5_gram104_run0_eq : (box30328_5_gram100_right.bind (run row30328Orientation.signs 32 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a072a032a064a942a9a25397a2a372a0726072b052a432a051b2a072a032a042a943b853b792a6a253a372a172a072a432a051a6b0b3a072a032a043b853b74296a253a672a372a172a0726072b052a051a1b071b0b3a0b2a072a032a064a953b792a6a253a372a072b052a432a051a6b0a1b0b3a0b2a072a032a043b853b74296a253a372a0726072b052b3a0b2a072a032a053b792a6a372a072b052a051a6b0a1b0b2a072a032a0b370b073a672a372a0726072b05274b1b271a051a1b071b0b3a072a032a072b571a5a372a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_5_gram104_run0 := by decide +kernel

private def box30328_5_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram104_run0.bind (run row30328Orientation.signs 32 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a072a032a064a942a9a25397a2a372a0726072b052a432a051b2a072a032a042a943b853b792a6a253a372a172a072a432a051a6b0b3a072a032a043b853b74296a253a672a372a172a0726072b052a051a1b071b0b3a0b2a072a032a064a953b792a6a253a372a072b052a432a051a6b0a1b0b3a0b2a072a032a043b853b74296a253a372a0726072b052b3a0b2a072a032a053b792a6a372a072b052a051a6b0a1b0b2a072a032a0b370b073a672a372a0726072b05274b1b271a051a1b071b0))).map Grid.toRows)
private def box30328_5_gram104_run32 : Option (Grid 12) := box30328_5_gram104_run32Rows.map Grid.ofRows
private theorem box30328_5_gram104_run32_eq : (box30328_5_gram104_run0.bind (run row30328Orientation.signs 32 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a072a032a064a942a9a25397a2a372a0726072b052a432a051b2a072a032a042a943b853b792a6a253a372a172a072a432a051a6b0b3a072a032a043b853b74296a253a672a372a172a0726072b052a051a1b071b0b3a0b2a072a032a064a953b792a6a253a372a072b052a432a051a6b0a1b0b3a0b2a072a032a043b853b74296a253a372a0726072b052b3a0b2a072a032a053b792a6a372a072b052a051a6b0a1b0b2a072a032a0b370b073a672a372a0726072b05274b1b271a051a1b071b0)) = box30328_5_gram104_run32 := by decide +kernel

private def box30328_5_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram104_run32.bind (run row30328Orientation.signs 32 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a072a032a064a942a9a25397a2a372a0726072b052a432a051b2a072a032a042a943b853b792a6a253a372a172a072a432a051a6b0b3a072a032a043b853b74296a253a672a372a172a0726072b052a051a1b071b0b3a0b2a072a032a064a953b792a6a253a372a072b052a432a051a6b0a1b0b3a0b2a072a032a043b853b74296))).map Grid.toRows)
private def box30328_5_gram104_run64 : Option (Grid 12) := box30328_5_gram104_run64Rows.map Grid.ofRows
private theorem box30328_5_gram104_run64_eq : (box30328_5_gram104_run32.bind (run row30328Orientation.signs 32 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a072a032a064a942a9a25397a2a372a0726072b052a432a051b2a072a032a042a943b853b792a6a253a372a172a072a432a051a6b0b3a072a032a043b853b74296a253a672a372a172a0726072b052a051a1b071b0b3a0b2a072a032a064a953b792a6a253a372a072b052a432a051a6b0a1b0b3a0b2a072a032a043b853b74296)) = box30328_5_gram104_run64 := by decide +kernel

private def box30328_5_gram104_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram104_run64.bind (run row30328Orientation.signs 32 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a072a032a064a942a9a25397a2a372a0726072b052a432a051b2a072a032a042a943b853b792a6a253a372a172a072a432a051a6b0b3a072a032a043b853b74296))).map Grid.toRows)
private def box30328_5_gram104_run96 : Option (Grid 12) := box30328_5_gram104_run96Rows.map Grid.ofRows
private theorem box30328_5_gram104_run96_eq : (box30328_5_gram104_run64.bind (run row30328Orientation.signs 32 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a072a032a064a942a9a25397a2a372a0726072b052a432a051b2a072a032a042a943b853b792a6a253a372a172a072a432a051a6b0b3a072a032a043b853b74296)) = box30328_5_gram104_run96 := by decide +kernel

private def box30328_5_gram104_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram104_run96.bind (run row30328Orientation.signs 16 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a0))).map Grid.toRows)
private def box30328_5_gram104_run128 : Option (Grid 12) := box30328_5_gram104_run128Rows.map Grid.ofRows
private theorem box30328_5_gram104_run128_eq : (box30328_5_gram104_run96.bind (run row30328Orientation.signs 16 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a0)) = box30328_5_gram104_run128 := by decide +kernel

private theorem box30328_5_gram104_run : box30328_5_gram100_right.bind (run row30328Orientation.signs 144 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a072a032a064a942a9a25397a2a372a0726072b052a432a051b2a072a032a042a943b853b792a6a253a372a172a072a432a051a6b0b3a072a032a043b853b74296a253a672a372a172a0726072b052a051a1b071b0b3a0b2a072a032a064a953b792a6a253a372a072b052a432a051a6b0a1b0b3a0b2a072a032a043b853b74296a253a372a0726072b052b3a0b2a072a032a053b792a6a372a072b052a051a6b0a1b0b2a072a032a0b370b073a672a372a0726072b05274b1b271a051a1b071b0b3a072a032a072b571a5a372a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_5_gram104_run128 :=
  run_from_eq row30328Orientation.signs 32 112 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a072a032a064a942a9a25397a2a372a0726072b052a432a051b2a072a032a042a943b853b792a6a253a372a172a072a432a051a6b0b3a072a032a043b853b74296a253a672a372a172a0726072b052a051a1b071b0b3a0b2a072a032a064a953b792a6a253a372a072b052a432a051a6b0a1b0b3a0b2a072a032a043b853b74296a253a372a0726072b052b3a0b2a072a032a053b792a6a372a072b052a051a6b0a1b0b2a072a032a0b370b073a672a372a0726072b05274b1b271a051a1b071b0b3a072a032a072b571a5a372a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_5_gram104_run0_eq (run_from_eq row30328Orientation.signs 32 80 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a072a032a064a942a9a25397a2a372a0726072b052a432a051b2a072a032a042a943b853b792a6a253a372a172a072a432a051a6b0b3a072a032a043b853b74296a253a672a372a172a0726072b052a051a1b071b0b3a0b2a072a032a064a953b792a6a253a372a072b052a432a051a6b0a1b0b3a0b2a072a032a043b853b74296a253a372a0726072b052b3a0b2a072a032a053b792a6a372a072b052a051a6b0a1b0b2a072a032a0b370b073a672a372a0726072b05274b1b271a051a1b071b0 box30328_5_gram104_run32_eq (run_from_eq row30328Orientation.signs 32 48 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a072a032a064a942a9a25397a2a372a0726072b052a432a051b2a072a032a042a943b853b792a6a253a372a172a072a432a051a6b0b3a072a032a043b853b74296a253a672a372a172a0726072b052a051a1b071b0b3a0b2a072a032a064a953b792a6a253a372a072b052a432a051a6b0a1b0b3a0b2a072a032a043b853b74296 box30328_5_gram104_run64_eq (run_from_eq row30328Orientation.signs 32 16 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a072a032a064a942a9a25397a2a372a0726072b052a432a051b2a072a032a042a943b853b792a6a253a372a172a072a432a051a6b0b3a072a032a043b853b74296 box30328_5_gram104_run96_eq (box30328_5_gram104_run128_eq))))

private def box30328_5_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram104_run128 0 0 0 5 (145956960933885) false).map Grid.toRows)
private def box30328_5_gram104_left : Option (Grid 12) := box30328_5_gram104_leftRows.map Grid.ofRows
private theorem box30328_5_gram104_left_eq : splitChild? row30328Orientation.signs box30328_5_gram104_run128 0 0 0 5 (145956960933885) false = box30328_5_gram104_left := by decide +kernel

private def box30328_5_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram104_run128 0 0 0 5 (145956960933885) true).map Grid.toRows)
private def box30328_5_gram104_right : Option (Grid 12) := box30328_5_gram104_rightRows.map Grid.ofRows
private theorem box30328_5_gram104_right_eq : splitChild? row30328Orientation.signs box30328_5_gram104_run128 0 0 0 5 (145956960933885) true = box30328_5_gram104_right := by decide +kernel

private def box30328_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram104_left.bind (run row30328Orientation.signs 3 0x74a274617460))).map Grid.toRows)
private def box30328_5_gram105_run0 : Option (Grid 12) := box30328_5_gram105_run0Rows.map Grid.ofRows
private theorem box30328_5_gram105_run0_eq : (box30328_5_gram104_left.bind (run row30328Orientation.signs 3 0x74a274617460)) = box30328_5_gram105_run0 := by decide +kernel

private theorem box30328_5_gram105_run : box30328_5_gram104_left.bind (run row30328Orientation.signs 3 0x74a274617460) = box30328_5_gram105_run0 :=
  box30328_5_gram105_run0_eq

def box30328_5_gram105 : Tree 12 := .close 3 0x74a274617460
private theorem box30328_5_gram105_checked : box30328_5_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram104_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram105_run (by decide +kernel)

private def box30328_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram104_right.bind (run row30328Orientation.signs 10 0x9742743242b1b471b2714271746171b074602150))).map Grid.toRows)
private def box30328_5_gram106_run0 : Option (Grid 12) := box30328_5_gram106_run0Rows.map Grid.ofRows
private theorem box30328_5_gram106_run0_eq : (box30328_5_gram104_right.bind (run row30328Orientation.signs 10 0x9742743242b1b471b2714271746171b074602150)) = box30328_5_gram106_run0 := by decide +kernel

private theorem box30328_5_gram106_run : box30328_5_gram104_right.bind (run row30328Orientation.signs 10 0x9742743242b1b471b2714271746171b074602150) = box30328_5_gram106_run0 :=
  box30328_5_gram106_run0_eq

def box30328_5_gram106 : Tree 12 := .close 10 0x9742743242b1b471b2714271746171b074602150
private theorem box30328_5_gram106_checked : box30328_5_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram104_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram106_run (by decide +kernel)

def box30328_5_gram104 : Tree 12 := .split 144 0x64a942a961a940a674a243a2a17291726172a0726072b052a432a6b071b0b2a072a032a064a942a9a25397a2a372a0726072b052a432a051b2a072a032a042a943b853b792a6a253a372a172a072a432a051a6b0b3a072a032a043b853b74296a253a672a372a172a0726072b052a051a1b071b0b3a0b2a072a032a064a953b792a6a253a372a072b052a432a051a6b0a1b0b3a0b2a072a032a043b853b74296a253a372a0726072b052b3a0b2a072a032a053b792a6a372a072b052a051a6b0a1b0b2a072a032a0b370b073a672a372a0726072b05274b1b271a051a1b071b0b3a072a032a072b571a5a372a072b052b271b071a051a1b071b072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (145956960933885) box30328_5_gram105 box30328_5_gram106
private theorem box30328_5_gram104_checked : box30328_5_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram100_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram104_run box30328_5_gram104_left_eq box30328_5_gram104_right_eq box30328_5_gram105_checked box30328_5_gram106_checked

def box30328_5_gram100 : Tree 12 := .split 0 0x0 5 7 (-182148929108199) box30328_5_gram101 box30328_5_gram104
private theorem box30328_5_gram100_checked : box30328_5_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram96_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram100_run box30328_5_gram100_left_eq box30328_5_gram100_right_eq box30328_5_gram101_checked box30328_5_gram104_checked

def box30328_5_gram96 : Tree 12 := .split 6 0x61204210b052a05140512150 0 7 (87017731008459) box30328_5_gram97 box30328_5_gram100
private theorem box30328_5_gram96_checked : box30328_5_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram86_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram96_run box30328_5_gram96_left_eq box30328_5_gram96_right_eq box30328_5_gram97_checked box30328_5_gram100_checked

def box30328_5_gram86 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (134169114948800) box30328_5_gram87 box30328_5_gram96
theorem box30328_5_gram86_checked : box30328_5_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram85_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram86_run box30328_5_gram86_left_eq box30328_5_gram86_right_eq box30328_5_gram87_checked box30328_5_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
