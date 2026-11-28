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
private theorem box30328_11_gram109_run : box30328_11_gram108_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram108_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram108_left

private def box30328_11_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram108_left 0 0 0 5 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram109_left : Option (Grid 12) := box30328_11_gram109_leftRows.map Grid.ofRows
private theorem box30328_11_gram109_left_eq : splitChild? row30328Orientation.signs box30328_11_gram108_left 0 0 0 5 (136074157382387) false = box30328_11_gram109_left := by decide +kernel

private def box30328_11_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram108_left 0 0 0 5 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram109_right : Option (Grid 12) := box30328_11_gram109_rightRows.map Grid.ofRows
private theorem box30328_11_gram109_right_eq : splitChild? row30328Orientation.signs box30328_11_gram108_left 0 0 0 5 (136074157382387) true = box30328_11_gram109_right := by decide +kernel

private def box30328_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram109_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_11_gram110_run0 : Option (Grid 12) := box30328_11_gram110_run0Rows.map Grid.ofRows
private theorem box30328_11_gram110_run0_eq : (box30328_11_gram109_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_11_gram110_run0 := by decide +kernel

private theorem box30328_11_gram110_run : box30328_11_gram109_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_11_gram110_run0 :=
  box30328_11_gram110_run0_eq

private def box30328_11_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram110_run0 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram110_left : Option (Grid 12) := box30328_11_gram110_leftRows.map Grid.ofRows
private theorem box30328_11_gram110_left_eq : splitChild? row30328Orientation.signs box30328_11_gram110_run0 0 0 5 7 (-183854079001750) false = box30328_11_gram110_left := by decide +kernel

private def box30328_11_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram110_run0 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram110_right : Option (Grid 12) := box30328_11_gram110_rightRows.map Grid.ofRows
private theorem box30328_11_gram110_right_eq : splitChild? row30328Orientation.signs box30328_11_gram110_run0 0 0 5 7 (-183854079001750) true = box30328_11_gram110_right := by decide +kernel

private def box30328_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram110_left.bind (run row30328Orientation.signs 32 0x61a99184987291728172873232a0827687658653825397a2a3728732653232a063b882b692a68653a672a37263726172a072a6b065b0b2a032a063b886baa853a37253b76072b071a6b071b072a032a0ba70b370a8b5a372a0726072b07171b0b3a072a032a0ba7072b571a5b073a072b052b271a051b3a072a0a370a12071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram111_run0 : Option (Grid 12) := box30328_11_gram111_run0Rows.map Grid.ofRows
private theorem box30328_11_gram111_run0_eq : (box30328_11_gram110_left.bind (run row30328Orientation.signs 32 0x61a99184987291728172873232a0827687658653825397a2a3728732653232a063b882b692a68653a672a37263726172a072a6b065b0b2a032a063b886baa853a37253b76072b071a6b071b072a032a0ba70b370a8b5a372a0726072b07171b0b3a072a032a0ba7072b571a5b073a072b052b271a051b3a072a0a370a12071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_11_gram111_run0 := by decide +kernel

private def box30328_11_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram111_run0.bind (run row30328Orientation.signs 32 0x61a99184987291728172873232a0827687658653825397a2a3728732653232a063b882b692a68653a672a37263726172a072a6b065b0b2a032a063b886baa853a37253b76072b071a6b071b072a032a0))).map Grid.toRows)
private def box30328_11_gram111_run32 : Option (Grid 12) := box30328_11_gram111_run32Rows.map Grid.ofRows
private theorem box30328_11_gram111_run32_eq : (box30328_11_gram111_run0.bind (run row30328Orientation.signs 32 0x61a99184987291728172873232a0827687658653825397a2a3728732653232a063b882b692a68653a672a37263726172a072a6b065b0b2a032a063b886baa853a37253b76072b071a6b071b072a032a0)) = box30328_11_gram111_run32 := by decide +kernel

private def box30328_11_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram111_run32.bind (run row30328Orientation.signs 8 0x61a99184987291728172873232a08276))).map Grid.toRows)
private def box30328_11_gram111_run64 : Option (Grid 12) := box30328_11_gram111_run64Rows.map Grid.ofRows
private theorem box30328_11_gram111_run64_eq : (box30328_11_gram111_run32.bind (run row30328Orientation.signs 8 0x61a99184987291728172873232a08276)) = box30328_11_gram111_run64 := by decide +kernel

private theorem box30328_11_gram111_run : box30328_11_gram110_left.bind (run row30328Orientation.signs 72 0x61a99184987291728172873232a0827687658653825397a2a3728732653232a063b882b692a68653a672a37263726172a072a6b065b0b2a032a063b886baa853a37253b76072b071a6b071b072a032a0ba70b370a8b5a372a0726072b07171b0b3a072a032a0ba7072b571a5b073a072b052b271a051b3a072a0a370a12071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_11_gram111_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x61a99184987291728172873232a0827687658653825397a2a3728732653232a063b882b692a68653a672a37263726172a072a6b065b0b2a032a063b886baa853a37253b76072b071a6b071b072a032a0ba70b370a8b5a372a0726072b07171b0b3a072a032a0ba7072b571a5b073a072b052b271a051b3a072a0a370a12071a5b0a5a072b052a05172b5a1b5b2a5ba75 box30328_11_gram111_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x61a99184987291728172873232a0827687658653825397a2a3728732653232a063b882b692a68653a672a37263726172a072a6b065b0b2a032a063b886baa853a37253b76072b071a6b071b072a032a0 box30328_11_gram111_run32_eq (box30328_11_gram111_run64_eq))

def box30328_11_gram111 : Tree 12 := .close 72 0x61a99184987291728172873232a0827687658653825397a2a3728732653232a063b882b692a68653a672a37263726172a072a6b065b0b2a032a063b886baa853a37253b76072b071a6b071b072a032a0ba70b370a8b5a372a0726072b07171b0b3a072a032a0ba7072b571a5b073a072b052b271a051b3a072a0a370a12071a5b0a5a072b052a05172b5a1b5b2a5ba75
private theorem box30328_11_gram111_checked : box30328_11_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram110_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram111_run (by decide +kernel)

private def box30328_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram110_right.bind (run row30328Orientation.signs 32 0x658386536372537276b065b053a072a032a0a270a372a0726072b052b271b071a05171b03270b1707210b0a772b571a5a172b052b271a0517120721072b5b2a571a5ba755370))).map Grid.toRows)
private def box30328_11_gram112_run0 : Option (Grid 12) := box30328_11_gram112_run0Rows.map Grid.ofRows
private theorem box30328_11_gram112_run0_eq : (box30328_11_gram110_right.bind (run row30328Orientation.signs 32 0x658386536372537276b065b053a072a032a0a270a372a0726072b052b271b071a05171b03270b1707210b0a772b571a5a172b052b271a0517120721072b5b2a571a5ba755370)) = box30328_11_gram112_run0 := by decide +kernel

private def box30328_11_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram112_run0.bind (run row30328Orientation.signs 3 0x658386536372))).map Grid.toRows)
private def box30328_11_gram112_run32 : Option (Grid 12) := box30328_11_gram112_run32Rows.map Grid.ofRows
private theorem box30328_11_gram112_run32_eq : (box30328_11_gram112_run0.bind (run row30328Orientation.signs 3 0x658386536372)) = box30328_11_gram112_run32 := by decide +kernel

private theorem box30328_11_gram112_run : box30328_11_gram110_right.bind (run row30328Orientation.signs 35 0x658386536372537276b065b053a072a032a0a270a372a0726072b052b271b071a05171b03270b1707210b0a772b571a5a172b052b271a0517120721072b5b2a571a5ba755370) = box30328_11_gram112_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x658386536372537276b065b053a072a032a0a270a372a0726072b052b271b071a05171b03270b1707210b0a772b571a5a172b052b271a0517120721072b5b2a571a5ba755370 box30328_11_gram112_run0_eq (box30328_11_gram112_run32_eq)

def box30328_11_gram112 : Tree 12 := .close 35 0x658386536372537276b065b053a072a032a0a270a372a0726072b052b271b071a05171b03270b1707210b0a772b571a5a172b052b271a0517120721072b5b2a571a5ba755370
private theorem box30328_11_gram112_checked : box30328_11_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram110_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram112_run (by decide +kernel)

def box30328_11_gram110 : Tree 12 := .split 1 0x2150 5 7 (-183854079001750) box30328_11_gram111 box30328_11_gram112
private theorem box30328_11_gram110_checked : box30328_11_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram109_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram110_run box30328_11_gram110_left_eq box30328_11_gram110_right_eq box30328_11_gram111_checked box30328_11_gram112_checked

private def box30328_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram109_right.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_11_gram113_run0 : Option (Grid 12) := box30328_11_gram113_run0Rows.map Grid.ofRows
private theorem box30328_11_gram113_run0_eq : (box30328_11_gram109_right.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_11_gram113_run0 := by decide +kernel

private theorem box30328_11_gram113_run : box30328_11_gram109_right.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_11_gram113_run0 :=
  box30328_11_gram113_run0_eq

private def box30328_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram113_run0 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram113_left : Option (Grid 12) := box30328_11_gram113_leftRows.map Grid.ofRows
private theorem box30328_11_gram113_left_eq : splitChild? row30328Orientation.signs box30328_11_gram113_run0 0 0 5 7 (-183854079001750) false = box30328_11_gram113_left := by decide +kernel

private def box30328_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram113_run0 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram113_right : Option (Grid 12) := box30328_11_gram113_rightRows.map Grid.ofRows
private theorem box30328_11_gram113_right_eq : splitChild? row30328Orientation.signs box30328_11_gram113_run0 0 0 5 7 (-183854079001750) true = box30328_11_gram113_right := by decide +kernel

private def box30328_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram113_left.bind (run row30328Orientation.signs 32 0x53b7a672a3726072a051a1b072a032a0b370317031b7a372a072b052b071a051a6b0a1b071b061b0b3a0b2a072a032a0a372a0726072b05232a0a37072b571a5a072b271b071a051a1b071b072a071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram114_run0 : Option (Grid 12) := box30328_11_gram114_run0Rows.map Grid.ofRows
private theorem box30328_11_gram114_run0_eq : (box30328_11_gram113_left.bind (run row30328Orientation.signs 32 0x53b7a672a3726072a051a1b072a032a0b370317031b7a372a072b052b071a051a6b0a1b071b061b0b3a0b2a072a032a0a372a0726072b05232a0a37072b571a5a072b271b071a051a1b071b072a071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75)) = box30328_11_gram114_run0 := by decide +kernel

private def box30328_11_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram114_run0.bind (run row30328Orientation.signs 17 0x53b7a672a3726072a051a1b072a032a0b370317031b7a372a072b052b071a051a6b0))).map Grid.toRows)
private def box30328_11_gram114_run32 : Option (Grid 12) := box30328_11_gram114_run32Rows.map Grid.ofRows
private theorem box30328_11_gram114_run32_eq : (box30328_11_gram114_run0.bind (run row30328Orientation.signs 17 0x53b7a672a3726072a051a1b072a032a0b370317031b7a372a072b052b071a051a6b0)) = box30328_11_gram114_run32 := by decide +kernel

private theorem box30328_11_gram114_run : box30328_11_gram113_left.bind (run row30328Orientation.signs 49 0x53b7a672a3726072a051a1b072a032a0b370317031b7a372a072b052b071a051a6b0a1b071b061b0b3a0b2a072a032a0a372a0726072b05232a0a37072b571a5a072b271b071a051a1b071b072a071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75) = box30328_11_gram114_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x53b7a672a3726072a051a1b072a032a0b370317031b7a372a072b052b071a051a6b0a1b071b061b0b3a0b2a072a032a0a372a0726072b05232a0a37072b571a5a072b271b071a051a1b071b072a071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75 box30328_11_gram114_run0_eq (box30328_11_gram114_run32_eq)

private def box30328_11_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram114_run32 0 0 0 5 (147729214248674) false).map Grid.toRows)
private def box30328_11_gram114_left : Option (Grid 12) := box30328_11_gram114_leftRows.map Grid.ofRows
private theorem box30328_11_gram114_left_eq : splitChild? row30328Orientation.signs box30328_11_gram114_run32 0 0 0 5 (147729214248674) false = box30328_11_gram114_left := by decide +kernel

private def box30328_11_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram114_run32 0 0 0 5 (147729214248674) true).map Grid.toRows)
private def box30328_11_gram114_right : Option (Grid 12) := box30328_11_gram114_rightRows.map Grid.ofRows
private theorem box30328_11_gram114_right_eq : splitChild? row30328Orientation.signs box30328_11_gram114_run32 0 0 0 5 (147729214248674) true = box30328_11_gram114_right := by decide +kernel

private def box30328_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram114_left.bind (run row30328Orientation.signs 32 0x61a991849872a6729172817261728732a6b097a072a032a082b68653a25390a2a372637265b0b2a072a032a086ba53b792a6a0b5b0a5a853a372a6b0ba70b370ba503210b052a05165a021505310))).map Grid.toRows)
private def box30328_11_gram115_run0 : Option (Grid 12) := box30328_11_gram115_run0Rows.map Grid.ofRows
private theorem box30328_11_gram115_run0_eq : (box30328_11_gram114_left.bind (run row30328Orientation.signs 32 0x61a991849872a6729172817261728732a6b097a072a032a082b68653a25390a2a372637265b0b2a072a032a086ba53b792a6a0b5b0a5a853a372a6b0ba70b370ba503210b052a05165a021505310)) = box30328_11_gram115_run0 := by decide +kernel

private def box30328_11_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram115_run0.bind (run row30328Orientation.signs 7 0x61a991849872a672917281726172))).map Grid.toRows)
private def box30328_11_gram115_run32 : Option (Grid 12) := box30328_11_gram115_run32Rows.map Grid.ofRows
private theorem box30328_11_gram115_run32_eq : (box30328_11_gram115_run0.bind (run row30328Orientation.signs 7 0x61a991849872a672917281726172)) = box30328_11_gram115_run32 := by decide +kernel

private theorem box30328_11_gram115_run : box30328_11_gram114_left.bind (run row30328Orientation.signs 39 0x61a991849872a6729172817261728732a6b097a072a032a082b68653a25390a2a372637265b0b2a072a032a086ba53b792a6a0b5b0a5a853a372a6b0ba70b370ba503210b052a05165a021505310) = box30328_11_gram115_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x61a991849872a6729172817261728732a6b097a072a032a082b68653a25390a2a372637265b0b2a072a032a086ba53b792a6a0b5b0a5a853a372a6b0ba70b370ba503210b052a05165a021505310 box30328_11_gram115_run0_eq (box30328_11_gram115_run32_eq)

def box30328_11_gram115 : Tree 12 := .close 39 0x61a991849872a6729172817261728732a6b097a072a032a082b68653a25390a2a372637265b0b2a072a032a086ba53b792a6a0b5b0a5a853a372a6b0ba70b370ba503210b052a05165a021505310
private theorem box30328_11_gram115_checked : box30328_11_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram114_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram115_run (by decide +kernel)

private def box30328_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram114_right.bind (run row30328Orientation.signs 32 0x61878194987286729172817261728762873271b072a032a082b692a6a0b5b0a58653a253825397a2a672a3726372b052a051a6b065b0a1b0b2a072a032a0ba7063b853b792a6a0b5b0a5a253a672a3726072b052a051a6b0a1b086a0b2a082a072a032a0ba70b370a0b5b0a582738073a8538753a25365b2a372b052b271a05132a021505310))).map Grid.toRows)
private def box30328_11_gram116_run0 : Option (Grid 12) := box30328_11_gram116_run0Rows.map Grid.ofRows
private theorem box30328_11_gram116_run0_eq : (box30328_11_gram114_right.bind (run row30328Orientation.signs 32 0x61878194987286729172817261728762873271b072a032a082b692a6a0b5b0a58653a253825397a2a672a3726372b052a051a6b065b0a1b0b2a072a032a0ba7063b853b792a6a0b5b0a5a253a672a3726072b052a051a6b0a1b086a0b2a082a072a032a0ba70b370a0b5b0a582738073a8538753a25365b2a372b052b271a05132a021505310)) = box30328_11_gram116_run0 := by decide +kernel

private def box30328_11_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram116_run0.bind (run row30328Orientation.signs 32 0x61878194987286729172817261728762873271b072a032a082b692a6a0b5b0a58653a253825397a2a672a3726372b052a051a6b065b0a1b0b2a072a032a0ba7063b853b792a6))).map Grid.toRows)
private def box30328_11_gram116_run32 : Option (Grid 12) := box30328_11_gram116_run32Rows.map Grid.ofRows
private theorem box30328_11_gram116_run32_eq : (box30328_11_gram116_run0.bind (run row30328Orientation.signs 32 0x61878194987286729172817261728762873271b072a032a082b692a6a0b5b0a58653a253825397a2a672a3726372b052a051a6b065b0a1b0b2a072a032a0ba7063b853b792a6)) = box30328_11_gram116_run32 := by decide +kernel

private def box30328_11_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram116_run32.bind (run row30328Orientation.signs 3 0x618781949872))).map Grid.toRows)
private def box30328_11_gram116_run64 : Option (Grid 12) := box30328_11_gram116_run64Rows.map Grid.ofRows
private theorem box30328_11_gram116_run64_eq : (box30328_11_gram116_run32.bind (run row30328Orientation.signs 3 0x618781949872)) = box30328_11_gram116_run64 := by decide +kernel

private theorem box30328_11_gram116_run : box30328_11_gram114_right.bind (run row30328Orientation.signs 67 0x61878194987286729172817261728762873271b072a032a082b692a6a0b5b0a58653a253825397a2a672a3726372b052a051a6b065b0a1b0b2a072a032a0ba7063b853b792a6a0b5b0a5a253a672a3726072b052a051a6b0a1b086a0b2a082a072a032a0ba70b370a0b5b0a582738073a8538753a25365b2a372b052b271a05132a021505310) = box30328_11_gram116_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x61878194987286729172817261728762873271b072a032a082b692a6a0b5b0a58653a253825397a2a672a3726372b052a051a6b065b0a1b0b2a072a032a0ba7063b853b792a6a0b5b0a5a253a672a3726072b052a051a6b0a1b086a0b2a082a072a032a0ba70b370a0b5b0a582738073a8538753a25365b2a372b052b271a05132a021505310 box30328_11_gram116_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x61878194987286729172817261728762873271b072a032a082b692a6a0b5b0a58653a253825397a2a672a3726372b052a051a6b065b0a1b0b2a072a032a0ba7063b853b792a6 box30328_11_gram116_run32_eq (box30328_11_gram116_run64_eq))

def box30328_11_gram116 : Tree 12 := .close 67 0x61878194987286729172817261728762873271b072a032a082b692a6a0b5b0a58653a253825397a2a672a3726372b052a051a6b065b0a1b0b2a072a032a0ba7063b853b792a6a0b5b0a5a253a672a3726072b052a051a6b0a1b086a0b2a082a072a032a0ba70b370a0b5b0a582738073a8538753a25365b2a372b052b271a05132a021505310
private theorem box30328_11_gram116_checked : box30328_11_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram114_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram116_run (by decide +kernel)

def box30328_11_gram114 : Tree 12 := .split 49 0x53b7a672a3726072a051a1b072a032a0b370317031b7a372a072b052b071a051a6b0a1b071b061b0b3a0b2a072a032a0a372a0726072b05232a0a37072b571a5a072b271b071a051a1b071b072a071a5b0a5a072b052a051a8b572b5a1b5b2a5ba75 0 5 (147729214248674) box30328_11_gram115 box30328_11_gram116
private theorem box30328_11_gram114_checked : box30328_11_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram114_run box30328_11_gram114_left_eq box30328_11_gram114_right_eq box30328_11_gram115_checked box30328_11_gram116_checked

private def box30328_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram113_right.bind (run row30328Orientation.signs 32 0x8320321082b680b63276217676b572b56385b2656583807386538253657263726072b05276b1b071607176b0b2a072a032a0ba70a270b170531061a963b831b7876586738273a6726572a372637291726172a0726072b052a05187b0a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31065a290a2a3723172a0726072b052b271b071a051a1b071b072a032a0ba70a370a270b17092a672b571a5a072b052b271b071a051a1b071b072a071a5b0a5a672a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_11_gram117_run0 : Option (Grid 12) := box30328_11_gram117_run0Rows.map Grid.ofRows
private theorem box30328_11_gram117_run0_eq : (box30328_11_gram113_right.bind (run row30328Orientation.signs 32 0x8320321082b680b63276217676b572b56385b2656583807386538253657263726072b05276b1b071607176b0b2a072a032a0ba70a270b170531061a963b831b7876586738273a6726572a372637291726172a0726072b052a05187b0a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31065a290a2a3723172a0726072b052b271b071a051a1b071b072a032a0ba70a370a270b17092a672b571a5a072b052b271b071a051a1b071b072a071a5b0a5a672a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_11_gram117_run0 := by decide +kernel

private def box30328_11_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram117_run0.bind (run row30328Orientation.signs 32 0x8320321082b680b63276217676b572b56385b2656583807386538253657263726072b05276b1b071607176b0b2a072a032a0ba70a270b170531061a963b831b7876586738273a6726572a372637291726172a0726072b052a05187b0a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31065a290a2a3723172a0726072b052b271b071a051a1b071b0))).map Grid.toRows)
private def box30328_11_gram117_run32 : Option (Grid 12) := box30328_11_gram117_run32Rows.map Grid.ofRows
private theorem box30328_11_gram117_run32_eq : (box30328_11_gram117_run0.bind (run row30328Orientation.signs 32 0x8320321082b680b63276217676b572b56385b2656583807386538253657263726072b05276b1b071607176b0b2a072a032a0ba70a270b170531061a963b831b7876586738273a6726572a372637291726172a0726072b052a05187b0a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31065a290a2a3723172a0726072b052b271b071a051a1b071b0)) = box30328_11_gram117_run32 := by decide +kernel

private def box30328_11_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram117_run32.bind (run row30328Orientation.signs 32 0x8320321082b680b63276217676b572b56385b2656583807386538253657263726072b05276b1b071607176b0b2a072a032a0ba70a270b170531061a963b831b7876586738273a6726572a372637291726172))).map Grid.toRows)
private def box30328_11_gram117_run64 : Option (Grid 12) := box30328_11_gram117_run64Rows.map Grid.ofRows
private theorem box30328_11_gram117_run64_eq : (box30328_11_gram117_run32.bind (run row30328Orientation.signs 32 0x8320321082b680b63276217676b572b56385b2656583807386538253657263726072b05276b1b071607176b0b2a072a032a0ba70a270b170531061a963b831b7876586738273a6726572a372637291726172)) = box30328_11_gram117_run64 := by decide +kernel

private def box30328_11_gram117_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram117_run64.bind (run row30328Orientation.signs 9 0x8320321082b680b63276217676b572b56385))).map Grid.toRows)
private def box30328_11_gram117_run96 : Option (Grid 12) := box30328_11_gram117_run96Rows.map Grid.ofRows
private theorem box30328_11_gram117_run96_eq : (box30328_11_gram117_run64.bind (run row30328Orientation.signs 9 0x8320321082b680b63276217676b572b56385)) = box30328_11_gram117_run96 := by decide +kernel

private theorem box30328_11_gram117_run : box30328_11_gram113_right.bind (run row30328Orientation.signs 105 0x8320321082b680b63276217676b572b56385b2656583807386538253657263726072b05276b1b071607176b0b2a072a032a0ba70a270b170531061a963b831b7876586738273a6726572a372637291726172a0726072b052a05187b0a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31065a290a2a3723172a0726072b052b271b071a051a1b071b072a032a0ba70a370a270b17092a672b571a5a072b052b271b071a051a1b071b072a071a5b0a5a672a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_11_gram117_run96 :=
  run_from_eq row30328Orientation.signs 32 73 0x8320321082b680b63276217676b572b56385b2656583807386538253657263726072b05276b1b071607176b0b2a072a032a0ba70a270b170531061a963b831b7876586738273a6726572a372637291726172a0726072b052a05187b0a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31065a290a2a3723172a0726072b052b271b071a051a1b071b072a032a0ba70a370a270b17092a672b571a5a072b052b271b071a051a1b071b072a071a5b0a5a672a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_11_gram117_run0_eq (run_from_eq row30328Orientation.signs 32 41 0x8320321082b680b63276217676b572b56385b2656583807386538253657263726072b05276b1b071607176b0b2a072a032a0ba70a270b170531061a963b831b7876586738273a6726572a372637291726172a0726072b052a05187b0a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31065a290a2a3723172a0726072b052b271b071a051a1b071b0 box30328_11_gram117_run32_eq (run_from_eq row30328Orientation.signs 32 9 0x8320321082b680b63276217676b572b56385b2656583807386538253657263726072b05276b1b071607176b0b2a072a032a0ba70a270b170531061a963b831b7876586738273a6726572a372637291726172 box30328_11_gram117_run64_eq (box30328_11_gram117_run96_eq)))

def box30328_11_gram117 : Tree 12 := .close 105 0x8320321082b680b63276217676b572b56385b2656583807386538253657263726072b05276b1b071607176b0b2a072a032a0ba70a270b170531061a963b831b7876586738273a6726572a372637291726172a0726072b052a05187b0a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31065a290a2a3723172a0726072b052b271b071a051a1b071b072a032a0ba70a370a270b17092a672b571a5a072b052b271b071a051a1b071b072a071a5b0a5a672a172a072b052a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_11_gram117_checked : box30328_11_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram113_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram117_run (by decide +kernel)

def box30328_11_gram113 : Tree 12 := .split 3 0xb052a0512150 5 7 (-183854079001750) box30328_11_gram114 box30328_11_gram117
private theorem box30328_11_gram113_checked : box30328_11_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram109_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram113_run box30328_11_gram113_left_eq box30328_11_gram113_right_eq box30328_11_gram114_checked box30328_11_gram117_checked

def box30328_11_gram109 : Tree 12 := .split 0 0x0 0 5 (136074157382387) box30328_11_gram110 box30328_11_gram113
theorem box30328_11_gram109_checked : box30328_11_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram108_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram109_run box30328_11_gram109_left_eq box30328_11_gram109_right_eq box30328_11_gram110_checked box30328_11_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
