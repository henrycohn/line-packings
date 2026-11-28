module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram433_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_23_gram434_run0 : Option (Grid 12) := box30328_23_gram434_run0Rows.map Grid.ofRows
private theorem box30328_23_gram434_run0_eq : (box30328_23_gram433_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5ba75b075)) = box30328_23_gram434_run0 := by decide +kernel

private theorem box30328_23_gram434_run : box30328_23_gram433_left.bind (run row30328Orientation.signs 4 0xa0b5b0a5ba75b075) = box30328_23_gram434_run0 :=
  box30328_23_gram434_run0_eq

private def box30328_23_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram434_run0 0 0 0 5 (196834908364254) false).map Grid.toRows)
private def box30328_23_gram434_left : Option (Grid 12) := box30328_23_gram434_leftRows.map Grid.ofRows
private theorem box30328_23_gram434_left_eq : splitChild? row30328Orientation.signs box30328_23_gram434_run0 0 0 0 5 (196834908364254) false = box30328_23_gram434_left := by decide +kernel

private def box30328_23_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram434_run0 0 0 0 5 (196834908364254) true).map Grid.toRows)
private def box30328_23_gram434_right : Option (Grid 12) := box30328_23_gram434_rightRows.map Grid.ofRows
private theorem box30328_23_gram434_right_eq : splitChild? row30328Orientation.signs box30328_23_gram434_run0 0 0 0 5 (196834908364254) true = box30328_23_gram434_right := by decide +kernel

private def box30328_23_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram434_left.bind (run row30328Orientation.signs 20 0x60727251715272b571a56372a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0b052b2a072502150))).map Grid.toRows)
private def box30328_23_gram435_run0 : Option (Grid 12) := box30328_23_gram435_run0Rows.map Grid.ofRows
private theorem box30328_23_gram435_run0_eq : (box30328_23_gram434_left.bind (run row30328Orientation.signs 20 0x60727251715272b571a56372a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0b052b2a072502150)) = box30328_23_gram435_run0 := by decide +kernel

private theorem box30328_23_gram435_run : box30328_23_gram434_left.bind (run row30328Orientation.signs 20 0x60727251715272b571a56372a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0b052b2a072502150) = box30328_23_gram435_run0 :=
  box30328_23_gram435_run0_eq

private def box30328_23_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram435_run0 0 0 0 7 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram435_left : Option (Grid 12) := box30328_23_gram435_leftRows.map Grid.ofRows
private theorem box30328_23_gram435_left_eq : splitChild? row30328Orientation.signs box30328_23_gram435_run0 0 0 0 7 (82972851789725) false = box30328_23_gram435_left := by decide +kernel

private def box30328_23_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram435_run0 0 0 0 7 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram435_right : Option (Grid 12) := box30328_23_gram435_rightRows.map Grid.ofRows
private theorem box30328_23_gram435_right_eq : splitChild? row30328Orientation.signs box30328_23_gram435_run0 0 0 0 7 (82972851789725) true = box30328_23_gram435_right := by decide +kernel

private def box30328_23_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram435_left.bind (run row30328Orientation.signs 32 0x31203270b37663706072b052b2a082a072a0a051a1b0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a8b7a0b5b0a582738073a8538753b052a05153703270))).map Grid.toRows)
private def box30328_23_gram436_run0 : Option (Grid 12) := box30328_23_gram436_run0Rows.map Grid.ofRows
private theorem box30328_23_gram436_run0_eq : (box30328_23_gram435_left.bind (run row30328Orientation.signs 32 0x31203270b37663706072b052b2a082a072a0a051a1b0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a8b7a0b5b0a582738073a8538753b052a05153703270)) = box30328_23_gram436_run0 := by decide +kernel

private theorem box30328_23_gram436_run : box30328_23_gram435_left.bind (run row30328Orientation.signs 32 0x31203270b37663706072b052b2a082a072a0a051a1b0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a8b7a0b5b0a582738073a8538753b052a05153703270) = box30328_23_gram436_run0 :=
  box30328_23_gram436_run0_eq

private def box30328_23_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram436_run0 0 0 5 7 (-156309288355104) false).map Grid.toRows)
private def box30328_23_gram436_left : Option (Grid 12) := box30328_23_gram436_leftRows.map Grid.ofRows
private theorem box30328_23_gram436_left_eq : splitChild? row30328Orientation.signs box30328_23_gram436_run0 0 0 5 7 (-156309288355104) false = box30328_23_gram436_left := by decide +kernel

private def box30328_23_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram436_run0 0 0 5 7 (-156309288355104) true).map Grid.toRows)
private def box30328_23_gram436_right : Option (Grid 12) := box30328_23_gram436_rightRows.map Grid.ofRows
private theorem box30328_23_gram436_right_eq : splitChild? row30328Orientation.signs box30328_23_gram436_run0 0 0 5 7 (-156309288355104) true = box30328_23_gram436_right := by decide +kernel

private def box30328_23_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram436_left.bind (run row30328Orientation.signs 29 0x5386537676b563856583867387538532653263703270531063b882b672b5b3a5ba7586738753825365726072b352b27153703270317072507150))).map Grid.toRows)
private def box30328_23_gram437_run0 : Option (Grid 12) := box30328_23_gram437_run0Rows.map Grid.ofRows
private theorem box30328_23_gram437_run0_eq : (box30328_23_gram436_left.bind (run row30328Orientation.signs 29 0x5386537676b563856583867387538532653263703270531063b882b672b5b3a5ba7586738753825365726072b352b27153703270317072507150)) = box30328_23_gram437_run0 := by decide +kernel

private theorem box30328_23_gram437_run : box30328_23_gram436_left.bind (run row30328Orientation.signs 29 0x5386537676b563856583867387538532653263703270531063b882b672b5b3a5ba7586738753825365726072b352b27153703270317072507150) = box30328_23_gram437_run0 :=
  box30328_23_gram437_run0_eq

def box30328_23_gram437 : Tree 12 := .close 29 0x5386537676b563856583867387538532653263703270531063b882b672b5b3a5ba7586738753825365726072b352b27153703270317072507150
private theorem box30328_23_gram437_checked : box30328_23_gram437.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram436_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram437_run (by decide +kernel)

private def box30328_23_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram436_right.bind (run row30328Orientation.signs 32 0x763063b8b3a586738753607272a0b3706370b310531063b8b1a58653a0726072b052b071a051a1b071b0b2a072a0637031706520b31063b8a2b5b1a58673b3a2a3723172a0726072b052b071a051a1b0b2a032707120721063b8a2b572b5a0b5b3a5b1a571a5b0a5ba75867387535370))).map Grid.toRows)
private def box30328_23_gram438_run0 : Option (Grid 12) := box30328_23_gram438_run0Rows.map Grid.ofRows
private theorem box30328_23_gram438_run0_eq : (box30328_23_gram436_right.bind (run row30328Orientation.signs 32 0x763063b8b3a586738753607272a0b3706370b310531063b8b1a58653a0726072b052b071a051a1b071b0b2a072a0637031706520b31063b8a2b5b1a58673b3a2a3723172a0726072b052b071a051a1b0b2a032707120721063b8a2b572b5a0b5b3a5b1a571a5b0a5ba75867387535370)) = box30328_23_gram438_run0 := by decide +kernel

private def box30328_23_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram438_run0.bind (run row30328Orientation.signs 24 0x763063b8b3a586738753607272a0b3706370b310531063b8b1a58653a0726072b052b071a051a1b071b0b2a072a06370))).map Grid.toRows)
private def box30328_23_gram438_run32 : Option (Grid 12) := box30328_23_gram438_run32Rows.map Grid.ofRows
private theorem box30328_23_gram438_run32_eq : (box30328_23_gram438_run0.bind (run row30328Orientation.signs 24 0x763063b8b3a586738753607272a0b3706370b310531063b8b1a58653a0726072b052b071a051a1b071b0b2a072a06370)) = box30328_23_gram438_run32 := by decide +kernel

private theorem box30328_23_gram438_run : box30328_23_gram436_right.bind (run row30328Orientation.signs 56 0x763063b8b3a586738753607272a0b3706370b310531063b8b1a58653a0726072b052b071a051a1b071b0b2a072a0637031706520b31063b8a2b5b1a58673b3a2a3723172a0726072b052b071a051a1b0b2a032707120721063b8a2b572b5a0b5b3a5b1a571a5b0a5ba75867387535370) = box30328_23_gram438_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x763063b8b3a586738753607272a0b3706370b310531063b8b1a58653a0726072b052b071a051a1b071b0b2a072a0637031706520b31063b8a2b5b1a58673b3a2a3723172a0726072b052b071a051a1b0b2a032707120721063b8a2b572b5a0b5b3a5b1a571a5b0a5ba75867387535370 box30328_23_gram438_run0_eq (box30328_23_gram438_run32_eq)

def box30328_23_gram438 : Tree 12 := .close 56 0x763063b8b3a586738753607272a0b3706370b310531063b8b1a58653a0726072b052b071a051a1b071b0b2a072a0637031706520b31063b8a2b5b1a58673b3a2a3723172a0726072b052b071a051a1b0b2a032707120721063b8a2b572b5a0b5b3a5b1a571a5b0a5ba75867387535370
private theorem box30328_23_gram438_checked : box30328_23_gram438.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram436_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram438_run (by decide +kernel)

def box30328_23_gram436 : Tree 12 := .split 32 0x31203270b37663706072b052b2a082a072a0a051a1b0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a8b7a0b5b0a582738073a8538753b052a05153703270 5 7 (-156309288355104) box30328_23_gram437 box30328_23_gram438
private theorem box30328_23_gram436_checked : box30328_23_gram436.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram435_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram436_run box30328_23_gram436_left_eq box30328_23_gram436_right_eq box30328_23_gram437_checked box30328_23_gram438_checked

private def box30328_23_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram435_right.bind (run row30328Orientation.signs 32 0x52808270876087307630852063b882b6b3a586738073607387538253b35280528730531063b882b686738253b3528052b27182a06370317063b8a8b782b6a2b5a0b5b3a5b1a58673a0738073a8538753a17231726072b352b052b27163705370327072507150))).map Grid.toRows)
private def box30328_23_gram439_run0 : Option (Grid 12) := box30328_23_gram439_run0Rows.map Grid.ofRows
private theorem box30328_23_gram439_run0_eq : (box30328_23_gram435_right.bind (run row30328Orientation.signs 32 0x52808270876087307630852063b882b6b3a586738073607387538253b35280528730531063b882b686738253b3528052b27182a06370317063b8a8b782b6a2b5a0b5b3a5b1a58673a0738073a8538753a17231726072b352b052b27163705370327072507150)) = box30328_23_gram439_run0 := by decide +kernel

private def box30328_23_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram439_run0.bind (run row30328Orientation.signs 19 0x52808270876087307630852063b882b6b3a586738073607387538253b35280528730531063b8))).map Grid.toRows)
private def box30328_23_gram439_run32 : Option (Grid 12) := box30328_23_gram439_run32Rows.map Grid.ofRows
private theorem box30328_23_gram439_run32_eq : (box30328_23_gram439_run0.bind (run row30328Orientation.signs 19 0x52808270876087307630852063b882b6b3a586738073607387538253b35280528730531063b8)) = box30328_23_gram439_run32 := by decide +kernel

private theorem box30328_23_gram439_run : box30328_23_gram435_right.bind (run row30328Orientation.signs 51 0x52808270876087307630852063b882b6b3a586738073607387538253b35280528730531063b882b686738253b3528052b27182a06370317063b8a8b782b6a2b5a0b5b3a5b1a58673a0738073a8538753a17231726072b352b052b27163705370327072507150) = box30328_23_gram439_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x52808270876087307630852063b882b6b3a586738073607387538253b35280528730531063b882b686738253b3528052b27182a06370317063b8a8b782b6a2b5a0b5b3a5b1a58673a0738073a8538753a17231726072b352b052b27163705370327072507150 box30328_23_gram439_run0_eq (box30328_23_gram439_run32_eq)

def box30328_23_gram439 : Tree 12 := .close 51 0x52808270876087307630852063b882b6b3a586738073607387538253b35280528730531063b882b686738253b3528052b27182a06370317063b8a8b782b6a2b5a0b5b3a5b1a58673a0738073a8538753a17231726072b352b052b27163705370327072507150
private theorem box30328_23_gram439_checked : box30328_23_gram439.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram435_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram439_run (by decide +kernel)

def box30328_23_gram435 : Tree 12 := .split 20 0x60727251715272b571a56372a1b0b2a0327072b5a0b5b0a5b052a051a1b0b2a0b052b2a072502150 0 7 (82972851789725) box30328_23_gram436 box30328_23_gram439
private theorem box30328_23_gram435_checked : box30328_23_gram435.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram434_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram435_run box30328_23_gram435_left_eq box30328_23_gram435_right_eq box30328_23_gram436_checked box30328_23_gram439_checked

private def box30328_23_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram434_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram440_run0 : Option (Grid 12) := box30328_23_gram440_run0Rows.map Grid.ofRows
private theorem box30328_23_gram440_run0_eq : (box30328_23_gram434_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram440_run0 := by decide +kernel

private theorem box30328_23_gram440_run : box30328_23_gram434_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram440_run0 :=
  box30328_23_gram440_run0_eq

def box30328_23_gram440 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram440_checked : box30328_23_gram440.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram434_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram440_run (by decide +kernel)

def box30328_23_gram434 : Tree 12 := .split 4 0xa0b5b0a5ba75b075 0 5 (196834908364254) box30328_23_gram435 box30328_23_gram440
theorem box30328_23_gram434_checked : box30328_23_gram434.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram433_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram434_run box30328_23_gram434_left_eq box30328_23_gram434_right_eq box30328_23_gram435_checked box30328_23_gram440_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
