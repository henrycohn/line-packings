module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram445_left.bind (run row30328Orientation.signs 6 0xb2a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_24_gram446_run0 : Option (Grid 12) := box30328_24_gram446_run0Rows.map Grid.ofRows
private theorem box30328_24_gram446_run0_eq : (box30328_24_gram445_left.bind (run row30328Orientation.signs 6 0xb2a0b0a7a0b5b0a5ba75b075)) = box30328_24_gram446_run0 := by decide +kernel

private theorem box30328_24_gram446_run : box30328_24_gram445_left.bind (run row30328Orientation.signs 6 0xb2a0b0a7a0b5b0a5ba75b075) = box30328_24_gram446_run0 :=
  box30328_24_gram446_run0_eq

private def box30328_24_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram446_run0 0 0 0 5 (197042227569503) false).map Grid.toRows)
private def box30328_24_gram446_left : Option (Grid 12) := box30328_24_gram446_leftRows.map Grid.ofRows
private theorem box30328_24_gram446_left_eq : splitChild? row30328Orientation.signs box30328_24_gram446_run0 0 0 0 5 (197042227569503) false = box30328_24_gram446_left := by decide +kernel

private def box30328_24_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram446_run0 0 0 0 5 (197042227569503) true).map Grid.toRows)
private def box30328_24_gram446_right : Option (Grid 12) := box30328_24_gram446_rightRows.map Grid.ofRows
private theorem box30328_24_gram446_right_eq : splitChild? row30328Orientation.signs box30328_24_gram446_run0 0 0 0 5 (197042227569503) true = box30328_24_gram446_right := by decide +kernel

private def box30328_24_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram446_left.bind (run row30328Orientation.signs 14 0x652072b563726072b2a0327072b571a5a051a1b0a0b5b05272502150))).map Grid.toRows)
private def box30328_24_gram447_run0 : Option (Grid 12) := box30328_24_gram447_run0Rows.map Grid.ofRows
private theorem box30328_24_gram447_run0_eq : (box30328_24_gram446_left.bind (run row30328Orientation.signs 14 0x652072b563726072b2a0327072b571a5a051a1b0a0b5b05272502150)) = box30328_24_gram447_run0 := by decide +kernel

private theorem box30328_24_gram447_run : box30328_24_gram446_left.bind (run row30328Orientation.signs 14 0x652072b563726072b2a0327072b571a5a051a1b0a0b5b05272502150) = box30328_24_gram447_run0 :=
  box30328_24_gram447_run0_eq

private def box30328_24_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram447_run0 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram447_left : Option (Grid 12) := box30328_24_gram447_leftRows.map Grid.ofRows
private theorem box30328_24_gram447_left_eq : splitChild? row30328Orientation.signs box30328_24_gram447_run0 0 0 0 7 (83406183512805) false = box30328_24_gram447_left := by decide +kernel

private def box30328_24_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram447_run0 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram447_right : Option (Grid 12) := box30328_24_gram447_rightRows.map Grid.ofRows
private theorem box30328_24_gram447_right_eq : splitChild? row30328Orientation.signs box30328_24_gram447_run0 0 0 0 7 (83406183512805) true = box30328_24_gram447_right := by decide +kernel

private def box30328_24_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram447_left.bind (run row30328Orientation.signs 23 0x31203270a3706370607282a072a0a051a1b0a0b5b052a051a1b0b2a08230a8b7b0a586738073a853875363705370))).map Grid.toRows)
private def box30328_24_gram448_run0 : Option (Grid 12) := box30328_24_gram448_run0Rows.map Grid.ofRows
private theorem box30328_24_gram448_run0_eq : (box30328_24_gram447_left.bind (run row30328Orientation.signs 23 0x31203270a3706370607282a072a0a051a1b0a0b5b052a051a1b0b2a08230a8b7b0a586738073a853875363705370)) = box30328_24_gram448_run0 := by decide +kernel

private theorem box30328_24_gram448_run : box30328_24_gram447_left.bind (run row30328Orientation.signs 23 0x31203270a3706370607282a072a0a051a1b0a0b5b052a051a1b0b2a08230a8b7b0a586738073a853875363705370) = box30328_24_gram448_run0 :=
  box30328_24_gram448_run0_eq

private def box30328_24_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram448_run0 0 0 5 7 (-156812767873248) false).map Grid.toRows)
private def box30328_24_gram448_left : Option (Grid 12) := box30328_24_gram448_leftRows.map Grid.ofRows
private theorem box30328_24_gram448_left_eq : splitChild? row30328Orientation.signs box30328_24_gram448_run0 0 0 5 7 (-156812767873248) false = box30328_24_gram448_left := by decide +kernel

private def box30328_24_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram448_run0 0 0 5 7 (-156812767873248) true).map Grid.toRows)
private def box30328_24_gram448_right : Option (Grid 12) := box30328_24_gram448_rightRows.map Grid.ofRows
private theorem box30328_24_gram448_right_eq : splitChild? row30328Orientation.signs box30328_24_gram448_run0 0 0 5 7 (-156812767873248) true = box30328_24_gram448_right := by decide +kernel

private def box30328_24_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram448_left.bind (run row30328Orientation.signs 25 0x86535382657285326532637032707630531063b882b672b5b3a5ba758653825365726072b352b27153703270317072507150))).map Grid.toRows)
private def box30328_24_gram449_run0 : Option (Grid 12) := box30328_24_gram449_run0Rows.map Grid.ofRows
private theorem box30328_24_gram449_run0_eq : (box30328_24_gram448_left.bind (run row30328Orientation.signs 25 0x86535382657285326532637032707630531063b882b672b5b3a5ba758653825365726072b352b27153703270317072507150)) = box30328_24_gram449_run0 := by decide +kernel

private theorem box30328_24_gram449_run : box30328_24_gram448_left.bind (run row30328Orientation.signs 25 0x86535382657285326532637032707630531063b882b672b5b3a5ba758653825365726072b352b27153703270317072507150) = box30328_24_gram449_run0 :=
  box30328_24_gram449_run0_eq

def box30328_24_gram449 : Tree 12 := .close 25 0x86535382657285326532637032707630531063b882b672b5b3a5ba758653825365726072b352b27153703270317072507150
private theorem box30328_24_gram449_checked : box30328_24_gram449.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram448_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram449_run (by decide +kernel)

private def box30328_24_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram448_right.bind (run row30328Orientation.signs 32 0x6083867380636072805282a072a0637087608730763063b882b6a2b5b3a586738073a8538753a0726072a051a1b0b310531063b8b1a5b0528052b071a1b071b0b2a082a072a063703170b31082b6a2b5b1a586733172a0726072b052b071a051a1b0b2a032707120721063b8a8b7b3a7a2b572b5a0b5b3a5b1a571a5b0a5ba758673807387535370))).map Grid.toRows)
private def box30328_24_gram450_run0 : Option (Grid 12) := box30328_24_gram450_run0Rows.map Grid.ofRows
private theorem box30328_24_gram450_run0_eq : (box30328_24_gram448_right.bind (run row30328Orientation.signs 32 0x6083867380636072805282a072a0637087608730763063b882b6a2b5b3a586738073a8538753a0726072a051a1b0b310531063b8b1a5b0528052b071a1b071b0b2a082a072a063703170b31082b6a2b5b1a586733172a0726072b052b071a051a1b0b2a032707120721063b8a8b7b3a7a2b572b5a0b5b3a5b1a571a5b0a5ba758673807387535370)) = box30328_24_gram450_run0 := by decide +kernel

private def box30328_24_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram450_run0.bind (run row30328Orientation.signs 32 0x6083867380636072805282a072a0637087608730763063b882b6a2b5b3a586738073a8538753a0726072a051a1b0b310531063b8b1a5b0528052b071a1b071b0b2a082a072a06370))).map Grid.toRows)
private def box30328_24_gram450_run32 : Option (Grid 12) := box30328_24_gram450_run32Rows.map Grid.ofRows
private theorem box30328_24_gram450_run32_eq : (box30328_24_gram450_run0.bind (run row30328Orientation.signs 32 0x6083867380636072805282a072a0637087608730763063b882b6a2b5b3a586738073a8538753a0726072a051a1b0b310531063b8b1a5b0528052b071a1b071b0b2a082a072a06370)) = box30328_24_gram450_run32 := by decide +kernel

private def box30328_24_gram450_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram450_run32.bind (run row30328Orientation.signs 4 0x6083867380636072))).map Grid.toRows)
private def box30328_24_gram450_run64 : Option (Grid 12) := box30328_24_gram450_run64Rows.map Grid.ofRows
private theorem box30328_24_gram450_run64_eq : (box30328_24_gram450_run32.bind (run row30328Orientation.signs 4 0x6083867380636072)) = box30328_24_gram450_run64 := by decide +kernel

private theorem box30328_24_gram450_run : box30328_24_gram448_right.bind (run row30328Orientation.signs 68 0x6083867380636072805282a072a0637087608730763063b882b6a2b5b3a586738073a8538753a0726072a051a1b0b310531063b8b1a5b0528052b071a1b071b0b2a082a072a063703170b31082b6a2b5b1a586733172a0726072b052b071a051a1b0b2a032707120721063b8a8b7b3a7a2b572b5a0b5b3a5b1a571a5b0a5ba758673807387535370) = box30328_24_gram450_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x6083867380636072805282a072a0637087608730763063b882b6a2b5b3a586738073a8538753a0726072a051a1b0b310531063b8b1a5b0528052b071a1b071b0b2a082a072a063703170b31082b6a2b5b1a586733172a0726072b052b071a051a1b0b2a032707120721063b8a8b7b3a7a2b572b5a0b5b3a5b1a571a5b0a5ba758673807387535370 box30328_24_gram450_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x6083867380636072805282a072a0637087608730763063b882b6a2b5b3a586738073a8538753a0726072a051a1b0b310531063b8b1a5b0528052b071a1b071b0b2a082a072a06370 box30328_24_gram450_run32_eq (box30328_24_gram450_run64_eq))

def box30328_24_gram450 : Tree 12 := .close 68 0x6083867380636072805282a072a0637087608730763063b882b6a2b5b3a586738073a8538753a0726072a051a1b0b310531063b8b1a5b0528052b071a1b071b0b2a082a072a063703170b31082b6a2b5b1a586733172a0726072b052b071a051a1b0b2a032707120721063b8a8b7b3a7a2b572b5a0b5b3a5b1a571a5b0a5ba758673807387535370
private theorem box30328_24_gram450_checked : box30328_24_gram450.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram448_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram450_run (by decide +kernel)

def box30328_24_gram448 : Tree 12 := .split 23 0x31203270a3706370607282a072a0a051a1b0a0b5b052a051a1b0b2a08230a8b7b0a586738073a853875363705370 5 7 (-156812767873248) box30328_24_gram449 box30328_24_gram450
private theorem box30328_24_gram448_checked : box30328_24_gram448.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram447_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram448_run box30328_24_gram448_left_eq box30328_24_gram448_right_eq box30328_24_gram449_checked box30328_24_gram450_checked

private def box30328_24_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram447_right.bind (run row30328Orientation.signs 27 0x85638653538285326532531063b882b6865382536370317063b8b3a5867382738753657231726072b352b27163705370327072507150))).map Grid.toRows)
private def box30328_24_gram451_run0 : Option (Grid 12) := box30328_24_gram451_run0Rows.map Grid.ofRows
private theorem box30328_24_gram451_run0_eq : (box30328_24_gram447_right.bind (run row30328Orientation.signs 27 0x85638653538285326532531063b882b6865382536370317063b8b3a5867382738753657231726072b352b27163705370327072507150)) = box30328_24_gram451_run0 := by decide +kernel

private theorem box30328_24_gram451_run : box30328_24_gram447_right.bind (run row30328Orientation.signs 27 0x85638653538285326532531063b882b6865382536370317063b8b3a5867382738753657231726072b352b27163705370327072507150) = box30328_24_gram451_run0 :=
  box30328_24_gram451_run0_eq

def box30328_24_gram451 : Tree 12 := .close 27 0x85638653538285326532531063b882b6865382536370317063b8b3a5867382738753657231726072b352b27163705370327072507150
private theorem box30328_24_gram451_checked : box30328_24_gram451.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram447_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram451_run (by decide +kernel)

def box30328_24_gram447 : Tree 12 := .split 14 0x652072b563726072b2a0327072b571a5a051a1b0a0b5b05272502150 0 7 (83406183512805) box30328_24_gram448 box30328_24_gram451
private theorem box30328_24_gram447_checked : box30328_24_gram447.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram446_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram447_run box30328_24_gram447_left_eq box30328_24_gram447_right_eq box30328_24_gram448_checked box30328_24_gram451_checked

private def box30328_24_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram446_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram452_run0 : Option (Grid 12) := box30328_24_gram452_run0Rows.map Grid.ofRows
private theorem box30328_24_gram452_run0_eq : (box30328_24_gram446_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram452_run0 := by decide +kernel

private theorem box30328_24_gram452_run : box30328_24_gram446_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram452_run0 :=
  box30328_24_gram452_run0_eq

def box30328_24_gram452 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram452_checked : box30328_24_gram452.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram446_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram452_run (by decide +kernel)

def box30328_24_gram446 : Tree 12 := .split 6 0xb2a0b0a7a0b5b0a5ba75b075 0 5 (197042227569503) box30328_24_gram447 box30328_24_gram452
theorem box30328_24_gram446_checked : box30328_24_gram446.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram445_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram446_run box30328_24_gram446_left_eq box30328_24_gram446_right_eq box30328_24_gram447_checked box30328_24_gram452_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
