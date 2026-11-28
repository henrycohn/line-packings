module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram471_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_25_gram479_run0 : Option (Grid 12) := box30328_25_gram479_run0Rows.map Grid.ofRows
private theorem box30328_25_gram479_run0_eq : (box30328_25_gram471_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_25_gram479_run0 := by decide +kernel

private theorem box30328_25_gram479_run : box30328_25_gram471_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_25_gram479_run0 :=
  box30328_25_gram479_run0_eq

private def box30328_25_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram479_run0 0 0 0 5 (197249577080042) false).map Grid.toRows)
private def box30328_25_gram479_left : Option (Grid 12) := box30328_25_gram479_leftRows.map Grid.ofRows
private theorem box30328_25_gram479_left_eq : splitChild? row30328Orientation.signs box30328_25_gram479_run0 0 0 0 5 (197249577080042) false = box30328_25_gram479_left := by decide +kernel

private def box30328_25_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram479_run0 0 0 0 5 (197249577080042) true).map Grid.toRows)
private def box30328_25_gram479_right : Option (Grid 12) := box30328_25_gram479_rightRows.map Grid.ofRows
private theorem box30328_25_gram479_right_eq : splitChild? row30328Orientation.signs box30328_25_gram479_run0 0 0 0 5 (197249577080042) true = box30328_25_gram479_right := by decide +kernel

private def box30328_25_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram479_left.bind (run row30328Orientation.signs 6 0x72b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_25_gram480_run0 : Option (Grid 12) := box30328_25_gram480_run0Rows.map Grid.ofRows
private theorem box30328_25_gram480_run0_eq : (box30328_25_gram479_left.bind (run row30328Orientation.signs 6 0x72b571a5a152b052b2512150)) = box30328_25_gram480_run0 := by decide +kernel

private theorem box30328_25_gram480_run : box30328_25_gram479_left.bind (run row30328Orientation.signs 6 0x72b571a5a152b052b2512150) = box30328_25_gram480_run0 :=
  box30328_25_gram480_run0_eq

private def box30328_25_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram480_run0 0 0 0 7 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram480_left : Option (Grid 12) := box30328_25_gram480_leftRows.map Grid.ofRows
private theorem box30328_25_gram480_left_eq : splitChild? row30328Orientation.signs box30328_25_gram480_run0 0 0 0 7 (83839848594065) false = box30328_25_gram480_left := by decide +kernel

private def box30328_25_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram480_run0 0 0 0 7 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram480_right : Option (Grid 12) := box30328_25_gram480_rightRows.map Grid.ofRows
private theorem box30328_25_gram480_right_eq : splitChild? row30328Orientation.signs box30328_25_gram480_run0 0 0 0 7 (83839848594065) true = box30328_25_gram480_right := by decide +kernel

private def box30328_25_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram480_left.bind (run row30328Orientation.signs 3 0x637232707210))).map Grid.toRows)
private def box30328_25_gram481_run0 : Option (Grid 12) := box30328_25_gram481_run0Rows.map Grid.ofRows
private theorem box30328_25_gram481_run0_eq : (box30328_25_gram480_left.bind (run row30328Orientation.signs 3 0x637232707210)) = box30328_25_gram481_run0 := by decide +kernel

private theorem box30328_25_gram481_run : box30328_25_gram480_left.bind (run row30328Orientation.signs 3 0x637232707210) = box30328_25_gram481_run0 :=
  box30328_25_gram481_run0_eq

private def box30328_25_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram481_run0 0 0 5 7 (-136813202713842) false).map Grid.toRows)
private def box30328_25_gram481_left : Option (Grid 12) := box30328_25_gram481_leftRows.map Grid.ofRows
private theorem box30328_25_gram481_left_eq : splitChild? row30328Orientation.signs box30328_25_gram481_run0 0 0 5 7 (-136813202713842) false = box30328_25_gram481_left := by decide +kernel

private def box30328_25_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram481_run0 0 0 5 7 (-136813202713842) true).map Grid.toRows)
private def box30328_25_gram481_right : Option (Grid 12) := box30328_25_gram481_rightRows.map Grid.ofRows
private theorem box30328_25_gram481_right_eq : splitChild? row30328Orientation.signs box30328_25_gram481_run0 0 0 5 7 (-136813202713842) true = box30328_25_gram481_right := by decide +kernel

private def box30328_25_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram481_left.bind (run row30328Orientation.signs 32 0x70636072763063b8b3a58673b370b310531063b8b1a587658673b05287b0a1b0b2a0637031706520b3103172a0726072b052b271b071a051327071207210a2b572b5b1a571a5b275a1757120721072b571a5a172b2a07120721072b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_25_gram482_run0 : Option (Grid 12) := box30328_25_gram482_run0Rows.map Grid.ofRows
private theorem box30328_25_gram482_run0_eq : (box30328_25_gram481_left.bind (run row30328Orientation.signs 32 0x70636072763063b8b3a58673b370b310531063b8b1a587658673b05287b0a1b0b2a0637031706520b3103172a0726072b052b271b071a051327071207210a2b572b5b1a571a5b275a1757120721072b571a5a172b2a07120721072b5a0b571a5b0a5ba75)) = box30328_25_gram482_run0 := by decide +kernel

private def box30328_25_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram482_run0.bind (run row30328Orientation.signs 18 0x70636072763063b8b3a58673b370b310531063b8b1a587658673b05287b0a1b0b2a06370))).map Grid.toRows)
private def box30328_25_gram482_run32 : Option (Grid 12) := box30328_25_gram482_run32Rows.map Grid.ofRows
private theorem box30328_25_gram482_run32_eq : (box30328_25_gram482_run0.bind (run row30328Orientation.signs 18 0x70636072763063b8b3a58673b370b310531063b8b1a587658673b05287b0a1b0b2a06370)) = box30328_25_gram482_run32 := by decide +kernel

private theorem box30328_25_gram482_run : box30328_25_gram481_left.bind (run row30328Orientation.signs 50 0x70636072763063b8b3a58673b370b310531063b8b1a587658673b05287b0a1b0b2a0637031706520b3103172a0726072b052b271b071a051327071207210a2b572b5b1a571a5b275a1757120721072b571a5a172b2a07120721072b5a0b571a5b0a5ba75) = box30328_25_gram482_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x70636072763063b8b3a58673b370b310531063b8b1a587658673b05287b0a1b0b2a0637031706520b3103172a0726072b052b271b071a051327071207210a2b572b5b1a571a5b275a1757120721072b571a5a172b2a07120721072b5a0b571a5b0a5ba75 box30328_25_gram482_run0_eq (box30328_25_gram482_run32_eq)

def box30328_25_gram482 : Tree 12 := .close 50 0x70636072763063b8b3a58673b370b310531063b8b1a587658673b05287b0a1b0b2a0637031706520b3103172a0726072b052b271b071a051327071207210a2b572b5b1a571a5b275a1757120721072b571a5a172b2a07120721072b5a0b571a5b0a5ba75
private theorem box30328_25_gram482_checked : box30328_25_gram482.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram481_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram482_run (by decide +kernel)

private def box30328_25_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram481_right.bind (run row30328Orientation.signs 32 0x7653538285728732653282a087305310321063b882b680b686738073a072a832a05163703170b31063b8a8b782b6a2b5b1a58675b275a1758765b3a26572a37231726072b052327071207210a2b572b571a5b275a175a172b2717120721065b7b3a772b571a5b0a5ba75))).map Grid.toRows)
private def box30328_25_gram483_run0 : Option (Grid 12) := box30328_25_gram483_run0Rows.map Grid.ofRows
private theorem box30328_25_gram483_run0_eq : (box30328_25_gram481_right.bind (run row30328Orientation.signs 32 0x7653538285728732653282a087305310321063b882b680b686738073a072a832a05163703170b31063b8a8b782b6a2b5b1a58675b275a1758765b3a26572a37231726072b052327071207210a2b572b571a5b275a175a172b2717120721065b7b3a772b571a5b0a5ba75)) = box30328_25_gram483_run0 := by decide +kernel

private def box30328_25_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram483_run0.bind (run row30328Orientation.signs 21 0x7653538285728732653282a087305310321063b882b680b686738073a072a832a05163703170b31063b8))).map Grid.toRows)
private def box30328_25_gram483_run32 : Option (Grid 12) := box30328_25_gram483_run32Rows.map Grid.ofRows
private theorem box30328_25_gram483_run32_eq : (box30328_25_gram483_run0.bind (run row30328Orientation.signs 21 0x7653538285728732653282a087305310321063b882b680b686738073a072a832a05163703170b31063b8)) = box30328_25_gram483_run32 := by decide +kernel

private theorem box30328_25_gram483_run : box30328_25_gram481_right.bind (run row30328Orientation.signs 53 0x7653538285728732653282a087305310321063b882b680b686738073a072a832a05163703170b31063b8a8b782b6a2b5b1a58675b275a1758765b3a26572a37231726072b052327071207210a2b572b571a5b275a175a172b2717120721065b7b3a772b571a5b0a5ba75) = box30328_25_gram483_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x7653538285728732653282a087305310321063b882b680b686738073a072a832a05163703170b31063b8a8b782b6a2b5b1a58675b275a1758765b3a26572a37231726072b052327071207210a2b572b571a5b275a175a172b2717120721065b7b3a772b571a5b0a5ba75 box30328_25_gram483_run0_eq (box30328_25_gram483_run32_eq)

def box30328_25_gram483 : Tree 12 := .close 53 0x7653538285728732653282a087305310321063b882b680b686738073a072a832a05163703170b31063b8a8b782b6a2b5b1a58675b275a1758765b3a26572a37231726072b052327071207210a2b572b571a5b275a175a172b2717120721065b7b3a772b571a5b0a5ba75
private theorem box30328_25_gram483_checked : box30328_25_gram483.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram481_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram483_run (by decide +kernel)

def box30328_25_gram481 : Tree 12 := .split 3 0x637232707210 5 7 (-136813202713842) box30328_25_gram482 box30328_25_gram483
private theorem box30328_25_gram481_checked : box30328_25_gram481.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram480_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram481_run box30328_25_gram481_left_eq box30328_25_gram481_right_eq box30328_25_gram482_checked box30328_25_gram483_checked

private def box30328_25_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram480_right.bind (run row30328Orientation.signs 32 0x63b8b376b1a58673a1b0637063b8b376a0b5b1a586736072b052a1b0b2a072a0637063b8b376a2b5a0b5b1a5b0a586736072b05287b0a1b0b2a072a0637063b8b376a2b5a0b5b1a5607272a0637072b586756072b052a1b0b2a06520b3a7a2b572b5a0b563726072b052b2a072a0327072b5a0b5b0a5b052b2a0a0b5b0a5a073))).map Grid.toRows)
private def box30328_25_gram484_run0 : Option (Grid 12) := box30328_25_gram484_run0Rows.map Grid.ofRows
private theorem box30328_25_gram484_run0_eq : (box30328_25_gram480_right.bind (run row30328Orientation.signs 32 0x63b8b376b1a58673a1b0637063b8b376a0b5b1a586736072b052a1b0b2a072a0637063b8b376a2b5a0b5b1a5b0a586736072b05287b0a1b0b2a072a0637063b8b376a2b5a0b5b1a5607272a0637072b586756072b052a1b0b2a06520b3a7a2b572b5a0b563726072b052b2a072a0327072b5a0b5b0a5b052b2a0a0b5b0a5a073)) = box30328_25_gram484_run0 := by decide +kernel

private def box30328_25_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram484_run0.bind (run row30328Orientation.signs 32 0x63b8b376b1a58673a1b0637063b8b376a0b5b1a586736072b052a1b0b2a072a0637063b8b376a2b5a0b5b1a5b0a586736072b05287b0a1b0b2a072a0637063b8))).map Grid.toRows)
private def box30328_25_gram484_run32 : Option (Grid 12) := box30328_25_gram484_run32Rows.map Grid.ofRows
private theorem box30328_25_gram484_run32_eq : (box30328_25_gram484_run0.bind (run row30328Orientation.signs 32 0x63b8b376b1a58673a1b0637063b8b376a0b5b1a586736072b052a1b0b2a072a0637063b8b376a2b5a0b5b1a5b0a586736072b05287b0a1b0b2a072a0637063b8)) = box30328_25_gram484_run32 := by decide +kernel

private theorem box30328_25_gram484_run : box30328_25_gram480_right.bind (run row30328Orientation.signs 64 0x63b8b376b1a58673a1b0637063b8b376a0b5b1a586736072b052a1b0b2a072a0637063b8b376a2b5a0b5b1a5b0a586736072b05287b0a1b0b2a072a0637063b8b376a2b5a0b5b1a5607272a0637072b586756072b052a1b0b2a06520b3a7a2b572b5a0b563726072b052b2a072a0327072b5a0b5b0a5b052b2a0a0b5b0a5a073) = box30328_25_gram484_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x63b8b376b1a58673a1b0637063b8b376a0b5b1a586736072b052a1b0b2a072a0637063b8b376a2b5a0b5b1a5b0a586736072b05287b0a1b0b2a072a0637063b8b376a2b5a0b5b1a5607272a0637072b586756072b052a1b0b2a06520b3a7a2b572b5a0b563726072b052b2a072a0327072b5a0b5b0a5b052b2a0a0b5b0a5a073 box30328_25_gram484_run0_eq (box30328_25_gram484_run32_eq)

private def box30328_25_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram484_run32 0 0 5 7 (-136813202713842) false).map Grid.toRows)
private def box30328_25_gram484_left : Option (Grid 12) := box30328_25_gram484_leftRows.map Grid.ofRows
private theorem box30328_25_gram484_left_eq : splitChild? row30328Orientation.signs box30328_25_gram484_run32 0 0 5 7 (-136813202713842) false = box30328_25_gram484_left := by decide +kernel

private def box30328_25_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram484_run32 0 0 5 7 (-136813202713842) true).map Grid.toRows)
private def box30328_25_gram484_right : Option (Grid 12) := box30328_25_gram484_rightRows.map Grid.ofRows
private theorem box30328_25_gram484_right_eq : splitChild? row30328Orientation.signs box30328_25_gram484_run32 0 0 5 7 (-136813202713842) true = box30328_25_gram484_right := by decide +kernel

private def box30328_25_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram484_left.bind (run row30328Orientation.signs 32 0x70636052652063b86587b3878675876560738730652063b8867380736073805287b082a063b8a8b782b686738073805287b0b31063b882b6a2b5a0b5b1a5867382533172b0528052a1b0b2a082a063707130b31063b882b6b376a2b5a0b5b1a571a58673a8536572a37231726072b052a1b0b2a0327063b8a8b7b3a7b376a2b572b5a0b5b1a571a5b0a5ba75867380738753537072507150))).map Grid.toRows)
private def box30328_25_gram485_run0 : Option (Grid 12) := box30328_25_gram485_run0Rows.map Grid.ofRows
private theorem box30328_25_gram485_run0_eq : (box30328_25_gram484_left.bind (run row30328Orientation.signs 32 0x70636052652063b86587b3878675876560738730652063b8867380736073805287b082a063b8a8b782b686738073805287b0b31063b882b6a2b5a0b5b1a5867382533172b0528052a1b0b2a082a063707130b31063b882b6b376a2b5a0b5b1a571a58673a8536572a37231726072b052a1b0b2a0327063b8a8b7b3a7b376a2b572b5a0b5b1a571a5b0a5ba75867380738753537072507150)) = box30328_25_gram485_run0 := by decide +kernel

private def box30328_25_gram485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram485_run0.bind (run row30328Orientation.signs 32 0x70636052652063b86587b3878675876560738730652063b8867380736073805287b082a063b8a8b782b686738073805287b0b31063b882b6a2b5a0b5b1a5867382533172b0528052a1b0b2a082a063707130b31063b882b6))).map Grid.toRows)
private def box30328_25_gram485_run32 : Option (Grid 12) := box30328_25_gram485_run32Rows.map Grid.ofRows
private theorem box30328_25_gram485_run32_eq : (box30328_25_gram485_run0.bind (run row30328Orientation.signs 32 0x70636052652063b86587b3878675876560738730652063b8867380736073805287b082a063b8a8b782b686738073805287b0b31063b882b6a2b5a0b5b1a5867382533172b0528052a1b0b2a082a063707130b31063b882b6)) = box30328_25_gram485_run32 := by decide +kernel

private def box30328_25_gram485_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram485_run32.bind (run row30328Orientation.signs 12 0x70636052652063b86587b3878675876560738730652063b8))).map Grid.toRows)
private def box30328_25_gram485_run64 : Option (Grid 12) := box30328_25_gram485_run64Rows.map Grid.ofRows
private theorem box30328_25_gram485_run64_eq : (box30328_25_gram485_run32.bind (run row30328Orientation.signs 12 0x70636052652063b86587b3878675876560738730652063b8)) = box30328_25_gram485_run64 := by decide +kernel

private theorem box30328_25_gram485_run : box30328_25_gram484_left.bind (run row30328Orientation.signs 76 0x70636052652063b86587b3878675876560738730652063b8867380736073805287b082a063b8a8b782b686738073805287b0b31063b882b6a2b5a0b5b1a5867382533172b0528052a1b0b2a082a063707130b31063b882b6b376a2b5a0b5b1a571a58673a8536572a37231726072b052a1b0b2a0327063b8a8b7b3a7b376a2b572b5a0b5b1a571a5b0a5ba75867380738753537072507150) = box30328_25_gram485_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x70636052652063b86587b3878675876560738730652063b8867380736073805287b082a063b8a8b782b686738073805287b0b31063b882b6a2b5a0b5b1a5867382533172b0528052a1b0b2a082a063707130b31063b882b6b376a2b5a0b5b1a571a58673a8536572a37231726072b052a1b0b2a0327063b8a8b7b3a7b376a2b572b5a0b5b1a571a5b0a5ba75867380738753537072507150 box30328_25_gram485_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x70636052652063b86587b3878675876560738730652063b8867380736073805287b082a063b8a8b782b686738073805287b0b31063b882b6a2b5a0b5b1a5867382533172b0528052a1b0b2a082a063707130b31063b882b6 box30328_25_gram485_run32_eq (box30328_25_gram485_run64_eq))

def box30328_25_gram485 : Tree 12 := .close 76 0x70636052652063b86587b3878675876560738730652063b8867380736073805287b082a063b8a8b782b686738073805287b0b31063b882b6a2b5a0b5b1a5867382533172b0528052a1b0b2a082a063707130b31063b882b6b376a2b5a0b5b1a571a58673a8536572a37231726072b052a1b0b2a0327063b8a8b7b3a7b376a2b572b5a0b5b1a571a5b0a5ba75867380738753537072507150
private theorem box30328_25_gram485_checked : box30328_25_gram485.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram484_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram485_run (by decide +kernel)

private def box30328_25_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram484_right.bind (run row30328Orientation.signs 32 0x765353828572873282a0327072607630652063b8a8b782b6a2b5b3a587658673807360737263875365326370b3105310321063b8b1a5a17586536072b052b0716370317071306520b3105310721063b8b376b1a571a5b275a175867331726072b05287b0b2a032707120721063b865b7b3a7b376a2b572b5a0b571a5b0a5ba75b2758673a1b0))).map Grid.toRows)
private def box30328_25_gram486_run0 : Option (Grid 12) := box30328_25_gram486_run0Rows.map Grid.ofRows
private theorem box30328_25_gram486_run0_eq : (box30328_25_gram484_right.bind (run row30328Orientation.signs 32 0x765353828572873282a0327072607630652063b8a8b782b6a2b5b3a587658673807360737263875365326370b3105310321063b8b1a5a17586536072b052b0716370317071306520b3105310721063b8b376b1a571a5b275a175867331726072b05287b0b2a032707120721063b865b7b3a7b376a2b572b5a0b571a5b0a5ba75b2758673a1b0)) = box30328_25_gram486_run0 := by decide +kernel

private def box30328_25_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram486_run0.bind (run row30328Orientation.signs 32 0x765353828572873282a0327072607630652063b8a8b782b6a2b5b3a587658673807360737263875365326370b3105310321063b8b1a5a17586536072b052b071637031707130))).map Grid.toRows)
private def box30328_25_gram486_run32 : Option (Grid 12) := box30328_25_gram486_run32Rows.map Grid.ofRows
private theorem box30328_25_gram486_run32_eq : (box30328_25_gram486_run0.bind (run row30328Orientation.signs 32 0x765353828572873282a0327072607630652063b8a8b782b6a2b5b3a587658673807360737263875365326370b3105310321063b8b1a5a17586536072b052b071637031707130)) = box30328_25_gram486_run32 := by decide +kernel

private def box30328_25_gram486_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram486_run32.bind (run row30328Orientation.signs 3 0x765353828572))).map Grid.toRows)
private def box30328_25_gram486_run64 : Option (Grid 12) := box30328_25_gram486_run64Rows.map Grid.ofRows
private theorem box30328_25_gram486_run64_eq : (box30328_25_gram486_run32.bind (run row30328Orientation.signs 3 0x765353828572)) = box30328_25_gram486_run64 := by decide +kernel

private theorem box30328_25_gram486_run : box30328_25_gram484_right.bind (run row30328Orientation.signs 67 0x765353828572873282a0327072607630652063b8a8b782b6a2b5b3a587658673807360737263875365326370b3105310321063b8b1a5a17586536072b052b0716370317071306520b3105310721063b8b376b1a571a5b275a175867331726072b05287b0b2a032707120721063b865b7b3a7b376a2b572b5a0b571a5b0a5ba75b2758673a1b0) = box30328_25_gram486_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x765353828572873282a0327072607630652063b8a8b782b6a2b5b3a587658673807360737263875365326370b3105310321063b8b1a5a17586536072b052b0716370317071306520b3105310721063b8b376b1a571a5b275a175867331726072b05287b0b2a032707120721063b865b7b3a7b376a2b572b5a0b571a5b0a5ba75b2758673a1b0 box30328_25_gram486_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x765353828572873282a0327072607630652063b8a8b782b6a2b5b3a587658673807360737263875365326370b3105310321063b8b1a5a17586536072b052b071637031707130 box30328_25_gram486_run32_eq (box30328_25_gram486_run64_eq))

def box30328_25_gram486 : Tree 12 := .close 67 0x765353828572873282a0327072607630652063b8a8b782b6a2b5b3a587658673807360737263875365326370b3105310321063b8b1a5a17586536072b052b0716370317071306520b3105310721063b8b376b1a571a5b275a175867331726072b05287b0b2a032707120721063b865b7b3a7b376a2b572b5a0b571a5b0a5ba75b2758673a1b0
private theorem box30328_25_gram486_checked : box30328_25_gram486.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram484_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram486_run (by decide +kernel)

def box30328_25_gram484 : Tree 12 := .split 64 0x63b8b376b1a58673a1b0637063b8b376a0b5b1a586736072b052a1b0b2a072a0637063b8b376a2b5a0b5b1a5b0a586736072b05287b0a1b0b2a072a0637063b8b376a2b5a0b5b1a5607272a0637072b586756072b052a1b0b2a06520b3a7a2b572b5a0b563726072b052b2a072a0327072b5a0b5b0a5b052b2a0a0b5b0a5a073 5 7 (-136813202713842) box30328_25_gram485 box30328_25_gram486
private theorem box30328_25_gram484_checked : box30328_25_gram484.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram480_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram484_run box30328_25_gram484_left_eq box30328_25_gram484_right_eq box30328_25_gram485_checked box30328_25_gram486_checked

def box30328_25_gram480 : Tree 12 := .split 6 0x72b571a5a152b052b2512150 0 7 (83839848594065) box30328_25_gram481 box30328_25_gram484
private theorem box30328_25_gram480_checked : box30328_25_gram480.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram479_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram480_run box30328_25_gram480_left_eq box30328_25_gram480_right_eq box30328_25_gram481_checked box30328_25_gram484_checked

private def box30328_25_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram479_right.bind (run row30328Orientation.signs 13 0xb05272b571a5a1b0b2a0b0a5b052b2a0a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_25_gram487_run0 : Option (Grid 12) := box30328_25_gram487_run0Rows.map Grid.ofRows
private theorem box30328_25_gram487_run0_eq : (box30328_25_gram479_right.bind (run row30328Orientation.signs 13 0xb05272b571a5a1b0b2a0b0a5b052b2a0a0b5b0a5b052b2512150)) = box30328_25_gram487_run0 := by decide +kernel

private theorem box30328_25_gram487_run : box30328_25_gram479_right.bind (run row30328Orientation.signs 13 0xb05272b571a5a1b0b2a0b0a5b052b2a0a0b5b0a5b052b2512150) = box30328_25_gram487_run0 :=
  box30328_25_gram487_run0_eq

private def box30328_25_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram487_run0 0 0 0 7 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram487_left : Option (Grid 12) := box30328_25_gram487_leftRows.map Grid.ofRows
private theorem box30328_25_gram487_left_eq : splitChild? row30328Orientation.signs box30328_25_gram487_run0 0 0 0 7 (83839848594065) false = box30328_25_gram487_left := by decide +kernel

private def box30328_25_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram487_run0 0 0 0 7 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram487_right : Option (Grid 12) := box30328_25_gram487_rightRows.map Grid.ofRows
private theorem box30328_25_gram487_right_eq : splitChild? row30328Orientation.signs box30328_25_gram487_run0 0 0 0 7 (83839848594065) true = box30328_25_gram487_right := by decide +kernel

private def box30328_25_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram487_left.bind (run row30328Orientation.signs 32 0x63b8b376a2b5a0b5876586736072b052b2a06370652063b8b376a2b572b586736072b052b2a0637063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b586736072b052b2a072a06370a2b572b5a0b5b0a587656072b052b2a072a06520a2b572b5a0b56072b052b2a072a0a2b572b5a0b5b0a5b052b2a0b3a7a2b5a0b56372b052b2a032707210))).map Grid.toRows)
private def box30328_25_gram488_run0 : Option (Grid 12) := box30328_25_gram488_run0Rows.map Grid.ofRows
private theorem box30328_25_gram488_run0_eq : (box30328_25_gram487_left.bind (run row30328Orientation.signs 32 0x63b8b376a2b5a0b5876586736072b052b2a06370652063b8b376a2b572b586736072b052b2a0637063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b586736072b052b2a072a06370a2b572b5a0b5b0a587656072b052b2a072a06520a2b572b5a0b56072b052b2a072a0a2b572b5a0b5b0a5b052b2a0b3a7a2b5a0b56372b052b2a032707210)) = box30328_25_gram488_run0 := by decide +kernel

private def box30328_25_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram488_run0.bind (run row30328Orientation.signs 32 0x63b8b376a2b5a0b5876586736072b052b2a06370652063b8b376a2b572b586736072b052b2a0637063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b586736072b052b2a072a0))).map Grid.toRows)
private def box30328_25_gram488_run32 : Option (Grid 12) := box30328_25_gram488_run32Rows.map Grid.ofRows
private theorem box30328_25_gram488_run32_eq : (box30328_25_gram488_run0.bind (run row30328Orientation.signs 32 0x63b8b376a2b5a0b5876586736072b052b2a06370652063b8b376a2b572b586736072b052b2a0637063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b586736072b052b2a072a0)) = box30328_25_gram488_run32 := by decide +kernel

private def box30328_25_gram488_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram488_run32.bind (run row30328Orientation.signs 24 0x63b8b376a2b5a0b5876586736072b052b2a06370652063b8b376a2b572b586736072b052b2a0637063b8b376a2b572b5))).map Grid.toRows)
private def box30328_25_gram488_run64 : Option (Grid 12) := box30328_25_gram488_run64Rows.map Grid.ofRows
private theorem box30328_25_gram488_run64_eq : (box30328_25_gram488_run32.bind (run row30328Orientation.signs 24 0x63b8b376a2b5a0b5876586736072b052b2a06370652063b8b376a2b572b586736072b052b2a0637063b8b376a2b572b5)) = box30328_25_gram488_run64 := by decide +kernel

private theorem box30328_25_gram488_run : box30328_25_gram487_left.bind (run row30328Orientation.signs 88 0x63b8b376a2b5a0b5876586736072b052b2a06370652063b8b376a2b572b586736072b052b2a0637063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b586736072b052b2a072a06370a2b572b5a0b5b0a587656072b052b2a072a06520a2b572b5a0b56072b052b2a072a0a2b572b5a0b5b0a5b052b2a0b3a7a2b5a0b56372b052b2a032707210) = box30328_25_gram488_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x63b8b376a2b5a0b5876586736072b052b2a06370652063b8b376a2b572b586736072b052b2a0637063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b586736072b052b2a072a06370a2b572b5a0b5b0a587656072b052b2a072a06520a2b572b5a0b56072b052b2a072a0a2b572b5a0b5b0a5b052b2a0b3a7a2b5a0b56372b052b2a032707210 box30328_25_gram488_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x63b8b376a2b5a0b5876586736072b052b2a06370652063b8b376a2b572b586736072b052b2a0637063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b586736072b052b2a072a0 box30328_25_gram488_run32_eq (box30328_25_gram488_run64_eq))

private def box30328_25_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram488_run64 0 0 5 7 (-136813202713842) false).map Grid.toRows)
private def box30328_25_gram488_left : Option (Grid 12) := box30328_25_gram488_leftRows.map Grid.ofRows
private theorem box30328_25_gram488_left_eq : splitChild? row30328Orientation.signs box30328_25_gram488_run64 0 0 5 7 (-136813202713842) false = box30328_25_gram488_left := by decide +kernel

private def box30328_25_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram488_run64 0 0 5 7 (-136813202713842) true).map Grid.toRows)
private def box30328_25_gram488_right : Option (Grid 12) := box30328_25_gram488_rightRows.map Grid.ofRows
private theorem box30328_25_gram488_right_eq : splitChild? row30328Orientation.signs box30328_25_gram488_run64 0 0 5 7 (-136813202713842) true = box30328_25_gram488_right := by decide +kernel

private def box30328_25_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram488_left.bind (run row30328Orientation.signs 32 0x6083867380738052605282a076806370876087307630652063b8a8b76587b38782b68765867380736073805282a08730652063b882b6b376876586738073607380a26370652063b8a8b782b6b37687658673607387b063708730652063b8b3768673607380a263b8a8b782b6b3768673873063b8b3768765867380526370652063b882b6b376a0b5b0a58673a85382536572a3726072b052a05182a0637063b8a8b782b6b376a2b572b5b3a5ba75b275a175867380738753a17260725370327072507150))).map Grid.toRows)
private def box30328_25_gram489_run0 : Option (Grid 12) := box30328_25_gram489_run0Rows.map Grid.ofRows
private theorem box30328_25_gram489_run0_eq : (box30328_25_gram488_left.bind (run row30328Orientation.signs 32 0x6083867380738052605282a076806370876087307630652063b8a8b76587b38782b68765867380736073805282a08730652063b882b6b376876586738073607380a26370652063b8a8b782b6b37687658673607387b063708730652063b8b3768673607380a263b8a8b782b6b3768673873063b8b3768765867380526370652063b882b6b376a0b5b0a58673a85382536572a3726072b052a05182a0637063b8a8b782b6b376a2b572b5b3a5ba75b275a175867380738753a17260725370327072507150)) = box30328_25_gram489_run0 := by decide +kernel

private def box30328_25_gram489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram489_run0.bind (run row30328Orientation.signs 32 0x6083867380738052605282a076806370876087307630652063b8a8b76587b38782b68765867380736073805282a08730652063b882b6b376876586738073607380a26370652063b8a8b782b6b37687658673607387b063708730652063b8b3768673607380a263b8a8b782b6b3768673873063b8b3768765867380526370652063b882b6))).map Grid.toRows)
private def box30328_25_gram489_run32 : Option (Grid 12) := box30328_25_gram489_run32Rows.map Grid.ofRows
private theorem box30328_25_gram489_run32_eq : (box30328_25_gram489_run0.bind (run row30328Orientation.signs 32 0x6083867380738052605282a076806370876087307630652063b8a8b76587b38782b68765867380736073805282a08730652063b882b6b376876586738073607380a26370652063b8a8b782b6b37687658673607387b063708730652063b8b3768673607380a263b8a8b782b6b3768673873063b8b3768765867380526370652063b882b6)) = box30328_25_gram489_run32 := by decide +kernel

private def box30328_25_gram489_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram489_run32.bind (run row30328Orientation.signs 32 0x6083867380738052605282a076806370876087307630652063b8a8b76587b38782b68765867380736073805282a08730652063b882b6b376876586738073607380a26370))).map Grid.toRows)
private def box30328_25_gram489_run64 : Option (Grid 12) := box30328_25_gram489_run64Rows.map Grid.ofRows
private theorem box30328_25_gram489_run64_eq : (box30328_25_gram489_run32.bind (run row30328Orientation.signs 32 0x6083867380738052605282a076806370876087307630652063b8a8b76587b38782b68765867380736073805282a08730652063b882b6b376876586738073607380a26370)) = box30328_25_gram489_run64 := by decide +kernel

private def box30328_25_gram489_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram489_run64.bind (run row30328Orientation.signs 2 0x60838673))).map Grid.toRows)
private def box30328_25_gram489_run96 : Option (Grid 12) := box30328_25_gram489_run96Rows.map Grid.ofRows
private theorem box30328_25_gram489_run96_eq : (box30328_25_gram489_run64.bind (run row30328Orientation.signs 2 0x60838673)) = box30328_25_gram489_run96 := by decide +kernel

private theorem box30328_25_gram489_run : box30328_25_gram488_left.bind (run row30328Orientation.signs 98 0x6083867380738052605282a076806370876087307630652063b8a8b76587b38782b68765867380736073805282a08730652063b882b6b376876586738073607380a26370652063b8a8b782b6b37687658673607387b063708730652063b8b3768673607380a263b8a8b782b6b3768673873063b8b3768765867380526370652063b882b6b376a0b5b0a58673a85382536572a3726072b052a05182a0637063b8a8b782b6b376a2b572b5b3a5ba75b275a175867380738753a17260725370327072507150) = box30328_25_gram489_run96 :=
  run_from_eq row30328Orientation.signs 32 66 0x6083867380738052605282a076806370876087307630652063b8a8b76587b38782b68765867380736073805282a08730652063b882b6b376876586738073607380a26370652063b8a8b782b6b37687658673607387b063708730652063b8b3768673607380a263b8a8b782b6b3768673873063b8b3768765867380526370652063b882b6b376a0b5b0a58673a85382536572a3726072b052a05182a0637063b8a8b782b6b376a2b572b5b3a5ba75b275a175867380738753a17260725370327072507150 box30328_25_gram489_run0_eq (run_from_eq row30328Orientation.signs 32 34 0x6083867380738052605282a076806370876087307630652063b8a8b76587b38782b68765867380736073805282a08730652063b882b6b376876586738073607380a26370652063b8a8b782b6b37687658673607387b063708730652063b8b3768673607380a263b8a8b782b6b3768673873063b8b3768765867380526370652063b882b6 box30328_25_gram489_run32_eq (run_from_eq row30328Orientation.signs 32 2 0x6083867380738052605282a076806370876087307630652063b8a8b76587b38782b68765867380736073805282a08730652063b882b6b376876586738073607380a26370 box30328_25_gram489_run64_eq (box30328_25_gram489_run96_eq)))

def box30328_25_gram489 : Tree 12 := .close 98 0x6083867380738052605282a076806370876087307630652063b8a8b76587b38782b68765867380736073805282a08730652063b882b6b376876586738073607380a26370652063b8a8b782b6b37687658673607387b063708730652063b8b3768673607380a263b8a8b782b6b3768673873063b8b3768765867380526370652063b882b6b376a0b5b0a58673a85382536572a3726072b052a05182a0637063b8a8b782b6b376a2b572b5b3a5ba75b275a175867380738753a17260725370327072507150
private theorem box30328_25_gram489_checked : box30328_25_gram489.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram488_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram489_run (by decide +kernel)

private def box30328_25_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram488_right.bind (run row30328Orientation.signs 32 0x7086768360838673807380a2a072a0516370873063b8a8b782b6b376a2b587658673607380a2a152b251a05182a063708730652063b8a8b782b6b376a2b5b1a586738073607380a2a072a152b251a05182a0873063b8a8b782b6b376a2b5b1a587658673807380a2a152b25182a06370652063b8a8b782b6b376a2b5b1a5876586738073a0726072a152b25163706520721063b8b376a2b572b5b1a571a5b275a1758765867360727120721063b865b7b3a7b37672b571a5ba7587658673a152b2a06370))).map Grid.toRows)
private def box30328_25_gram490_run0 : Option (Grid 12) := box30328_25_gram490_run0Rows.map Grid.ofRows
private theorem box30328_25_gram490_run0_eq : (box30328_25_gram488_right.bind (run row30328Orientation.signs 32 0x7086768360838673807380a2a072a0516370873063b8a8b782b6b376a2b587658673607380a2a152b251a05182a063708730652063b8a8b782b6b376a2b5b1a586738073607380a2a072a152b251a05182a0873063b8a8b782b6b376a2b5b1a587658673807380a2a152b25182a06370652063b8a8b782b6b376a2b5b1a5876586738073a0726072a152b25163706520721063b8b376a2b572b5b1a571a5b275a1758765867360727120721063b865b7b3a7b37672b571a5ba7587658673a152b2a06370)) = box30328_25_gram490_run0 := by decide +kernel

private def box30328_25_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram490_run0.bind (run row30328Orientation.signs 32 0x7086768360838673807380a2a072a0516370873063b8a8b782b6b376a2b587658673607380a2a152b251a05182a063708730652063b8a8b782b6b376a2b5b1a586738073607380a2a072a152b251a05182a0873063b8a8b782b6b376a2b5b1a587658673807380a2a152b25182a06370652063b8a8b782b6b376a2b5b1a5876586738073))).map Grid.toRows)
private def box30328_25_gram490_run32 : Option (Grid 12) := box30328_25_gram490_run32Rows.map Grid.ofRows
private theorem box30328_25_gram490_run32_eq : (box30328_25_gram490_run0.bind (run row30328Orientation.signs 32 0x7086768360838673807380a2a072a0516370873063b8a8b782b6b376a2b587658673607380a2a152b251a05182a063708730652063b8a8b782b6b376a2b5b1a586738073607380a2a072a152b251a05182a0873063b8a8b782b6b376a2b5b1a587658673807380a2a152b25182a06370652063b8a8b782b6b376a2b5b1a5876586738073)) = box30328_25_gram490_run32 := by decide +kernel

private def box30328_25_gram490_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram490_run32.bind (run row30328Orientation.signs 32 0x7086768360838673807380a2a072a0516370873063b8a8b782b6b376a2b587658673607380a2a152b251a05182a063708730652063b8a8b782b6b376a2b5b1a586738073))).map Grid.toRows)
private def box30328_25_gram490_run64 : Option (Grid 12) := box30328_25_gram490_run64Rows.map Grid.ofRows
private theorem box30328_25_gram490_run64_eq : (box30328_25_gram490_run32.bind (run row30328Orientation.signs 32 0x7086768360838673807380a2a072a0516370873063b8a8b782b6b376a2b587658673607380a2a152b251a05182a063708730652063b8a8b782b6b376a2b5b1a586738073)) = box30328_25_gram490_run64 := by decide +kernel

private def box30328_25_gram490_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram490_run64.bind (run row30328Orientation.signs 2 0x70867683))).map Grid.toRows)
private def box30328_25_gram490_run96 : Option (Grid 12) := box30328_25_gram490_run96Rows.map Grid.ofRows
private theorem box30328_25_gram490_run96_eq : (box30328_25_gram490_run64.bind (run row30328Orientation.signs 2 0x70867683)) = box30328_25_gram490_run96 := by decide +kernel

private theorem box30328_25_gram490_run : box30328_25_gram488_right.bind (run row30328Orientation.signs 98 0x7086768360838673807380a2a072a0516370873063b8a8b782b6b376a2b587658673607380a2a152b251a05182a063708730652063b8a8b782b6b376a2b5b1a586738073607380a2a072a152b251a05182a0873063b8a8b782b6b376a2b5b1a587658673807380a2a152b25182a06370652063b8a8b782b6b376a2b5b1a5876586738073a0726072a152b25163706520721063b8b376a2b572b5b1a571a5b275a1758765867360727120721063b865b7b3a7b37672b571a5ba7587658673a152b2a06370) = box30328_25_gram490_run96 :=
  run_from_eq row30328Orientation.signs 32 66 0x7086768360838673807380a2a072a0516370873063b8a8b782b6b376a2b587658673607380a2a152b251a05182a063708730652063b8a8b782b6b376a2b5b1a586738073607380a2a072a152b251a05182a0873063b8a8b782b6b376a2b5b1a587658673807380a2a152b25182a06370652063b8a8b782b6b376a2b5b1a5876586738073a0726072a152b25163706520721063b8b376a2b572b5b1a571a5b275a1758765867360727120721063b865b7b3a7b37672b571a5ba7587658673a152b2a06370 box30328_25_gram490_run0_eq (run_from_eq row30328Orientation.signs 32 34 0x7086768360838673807380a2a072a0516370873063b8a8b782b6b376a2b587658673607380a2a152b251a05182a063708730652063b8a8b782b6b376a2b5b1a586738073607380a2a072a152b251a05182a0873063b8a8b782b6b376a2b5b1a587658673807380a2a152b25182a06370652063b8a8b782b6b376a2b5b1a5876586738073 box30328_25_gram490_run32_eq (run_from_eq row30328Orientation.signs 32 2 0x7086768360838673807380a2a072a0516370873063b8a8b782b6b376a2b587658673607380a2a152b251a05182a063708730652063b8a8b782b6b376a2b5b1a586738073 box30328_25_gram490_run64_eq (box30328_25_gram490_run96_eq)))

def box30328_25_gram490 : Tree 12 := .close 98 0x7086768360838673807380a2a072a0516370873063b8a8b782b6b376a2b587658673607380a2a152b251a05182a063708730652063b8a8b782b6b376a2b5b1a586738073607380a2a072a152b251a05182a0873063b8a8b782b6b376a2b5b1a587658673807380a2a152b25182a06370652063b8a8b782b6b376a2b5b1a5876586738073a0726072a152b25163706520721063b8b376a2b572b5b1a571a5b275a1758765867360727120721063b865b7b3a7b37672b571a5ba7587658673a152b2a06370
private theorem box30328_25_gram490_checked : box30328_25_gram490.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram488_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram490_run (by decide +kernel)

def box30328_25_gram488 : Tree 12 := .split 88 0x63b8b376a2b5a0b5876586736072b052b2a06370652063b8b376a2b572b586736072b052b2a0637063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b5876586736072b052b2a072a06370652063b8b376a2b572b5a0b586736072b052b2a072a06370a2b572b5a0b5b0a587656072b052b2a072a06520a2b572b5a0b56072b052b2a072a0a2b572b5a0b5b0a5b052b2a0b3a7a2b5a0b56372b052b2a032707210 5 7 (-136813202713842) box30328_25_gram489 box30328_25_gram490
private theorem box30328_25_gram488_checked : box30328_25_gram488.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram487_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram488_run box30328_25_gram488_left_eq box30328_25_gram488_right_eq box30328_25_gram489_checked box30328_25_gram490_checked

private def box30328_25_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram487_right.bind (run row30328Orientation.signs 32 0x6520658760736052653232708760873063b86587b38772858073805287b082a08670873082b6a2b5a87586738073805287b0b2a082a0873063b8a8b782b6b376a2b5a0b5b3a5b0a58673807380a2b05287b0b2a082a0a370873063b8a8b782b6b376a2b5a0b5b3a58673807380a2b05287b0b2a082a0a3706370652063b8a8b782b6b376a2b5b0a586738073a8536072b05287b0b2a0637063b8b376a2b572b5a0b5b3a5b0a56072b052b2a08670a370637072b5a0b5b0a5b075a0738073875363726072b2a0537032707250))).map Grid.toRows)
private def box30328_25_gram491_run0 : Option (Grid 12) := box30328_25_gram491_run0Rows.map Grid.ofRows
private theorem box30328_25_gram491_run0_eq : (box30328_25_gram487_right.bind (run row30328Orientation.signs 32 0x6520658760736052653232708760873063b86587b38772858073805287b082a08670873082b6a2b5a87586738073805287b0b2a082a0873063b8a8b782b6b376a2b5a0b5b3a5b0a58673807380a2b05287b0b2a082a0a370873063b8a8b782b6b376a2b5a0b5b3a58673807380a2b05287b0b2a082a0a3706370652063b8a8b782b6b376a2b5b0a586738073a8536072b05287b0b2a0637063b8b376a2b572b5a0b5b3a5b0a56072b052b2a08670a370637072b5a0b5b0a5b075a0738073875363726072b2a0537032707250)) = box30328_25_gram491_run0 := by decide +kernel

private def box30328_25_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram491_run0.bind (run row30328Orientation.signs 32 0x6520658760736052653232708760873063b86587b38772858073805287b082a08670873082b6a2b5a87586738073805287b0b2a082a0873063b8a8b782b6b376a2b5a0b5b3a5b0a58673807380a2b05287b0b2a082a0a370873063b8a8b782b6b376a2b5a0b5b3a58673807380a2b05287b0b2a082a0a3706370652063b8a8b782b6b376a2b5b0a586738073))).map Grid.toRows)
private def box30328_25_gram491_run32 : Option (Grid 12) := box30328_25_gram491_run32Rows.map Grid.ofRows
private theorem box30328_25_gram491_run32_eq : (box30328_25_gram491_run0.bind (run row30328Orientation.signs 32 0x6520658760736052653232708760873063b86587b38772858073805287b082a08670873082b6a2b5a87586738073805287b0b2a082a0873063b8a8b782b6b376a2b5a0b5b3a5b0a58673807380a2b05287b0b2a082a0a370873063b8a8b782b6b376a2b5a0b5b3a58673807380a2b05287b0b2a082a0a3706370652063b8a8b782b6b376a2b5b0a586738073)) = box30328_25_gram491_run32 := by decide +kernel

private def box30328_25_gram491_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram491_run32.bind (run row30328Orientation.signs 32 0x6520658760736052653232708760873063b86587b38772858073805287b082a08670873082b6a2b5a87586738073805287b0b2a082a0873063b8a8b782b6b376a2b5a0b5b3a5b0a586738073))).map Grid.toRows)
private def box30328_25_gram491_run64 : Option (Grid 12) := box30328_25_gram491_run64Rows.map Grid.ofRows
private theorem box30328_25_gram491_run64_eq : (box30328_25_gram491_run32.bind (run row30328Orientation.signs 32 0x6520658760736052653232708760873063b86587b38772858073805287b082a08670873082b6a2b5a87586738073805287b0b2a082a0873063b8a8b782b6b376a2b5a0b5b3a5b0a586738073)) = box30328_25_gram491_run64 := by decide +kernel

private def box30328_25_gram491_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram491_run64.bind (run row30328Orientation.signs 6 0x652065876073605265323270))).map Grid.toRows)
private def box30328_25_gram491_run96 : Option (Grid 12) := box30328_25_gram491_run96Rows.map Grid.ofRows
private theorem box30328_25_gram491_run96_eq : (box30328_25_gram491_run64.bind (run row30328Orientation.signs 6 0x652065876073605265323270)) = box30328_25_gram491_run96 := by decide +kernel

private theorem box30328_25_gram491_run : box30328_25_gram487_right.bind (run row30328Orientation.signs 102 0x6520658760736052653232708760873063b86587b38772858073805287b082a08670873082b6a2b5a87586738073805287b0b2a082a0873063b8a8b782b6b376a2b5a0b5b3a5b0a58673807380a2b05287b0b2a082a0a370873063b8a8b782b6b376a2b5a0b5b3a58673807380a2b05287b0b2a082a0a3706370652063b8a8b782b6b376a2b5b0a586738073a8536072b05287b0b2a0637063b8b376a2b572b5a0b5b3a5b0a56072b052b2a08670a370637072b5a0b5b0a5b075a0738073875363726072b2a0537032707250) = box30328_25_gram491_run96 :=
  run_from_eq row30328Orientation.signs 32 70 0x6520658760736052653232708760873063b86587b38772858073805287b082a08670873082b6a2b5a87586738073805287b0b2a082a0873063b8a8b782b6b376a2b5a0b5b3a5b0a58673807380a2b05287b0b2a082a0a370873063b8a8b782b6b376a2b5a0b5b3a58673807380a2b05287b0b2a082a0a3706370652063b8a8b782b6b376a2b5b0a586738073a8536072b05287b0b2a0637063b8b376a2b572b5a0b5b3a5b0a56072b052b2a08670a370637072b5a0b5b0a5b075a0738073875363726072b2a0537032707250 box30328_25_gram491_run0_eq (run_from_eq row30328Orientation.signs 32 38 0x6520658760736052653232708760873063b86587b38772858073805287b082a08670873082b6a2b5a87586738073805287b0b2a082a0873063b8a8b782b6b376a2b5a0b5b3a5b0a58673807380a2b05287b0b2a082a0a370873063b8a8b782b6b376a2b5a0b5b3a58673807380a2b05287b0b2a082a0a3706370652063b8a8b782b6b376a2b5b0a586738073 box30328_25_gram491_run32_eq (run_from_eq row30328Orientation.signs 32 6 0x6520658760736052653232708760873063b86587b38772858073805287b082a08670873082b6a2b5a87586738073805287b0b2a082a0873063b8a8b782b6b376a2b5a0b5b3a5b0a586738073 box30328_25_gram491_run64_eq (box30328_25_gram491_run96_eq)))

def box30328_25_gram491 : Tree 12 := .close 102 0x6520658760736052653232708760873063b86587b38772858073805287b082a08670873082b6a2b5a87586738073805287b0b2a082a0873063b8a8b782b6b376a2b5a0b5b3a5b0a58673807380a2b05287b0b2a082a0a370873063b8a8b782b6b376a2b5a0b5b3a58673807380a2b05287b0b2a082a0a3706370652063b8a8b782b6b376a2b5b0a586738073a8536072b05287b0b2a0637063b8b376a2b572b5a0b5b3a5b0a56072b052b2a08670a370637072b5a0b5b0a5b075a0738073875363726072b2a0537032707250
private theorem box30328_25_gram491_checked : box30328_25_gram491.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram487_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram491_run (by decide +kernel)

def box30328_25_gram487 : Tree 12 := .split 13 0xb05272b571a5a1b0b2a0b0a5b052b2a0a0b5b0a5b052b2512150 0 7 (83839848594065) box30328_25_gram488 box30328_25_gram491
private theorem box30328_25_gram487_checked : box30328_25_gram487.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram479_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram487_run box30328_25_gram487_left_eq box30328_25_gram487_right_eq box30328_25_gram488_checked box30328_25_gram491_checked

def box30328_25_gram479 : Tree 12 := .split 1 0xba75 0 5 (197249577080042) box30328_25_gram480 box30328_25_gram487
theorem box30328_25_gram479_checked : box30328_25_gram479.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram471_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram479_run box30328_25_gram479_left_eq box30328_25_gram479_right_eq box30328_25_gram480_checked box30328_25_gram487_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
