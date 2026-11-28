module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram628_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram629_run0 : Option (Grid 12) := box30328_30_gram629_run0Rows.map Grid.ofRows
private theorem box30328_30_gram629_run0_eq : (box30328_30_gram628_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_30_gram629_run0 := by decide +kernel

private theorem box30328_30_gram629_run : box30328_30_gram628_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_30_gram629_run0 :=
  box30328_30_gram629_run0_eq

private def box30328_30_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram629_run0 0 0 0 5 (175832058244277) false).map Grid.toRows)
private def box30328_30_gram629_left : Option (Grid 12) := box30328_30_gram629_leftRows.map Grid.ofRows
private theorem box30328_30_gram629_left_eq : splitChild? row30328Orientation.signs box30328_30_gram629_run0 0 0 0 5 (175832058244277) false = box30328_30_gram629_left := by decide +kernel

private def box30328_30_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram629_run0 0 0 0 5 (175832058244277) true).map Grid.toRows)
private def box30328_30_gram629_right : Option (Grid 12) := box30328_30_gram629_rightRows.map Grid.ofRows
private theorem box30328_30_gram629_right_eq : splitChild? row30328Orientation.signs box30328_30_gram629_run0 0 0 0 5 (175832058244277) true = box30328_30_gram629_right := by decide +kernel

private def box30328_30_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram629_left.bind (run row30328Orientation.signs 32 0xb052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_30_gram630_run0 : Option (Grid 12) := box30328_30_gram630_run0Rows.map Grid.ofRows
private theorem box30328_30_gram630_run0_eq : (box30328_30_gram629_left.bind (run row30328Orientation.signs 32 0xb052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b052a0512150)) = box30328_30_gram630_run0 := by decide +kernel

private def box30328_30_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram630_run0.bind (run row30328Orientation.signs 8 0xb052a051a1b0b2a072b5a0b571a5b0a5))).map Grid.toRows)
private def box30328_30_gram630_run32 : Option (Grid 12) := box30328_30_gram630_run32Rows.map Grid.ofRows
private theorem box30328_30_gram630_run32_eq : (box30328_30_gram630_run0.bind (run row30328Orientation.signs 8 0xb052a051a1b0b2a072b5a0b571a5b0a5)) = box30328_30_gram630_run32 := by decide +kernel

private theorem box30328_30_gram630_run : box30328_30_gram629_left.bind (run row30328Orientation.signs 40 0xb052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b052a0512150) = box30328_30_gram630_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0xb052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b052a0512150 box30328_30_gram630_run0_eq (box30328_30_gram630_run32_eq)

private def box30328_30_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram630_run32 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram630_left : Option (Grid 12) := box30328_30_gram630_leftRows.map Grid.ofRows
private theorem box30328_30_gram630_left_eq : splitChild? row30328Orientation.signs box30328_30_gram630_run32 0 0 0 7 (86013174373092) false = box30328_30_gram630_left := by decide +kernel

private def box30328_30_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram630_run32 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram630_right : Option (Grid 12) := box30328_30_gram630_rightRows.map Grid.ofRows
private theorem box30328_30_gram630_right_eq : splitChild? row30328Orientation.signs box30328_30_gram630_run32 0 0 0 7 (86013174373092) true = box30328_30_gram630_right := by decide +kernel

private def box30328_30_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram630_left.bind (run row30328Orientation.signs 32 0x763063b8b387b386638587656583607386535382607287328532653272a063707630321063b882b6a2b56073865382536572a07260726532b27172a0b37063703170b3105310321063b8a2b5b1a5867382738753a172a0726072b052b271b071a05171b072a0b37063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b071b072a0b37063703170b310a2b5b1a5a1753172a0726072b052b271b071a051a1b071b072a032703170a2b5b1a5a172a072b052b271b071a051a1b071b072a0))).map Grid.toRows)
private def box30328_30_gram631_run0 : Option (Grid 12) := box30328_30_gram631_run0Rows.map Grid.ofRows
private theorem box30328_30_gram631_run0_eq : (box30328_30_gram630_left.bind (run row30328Orientation.signs 32 0x763063b8b387b386638587656583607386535382607287328532653272a063707630321063b882b6a2b56073865382536572a07260726532b27172a0b37063703170b3105310321063b8a2b5b1a5867382738753a172a0726072b052b271b071a05171b072a0b37063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b071b072a0b37063703170b310a2b5b1a5a1753172a0726072b052b271b071a051a1b071b072a032703170a2b5b1a5a172a072b052b271b071a051a1b071b072a0)) = box30328_30_gram631_run0 := by decide +kernel

private def box30328_30_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram631_run0.bind (run row30328Orientation.signs 32 0x763063b8b387b386638587656583607386535382607287328532653272a063707630321063b882b6a2b56073865382536572a07260726532b27172a0b37063703170b3105310321063b8a2b5b1a5867382738753a172a0726072b052b271b071a05171b072a0b37063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b0))).map Grid.toRows)
private def box30328_30_gram631_run32 : Option (Grid 12) := box30328_30_gram631_run32Rows.map Grid.ofRows
private theorem box30328_30_gram631_run32_eq : (box30328_30_gram631_run0.bind (run row30328Orientation.signs 32 0x763063b8b387b386638587656583607386535382607287328532653272a063707630321063b882b6a2b56073865382536572a07260726532b27172a0b37063703170b3105310321063b8a2b5b1a5867382738753a172a0726072b052b271b071a05171b072a0b37063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b0)) = box30328_30_gram631_run32 := by decide +kernel

private def box30328_30_gram631_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram631_run32.bind (run row30328Orientation.signs 32 0x763063b8b387b386638587656583607386535382607287328532653272a063707630321063b882b6a2b56073865382536572a07260726532b27172a0b37063703170b3105310321063b8a2b5))).map Grid.toRows)
private def box30328_30_gram631_run64 : Option (Grid 12) := box30328_30_gram631_run64Rows.map Grid.ofRows
private theorem box30328_30_gram631_run64_eq : (box30328_30_gram631_run32.bind (run row30328Orientation.signs 32 0x763063b8b387b386638587656583607386535382607287328532653272a063707630321063b882b6a2b56073865382536572a07260726532b27172a0b37063703170b3105310321063b8a2b5)) = box30328_30_gram631_run64 := by decide +kernel

private def box30328_30_gram631_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram631_run64.bind (run row30328Orientation.signs 6 0x763063b8b387b38663858765))).map Grid.toRows)
private def box30328_30_gram631_run96 : Option (Grid 12) := box30328_30_gram631_run96Rows.map Grid.ofRows
private theorem box30328_30_gram631_run96_eq : (box30328_30_gram631_run64.bind (run row30328Orientation.signs 6 0x763063b8b387b38663858765)) = box30328_30_gram631_run96 := by decide +kernel

private theorem box30328_30_gram631_run : box30328_30_gram630_left.bind (run row30328Orientation.signs 102 0x763063b8b387b386638587656583607386535382607287328532653272a063707630321063b882b6a2b56073865382536572a07260726532b27172a0b37063703170b3105310321063b8a2b5b1a5867382738753a172a0726072b052b271b071a05171b072a0b37063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b071b072a0b37063703170b310a2b5b1a5a1753172a0726072b052b271b071a051a1b071b072a032703170a2b5b1a5a172a072b052b271b071a051a1b071b072a0) = box30328_30_gram631_run96 :=
  run_from_eq row30328Orientation.signs 32 70 0x763063b8b387b386638587656583607386535382607287328532653272a063707630321063b882b6a2b56073865382536572a07260726532b27172a0b37063703170b3105310321063b8a2b5b1a5867382738753a172a0726072b052b271b071a05171b072a0b37063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b071b072a0b37063703170b310a2b5b1a5a1753172a0726072b052b271b071a051a1b071b072a032703170a2b5b1a5a172a072b052b271b071a051a1b071b072a0 box30328_30_gram631_run0_eq (run_from_eq row30328Orientation.signs 32 38 0x763063b8b387b386638587656583607386535382607287328532653272a063707630321063b882b6a2b56073865382536572a07260726532b27172a0b37063703170b3105310321063b8a2b5b1a5867382738753a172a0726072b052b271b071a05171b072a0b37063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b0 box30328_30_gram631_run32_eq (run_from_eq row30328Orientation.signs 32 6 0x763063b8b387b386638587656583607386535382607287328532653272a063707630321063b882b6a2b56073865382536572a07260726532b27172a0b37063703170b3105310321063b8a2b5 box30328_30_gram631_run64_eq (box30328_30_gram631_run96_eq)))

def box30328_30_gram631 : Tree 12 := .close 102 0x763063b8b387b386638587656583607386535382607287328532653272a063707630321063b882b6a2b56073865382536572a07260726532b27172a0b37063703170b3105310321063b8a2b5b1a5867382738753a172a0726072b052b271b071a05171b072a0b37063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b071b072a0b37063703170b310a2b5b1a5a1753172a0726072b052b271b071a051a1b071b072a032703170a2b5b1a5a172a072b052b271b071a051a1b071b072a0
private theorem box30328_30_gram631_checked : box30328_30_gram631.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram630_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram631_run (by decide +kernel)

private def box30328_30_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram630_right.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_30_gram632_run0 : Option (Grid 12) := box30328_30_gram632_run0Rows.map Grid.ofRows
private theorem box30328_30_gram632_run0_eq : (box30328_30_gram630_right.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_30_gram632_run0 := by decide +kernel

private theorem box30328_30_gram632_run : box30328_30_gram630_right.bind (run row30328Orientation.signs 1 0x72a0) = box30328_30_gram632_run0 :=
  box30328_30_gram632_run0_eq

private def box30328_30_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram632_run0 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram632_left : Option (Grid 12) := box30328_30_gram632_leftRows.map Grid.ofRows
private theorem box30328_30_gram632_left_eq : splitChild? row30328Orientation.signs box30328_30_gram632_run0 0 0 5 7 (-159934907026389) false = box30328_30_gram632_left := by decide +kernel

private def box30328_30_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram632_run0 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram632_right : Option (Grid 12) := box30328_30_gram632_rightRows.map Grid.ofRows
private theorem box30328_30_gram632_right_eq : splitChild? row30328Orientation.signs box30328_30_gram632_run0 0 0 5 7 (-159934907026389) true = box30328_30_gram632_right := by decide +kernel

private def box30328_30_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram632_left.bind (run row30328Orientation.signs 32 0x6052652065878765607365328730321063b8b3a586738073875365728052b370b310531063b882b6b1a5b0a5867387b063703170873063b886738253b3a2a37231726072b0528052a051a1b071b072a0327063b8b3a782b6a2b586738253b2a072a0a3706370327063b8b3a7a2b5a0b5b1a5b0a586736072b052a051a1b0b2a082a072a0a37063708230a8b7a2b572b5a0b5b1a571a5b0a5ba758073a853875360725370))).map Grid.toRows)
private def box30328_30_gram633_run0 : Option (Grid 12) := box30328_30_gram633_run0Rows.map Grid.ofRows
private theorem box30328_30_gram633_run0_eq : (box30328_30_gram632_left.bind (run row30328Orientation.signs 32 0x6052652065878765607365328730321063b8b3a586738073875365728052b370b310531063b882b6b1a5b0a5867387b063703170873063b886738253b3a2a37231726072b0528052a051a1b071b072a0327063b8b3a782b6a2b586738253b2a072a0a3706370327063b8b3a7a2b5a0b5b1a5b0a586736072b052a051a1b0b2a082a072a0a37063708230a8b7a2b572b5a0b5b1a571a5b0a5ba758073a853875360725370)) = box30328_30_gram633_run0 := by decide +kernel

private def box30328_30_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram633_run0.bind (run row30328Orientation.signs 32 0x6052652065878765607365328730321063b8b3a586738073875365728052b370b310531063b882b6b1a5b0a5867387b063703170873063b886738253b3a2a37231726072b0528052a051a1b071b072a0327063b8b3a782b6a2b586738253b2a072a0a370))).map Grid.toRows)
private def box30328_30_gram633_run32 : Option (Grid 12) := box30328_30_gram633_run32Rows.map Grid.ofRows
private theorem box30328_30_gram633_run32_eq : (box30328_30_gram633_run0.bind (run row30328Orientation.signs 32 0x6052652065878765607365328730321063b8b3a586738073875365728052b370b310531063b882b6b1a5b0a5867387b063703170873063b886738253b3a2a37231726072b0528052a051a1b071b072a0327063b8b3a782b6a2b586738253b2a072a0a370)) = box30328_30_gram633_run32 := by decide +kernel

private def box30328_30_gram633_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram633_run32.bind (run row30328Orientation.signs 18 0x6052652065878765607365328730321063b8b3a586738073875365728052b370b3105310))).map Grid.toRows)
private def box30328_30_gram633_run64 : Option (Grid 12) := box30328_30_gram633_run64Rows.map Grid.ofRows
private theorem box30328_30_gram633_run64_eq : (box30328_30_gram633_run32.bind (run row30328Orientation.signs 18 0x6052652065878765607365328730321063b8b3a586738073875365728052b370b3105310)) = box30328_30_gram633_run64 := by decide +kernel

private theorem box30328_30_gram633_run : box30328_30_gram632_left.bind (run row30328Orientation.signs 82 0x6052652065878765607365328730321063b8b3a586738073875365728052b370b310531063b882b6b1a5b0a5867387b063703170873063b886738253b3a2a37231726072b0528052a051a1b071b072a0327063b8b3a782b6a2b586738253b2a072a0a3706370327063b8b3a7a2b5a0b5b1a5b0a586736072b052a051a1b0b2a082a072a0a37063708230a8b7a2b572b5a0b5b1a571a5b0a5ba758073a853875360725370) = box30328_30_gram633_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x6052652065878765607365328730321063b8b3a586738073875365728052b370b310531063b882b6b1a5b0a5867387b063703170873063b886738253b3a2a37231726072b0528052a051a1b071b072a0327063b8b3a782b6a2b586738253b2a072a0a3706370327063b8b3a7a2b5a0b5b1a5b0a586736072b052a051a1b0b2a082a072a0a37063708230a8b7a2b572b5a0b5b1a571a5b0a5ba758073a853875360725370 box30328_30_gram633_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x6052652065878765607365328730321063b8b3a586738073875365728052b370b310531063b882b6b1a5b0a5867387b063703170873063b886738253b3a2a37231726072b0528052a051a1b071b072a0327063b8b3a782b6a2b586738253b2a072a0a370 box30328_30_gram633_run32_eq (box30328_30_gram633_run64_eq))

def box30328_30_gram633 : Tree 12 := .close 82 0x6052652065878765607365328730321063b8b3a586738073875365728052b370b310531063b882b6b1a5b0a5867387b063703170873063b886738253b3a2a37231726072b0528052a051a1b071b072a0327063b8b3a782b6a2b586738253b2a072a0a3706370327063b8b3a7a2b5a0b5b1a5b0a586736072b052a051a1b0b2a082a072a0a37063708230a8b7a2b572b5a0b5b1a571a5b0a5ba758073a853875360725370
private theorem box30328_30_gram633_checked : box30328_30_gram633.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram632_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram633_run (by decide +kernel)

private def box30328_30_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram632_right.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073726380526532873063b882b6867587658253657280528732653282a0873063b8a8b782b680b6a2b5b3a586738073a8538753b2a06370b3105310321063b8b1a5867363a2a0726072b071a05187b0a1b071b072a063703170b310b3a7a2b5b1a580733172a0726072b052b071a05187b0a1b071b0b2a072a0a370327065a7a2b572b5a0b5b1a571a5b0a5ba75b275))).map Grid.toRows)
private def box30328_30_gram634_run0 : Option (Grid 12) := box30328_30_gram634_run0Rows.map Grid.ofRows
private theorem box30328_30_gram634_run0_eq : (box30328_30_gram632_right.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073726380526532873063b882b6867587658253657280528732653282a0873063b8a8b782b680b6a2b5b3a586738073a8538753b2a06370b3105310321063b8b1a5867363a2a0726072b071a05187b0a1b071b072a063703170b310b3a7a2b5b1a580733172a0726072b052b071a05187b0a1b071b0b2a072a0a370327065a7a2b572b5a0b5b1a571a5b0a5ba75b275)) = box30328_30_gram634_run0 := by decide +kernel

private def box30328_30_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram634_run0.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073726380526532873063b882b6867587658253657280528732653282a0873063b8a8b782b680b6a2b5b3a586738073a8538753b2a06370b3105310321063b8b1a5867363a2a0726072b071a05187b0))).map Grid.toRows)
private def box30328_30_gram634_run32 : Option (Grid 12) := box30328_30_gram634_run32Rows.map Grid.ofRows
private theorem box30328_30_gram634_run32_eq : (box30328_30_gram634_run0.bind (run row30328Orientation.signs 32 0x8520857682767685728586758073726380526532873063b882b6867587658253657280528732653282a0873063b8a8b782b680b6a2b5b3a586738073a8538753b2a06370b3105310321063b8b1a5867363a2a0726072b071a05187b0)) = box30328_30_gram634_run32 := by decide +kernel

private def box30328_30_gram634_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram634_run32.bind (run row30328Orientation.signs 14 0x8520857682767685728586758073726380526532873063b882b68675))).map Grid.toRows)
private def box30328_30_gram634_run64 : Option (Grid 12) := box30328_30_gram634_run64Rows.map Grid.ofRows
private theorem box30328_30_gram634_run64_eq : (box30328_30_gram634_run32.bind (run row30328Orientation.signs 14 0x8520857682767685728586758073726380526532873063b882b68675)) = box30328_30_gram634_run64 := by decide +kernel

private theorem box30328_30_gram634_run : box30328_30_gram632_right.bind (run row30328Orientation.signs 78 0x8520857682767685728586758073726380526532873063b882b6867587658253657280528732653282a0873063b8a8b782b680b6a2b5b3a586738073a8538753b2a06370b3105310321063b8b1a5867363a2a0726072b071a05187b0a1b071b072a063703170b310b3a7a2b5b1a580733172a0726072b052b071a05187b0a1b071b0b2a072a0a370327065a7a2b572b5a0b5b1a571a5b0a5ba75b275) = box30328_30_gram634_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x8520857682767685728586758073726380526532873063b882b6867587658253657280528732653282a0873063b8a8b782b680b6a2b5b3a586738073a8538753b2a06370b3105310321063b8b1a5867363a2a0726072b071a05187b0a1b071b072a063703170b310b3a7a2b5b1a580733172a0726072b052b071a05187b0a1b071b0b2a072a0a370327065a7a2b572b5a0b5b1a571a5b0a5ba75b275 box30328_30_gram634_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x8520857682767685728586758073726380526532873063b882b6867587658253657280528732653282a0873063b8a8b782b680b6a2b5b3a586738073a8538753b2a06370b3105310321063b8b1a5867363a2a0726072b071a05187b0 box30328_30_gram634_run32_eq (box30328_30_gram634_run64_eq))

def box30328_30_gram634 : Tree 12 := .close 78 0x8520857682767685728586758073726380526532873063b882b6867587658253657280528732653282a0873063b8a8b782b680b6a2b5b3a586738073a8538753b2a06370b3105310321063b8b1a5867363a2a0726072b071a05187b0a1b071b072a063703170b310b3a7a2b5b1a580733172a0726072b052b071a05187b0a1b071b0b2a072a0a370327065a7a2b572b5a0b5b1a571a5b0a5ba75b275
private theorem box30328_30_gram634_checked : box30328_30_gram634.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram632_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram634_run (by decide +kernel)

def box30328_30_gram632 : Tree 12 := .split 1 0x72a0 5 7 (-159934907026389) box30328_30_gram633 box30328_30_gram634
private theorem box30328_30_gram632_checked : box30328_30_gram632.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram630_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram632_run box30328_30_gram632_left_eq box30328_30_gram632_right_eq box30328_30_gram633_checked box30328_30_gram634_checked

def box30328_30_gram630 : Tree 12 := .split 40 0xb052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b052a0512150 0 7 (86013174373092) box30328_30_gram631 box30328_30_gram632
private theorem box30328_30_gram630_checked : box30328_30_gram630.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram629_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram630_run box30328_30_gram630_left_eq box30328_30_gram630_right_eq box30328_30_gram631_checked box30328_30_gram632_checked

private def box30328_30_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram629_right.bind (run row30328Orientation.signs 17 0x6372327072b5b2a0b0a5a051a1b0b052b2a0a0b5b052b2a0a0b5b0a5b05272502150))).map Grid.toRows)
private def box30328_30_gram635_run0 : Option (Grid 12) := box30328_30_gram635_run0Rows.map Grid.ofRows
private theorem box30328_30_gram635_run0_eq : (box30328_30_gram629_right.bind (run row30328Orientation.signs 17 0x6372327072b5b2a0b0a5a051a1b0b052b2a0a0b5b052b2a0a0b5b0a5b05272502150)) = box30328_30_gram635_run0 := by decide +kernel

private theorem box30328_30_gram635_run : box30328_30_gram629_right.bind (run row30328Orientation.signs 17 0x6372327072b5b2a0b0a5a051a1b0b052b2a0a0b5b052b2a0a0b5b0a5b05272502150) = box30328_30_gram635_run0 :=
  box30328_30_gram635_run0_eq

private def box30328_30_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram635_run0 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram635_left : Option (Grid 12) := box30328_30_gram635_leftRows.map Grid.ofRows
private theorem box30328_30_gram635_left_eq : splitChild? row30328Orientation.signs box30328_30_gram635_run0 0 0 0 7 (86013174373092) false = box30328_30_gram635_left := by decide +kernel

private def box30328_30_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram635_run0 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram635_right : Option (Grid 12) := box30328_30_gram635_rightRows.map Grid.ofRows
private theorem box30328_30_gram635_right_eq : splitChild? row30328Orientation.signs box30328_30_gram635_run0 0 0 0 7 (86013174373092) true = box30328_30_gram635_right := by decide +kernel

private def box30328_30_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram635_left.bind (run row30328Orientation.signs 18 0x72a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052))).map Grid.toRows)
private def box30328_30_gram636_run0 : Option (Grid 12) := box30328_30_gram636_run0Rows.map Grid.ofRows
private theorem box30328_30_gram636_run0_eq : (box30328_30_gram635_left.bind (run row30328Orientation.signs 18 0x72a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052)) = box30328_30_gram636_run0 := by decide +kernel

private theorem box30328_30_gram636_run : box30328_30_gram635_left.bind (run row30328Orientation.signs 18 0x72a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052) = box30328_30_gram636_run0 :=
  box30328_30_gram636_run0_eq

private def box30328_30_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram636_run0 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram636_left : Option (Grid 12) := box30328_30_gram636_leftRows.map Grid.ofRows
private theorem box30328_30_gram636_left_eq : splitChild? row30328Orientation.signs box30328_30_gram636_run0 0 0 5 7 (-159934907026389) false = box30328_30_gram636_left := by decide +kernel

private def box30328_30_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram636_run0 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram636_right : Option (Grid 12) := box30328_30_gram636_rightRows.map Grid.ofRows
private theorem box30328_30_gram636_right_eq : splitChild? row30328Orientation.signs box30328_30_gram636_run0 0 0 5 7 (-159934907026389) true = box30328_30_gram636_right := by decide +kernel

private def box30328_30_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram636_left.bind (run row30328Orientation.signs 32 0x2065658360738653538260728532653282a063707630321063b8a8b782b6b3a586738073a8538753b3706370b310531063b83170b0a58673b3a26572a3723172607271b072a06370327063b8b3a7a2b5a3726072b052a051a1b0b2a072a08670a2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051a1b0b2a072b5a0b5b3a571a5b0a5ba7580738753607253703270))).map Grid.toRows)
private def box30328_30_gram637_run0 : Option (Grid 12) := box30328_30_gram637_run0Rows.map Grid.ofRows
private theorem box30328_30_gram637_run0_eq : (box30328_30_gram636_left.bind (run row30328Orientation.signs 32 0x2065658360738653538260728532653282a063707630321063b8a8b782b6b3a586738073a8538753b3706370b310531063b83170b0a58673b3a26572a3723172607271b072a06370327063b8b3a7a2b5a3726072b052a051a1b0b2a072a08670a2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051a1b0b2a072b5a0b5b3a571a5b0a5ba7580738753607253703270)) = box30328_30_gram637_run0 := by decide +kernel

private def box30328_30_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram637_run0.bind (run row30328Orientation.signs 32 0x2065658360738653538260728532653282a063707630321063b8a8b782b6b3a586738073a8538753b3706370b310531063b83170b0a58673b3a26572a3723172607271b072a06370327063b8b3a7a2b5a3726072b052))).map Grid.toRows)
private def box30328_30_gram637_run32 : Option (Grid 12) := box30328_30_gram637_run32Rows.map Grid.ofRows
private theorem box30328_30_gram637_run32_eq : (box30328_30_gram637_run0.bind (run row30328Orientation.signs 32 0x2065658360738653538260728532653282a063707630321063b8a8b782b6b3a586738073a8538753b3706370b310531063b83170b0a58673b3a26572a3723172607271b072a06370327063b8b3a7a2b5a3726072b052)) = box30328_30_gram637_run32 := by decide +kernel

private def box30328_30_gram637_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram637_run32.bind (run row30328Orientation.signs 11 0x2065658360738653538260728532653282a063707630))).map Grid.toRows)
private def box30328_30_gram637_run64 : Option (Grid 12) := box30328_30_gram637_run64Rows.map Grid.ofRows
private theorem box30328_30_gram637_run64_eq : (box30328_30_gram637_run32.bind (run row30328Orientation.signs 11 0x2065658360738653538260728532653282a063707630)) = box30328_30_gram637_run64 := by decide +kernel

private theorem box30328_30_gram637_run : box30328_30_gram636_left.bind (run row30328Orientation.signs 75 0x2065658360738653538260728532653282a063707630321063b8a8b782b6b3a586738073a8538753b3706370b310531063b83170b0a58673b3a26572a3723172607271b072a06370327063b8b3a7a2b5a3726072b052a051a1b0b2a072a08670a2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051a1b0b2a072b5a0b5b3a571a5b0a5ba7580738753607253703270) = box30328_30_gram637_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x2065658360738653538260728532653282a063707630321063b8a8b782b6b3a586738073a8538753b3706370b310531063b83170b0a58673b3a26572a3723172607271b072a06370327063b8b3a7a2b5a3726072b052a051a1b0b2a072a08670a2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051a1b0b2a072b5a0b5b3a571a5b0a5ba7580738753607253703270 box30328_30_gram637_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x2065658360738653538260728532653282a063707630321063b8a8b782b6b3a586738073a8538753b3706370b310531063b83170b0a58673b3a26572a3723172607271b072a06370327063b8b3a7a2b5a3726072b052 box30328_30_gram637_run32_eq (box30328_30_gram637_run64_eq))

def box30328_30_gram637 : Tree 12 := .close 75 0x2065658360738653538260728532653282a063707630321063b8a8b782b6b3a586738073a8538753b3706370b310531063b83170b0a58673b3a26572a3723172607271b072a06370327063b8b3a7a2b5a3726072b052a051a1b0b2a072a08670a2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051a1b0b2a072b5a0b5b3a571a5b0a5ba7580738753607253703270
private theorem box30328_30_gram637_checked : box30328_30_gram637.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram636_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram637_run (by decide +kernel)

private def box30328_30_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram636_right.bind (run row30328Orientation.signs 32 0x207676857285867582756073876372637063657260728732653272a0637087307630321063b882b680b6b3a5867380738753a0726072a051a1b072a0b37063703170b310531063b8a2b58673a0726072b052b071a051a1b071b0b2a072a0b37063703170b31063b8a2b5b1a586733172a0726072b052b071a051a1b071b0b2a072a0b3706370b310a2b5b1a53172a0726072b052b071a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5ba75b27587535370))).map Grid.toRows)
private def box30328_30_gram638_run0 : Option (Grid 12) := box30328_30_gram638_run0Rows.map Grid.ofRows
private theorem box30328_30_gram638_run0_eq : (box30328_30_gram636_right.bind (run row30328Orientation.signs 32 0x207676857285867582756073876372637063657260728732653272a0637087307630321063b882b680b6b3a5867380738753a0726072a051a1b072a0b37063703170b310531063b8a2b58673a0726072b052b071a051a1b071b0b2a072a0b37063703170b31063b8a2b5b1a586733172a0726072b052b071a051a1b071b0b2a072a0b3706370b310a2b5b1a53172a0726072b052b071a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5ba75b27587535370)) = box30328_30_gram638_run0 := by decide +kernel

private def box30328_30_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram638_run0.bind (run row30328Orientation.signs 32 0x207676857285867582756073876372637063657260728732653272a0637087307630321063b882b680b6b3a5867380738753a0726072a051a1b072a0b37063703170b310531063b8a2b58673a0726072b052b071a051a1b071b0b2a072a0b37063703170b31063b8a2b5b1a586733172a0726072b052))).map Grid.toRows)
private def box30328_30_gram638_run32 : Option (Grid 12) := box30328_30_gram638_run32Rows.map Grid.ofRows
private theorem box30328_30_gram638_run32_eq : (box30328_30_gram638_run0.bind (run row30328Orientation.signs 32 0x207676857285867582756073876372637063657260728732653272a0637087307630321063b882b680b6b3a5867380738753a0726072a051a1b072a0b37063703170b310531063b8a2b58673a0726072b052b071a051a1b071b0b2a072a0b37063703170b31063b8a2b5b1a586733172a0726072b052)) = box30328_30_gram638_run32 := by decide +kernel

private def box30328_30_gram638_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram638_run32.bind (run row30328Orientation.signs 27 0x207676857285867582756073876372637063657260728732653272a0637087307630321063b882b680b6b3a5867380738753a0726072))).map Grid.toRows)
private def box30328_30_gram638_run64 : Option (Grid 12) := box30328_30_gram638_run64Rows.map Grid.ofRows
private theorem box30328_30_gram638_run64_eq : (box30328_30_gram638_run32.bind (run row30328Orientation.signs 27 0x207676857285867582756073876372637063657260728732653272a0637087307630321063b882b680b6b3a5867380738753a0726072)) = box30328_30_gram638_run64 := by decide +kernel

private theorem box30328_30_gram638_run : box30328_30_gram636_right.bind (run row30328Orientation.signs 91 0x207676857285867582756073876372637063657260728732653272a0637087307630321063b882b680b6b3a5867380738753a0726072a051a1b072a0b37063703170b310531063b8a2b58673a0726072b052b071a051a1b071b0b2a072a0b37063703170b31063b8a2b5b1a586733172a0726072b052b071a051a1b071b0b2a072a0b3706370b310a2b5b1a53172a0726072b052b071a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5ba75b27587535370) = box30328_30_gram638_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0x207676857285867582756073876372637063657260728732653272a0637087307630321063b882b680b6b3a5867380738753a0726072a051a1b072a0b37063703170b310531063b8a2b58673a0726072b052b071a051a1b071b0b2a072a0b37063703170b31063b8a2b5b1a586733172a0726072b052b071a051a1b071b0b2a072a0b3706370b310a2b5b1a53172a0726072b052b071a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5ba75b27587535370 box30328_30_gram638_run0_eq (run_from_eq row30328Orientation.signs 32 27 0x207676857285867582756073876372637063657260728732653272a0637087307630321063b882b680b6b3a5867380738753a0726072a051a1b072a0b37063703170b310531063b8a2b58673a0726072b052b071a051a1b071b0b2a072a0b37063703170b31063b8a2b5b1a586733172a0726072b052 box30328_30_gram638_run32_eq (box30328_30_gram638_run64_eq))

def box30328_30_gram638 : Tree 12 := .close 91 0x207676857285867582756073876372637063657260728732653272a0637087307630321063b882b680b6b3a5867380738753a0726072a051a1b072a0b37063703170b310531063b8a2b58673a0726072b052b071a051a1b071b0b2a072a0b37063703170b31063b8a2b5b1a586733172a0726072b052b071a051a1b071b0b2a072a0b3706370b310a2b5b1a53172a0726072b052b071a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5ba75b27587535370
private theorem box30328_30_gram638_checked : box30328_30_gram638.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram636_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram638_run (by decide +kernel)

def box30328_30_gram636 : Tree 12 := .split 18 0x72a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052 5 7 (-159934907026389) box30328_30_gram637 box30328_30_gram638
private theorem box30328_30_gram636_checked : box30328_30_gram636.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram635_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram636_run box30328_30_gram636_left_eq box30328_30_gram636_right_eq box30328_30_gram637_checked box30328_30_gram638_checked

private def box30328_30_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram635_right.bind (run row30328Orientation.signs 20 0xb052a1b0b2a082a0a3706370a8b7a0b582738073a85387536072b052a051a1b05370327072507150))).map Grid.toRows)
private def box30328_30_gram639_run0 : Option (Grid 12) := box30328_30_gram639_run0Rows.map Grid.ofRows
private theorem box30328_30_gram639_run0_eq : (box30328_30_gram635_right.bind (run row30328Orientation.signs 20 0xb052a1b0b2a082a0a3706370a8b7a0b582738073a85387536072b052a051a1b05370327072507150)) = box30328_30_gram639_run0 := by decide +kernel

private theorem box30328_30_gram639_run : box30328_30_gram635_right.bind (run row30328Orientation.signs 20 0xb052a1b0b2a082a0a3706370a8b7a0b582738073a85387536072b052a051a1b05370327072507150) = box30328_30_gram639_run0 :=
  box30328_30_gram639_run0_eq

private def box30328_30_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram639_run0 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram639_left : Option (Grid 12) := box30328_30_gram639_leftRows.map Grid.ofRows
private theorem box30328_30_gram639_left_eq : splitChild? row30328Orientation.signs box30328_30_gram639_run0 0 0 5 7 (-159934907026389) false = box30328_30_gram639_left := by decide +kernel

private def box30328_30_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram639_run0 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram639_right : Option (Grid 12) := box30328_30_gram639_rightRows.map Grid.ofRows
private theorem box30328_30_gram639_right_eq : splitChild? row30328Orientation.signs box30328_30_gram639_run0 0 0 5 7 (-159934907026389) true = box30328_30_gram639_right := by decide +kernel

private def box30328_30_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram639_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram640_run0 : Option (Grid 12) := box30328_30_gram640_run0Rows.map Grid.ofRows
private theorem box30328_30_gram640_run0_eq : (box30328_30_gram639_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram640_run0 := by decide +kernel

private theorem box30328_30_gram640_run : box30328_30_gram639_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram640_run0 :=
  box30328_30_gram640_run0_eq

def box30328_30_gram640 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram640_checked : box30328_30_gram640.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram639_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram640_run (by decide +kernel)

private def box30328_30_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram639_right.bind (run row30328Orientation.signs 32 0x768086708760873076206073805282a063b8a8b782b6a2b5a0b5b3a586738073a8538753b2a08730b310531063b8a2b5b1a5b0a58673b0528052a051a1b0b2a063703170b31063b8b3a782b6a2b5a0b5b1a5b0a586738253a37231726072b052a051a1b0b2a0327063b8b3a7a2b572b5a0b5b3a5b1a571a5b0a5ba75867387535370))).map Grid.toRows)
private def box30328_30_gram641_run0 : Option (Grid 12) := box30328_30_gram641_run0Rows.map Grid.ofRows
private theorem box30328_30_gram641_run0_eq : (box30328_30_gram639_right.bind (run row30328Orientation.signs 32 0x768086708760873076206073805282a063b8a8b782b6a2b5a0b5b3a586738073a8538753b2a08730b310531063b8a2b5b1a5b0a58673b0528052a051a1b0b2a063703170b31063b8b3a782b6a2b5a0b5b1a5b0a586738253a37231726072b052a051a1b0b2a0327063b8b3a7a2b572b5a0b5b3a5b1a571a5b0a5ba75867387535370)) = box30328_30_gram641_run0 := by decide +kernel

private def box30328_30_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram641_run0.bind (run row30328Orientation.signs 32 0x768086708760873076206073805282a063b8a8b782b6a2b5a0b5b3a586738073a8538753b2a08730b310531063b8a2b5b1a5b0a58673b0528052a051a1b0b2a06370))).map Grid.toRows)
private def box30328_30_gram641_run32 : Option (Grid 12) := box30328_30_gram641_run32Rows.map Grid.ofRows
private theorem box30328_30_gram641_run32_eq : (box30328_30_gram641_run0.bind (run row30328Orientation.signs 32 0x768086708760873076206073805282a063b8a8b782b6a2b5a0b5b3a586738073a8538753b2a08730b310531063b8a2b5b1a5b0a58673b0528052a051a1b0b2a06370)) = box30328_30_gram641_run32 := by decide +kernel

private def box30328_30_gram641_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram641_run32.bind (run row30328Orientation.signs 1 0x7680))).map Grid.toRows)
private def box30328_30_gram641_run64 : Option (Grid 12) := box30328_30_gram641_run64Rows.map Grid.ofRows
private theorem box30328_30_gram641_run64_eq : (box30328_30_gram641_run32.bind (run row30328Orientation.signs 1 0x7680)) = box30328_30_gram641_run64 := by decide +kernel

private theorem box30328_30_gram641_run : box30328_30_gram639_right.bind (run row30328Orientation.signs 65 0x768086708760873076206073805282a063b8a8b782b6a2b5a0b5b3a586738073a8538753b2a08730b310531063b8a2b5b1a5b0a58673b0528052a051a1b0b2a063703170b31063b8b3a782b6a2b5a0b5b1a5b0a586738253a37231726072b052a051a1b0b2a0327063b8b3a7a2b572b5a0b5b3a5b1a571a5b0a5ba75867387535370) = box30328_30_gram641_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x768086708760873076206073805282a063b8a8b782b6a2b5a0b5b3a586738073a8538753b2a08730b310531063b8a2b5b1a5b0a58673b0528052a051a1b0b2a063703170b31063b8b3a782b6a2b5a0b5b1a5b0a586738253a37231726072b052a051a1b0b2a0327063b8b3a7a2b572b5a0b5b3a5b1a571a5b0a5ba75867387535370 box30328_30_gram641_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x768086708760873076206073805282a063b8a8b782b6a2b5a0b5b3a586738073a8538753b2a08730b310531063b8a2b5b1a5b0a58673b0528052a051a1b0b2a06370 box30328_30_gram641_run32_eq (box30328_30_gram641_run64_eq))

def box30328_30_gram641 : Tree 12 := .close 65 0x768086708760873076206073805282a063b8a8b782b6a2b5a0b5b3a586738073a8538753b2a08730b310531063b8a2b5b1a5b0a58673b0528052a051a1b0b2a063703170b31063b8b3a782b6a2b5a0b5b1a5b0a586738253a37231726072b052a051a1b0b2a0327063b8b3a7a2b572b5a0b5b3a5b1a571a5b0a5ba75867387535370
private theorem box30328_30_gram641_checked : box30328_30_gram641.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram639_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram641_run (by decide +kernel)

def box30328_30_gram639 : Tree 12 := .split 20 0xb052a1b0b2a082a0a3706370a8b7a0b582738073a85387536072b052a051a1b05370327072507150 5 7 (-159934907026389) box30328_30_gram640 box30328_30_gram641
private theorem box30328_30_gram639_checked : box30328_30_gram639.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram635_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram639_run box30328_30_gram639_left_eq box30328_30_gram639_right_eq box30328_30_gram640_checked box30328_30_gram641_checked

def box30328_30_gram635 : Tree 12 := .split 17 0x6372327072b5b2a0b0a5a051a1b0b052b2a0a0b5b052b2a0a0b5b0a5b05272502150 0 7 (86013174373092) box30328_30_gram636 box30328_30_gram639
private theorem box30328_30_gram635_checked : box30328_30_gram635.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram629_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram635_run box30328_30_gram635_left_eq box30328_30_gram635_right_eq box30328_30_gram636_checked box30328_30_gram639_checked

def box30328_30_gram629 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (175832058244277) box30328_30_gram630 box30328_30_gram635
theorem box30328_30_gram629_checked : box30328_30_gram629.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram628_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram629_run box30328_30_gram629_left_eq box30328_30_gram629_right_eq box30328_30_gram630_checked box30328_30_gram635_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
