module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_22_gram355_run : box30328_22_gram354_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram354_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram354_left

private def box30328_22_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram354_left 0 0 0 5 (185218842860347) false).map Grid.toRows)
private def box30328_22_gram355_left : Option (Grid 12) := box30328_22_gram355_leftRows.map Grid.ofRows
private theorem box30328_22_gram355_left_eq : splitChild? row30328Orientation.signs box30328_22_gram354_left 0 0 0 5 (185218842860347) false = box30328_22_gram355_left := by decide +kernel

private def box30328_22_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram354_left 0 0 0 5 (185218842860347) true).map Grid.toRows)
private def box30328_22_gram355_right : Option (Grid 12) := box30328_22_gram355_rightRows.map Grid.ofRows
private theorem box30328_22_gram355_right_eq : splitChild? row30328Orientation.signs box30328_22_gram354_left 0 0 0 5 (185218842860347) true = box30328_22_gram355_right := by decide +kernel

private theorem box30328_22_gram356_run : box30328_22_gram355_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram355_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram355_left

private def box30328_22_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram355_left 0 0 0 7 (93948630028776) false).map Grid.toRows)
private def box30328_22_gram356_left : Option (Grid 12) := box30328_22_gram356_leftRows.map Grid.ofRows
private theorem box30328_22_gram356_left_eq : splitChild? row30328Orientation.signs box30328_22_gram355_left 0 0 0 7 (93948630028776) false = box30328_22_gram356_left := by decide +kernel

private def box30328_22_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram355_left 0 0 0 7 (93948630028776) true).map Grid.toRows)
private def box30328_22_gram356_right : Option (Grid 12) := box30328_22_gram356_rightRows.map Grid.ofRows
private theorem box30328_22_gram356_right_eq : splitChild? row30328Orientation.signs box30328_22_gram355_left 0 0 0 7 (93948630028776) true = box30328_22_gram356_right := by decide +kernel

private theorem box30328_22_gram357_run : box30328_22_gram356_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram356_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram356_left

private def box30328_22_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram356_left 0 0 5 7 (-187146056203559) false).map Grid.toRows)
private def box30328_22_gram357_left : Option (Grid 12) := box30328_22_gram357_leftRows.map Grid.ofRows
private theorem box30328_22_gram357_left_eq : splitChild? row30328Orientation.signs box30328_22_gram356_left 0 0 5 7 (-187146056203559) false = box30328_22_gram357_left := by decide +kernel

private def box30328_22_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram356_left 0 0 5 7 (-187146056203559) true).map Grid.toRows)
private def box30328_22_gram357_right : Option (Grid 12) := box30328_22_gram357_rightRows.map Grid.ofRows
private theorem box30328_22_gram357_right_eq : splitChild? row30328Orientation.signs box30328_22_gram356_left 0 0 5 7 (-187146056203559) true = box30328_22_gram357_right := by decide +kernel

private def box30328_22_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram357_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram358_run0 : Option (Grid 12) := box30328_22_gram358_run0Rows.map Grid.ofRows
private theorem box30328_22_gram358_run0_eq : (box30328_22_gram357_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram358_run0 := by decide +kernel

private theorem box30328_22_gram358_run : box30328_22_gram357_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram358_run0 :=
  box30328_22_gram358_run0_eq

def box30328_22_gram358 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram358_checked : box30328_22_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram357_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram358_run (by decide +kernel)

private def box30328_22_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram357_right.bind (run row30328Orientation.signs 30 0x72b571a56372a1b0b2a072a0327072b5a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram359_run0 : Option (Grid 12) := box30328_22_gram359_run0Rows.map Grid.ofRows
private theorem box30328_22_gram359_run0_eq : (box30328_22_gram357_right.bind (run row30328Orientation.signs 30 0x72b571a56372a1b0b2a072a0327072b5a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_22_gram359_run0 := by decide +kernel

private theorem box30328_22_gram359_run : box30328_22_gram357_right.bind (run row30328Orientation.signs 30 0x72b571a56372a1b0b2a072a0327072b5a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_22_gram359_run0 :=
  box30328_22_gram359_run0_eq

private def box30328_22_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram359_run0 0 0 0 5 (173810066256400) false).map Grid.toRows)
private def box30328_22_gram359_left : Option (Grid 12) := box30328_22_gram359_leftRows.map Grid.ofRows
private theorem box30328_22_gram359_left_eq : splitChild? row30328Orientation.signs box30328_22_gram359_run0 0 0 0 5 (173810066256400) false = box30328_22_gram359_left := by decide +kernel

private def box30328_22_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram359_run0 0 0 0 5 (173810066256400) true).map Grid.toRows)
private def box30328_22_gram359_right : Option (Grid 12) := box30328_22_gram359_rightRows.map Grid.ofRows
private theorem box30328_22_gram359_right_eq : splitChild? row30328Orientation.signs box30328_22_gram359_run0 0 0 0 5 (173810066256400) true = box30328_22_gram359_right := by decide +kernel

private def box30328_22_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram359_left.bind (run row30328Orientation.signs 19 0xa0b5b0a56072b052b2a072a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_22_gram360_run0 : Option (Grid 12) := box30328_22_gram360_run0Rows.map Grid.ofRows
private theorem box30328_22_gram360_run0_eq : (box30328_22_gram359_left.bind (run row30328Orientation.signs 19 0xa0b5b0a56072b052b2a072a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_22_gram360_run0 := by decide +kernel

private theorem box30328_22_gram360_run : box30328_22_gram359_left.bind (run row30328Orientation.signs 19 0xa0b5b0a56072b052b2a072a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_22_gram360_run0 :=
  box30328_22_gram360_run0_eq

private def box30328_22_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram360_run0 0 0 0 7 (82539853424829) false).map Grid.toRows)
private def box30328_22_gram360_left : Option (Grid 12) := box30328_22_gram360_leftRows.map Grid.ofRows
private theorem box30328_22_gram360_left_eq : splitChild? row30328Orientation.signs box30328_22_gram360_run0 0 0 0 7 (82539853424829) false = box30328_22_gram360_left := by decide +kernel

private def box30328_22_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram360_run0 0 0 0 7 (82539853424829) true).map Grid.toRows)
private def box30328_22_gram360_right : Option (Grid 12) := box30328_22_gram360_rightRows.map Grid.ofRows
private theorem box30328_22_gram360_right_eq : splitChild? row30328Orientation.signs box30328_22_gram360_run0 0 0 0 7 (82539853424829) true = box30328_22_gram360_right := by decide +kernel

private def box30328_22_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram360_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583865353828532653272a0637063b882b660738653a25382536572a3726072653272a0321063b853b7867382738753a253a372b37063703170b3105310321063b88673a0726072b052b271b071a05187b071b0b3a072a06370317063b88673a372a1723172a0726072b052b271b071a051ba2187b0a1b071b0b3a072a0a37063703270a0726072b052b271b07171b072a0))).map Grid.toRows)
private def box30328_22_gram361_run0 : Option (Grid 12) := box30328_22_gram361_run0Rows.map Grid.ofRows
private theorem box30328_22_gram361_run0_eq : (box30328_22_gram360_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583865353828532653272a0637063b882b660738653a25382536572a3726072653272a0321063b853b7867382738753a253a372b37063703170b3105310321063b88673a0726072b052b271b071a05187b071b0b3a072a06370317063b88673a372a1723172a0726072b052b271b071a051ba2187b0a1b071b0b3a072a0a37063703270a0726072b052b271b07171b072a0)) = box30328_22_gram361_run0 := by decide +kernel

private def box30328_22_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram361_run0.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583865353828532653272a0637063b882b660738653a25382536572a3726072653272a0321063b853b7867382738753a253a372b37063703170b3105310321063b88673a0726072b052b271b071a05187b0))).map Grid.toRows)
private def box30328_22_gram361_run32 : Option (Grid 12) := box30328_22_gram361_run32Rows.map Grid.ofRows
private theorem box30328_22_gram361_run32_eq : (box30328_22_gram361_run0.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583865353828532653272a0637063b882b660738653a25382536572a3726072653272a0321063b853b7867382738753a253a372b37063703170b3105310321063b88673a0726072b052b271b071a05187b0)) = box30328_22_gram361_run32 := by decide +kernel

private def box30328_22_gram361_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram361_run32.bind (run row30328Orientation.signs 14 0x327676b572b56385b2656583865353828532653272a0637063b882b6))).map Grid.toRows)
private def box30328_22_gram361_run64 : Option (Grid 12) := box30328_22_gram361_run64Rows.map Grid.ofRows
private theorem box30328_22_gram361_run64_eq : (box30328_22_gram361_run32.bind (run row30328Orientation.signs 14 0x327676b572b56385b2656583865353828532653272a0637063b882b6)) = box30328_22_gram361_run64 := by decide +kernel

private theorem box30328_22_gram361_run : box30328_22_gram360_left.bind (run row30328Orientation.signs 78 0x327676b572b56385b2656583865353828532653272a0637063b882b660738653a25382536572a3726072653272a0321063b853b7867382738753a253a372b37063703170b3105310321063b88673a0726072b052b271b071a05187b071b0b3a072a06370317063b88673a372a1723172a0726072b052b271b071a051ba2187b0a1b071b0b3a072a0a37063703270a0726072b052b271b07171b072a0) = box30328_22_gram361_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x327676b572b56385b2656583865353828532653272a0637063b882b660738653a25382536572a3726072653272a0321063b853b7867382738753a253a372b37063703170b3105310321063b88673a0726072b052b271b071a05187b071b0b3a072a06370317063b88673a372a1723172a0726072b052b271b071a051ba2187b0a1b071b0b3a072a0a37063703270a0726072b052b271b07171b072a0 box30328_22_gram361_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x327676b572b56385b2656583865353828532653272a0637063b882b660738653a25382536572a3726072653272a0321063b853b7867382738753a253a372b37063703170b3105310321063b88673a0726072b052b271b071a05187b0 box30328_22_gram361_run32_eq (box30328_22_gram361_run64_eq))

def box30328_22_gram361 : Tree 12 := .close 78 0x327676b572b56385b2656583865353828532653272a0637063b882b660738653a25382536572a3726072653272a0321063b853b7867382738753a253a372b37063703170b3105310321063b88673a0726072b052b271b071a05187b071b0b3a072a06370317063b88673a372a1723172a0726072b052b271b071a051ba2187b0a1b071b0b3a072a0a37063703270a0726072b052b271b07171b072a0
private theorem box30328_22_gram361_checked : box30328_22_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram360_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram361_run (by decide +kernel)

private def box30328_22_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram360_right.bind (run row30328Orientation.signs 32 0x652065876073605287b08730652063b86587607380528670b370873063b8b387827680738672805287b0873082b680738672805287b0873082b680738672805287b0873082b68673805263b882b6867363b8867363b88673825382a0823063b8a8b786738073a8538753b3a0a370637053703270))).map Grid.toRows)
private def box30328_22_gram362_run0 : Option (Grid 12) := box30328_22_gram362_run0Rows.map Grid.ofRows
private theorem box30328_22_gram362_run0_eq : (box30328_22_gram360_right.bind (run row30328Orientation.signs 32 0x652065876073605287b08730652063b86587607380528670b370873063b8b387827680738672805287b0873082b680738672805287b0873082b680738672805287b0873082b68673805263b882b6867363b8867363b88673825382a0823063b8a8b786738073a8538753b3a0a370637053703270)) = box30328_22_gram362_run0 := by decide +kernel

private def box30328_22_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram362_run0.bind (run row30328Orientation.signs 26 0x652065876073605287b08730652063b86587607380528670b370873063b8b387827680738672805287b0873082b6807386728052))).map Grid.toRows)
private def box30328_22_gram362_run32 : Option (Grid 12) := box30328_22_gram362_run32Rows.map Grid.ofRows
private theorem box30328_22_gram362_run32_eq : (box30328_22_gram362_run0.bind (run row30328Orientation.signs 26 0x652065876073605287b08730652063b86587607380528670b370873063b8b387827680738672805287b0873082b6807386728052)) = box30328_22_gram362_run32 := by decide +kernel

private theorem box30328_22_gram362_run : box30328_22_gram360_right.bind (run row30328Orientation.signs 58 0x652065876073605287b08730652063b86587607380528670b370873063b8b387827680738672805287b0873082b680738672805287b0873082b680738672805287b0873082b68673805263b882b6867363b8867363b88673825382a0823063b8a8b786738073a8538753b3a0a370637053703270) = box30328_22_gram362_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x652065876073605287b08730652063b86587607380528670b370873063b8b387827680738672805287b0873082b680738672805287b0873082b680738672805287b0873082b68673805263b882b6867363b8867363b88673825382a0823063b8a8b786738073a8538753b3a0a370637053703270 box30328_22_gram362_run0_eq (box30328_22_gram362_run32_eq)

def box30328_22_gram362 : Tree 12 := .close 58 0x652065876073605287b08730652063b86587607380528670b370873063b8b387827680738672805287b0873082b680738672805287b0873082b680738672805287b0873082b68673805263b882b6867363b8867363b88673825382a0823063b8a8b786738073a8538753b3a0a370637053703270
private theorem box30328_22_gram362_checked : box30328_22_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram360_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram362_run (by decide +kernel)

def box30328_22_gram360 : Tree 12 := .split 19 0xa0b5b0a56072b052b2a072a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (82539853424829) box30328_22_gram361 box30328_22_gram362
private theorem box30328_22_gram360_checked : box30328_22_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram359_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram360_run box30328_22_gram360_left_eq box30328_22_gram360_right_eq box30328_22_gram361_checked box30328_22_gram362_checked

private def box30328_22_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram359_right.bind (run row30328Orientation.signs 24 0xb052a051ba21a1b0b2a0a8b7a0b5b0a5b052a051a1b0b2a0a0b5b0a582738753b052b271a05153703270725071502150))).map Grid.toRows)
private def box30328_22_gram363_run0 : Option (Grid 12) := box30328_22_gram363_run0Rows.map Grid.ofRows
private theorem box30328_22_gram363_run0_eq : (box30328_22_gram359_right.bind (run row30328Orientation.signs 24 0xb052a051ba21a1b0b2a0a8b7a0b5b0a5b052a051a1b0b2a0a0b5b0a582738753b052b271a05153703270725071502150)) = box30328_22_gram363_run0 := by decide +kernel

private theorem box30328_22_gram363_run : box30328_22_gram359_right.bind (run row30328Orientation.signs 24 0xb052a051ba21a1b0b2a0a8b7a0b5b0a5b052a051a1b0b2a0a0b5b0a582738753b052b271a05153703270725071502150) = box30328_22_gram363_run0 :=
  box30328_22_gram363_run0_eq

private def box30328_22_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram363_run0 0 0 0 7 (82539853424829) false).map Grid.toRows)
private def box30328_22_gram363_left : Option (Grid 12) := box30328_22_gram363_leftRows.map Grid.ofRows
private theorem box30328_22_gram363_left_eq : splitChild? row30328Orientation.signs box30328_22_gram363_run0 0 0 0 7 (82539853424829) false = box30328_22_gram363_left := by decide +kernel

private def box30328_22_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram363_run0 0 0 0 7 (82539853424829) true).map Grid.toRows)
private def box30328_22_gram363_right : Option (Grid 12) := box30328_22_gram363_rightRows.map Grid.ofRows
private theorem box30328_22_gram363_right_eq : splitChild? row30328Orientation.signs box30328_22_gram363_run0 0 0 0 7 (82539853424829) true = box30328_22_gram363_right := by decide +kernel

private def box30328_22_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram363_left.bind (run row30328Orientation.signs 32 0x8532327072607630852063b882b632858073607387538653825353826572805285326532321063b882b6b3a5867387538253b370637031708730b3105310321063b88653b3a26072b052805271b0b2a072a0b370327031706520312063b882b6a2b5b1a5b0a586738253b3a2b052a051ba21a1b071b0b2a082a072a0b370a37063703270a0b5b1a5b0a58073a85387536072b052a051ba21a1b0b2a072a05370))).map Grid.toRows)
private def box30328_22_gram364_run0 : Option (Grid 12) := box30328_22_gram364_run0Rows.map Grid.ofRows
private theorem box30328_22_gram364_run0_eq : (box30328_22_gram363_left.bind (run row30328Orientation.signs 32 0x8532327072607630852063b882b632858073607387538653825353826572805285326532321063b882b6b3a5867387538253b370637031708730b3105310321063b88653b3a26072b052805271b0b2a072a0b370327031706520312063b882b6a2b5b1a5b0a586738253b3a2b052a051ba21a1b071b0b2a082a072a0b370a37063703270a0b5b1a5b0a58073a85387536072b052a051ba21a1b0b2a072a05370)) = box30328_22_gram364_run0 := by decide +kernel

private def box30328_22_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram364_run0.bind (run row30328Orientation.signs 32 0x8532327072607630852063b882b632858073607387538653825353826572805285326532321063b882b6b3a5867387538253b370637031708730b3105310321063b88653b3a26072b052805271b0b2a072a0b370327031706520312063b882b6))).map Grid.toRows)
private def box30328_22_gram364_run32 : Option (Grid 12) := box30328_22_gram364_run32Rows.map Grid.ofRows
private theorem box30328_22_gram364_run32_eq : (box30328_22_gram364_run0.bind (run row30328Orientation.signs 32 0x8532327072607630852063b882b632858073607387538653825353826572805285326532321063b882b6b3a5867387538253b370637031708730b3105310321063b88653b3a26072b052805271b0b2a072a0b370327031706520312063b882b6)) = box30328_22_gram364_run32 := by decide +kernel

private def box30328_22_gram364_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram364_run32.bind (run row30328Orientation.signs 16 0x8532327072607630852063b882b6328580736073875386538253538265728052))).map Grid.toRows)
private def box30328_22_gram364_run64 : Option (Grid 12) := box30328_22_gram364_run64Rows.map Grid.ofRows
private theorem box30328_22_gram364_run64_eq : (box30328_22_gram364_run32.bind (run row30328Orientation.signs 16 0x8532327072607630852063b882b6328580736073875386538253538265728052)) = box30328_22_gram364_run64 := by decide +kernel

private theorem box30328_22_gram364_run : box30328_22_gram363_left.bind (run row30328Orientation.signs 80 0x8532327072607630852063b882b632858073607387538653825353826572805285326532321063b882b6b3a5867387538253b370637031708730b3105310321063b88653b3a26072b052805271b0b2a072a0b370327031706520312063b882b6a2b5b1a5b0a586738253b3a2b052a051ba21a1b071b0b2a082a072a0b370a37063703270a0b5b1a5b0a58073a85387536072b052a051ba21a1b0b2a072a05370) = box30328_22_gram364_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x8532327072607630852063b882b632858073607387538653825353826572805285326532321063b882b6b3a5867387538253b370637031708730b3105310321063b88653b3a26072b052805271b0b2a072a0b370327031706520312063b882b6a2b5b1a5b0a586738253b3a2b052a051ba21a1b071b0b2a082a072a0b370a37063703270a0b5b1a5b0a58073a85387536072b052a051ba21a1b0b2a072a05370 box30328_22_gram364_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x8532327072607630852063b882b632858073607387538653825353826572805285326532321063b882b6b3a5867387538253b370637031708730b3105310321063b88653b3a26072b052805271b0b2a072a0b370327031706520312063b882b6 box30328_22_gram364_run32_eq (box30328_22_gram364_run64_eq))

def box30328_22_gram364 : Tree 12 := .close 80 0x8532327072607630852063b882b632858073607387538653825353826572805285326532321063b882b6b3a5867387538253b370637031708730b3105310321063b88653b3a26072b052805271b0b2a072a0b370327031706520312063b882b6a2b5b1a5b0a586738253b3a2b052a051ba21a1b071b0b2a082a072a0b370a37063703270a0b5b1a5b0a58073a85387536072b052a051ba21a1b0b2a072a05370
private theorem box30328_22_gram364_checked : box30328_22_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram363_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram364_run (by decide +kernel)

private def box30328_22_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram363_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram365_run0 : Option (Grid 12) := box30328_22_gram365_run0Rows.map Grid.ofRows
private theorem box30328_22_gram365_run0_eq : (box30328_22_gram363_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram365_run0 := by decide +kernel

private theorem box30328_22_gram365_run : box30328_22_gram363_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram365_run0 :=
  box30328_22_gram365_run0_eq

def box30328_22_gram365 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram365_checked : box30328_22_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram363_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram365_run (by decide +kernel)

def box30328_22_gram363 : Tree 12 := .split 24 0xb052a051ba21a1b0b2a0a8b7a0b5b0a5b052a051a1b0b2a0a0b5b0a582738753b052b271a05153703270725071502150 0 7 (82539853424829) box30328_22_gram364 box30328_22_gram365
private theorem box30328_22_gram363_checked : box30328_22_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram359_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram363_run box30328_22_gram363_left_eq box30328_22_gram363_right_eq box30328_22_gram364_checked box30328_22_gram365_checked

def box30328_22_gram359 : Tree 12 := .split 30 0x72b571a56372a1b0b2a072a0327072b5a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (173810066256400) box30328_22_gram360 box30328_22_gram363
private theorem box30328_22_gram359_checked : box30328_22_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram357_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram359_run box30328_22_gram359_left_eq box30328_22_gram359_right_eq box30328_22_gram360_checked box30328_22_gram363_checked

def box30328_22_gram357 : Tree 12 := .split 0 0x0 5 7 (-187146056203559) box30328_22_gram358 box30328_22_gram359
private theorem box30328_22_gram357_checked : box30328_22_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram356_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram357_run box30328_22_gram357_left_eq box30328_22_gram357_right_eq box30328_22_gram358_checked box30328_22_gram359_checked

private def box30328_22_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram356_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram366_run0 : Option (Grid 12) := box30328_22_gram366_run0Rows.map Grid.ofRows
private theorem box30328_22_gram366_run0_eq : (box30328_22_gram356_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram366_run0 := by decide +kernel

private theorem box30328_22_gram366_run : box30328_22_gram356_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram366_run0 :=
  box30328_22_gram366_run0_eq

def box30328_22_gram366 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram366_checked : box30328_22_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram356_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram366_run (by decide +kernel)

def box30328_22_gram356 : Tree 12 := .split 0 0x0 0 7 (93948630028776) box30328_22_gram357 box30328_22_gram366
private theorem box30328_22_gram356_checked : box30328_22_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram355_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram356_run box30328_22_gram356_left_eq box30328_22_gram356_right_eq box30328_22_gram357_checked box30328_22_gram366_checked

private def box30328_22_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram355_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram367_run0 : Option (Grid 12) := box30328_22_gram367_run0Rows.map Grid.ofRows
private theorem box30328_22_gram367_run0_eq : (box30328_22_gram355_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram367_run0 := by decide +kernel

private theorem box30328_22_gram367_run : box30328_22_gram355_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram367_run0 :=
  box30328_22_gram367_run0_eq

def box30328_22_gram367 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram367_checked : box30328_22_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram355_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram367_run (by decide +kernel)

def box30328_22_gram355 : Tree 12 := .split 0 0x0 0 5 (185218842860347) box30328_22_gram356 box30328_22_gram367
theorem box30328_22_gram355_checked : box30328_22_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram354_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram355_run box30328_22_gram355_left_eq box30328_22_gram355_right_eq box30328_22_gram356_checked box30328_22_gram367_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
