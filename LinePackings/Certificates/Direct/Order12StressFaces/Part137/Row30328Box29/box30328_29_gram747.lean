module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_29_gram747_run : box30328_29_gram725_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram725_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram725_right

private def box30328_29_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram725_right 0 0 0 7 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram747_left : Option (Grid 12) := box30328_29_gram747_leftRows.map Grid.ofRows
private theorem box30328_29_gram747_left_eq : splitChild? row30328Orientation.signs box30328_29_gram725_right 0 0 0 7 (141828560338006) false = box30328_29_gram747_left := by decide +kernel

private def box30328_29_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram725_right 0 0 0 7 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram747_right : Option (Grid 12) := box30328_29_gram747_rightRows.map Grid.ofRows
private theorem box30328_29_gram747_right_eq : splitChild? row30328Orientation.signs box30328_29_gram725_right 0 0 0 7 (141828560338006) true = box30328_29_gram747_right := by decide +kernel

private def box30328_29_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram747_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_29_gram748_run0 : Option (Grid 12) := box30328_29_gram748_run0Rows.map Grid.ofRows
private theorem box30328_29_gram748_run0_eq : (box30328_29_gram747_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_29_gram748_run0 := by decide +kernel

private theorem box30328_29_gram748_run : box30328_29_gram747_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_29_gram748_run0 :=
  box30328_29_gram748_run0_eq

private def box30328_29_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram748_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram748_left : Option (Grid 12) := box30328_29_gram748_leftRows.map Grid.ofRows
private theorem box30328_29_gram748_left_eq : splitChild? row30328Orientation.signs box30328_29_gram748_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram748_left := by decide +kernel

private def box30328_29_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram748_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram748_right : Option (Grid 12) := box30328_29_gram748_rightRows.map Grid.ofRows
private theorem box30328_29_gram748_right_eq : splitChild? row30328Orientation.signs box30328_29_gram748_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram748_right := by decide +kernel

private def box30328_29_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram748_left.bind (run row30328Orientation.signs 13 0xb2a0a0b58073b05287b0b2a0a0b5807387b0b0a7b0a5ba75a075))).map Grid.toRows)
private def box30328_29_gram749_run0 : Option (Grid 12) := box30328_29_gram749_run0Rows.map Grid.ofRows
private theorem box30328_29_gram749_run0_eq : (box30328_29_gram748_left.bind (run row30328Orientation.signs 13 0xb2a0a0b58073b05287b0b2a0a0b5807387b0b0a7b0a5ba75a075)) = box30328_29_gram749_run0 := by decide +kernel

private theorem box30328_29_gram749_run : box30328_29_gram748_left.bind (run row30328Orientation.signs 13 0xb2a0a0b58073b05287b0b2a0a0b5807387b0b0a7b0a5ba75a075) = box30328_29_gram749_run0 :=
  box30328_29_gram749_run0_eq

private def box30328_29_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram749_run0 0 0 0 5 (153078703905422) false).map Grid.toRows)
private def box30328_29_gram749_left : Option (Grid 12) := box30328_29_gram749_leftRows.map Grid.ofRows
private theorem box30328_29_gram749_left_eq : splitChild? row30328Orientation.signs box30328_29_gram749_run0 0 0 0 5 (153078703905422) false = box30328_29_gram749_left := by decide +kernel

private def box30328_29_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram749_run0 0 0 0 5 (153078703905422) true).map Grid.toRows)
private def box30328_29_gram749_right : Option (Grid 12) := box30328_29_gram749_rightRows.map Grid.ofRows
private theorem box30328_29_gram749_right_eq : splitChild? row30328Orientation.signs box30328_29_gram749_run0 0 0 0 5 (153078703905422) true = box30328_29_gram749_right := by decide +kernel

private def box30328_29_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram749_left.bind (run row30328Orientation.signs 20 0x53b7b3a0a37232a0a37232a0a37232a072b571a5a372a1b0b2a032a03120a0b5a372b05272502150))).map Grid.toRows)
private def box30328_29_gram750_run0 : Option (Grid 12) := box30328_29_gram750_run0Rows.map Grid.ofRows
private theorem box30328_29_gram750_run0_eq : (box30328_29_gram749_left.bind (run row30328Orientation.signs 20 0x53b7b3a0a37232a0a37232a0a37232a072b571a5a372a1b0b2a032a03120a0b5a372b05272502150)) = box30328_29_gram750_run0 := by decide +kernel

private theorem box30328_29_gram750_run : box30328_29_gram749_left.bind (run row30328Orientation.signs 20 0x53b7b3a0a37232a0a37232a0a37232a072b571a5a372a1b0b2a032a03120a0b5a372b05272502150) = box30328_29_gram750_run0 :=
  box30328_29_gram750_run0_eq

private def box30328_29_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram750_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram750_left : Option (Grid 12) := box30328_29_gram750_leftRows.map Grid.ofRows
private theorem box30328_29_gram750_left_eq : splitChild? row30328Orientation.signs box30328_29_gram750_run0 0 0 0 7 (130578416770589) false = box30328_29_gram750_left := by decide +kernel

private def box30328_29_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram750_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram750_right : Option (Grid 12) := box30328_29_gram750_rightRows.map Grid.ofRows
private theorem box30328_29_gram750_right_eq : splitChild? row30328Orientation.signs box30328_29_gram750_run0 0 0 0 7 (130578416770589) true = box30328_29_gram750_right := by decide +kernel

private def box30328_29_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram750_left.bind (run row30328Orientation.signs 32 0x7063605263b865878763865363708730652063b880b686738073607387b0873063b880b68673807387b0873063b880b6807387b086a0a8b780b68073a853a37287b086a032a0b37053b780b68073a85387b086a0b3a063705310a8b753b78073a853a3723172605287b0b3a032a053108073a6726572a372317287b072a0))).map Grid.toRows)
private def box30328_29_gram751_run0 : Option (Grid 12) := box30328_29_gram751_run0Rows.map Grid.ofRows
private theorem box30328_29_gram751_run0_eq : (box30328_29_gram750_left.bind (run row30328Orientation.signs 32 0x7063605263b865878763865363708730652063b880b686738073607387b0873063b880b68673807387b0873063b880b6807387b086a0a8b780b68073a853a37287b086a032a0b37053b780b68073a85387b086a0b3a063705310a8b753b78073a853a3723172605287b0b3a032a053108073a6726572a372317287b072a0)) = box30328_29_gram751_run0 := by decide +kernel

private def box30328_29_gram751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram751_run0.bind (run row30328Orientation.signs 31 0x7063605263b865878763865363708730652063b880b686738073607387b0873063b880b68673807387b0873063b880b6807387b086a0a8b780b68073a853))).map Grid.toRows)
private def box30328_29_gram751_run32 : Option (Grid 12) := box30328_29_gram751_run32Rows.map Grid.ofRows
private theorem box30328_29_gram751_run32_eq : (box30328_29_gram751_run0.bind (run row30328Orientation.signs 31 0x7063605263b865878763865363708730652063b880b686738073607387b0873063b880b68673807387b0873063b880b6807387b086a0a8b780b68073a853)) = box30328_29_gram751_run32 := by decide +kernel

private theorem box30328_29_gram751_run : box30328_29_gram750_left.bind (run row30328Orientation.signs 63 0x7063605263b865878763865363708730652063b880b686738073607387b0873063b880b68673807387b0873063b880b6807387b086a0a8b780b68073a853a37287b086a032a0b37053b780b68073a85387b086a0b3a063705310a8b753b78073a853a3723172605287b0b3a032a053108073a6726572a372317287b072a0) = box30328_29_gram751_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x7063605263b865878763865363708730652063b880b686738073607387b0873063b880b68673807387b0873063b880b6807387b086a0a8b780b68073a853a37287b086a032a0b37053b780b68073a85387b086a0b3a063705310a8b753b78073a853a3723172605287b0b3a032a053108073a6726572a372317287b072a0 box30328_29_gram751_run0_eq (box30328_29_gram751_run32_eq)

def box30328_29_gram751 : Tree 12 := .close 63 0x7063605263b865878763865363708730652063b880b686738073607387b0873063b880b68673807387b0873063b880b6807387b086a0a8b780b68073a853a37287b086a032a0b37053b780b68073a85387b086a0b3a063705310a8b753b78073a853a3723172605287b0b3a032a053108073a6726572a372317287b072a0
private theorem box30328_29_gram751_checked : box30328_29_gram751.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram750_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram751_run (by decide +kernel)

private def box30328_29_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram750_right.bind (run row30328Orientation.signs 14 0x652060b880b6b0756583867380738753637260725370327072507230))).map Grid.toRows)
private def box30328_29_gram752_run0 : Option (Grid 12) := box30328_29_gram752_run0Rows.map Grid.ofRows
private theorem box30328_29_gram752_run0_eq : (box30328_29_gram750_right.bind (run row30328Orientation.signs 14 0x652060b880b6b0756583867380738753637260725370327072507230)) = box30328_29_gram752_run0 := by decide +kernel

private theorem box30328_29_gram752_run : box30328_29_gram750_right.bind (run row30328Orientation.signs 14 0x652060b880b6b0756583867380738753637260725370327072507230) = box30328_29_gram752_run0 :=
  box30328_29_gram752_run0_eq

def box30328_29_gram752 : Tree 12 := .close 14 0x652060b880b6b0756583867380738753637260725370327072507230
private theorem box30328_29_gram752_checked : box30328_29_gram752.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram750_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram752_run (by decide +kernel)

def box30328_29_gram750 : Tree 12 := .split 20 0x53b7b3a0a37232a0a37232a0a37232a072b571a5a372a1b0b2a032a03120a0b5a372b05272502150 0 7 (130578416770589) box30328_29_gram751 box30328_29_gram752
private theorem box30328_29_gram750_checked : box30328_29_gram750.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram749_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram750_run box30328_29_gram750_left_eq box30328_29_gram750_right_eq box30328_29_gram751_checked box30328_29_gram752_checked

private def box30328_29_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram749_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram753_run0 : Option (Grid 12) := box30328_29_gram753_run0Rows.map Grid.ofRows
private theorem box30328_29_gram753_run0_eq : (box30328_29_gram749_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram753_run0 := by decide +kernel

private theorem box30328_29_gram753_run : box30328_29_gram749_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram753_run0 :=
  box30328_29_gram753_run0_eq

def box30328_29_gram753 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram753_checked : box30328_29_gram753.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram749_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram753_run (by decide +kernel)

def box30328_29_gram749 : Tree 12 := .split 13 0xb2a0a0b58073b05287b0b2a0a0b5807387b0b0a7b0a5ba75a075 0 5 (153078703905422) box30328_29_gram750 box30328_29_gram753
private theorem box30328_29_gram749_checked : box30328_29_gram749.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram748_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram749_run box30328_29_gram749_left_eq box30328_29_gram749_right_eq box30328_29_gram750_checked box30328_29_gram753_checked

private def box30328_29_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram748_right.bind (run row30328Orientation.signs 8 0xb2a6a0b58073b3a7b0a787b5a0b5ba75))).map Grid.toRows)
private def box30328_29_gram754_run0 : Option (Grid 12) := box30328_29_gram754_run0Rows.map Grid.ofRows
private theorem box30328_29_gram754_run0_eq : (box30328_29_gram748_right.bind (run row30328Orientation.signs 8 0xb2a6a0b58073b3a7b0a787b5a0b5ba75)) = box30328_29_gram754_run0 := by decide +kernel

private theorem box30328_29_gram754_run : box30328_29_gram748_right.bind (run row30328Orientation.signs 8 0xb2a6a0b58073b3a7b0a787b5a0b5ba75) = box30328_29_gram754_run0 :=
  box30328_29_gram754_run0_eq

private def box30328_29_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram754_run0 0 0 0 5 (153078703905422) false).map Grid.toRows)
private def box30328_29_gram754_left : Option (Grid 12) := box30328_29_gram754_leftRows.map Grid.ofRows
private theorem box30328_29_gram754_left_eq : splitChild? row30328Orientation.signs box30328_29_gram754_run0 0 0 0 5 (153078703905422) false = box30328_29_gram754_left := by decide +kernel

private def box30328_29_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram754_run0 0 0 0 5 (153078703905422) true).map Grid.toRows)
private def box30328_29_gram754_right : Option (Grid 12) := box30328_29_gram754_rightRows.map Grid.ofRows
private theorem box30328_29_gram754_right_eq : splitChild? row30328Orientation.signs box30328_29_gram754_run0 0 0 0 5 (153078703905422) true = box30328_29_gram754_right := by decide +kernel

private def box30328_29_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram754_left.bind (run row30328Orientation.signs 7 0x71a5a1b072a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_29_gram755_run0 : Option (Grid 12) := box30328_29_gram755_run0Rows.map Grid.ofRows
private theorem box30328_29_gram755_run0_eq : (box30328_29_gram754_left.bind (run row30328Orientation.signs 7 0x71a5a1b072a0a0b5b0a5b0522150)) = box30328_29_gram755_run0 := by decide +kernel

private theorem box30328_29_gram755_run : box30328_29_gram754_left.bind (run row30328Orientation.signs 7 0x71a5a1b072a0a0b5b0a5b0522150) = box30328_29_gram755_run0 :=
  box30328_29_gram755_run0_eq

private def box30328_29_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram755_run0 0 0 0 7 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram755_left : Option (Grid 12) := box30328_29_gram755_leftRows.map Grid.ofRows
private theorem box30328_29_gram755_left_eq : splitChild? row30328Orientation.signs box30328_29_gram755_run0 0 0 0 7 (130578416770589) false = box30328_29_gram755_left := by decide +kernel

private def box30328_29_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram755_run0 0 0 0 7 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram755_right : Option (Grid 12) := box30328_29_gram755_rightRows.map Grid.ofRows
private theorem box30328_29_gram755_right_eq : splitChild? row30328Orientation.signs box30328_29_gram755_run0 0 0 0 7 (130578416770589) true = box30328_29_gram755_right := by decide +kernel

private def box30328_29_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram755_left.bind (run row30328Orientation.signs 32 0x63b853b7a2b5b1a571a5a372a1723172a0726072b052b27186a0b3a072a032a07130a8b7a2b5b1a571a58073a8538753a672a372a1723172a0726072b052b27172a032a07130531053b7a2b5b1a571a5a1723172a072b271b3a072a032a07130a2b5b1a571a5a372a1723172a072b052b27172a032a07130a2b5b1a571a5a372a1723172a072b27172a032a07130a2b5b1a571a5a1723172b27172a032a07130b1a571a5a372a1723172713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a071a5a372a172a07272a0327071203120))).map Grid.toRows)
private def box30328_29_gram756_run0 : Option (Grid 12) := box30328_29_gram756_run0Rows.map Grid.ofRows
private theorem box30328_29_gram756_run0_eq : (box30328_29_gram755_left.bind (run row30328Orientation.signs 32 0x63b853b7a2b5b1a571a5a372a1723172a0726072b052b27186a0b3a072a032a07130a8b7a2b5b1a571a58073a8538753a672a372a1723172a0726072b052b27172a032a07130531053b7a2b5b1a571a5a1723172a072b271b3a072a032a07130a2b5b1a571a5a372a1723172a072b052b27172a032a07130a2b5b1a571a5a372a1723172a072b27172a032a07130a2b5b1a571a5a1723172b27172a032a07130b1a571a5a372a1723172713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a071a5a372a172a07272a0327071203120)) = box30328_29_gram756_run0 := by decide +kernel

private def box30328_29_gram756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram756_run0.bind (run row30328Orientation.signs 32 0x63b853b7a2b5b1a571a5a372a1723172a0726072b052b27186a0b3a072a032a07130a8b7a2b5b1a571a58073a8538753a672a372a1723172a0726072b052b27172a032a07130531053b7a2b5b1a571a5a1723172a072b271b3a072a032a07130a2b5b1a571a5a372a1723172a072b052b27172a032a07130a2b5b1a571a5a372a1723172a072b27172a032a07130a2b5b1a571a5a1723172b27172a032a07130b1a571a5a372a1723172713071a5a1723172a07272a032a0))).map Grid.toRows)
private def box30328_29_gram756_run32 : Option (Grid 12) := box30328_29_gram756_run32Rows.map Grid.ofRows
private theorem box30328_29_gram756_run32_eq : (box30328_29_gram756_run0.bind (run row30328Orientation.signs 32 0x63b853b7a2b5b1a571a5a372a1723172a0726072b052b27186a0b3a072a032a07130a8b7a2b5b1a571a58073a8538753a672a372a1723172a0726072b052b27172a032a07130531053b7a2b5b1a571a5a1723172a072b271b3a072a032a07130a2b5b1a571a5a372a1723172a072b052b27172a032a07130a2b5b1a571a5a372a1723172a072b27172a032a07130a2b5b1a571a5a1723172b27172a032a07130b1a571a5a372a1723172713071a5a1723172a07272a032a0)) = box30328_29_gram756_run32 := by decide +kernel

private def box30328_29_gram756_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram756_run32.bind (run row30328Orientation.signs 32 0x63b853b7a2b5b1a571a5a372a1723172a0726072b052b27186a0b3a072a032a07130a8b7a2b5b1a571a58073a8538753a672a372a1723172a0726072b052b27172a032a07130531053b7a2b5b1a571a5a1723172a072b271b3a072a032a07130a2b5b1a571a5a372a1723172a072b052b27172a032a07130))).map Grid.toRows)
private def box30328_29_gram756_run64 : Option (Grid 12) := box30328_29_gram756_run64Rows.map Grid.ofRows
private theorem box30328_29_gram756_run64_eq : (box30328_29_gram756_run32.bind (run row30328Orientation.signs 32 0x63b853b7a2b5b1a571a5a372a1723172a0726072b052b27186a0b3a072a032a07130a8b7a2b5b1a571a58073a8538753a672a372a1723172a0726072b052b27172a032a07130531053b7a2b5b1a571a5a1723172a072b271b3a072a032a07130a2b5b1a571a5a372a1723172a072b052b27172a032a07130)) = box30328_29_gram756_run64 := by decide +kernel

private def box30328_29_gram756_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram756_run64.bind (run row30328Orientation.signs 28 0x63b853b7a2b5b1a571a5a372a1723172a0726072b052b27186a0b3a072a032a07130a8b7a2b5b1a571a58073a8538753a672a372a1723172))).map Grid.toRows)
private def box30328_29_gram756_run96 : Option (Grid 12) := box30328_29_gram756_run96Rows.map Grid.ofRows
private theorem box30328_29_gram756_run96_eq : (box30328_29_gram756_run64.bind (run row30328Orientation.signs 28 0x63b853b7a2b5b1a571a5a372a1723172a0726072b052b27186a0b3a072a032a07130a8b7a2b5b1a571a58073a8538753a672a372a1723172)) = box30328_29_gram756_run96 := by decide +kernel

private theorem box30328_29_gram756_run : box30328_29_gram755_left.bind (run row30328Orientation.signs 124 0x63b853b7a2b5b1a571a5a372a1723172a0726072b052b27186a0b3a072a032a07130a8b7a2b5b1a571a58073a8538753a672a372a1723172a0726072b052b27172a032a07130531053b7a2b5b1a571a5a1723172a072b271b3a072a032a07130a2b5b1a571a5a372a1723172a072b052b27172a032a07130a2b5b1a571a5a372a1723172a072b27172a032a07130a2b5b1a571a5a1723172b27172a032a07130b1a571a5a372a1723172713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a071a5a372a172a07272a0327071203120) = box30328_29_gram756_run96 :=
  run_from_eq row30328Orientation.signs 32 92 0x63b853b7a2b5b1a571a5a372a1723172a0726072b052b27186a0b3a072a032a07130a8b7a2b5b1a571a58073a8538753a672a372a1723172a0726072b052b27172a032a07130531053b7a2b5b1a571a5a1723172a072b271b3a072a032a07130a2b5b1a571a5a372a1723172a072b052b27172a032a07130a2b5b1a571a5a372a1723172a072b27172a032a07130a2b5b1a571a5a1723172b27172a032a07130b1a571a5a372a1723172713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a071a5a372a172a07272a0327071203120 box30328_29_gram756_run0_eq (run_from_eq row30328Orientation.signs 32 60 0x63b853b7a2b5b1a571a5a372a1723172a0726072b052b27186a0b3a072a032a07130a8b7a2b5b1a571a58073a8538753a672a372a1723172a0726072b052b27172a032a07130531053b7a2b5b1a571a5a1723172a072b271b3a072a032a07130a2b5b1a571a5a372a1723172a072b052b27172a032a07130a2b5b1a571a5a372a1723172a072b27172a032a07130a2b5b1a571a5a1723172b27172a032a07130b1a571a5a372a1723172713071a5a1723172a07272a032a0 box30328_29_gram756_run32_eq (run_from_eq row30328Orientation.signs 32 28 0x63b853b7a2b5b1a571a5a372a1723172a0726072b052b27186a0b3a072a032a07130a8b7a2b5b1a571a58073a8538753a672a372a1723172a0726072b052b27172a032a07130531053b7a2b5b1a571a5a1723172a072b271b3a072a032a07130a2b5b1a571a5a372a1723172a072b052b27172a032a07130 box30328_29_gram756_run64_eq (box30328_29_gram756_run96_eq)))

private def box30328_29_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram756_run96 0 0 5 7 (-139431499210143) false).map Grid.toRows)
private def box30328_29_gram756_left : Option (Grid 12) := box30328_29_gram756_leftRows.map Grid.ofRows
private theorem box30328_29_gram756_left_eq : splitChild? row30328Orientation.signs box30328_29_gram756_run96 0 0 5 7 (-139431499210143) false = box30328_29_gram756_left := by decide +kernel

private def box30328_29_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram756_run96 0 0 5 7 (-139431499210143) true).map Grid.toRows)
private def box30328_29_gram756_right : Option (Grid 12) := box30328_29_gram756_rightRows.map Grid.ofRows
private theorem box30328_29_gram756_right_eq : splitChild? row30328Orientation.signs box30328_29_gram756_run96 0 0 5 7 (-139431499210143) true = box30328_29_gram756_right := by decide +kernel

private def box30328_29_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram756_left.bind (run row30328Orientation.signs 32 0x8765658387638653637287327632653272a08730321063b853b782b680b6a2b5b3a5b2758673b073807387538253a3726372a072b052605272a031708230b3105310321063b853b7b3a7a2b5a0b5b1a571a5b0a5ba75b275a175867387536572b052b271b3a072a0637031705310))).map Grid.toRows)
private def box30328_29_gram757_run0 : Option (Grid 12) := box30328_29_gram757_run0Rows.map Grid.ofRows
private theorem box30328_29_gram757_run0_eq : (box30328_29_gram756_left.bind (run row30328Orientation.signs 32 0x8765658387638653637287327632653272a08730321063b853b782b680b6a2b5b3a5b2758673b073807387538253a3726372a072b052605272a031708230b3105310321063b853b7b3a7a2b5a0b5b1a571a5b0a5ba75b275a175867387536572b052b271b3a072a0637031705310)) = box30328_29_gram757_run0 := by decide +kernel

private def box30328_29_gram757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram757_run0.bind (run row30328Orientation.signs 23 0x8765658387638653637287327632653272a08730321063b853b782b680b6a2b5b3a5b2758673b073807387538253))).map Grid.toRows)
private def box30328_29_gram757_run32 : Option (Grid 12) := box30328_29_gram757_run32Rows.map Grid.ofRows
private theorem box30328_29_gram757_run32_eq : (box30328_29_gram757_run0.bind (run row30328Orientation.signs 23 0x8765658387638653637287327632653272a08730321063b853b782b680b6a2b5b3a5b2758673b073807387538253)) = box30328_29_gram757_run32 := by decide +kernel

private theorem box30328_29_gram757_run : box30328_29_gram756_left.bind (run row30328Orientation.signs 55 0x8765658387638653637287327632653272a08730321063b853b782b680b6a2b5b3a5b2758673b073807387538253a3726372a072b052605272a031708230b3105310321063b853b7b3a7a2b5a0b5b1a571a5b0a5ba75b275a175867387536572b052b271b3a072a0637031705310) = box30328_29_gram757_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x8765658387638653637287327632653272a08730321063b853b782b680b6a2b5b3a5b2758673b073807387538253a3726372a072b052605272a031708230b3105310321063b853b7b3a7a2b5a0b5b1a571a5b0a5ba75b275a175867387536572b052b271b3a072a0637031705310 box30328_29_gram757_run0_eq (box30328_29_gram757_run32_eq)

def box30328_29_gram757 : Tree 12 := .close 55 0x8765658387638653637287327632653272a08730321063b853b782b680b6a2b5b3a5b2758673b073807387538253a3726372a072b052605272a031708230b3105310321063b853b7b3a7a2b5a0b5b1a571a5b0a5ba75b275a175867387536572b052b271b3a072a0637031705310
private theorem box30328_29_gram757_checked : box30328_29_gram757.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram756_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram757_run (by decide +kernel)

private def box30328_29_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram756_right.bind (run row30328Orientation.signs 27 0x32a8a8b7a3b782b68675b3758765b26565838753865363727632653272a05310321063b853b7b3a7a2b5b3a5ba758675657231705310))).map Grid.toRows)
private def box30328_29_gram758_run0 : Option (Grid 12) := box30328_29_gram758_run0Rows.map Grid.ofRows
private theorem box30328_29_gram758_run0_eq : (box30328_29_gram756_right.bind (run row30328Orientation.signs 27 0x32a8a8b7a3b782b68675b3758765b26565838753865363727632653272a05310321063b853b7b3a7a2b5b3a5ba758675657231705310)) = box30328_29_gram758_run0 := by decide +kernel

private theorem box30328_29_gram758_run : box30328_29_gram756_right.bind (run row30328Orientation.signs 27 0x32a8a8b7a3b782b68675b3758765b26565838753865363727632653272a05310321063b853b7b3a7a2b5b3a5ba758675657231705310) = box30328_29_gram758_run0 :=
  box30328_29_gram758_run0_eq

def box30328_29_gram758 : Tree 12 := .close 27 0x32a8a8b7a3b782b68675b3758765b26565838753865363727632653272a05310321063b853b7b3a7a2b5b3a5ba758675657231705310
private theorem box30328_29_gram758_checked : box30328_29_gram758.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram756_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram758_run (by decide +kernel)

def box30328_29_gram756 : Tree 12 := .split 124 0x63b853b7a2b5b1a571a5a372a1723172a0726072b052b27186a0b3a072a032a07130a8b7a2b5b1a571a58073a8538753a672a372a1723172a0726072b052b27172a032a07130531053b7a2b5b1a571a5a1723172a072b271b3a072a032a07130a2b5b1a571a5a372a1723172a072b052b27172a032a07130a2b5b1a571a5a372a1723172a072b27172a032a07130a2b5b1a571a5a1723172b27172a032a07130b1a571a5a372a1723172713071a5a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a071a5a372a172a07272a0327071203120 5 7 (-139431499210143) box30328_29_gram757 box30328_29_gram758
private theorem box30328_29_gram756_checked : box30328_29_gram756.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram755_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram756_run box30328_29_gram756_left_eq box30328_29_gram756_right_eq box30328_29_gram757_checked box30328_29_gram758_checked

private def box30328_29_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram755_right.bind (run row30328Orientation.signs 24 0x70636372605263b886a0b3a0a8b78073a6726572a372a072b0526052a8b087b0b2a072a0b2a7b0a5a073657232707230))).map Grid.toRows)
private def box30328_29_gram759_run0 : Option (Grid 12) := box30328_29_gram759_run0Rows.map Grid.ofRows
private theorem box30328_29_gram759_run0_eq : (box30328_29_gram755_right.bind (run row30328Orientation.signs 24 0x70636372605263b886a0b3a0a8b78073a6726572a372a072b0526052a8b087b0b2a072a0b2a7b0a5a073657232707230)) = box30328_29_gram759_run0 := by decide +kernel

private theorem box30328_29_gram759_run : box30328_29_gram755_right.bind (run row30328Orientation.signs 24 0x70636372605263b886a0b3a0a8b78073a6726572a372a072b0526052a8b087b0b2a072a0b2a7b0a5a073657232707230) = box30328_29_gram759_run0 :=
  box30328_29_gram759_run0_eq

def box30328_29_gram759 : Tree 12 := .close 24 0x70636372605263b886a0b3a0a8b78073a6726572a372a072b0526052a8b087b0b2a072a0b2a7b0a5a073657232707230
private theorem box30328_29_gram759_checked : box30328_29_gram759.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram755_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram759_run (by decide +kernel)

def box30328_29_gram755 : Tree 12 := .split 7 0x71a5a1b072a0a0b5b0a5b0522150 0 7 (130578416770589) box30328_29_gram756 box30328_29_gram759
private theorem box30328_29_gram755_checked : box30328_29_gram755.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram754_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram755_run box30328_29_gram755_left_eq box30328_29_gram755_right_eq box30328_29_gram756_checked box30328_29_gram759_checked

private def box30328_29_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram754_right.bind (run row30328Orientation.signs 32 0x852085768276768586758765807372636572805287b032a082508730652063b882b6a2b5a0b5b0a580736073a372b0528052605287b086a0b3a0b2a072a032a06370825063b882b6a2b5a8758073a6726572a372b05280526052a8b087b086a0b3a0b2a072a032a08250823082b6a2b5a0b5b0a58073a6726572a372b0526052a8b087b086a065a0b2a072a032a0a8b7a2b5a0b5b0a58073a6726572a372b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052))).map Grid.toRows)
private def box30328_29_gram760_run0 : Option (Grid 12) := box30328_29_gram760_run0Rows.map Grid.ofRows
private theorem box30328_29_gram760_run0_eq : (box30328_29_gram754_right.bind (run row30328Orientation.signs 32 0x852085768276768586758765807372636572805287b032a082508730652063b882b6a2b5a0b5b0a580736073a372b0528052605287b086a0b3a0b2a072a032a06370825063b882b6a2b5a8758073a6726572a372b05280526052a8b087b086a0b3a0b2a072a032a08250823082b6a2b5a0b5b0a58073a6726572a372b0526052a8b087b086a065a0b2a072a032a0a8b7a2b5a0b5b0a58073a6726572a372b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052)) = box30328_29_gram760_run0 := by decide +kernel

private def box30328_29_gram760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram760_run0.bind (run row30328Orientation.signs 32 0x852085768276768586758765807372636572805287b032a082508730652063b882b6a2b5a0b5b0a580736073a372b0528052605287b086a0b3a0b2a072a032a06370825063b882b6a2b5a8758073a6726572a372b05280526052a8b087b086a0b3a0b2a072a032a08250823082b6a2b5a0b5b0a5))).map Grid.toRows)
private def box30328_29_gram760_run32 : Option (Grid 12) := box30328_29_gram760_run32Rows.map Grid.ofRows
private theorem box30328_29_gram760_run32_eq : (box30328_29_gram760_run0.bind (run row30328Orientation.signs 32 0x852085768276768586758765807372636572805287b032a082508730652063b882b6a2b5a0b5b0a580736073a372b0528052605287b086a0b3a0b2a072a032a06370825063b882b6a2b5a8758073a6726572a372b05280526052a8b087b086a0b3a0b2a072a032a08250823082b6a2b5a0b5b0a5)) = box30328_29_gram760_run32 := by decide +kernel

private def box30328_29_gram760_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram760_run32.bind (run row30328Orientation.signs 26 0x852085768276768586758765807372636572805287b032a082508730652063b882b6a2b5a0b5b0a580736073a372b05280526052))).map Grid.toRows)
private def box30328_29_gram760_run64 : Option (Grid 12) := box30328_29_gram760_run64Rows.map Grid.ofRows
private theorem box30328_29_gram760_run64_eq : (box30328_29_gram760_run32.bind (run row30328Orientation.signs 26 0x852085768276768586758765807372636572805287b032a082508730652063b882b6a2b5a0b5b0a580736073a372b05280526052)) = box30328_29_gram760_run64 := by decide +kernel

private theorem box30328_29_gram760_run : box30328_29_gram754_right.bind (run row30328Orientation.signs 90 0x852085768276768586758765807372636572805287b032a082508730652063b882b6a2b5a0b5b0a580736073a372b0528052605287b086a0b3a0b2a072a032a06370825063b882b6a2b5a8758073a6726572a372b05280526052a8b087b086a0b3a0b2a072a032a08250823082b6a2b5a0b5b0a58073a6726572a372b0526052a8b087b086a065a0b2a072a032a0a8b7a2b5a0b5b0a58073a6726572a372b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052) = box30328_29_gram760_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x852085768276768586758765807372636572805287b032a082508730652063b882b6a2b5a0b5b0a580736073a372b0528052605287b086a0b3a0b2a072a032a06370825063b882b6a2b5a8758073a6726572a372b05280526052a8b087b086a0b3a0b2a072a032a08250823082b6a2b5a0b5b0a58073a6726572a372b0526052a8b087b086a065a0b2a072a032a0a8b7a2b5a0b5b0a58073a6726572a372b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052 box30328_29_gram760_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x852085768276768586758765807372636572805287b032a082508730652063b882b6a2b5a0b5b0a580736073a372b0528052605287b086a0b3a0b2a072a032a06370825063b882b6a2b5a8758073a6726572a372b05280526052a8b087b086a0b3a0b2a072a032a08250823082b6a2b5a0b5b0a5 box30328_29_gram760_run32_eq (box30328_29_gram760_run64_eq))

def box30328_29_gram760 : Tree 12 := .close 90 0x852085768276768586758765807372636572805287b032a082508730652063b882b6a2b5a0b5b0a580736073a372b0528052605287b086a0b3a0b2a072a032a06370825063b882b6a2b5a8758073a6726572a372b05280526052a8b087b086a0b3a0b2a072a032a08250823082b6a2b5a0b5b0a58073a6726572a372b0526052a8b087b086a065a0b2a072a032a0a8b7a2b5a0b5b0a58073a6726572a372b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052
private theorem box30328_29_gram760_checked : box30328_29_gram760.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram754_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram760_run (by decide +kernel)

def box30328_29_gram754 : Tree 12 := .split 8 0xb2a6a0b58073b3a7b0a787b5a0b5ba75 0 5 (153078703905422) box30328_29_gram755 box30328_29_gram760
private theorem box30328_29_gram754_checked : box30328_29_gram754.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram748_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram754_run box30328_29_gram754_left_eq box30328_29_gram754_right_eq box30328_29_gram755_checked box30328_29_gram760_checked

def box30328_29_gram748 : Tree 12 := .split 2 0x63723270 5 7 (-149416916714766) box30328_29_gram749 box30328_29_gram754
private theorem box30328_29_gram748_checked : box30328_29_gram748.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram747_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram748_run box30328_29_gram748_left_eq box30328_29_gram748_right_eq box30328_29_gram749_checked box30328_29_gram754_checked

private def box30328_29_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram747_right.bind (run row30328Orientation.signs 32 0x60b8b08780b6b076b0a5a085a87587658073607387637063805287b06370825087307630652063b882b680b6b376b0768073607386a06370a850a830823063b880b6b376b076b0a58765b2658073a372a062605286a065a06370327063b8a8b7b2a7b37687658073a6726572a062605287b086a065a0637072a6b0a5a87360a2a6726572a3726372a07260523270a85072a6a0738073a67265727230))).map Grid.toRows)
private def box30328_29_gram761_run0 : Option (Grid 12) := box30328_29_gram761_run0Rows.map Grid.ofRows
private theorem box30328_29_gram761_run0_eq : (box30328_29_gram747_right.bind (run row30328Orientation.signs 32 0x60b8b08780b6b076b0a5a085a87587658073607387637063805287b06370825087307630652063b882b680b6b376b0768073607386a06370a850a830823063b880b6b376b076b0a58765b2658073a372a062605286a065a06370327063b8a8b7b2a7b37687658073a6726572a062605287b086a065a0637072a6b0a5a87360a2a6726572a3726372a07260523270a85072a6a0738073a67265727230)) = box30328_29_gram761_run0 := by decide +kernel

private def box30328_29_gram761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram761_run0.bind (run row30328Orientation.signs 32 0x60b8b08780b6b076b0a5a085a87587658073607387637063805287b06370825087307630652063b882b680b6b376b0768073607386a06370a850a830823063b880b6b376b076b0a58765b2658073a372a062605286a065a063703270))).map Grid.toRows)
private def box30328_29_gram761_run32 : Option (Grid 12) := box30328_29_gram761_run32Rows.map Grid.ofRows
private theorem box30328_29_gram761_run32_eq : (box30328_29_gram761_run0.bind (run row30328Orientation.signs 32 0x60b8b08780b6b076b0a5a085a87587658073607387637063805287b06370825087307630652063b882b680b6b376b0768073607386a06370a850a830823063b880b6b376b076b0a58765b2658073a372a062605286a065a063703270)) = box30328_29_gram761_run32 := by decide +kernel

private def box30328_29_gram761_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram761_run32.bind (run row30328Orientation.signs 14 0x60b8b08780b6b076b0a5a085a87587658073607387637063805287b0))).map Grid.toRows)
private def box30328_29_gram761_run64 : Option (Grid 12) := box30328_29_gram761_run64Rows.map Grid.ofRows
private theorem box30328_29_gram761_run64_eq : (box30328_29_gram761_run32.bind (run row30328Orientation.signs 14 0x60b8b08780b6b076b0a5a085a87587658073607387637063805287b0)) = box30328_29_gram761_run64 := by decide +kernel

private theorem box30328_29_gram761_run : box30328_29_gram747_right.bind (run row30328Orientation.signs 78 0x60b8b08780b6b076b0a5a085a87587658073607387637063805287b06370825087307630652063b882b680b6b376b0768073607386a06370a850a830823063b880b6b376b076b0a58765b2658073a372a062605286a065a06370327063b8a8b7b2a7b37687658073a6726572a062605287b086a065a0637072a6b0a5a87360a2a6726572a3726372a07260523270a85072a6a0738073a67265727230) = box30328_29_gram761_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x60b8b08780b6b076b0a5a085a87587658073607387637063805287b06370825087307630652063b882b680b6b376b0768073607386a06370a850a830823063b880b6b376b076b0a58765b2658073a372a062605286a065a06370327063b8a8b7b2a7b37687658073a6726572a062605287b086a065a0637072a6b0a5a87360a2a6726572a3726372a07260523270a85072a6a0738073a67265727230 box30328_29_gram761_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x60b8b08780b6b076b0a5a085a87587658073607387637063805287b06370825087307630652063b882b680b6b376b0768073607386a06370a850a830823063b880b6b376b076b0a58765b2658073a372a062605286a065a063703270 box30328_29_gram761_run32_eq (box30328_29_gram761_run64_eq))

def box30328_29_gram761 : Tree 12 := .close 78 0x60b8b08780b6b076b0a5a085a87587658073607387637063805287b06370825087307630652063b882b680b6b376b0768073607386a06370a850a830823063b880b6b376b076b0a58765b2658073a372a062605286a065a06370327063b8a8b7b2a7b37687658073a6726572a062605287b086a065a0637072a6b0a5a87360a2a6726572a3726372a07260523270a85072a6a0738073a67265727230
private theorem box30328_29_gram761_checked : box30328_29_gram761.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram747_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram761_run (by decide +kernel)

def box30328_29_gram747 : Tree 12 := .split 0 0x0 0 7 (141828560338006) box30328_29_gram748 box30328_29_gram761
theorem box30328_29_gram747_checked : box30328_29_gram747.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram725_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram747_run box30328_29_gram747_left_eq box30328_29_gram747_right_eq box30328_29_gram748_checked box30328_29_gram761_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
