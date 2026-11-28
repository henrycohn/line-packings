module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_3_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram191_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_3_gram229_run0 : Option (Grid 12) := box30328_3_gram229_run0Rows.map Grid.ofRows
private theorem box30328_3_gram229_run0_eq : (box30328_3_gram191_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_3_gram229_run0 := by decide +kernel

private theorem box30328_3_gram229_run : box30328_3_gram191_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_3_gram229_run0 :=
  box30328_3_gram229_run0_eq

private def box30328_3_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram229_run0 0 0 0 7 (157199288622896) false).map Grid.toRows)
private def box30328_3_gram229_left : Option (Grid 12) := box30328_3_gram229_leftRows.map Grid.ofRows
private theorem box30328_3_gram229_left_eq : splitChild? row30328Orientation.signs box30328_3_gram229_run0 0 0 0 7 (157199288622896) false = box30328_3_gram229_left := by decide +kernel

private def box30328_3_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram229_run0 0 0 0 7 (157199288622896) true).map Grid.toRows)
private def box30328_3_gram229_right : Option (Grid 12) := box30328_3_gram229_rightRows.map Grid.ofRows
private theorem box30328_3_gram229_right_eq : splitChild? row30328Orientation.signs box30328_3_gram229_run0 0 0 0 7 (157199288622896) true = box30328_3_gram229_right := by decide +kernel

private theorem box30328_3_gram230_run : box30328_3_gram229_left.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram229_left :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram229_left

private def box30328_3_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram229_left 0 0 5 7 (-158661617238822) false).map Grid.toRows)
private def box30328_3_gram230_left : Option (Grid 12) := box30328_3_gram230_leftRows.map Grid.ofRows
private theorem box30328_3_gram230_left_eq : splitChild? row30328Orientation.signs box30328_3_gram229_left 0 0 5 7 (-158661617238822) false = box30328_3_gram230_left := by decide +kernel

private def box30328_3_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram229_left 0 0 5 7 (-158661617238822) true).map Grid.toRows)
private def box30328_3_gram230_right : Option (Grid 12) := box30328_3_gram230_rightRows.map Grid.ofRows
private theorem box30328_3_gram230_right_eq : splitChild? row30328Orientation.signs box30328_3_gram229_left 0 0 5 7 (-158661617238822) true = box30328_3_gram230_right := by decide +kernel

private def box30328_3_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram230_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_3_gram231_run0 : Option (Grid 12) := box30328_3_gram231_run0Rows.map Grid.ofRows
private theorem box30328_3_gram231_run0_eq : (box30328_3_gram230_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_3_gram231_run0 := by decide +kernel

private theorem box30328_3_gram231_run : box30328_3_gram230_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_3_gram231_run0 :=
  box30328_3_gram231_run0_eq

def box30328_3_gram231 : Tree 12 := .close 1 0x7150
private theorem box30328_3_gram231_checked : box30328_3_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram230_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram231_run (by decide +kernel)

private def box30328_3_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram230_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_3_gram232_run0 : Option (Grid 12) := box30328_3_gram232_run0Rows.map Grid.ofRows
private theorem box30328_3_gram232_run0_eq : (box30328_3_gram230_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_3_gram232_run0 := by decide +kernel

private theorem box30328_3_gram232_run : box30328_3_gram230_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_3_gram232_run0 :=
  box30328_3_gram232_run0_eq

private def box30328_3_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram232_run0 0 0 0 5 (180863021787637) false).map Grid.toRows)
private def box30328_3_gram232_left : Option (Grid 12) := box30328_3_gram232_leftRows.map Grid.ofRows
private theorem box30328_3_gram232_left_eq : splitChild? row30328Orientation.signs box30328_3_gram232_run0 0 0 0 5 (180863021787637) false = box30328_3_gram232_left := by decide +kernel

private def box30328_3_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram232_run0 0 0 0 5 (180863021787637) true).map Grid.toRows)
private def box30328_3_gram232_right : Option (Grid 12) := box30328_3_gram232_rightRows.map Grid.ofRows
private theorem box30328_3_gram232_right_eq : splitChild? row30328Orientation.signs box30328_3_gram232_run0 0 0 0 5 (180863021787637) true = box30328_3_gram232_right := by decide +kernel

private def box30328_3_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram232_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150))).map Grid.toRows)
private def box30328_3_gram233_run0 : Option (Grid 12) := box30328_3_gram233_run0Rows.map Grid.ofRows
private theorem box30328_3_gram233_run0_eq : (box30328_3_gram232_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150)) = box30328_3_gram233_run0 := by decide +kernel

private theorem box30328_3_gram233_run : box30328_3_gram232_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150) = box30328_3_gram233_run0 :=
  box30328_3_gram233_run0_eq

private def box30328_3_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram233_run0 0 0 0 7 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram233_left : Option (Grid 12) := box30328_3_gram233_leftRows.map Grid.ofRows
private theorem box30328_3_gram233_left_eq : splitChild? row30328Orientation.signs box30328_3_gram233_run0 0 0 0 7 (133535555458154) false = box30328_3_gram233_left := by decide +kernel

private def box30328_3_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram233_run0 0 0 0 7 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram233_right : Option (Grid 12) := box30328_3_gram233_rightRows.map Grid.ofRows
private theorem box30328_3_gram233_right_eq : splitChild? row30328Orientation.signs box30328_3_gram233_run0 0 0 0 7 (133535555458154) true = box30328_3_gram233_right := by decide +kernel

private def box30328_3_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram233_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_3_gram234_run0 : Option (Grid 12) := box30328_3_gram234_run0Rows.map Grid.ofRows
private theorem box30328_3_gram234_run0_eq : (box30328_3_gram233_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_3_gram234_run0 := by decide +kernel

private theorem box30328_3_gram234_run : box30328_3_gram233_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_3_gram234_run0 :=
  box30328_3_gram234_run0_eq

private def box30328_3_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram234_run0 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram234_left : Option (Grid 12) := box30328_3_gram234_leftRows.map Grid.ofRows
private theorem box30328_3_gram234_left_eq : splitChild? row30328Orientation.signs box30328_3_gram234_run0 0 0 5 7 (-135729048382044) false = box30328_3_gram234_left := by decide +kernel

private def box30328_3_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram234_run0 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram234_right : Option (Grid 12) := box30328_3_gram234_rightRows.map Grid.ofRows
private theorem box30328_3_gram234_right_eq : splitChild? row30328Orientation.signs box30328_3_gram234_run0 0 0 5 7 (-135729048382044) true = box30328_3_gram234_right := by decide +kernel

private def box30328_3_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram234_left.bind (run row30328Orientation.signs 32 0x63b8a37272a032a086708230a8b7a2b580738753b3a2a672a3726072b052b2a072a0531032a031707130a0b5a3723172b05271a5a1b0b2a072a032a072b5a0b5a372b052b2a072a03270a0b5b0a5ba75))).map Grid.toRows)
private def box30328_3_gram235_run0 : Option (Grid 12) := box30328_3_gram235_run0Rows.map Grid.ofRows
private theorem box30328_3_gram235_run0_eq : (box30328_3_gram234_left.bind (run row30328Orientation.signs 32 0x63b8a37272a032a086708230a8b7a2b580738753b3a2a672a3726072b052b2a072a0531032a031707130a0b5a3723172b05271a5a1b0b2a072a032a072b5a0b5a372b052b2a072a03270a0b5b0a5ba75)) = box30328_3_gram235_run0 := by decide +kernel

private def box30328_3_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram235_run0.bind (run row30328Orientation.signs 8 0x63b8a37272a032a086708230a8b7a2b5))).map Grid.toRows)
private def box30328_3_gram235_run32 : Option (Grid 12) := box30328_3_gram235_run32Rows.map Grid.ofRows
private theorem box30328_3_gram235_run32_eq : (box30328_3_gram235_run0.bind (run row30328Orientation.signs 8 0x63b8a37272a032a086708230a8b7a2b5)) = box30328_3_gram235_run32 := by decide +kernel

private theorem box30328_3_gram235_run : box30328_3_gram234_left.bind (run row30328Orientation.signs 40 0x63b8a37272a032a086708230a8b7a2b580738753b3a2a672a3726072b052b2a072a0531032a031707130a0b5a3723172b05271a5a1b0b2a072a032a072b5a0b5a372b052b2a072a03270a0b5b0a5ba75) = box30328_3_gram235_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x63b8a37272a032a086708230a8b7a2b580738753b3a2a672a3726072b052b2a072a0531032a031707130a0b5a3723172b05271a5a1b0b2a072a032a072b5a0b5a372b052b2a072a03270a0b5b0a5ba75 box30328_3_gram235_run0_eq (box30328_3_gram235_run32_eq)

private def box30328_3_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram235_run32 0 0 0 5 (169031155205266) false).map Grid.toRows)
private def box30328_3_gram235_left : Option (Grid 12) := box30328_3_gram235_leftRows.map Grid.ofRows
private theorem box30328_3_gram235_left_eq : splitChild? row30328Orientation.signs box30328_3_gram235_run32 0 0 0 5 (169031155205266) false = box30328_3_gram235_left := by decide +kernel

private def box30328_3_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram235_run32 0 0 0 5 (169031155205266) true).map Grid.toRows)
private def box30328_3_gram235_right : Option (Grid 12) := box30328_3_gram235_rightRows.map Grid.ofRows
private theorem box30328_3_gram235_right_eq : splitChild? row30328Orientation.signs box30328_3_gram235_run32 0 0 0 5 (169031155205266) true = box30328_3_gram235_right := by decide +kernel

private def box30328_3_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram235_left.bind (run row30328Orientation.signs 31 0x6320327672b56385b265658360737263865353826372653232a063b882b6a2b5a372637286a0b3a0b2a072a032a0a0b58073a85387538253b05265205310))).map Grid.toRows)
private def box30328_3_gram236_run0 : Option (Grid 12) := box30328_3_gram236_run0Rows.map Grid.ofRows
private theorem box30328_3_gram236_run0_eq : (box30328_3_gram235_left.bind (run row30328Orientation.signs 31 0x6320327672b56385b265658360737263865353826372653232a063b882b6a2b5a372637286a0b3a0b2a072a032a0a0b58073a85387538253b05265205310)) = box30328_3_gram236_run0 := by decide +kernel

private theorem box30328_3_gram236_run : box30328_3_gram235_left.bind (run row30328Orientation.signs 31 0x6320327672b56385b265658360737263865353826372653232a063b882b6a2b5a372637286a0b3a0b2a072a032a0a0b58073a85387538253b05265205310) = box30328_3_gram236_run0 :=
  box30328_3_gram236_run0_eq

def box30328_3_gram236 : Tree 12 := .close 31 0x6320327672b56385b265658360737263865353826372653232a063b882b6a2b5a372637286a0b3a0b2a072a032a0a0b58073a85387538253b05265205310
private theorem box30328_3_gram236_checked : box30328_3_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram235_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram236_run (by decide +kernel)

private def box30328_3_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram235_right.bind (run row30328Orientation.signs 28 0x60b880b68673807363728762b05286a0b2a032a063b882b6a2b5a0b5b0a586738073a85387538253b3a2a37263726072b2a032a072505310))).map Grid.toRows)
private def box30328_3_gram237_run0 : Option (Grid 12) := box30328_3_gram237_run0Rows.map Grid.ofRows
private theorem box30328_3_gram237_run0_eq : (box30328_3_gram235_right.bind (run row30328Orientation.signs 28 0x60b880b68673807363728762b05286a0b2a032a063b882b6a2b5a0b5b0a586738073a85387538253b3a2a37263726072b2a032a072505310)) = box30328_3_gram237_run0 := by decide +kernel

private theorem box30328_3_gram237_run : box30328_3_gram235_right.bind (run row30328Orientation.signs 28 0x60b880b68673807363728762b05286a0b2a032a063b882b6a2b5a0b5b0a586738073a85387538253b3a2a37263726072b2a032a072505310) = box30328_3_gram237_run0 :=
  box30328_3_gram237_run0_eq

def box30328_3_gram237 : Tree 12 := .close 28 0x60b880b68673807363728762b05286a0b2a032a063b882b6a2b5a0b5b0a586738073a85387538253b3a2a37263726072b2a032a072505310
private theorem box30328_3_gram237_checked : box30328_3_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram235_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram237_run (by decide +kernel)

def box30328_3_gram235 : Tree 12 := .split 40 0x63b8a37272a032a086708230a8b7a2b580738753b3a2a672a3726072b052b2a072a0531032a031707130a0b5a3723172b05271a5a1b0b2a072a032a072b5a0b5a372b052b2a072a03270a0b5b0a5ba75 0 5 (169031155205266) box30328_3_gram236 box30328_3_gram237
private theorem box30328_3_gram235_checked : box30328_3_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram234_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram235_run box30328_3_gram235_left_eq box30328_3_gram235_right_eq box30328_3_gram236_checked box30328_3_gram237_checked

private def box30328_3_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram234_right.bind (run row30328Orientation.signs 32 0x653232a063b8a3b753b7a2b5b2756583867372636372a05172a032a0b310531063b8a3b753b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a031707130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b5b1a571a5a372a1723172b0526052b27172a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a071306520a0b571a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a7b0a787b5a0b571a5b0a5ba75a3723270))).map Grid.toRows)
private def box30328_3_gram238_run0 : Option (Grid 12) := box30328_3_gram238_run0Rows.map Grid.ofRows
private theorem box30328_3_gram238_run0_eq : (box30328_3_gram234_right.bind (run row30328Orientation.signs 32 0x653232a063b8a3b753b7a2b5b2756583867372636372a05172a032a0b310531063b8a3b753b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a031707130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b5b1a571a5a372a1723172b0526052b27172a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a071306520a0b571a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a7b0a787b5a0b571a5b0a5ba75a3723270)) = box30328_3_gram238_run0 := by decide +kernel

private def box30328_3_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram238_run0.bind (run row30328Orientation.signs 32 0x653232a063b8a3b753b7a2b5b2756583867372636372a05172a032a0b310531063b8a3b753b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a031707130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b5b1a571a5a372a1723172b0526052b27172a032a07130a0b571a5b0a5a372))).map Grid.toRows)
private def box30328_3_gram238_run32 : Option (Grid 12) := box30328_3_gram238_run32Rows.map Grid.ofRows
private theorem box30328_3_gram238_run32_eq : (box30328_3_gram238_run0.bind (run row30328Orientation.signs 32 0x653232a063b8a3b753b7a2b5b2756583867372636372a05172a032a0b310531063b8a3b753b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a031707130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b5b1a571a5a372a1723172b0526052b27172a032a07130a0b571a5b0a5a372)) = box30328_3_gram238_run32 := by decide +kernel

private def box30328_3_gram238_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram238_run32.bind (run row30328Orientation.signs 32 0x653232a063b8a3b753b7a2b5b2756583867372636372a05172a032a0b310531063b8a3b753b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a031707130b31063b8a2b572b5))).map Grid.toRows)
private def box30328_3_gram238_run64 : Option (Grid 12) := box30328_3_gram238_run64Rows.map Grid.ofRows
private theorem box30328_3_gram238_run64_eq : (box30328_3_gram238_run32.bind (run row30328Orientation.signs 32 0x653232a063b8a3b753b7a2b5b2756583867372636372a05172a032a0b310531063b8a3b753b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a031707130b31063b8a2b572b5)) = box30328_3_gram238_run64 := by decide +kernel

private def box30328_3_gram238_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram238_run64.bind (run row30328Orientation.signs 5 0x653232a063b8a3b753b7))).map Grid.toRows)
private def box30328_3_gram238_run96 : Option (Grid 12) := box30328_3_gram238_run96Rows.map Grid.ofRows
private theorem box30328_3_gram238_run96_eq : (box30328_3_gram238_run64.bind (run row30328Orientation.signs 5 0x653232a063b8a3b753b7)) = box30328_3_gram238_run96 := by decide +kernel

private theorem box30328_3_gram238_run : box30328_3_gram234_right.bind (run row30328Orientation.signs 101 0x653232a063b8a3b753b7a2b5b2756583867372636372a05172a032a0b310531063b8a3b753b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a031707130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b5b1a571a5a372a1723172b0526052b27172a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a071306520a0b571a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a7b0a787b5a0b571a5b0a5ba75a3723270) = box30328_3_gram238_run96 :=
  run_from_eq row30328Orientation.signs 32 69 0x653232a063b8a3b753b7a2b5b2756583867372636372a05172a032a0b310531063b8a3b753b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a031707130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b5b1a571a5a372a1723172b0526052b27172a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a071306520a0b571a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a7b0a787b5a0b571a5b0a5ba75a3723270 box30328_3_gram238_run0_eq (run_from_eq row30328Orientation.signs 32 37 0x653232a063b8a3b753b7a2b5b2756583867372636372a05172a032a0b310531063b8a3b753b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a031707130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b5b1a571a5a372a1723172b0526052b27172a032a07130a0b571a5b0a5a372 box30328_3_gram238_run32_eq (run_from_eq row30328Orientation.signs 32 5 0x653232a063b8a3b753b7a2b5b2756583867372636372a05172a032a0b310531063b8a3b753b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a031707130b31063b8a2b572b5 box30328_3_gram238_run64_eq (box30328_3_gram238_run96_eq)))

def box30328_3_gram238 : Tree 12 := .close 101 0x653232a063b8a3b753b7a2b5b2756583867372636372a05172a032a0b310531063b8a3b753b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a031707130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b5b1a571a5a372a1723172b0526052b27172a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a071306520a0b571a5807331a2a372a172b0526052b2a072a032a07130312065b765a7b3a7b0a787b5a0b571a5b0a5ba75a3723270
private theorem box30328_3_gram238_checked : box30328_3_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram234_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram238_run (by decide +kernel)

def box30328_3_gram234 : Tree 12 := .split 1 0x72a0 5 7 (-135729048382044) box30328_3_gram235 box30328_3_gram238
private theorem box30328_3_gram234_checked : box30328_3_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram233_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram234_run box30328_3_gram234_left_eq box30328_3_gram234_right_eq box30328_3_gram235_checked box30328_3_gram238_checked

private def box30328_3_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram233_right.bind (run row30328Orientation.signs 32 0x6073605263b865836372b352b27186a065a053a072a032a0a83063b8a853a672a372b35280526052b271a05186a065a053a072a032a0a83082b6a85382536572a372a1726052b271a05186a065a053a072a032a0a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05172a032a08230652071a56572a372a1726072a05172a032a07130531071a5a1723172a05172a032a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230))).map Grid.toRows)
private def box30328_3_gram239_run0 : Option (Grid 12) := box30328_3_gram239_run0Rows.map Grid.ofRows
private theorem box30328_3_gram239_run0_eq : (box30328_3_gram233_right.bind (run row30328Orientation.signs 32 0x6073605263b865836372b352b27186a065a053a072a032a0a83063b8a853a672a372b35280526052b271a05186a065a053a072a032a0a83082b6a85382536572a372a1726052b271a05186a065a053a072a032a0a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05172a032a08230652071a56572a372a1726072a05172a032a07130531071a5a1723172a05172a032a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230)) = box30328_3_gram239_run0 := by decide +kernel

private def box30328_3_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram239_run0.bind (run row30328Orientation.signs 32 0x6073605263b865836372b352b27186a065a053a072a032a0a83063b8a853a672a372b35280526052b271a05186a065a053a072a032a0a83082b6a85382536572a372a1726052b271a05186a065a053a072a032a0a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05172a032a08230652071a56572a372a1726072a05172a032a07130531071a5a1723172))).map Grid.toRows)
private def box30328_3_gram239_run32 : Option (Grid 12) := box30328_3_gram239_run32Rows.map Grid.ofRows
private theorem box30328_3_gram239_run32_eq : (box30328_3_gram239_run0.bind (run row30328Orientation.signs 32 0x6073605263b865836372b352b27186a065a053a072a032a0a83063b8a853a672a372b35280526052b271a05186a065a053a072a032a0a83082b6a85382536572a372a1726052b271a05186a065a053a072a032a0a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05172a032a08230652071a56572a372a1726072a05172a032a07130531071a5a1723172)) = box30328_3_gram239_run32 := by decide +kernel

private def box30328_3_gram239_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram239_run32.bind (run row30328Orientation.signs 32 0x6073605263b865836372b352b27186a065a053a072a032a0a83063b8a853a672a372b35280526052b271a05186a065a053a072a032a0a83082b6a85382536572a372a1726052b271a05186a065a053a072a032a0a873a853))).map Grid.toRows)
private def box30328_3_gram239_run64 : Option (Grid 12) := box30328_3_gram239_run64Rows.map Grid.ofRows
private theorem box30328_3_gram239_run64_eq : (box30328_3_gram239_run32.bind (run row30328Orientation.signs 32 0x6073605263b865836372b352b27186a065a053a072a032a0a83063b8a853a672a372b35280526052b271a05186a065a053a072a032a0a83082b6a85382536572a372a1726052b271a05186a065a053a072a032a0a873a853)) = box30328_3_gram239_run64 := by decide +kernel

private def box30328_3_gram239_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram239_run64.bind (run row30328Orientation.signs 12 0x6073605263b865836372b352b27186a065a053a072a032a0))).map Grid.toRows)
private def box30328_3_gram239_run96 : Option (Grid 12) := box30328_3_gram239_run96Rows.map Grid.ofRows
private theorem box30328_3_gram239_run96_eq : (box30328_3_gram239_run64.bind (run row30328Orientation.signs 12 0x6073605263b865836372b352b27186a065a053a072a032a0)) = box30328_3_gram239_run96 := by decide +kernel

private theorem box30328_3_gram239_run : box30328_3_gram233_right.bind (run row30328Orientation.signs 108 0x6073605263b865836372b352b27186a065a053a072a032a0a83063b8a853a672a372b35280526052b271a05186a065a053a072a032a0a83082b6a85382536572a372a1726052b271a05186a065a053a072a032a0a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05172a032a08230652071a56572a372a1726072a05172a032a07130531071a5a1723172a05172a032a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230) = box30328_3_gram239_run96 :=
  run_from_eq row30328Orientation.signs 32 76 0x6073605263b865836372b352b27186a065a053a072a032a0a83063b8a853a672a372b35280526052b271a05186a065a053a072a032a0a83082b6a85382536572a372a1726052b271a05186a065a053a072a032a0a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05172a032a08230652071a56572a372a1726072a05172a032a07130531071a5a1723172a05172a032a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230 box30328_3_gram239_run0_eq (run_from_eq row30328Orientation.signs 32 44 0x6073605263b865836372b352b27186a065a053a072a032a0a83063b8a853a672a372b35280526052b271a05186a065a053a072a032a0a83082b6a85382536572a372a1726052b271a05186a065a053a072a032a0a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05172a032a08230652071a56572a372a1726072a05172a032a07130531071a5a1723172 box30328_3_gram239_run32_eq (run_from_eq row30328Orientation.signs 32 12 0x6073605263b865836372b352b27186a065a053a072a032a0a83063b8a853a672a372b35280526052b271a05186a065a053a072a032a0a83082b6a85382536572a372a1726052b271a05186a065a053a072a032a0a873a853 box30328_3_gram239_run64_eq (box30328_3_gram239_run96_eq)))

def box30328_3_gram239 : Tree 12 := .close 108 0x6073605263b865836372b352b27186a065a053a072a032a0a83063b8a853a672a372b35280526052b271a05186a065a053a072a032a0a83082b6a85382536572a372a1726052b271a05186a065a053a072a032a0a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05172a032a08230652071a56572a372a1726072a05172a032a07130531071a5a1723172a05172a032a0713071a5a1723172a05172a032a0713071a531a2a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5a07380737230
private theorem box30328_3_gram239_checked : box30328_3_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram233_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram239_run (by decide +kernel)

def box30328_3_gram233 : Tree 12 := .split 4 0xa152b052b2512150 0 7 (133535555458154) box30328_3_gram234 box30328_3_gram239
private theorem box30328_3_gram233_checked : box30328_3_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram232_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram233_run box30328_3_gram233_left_eq box30328_3_gram233_right_eq box30328_3_gram234_checked box30328_3_gram239_checked

private def box30328_3_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram232_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_3_gram240_run0 : Option (Grid 12) := box30328_3_gram240_run0Rows.map Grid.ofRows
private theorem box30328_3_gram240_run0_eq : (box30328_3_gram232_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_3_gram240_run0 := by decide +kernel

private theorem box30328_3_gram240_run : box30328_3_gram232_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_3_gram240_run0 :=
  box30328_3_gram240_run0_eq

private def box30328_3_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram240_run0 0 0 0 7 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram240_left : Option (Grid 12) := box30328_3_gram240_leftRows.map Grid.ofRows
private theorem box30328_3_gram240_left_eq : splitChild? row30328Orientation.signs box30328_3_gram240_run0 0 0 0 7 (133535555458154) false = box30328_3_gram240_left := by decide +kernel

private def box30328_3_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram240_run0 0 0 0 7 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram240_right : Option (Grid 12) := box30328_3_gram240_rightRows.map Grid.ofRows
private theorem box30328_3_gram240_right_eq : splitChild? row30328Orientation.signs box30328_3_gram240_run0 0 0 0 7 (133535555458154) true = box30328_3_gram240_right := by decide +kernel

private def box30328_3_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram240_left.bind (run row30328Orientation.signs 30 0xa0b5b0a53172607272a032a0a0b571a5b0a5a372a172b052b27132a07130317271a5a372a17232a0713071a531a2a372a13232a0a37272a032a0a370))).map Grid.toRows)
private def box30328_3_gram241_run0 : Option (Grid 12) := box30328_3_gram241_run0Rows.map Grid.ofRows
private theorem box30328_3_gram241_run0_eq : (box30328_3_gram240_left.bind (run row30328Orientation.signs 30 0xa0b5b0a53172607272a032a0a0b571a5b0a5a372a172b052b27132a07130317271a5a372a17232a0713071a531a2a372a13232a0a37272a032a0a370)) = box30328_3_gram241_run0 := by decide +kernel

private theorem box30328_3_gram241_run : box30328_3_gram240_left.bind (run row30328Orientation.signs 30 0xa0b5b0a53172607272a032a0a0b571a5b0a5a372a172b052b27132a07130317271a5a372a17232a0713071a531a2a372a13232a0a37272a032a0a370) = box30328_3_gram241_run0 :=
  box30328_3_gram241_run0_eq

private def box30328_3_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram241_run0 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram241_left : Option (Grid 12) := box30328_3_gram241_leftRows.map Grid.ofRows
private theorem box30328_3_gram241_left_eq : splitChild? row30328Orientation.signs box30328_3_gram241_run0 0 0 5 7 (-135729048382044) false = box30328_3_gram241_left := by decide +kernel

private def box30328_3_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram241_run0 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram241_right : Option (Grid 12) := box30328_3_gram241_rightRows.map Grid.ofRows
private theorem box30328_3_gram241_right_eq : splitChild? row30328Orientation.signs box30328_3_gram241_run0 0 0 5 7 (-135729048382044) true = box30328_3_gram241_right := by decide +kernel

private def box30328_3_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram241_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_3_gram242_run0 : Option (Grid 12) := box30328_3_gram242_run0Rows.map Grid.ofRows
private theorem box30328_3_gram242_run0_eq : (box30328_3_gram241_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_3_gram242_run0 := by decide +kernel

private theorem box30328_3_gram242_run : box30328_3_gram241_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_3_gram242_run0 :=
  box30328_3_gram242_run0_eq

def box30328_3_gram242 : Tree 12 := .close 1 0x7150
private theorem box30328_3_gram242_checked : box30328_3_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram241_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram242_run (by decide +kernel)

private def box30328_3_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram241_right.bind (run row30328Orientation.signs 32 0x65838563865363727632653272a032a0531063b8a2b572b5a0b58673b3a2a3726372b05287b0b2a072a032a0317063b865b7b3a7b0a7a2b572b5a0b571a5b0a5ba758675a175a372b352b052b27172a032a0713065205310))).map Grid.toRows)
private def box30328_3_gram243_run0 : Option (Grid 12) := box30328_3_gram243_run0Rows.map Grid.ofRows
private theorem box30328_3_gram243_run0_eq : (box30328_3_gram241_right.bind (run row30328Orientation.signs 32 0x65838563865363727632653272a032a0531063b8a2b572b5a0b58673b3a2a3726372b05287b0b2a072a032a0317063b865b7b3a7b0a7a2b572b5a0b571a5b0a5ba758675a175a372b352b052b27172a032a0713065205310)) = box30328_3_gram243_run0 := by decide +kernel

private def box30328_3_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram243_run0.bind (run row30328Orientation.signs 12 0x65838563865363727632653272a032a0531063b8a2b572b5))).map Grid.toRows)
private def box30328_3_gram243_run32 : Option (Grid 12) := box30328_3_gram243_run32Rows.map Grid.ofRows
private theorem box30328_3_gram243_run32_eq : (box30328_3_gram243_run0.bind (run row30328Orientation.signs 12 0x65838563865363727632653272a032a0531063b8a2b572b5)) = box30328_3_gram243_run32 := by decide +kernel

private theorem box30328_3_gram243_run : box30328_3_gram241_right.bind (run row30328Orientation.signs 44 0x65838563865363727632653272a032a0531063b8a2b572b5a0b58673b3a2a3726372b05287b0b2a072a032a0317063b865b7b3a7b0a7a2b572b5a0b571a5b0a5ba758675a175a372b352b052b27172a032a0713065205310) = box30328_3_gram243_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x65838563865363727632653272a032a0531063b8a2b572b5a0b58673b3a2a3726372b05287b0b2a072a032a0317063b865b7b3a7b0a7a2b572b5a0b571a5b0a5ba758675a175a372b352b052b27172a032a0713065205310 box30328_3_gram243_run0_eq (box30328_3_gram243_run32_eq)

def box30328_3_gram243 : Tree 12 := .close 44 0x65838563865363727632653272a032a0531063b8a2b572b5a0b58673b3a2a3726372b05287b0b2a072a032a0317063b865b7b3a7b0a7a2b572b5a0b571a5b0a5ba758675a175a372b352b052b27172a032a0713065205310
private theorem box30328_3_gram243_checked : box30328_3_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram241_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram243_run (by decide +kernel)

def box30328_3_gram241 : Tree 12 := .split 30 0xa0b5b0a53172607272a032a0a0b571a5b0a5a372a172b052b27132a07130317271a5a372a17232a0713071a531a2a372a13232a0a37272a032a0a370 5 7 (-135729048382044) box30328_3_gram242 box30328_3_gram243
private theorem box30328_3_gram241_checked : box30328_3_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram240_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram241_run box30328_3_gram241_left_eq box30328_3_gram241_right_eq box30328_3_gram242_checked box30328_3_gram243_checked

private def box30328_3_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram240_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_3_gram244_run0 : Option (Grid 12) := box30328_3_gram244_run0Rows.map Grid.ofRows
private theorem box30328_3_gram244_run0_eq : (box30328_3_gram240_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_3_gram244_run0 := by decide +kernel

private theorem box30328_3_gram244_run : box30328_3_gram240_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_3_gram244_run0 :=
  box30328_3_gram244_run0_eq

def box30328_3_gram244 : Tree 12 := .close 1 0x7150
private theorem box30328_3_gram244_checked : box30328_3_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram240_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram244_run (by decide +kernel)

def box30328_3_gram240 : Tree 12 := .split 2 0xa0522150 0 7 (133535555458154) box30328_3_gram241 box30328_3_gram244
private theorem box30328_3_gram240_checked : box30328_3_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram232_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram240_run box30328_3_gram240_left_eq box30328_3_gram240_right_eq box30328_3_gram241_checked box30328_3_gram244_checked

def box30328_3_gram232 : Tree 12 := .split 1 0xba75 0 5 (180863021787637) box30328_3_gram233 box30328_3_gram240
private theorem box30328_3_gram232_checked : box30328_3_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram230_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram232_run box30328_3_gram232_left_eq box30328_3_gram232_right_eq box30328_3_gram233_checked box30328_3_gram240_checked

def box30328_3_gram230 : Tree 12 := .split 0 0x0 5 7 (-158661617238822) box30328_3_gram231 box30328_3_gram232
private theorem box30328_3_gram230_checked : box30328_3_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram229_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram230_run box30328_3_gram230_left_eq box30328_3_gram230_right_eq box30328_3_gram231_checked box30328_3_gram232_checked

private def box30328_3_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram229_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_3_gram245_run0 : Option (Grid 12) := box30328_3_gram245_run0Rows.map Grid.ofRows
private theorem box30328_3_gram245_run0_eq : (box30328_3_gram229_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_3_gram245_run0 := by decide +kernel

private theorem box30328_3_gram245_run : box30328_3_gram229_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_3_gram245_run0 :=
  box30328_3_gram245_run0_eq

def box30328_3_gram245 : Tree 12 := .close 1 0x7150
private theorem box30328_3_gram245_checked : box30328_3_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram229_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram245_run (by decide +kernel)

def box30328_3_gram229 : Tree 12 := .split 1 0xa052 0 7 (157199288622896) box30328_3_gram230 box30328_3_gram245
theorem box30328_3_gram229_checked : box30328_3_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram191_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram229_run box30328_3_gram229_left_eq box30328_3_gram229_right_eq box30328_3_gram230_checked box30328_3_gram245_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
