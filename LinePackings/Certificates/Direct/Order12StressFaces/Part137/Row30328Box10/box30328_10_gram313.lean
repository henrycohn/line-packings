module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_10_gram313_run : box30328_10_gram265_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram265_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram265_right

private def box30328_10_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram265_right 0 0 0 7 (159110724029403) false).map Grid.toRows)
private def box30328_10_gram313_left : Option (Grid 12) := box30328_10_gram313_leftRows.map Grid.ofRows
private theorem box30328_10_gram313_left_eq : splitChild? row30328Orientation.signs box30328_10_gram265_right 0 0 0 7 (159110724029403) false = box30328_10_gram313_left := by decide +kernel

private def box30328_10_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram265_right 0 0 0 7 (159110724029403) true).map Grid.toRows)
private def box30328_10_gram313_right : Option (Grid 12) := box30328_10_gram313_rightRows.map Grid.ofRows
private theorem box30328_10_gram313_right_eq : splitChild? row30328Orientation.signs box30328_10_gram265_right 0 0 0 7 (159110724029403) true = box30328_10_gram313_right := by decide +kernel

private theorem box30328_10_gram314_run : box30328_10_gram313_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram313_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram313_left

private def box30328_10_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram313_left 0 0 5 7 (-161311345794201) false).map Grid.toRows)
private def box30328_10_gram314_left : Option (Grid 12) := box30328_10_gram314_leftRows.map Grid.ofRows
private theorem box30328_10_gram314_left_eq : splitChild? row30328Orientation.signs box30328_10_gram313_left 0 0 5 7 (-161311345794201) false = box30328_10_gram314_left := by decide +kernel

private def box30328_10_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram313_left 0 0 5 7 (-161311345794201) true).map Grid.toRows)
private def box30328_10_gram314_right : Option (Grid 12) := box30328_10_gram314_rightRows.map Grid.ofRows
private theorem box30328_10_gram314_right_eq : splitChild? row30328Orientation.signs box30328_10_gram313_left 0 0 5 7 (-161311345794201) true = box30328_10_gram314_right := by decide +kernel

private def box30328_10_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram314_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram315_run0 : Option (Grid 12) := box30328_10_gram315_run0Rows.map Grid.ofRows
private theorem box30328_10_gram315_run0_eq : (box30328_10_gram314_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram315_run0 := by decide +kernel

private theorem box30328_10_gram315_run : box30328_10_gram314_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram315_run0 :=
  box30328_10_gram315_run0_eq

def box30328_10_gram315 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram315_checked : box30328_10_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram314_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram315_run (by decide +kernel)

private def box30328_10_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram314_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_10_gram316_run0 : Option (Grid 12) := box30328_10_gram316_run0Rows.map Grid.ofRows
private theorem box30328_10_gram316_run0_eq : (box30328_10_gram314_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_10_gram316_run0 := by decide +kernel

private theorem box30328_10_gram316_run : box30328_10_gram314_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_10_gram316_run0 :=
  box30328_10_gram316_run0_eq

private def box30328_10_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram316_run0 0 0 0 5 (182465252328023) false).map Grid.toRows)
private def box30328_10_gram316_left : Option (Grid 12) := box30328_10_gram316_leftRows.map Grid.ofRows
private theorem box30328_10_gram316_left_eq : splitChild? row30328Orientation.signs box30328_10_gram316_run0 0 0 0 5 (182465252328023) false = box30328_10_gram316_left := by decide +kernel

private def box30328_10_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram316_run0 0 0 0 5 (182465252328023) true).map Grid.toRows)
private def box30328_10_gram316_right : Option (Grid 12) := box30328_10_gram316_rightRows.map Grid.ofRows
private theorem box30328_10_gram316_right_eq : splitChild? row30328Orientation.signs box30328_10_gram316_run0 0 0 0 5 (182465252328023) true = box30328_10_gram316_right := by decide +kernel

private def box30328_10_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram316_left.bind (run row30328Orientation.signs 6 0xa0b5b0a5a0b5b052b2512150))).map Grid.toRows)
private def box30328_10_gram317_run0 : Option (Grid 12) := box30328_10_gram317_run0Rows.map Grid.ofRows
private theorem box30328_10_gram317_run0_eq : (box30328_10_gram316_left.bind (run row30328Orientation.signs 6 0xa0b5b0a5a0b5b052b2512150)) = box30328_10_gram317_run0 := by decide +kernel

private theorem box30328_10_gram317_run : box30328_10_gram316_left.bind (run row30328Orientation.signs 6 0xa0b5b0a5a0b5b052b2512150) = box30328_10_gram317_run0 :=
  box30328_10_gram317_run0_eq

private def box30328_10_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram317_run0 0 0 0 7 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram317_left : Option (Grid 12) := box30328_10_gram317_leftRows.map Grid.ofRows
private theorem box30328_10_gram317_left_eq : splitChild? row30328Orientation.signs box30328_10_gram317_run0 0 0 0 7 (135756195730783) false = box30328_10_gram317_left := by decide +kernel

private def box30328_10_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram317_run0 0 0 0 7 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram317_right : Option (Grid 12) := box30328_10_gram317_rightRows.map Grid.ofRows
private theorem box30328_10_gram317_right_eq : splitChild? row30328Orientation.signs box30328_10_gram317_run0 0 0 0 7 (135756195730783) true = box30328_10_gram317_right := by decide +kernel

private def box30328_10_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram317_left.bind (run row30328Orientation.signs 2 0x327072a0))).map Grid.toRows)
private def box30328_10_gram318_run0 : Option (Grid 12) := box30328_10_gram318_run0Rows.map Grid.ofRows
private theorem box30328_10_gram318_run0_eq : (box30328_10_gram317_left.bind (run row30328Orientation.signs 2 0x327072a0)) = box30328_10_gram318_run0 := by decide +kernel

private theorem box30328_10_gram318_run : box30328_10_gram317_left.bind (run row30328Orientation.signs 2 0x327072a0) = box30328_10_gram318_run0 :=
  box30328_10_gram318_run0_eq

private def box30328_10_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram318_run0 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram318_left : Option (Grid 12) := box30328_10_gram318_leftRows.map Grid.ofRows
private theorem box30328_10_gram318_left_eq : splitChild? row30328Orientation.signs box30328_10_gram318_run0 0 0 5 7 (-139057128377980) false = box30328_10_gram318_left := by decide +kernel

private def box30328_10_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram318_run0 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram318_right : Option (Grid 12) := box30328_10_gram318_rightRows.map Grid.ofRows
private theorem box30328_10_gram318_right_eq : splitChild? row30328Orientation.signs box30328_10_gram318_run0 0 0 5 7 (-139057128377980) true = box30328_10_gram318_right := by decide +kernel

private def box30328_10_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram318_left.bind (run row30328Orientation.signs 32 0x706360526532652063b86587b3a28672873287b032a0873082b6a2b5805286a082b6a8538253a672a37286a0b2a032a05310a2b572b5a0b58073a853a672a372637231707130531053b731726072b052a8b087b0b3a0b2a072a032a082307130a8b7a2b5a0b571a58073a3723172b05287b0a1b0b2a072a032a0a0b571a58073a372b05287b0a1b0b2a072a032a0a370a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_10_gram319_run0 : Option (Grid 12) := box30328_10_gram319_run0Rows.map Grid.ofRows
private theorem box30328_10_gram319_run0_eq : (box30328_10_gram318_left.bind (run row30328Orientation.signs 32 0x706360526532652063b86587b3a28672873287b032a0873082b6a2b5805286a082b6a8538253a672a37286a0b2a032a05310a2b572b5a0b58073a853a672a372637231707130531053b731726072b052a8b087b0b3a0b2a072a032a082307130a8b7a2b5a0b571a58073a3723172b05287b0a1b0b2a072a032a0a0b571a58073a372b05287b0a1b0b2a072a032a0a370a0b5b0a5ba75b075)) = box30328_10_gram319_run0 := by decide +kernel

private def box30328_10_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram319_run0.bind (run row30328Orientation.signs 32 0x706360526532652063b86587b3a28672873287b032a0873082b6a2b5805286a082b6a8538253a672a37286a0b2a032a05310a2b572b5a0b58073a853a672a372637231707130531053b731726072b052a8b087b0b3a0b2a0))).map Grid.toRows)
private def box30328_10_gram319_run32 : Option (Grid 12) := box30328_10_gram319_run32Rows.map Grid.ofRows
private theorem box30328_10_gram319_run32_eq : (box30328_10_gram319_run0.bind (run row30328Orientation.signs 32 0x706360526532652063b86587b3a28672873287b032a0873082b6a2b5805286a082b6a8538253a672a37286a0b2a032a05310a2b572b5a0b58073a853a672a372637231707130531053b731726072b052a8b087b0b3a0b2a0)) = box30328_10_gram319_run32 := by decide +kernel

private def box30328_10_gram319_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram319_run32.bind (run row30328Orientation.signs 12 0x706360526532652063b86587b3a28672873287b032a08730))).map Grid.toRows)
private def box30328_10_gram319_run64 : Option (Grid 12) := box30328_10_gram319_run64Rows.map Grid.ofRows
private theorem box30328_10_gram319_run64_eq : (box30328_10_gram319_run32.bind (run row30328Orientation.signs 12 0x706360526532652063b86587b3a28672873287b032a08730)) = box30328_10_gram319_run64 := by decide +kernel

private theorem box30328_10_gram319_run : box30328_10_gram318_left.bind (run row30328Orientation.signs 76 0x706360526532652063b86587b3a28672873287b032a0873082b6a2b5805286a082b6a8538253a672a37286a0b2a032a05310a2b572b5a0b58073a853a672a372637231707130531053b731726072b052a8b087b0b3a0b2a072a032a082307130a8b7a2b5a0b571a58073a3723172b05287b0a1b0b2a072a032a0a0b571a58073a372b05287b0a1b0b2a072a032a0a370a0b5b0a5ba75b075) = box30328_10_gram319_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x706360526532652063b86587b3a28672873287b032a0873082b6a2b5805286a082b6a8538253a672a37286a0b2a032a05310a2b572b5a0b58073a853a672a372637231707130531053b731726072b052a8b087b0b3a0b2a072a032a082307130a8b7a2b5a0b571a58073a3723172b05287b0a1b0b2a072a032a0a0b571a58073a372b05287b0a1b0b2a072a032a0a370a0b5b0a5ba75b075 box30328_10_gram319_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x706360526532652063b86587b3a28672873287b032a0873082b6a2b5805286a082b6a8538253a672a37286a0b2a032a05310a2b572b5a0b58073a853a672a372637231707130531053b731726072b052a8b087b0b3a0b2a0 box30328_10_gram319_run32_eq (box30328_10_gram319_run64_eq))

def box30328_10_gram319 : Tree 12 := .close 76 0x706360526532652063b86587b3a28672873287b032a0873082b6a2b5805286a082b6a8538253a672a37286a0b2a032a05310a2b572b5a0b58073a853a672a372637231707130531053b731726072b052a8b087b0b3a0b2a072a032a082307130a8b7a2b5a0b571a58073a3723172b05287b0a1b0b2a072a032a0a0b571a58073a372b05287b0a1b0b2a072a032a0a370a0b5b0a5ba75b075
private theorem box30328_10_gram319_checked : box30328_10_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram318_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram319_run (by decide +kernel)

private def box30328_10_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram318_right.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653232a0652063b886736073a372b31063b88673b0736372a05172a032a0b310531063b8a2b5a0b5b1a5a1758673a37263726072b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b572b5a0b571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_10_gram320_run0 : Option (Grid 12) := box30328_10_gram320_run0Rows.map Grid.ofRows
private theorem box30328_10_gram320_run0_eq : (box30328_10_gram318_right.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653232a0652063b886736073a372b31063b88673b0736372a05172a032a0b310531063b8a2b5a0b5b1a5a1758673a37263726072b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b572b5a0b571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75)) = box30328_10_gram320_run0 := by decide +kernel

private def box30328_10_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram320_run0.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653232a0652063b886736073a372b31063b88673b0736372a05172a032a0b310531063b8a2b5a0b5b1a5a1758673a37263726072b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b572b5a0b571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172))).map Grid.toRows)
private def box30328_10_gram320_run32 : Option (Grid 12) := box30328_10_gram320_run32Rows.map Grid.ofRows
private theorem box30328_10_gram320_run32_eq : (box30328_10_gram320_run0.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653232a0652063b886736073a372b31063b88673b0736372a05172a032a0b310531063b8a2b5a0b5b1a5a1758673a37263726072b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b572b5a0b571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172)) = box30328_10_gram320_run32 := by decide +kernel

private def box30328_10_gram320_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram320_run32.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653232a0652063b886736073a372b31063b88673b0736372a05172a032a0b310531063b8a2b5a0b5b1a5a1758673a37263726072b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673))).map Grid.toRows)
private def box30328_10_gram320_run64 : Option (Grid 12) := box30328_10_gram320_run64Rows.map Grid.ofRows
private theorem box30328_10_gram320_run64_eq : (box30328_10_gram320_run32.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653232a0652063b886736073a372b31063b88673b0736372a05172a032a0b310531063b8a2b5a0b5b1a5a1758673a37263726072b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673)) = box30328_10_gram320_run64 := by decide +kernel

private def box30328_10_gram320_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram320_run64.bind (run row30328Orientation.signs 18 0x76535382653263b882b686538253653232a0652063b886736073a372b31063b88673b073))).map Grid.toRows)
private def box30328_10_gram320_run96 : Option (Grid 12) := box30328_10_gram320_run96Rows.map Grid.ofRows
private theorem box30328_10_gram320_run96_eq : (box30328_10_gram320_run64.bind (run row30328Orientation.signs 18 0x76535382653263b882b686538253653232a0652063b886736073a372b31063b88673b073)) = box30328_10_gram320_run96 := by decide +kernel

private theorem box30328_10_gram320_run : box30328_10_gram318_right.bind (run row30328Orientation.signs 114 0x76535382653263b882b686538253653232a0652063b886736073a372b31063b88673b0736372a05172a032a0b310531063b8a2b5a0b5b1a5a1758673a37263726072b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b572b5a0b571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75) = box30328_10_gram320_run96 :=
  run_from_eq row30328Orientation.signs 32 82 0x76535382653263b882b686538253653232a0652063b886736073a372b31063b88673b0736372a05172a032a0b310531063b8a2b5a0b5b1a5a1758673a37263726072b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b572b5a0b571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75 box30328_10_gram320_run0_eq (run_from_eq row30328Orientation.signs 32 50 0x76535382653263b882b686538253653232a0652063b886736073a372b31063b88673b0736372a05172a032a0b310531063b8a2b5a0b5b1a5a1758673a37263726072b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b572b5a0b571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172 box30328_10_gram320_run32_eq (run_from_eq row30328Orientation.signs 32 18 0x76535382653263b882b686538253653232a0652063b886736073a372b31063b88673b0736372a05172a032a0b310531063b8a2b5a0b5b1a5a1758673a37263726072b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673 box30328_10_gram320_run64_eq (box30328_10_gram320_run96_eq)))

def box30328_10_gram320 : Tree 12 := .close 114 0x76535382653263b882b686538253653232a0652063b886736073a372b31063b88673b0736372a05172a032a0b310531063b8a2b5a0b5b1a5a1758673a37263726072b052b27172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b2a072a032a0713063b8a2b572b5a0b571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a071303120a2b5a0b571a5b0a5a372b052a1b0b2a072a032a0a0b5b0a586758073a372b052b2a072a065b765a7b3a7b0a787b5a0b5b0a5ba75
private theorem box30328_10_gram320_checked : box30328_10_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram318_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram320_run (by decide +kernel)

def box30328_10_gram318 : Tree 12 := .split 2 0x327072a0 5 7 (-139057128377980) box30328_10_gram319 box30328_10_gram320
private theorem box30328_10_gram318_checked : box30328_10_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram317_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram318_run box30328_10_gram318_left_eq box30328_10_gram318_right_eq box30328_10_gram319_checked box30328_10_gram320_checked

private def box30328_10_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram317_right.bind (run row30328Orientation.signs 32 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6b37671a5b0a580738253a6726572a372a172317280526052b271a05187b086a065a053a072a032a06370a8507130531063b882b6b37671a5b0a5a87380738253a6726572a372a17231726052b271a05187b086a065a053a072a032a06370a8507130531063b8b37671a5b0a5a8738073a6726572a372a17231726052a05187b086a065a072a032a06370a85082508230713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130a0b571a5b0a5807331a26572a3726372a172605287b065a072a032a071307120a0b5b0a5807331a26572a372a172607287b072a032a0a370a1207120b0a7a0b5b0a5b075a0738073725071507230))).map Grid.toRows)
private def box30328_10_gram321_run0 : Option (Grid 12) := box30328_10_gram321_run0Rows.map Grid.ofRows
private theorem box30328_10_gram321_run0_eq : (box30328_10_gram317_right.bind (run row30328Orientation.signs 32 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6b37671a5b0a580738253a6726572a372a172317280526052b271a05187b086a065a053a072a032a06370a8507130531063b882b6b37671a5b0a5a87380738253a6726572a372a17231726052b271a05187b086a065a053a072a032a06370a8507130531063b8b37671a5b0a5a8738073a6726572a372a17231726052a05187b086a065a072a032a06370a85082508230713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130a0b571a5b0a5807331a26572a3726372a172605287b065a072a032a071307120a0b5b0a5807331a26572a372a172607287b072a032a0a370a1207120b0a7a0b5b0a5b075a0738073725071507230)) = box30328_10_gram321_run0 := by decide +kernel

private def box30328_10_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram321_run0.bind (run row30328Orientation.signs 32 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6b37671a5b0a580738253a6726572a372a172317280526052b271a05187b086a065a053a072a032a06370a8507130531063b882b6b37671a5b0a5a87380738253a6726572a372a17231726052b271a05187b086a065a053a072a032a06370a8507130531063b8b37671a5b0a5a8738073a6726572a372a17231726052a05187b086a065a072a032a06370a85082508230713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130a0b571a5b0a5807331a26572a372))).map Grid.toRows)
private def box30328_10_gram321_run32 : Option (Grid 12) := box30328_10_gram321_run32Rows.map Grid.ofRows
private theorem box30328_10_gram321_run32_eq : (box30328_10_gram321_run0.bind (run row30328Orientation.signs 32 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6b37671a5b0a580738253a6726572a372a172317280526052b271a05187b086a065a053a072a032a06370a8507130531063b882b6b37671a5b0a5a87380738253a6726572a372a17231726052b271a05187b086a065a053a072a032a06370a8507130531063b8b37671a5b0a5a8738073a6726572a372a17231726052a05187b086a065a072a032a06370a85082508230713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130a0b571a5b0a5807331a26572a372)) = box30328_10_gram321_run32 := by decide +kernel

private def box30328_10_gram321_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram321_run32.bind (run row30328Orientation.signs 32 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6b37671a5b0a580738253a6726572a372a172317280526052b271a05187b086a065a053a072a032a06370a8507130531063b882b6b37671a5b0a5a87380738253a6726572a372a17231726052b271a05187b086a065a053a072a032a06370a8507130531063b8b37671a5b0a5a8738073a6726572a372a17231726052a05187b0))).map Grid.toRows)
private def box30328_10_gram321_run64 : Option (Grid 12) := box30328_10_gram321_run64Rows.map Grid.ofRows
private theorem box30328_10_gram321_run64_eq : (box30328_10_gram321_run32.bind (run row30328Orientation.signs 32 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6b37671a5b0a580738253a6726572a372a172317280526052b271a05187b086a065a053a072a032a06370a8507130531063b882b6b37671a5b0a5a87380738253a6726572a372a17231726052b271a05187b086a065a053a072a032a06370a8507130531063b8b37671a5b0a5a8738073a6726572a372a17231726052a05187b0)) = box30328_10_gram321_run64 := by decide +kernel

private def box30328_10_gram321_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram321_run64.bind (run row30328Orientation.signs 32 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6b37671a5b0a580738253a6726572a372a172317280526052b271a05187b086a065a053a072a032a06370a8507130531063b882b6b37671a5b0a5a87380738253))).map Grid.toRows)
private def box30328_10_gram321_run96 : Option (Grid 12) := box30328_10_gram321_run96Rows.map Grid.ofRows
private theorem box30328_10_gram321_run96_eq : (box30328_10_gram321_run64.bind (run row30328Orientation.signs 32 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6b37671a5b0a580738253a6726572a372a172317280526052b271a05187b086a065a053a072a032a06370a8507130531063b882b6b37671a5b0a5a87380738253)) = box30328_10_gram321_run96 := by decide +kernel

private def box30328_10_gram321_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram321_run96.bind (run row30328Orientation.signs 32 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6))).map Grid.toRows)
private def box30328_10_gram321_run128 : Option (Grid 12) := box30328_10_gram321_run128Rows.map Grid.ofRows
private theorem box30328_10_gram321_run128_eq : (box30328_10_gram321_run96.bind (run row30328Orientation.signs 32 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6)) = box30328_10_gram321_run128 := by decide +kernel

private def box30328_10_gram321_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram321_run128.bind (run row30328Orientation.signs 6 0x80b6b076b0a57685a0858675))).map Grid.toRows)
private def box30328_10_gram321_run160 : Option (Grid 12) := box30328_10_gram321_run160Rows.map Grid.ofRows
private theorem box30328_10_gram321_run160_eq : (box30328_10_gram321_run128.bind (run row30328Orientation.signs 6 0x80b6b076b0a57685a0858675)) = box30328_10_gram321_run160 := by decide +kernel

private theorem box30328_10_gram321_run : box30328_10_gram317_right.bind (run row30328Orientation.signs 166 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6b37671a5b0a580738253a6726572a372a172317280526052b271a05187b086a065a053a072a032a06370a8507130531063b882b6b37671a5b0a5a87380738253a6726572a372a17231726052b271a05187b086a065a053a072a032a06370a8507130531063b8b37671a5b0a5a8738073a6726572a372a17231726052a05187b086a065a072a032a06370a85082508230713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130a0b571a5b0a5807331a26572a3726372a172605287b065a072a032a071307120a0b5b0a5807331a26572a372a172607287b072a032a0a370a1207120b0a7a0b5b0a5b075a0738073725071507230) = box30328_10_gram321_run160 :=
  run_from_eq row30328Orientation.signs 32 134 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6b37671a5b0a580738253a6726572a372a172317280526052b271a05187b086a065a053a072a032a06370a8507130531063b882b6b37671a5b0a5a87380738253a6726572a372a17231726052b271a05187b086a065a053a072a032a06370a8507130531063b8b37671a5b0a5a8738073a6726572a372a17231726052a05187b086a065a072a032a06370a85082508230713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130a0b571a5b0a5807331a26572a3726372a172605287b065a072a032a071307120a0b5b0a5807331a26572a372a172607287b072a032a0a370a1207120b0a7a0b5b0a5b075a0738073725071507230 box30328_10_gram321_run0_eq (run_from_eq row30328Orientation.signs 32 102 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6b37671a5b0a580738253a6726572a372a172317280526052b271a05187b086a065a053a072a032a06370a8507130531063b882b6b37671a5b0a5a87380738253a6726572a372a17231726052b271a05187b086a065a053a072a032a06370a8507130531063b8b37671a5b0a5a8738073a6726572a372a17231726052a05187b086a065a072a032a06370a85082508230713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130a0b571a5b0a5807331a26572a372 box30328_10_gram321_run32_eq (run_from_eq row30328Orientation.signs 32 70 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6b37671a5b0a580738253a6726572a372a172317280526052b271a05187b086a065a053a072a032a06370a8507130531063b882b6b37671a5b0a5a87380738253a6726572a372a17231726052b271a05187b086a065a053a072a032a06370a8507130531063b8b37671a5b0a5a8738073a6726572a372a17231726052a05187b0 box30328_10_gram321_run64_eq (run_from_eq row30328Orientation.signs 32 38 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6b37671a5b0a580738253a6726572a372a172317280526052b271a05187b086a065a053a072a032a06370a8507130531063b882b6b37671a5b0a5a87380738253 box30328_10_gram321_run96_eq (run_from_eq row30328Orientation.signs 32 6 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6 box30328_10_gram321_run128_eq (box30328_10_gram321_run160_eq)))))

def box30328_10_gram321 : Tree 12 := .close 166 0x80b6b076b0a57685a0858675876580736073657280526052a832873287b032a0652063b882b6b376b0a58073607380526052b271a05187b086a065a072a06370a850a8308730713063b882b6b37671a5b0a580738253a6726572a372a172317280526052b271a05187b086a065a053a072a032a06370a8507130531063b882b6b37671a5b0a5a87380738253a6726572a372a17231726052b271a05187b086a065a053a072a032a06370a8507130531063b8b37671a5b0a5a8738073a6726572a372a17231726052a05187b086a065a072a032a06370a85082508230713071a5b0a5a8738073a6726572a372a17231726052a05187b065a072a032a07130a0b571a5b0a5807331a26572a3726372a172605287b065a072a032a071307120a0b5b0a5807331a26572a372a172607287b072a032a0a370a1207120b0a7a0b5b0a5b075a0738073725071507230
private theorem box30328_10_gram321_checked : box30328_10_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram317_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram321_run (by decide +kernel)

def box30328_10_gram317 : Tree 12 := .split 6 0xa0b5b0a5a0b5b052b2512150 0 7 (135756195730783) box30328_10_gram318 box30328_10_gram321
private theorem box30328_10_gram317_checked : box30328_10_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram316_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram317_run box30328_10_gram317_left_eq box30328_10_gram317_right_eq box30328_10_gram318_checked box30328_10_gram321_checked

private def box30328_10_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram316_right.bind (run row30328Orientation.signs 1 0xb075))).map Grid.toRows)
private def box30328_10_gram322_run0 : Option (Grid 12) := box30328_10_gram322_run0Rows.map Grid.ofRows
private theorem box30328_10_gram322_run0_eq : (box30328_10_gram316_right.bind (run row30328Orientation.signs 1 0xb075)) = box30328_10_gram322_run0 := by decide +kernel

private theorem box30328_10_gram322_run : box30328_10_gram316_right.bind (run row30328Orientation.signs 1 0xb075) = box30328_10_gram322_run0 :=
  box30328_10_gram322_run0_eq

private def box30328_10_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram322_run0 0 0 0 7 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram322_left : Option (Grid 12) := box30328_10_gram322_leftRows.map Grid.ofRows
private theorem box30328_10_gram322_left_eq : splitChild? row30328Orientation.signs box30328_10_gram322_run0 0 0 0 7 (135756195730783) false = box30328_10_gram322_left := by decide +kernel

private def box30328_10_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram322_run0 0 0 0 7 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram322_right : Option (Grid 12) := box30328_10_gram322_rightRows.map Grid.ofRows
private theorem box30328_10_gram322_right_eq : splitChild? row30328Orientation.signs box30328_10_gram322_run0 0 0 0 7 (135756195730783) true = box30328_10_gram322_right := by decide +kernel

private def box30328_10_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram322_left.bind (run row30328Orientation.signs 18 0x86708073a37287b072a032a0a0b5b0a58073a372607272a032a0a0b5b0a5a37232707250))).map Grid.toRows)
private def box30328_10_gram323_run0 : Option (Grid 12) := box30328_10_gram323_run0Rows.map Grid.ofRows
private theorem box30328_10_gram323_run0_eq : (box30328_10_gram322_left.bind (run row30328Orientation.signs 18 0x86708073a37287b072a032a0a0b5b0a58073a372607272a032a0a0b5b0a5a37232707250)) = box30328_10_gram323_run0 := by decide +kernel

private theorem box30328_10_gram323_run : box30328_10_gram322_left.bind (run row30328Orientation.signs 18 0x86708073a37287b072a032a0a0b5b0a58073a372607272a032a0a0b5b0a5a37232707250) = box30328_10_gram323_run0 :=
  box30328_10_gram323_run0_eq

private def box30328_10_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram323_run0 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram323_left : Option (Grid 12) := box30328_10_gram323_leftRows.map Grid.ofRows
private theorem box30328_10_gram323_left_eq : splitChild? row30328Orientation.signs box30328_10_gram323_run0 0 0 5 7 (-139057128377980) false = box30328_10_gram323_left := by decide +kernel

private def box30328_10_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram323_run0 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram323_right : Option (Grid 12) := box30328_10_gram323_rightRows.map Grid.ofRows
private theorem box30328_10_gram323_right_eq : splitChild? row30328Orientation.signs box30328_10_gram323_run0 0 0 5 7 (-139057128377980) true = box30328_10_gram323_right := by decide +kernel

private def box30328_10_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram323_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram324_run0 : Option (Grid 12) := box30328_10_gram324_run0Rows.map Grid.ofRows
private theorem box30328_10_gram324_run0_eq : (box30328_10_gram323_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram324_run0 := by decide +kernel

private theorem box30328_10_gram324_run : box30328_10_gram323_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram324_run0 :=
  box30328_10_gram324_run0_eq

def box30328_10_gram324 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram324_checked : box30328_10_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram323_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram324_run (by decide +kernel)

private def box30328_10_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram323_right.bind (run row30328Orientation.signs 32 0x852082b6867380736372876286a082a072a032a063b8a8b782b6a2b572b5a0b5a87586738073b3a2a672a3726372607287b0b2a072a032a063b8b3a7b0a7a0b5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_10_gram325_run0 : Option (Grid 12) := box30328_10_gram325_run0Rows.map Grid.ofRows
private theorem box30328_10_gram325_run0_eq : (box30328_10_gram323_right.bind (run row30328Orientation.signs 32 0x852082b6867380736372876286a082a072a032a063b8a8b782b6a2b572b5a0b5a87586738073b3a2a672a3726372607287b0b2a072a032a063b8b3a7b0a7a0b5b0a5ba75b075a075)) = box30328_10_gram325_run0 := by decide +kernel

private def box30328_10_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram325_run0.bind (run row30328Orientation.signs 4 0x852082b686738073))).map Grid.toRows)
private def box30328_10_gram325_run32 : Option (Grid 12) := box30328_10_gram325_run32Rows.map Grid.ofRows
private theorem box30328_10_gram325_run32_eq : (box30328_10_gram325_run0.bind (run row30328Orientation.signs 4 0x852082b686738073)) = box30328_10_gram325_run32 := by decide +kernel

private theorem box30328_10_gram325_run : box30328_10_gram323_right.bind (run row30328Orientation.signs 36 0x852082b6867380736372876286a082a072a032a063b8a8b782b6a2b572b5a0b5a87586738073b3a2a672a3726372607287b0b2a072a032a063b8b3a7b0a7a0b5b0a5ba75b075a075) = box30328_10_gram325_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x852082b6867380736372876286a082a072a032a063b8a8b782b6a2b572b5a0b5a87586738073b3a2a672a3726372607287b0b2a072a032a063b8b3a7b0a7a0b5b0a5ba75b075a075 box30328_10_gram325_run0_eq (box30328_10_gram325_run32_eq)

def box30328_10_gram325 : Tree 12 := .close 36 0x852082b6867380736372876286a082a072a032a063b8a8b782b6a2b572b5a0b5a87586738073b3a2a672a3726372607287b0b2a072a032a063b8b3a7b0a7a0b5b0a5ba75b075a075
private theorem box30328_10_gram325_checked : box30328_10_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram323_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram325_run (by decide +kernel)

def box30328_10_gram323 : Tree 12 := .split 18 0x86708073a37287b072a032a0a0b5b0a58073a372607272a032a0a0b5b0a5a37232707250 5 7 (-139057128377980) box30328_10_gram324 box30328_10_gram325
private theorem box30328_10_gram323_checked : box30328_10_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram322_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram323_run box30328_10_gram323_left_eq box30328_10_gram323_right_eq box30328_10_gram324_checked box30328_10_gram325_checked

private def box30328_10_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram322_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram326_run0 : Option (Grid 12) := box30328_10_gram326_run0Rows.map Grid.ofRows
private theorem box30328_10_gram326_run0_eq : (box30328_10_gram322_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram326_run0 := by decide +kernel

private theorem box30328_10_gram326_run : box30328_10_gram322_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram326_run0 :=
  box30328_10_gram326_run0_eq

def box30328_10_gram326 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram326_checked : box30328_10_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram322_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram326_run (by decide +kernel)

def box30328_10_gram322 : Tree 12 := .split 1 0xb075 0 7 (135756195730783) box30328_10_gram323 box30328_10_gram326
private theorem box30328_10_gram322_checked : box30328_10_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram316_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram322_run box30328_10_gram322_left_eq box30328_10_gram322_right_eq box30328_10_gram323_checked box30328_10_gram326_checked

def box30328_10_gram316 : Tree 12 := .split 1 0xba75 0 5 (182465252328023) box30328_10_gram317 box30328_10_gram322
private theorem box30328_10_gram316_checked : box30328_10_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram314_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram316_run box30328_10_gram316_left_eq box30328_10_gram316_right_eq box30328_10_gram317_checked box30328_10_gram322_checked

def box30328_10_gram314 : Tree 12 := .split 0 0x0 5 7 (-161311345794201) box30328_10_gram315 box30328_10_gram316
private theorem box30328_10_gram314_checked : box30328_10_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram313_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram314_run box30328_10_gram314_left_eq box30328_10_gram314_right_eq box30328_10_gram315_checked box30328_10_gram316_checked

private def box30328_10_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram313_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram327_run0 : Option (Grid 12) := box30328_10_gram327_run0Rows.map Grid.ofRows
private theorem box30328_10_gram327_run0_eq : (box30328_10_gram313_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram327_run0 := by decide +kernel

private theorem box30328_10_gram327_run : box30328_10_gram313_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram327_run0 :=
  box30328_10_gram327_run0_eq

def box30328_10_gram327 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram327_checked : box30328_10_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram313_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram327_run (by decide +kernel)

def box30328_10_gram313 : Tree 12 := .split 0 0x0 0 7 (159110724029403) box30328_10_gram314 box30328_10_gram327
theorem box30328_10_gram313_checked : box30328_10_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram265_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram313_run box30328_10_gram313_left_eq box30328_10_gram313_right_eq box30328_10_gram314_checked box30328_10_gram327_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
