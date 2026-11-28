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
private theorem box30328_11_gram329_run : box30328_11_gram281_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram281_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram281_right

private def box30328_11_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram281_right 0 0 0 7 (159384271114961) false).map Grid.toRows)
private def box30328_11_gram329_left : Option (Grid 12) := box30328_11_gram329_leftRows.map Grid.ofRows
private theorem box30328_11_gram329_left_eq : splitChild? row30328Orientation.signs box30328_11_gram281_right 0 0 0 7 (159384271114961) false = box30328_11_gram329_left := by decide +kernel

private def box30328_11_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram281_right 0 0 0 7 (159384271114961) true).map Grid.toRows)
private def box30328_11_gram329_right : Option (Grid 12) := box30328_11_gram329_rightRows.map Grid.ofRows
private theorem box30328_11_gram329_right_eq : splitChild? row30328Orientation.signs box30328_11_gram281_right 0 0 0 7 (159384271114961) true = box30328_11_gram329_right := by decide +kernel

private theorem box30328_11_gram330_run : box30328_11_gram329_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram329_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram329_left

private def box30328_11_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram329_left 0 0 5 7 (-161703659423389) false).map Grid.toRows)
private def box30328_11_gram330_left : Option (Grid 12) := box30328_11_gram330_leftRows.map Grid.ofRows
private theorem box30328_11_gram330_left_eq : splitChild? row30328Orientation.signs box30328_11_gram329_left 0 0 5 7 (-161703659423389) false = box30328_11_gram330_left := by decide +kernel

private def box30328_11_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram329_left 0 0 5 7 (-161703659423389) true).map Grid.toRows)
private def box30328_11_gram330_right : Option (Grid 12) := box30328_11_gram330_rightRows.map Grid.ofRows
private theorem box30328_11_gram330_right_eq : splitChild? row30328Orientation.signs box30328_11_gram329_left 0 0 5 7 (-161703659423389) true = box30328_11_gram330_right := by decide +kernel

private def box30328_11_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram330_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram331_run0 : Option (Grid 12) := box30328_11_gram331_run0Rows.map Grid.ofRows
private theorem box30328_11_gram331_run0_eq : (box30328_11_gram330_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram331_run0 := by decide +kernel

private theorem box30328_11_gram331_run : box30328_11_gram330_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram331_run0 :=
  box30328_11_gram331_run0_eq

def box30328_11_gram331 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram331_checked : box30328_11_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram330_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram331_run (by decide +kernel)

private def box30328_11_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram330_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_11_gram332_run0 : Option (Grid 12) := box30328_11_gram332_run0Rows.map Grid.ofRows
private theorem box30328_11_gram332_run0_eq : (box30328_11_gram330_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_11_gram332_run0 := by decide +kernel

private theorem box30328_11_gram332_run : box30328_11_gram330_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_11_gram332_run0 :=
  box30328_11_gram332_run0_eq

private def box30328_11_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram332_run0 0 0 0 5 (182694384847535) false).map Grid.toRows)
private def box30328_11_gram332_left : Option (Grid 12) := box30328_11_gram332_leftRows.map Grid.ofRows
private theorem box30328_11_gram332_left_eq : splitChild? row30328Orientation.signs box30328_11_gram332_run0 0 0 0 5 (182694384847535) false = box30328_11_gram332_left := by decide +kernel

private def box30328_11_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram332_run0 0 0 0 5 (182694384847535) true).map Grid.toRows)
private def box30328_11_gram332_right : Option (Grid 12) := box30328_11_gram332_rightRows.map Grid.ofRows
private theorem box30328_11_gram332_right_eq : splitChild? row30328Orientation.signs box30328_11_gram332_run0 0 0 0 5 (182694384847535) true = box30328_11_gram332_right := by decide +kernel

private def box30328_11_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram332_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_11_gram333_run0 : Option (Grid 12) := box30328_11_gram333_run0Rows.map Grid.ofRows
private theorem box30328_11_gram333_run0_eq : (box30328_11_gram332_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_11_gram333_run0 := by decide +kernel

private theorem box30328_11_gram333_run : box30328_11_gram332_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_11_gram333_run0 :=
  box30328_11_gram333_run0_eq

private def box30328_11_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram333_run0 0 0 0 7 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram333_left : Option (Grid 12) := box30328_11_gram333_leftRows.map Grid.ofRows
private theorem box30328_11_gram333_left_eq : splitChild? row30328Orientation.signs box30328_11_gram333_run0 0 0 0 7 (136074157382387) false = box30328_11_gram333_left := by decide +kernel

private def box30328_11_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram333_run0 0 0 0 7 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram333_right : Option (Grid 12) := box30328_11_gram333_rightRows.map Grid.ofRows
private theorem box30328_11_gram333_right_eq : splitChild? row30328Orientation.signs box30328_11_gram333_run0 0 0 0 7 (136074157382387) true = box30328_11_gram333_right := by decide +kernel

private def box30328_11_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram333_left.bind (run row30328Orientation.signs 3 0xb0a772a0a370))).map Grid.toRows)
private def box30328_11_gram334_run0 : Option (Grid 12) := box30328_11_gram334_run0Rows.map Grid.ofRows
private theorem box30328_11_gram334_run0_eq : (box30328_11_gram333_left.bind (run row30328Orientation.signs 3 0xb0a772a0a370)) = box30328_11_gram334_run0 := by decide +kernel

private theorem box30328_11_gram334_run : box30328_11_gram333_left.bind (run row30328Orientation.signs 3 0xb0a772a0a370) = box30328_11_gram334_run0 :=
  box30328_11_gram334_run0_eq

private def box30328_11_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram334_run0 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram334_left : Option (Grid 12) := box30328_11_gram334_leftRows.map Grid.ofRows
private theorem box30328_11_gram334_left_eq : splitChild? row30328Orientation.signs box30328_11_gram334_run0 0 0 5 7 (-139553239845029) false = box30328_11_gram334_left := by decide +kernel

private def box30328_11_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram334_run0 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram334_right : Option (Grid 12) := box30328_11_gram334_rightRows.map Grid.ofRows
private theorem box30328_11_gram334_right_eq : splitChild? row30328Orientation.signs box30328_11_gram334_run0 0 0 5 7 (-139553239845029) true = box30328_11_gram334_right := by decide +kernel

private def box30328_11_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram334_left.bind (run row30328Orientation.signs 32 0x706360526532652063b865878672873232a0873082b686738253a3726372805232a0531063b882b6a2b58253b3a2a37286a0b2a032a031707130a2b572b5a0b58073a853a672a37231726072b052a8b087b0b2a032a0825082307130531053b7a2b572b5a0b571a58073b3a2a3723172b05287b0a1b0b2a072a032a0a8b7a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_11_gram335_run0 : Option (Grid 12) := box30328_11_gram335_run0Rows.map Grid.ofRows
private theorem box30328_11_gram335_run0_eq : (box30328_11_gram334_left.bind (run row30328Orientation.signs 32 0x706360526532652063b865878672873232a0873082b686738253a3726372805232a0531063b882b6a2b58253b3a2a37286a0b2a032a031707130a2b572b5a0b58073a853a672a37231726072b052a8b087b0b2a032a0825082307130531053b7a2b572b5a0b571a58073b3a2a3723172b05287b0a1b0b2a072a032a0a8b7a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75b075)) = box30328_11_gram335_run0 := by decide +kernel

private def box30328_11_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram335_run0.bind (run row30328Orientation.signs 32 0x706360526532652063b865878672873232a0873082b686738253a3726372805232a0531063b882b6a2b58253b3a2a37286a0b2a032a031707130a2b572b5a0b58073a853a672a37231726072b052a8b087b0b2a032a08250823071305310))).map Grid.toRows)
private def box30328_11_gram335_run32 : Option (Grid 12) := box30328_11_gram335_run32Rows.map Grid.ofRows
private theorem box30328_11_gram335_run32_eq : (box30328_11_gram335_run0.bind (run row30328Orientation.signs 32 0x706360526532652063b865878672873232a0873082b686738253a3726372805232a0531063b882b6a2b58253b3a2a37286a0b2a032a031707130a2b572b5a0b58073a853a672a37231726072b052a8b087b0b2a032a08250823071305310)) = box30328_11_gram335_run32 := by decide +kernel

private def box30328_11_gram335_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram335_run32.bind (run row30328Orientation.signs 15 0x706360526532652063b865878672873232a0873082b686738253a3726372))).map Grid.toRows)
private def box30328_11_gram335_run64 : Option (Grid 12) := box30328_11_gram335_run64Rows.map Grid.ofRows
private theorem box30328_11_gram335_run64_eq : (box30328_11_gram335_run32.bind (run row30328Orientation.signs 15 0x706360526532652063b865878672873232a0873082b686738253a3726372)) = box30328_11_gram335_run64 := by decide +kernel

private theorem box30328_11_gram335_run : box30328_11_gram334_left.bind (run row30328Orientation.signs 79 0x706360526532652063b865878672873232a0873082b686738253a3726372805232a0531063b882b6a2b58253b3a2a37286a0b2a032a031707130a2b572b5a0b58073a853a672a37231726072b052a8b087b0b2a032a0825082307130531053b7a2b572b5a0b571a58073b3a2a3723172b05287b0a1b0b2a072a032a0a8b7a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75b075) = box30328_11_gram335_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x706360526532652063b865878672873232a0873082b686738253a3726372805232a0531063b882b6a2b58253b3a2a37286a0b2a032a031707130a2b572b5a0b58073a853a672a37231726072b052a8b087b0b2a032a0825082307130531053b7a2b572b5a0b571a58073b3a2a3723172b05287b0a1b0b2a072a032a0a8b7a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75b075 box30328_11_gram335_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x706360526532652063b865878672873232a0873082b686738253a3726372805232a0531063b882b6a2b58253b3a2a37286a0b2a032a031707130a2b572b5a0b58073a853a672a37231726072b052a8b087b0b2a032a08250823071305310 box30328_11_gram335_run32_eq (box30328_11_gram335_run64_eq))

def box30328_11_gram335 : Tree 12 := .close 79 0x706360526532652063b865878672873232a0873082b686738253a3726372805232a0531063b882b6a2b58253b3a2a37286a0b2a032a031707130a2b572b5a0b58073a853a672a37231726072b052a8b087b0b2a032a0825082307130531053b7a2b572b5a0b571a58073b3a2a3723172b05287b0a1b0b2a072a032a0a8b7a0b571a58073a372b05287b0a1b0b2a072a032a0a370b0a7a0b5b0a5ba75b075
private theorem box30328_11_gram335_checked : box30328_11_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram334_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram335_run (by decide +kernel)

private def box30328_11_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram334_right.bind (run row30328Orientation.signs 32 0x76535382653263b882b6865382536532652063b88673607332a063b8a2b58673b31063b8b1a5b0a5a1758673a372637232a082307130b310531063b8a0b5b1a5a1758673a37263726072b052b2a072a032a03170713063b853a7a2b5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5a372b052a1b0b2a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b2a7b0a787b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_11_gram336_run0 : Option (Grid 12) := box30328_11_gram336_run0Rows.map Grid.ofRows
private theorem box30328_11_gram336_run0_eq : (box30328_11_gram334_right.bind (run row30328Orientation.signs 32 0x76535382653263b882b6865382536532652063b88673607332a063b8a2b58673b31063b8b1a5b0a5a1758673a372637232a082307130b310531063b8a0b5b1a5a1758673a37263726072b052b2a072a032a03170713063b853a7a2b5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5a372b052a1b0b2a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b2a7b0a787b5a0b5b0a5ba75)) = box30328_11_gram336_run0 := by decide +kernel

private def box30328_11_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram336_run0.bind (run row30328Orientation.signs 32 0x76535382653263b882b6865382536532652063b88673607332a063b8a2b58673b31063b8b1a5b0a5a1758673a372637232a082307130b310531063b8a0b5b1a5a1758673a37263726072b052b2a072a032a03170713063b853a7a2b5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052))).map Grid.toRows)
private def box30328_11_gram336_run32 : Option (Grid 12) := box30328_11_gram336_run32Rows.map Grid.ofRows
private theorem box30328_11_gram336_run32_eq : (box30328_11_gram336_run0.bind (run row30328Orientation.signs 32 0x76535382653263b882b6865382536532652063b88673607332a063b8a2b58673b31063b8b1a5b0a5a1758673a372637232a082307130b310531063b8a0b5b1a5a1758673a37263726072b052b2a072a032a03170713063b853a7a2b5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052)) = box30328_11_gram336_run32 := by decide +kernel

private def box30328_11_gram336_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram336_run32.bind (run row30328Orientation.signs 32 0x76535382653263b882b6865382536532652063b88673607332a063b8a2b58673b31063b8b1a5b0a5a1758673a372637232a082307130b310531063b8a0b5b1a5a1758673a37263726072b052b2a072a032a03170713063b8))).map Grid.toRows)
private def box30328_11_gram336_run64 : Option (Grid 12) := box30328_11_gram336_run64Rows.map Grid.ofRows
private theorem box30328_11_gram336_run64_eq : (box30328_11_gram336_run32.bind (run row30328Orientation.signs 32 0x76535382653263b882b6865382536532652063b88673607332a063b8a2b58673b31063b8b1a5b0a5a1758673a372637232a082307130b310531063b8a0b5b1a5a1758673a37263726072b052b2a072a032a03170713063b8)) = box30328_11_gram336_run64 := by decide +kernel

private def box30328_11_gram336_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram336_run64.bind (run row30328Orientation.signs 12 0x76535382653263b882b6865382536532652063b886736073))).map Grid.toRows)
private def box30328_11_gram336_run96 : Option (Grid 12) := box30328_11_gram336_run96Rows.map Grid.ofRows
private theorem box30328_11_gram336_run96_eq : (box30328_11_gram336_run64.bind (run row30328Orientation.signs 12 0x76535382653263b882b6865382536532652063b886736073)) = box30328_11_gram336_run96 := by decide +kernel

private theorem box30328_11_gram336_run : box30328_11_gram334_right.bind (run row30328Orientation.signs 108 0x76535382653263b882b6865382536532652063b88673607332a063b8a2b58673b31063b8b1a5b0a5a1758673a372637232a082307130b310531063b8a0b5b1a5a1758673a37263726072b052b2a072a032a03170713063b853a7a2b5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5a372b052a1b0b2a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b2a7b0a787b5a0b5b0a5ba75) = box30328_11_gram336_run96 :=
  run_from_eq row30328Orientation.signs 32 76 0x76535382653263b882b6865382536532652063b88673607332a063b8a2b58673b31063b8b1a5b0a5a1758673a372637232a082307130b310531063b8a0b5b1a5a1758673a37263726072b052b2a072a032a03170713063b853a7a2b5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5a372b052a1b0b2a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b2a7b0a787b5a0b5b0a5ba75 box30328_11_gram336_run0_eq (run_from_eq row30328Orientation.signs 32 44 0x76535382653263b882b6865382536532652063b88673607332a063b8a2b58673b31063b8b1a5b0a5a1758673a372637232a082307130b310531063b8a0b5b1a5a1758673a37263726072b052b2a072a032a03170713063b853a7a2b5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052 box30328_11_gram336_run32_eq (run_from_eq row30328Orientation.signs 32 12 0x76535382653263b882b6865382536532652063b88673607332a063b8a2b58673b31063b8b1a5b0a5a1758673a372637232a082307130b310531063b8a0b5b1a5a1758673a37263726072b052b2a072a032a03170713063b8 box30328_11_gram336_run64_eq (box30328_11_gram336_run96_eq)))

def box30328_11_gram336 : Tree 12 := .close 108 0x76535382653263b882b6865382536532652063b88673607332a063b8a2b58673b31063b8b1a5b0a5a1758673a372637232a082307130b310531063b8a0b5b1a5a1758673a37263726072b052b2a072a032a03170713063b853a7a2b5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a3723172b052a1b0b2a072a032a071303120a2b5a0b571a5a372b052a1b0b2a032a0a0b5b0a586758073a372b052b2a072a032a065b765a7b3a7b2a7b0a787b5a0b5b0a5ba75
private theorem box30328_11_gram336_checked : box30328_11_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram334_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram336_run (by decide +kernel)

def box30328_11_gram334 : Tree 12 := .split 3 0xb0a772a0a370 5 7 (-139553239845029) box30328_11_gram335 box30328_11_gram336
private theorem box30328_11_gram334_checked : box30328_11_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram333_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram334_run box30328_11_gram334_left_eq box30328_11_gram334_right_eq box30328_11_gram335_checked box30328_11_gram336_checked

private def box30328_11_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram333_right.bind (run row30328Orientation.signs 32 0x65206587876560736052873232a08730652063b882b6b37660736572a3728052b271a05186a072a032a06370a850a830713063b882b6b37671a58073a372a172317280526052a05187b086a065a072a032a06370713063b882b6b376a0b571a5b0a5a87380738253a6726572a372a1723172605287b086a065a053a0b2a072a032a06370a8508250823071305310b076a0b571a5a873807331a2a672a3726372a1726052b27187b065a032a07130b0a5807331a26572a372a1727152605287b065a072a032a0a1207120b0a7a0b5b0a5b075a07380736572a3726072327072507230))).map Grid.toRows)
private def box30328_11_gram337_run0 : Option (Grid 12) := box30328_11_gram337_run0Rows.map Grid.ofRows
private theorem box30328_11_gram337_run0_eq : (box30328_11_gram333_right.bind (run row30328Orientation.signs 32 0x65206587876560736052873232a08730652063b882b6b37660736572a3728052b271a05186a072a032a06370a850a830713063b882b6b37671a58073a372a172317280526052a05187b086a065a072a032a06370713063b882b6b376a0b571a5b0a5a87380738253a6726572a372a1723172605287b086a065a053a0b2a072a032a06370a8508250823071305310b076a0b571a5a873807331a2a672a3726372a1726052b27187b065a032a07130b0a5807331a26572a372a1727152605287b065a072a032a0a1207120b0a7a0b5b0a5b075a07380736572a3726072327072507230)) = box30328_11_gram337_run0 := by decide +kernel

private def box30328_11_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram337_run0.bind (run row30328Orientation.signs 32 0x65206587876560736052873232a08730652063b882b6b37660736572a3728052b271a05186a072a032a06370a850a830713063b882b6b37671a58073a372a172317280526052a05187b086a065a072a032a06370713063b882b6b376a0b571a5b0a5a87380738253a6726572a372a1723172605287b086a065a053a0b2a072a032a06370a8508250823071305310b076a0b571a5a873807331a2a672a3726372a172))).map Grid.toRows)
private def box30328_11_gram337_run32 : Option (Grid 12) := box30328_11_gram337_run32Rows.map Grid.ofRows
private theorem box30328_11_gram337_run32_eq : (box30328_11_gram337_run0.bind (run row30328Orientation.signs 32 0x65206587876560736052873232a08730652063b882b6b37660736572a3728052b271a05186a072a032a06370a850a830713063b882b6b37671a58073a372a172317280526052a05187b086a065a072a032a06370713063b882b6b376a0b571a5b0a5a87380738253a6726572a372a1723172605287b086a065a053a0b2a072a032a06370a8508250823071305310b076a0b571a5a873807331a2a672a3726372a172)) = box30328_11_gram337_run32 := by decide +kernel

private def box30328_11_gram337_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram337_run32.bind (run row30328Orientation.signs 32 0x65206587876560736052873232a08730652063b882b6b37660736572a3728052b271a05186a072a032a06370a850a830713063b882b6b37671a58073a372a172317280526052a05187b086a065a072a032a06370713063b882b6b376a0b571a5b0a5))).map Grid.toRows)
private def box30328_11_gram337_run64 : Option (Grid 12) := box30328_11_gram337_run64Rows.map Grid.ofRows
private theorem box30328_11_gram337_run64_eq : (box30328_11_gram337_run32.bind (run row30328Orientation.signs 32 0x65206587876560736052873232a08730652063b882b6b37660736572a3728052b271a05186a072a032a06370a850a830713063b882b6b37671a58073a372a172317280526052a05187b086a065a072a032a06370713063b882b6b376a0b571a5b0a5)) = box30328_11_gram337_run64 := by decide +kernel

private def box30328_11_gram337_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram337_run64.bind (run row30328Orientation.signs 17 0x65206587876560736052873232a08730652063b882b6b37660736572a3728052b271))).map Grid.toRows)
private def box30328_11_gram337_run96 : Option (Grid 12) := box30328_11_gram337_run96Rows.map Grid.ofRows
private theorem box30328_11_gram337_run96_eq : (box30328_11_gram337_run64.bind (run row30328Orientation.signs 17 0x65206587876560736052873232a08730652063b882b6b37660736572a3728052b271)) = box30328_11_gram337_run96 := by decide +kernel

private theorem box30328_11_gram337_run : box30328_11_gram333_right.bind (run row30328Orientation.signs 113 0x65206587876560736052873232a08730652063b882b6b37660736572a3728052b271a05186a072a032a06370a850a830713063b882b6b37671a58073a372a172317280526052a05187b086a065a072a032a06370713063b882b6b376a0b571a5b0a5a87380738253a6726572a372a1723172605287b086a065a053a0b2a072a032a06370a8508250823071305310b076a0b571a5a873807331a2a672a3726372a1726052b27187b065a032a07130b0a5807331a26572a372a1727152605287b065a072a032a0a1207120b0a7a0b5b0a5b075a07380736572a3726072327072507230) = box30328_11_gram337_run96 :=
  run_from_eq row30328Orientation.signs 32 81 0x65206587876560736052873232a08730652063b882b6b37660736572a3728052b271a05186a072a032a06370a850a830713063b882b6b37671a58073a372a172317280526052a05187b086a065a072a032a06370713063b882b6b376a0b571a5b0a5a87380738253a6726572a372a1723172605287b086a065a053a0b2a072a032a06370a8508250823071305310b076a0b571a5a873807331a2a672a3726372a1726052b27187b065a032a07130b0a5807331a26572a372a1727152605287b065a072a032a0a1207120b0a7a0b5b0a5b075a07380736572a3726072327072507230 box30328_11_gram337_run0_eq (run_from_eq row30328Orientation.signs 32 49 0x65206587876560736052873232a08730652063b882b6b37660736572a3728052b271a05186a072a032a06370a850a830713063b882b6b37671a58073a372a172317280526052a05187b086a065a072a032a06370713063b882b6b376a0b571a5b0a5a87380738253a6726572a372a1723172605287b086a065a053a0b2a072a032a06370a8508250823071305310b076a0b571a5a873807331a2a672a3726372a172 box30328_11_gram337_run32_eq (run_from_eq row30328Orientation.signs 32 17 0x65206587876560736052873232a08730652063b882b6b37660736572a3728052b271a05186a072a032a06370a850a830713063b882b6b37671a58073a372a172317280526052a05187b086a065a072a032a06370713063b882b6b376a0b571a5b0a5 box30328_11_gram337_run64_eq (box30328_11_gram337_run96_eq)))

def box30328_11_gram337 : Tree 12 := .close 113 0x65206587876560736052873232a08730652063b882b6b37660736572a3728052b271a05186a072a032a06370a850a830713063b882b6b37671a58073a372a172317280526052a05187b086a065a072a032a06370713063b882b6b376a0b571a5b0a5a87380738253a6726572a372a1723172605287b086a065a053a0b2a072a032a06370a8508250823071305310b076a0b571a5a873807331a2a672a3726372a1726052b27187b065a032a07130b0a5807331a26572a372a1727152605287b065a072a032a0a1207120b0a7a0b5b0a5b075a07380736572a3726072327072507230
private theorem box30328_11_gram337_checked : box30328_11_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram333_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram337_run (by decide +kernel)

def box30328_11_gram333 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (136074157382387) box30328_11_gram334 box30328_11_gram337
private theorem box30328_11_gram333_checked : box30328_11_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram332_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram333_run box30328_11_gram333_left_eq box30328_11_gram333_right_eq box30328_11_gram334_checked box30328_11_gram337_checked

private def box30328_11_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram332_right.bind (run row30328Orientation.signs 7 0xa0b5b0a5a0b5b0a5b075a0522150))).map Grid.toRows)
private def box30328_11_gram338_run0 : Option (Grid 12) := box30328_11_gram338_run0Rows.map Grid.ofRows
private theorem box30328_11_gram338_run0_eq : (box30328_11_gram332_right.bind (run row30328Orientation.signs 7 0xa0b5b0a5a0b5b0a5b075a0522150)) = box30328_11_gram338_run0 := by decide +kernel

private theorem box30328_11_gram338_run : box30328_11_gram332_right.bind (run row30328Orientation.signs 7 0xa0b5b0a5a0b5b0a5b075a0522150) = box30328_11_gram338_run0 :=
  box30328_11_gram338_run0_eq

private def box30328_11_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram338_run0 0 0 0 7 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram338_left : Option (Grid 12) := box30328_11_gram338_leftRows.map Grid.ofRows
private theorem box30328_11_gram338_left_eq : splitChild? row30328Orientation.signs box30328_11_gram338_run0 0 0 0 7 (136074157382387) false = box30328_11_gram338_left := by decide +kernel

private def box30328_11_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram338_run0 0 0 0 7 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram338_right : Option (Grid 12) := box30328_11_gram338_rightRows.map Grid.ofRows
private theorem box30328_11_gram338_right_eq : splitChild? row30328Orientation.signs box30328_11_gram338_run0 0 0 0 7 (136074157382387) true = box30328_11_gram338_right := by decide +kernel

private def box30328_11_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram338_left.bind (run row30328Orientation.signs 32 0xb3766372a17232a07130312063b8b37671a5a372a17232a063b8b37671a5a3726372a17232a071303120a37232a0867063b8b3768073a372637287b032a086708073a37287b08073607287b072a032a0a370))).map Grid.toRows)
private def box30328_11_gram339_run0 : Option (Grid 12) := box30328_11_gram339_run0Rows.map Grid.ofRows
private theorem box30328_11_gram339_run0_eq : (box30328_11_gram338_left.bind (run row30328Orientation.signs 32 0xb3766372a17232a07130312063b8b37671a5a372a17232a063b8b37671a5a3726372a17232a071303120a37232a0867063b8b3768073a372637287b032a086708073a37287b08073607287b072a032a0a370)) = box30328_11_gram339_run0 := by decide +kernel

private def box30328_11_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram339_run0.bind (run row30328Orientation.signs 9 0xb3766372a17232a07130312063b8b37671a5))).map Grid.toRows)
private def box30328_11_gram339_run32 : Option (Grid 12) := box30328_11_gram339_run32Rows.map Grid.ofRows
private theorem box30328_11_gram339_run32_eq : (box30328_11_gram339_run0.bind (run row30328Orientation.signs 9 0xb3766372a17232a07130312063b8b37671a5)) = box30328_11_gram339_run32 := by decide +kernel

private theorem box30328_11_gram339_run : box30328_11_gram338_left.bind (run row30328Orientation.signs 41 0xb3766372a17232a07130312063b8b37671a5a372a17232a063b8b37671a5a3726372a17232a071303120a37232a0867063b8b3768073a372637287b032a086708073a37287b08073607287b072a032a0a370) = box30328_11_gram339_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0xb3766372a17232a07130312063b8b37671a5a372a17232a063b8b37671a5a3726372a17232a071303120a37232a0867063b8b3768073a372637287b032a086708073a37287b08073607287b072a032a0a370 box30328_11_gram339_run0_eq (box30328_11_gram339_run32_eq)

private def box30328_11_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram339_run32 0 0 5 7 (-139553239845029) false).map Grid.toRows)
private def box30328_11_gram339_left : Option (Grid 12) := box30328_11_gram339_leftRows.map Grid.ofRows
private theorem box30328_11_gram339_left_eq : splitChild? row30328Orientation.signs box30328_11_gram339_run32 0 0 5 7 (-139553239845029) false = box30328_11_gram339_left := by decide +kernel

private def box30328_11_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram339_run32 0 0 5 7 (-139553239845029) true).map Grid.toRows)
private def box30328_11_gram339_right : Option (Grid 12) := box30328_11_gram339_rightRows.map Grid.ofRows
private theorem box30328_11_gram339_right_eq : splitChild? row30328Orientation.signs box30328_11_gram339_run32 0 0 5 7 (-139553239845029) true = box30328_11_gram339_right := by decide +kernel

private def box30328_11_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram339_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram340_run0 : Option (Grid 12) := box30328_11_gram340_run0Rows.map Grid.ofRows
private theorem box30328_11_gram340_run0_eq : (box30328_11_gram339_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram340_run0 := by decide +kernel

private theorem box30328_11_gram340_run : box30328_11_gram339_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram340_run0 :=
  box30328_11_gram340_run0_eq

def box30328_11_gram340 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram340_checked : box30328_11_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram339_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram340_run (by decide +kernel)

private def box30328_11_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram339_right.bind (run row30328Orientation.signs 32 0x60b886738073876280526052653282a072a032a06520531063b882b6a2b572b5a0b5b0a5a87586738073b3a2a37263723172607287b0b2a072a032a063b8a8b765b7b3a7b0a7a0b571a5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_11_gram341_run0 : Option (Grid 12) := box30328_11_gram341_run0Rows.map Grid.ofRows
private theorem box30328_11_gram341_run0_eq : (box30328_11_gram339_right.bind (run row30328Orientation.signs 32 0x60b886738073876280526052653282a072a032a06520531063b882b6a2b572b5a0b5b0a5a87586738073b3a2a37263723172607287b0b2a072a032a063b8a8b765b7b3a7b0a7a0b571a5b0a5ba75b075a075)) = box30328_11_gram341_run0 := by decide +kernel

private def box30328_11_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram341_run0.bind (run row30328Orientation.signs 9 0x60b886738073876280526052653282a072a0))).map Grid.toRows)
private def box30328_11_gram341_run32 : Option (Grid 12) := box30328_11_gram341_run32Rows.map Grid.ofRows
private theorem box30328_11_gram341_run32_eq : (box30328_11_gram341_run0.bind (run row30328Orientation.signs 9 0x60b886738073876280526052653282a072a0)) = box30328_11_gram341_run32 := by decide +kernel

private theorem box30328_11_gram341_run : box30328_11_gram339_right.bind (run row30328Orientation.signs 41 0x60b886738073876280526052653282a072a032a06520531063b882b6a2b572b5a0b5b0a5a87586738073b3a2a37263723172607287b0b2a072a032a063b8a8b765b7b3a7b0a7a0b571a5b0a5ba75b075a075) = box30328_11_gram341_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x60b886738073876280526052653282a072a032a06520531063b882b6a2b572b5a0b5b0a5a87586738073b3a2a37263723172607287b0b2a072a032a063b8a8b765b7b3a7b0a7a0b571a5b0a5ba75b075a075 box30328_11_gram341_run0_eq (box30328_11_gram341_run32_eq)

def box30328_11_gram341 : Tree 12 := .close 41 0x60b886738073876280526052653282a072a032a06520531063b882b6a2b572b5a0b5b0a5a87586738073b3a2a37263723172607287b0b2a072a032a063b8a8b765b7b3a7b0a7a0b571a5b0a5ba75b075a075
private theorem box30328_11_gram341_checked : box30328_11_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram339_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram341_run (by decide +kernel)

def box30328_11_gram339 : Tree 12 := .split 41 0xb3766372a17232a07130312063b8b37671a5a372a17232a063b8b37671a5a3726372a17232a071303120a37232a0867063b8b3768073a372637287b032a086708073a37287b08073607287b072a032a0a370 5 7 (-139553239845029) box30328_11_gram340 box30328_11_gram341
private theorem box30328_11_gram339_checked : box30328_11_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram338_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram339_run box30328_11_gram339_left_eq box30328_11_gram339_right_eq box30328_11_gram340_checked box30328_11_gram341_checked

private def box30328_11_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram338_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram342_run0 : Option (Grid 12) := box30328_11_gram342_run0Rows.map Grid.ofRows
private theorem box30328_11_gram342_run0_eq : (box30328_11_gram338_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram342_run0 := by decide +kernel

private theorem box30328_11_gram342_run : box30328_11_gram338_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram342_run0 :=
  box30328_11_gram342_run0_eq

def box30328_11_gram342 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram342_checked : box30328_11_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram338_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram342_run (by decide +kernel)

def box30328_11_gram338 : Tree 12 := .split 7 0xa0b5b0a5a0b5b0a5b075a0522150 0 7 (136074157382387) box30328_11_gram339 box30328_11_gram342
private theorem box30328_11_gram338_checked : box30328_11_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram332_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram338_run box30328_11_gram338_left_eq box30328_11_gram338_right_eq box30328_11_gram339_checked box30328_11_gram342_checked

def box30328_11_gram332 : Tree 12 := .split 1 0xba75 0 5 (182694384847535) box30328_11_gram333 box30328_11_gram338
private theorem box30328_11_gram332_checked : box30328_11_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram330_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram332_run box30328_11_gram332_left_eq box30328_11_gram332_right_eq box30328_11_gram333_checked box30328_11_gram338_checked

def box30328_11_gram330 : Tree 12 := .split 0 0x0 5 7 (-161703659423389) box30328_11_gram331 box30328_11_gram332
private theorem box30328_11_gram330_checked : box30328_11_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram329_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram330_run box30328_11_gram330_left_eq box30328_11_gram330_right_eq box30328_11_gram331_checked box30328_11_gram332_checked

private def box30328_11_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram329_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram343_run0 : Option (Grid 12) := box30328_11_gram343_run0Rows.map Grid.ofRows
private theorem box30328_11_gram343_run0_eq : (box30328_11_gram329_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram343_run0 := by decide +kernel

private theorem box30328_11_gram343_run : box30328_11_gram329_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram343_run0 :=
  box30328_11_gram343_run0_eq

def box30328_11_gram343 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram343_checked : box30328_11_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram329_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram343_run (by decide +kernel)

def box30328_11_gram329 : Tree 12 := .split 0 0x0 0 7 (159384271114961) box30328_11_gram330 box30328_11_gram343
theorem box30328_11_gram329_checked : box30328_11_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram281_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram329_run box30328_11_gram329_left_eq box30328_11_gram329_right_eq box30328_11_gram330_checked box30328_11_gram343_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
