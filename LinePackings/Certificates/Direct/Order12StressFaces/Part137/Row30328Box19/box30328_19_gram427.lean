module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_19_gram427_run : box30328_19_gram409_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram409_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram409_right

private def box30328_19_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram409_right 0 0 0 7 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram427_left : Option (Grid 12) := box30328_19_gram427_leftRows.map Grid.ofRows
private theorem box30328_19_gram427_left_eq : splitChild? row30328Orientation.signs box30328_19_gram409_right 0 0 0 7 (138624396537688) false = box30328_19_gram427_left := by decide +kernel

private def box30328_19_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram409_right 0 0 0 7 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram427_right : Option (Grid 12) := box30328_19_gram427_rightRows.map Grid.ofRows
private theorem box30328_19_gram427_right_eq : splitChild? row30328Orientation.signs box30328_19_gram409_right 0 0 0 7 (138624396537688) true = box30328_19_gram427_right := by decide +kernel

private def box30328_19_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram427_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_19_gram428_run0 : Option (Grid 12) := box30328_19_gram428_run0Rows.map Grid.ofRows
private theorem box30328_19_gram428_run0_eq : (box30328_19_gram427_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_19_gram428_run0 := by decide +kernel

private theorem box30328_19_gram428_run : box30328_19_gram427_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_19_gram428_run0 :=
  box30328_19_gram428_run0_eq

private def box30328_19_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram428_run0 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram428_left : Option (Grid 12) := box30328_19_gram428_leftRows.map Grid.ofRows
private theorem box30328_19_gram428_left_eq : splitChild? row30328Orientation.signs box30328_19_gram428_run0 0 0 5 7 (-143714477694947) false = box30328_19_gram428_left := by decide +kernel

private def box30328_19_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram428_run0 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram428_right : Option (Grid 12) := box30328_19_gram428_rightRows.map Grid.ofRows
private theorem box30328_19_gram428_right_eq : splitChild? row30328Orientation.signs box30328_19_gram428_run0 0 0 5 7 (-143714477694947) true = box30328_19_gram428_right := by decide +kernel

private def box30328_19_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram428_left.bind (run row30328Orientation.signs 23 0xa372b052b2a072a032a0a0b5a372b052b2a032a0a0b5a372b052b2a072a0a0b5b052b2a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_19_gram429_run0 : Option (Grid 12) := box30328_19_gram429_run0Rows.map Grid.ofRows
private theorem box30328_19_gram429_run0_eq : (box30328_19_gram428_left.bind (run row30328Orientation.signs 23 0xa372b052b2a072a032a0a0b5a372b052b2a032a0a0b5a372b052b2a072a0a0b5b052b2a0a0b5b052b2a5b0a5ba75)) = box30328_19_gram429_run0 := by decide +kernel

private theorem box30328_19_gram429_run : box30328_19_gram428_left.bind (run row30328Orientation.signs 23 0xa372b052b2a072a032a0a0b5a372b052b2a032a0a0b5a372b052b2a072a0a0b5b052b2a0a0b5b052b2a5b0a5ba75) = box30328_19_gram429_run0 :=
  box30328_19_gram429_run0_eq

private def box30328_19_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram429_run0 0 0 0 5 (150100704149380) false).map Grid.toRows)
private def box30328_19_gram429_left : Option (Grid 12) := box30328_19_gram429_leftRows.map Grid.ofRows
private theorem box30328_19_gram429_left_eq : splitChild? row30328Orientation.signs box30328_19_gram429_run0 0 0 0 5 (150100704149380) false = box30328_19_gram429_left := by decide +kernel

private def box30328_19_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram429_run0 0 0 0 5 (150100704149380) true).map Grid.toRows)
private def box30328_19_gram429_right : Option (Grid 12) := box30328_19_gram429_rightRows.map Grid.ofRows
private theorem box30328_19_gram429_right_eq : splitChild? row30328Orientation.signs box30328_19_gram429_run0 0 0 0 5 (150100704149380) true = box30328_19_gram429_right := by decide +kernel

private def box30328_19_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram429_left.bind (run row30328Orientation.signs 32 0x63b8825380528250823082b680738753805286a032a053b782b6b073a85386a0b3a0a3b753b7a853a8b080738753b3a082305310a8b7a3b753b7b07387533172b3a032a05310a3b753b73172b3a07130a3b76052b3a0a3b7b073a67265723172b3a072a032a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5a372b052a051a1b0b2a072a032a03120a0b5b0522150))).map Grid.toRows)
private def box30328_19_gram430_run0 : Option (Grid 12) := box30328_19_gram430_run0Rows.map Grid.ofRows
private theorem box30328_19_gram430_run0_eq : (box30328_19_gram429_left.bind (run row30328Orientation.signs 32 0x63b8825380528250823082b680738753805286a032a053b782b6b073a85386a0b3a0a3b753b7a853a8b080738753b3a082305310a8b7a3b753b7b07387533172b3a032a05310a3b753b73172b3a07130a3b76052b3a0a3b7b073a67265723172b3a072a032a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5a372b052a051a1b0b2a072a032a03120a0b5b0522150)) = box30328_19_gram430_run0 := by decide +kernel

private def box30328_19_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram430_run0.bind (run row30328Orientation.signs 32 0x63b8825380528250823082b680738753805286a032a053b782b6b073a85386a0b3a0a3b753b7a853a8b080738753b3a082305310a8b7a3b753b7b07387533172b3a032a05310a3b753b73172b3a07130))).map Grid.toRows)
private def box30328_19_gram430_run32 : Option (Grid 12) := box30328_19_gram430_run32Rows.map Grid.ofRows
private theorem box30328_19_gram430_run32_eq : (box30328_19_gram430_run0.bind (run row30328Orientation.signs 32 0x63b8825380528250823082b680738753805286a032a053b782b6b073a85386a0b3a0a3b753b7a853a8b080738753b3a082305310a8b7a3b753b7b07387533172b3a032a05310a3b753b73172b3a07130)) = box30328_19_gram430_run32 := by decide +kernel

private def box30328_19_gram430_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram430_run32.bind (run row30328Orientation.signs 8 0x63b8825380528250823082b680738753))).map Grid.toRows)
private def box30328_19_gram430_run64 : Option (Grid 12) := box30328_19_gram430_run64Rows.map Grid.ofRows
private theorem box30328_19_gram430_run64_eq : (box30328_19_gram430_run32.bind (run row30328Orientation.signs 8 0x63b8825380528250823082b680738753)) = box30328_19_gram430_run64 := by decide +kernel

private theorem box30328_19_gram430_run : box30328_19_gram429_left.bind (run row30328Orientation.signs 72 0x63b8825380528250823082b680738753805286a032a053b782b6b073a85386a0b3a0a3b753b7a853a8b080738753b3a082305310a8b7a3b753b7b07387533172b3a032a05310a3b753b73172b3a07130a3b76052b3a0a3b7b073a67265723172b3a072a032a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5a372b052a051a1b0b2a072a032a03120a0b5b0522150) = box30328_19_gram430_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x63b8825380528250823082b680738753805286a032a053b782b6b073a85386a0b3a0a3b753b7a853a8b080738753b3a082305310a8b7a3b753b7b07387533172b3a032a05310a3b753b73172b3a07130a3b76052b3a0a3b7b073a67265723172b3a072a032a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5a372b052a051a1b0b2a072a032a03120a0b5b0522150 box30328_19_gram430_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x63b8825380528250823082b680738753805286a032a053b782b6b073a85386a0b3a0a3b753b7a853a8b080738753b3a082305310a8b7a3b753b7b07387533172b3a032a05310a3b753b73172b3a07130 box30328_19_gram430_run32_eq (box30328_19_gram430_run64_eq))

private def box30328_19_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram430_run64 0 0 0 7 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram430_left : Option (Grid 12) := box30328_19_gram430_leftRows.map Grid.ofRows
private theorem box30328_19_gram430_left_eq : splitChild? row30328Orientation.signs box30328_19_gram430_run64 0 0 0 7 (127148088925996) false = box30328_19_gram430_left := by decide +kernel

private def box30328_19_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram430_run64 0 0 0 7 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram430_right : Option (Grid 12) := box30328_19_gram430_rightRows.map Grid.ofRows
private theorem box30328_19_gram430_right_eq : splitChild? row30328Orientation.signs box30328_19_gram430_run64 0 0 0 7 (127148088925996) true = box30328_19_gram430_right := by decide +kernel

private def box30328_19_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram430_left.bind (run row30328Orientation.signs 15 0x652065878765607360728732653232a0637063b882b68672a37272a08730))).map Grid.toRows)
private def box30328_19_gram431_run0 : Option (Grid 12) := box30328_19_gram431_run0Rows.map Grid.ofRows
private theorem box30328_19_gram431_run0_eq : (box30328_19_gram430_left.bind (run row30328Orientation.signs 15 0x652065878765607360728732653232a0637063b882b68672a37272a08730)) = box30328_19_gram431_run0 := by decide +kernel

private theorem box30328_19_gram431_run : box30328_19_gram430_left.bind (run row30328Orientation.signs 15 0x652065878765607360728732653232a0637063b882b68672a37272a08730) = box30328_19_gram431_run0 :=
  box30328_19_gram431_run0_eq

def box30328_19_gram431 : Tree 12 := .close 15 0x652065878765607360728732653232a0637063b882b68672a37272a08730
private theorem box30328_19_gram431_checked : box30328_19_gram431.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram430_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram431_run (by decide +kernel)

private def box30328_19_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram430_right.bind (run row30328Orientation.signs 29 0x852080b68276876580736073b052605287b086b086a0b2a072a08730652063b8b2a7b0a5a8758673a07380736073657287b06370725087307230))).map Grid.toRows)
private def box30328_19_gram432_run0 : Option (Grid 12) := box30328_19_gram432_run0Rows.map Grid.ofRows
private theorem box30328_19_gram432_run0_eq : (box30328_19_gram430_right.bind (run row30328Orientation.signs 29 0x852080b68276876580736073b052605287b086b086a0b2a072a08730652063b8b2a7b0a5a8758673a07380736073657287b06370725087307230)) = box30328_19_gram432_run0 := by decide +kernel

private theorem box30328_19_gram432_run : box30328_19_gram430_right.bind (run row30328Orientation.signs 29 0x852080b68276876580736073b052605287b086b086a0b2a072a08730652063b8b2a7b0a5a8758673a07380736073657287b06370725087307230) = box30328_19_gram432_run0 :=
  box30328_19_gram432_run0_eq

def box30328_19_gram432 : Tree 12 := .close 29 0x852080b68276876580736073b052605287b086b086a0b2a072a08730652063b8b2a7b0a5a8758673a07380736073657287b06370725087307230
private theorem box30328_19_gram432_checked : box30328_19_gram432.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram430_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram432_run (by decide +kernel)

def box30328_19_gram430 : Tree 12 := .split 72 0x63b8825380528250823082b680738753805286a032a053b782b6b073a85386a0b3a0a3b753b7a853a8b080738753b3a082305310a8b7a3b753b7b07387533172b3a032a05310a3b753b73172b3a07130a3b76052b3a0a3b7b073a67265723172b3a072a032a0a3b7a0b571a5b073b052a051a1b0b3a0b2a0a0b5a372b052a051a1b0b2a072a032a03120a0b5b0522150 0 7 (127148088925996) box30328_19_gram431 box30328_19_gram432
private theorem box30328_19_gram430_checked : box30328_19_gram430.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram429_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram430_run box30328_19_gram430_left_eq box30328_19_gram430_right_eq box30328_19_gram431_checked box30328_19_gram432_checked

private def box30328_19_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram429_right.bind (run row30328Orientation.signs 32 0x80767685867587657083807360738052605287b065b082508730652063b882b680736073867280526052873287b065a0873063b882b6867380738253805287b0b3a032a063708730531063b853b782b6867380738253a37231728052605287b065a0b3a032a063708250531063b853b782b68073a37231728052605287b086a065a0b3a032a08230a8b782b672b58073a853a6726572a372605287b086a065a0b2a032a05310a8b753b772b5a0b58073a853a6726572a3723172b052605287b065a0b3a0b2a032a0531053b772b5a0b580736572a3723172b052605287b065a0b3a0b2a032a0713072b5a0b571a580736572a3723172b052605287b0a1b0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a071502150))).map Grid.toRows)
private def box30328_19_gram433_run0 : Option (Grid 12) := box30328_19_gram433_run0Rows.map Grid.ofRows
private theorem box30328_19_gram433_run0_eq : (box30328_19_gram429_right.bind (run row30328Orientation.signs 32 0x80767685867587657083807360738052605287b065b082508730652063b882b680736073867280526052873287b065a0873063b882b6867380738253805287b0b3a032a063708730531063b853b782b6867380738253a37231728052605287b065a0b3a032a063708250531063b853b782b68073a37231728052605287b086a065a0b3a032a08230a8b782b672b58073a853a6726572a372605287b086a065a0b2a032a05310a8b753b772b5a0b58073a853a6726572a3723172b052605287b065a0b3a0b2a032a0531053b772b5a0b580736572a3723172b052605287b065a0b3a0b2a032a0713072b5a0b571a580736572a3723172b052605287b0a1b0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a071502150)) = box30328_19_gram433_run0 := by decide +kernel

private def box30328_19_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram433_run0.bind (run row30328Orientation.signs 32 0x80767685867587657083807360738052605287b065b082508730652063b882b680736073867280526052873287b065a0873063b882b6867380738253805287b0b3a032a063708730531063b853b782b6867380738253a37231728052605287b065a0b3a032a063708250531063b853b782b68073a37231728052605287b086a065a0b3a032a08230a8b782b672b58073a853a6726572a372605287b086a065a0b2a032a05310a8b753b772b5a0b58073a853a6726572a3723172b052605287b065a0b3a0b2a032a0531053b772b5a0b580736572a3723172b052))).map Grid.toRows)
private def box30328_19_gram433_run32 : Option (Grid 12) := box30328_19_gram433_run32Rows.map Grid.ofRows
private theorem box30328_19_gram433_run32_eq : (box30328_19_gram433_run0.bind (run row30328Orientation.signs 32 0x80767685867587657083807360738052605287b065b082508730652063b882b680736073867280526052873287b065a0873063b882b6867380738253805287b0b3a032a063708730531063b853b782b6867380738253a37231728052605287b065a0b3a032a063708250531063b853b782b68073a37231728052605287b086a065a0b3a032a08230a8b782b672b58073a853a6726572a372605287b086a065a0b2a032a05310a8b753b772b5a0b58073a853a6726572a3723172b052605287b065a0b3a0b2a032a0531053b772b5a0b580736572a3723172b052)) = box30328_19_gram433_run32 := by decide +kernel

private def box30328_19_gram433_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram433_run32.bind (run row30328Orientation.signs 32 0x80767685867587657083807360738052605287b065b082508730652063b882b680736073867280526052873287b065a0873063b882b6867380738253805287b0b3a032a063708730531063b853b782b6867380738253a37231728052605287b065a0b3a032a063708250531063b853b782b68073a37231728052605287b086a065a0b3a032a08230a8b782b672b58073a853a6726572a3726052))).map Grid.toRows)
private def box30328_19_gram433_run64 : Option (Grid 12) := box30328_19_gram433_run64Rows.map Grid.ofRows
private theorem box30328_19_gram433_run64_eq : (box30328_19_gram433_run32.bind (run row30328Orientation.signs 32 0x80767685867587657083807360738052605287b065b082508730652063b882b680736073867280526052873287b065a0873063b882b6867380738253805287b0b3a032a063708730531063b853b782b6867380738253a37231728052605287b065a0b3a032a063708250531063b853b782b68073a37231728052605287b086a065a0b3a032a08230a8b782b672b58073a853a6726572a3726052)) = box30328_19_gram433_run64 := by decide +kernel

private def box30328_19_gram433_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram433_run64.bind (run row30328Orientation.signs 32 0x80767685867587657083807360738052605287b065b082508730652063b882b680736073867280526052873287b065a0873063b882b6867380738253805287b0b3a032a063708730531063b853b782b6867380738253a3723172))).map Grid.toRows)
private def box30328_19_gram433_run96 : Option (Grid 12) := box30328_19_gram433_run96Rows.map Grid.ofRows
private theorem box30328_19_gram433_run96_eq : (box30328_19_gram433_run64.bind (run row30328Orientation.signs 32 0x80767685867587657083807360738052605287b065b082508730652063b882b680736073867280526052873287b065a0873063b882b6867380738253805287b0b3a032a063708730531063b853b782b6867380738253a3723172)) = box30328_19_gram433_run96 := by decide +kernel

private def box30328_19_gram433_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram433_run96.bind (run row30328Orientation.signs 13 0x80767685867587657083807360738052605287b065b082508730))).map Grid.toRows)
private def box30328_19_gram433_run128 : Option (Grid 12) := box30328_19_gram433_run128Rows.map Grid.ofRows
private theorem box30328_19_gram433_run128_eq : (box30328_19_gram433_run96.bind (run row30328Orientation.signs 13 0x80767685867587657083807360738052605287b065b082508730)) = box30328_19_gram433_run128 := by decide +kernel

private theorem box30328_19_gram433_run : box30328_19_gram429_right.bind (run row30328Orientation.signs 141 0x80767685867587657083807360738052605287b065b082508730652063b882b680736073867280526052873287b065a0873063b882b6867380738253805287b0b3a032a063708730531063b853b782b6867380738253a37231728052605287b065a0b3a032a063708250531063b853b782b68073a37231728052605287b086a065a0b3a032a08230a8b782b672b58073a853a6726572a372605287b086a065a0b2a032a05310a8b753b772b5a0b58073a853a6726572a3723172b052605287b065a0b3a0b2a032a0531053b772b5a0b580736572a3723172b052605287b065a0b3a0b2a032a0713072b5a0b571a580736572a3723172b052605287b0a1b0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a071502150) = box30328_19_gram433_run128 :=
  run_from_eq row30328Orientation.signs 32 109 0x80767685867587657083807360738052605287b065b082508730652063b882b680736073867280526052873287b065a0873063b882b6867380738253805287b0b3a032a063708730531063b853b782b6867380738253a37231728052605287b065a0b3a032a063708250531063b853b782b68073a37231728052605287b086a065a0b3a032a08230a8b782b672b58073a853a6726572a372605287b086a065a0b2a032a05310a8b753b772b5a0b58073a853a6726572a3723172b052605287b065a0b3a0b2a032a0531053b772b5a0b580736572a3723172b052605287b065a0b3a0b2a032a0713072b5a0b571a580736572a3723172b052605287b0a1b0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a071502150 box30328_19_gram433_run0_eq (run_from_eq row30328Orientation.signs 32 77 0x80767685867587657083807360738052605287b065b082508730652063b882b680736073867280526052873287b065a0873063b882b6867380738253805287b0b3a032a063708730531063b853b782b6867380738253a37231728052605287b065a0b3a032a063708250531063b853b782b68073a37231728052605287b086a065a0b3a032a08230a8b782b672b58073a853a6726572a372605287b086a065a0b2a032a05310a8b753b772b5a0b58073a853a6726572a3723172b052605287b065a0b3a0b2a032a0531053b772b5a0b580736572a3723172b052 box30328_19_gram433_run32_eq (run_from_eq row30328Orientation.signs 32 45 0x80767685867587657083807360738052605287b065b082508730652063b882b680736073867280526052873287b065a0873063b882b6867380738253805287b0b3a032a063708730531063b853b782b6867380738253a37231728052605287b065a0b3a032a063708250531063b853b782b68073a37231728052605287b086a065a0b3a032a08230a8b782b672b58073a853a6726572a3726052 box30328_19_gram433_run64_eq (run_from_eq row30328Orientation.signs 32 13 0x80767685867587657083807360738052605287b065b082508730652063b882b680736073867280526052873287b065a0873063b882b6867380738253805287b0b3a032a063708730531063b853b782b6867380738253a3723172 box30328_19_gram433_run96_eq (box30328_19_gram433_run128_eq))))

def box30328_19_gram433 : Tree 12 := .close 141 0x80767685867587657083807360738052605287b065b082508730652063b882b680736073867280526052873287b065a0873063b882b6867380738253805287b0b3a032a063708730531063b853b782b6867380738253a37231728052605287b065a0b3a032a063708250531063b853b782b68073a37231728052605287b086a065a0b3a032a08230a8b782b672b58073a853a6726572a372605287b086a065a0b2a032a05310a8b753b772b5a0b58073a853a6726572a3723172b052605287b065a0b3a0b2a032a0531053b772b5a0b580736572a3723172b052605287b065a0b3a0b2a032a0713072b5a0b571a580736572a3723172b052605287b0a1b0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a071502150
private theorem box30328_19_gram433_checked : box30328_19_gram433.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram429_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram433_run (by decide +kernel)

def box30328_19_gram429 : Tree 12 := .split 23 0xa372b052b2a072a032a0a0b5a372b052b2a032a0a0b5a372b052b2a072a0a0b5b052b2a0a0b5b052b2a5b0a5ba75 0 5 (150100704149380) box30328_19_gram430 box30328_19_gram433
private theorem box30328_19_gram429_checked : box30328_19_gram429.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram428_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram429_run box30328_19_gram429_left_eq box30328_19_gram429_right_eq box30328_19_gram430_checked box30328_19_gram433_checked

private def box30328_19_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram428_right.bind (run row30328Orientation.signs 6 0x65a7b3a7b2a687b5a0b5ba75))).map Grid.toRows)
private def box30328_19_gram434_run0 : Option (Grid 12) := box30328_19_gram434_run0Rows.map Grid.ofRows
private theorem box30328_19_gram434_run0_eq : (box30328_19_gram428_right.bind (run row30328Orientation.signs 6 0x65a7b3a7b2a687b5a0b5ba75)) = box30328_19_gram434_run0 := by decide +kernel

private theorem box30328_19_gram434_run : box30328_19_gram428_right.bind (run row30328Orientation.signs 6 0x65a7b3a7b2a687b5a0b5ba75) = box30328_19_gram434_run0 :=
  box30328_19_gram434_run0_eq

private def box30328_19_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram434_run0 0 0 0 5 (150100704149380) false).map Grid.toRows)
private def box30328_19_gram434_left : Option (Grid 12) := box30328_19_gram434_leftRows.map Grid.ofRows
private theorem box30328_19_gram434_left_eq : splitChild? row30328Orientation.signs box30328_19_gram434_run0 0 0 0 5 (150100704149380) false = box30328_19_gram434_left := by decide +kernel

private def box30328_19_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram434_run0 0 0 0 5 (150100704149380) true).map Grid.toRows)
private def box30328_19_gram434_right : Option (Grid 12) := box30328_19_gram434_rightRows.map Grid.ofRows
private theorem box30328_19_gram434_right_eq : splitChild? row30328Orientation.signs box30328_19_gram434_run0 0 0 0 5 (150100704149380) true = box30328_19_gram434_right := by decide +kernel

private def box30328_19_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram434_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_19_gram435_run0 : Option (Grid 12) := box30328_19_gram435_run0Rows.map Grid.ofRows
private theorem box30328_19_gram435_run0_eq : (box30328_19_gram434_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b0a5b0522150)) = box30328_19_gram435_run0 := by decide +kernel

private theorem box30328_19_gram435_run : box30328_19_gram434_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b0a5b0522150) = box30328_19_gram435_run0 :=
  box30328_19_gram435_run0_eq

private def box30328_19_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram435_run0 0 0 0 7 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram435_left : Option (Grid 12) := box30328_19_gram435_leftRows.map Grid.ofRows
private theorem box30328_19_gram435_left_eq : splitChild? row30328Orientation.signs box30328_19_gram435_run0 0 0 0 7 (127148088925996) false = box30328_19_gram435_left := by decide +kernel

private def box30328_19_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram435_run0 0 0 0 7 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram435_right : Option (Grid 12) := box30328_19_gram435_rightRows.map Grid.ofRows
private theorem box30328_19_gram435_right_eq : splitChild? row30328Orientation.signs box30328_19_gram435_run0 0 0 0 7 (127148088925996) true = box30328_19_gram435_right := by decide +kernel

private def box30328_19_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram435_left.bind (run row30328Orientation.signs 32 0x876565838763875386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a05172a032a031705310a0b7a2b571a5b275a372a1723172b052b27172a032a071a5a372a172a07272a0327071203120))).map Grid.toRows)
private def box30328_19_gram436_run0 : Option (Grid 12) := box30328_19_gram436_run0Rows.map Grid.ofRows
private theorem box30328_19_gram436_run0_eq : (box30328_19_gram435_left.bind (run row30328Orientation.signs 32 0x876565838763875386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a05172a032a031705310a0b7a2b571a5b275a372a1723172b052b27172a032a071a5a372a172a07272a0327071203120)) = box30328_19_gram436_run0 := by decide +kernel

private def box30328_19_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram436_run0.bind (run row30328Orientation.signs 10 0x876565838763875386536372653272a053103210))).map Grid.toRows)
private def box30328_19_gram436_run32 : Option (Grid 12) := box30328_19_gram436_run32Rows.map Grid.ofRows
private theorem box30328_19_gram436_run32_eq : (box30328_19_gram436_run0.bind (run row30328Orientation.signs 10 0x876565838763875386536372653272a053103210)) = box30328_19_gram436_run32 := by decide +kernel

private theorem box30328_19_gram436_run : box30328_19_gram435_left.bind (run row30328Orientation.signs 42 0x876565838763875386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a05172a032a031705310a0b7a2b571a5b275a372a1723172b052b27172a032a071a5a372a172a07272a0327071203120) = box30328_19_gram436_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x876565838763875386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a05172a032a031705310a0b7a2b571a5b275a372a1723172b052b27172a032a071a5a372a172a07272a0327071203120 box30328_19_gram436_run0_eq (box30328_19_gram436_run32_eq)

def box30328_19_gram436 : Tree 12 := .close 42 0x876565838763875386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a05172a032a031705310a0b7a2b571a5b275a372a1723172b052b27172a032a071a5a372a172a07272a0327071203120
private theorem box30328_19_gram436_checked : box30328_19_gram436.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram435_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram436_run (by decide +kernel)

private def box30328_19_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram435_right.bind (run row30328Orientation.signs 32 0x763063b88653657263726072b3a072a032a08650531063b853a7a2b5b3a5b2756572a3723172a0726072b05272a0865053207120b210b0a7a07380736572a0726072327072303120))).map Grid.toRows)
private def box30328_19_gram437_run0 : Option (Grid 12) := box30328_19_gram437_run0Rows.map Grid.ofRows
private theorem box30328_19_gram437_run0_eq : (box30328_19_gram435_right.bind (run row30328Orientation.signs 32 0x763063b88653657263726072b3a072a032a08650531063b853a7a2b5b3a5b2756572a3723172a0726072b05272a0865053207120b210b0a7a07380736572a0726072327072303120)) = box30328_19_gram437_run0 := by decide +kernel

private def box30328_19_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram437_run0.bind (run row30328Orientation.signs 4 0x763063b886536572))).map Grid.toRows)
private def box30328_19_gram437_run32 : Option (Grid 12) := box30328_19_gram437_run32Rows.map Grid.ofRows
private theorem box30328_19_gram437_run32_eq : (box30328_19_gram437_run0.bind (run row30328Orientation.signs 4 0x763063b886536572)) = box30328_19_gram437_run32 := by decide +kernel

private theorem box30328_19_gram437_run : box30328_19_gram435_right.bind (run row30328Orientation.signs 36 0x763063b88653657263726072b3a072a032a08650531063b853a7a2b5b3a5b2756572a3723172a0726072b05272a0865053207120b210b0a7a07380736572a0726072327072303120) = box30328_19_gram437_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x763063b88653657263726072b3a072a032a08650531063b853a7a2b5b3a5b2756572a3723172a0726072b05272a0865053207120b210b0a7a07380736572a0726072327072303120 box30328_19_gram437_run0_eq (box30328_19_gram437_run32_eq)

def box30328_19_gram437 : Tree 12 := .close 36 0x763063b88653657263726072b3a072a032a08650531063b853a7a2b5b3a5b2756572a3723172a0726072b05272a0865053207120b210b0a7a07380736572a0726072327072303120
private theorem box30328_19_gram437_checked : box30328_19_gram437.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram435_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram437_run (by decide +kernel)

def box30328_19_gram435 : Tree 12 := .split 5 0x72a0a0b5b0a5b0522150 0 7 (127148088925996) box30328_19_gram436 box30328_19_gram437
private theorem box30328_19_gram435_checked : box30328_19_gram435.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram434_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram435_run box30328_19_gram435_left_eq box30328_19_gram435_right_eq box30328_19_gram436_checked box30328_19_gram437_checked

private def box30328_19_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram434_right.bind (run row30328Orientation.signs 32 0x63b8a8b7a3b753b7a2b5a0b571a53172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a58675b07365723172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a07130a3b7a2b5a0b53172b052b3a0b2a0a3b7a2b5a0b571a5b0a5b052a1b0b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_19_gram438_run0 : Option (Grid 12) := box30328_19_gram438_run0Rows.map Grid.ofRows
private theorem box30328_19_gram438_run0_eq : (box30328_19_gram434_right.bind (run row30328Orientation.signs 32 0x63b8a8b7a3b753b7a2b5a0b571a53172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a58675b07365723172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a07130a3b7a2b5a0b53172b052b3a0b2a0a3b7a2b5a0b571a5b0a5b052a1b0b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150)) = box30328_19_gram438_run0 := by decide +kernel

private def box30328_19_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram438_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7a3b753b7a2b5a0b571a53172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a58675b07365723172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a07130a3b7a2b5a0b53172b052b3a0b2a0a3b7a2b5))).map Grid.toRows)
private def box30328_19_gram438_run32 : Option (Grid 12) := box30328_19_gram438_run32Rows.map Grid.ofRows
private theorem box30328_19_gram438_run32_eq : (box30328_19_gram438_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7a3b753b7a2b5a0b571a53172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a58675b07365723172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a07130a3b7a2b5a0b53172b052b3a0b2a0a3b7a2b5)) = box30328_19_gram438_run32 := by decide +kernel

private def box30328_19_gram438_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram438_run32.bind (run row30328Orientation.signs 32 0x63b8a8b7a3b753b7a2b5a0b571a53172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a58675b07365723172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b073b052a1b0))).map Grid.toRows)
private def box30328_19_gram438_run64 : Option (Grid 12) := box30328_19_gram438_run64Rows.map Grid.ofRows
private theorem box30328_19_gram438_run64_eq : (box30328_19_gram438_run32.bind (run row30328Orientation.signs 32 0x63b8a8b7a3b753b7a2b5a0b571a53172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a58675b07365723172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b073b052a1b0)) = box30328_19_gram438_run64 := by decide +kernel

private def box30328_19_gram438_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram438_run64.bind (run row30328Orientation.signs 5 0x63b8a8b7a3b753b7a2b5))).map Grid.toRows)
private def box30328_19_gram438_run96 : Option (Grid 12) := box30328_19_gram438_run96Rows.map Grid.ofRows
private theorem box30328_19_gram438_run96_eq : (box30328_19_gram438_run64.bind (run row30328Orientation.signs 5 0x63b8a8b7a3b753b7a2b5)) = box30328_19_gram438_run96 := by decide +kernel

private theorem box30328_19_gram438_run : box30328_19_gram434_right.bind (run row30328Orientation.signs 101 0x63b8a8b7a3b753b7a2b5a0b571a53172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a58675b07365723172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a07130a3b7a2b5a0b53172b052b3a0b2a0a3b7a2b5a0b571a5b0a5b052a1b0b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150) = box30328_19_gram438_run96 :=
  run_from_eq row30328Orientation.signs 32 69 0x63b8a8b7a3b753b7a2b5a0b571a53172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a58675b07365723172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a07130a3b7a2b5a0b53172b052b3a0b2a0a3b7a2b5a0b571a5b0a5b052a1b0b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150 box30328_19_gram438_run0_eq (run_from_eq row30328Orientation.signs 32 37 0x63b8a8b7a3b753b7a2b5a0b571a53172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a58675b07365723172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a07130a3b7a2b5a0b53172b052b3a0b2a0a3b7a2b5 box30328_19_gram438_run32_eq (run_from_eq row30328Orientation.signs 32 5 0x63b8a8b7a3b753b7a2b5a0b571a53172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a58675b07365723172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b073b052a1b0 box30328_19_gram438_run64_eq (box30328_19_gram438_run96_eq)))

private def box30328_19_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram438_run96 0 0 0 7 (127148088925996) false).map Grid.toRows)
private def box30328_19_gram438_left : Option (Grid 12) := box30328_19_gram438_leftRows.map Grid.ofRows
private theorem box30328_19_gram438_left_eq : splitChild? row30328Orientation.signs box30328_19_gram438_run96 0 0 0 7 (127148088925996) false = box30328_19_gram438_left := by decide +kernel

private def box30328_19_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram438_run96 0 0 0 7 (127148088925996) true).map Grid.toRows)
private def box30328_19_gram438_right : Option (Grid 12) := box30328_19_gram438_rightRows.map Grid.ofRows
private theorem box30328_19_gram438_right_eq : splitChild? row30328Orientation.signs box30328_19_gram438_run96 0 0 0 7 (127148088925996) true = box30328_19_gram438_right := by decide +kernel

private def box30328_19_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram438_left.bind (run row30328Orientation.signs 26 0x76535382653232a063b853a782b6a2b5865382536372a072321063b88675b27582a3a8536572a37272a032a03170823071305310))).map Grid.toRows)
private def box30328_19_gram439_run0 : Option (Grid 12) := box30328_19_gram439_run0Rows.map Grid.ofRows
private theorem box30328_19_gram439_run0_eq : (box30328_19_gram438_left.bind (run row30328Orientation.signs 26 0x76535382653232a063b853a782b6a2b5865382536372a072321063b88675b27582a3a8536572a37272a032a03170823071305310)) = box30328_19_gram439_run0 := by decide +kernel

private theorem box30328_19_gram439_run : box30328_19_gram438_left.bind (run row30328Orientation.signs 26 0x76535382653232a063b853a782b6a2b5865382536372a072321063b88675b27582a3a8536572a37272a032a03170823071305310) = box30328_19_gram439_run0 :=
  box30328_19_gram439_run0_eq

def box30328_19_gram439 : Tree 12 := .close 26 0x76535382653232a063b853a782b6a2b5865382536372a072321063b88675b27582a3a8536572a37272a032a03170823071305310
private theorem box30328_19_gram439_checked : box30328_19_gram439.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram438_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram439_run (by decide +kernel)

private def box30328_19_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram438_right.bind (run row30328Orientation.signs 32 0x706363726052763272a032a063b8a2b5b3a5b27565836572a3726372a07286a072a032a0531063b8a8b7a2b5a0b5b0a58673a0738073a8538753a672a37263726072b3a0b2a072a032a03170723071305310))).map Grid.toRows)
private def box30328_19_gram440_run0 : Option (Grid 12) := box30328_19_gram440_run0Rows.map Grid.ofRows
private theorem box30328_19_gram440_run0_eq : (box30328_19_gram438_right.bind (run row30328Orientation.signs 32 0x706363726052763272a032a063b8a2b5b3a5b27565836572a3726372a07286a072a032a0531063b8a8b7a2b5a0b5b0a58673a0738073a8538753a672a37263726072b3a0b2a072a032a03170723071305310)) = box30328_19_gram440_run0 := by decide +kernel

private def box30328_19_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram440_run0.bind (run row30328Orientation.signs 9 0x706363726052763272a032a063b8a2b5b3a5))).map Grid.toRows)
private def box30328_19_gram440_run32 : Option (Grid 12) := box30328_19_gram440_run32Rows.map Grid.ofRows
private theorem box30328_19_gram440_run32_eq : (box30328_19_gram440_run0.bind (run row30328Orientation.signs 9 0x706363726052763272a032a063b8a2b5b3a5)) = box30328_19_gram440_run32 := by decide +kernel

private theorem box30328_19_gram440_run : box30328_19_gram438_right.bind (run row30328Orientation.signs 41 0x706363726052763272a032a063b8a2b5b3a5b27565836572a3726372a07286a072a032a0531063b8a8b7a2b5a0b5b0a58673a0738073a8538753a672a37263726072b3a0b2a072a032a03170723071305310) = box30328_19_gram440_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x706363726052763272a032a063b8a2b5b3a5b27565836572a3726372a07286a072a032a0531063b8a8b7a2b5a0b5b0a58673a0738073a8538753a672a37263726072b3a0b2a072a032a03170723071305310 box30328_19_gram440_run0_eq (box30328_19_gram440_run32_eq)

def box30328_19_gram440 : Tree 12 := .close 41 0x706363726052763272a032a063b8a2b5b3a5b27565836572a3726372a07286a072a032a0531063b8a8b7a2b5a0b5b0a58673a0738073a8538753a672a37263726072b3a0b2a072a032a03170723071305310
private theorem box30328_19_gram440_checked : box30328_19_gram440.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram438_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram440_run (by decide +kernel)

def box30328_19_gram438 : Tree 12 := .split 101 0x63b8a8b7a3b753b7a2b5a0b571a53172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a58675b07365723172b052a1b0b3a0b2a072a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a07130a3b7a2b5a0b53172b052b3a0b2a0a3b7a2b5a0b571a5b0a5b052a1b0b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150 0 7 (127148088925996) box30328_19_gram439 box30328_19_gram440
private theorem box30328_19_gram438_checked : box30328_19_gram438.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram434_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram438_run box30328_19_gram438_left_eq box30328_19_gram438_right_eq box30328_19_gram439_checked box30328_19_gram440_checked

def box30328_19_gram434 : Tree 12 := .split 6 0x65a7b3a7b2a687b5a0b5ba75 0 5 (150100704149380) box30328_19_gram435 box30328_19_gram438
private theorem box30328_19_gram434_checked : box30328_19_gram434.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram428_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram434_run box30328_19_gram434_left_eq box30328_19_gram434_right_eq box30328_19_gram435_checked box30328_19_gram438_checked

def box30328_19_gram428 : Tree 12 := .split 2 0x63723270 5 7 (-143714477694947) box30328_19_gram429 box30328_19_gram434
private theorem box30328_19_gram428_checked : box30328_19_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram427_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram428_run box30328_19_gram428_left_eq box30328_19_gram428_right_eq box30328_19_gram429_checked box30328_19_gram434_checked

private def box30328_19_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram427_right.bind (run row30328Orientation.signs 8 0xa072b075a07380736572637232707230))).map Grid.toRows)
private def box30328_19_gram441_run0 : Option (Grid 12) := box30328_19_gram441_run0Rows.map Grid.ofRows
private theorem box30328_19_gram441_run0_eq : (box30328_19_gram427_right.bind (run row30328Orientation.signs 8 0xa072b075a07380736572637232707230)) = box30328_19_gram441_run0 := by decide +kernel

private theorem box30328_19_gram441_run : box30328_19_gram427_right.bind (run row30328Orientation.signs 8 0xa072b075a07380736572637232707230) = box30328_19_gram441_run0 :=
  box30328_19_gram441_run0_eq

private def box30328_19_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram441_run0 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram441_left : Option (Grid 12) := box30328_19_gram441_leftRows.map Grid.ofRows
private theorem box30328_19_gram441_left_eq : splitChild? row30328Orientation.signs box30328_19_gram441_run0 0 0 5 7 (-143714477694947) false = box30328_19_gram441_left := by decide +kernel

private def box30328_19_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram441_run0 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram441_right : Option (Grid 12) := box30328_19_gram441_rightRows.map Grid.ofRows
private theorem box30328_19_gram441_right_eq : splitChild? row30328Orientation.signs box30328_19_gram441_run0 0 0 5 7 (-143714477694947) true = box30328_19_gram441_right := by decide +kernel

private def box30328_19_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram441_left.bind (run row30328Orientation.signs 21 0x80b68073b052605287b086a0b2a0a8b7b2a7a0b5b0a5ba75b075a853a6726572a3726052537032707250))).map Grid.toRows)
private def box30328_19_gram442_run0 : Option (Grid 12) := box30328_19_gram442_run0Rows.map Grid.ofRows
private theorem box30328_19_gram442_run0_eq : (box30328_19_gram441_left.bind (run row30328Orientation.signs 21 0x80b68073b052605287b086a0b2a0a8b7b2a7a0b5b0a5ba75b075a853a6726572a3726052537032707250)) = box30328_19_gram442_run0 := by decide +kernel

private theorem box30328_19_gram442_run : box30328_19_gram441_left.bind (run row30328Orientation.signs 21 0x80b68073b052605287b086a0b2a0a8b7b2a7a0b5b0a5ba75b075a853a6726572a3726052537032707250) = box30328_19_gram442_run0 :=
  box30328_19_gram442_run0_eq

def box30328_19_gram442 : Tree 12 := .close 21 0x80b68073b052605287b086a0b2a0a8b7b2a7a0b5b0a5ba75b075a853a6726572a3726052537032707250
private theorem box30328_19_gram442_checked : box30328_19_gram442.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram441_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram442_run (by decide +kernel)

private def box30328_19_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram441_right.bind (run row30328Orientation.signs 32 0x706360526370763063b86572605286a0b3a072a0a0b58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b0a5ba756572a07272a0))).map Grid.toRows)
private def box30328_19_gram443_run0 : Option (Grid 12) := box30328_19_gram443_run0Rows.map Grid.ofRows
private theorem box30328_19_gram443_run0_eq : (box30328_19_gram441_right.bind (run row30328Orientation.signs 32 0x706360526370763063b86572605286a0b3a072a0a0b58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b0a5ba756572a07272a0)) = box30328_19_gram443_run0 := by decide +kernel

private theorem box30328_19_gram443_run : box30328_19_gram441_right.bind (run row30328Orientation.signs 32 0x706360526370763063b86572605286a0b3a072a0a0b58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b0a5ba756572a07272a0) = box30328_19_gram443_run0 :=
  box30328_19_gram443_run0_eq

def box30328_19_gram443 : Tree 12 := .close 32 0x706360526370763063b86572605286a0b3a072a0a0b58073a6726572a372b0526052a8b0b2a072a03270a8b7b3a7b2a7b0a787b5a0b5b0a5ba756572a07272a0
private theorem box30328_19_gram443_checked : box30328_19_gram443.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram441_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram443_run (by decide +kernel)

def box30328_19_gram441 : Tree 12 := .split 8 0xa072b075a07380736572637232707230 5 7 (-143714477694947) box30328_19_gram442 box30328_19_gram443
private theorem box30328_19_gram441_checked : box30328_19_gram441.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram427_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram441_run box30328_19_gram441_left_eq box30328_19_gram441_right_eq box30328_19_gram442_checked box30328_19_gram443_checked

def box30328_19_gram427 : Tree 12 := .split 0 0x0 0 7 (138624396537688) box30328_19_gram428 box30328_19_gram441
theorem box30328_19_gram427_checked : box30328_19_gram427.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram409_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram427_run box30328_19_gram427_left_eq box30328_19_gram427_right_eq box30328_19_gram428_checked box30328_19_gram441_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
