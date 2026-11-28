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
private theorem box30328_30_gram809_run : box30328_30_gram785_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram785_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram785_right

private def box30328_30_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram785_right 0 0 0 7 (142149976792583) false).map Grid.toRows)
private def box30328_30_gram809_left : Option (Grid 12) := box30328_30_gram809_leftRows.map Grid.ofRows
private theorem box30328_30_gram809_left_eq : splitChild? row30328Orientation.signs box30328_30_gram785_right 0 0 0 7 (142149976792583) false = box30328_30_gram809_left := by decide +kernel

private def box30328_30_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram785_right 0 0 0 7 (142149976792583) true).map Grid.toRows)
private def box30328_30_gram809_right : Option (Grid 12) := box30328_30_gram809_rightRows.map Grid.ofRows
private theorem box30328_30_gram809_right_eq : splitChild? row30328Orientation.signs box30328_30_gram785_right 0 0 0 7 (142149976792583) true = box30328_30_gram809_right := by decide +kernel

private def box30328_30_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram809_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_30_gram810_run0 : Option (Grid 12) := box30328_30_gram810_run0Rows.map Grid.ofRows
private theorem box30328_30_gram810_run0_eq : (box30328_30_gram809_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_30_gram810_run0 := by decide +kernel

private theorem box30328_30_gram810_run : box30328_30_gram809_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_30_gram810_run0 :=
  box30328_30_gram810_run0_eq

private def box30328_30_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram810_run0 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram810_left : Option (Grid 12) := box30328_30_gram810_leftRows.map Grid.ofRows
private theorem box30328_30_gram810_left_eq : splitChild? row30328Orientation.signs box30328_30_gram810_run0 0 0 5 7 (-150019060492472) false = box30328_30_gram810_left := by decide +kernel

private def box30328_30_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram810_run0 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram810_right : Option (Grid 12) := box30328_30_gram810_rightRows.map Grid.ofRows
private theorem box30328_30_gram810_right_eq : splitChild? row30328Orientation.signs box30328_30_gram810_run0 0 0 5 7 (-150019060492472) true = box30328_30_gram810_right := by decide +kernel

private def box30328_30_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram810_left.bind (run row30328Orientation.signs 32 0xa8b78073a37287b032a072b58073a37287b0b2a032a072b5a0b58073a372b05287b0b2a072a032a0a0b58073a372b05287b0b2a0b2a7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_30_gram811_run0 : Option (Grid 12) := box30328_30_gram811_run0Rows.map Grid.ofRows
private theorem box30328_30_gram811_run0_eq : (box30328_30_gram810_left.bind (run row30328Orientation.signs 32 0xa8b78073a37287b032a072b58073a37287b0b2a032a072b5a0b58073a372b05287b0b2a072a032a0a0b58073a372b05287b0b2a0b2a7b0a7a0b5b0a5ba75b075)) = box30328_30_gram811_run0 := by decide +kernel

private theorem box30328_30_gram811_run : box30328_30_gram810_left.bind (run row30328Orientation.signs 32 0xa8b78073a37287b032a072b58073a37287b0b2a032a072b5a0b58073a372b05287b0b2a072a032a0a0b58073a372b05287b0b2a0b2a7b0a7a0b5b0a5ba75b075) = box30328_30_gram811_run0 :=
  box30328_30_gram811_run0_eq

private def box30328_30_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram811_run0 0 0 0 5 (153377337276481) false).map Grid.toRows)
private def box30328_30_gram811_left : Option (Grid 12) := box30328_30_gram811_leftRows.map Grid.ofRows
private theorem box30328_30_gram811_left_eq : splitChild? row30328Orientation.signs box30328_30_gram811_run0 0 0 0 5 (153377337276481) false = box30328_30_gram811_left := by decide +kernel

private def box30328_30_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram811_run0 0 0 0 5 (153377337276481) true).map Grid.toRows)
private def box30328_30_gram811_right : Option (Grid 12) := box30328_30_gram811_rightRows.map Grid.ofRows
private theorem box30328_30_gram811_right_eq : splitChild? row30328Orientation.signs box30328_30_gram811_run0 0 0 0 5 (153377337276481) true = box30328_30_gram811_right := by decide +kernel

private def box30328_30_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram811_left.bind (run row30328Orientation.signs 32 0x652065876087768586758765807387b08730652080b68073607387b086a063b880b68073a8b087b086a0b3a080b68073a853a372a8b087b086a032a05320a8b753b78073a853a372805287b0b3a032a0637053b782b680b6a372605286a0b3a032a0a853a6726572a37232a08230532053b772b5a3726052b3a0b2a032a0a0b56572a372b05232a07250))).map Grid.toRows)
private def box30328_30_gram812_run0 : Option (Grid 12) := box30328_30_gram812_run0Rows.map Grid.ofRows
private theorem box30328_30_gram812_run0_eq : (box30328_30_gram811_left.bind (run row30328Orientation.signs 32 0x652065876087768586758765807387b08730652080b68073607387b086a063b880b68073a8b087b086a0b3a080b68073a853a372a8b087b086a032a05320a8b753b78073a853a372805287b0b3a032a0637053b782b680b6a372605286a0b3a032a0a853a6726572a37232a08230532053b772b5a3726052b3a0b2a032a0a0b56572a372b05232a07250)) = box30328_30_gram812_run0 := by decide +kernel

private def box30328_30_gram812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram812_run0.bind (run row30328Orientation.signs 32 0x652065876087768586758765807387b08730652080b68073607387b086a063b880b68073a8b087b086a0b3a080b68073a853a372a8b087b086a032a05320a8b753b78073a853a3728052))).map Grid.toRows)
private def box30328_30_gram812_run32 : Option (Grid 12) := box30328_30_gram812_run32Rows.map Grid.ofRows
private theorem box30328_30_gram812_run32_eq : (box30328_30_gram812_run0.bind (run row30328Orientation.signs 32 0x652065876087768586758765807387b08730652080b68073607387b086a063b880b68073a8b087b086a0b3a080b68073a853a372a8b087b086a032a05320a8b753b78073a853a3728052)) = box30328_30_gram812_run32 := by decide +kernel

private def box30328_30_gram812_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram812_run32.bind (run row30328Orientation.signs 5 0x65206587608776858675))).map Grid.toRows)
private def box30328_30_gram812_run64 : Option (Grid 12) := box30328_30_gram812_run64Rows.map Grid.ofRows
private theorem box30328_30_gram812_run64_eq : (box30328_30_gram812_run32.bind (run row30328Orientation.signs 5 0x65206587608776858675)) = box30328_30_gram812_run64 := by decide +kernel

private theorem box30328_30_gram812_run : box30328_30_gram811_left.bind (run row30328Orientation.signs 69 0x652065876087768586758765807387b08730652080b68073607387b086a063b880b68073a8b087b086a0b3a080b68073a853a372a8b087b086a032a05320a8b753b78073a853a372805287b0b3a032a0637053b782b680b6a372605286a0b3a032a0a853a6726572a37232a08230532053b772b5a3726052b3a0b2a032a0a0b56572a372b05232a07250) = box30328_30_gram812_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x652065876087768586758765807387b08730652080b68073607387b086a063b880b68073a8b087b086a0b3a080b68073a853a372a8b087b086a032a05320a8b753b78073a853a372805287b0b3a032a0637053b782b680b6a372605286a0b3a032a0a853a6726572a37232a08230532053b772b5a3726052b3a0b2a032a0a0b56572a372b05232a07250 box30328_30_gram812_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x652065876087768586758765807387b08730652080b68073607387b086a063b880b68073a8b087b086a0b3a080b68073a853a372a8b087b086a032a05320a8b753b78073a853a3728052 box30328_30_gram812_run32_eq (box30328_30_gram812_run64_eq))

def box30328_30_gram812 : Tree 12 := .close 69 0x652065876087768586758765807387b08730652080b68073607387b086a063b880b68073a8b087b086a0b3a080b68073a853a372a8b087b086a032a05320a8b753b78073a853a372805287b0b3a032a0637053b782b680b6a372605286a0b3a032a0a853a6726572a37232a08230532053b772b5a3726052b3a0b2a032a0a0b56572a372b05232a07250
private theorem box30328_30_gram812_checked : box30328_30_gram812.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram811_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram812_run (by decide +kernel)

private def box30328_30_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram811_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram813_run0 : Option (Grid 12) := box30328_30_gram813_run0Rows.map Grid.ofRows
private theorem box30328_30_gram813_run0_eq : (box30328_30_gram811_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram813_run0 := by decide +kernel

private theorem box30328_30_gram813_run : box30328_30_gram811_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram813_run0 :=
  box30328_30_gram813_run0_eq

def box30328_30_gram813 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram813_checked : box30328_30_gram813.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram811_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram813_run (by decide +kernel)

def box30328_30_gram811 : Tree 12 := .split 32 0xa8b78073a37287b032a072b58073a37287b0b2a032a072b5a0b58073a372b05287b0b2a072a032a0a0b58073a372b05287b0b2a0b2a7b0a7a0b5b0a5ba75b075 0 5 (153377337276481) box30328_30_gram812 box30328_30_gram813
private theorem box30328_30_gram811_checked : box30328_30_gram811.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram810_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram811_run box30328_30_gram811_left_eq box30328_30_gram811_right_eq box30328_30_gram812_checked box30328_30_gram813_checked

private def box30328_30_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram810_right.bind (run row30328Orientation.signs 11 0x657272a0b2a6a0b58073a67265a7b3a7b0a787b5ba75))).map Grid.toRows)
private def box30328_30_gram814_run0 : Option (Grid 12) := box30328_30_gram814_run0Rows.map Grid.ofRows
private theorem box30328_30_gram814_run0_eq : (box30328_30_gram810_right.bind (run row30328Orientation.signs 11 0x657272a0b2a6a0b58073a67265a7b3a7b0a787b5ba75)) = box30328_30_gram814_run0 := by decide +kernel

private theorem box30328_30_gram814_run : box30328_30_gram810_right.bind (run row30328Orientation.signs 11 0x657272a0b2a6a0b58073a67265a7b3a7b0a787b5ba75) = box30328_30_gram814_run0 :=
  box30328_30_gram814_run0_eq

private def box30328_30_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram814_run0 0 0 0 5 (153377337276481) false).map Grid.toRows)
private def box30328_30_gram814_left : Option (Grid 12) := box30328_30_gram814_leftRows.map Grid.ofRows
private theorem box30328_30_gram814_left_eq : splitChild? row30328Orientation.signs box30328_30_gram814_run0 0 0 0 5 (153377337276481) false = box30328_30_gram814_left := by decide +kernel

private def box30328_30_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram814_run0 0 0 0 5 (153377337276481) true).map Grid.toRows)
private def box30328_30_gram814_right : Option (Grid 12) := box30328_30_gram814_rightRows.map Grid.ofRows
private theorem box30328_30_gram814_right_eq : splitChild? row30328Orientation.signs box30328_30_gram814_run0 0 0 0 5 (153377337276481) true = box30328_30_gram814_right := by decide +kernel

private def box30328_30_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram814_left.bind (run row30328Orientation.signs 3 0xa120b0522150))).map Grid.toRows)
private def box30328_30_gram815_run0 : Option (Grid 12) := box30328_30_gram815_run0Rows.map Grid.ofRows
private theorem box30328_30_gram815_run0_eq : (box30328_30_gram814_left.bind (run row30328Orientation.signs 3 0xa120b0522150)) = box30328_30_gram815_run0 := by decide +kernel

private theorem box30328_30_gram815_run : box30328_30_gram814_left.bind (run row30328Orientation.signs 3 0xa120b0522150) = box30328_30_gram815_run0 :=
  box30328_30_gram815_run0_eq

private def box30328_30_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram815_run0 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram815_left : Option (Grid 12) := box30328_30_gram815_leftRows.map Grid.ofRows
private theorem box30328_30_gram815_left_eq : splitChild? row30328Orientation.signs box30328_30_gram815_run0 0 0 0 7 (130922616308685) false = box30328_30_gram815_left := by decide +kernel

private def box30328_30_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram815_run0 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram815_right : Option (Grid 12) := box30328_30_gram815_rightRows.map Grid.ofRows
private theorem box30328_30_gram815_right_eq : splitChild? row30328Orientation.signs box30328_30_gram815_run0 0 0 0 7 (130922616308685) true = box30328_30_gram815_right := by decide +kernel

private def box30328_30_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram815_left.bind (run row30328Orientation.signs 32 0x3172b3a071a5a372a17232a0713071a5a372a172317272a032a06370713071a5a372a1723172a07272a032a0713071a5a372a1723172a072b0526052b2a072a032a0713071a56572a372a1723172a072b052b2a072a032a071303172a07272a032a071a5b0a5a372a172a07272a032a071a5a372a172a07272a032a0a07272a0a37071203120))).map Grid.toRows)
private def box30328_30_gram816_run0 : Option (Grid 12) := box30328_30_gram816_run0Rows.map Grid.ofRows
private theorem box30328_30_gram816_run0_eq : (box30328_30_gram815_left.bind (run row30328Orientation.signs 32 0x3172b3a071a5a372a17232a0713071a5a372a172317272a032a06370713071a5a372a1723172a07272a032a0713071a5a372a1723172a072b0526052b2a072a032a0713071a56572a372a1723172a072b052b2a072a032a071303172a07272a032a071a5b0a5a372a172a07272a032a071a5a372a172a07272a032a0a07272a0a37071203120)) = box30328_30_gram816_run0 := by decide +kernel

private def box30328_30_gram816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram816_run0.bind (run row30328Orientation.signs 32 0x3172b3a071a5a372a17232a0713071a5a372a172317272a032a06370713071a5a372a1723172a07272a032a0713071a5a372a1723172a072b0526052b2a072a032a0713071a5))).map Grid.toRows)
private def box30328_30_gram816_run32 : Option (Grid 12) := box30328_30_gram816_run32Rows.map Grid.ofRows
private theorem box30328_30_gram816_run32_eq : (box30328_30_gram816_run0.bind (run row30328Orientation.signs 32 0x3172b3a071a5a372a17232a0713071a5a372a172317272a032a06370713071a5a372a1723172a07272a032a0713071a5a372a1723172a072b0526052b2a072a032a0713071a5)) = box30328_30_gram816_run32 := by decide +kernel

private def box30328_30_gram816_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram816_run32.bind (run row30328Orientation.signs 3 0x3172b3a071a5))).map Grid.toRows)
private def box30328_30_gram816_run64 : Option (Grid 12) := box30328_30_gram816_run64Rows.map Grid.ofRows
private theorem box30328_30_gram816_run64_eq : (box30328_30_gram816_run32.bind (run row30328Orientation.signs 3 0x3172b3a071a5)) = box30328_30_gram816_run64 := by decide +kernel

private theorem box30328_30_gram816_run : box30328_30_gram815_left.bind (run row30328Orientation.signs 67 0x3172b3a071a5a372a17232a0713071a5a372a172317272a032a06370713071a5a372a1723172a07272a032a0713071a5a372a1723172a072b0526052b2a072a032a0713071a56572a372a1723172a072b052b2a072a032a071303172a07272a032a071a5b0a5a372a172a07272a032a071a5a372a172a07272a032a0a07272a0a37071203120) = box30328_30_gram816_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x3172b3a071a5a372a17232a0713071a5a372a172317272a032a06370713071a5a372a1723172a07272a032a0713071a5a372a1723172a072b0526052b2a072a032a0713071a56572a372a1723172a072b052b2a072a032a071303172a07272a032a071a5b0a5a372a172a07272a032a071a5a372a172a07272a032a0a07272a0a37071203120 box30328_30_gram816_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x3172b3a071a5a372a17232a0713071a5a372a172317272a032a06370713071a5a372a1723172a07272a032a0713071a5a372a1723172a072b0526052b2a072a032a0713071a5 box30328_30_gram816_run32_eq (box30328_30_gram816_run64_eq))

private def box30328_30_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram816_run64 0 0 5 7 (-140103213958555) false).map Grid.toRows)
private def box30328_30_gram816_left : Option (Grid 12) := box30328_30_gram816_leftRows.map Grid.ofRows
private theorem box30328_30_gram816_left_eq : splitChild? row30328Orientation.signs box30328_30_gram816_run64 0 0 5 7 (-140103213958555) false = box30328_30_gram816_left := by decide +kernel

private def box30328_30_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram816_run64 0 0 5 7 (-140103213958555) true).map Grid.toRows)
private def box30328_30_gram816_right : Option (Grid 12) := box30328_30_gram816_rightRows.map Grid.ofRows
private theorem box30328_30_gram816_right_eq : splitChild? row30328Orientation.signs box30328_30_gram816_run64 0 0 5 7 (-140103213958555) true = box30328_30_gram816_right := by decide +kernel

private def box30328_30_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram816_left.bind (run row30328Orientation.signs 32 0x7063605263b886536572653286a0b3a072a032a06370531063b8a8b7a3b753b7a2b5a0b5b2758673807387533172b0526052b3a0b2a072a032a0531063b853b7b3a7b2a7a0b571a5b0a5ba7586756572))).map Grid.toRows)
private def box30328_30_gram817_run0 : Option (Grid 12) := box30328_30_gram817_run0Rows.map Grid.ofRows
private theorem box30328_30_gram817_run0_eq : (box30328_30_gram816_left.bind (run row30328Orientation.signs 32 0x7063605263b886536572653286a0b3a072a032a06370531063b8a8b7a3b753b7a2b5a0b5b2758673807387533172b0526052b3a0b2a072a032a0531063b853b7b3a7b2a7a0b571a5b0a5ba7586756572)) = box30328_30_gram817_run0 := by decide +kernel

private def box30328_30_gram817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram817_run0.bind (run row30328Orientation.signs 8 0x7063605263b886536572653286a0b3a0))).map Grid.toRows)
private def box30328_30_gram817_run32 : Option (Grid 12) := box30328_30_gram817_run32Rows.map Grid.ofRows
private theorem box30328_30_gram817_run32_eq : (box30328_30_gram817_run0.bind (run row30328Orientation.signs 8 0x7063605263b886536572653286a0b3a0)) = box30328_30_gram817_run32 := by decide +kernel

private theorem box30328_30_gram817_run : box30328_30_gram816_left.bind (run row30328Orientation.signs 40 0x7063605263b886536572653286a0b3a072a032a06370531063b8a8b7a3b753b7a2b5a0b5b2758673807387533172b0526052b3a0b2a072a032a0531063b853b7b3a7b2a7a0b571a5b0a5ba7586756572) = box30328_30_gram817_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x7063605263b886536572653286a0b3a072a032a06370531063b8a8b7a3b753b7a2b5a0b5b2758673807387533172b0526052b3a0b2a072a032a0531063b853b7b3a7b2a7a0b571a5b0a5ba7586756572 box30328_30_gram817_run0_eq (box30328_30_gram817_run32_eq)

def box30328_30_gram817 : Tree 12 := .close 40 0x7063605263b886536572653286a0b3a072a032a06370531063b8a8b7a3b753b7a2b5a0b5b2758673807387533172b0526052b3a0b2a072a032a0531063b853b7b3a7b2a7a0b571a5b0a5ba7586756572
private theorem box30328_30_gram817_checked : box30328_30_gram817.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram816_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram817_run (by decide +kernel)

private def box30328_30_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram816_right.bind (run row30328Orientation.signs 29 0x763063b8b3a5607386536572a37263726072653272a032a0531063b8a3b753b731b7b3a7a2b5b3a5b1a571a5ba758675b275a175657271305310))).map Grid.toRows)
private def box30328_30_gram818_run0 : Option (Grid 12) := box30328_30_gram818_run0Rows.map Grid.ofRows
private theorem box30328_30_gram818_run0_eq : (box30328_30_gram816_right.bind (run row30328Orientation.signs 29 0x763063b8b3a5607386536572a37263726072653272a032a0531063b8a3b753b731b7b3a7a2b5b3a5b1a571a5ba758675b275a175657271305310)) = box30328_30_gram818_run0 := by decide +kernel

private theorem box30328_30_gram818_run : box30328_30_gram816_right.bind (run row30328Orientation.signs 29 0x763063b8b3a5607386536572a37263726072653272a032a0531063b8a3b753b731b7b3a7a2b5b3a5b1a571a5ba758675b275a175657271305310) = box30328_30_gram818_run0 :=
  box30328_30_gram818_run0_eq

def box30328_30_gram818 : Tree 12 := .close 29 0x763063b8b3a5607386536572a37263726072653272a032a0531063b8a3b753b731b7b3a7a2b5b3a5b1a571a5ba758675b275a175657271305310
private theorem box30328_30_gram818_checked : box30328_30_gram818.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram816_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram818_run (by decide +kernel)

def box30328_30_gram816 : Tree 12 := .split 67 0x3172b3a071a5a372a17232a0713071a5a372a172317272a032a06370713071a5a372a1723172a07272a032a0713071a5a372a1723172a072b0526052b2a072a032a0713071a56572a372a1723172a072b052b2a072a032a071303172a07272a032a071a5b0a5a372a172a07272a032a071a5a372a172a07272a032a0a07272a0a37071203120 5 7 (-140103213958555) box30328_30_gram817 box30328_30_gram818
private theorem box30328_30_gram816_checked : box30328_30_gram816.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram815_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram816_run box30328_30_gram816_left_eq box30328_30_gram816_right_eq box30328_30_gram817_checked box30328_30_gram818_checked

private def box30328_30_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram815_right.bind (run row30328Orientation.signs 23 0x763063b886b086a0b3a0a8b78073a672a372a072b0526052a8b087b0b2a072a0b2a7a0b5b0a5a073807365727230))).map Grid.toRows)
private def box30328_30_gram819_run0 : Option (Grid 12) := box30328_30_gram819_run0Rows.map Grid.ofRows
private theorem box30328_30_gram819_run0_eq : (box30328_30_gram815_right.bind (run row30328Orientation.signs 23 0x763063b886b086a0b3a0a8b78073a672a372a072b0526052a8b087b0b2a072a0b2a7a0b5b0a5a073807365727230)) = box30328_30_gram819_run0 := by decide +kernel

private theorem box30328_30_gram819_run : box30328_30_gram815_right.bind (run row30328Orientation.signs 23 0x763063b886b086a0b3a0a8b78073a672a372a072b0526052a8b087b0b2a072a0b2a7a0b5b0a5a073807365727230) = box30328_30_gram819_run0 :=
  box30328_30_gram819_run0_eq

def box30328_30_gram819 : Tree 12 := .close 23 0x763063b886b086a0b3a0a8b78073a672a372a072b0526052a8b087b0b2a072a0b2a7a0b5b0a5a073807365727230
private theorem box30328_30_gram819_checked : box30328_30_gram819.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram815_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram819_run (by decide +kernel)

def box30328_30_gram815 : Tree 12 := .split 3 0xa120b0522150 0 7 (130922616308685) box30328_30_gram816 box30328_30_gram819
private theorem box30328_30_gram815_checked : box30328_30_gram815.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram814_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram815_run box30328_30_gram815_left_eq box30328_30_gram815_right_eq box30328_30_gram816_checked box30328_30_gram819_checked

private def box30328_30_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram814_right.bind (run row30328Orientation.signs 32 0x70636052637063b865878675607387b0b3a0873063b8a0b580736572a372b052805287b065a0b3a0b2a072a032a063708250823082b6a2b58073a372605287b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a6726572a372b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052))).map Grid.toRows)
private def box30328_30_gram820_run0 : Option (Grid 12) := box30328_30_gram820_run0Rows.map Grid.ofRows
private theorem box30328_30_gram820_run0_eq : (box30328_30_gram814_right.bind (run row30328Orientation.signs 32 0x70636052637063b865878675607387b0b3a0873063b8a0b580736572a372b052805287b065a0b3a0b2a072a032a063708250823082b6a2b58073a372605287b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a6726572a372b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052)) = box30328_30_gram820_run0 := by decide +kernel

private def box30328_30_gram820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram820_run0.bind (run row30328Orientation.signs 23 0x70636052637063b865878675607387b0b3a0873063b8a0b580736572a372b052805287b065a0b3a0b2a072a032a0))).map Grid.toRows)
private def box30328_30_gram820_run32 : Option (Grid 12) := box30328_30_gram820_run32Rows.map Grid.ofRows
private theorem box30328_30_gram820_run32_eq : (box30328_30_gram820_run0.bind (run row30328Orientation.signs 23 0x70636052637063b865878675607387b0b3a0873063b8a0b580736572a372b052805287b065a0b3a0b2a072a032a0)) = box30328_30_gram820_run32 := by decide +kernel

private theorem box30328_30_gram820_run : box30328_30_gram814_right.bind (run row30328Orientation.signs 55 0x70636052637063b865878675607387b0b3a0873063b8a0b580736572a372b052805287b065a0b3a0b2a072a032a063708250823082b6a2b58073a372605287b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a6726572a372b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052) = box30328_30_gram820_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x70636052637063b865878675607387b0b3a0873063b8a0b580736572a372b052805287b065a0b3a0b2a072a032a063708250823082b6a2b58073a372605287b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a6726572a372b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052 box30328_30_gram820_run0_eq (box30328_30_gram820_run32_eq)

def box30328_30_gram820 : Tree 12 := .close 55 0x70636052637063b865878675607387b0b3a0873063b8a0b580736572a372b052805287b065a0b3a0b2a072a032a063708250823082b6a2b58073a372605287b086a0b2a072a032a0a8b7a2b5a0b5b0a58073a6726572a372b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052
private theorem box30328_30_gram820_checked : box30328_30_gram820.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram814_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram820_run (by decide +kernel)

def box30328_30_gram814 : Tree 12 := .split 11 0x657272a0b2a6a0b58073a67265a7b3a7b0a787b5ba75 0 5 (153377337276481) box30328_30_gram815 box30328_30_gram820
private theorem box30328_30_gram814_checked : box30328_30_gram814.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram810_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram814_run box30328_30_gram814_left_eq box30328_30_gram814_right_eq box30328_30_gram815_checked box30328_30_gram820_checked

def box30328_30_gram810 : Tree 12 := .split 2 0x63723270 5 7 (-150019060492472) box30328_30_gram811 box30328_30_gram814
private theorem box30328_30_gram810_checked : box30328_30_gram810.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram809_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram810_run box30328_30_gram810_left_eq box30328_30_gram810_right_eq box30328_30_gram811_checked box30328_30_gram814_checked

private def box30328_30_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram809_right.bind (run row30328Orientation.signs 32 0xa680a8708760a850a830873080b6b07680736073605286a0a83063b880b6b376b076b0a5876586a065a06370a873807360a2a6726572a3726372a062605287b03270a85072a6b0a5a0738073a6726572a0727230))).map Grid.toRows)
private def box30328_30_gram821_run0 : Option (Grid 12) := box30328_30_gram821_run0Rows.map Grid.ofRows
private theorem box30328_30_gram821_run0_eq : (box30328_30_gram809_right.bind (run row30328Orientation.signs 32 0xa680a8708760a850a830873080b6b07680736073605286a0a83063b880b6b376b076b0a5876586a065a06370a873807360a2a6726572a3726372a062605287b03270a85072a6b0a5a0738073a6726572a0727230)) = box30328_30_gram821_run0 := by decide +kernel

private def box30328_30_gram821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram821_run0.bind (run row30328Orientation.signs 10 0xa680a8708760a850a830873080b6b07680736073))).map Grid.toRows)
private def box30328_30_gram821_run32 : Option (Grid 12) := box30328_30_gram821_run32Rows.map Grid.ofRows
private theorem box30328_30_gram821_run32_eq : (box30328_30_gram821_run0.bind (run row30328Orientation.signs 10 0xa680a8708760a850a830873080b6b07680736073)) = box30328_30_gram821_run32 := by decide +kernel

private theorem box30328_30_gram821_run : box30328_30_gram809_right.bind (run row30328Orientation.signs 42 0xa680a8708760a850a830873080b6b07680736073605286a0a83063b880b6b376b076b0a5876586a065a06370a873807360a2a6726572a3726372a062605287b03270a85072a6b0a5a0738073a6726572a0727230) = box30328_30_gram821_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0xa680a8708760a850a830873080b6b07680736073605286a0a83063b880b6b376b076b0a5876586a065a06370a873807360a2a6726572a3726372a062605287b03270a85072a6b0a5a0738073a6726572a0727230 box30328_30_gram821_run0_eq (box30328_30_gram821_run32_eq)

def box30328_30_gram821 : Tree 12 := .close 42 0xa680a8708760a850a830873080b6b07680736073605286a0a83063b880b6b376b076b0a5876586a065a06370a873807360a2a6726572a3726372a062605287b03270a85072a6b0a5a0738073a6726572a0727230
private theorem box30328_30_gram821_checked : box30328_30_gram821.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram809_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram821_run (by decide +kernel)

def box30328_30_gram809 : Tree 12 := .split 0 0x0 0 7 (142149976792583) box30328_30_gram810 box30328_30_gram821
theorem box30328_30_gram809_checked : box30328_30_gram809.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram785_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram809_run box30328_30_gram809_left_eq box30328_30_gram809_right_eq box30328_30_gram810_checked box30328_30_gram821_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
