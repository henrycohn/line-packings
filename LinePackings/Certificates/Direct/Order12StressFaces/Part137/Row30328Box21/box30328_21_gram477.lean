module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_21_gram477_run : box30328_21_gram459_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram459_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram459_right

private def box30328_21_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram459_right 0 0 0 7 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram477_left : Option (Grid 12) := box30328_21_gram477_leftRows.map Grid.ofRows
private theorem box30328_21_gram477_left_eq : splitChild? row30328Orientation.signs box30328_21_gram459_right 0 0 0 7 (139263774643868) false = box30328_21_gram477_left := by decide +kernel

private def box30328_21_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram459_right 0 0 0 7 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram477_right : Option (Grid 12) := box30328_21_gram477_rightRows.map Grid.ofRows
private theorem box30328_21_gram477_right_eq : splitChild? row30328Orientation.signs box30328_21_gram459_right 0 0 0 7 (139263774643868) true = box30328_21_gram477_right := by decide +kernel

private def box30328_21_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram477_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_21_gram478_run0 : Option (Grid 12) := box30328_21_gram478_run0Rows.map Grid.ofRows
private theorem box30328_21_gram478_run0_eq : (box30328_21_gram477_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_21_gram478_run0 := by decide +kernel

private theorem box30328_21_gram478_run : box30328_21_gram477_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_21_gram478_run0 :=
  box30328_21_gram478_run0_eq

private def box30328_21_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram478_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram478_left : Option (Grid 12) := box30328_21_gram478_leftRows.map Grid.ofRows
private theorem box30328_21_gram478_left_eq : splitChild? row30328Orientation.signs box30328_21_gram478_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram478_left := by decide +kernel

private def box30328_21_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram478_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram478_right : Option (Grid 12) := box30328_21_gram478_rightRows.map Grid.ofRows
private theorem box30328_21_gram478_right_eq : splitChild? row30328Orientation.signs box30328_21_gram478_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram478_right := by decide +kernel

private def box30328_21_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram478_left.bind (run row30328Orientation.signs 19 0xa0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a0a0b5b2a5b0a5ba75b075))).map Grid.toRows)
private def box30328_21_gram479_run0 : Option (Grid 12) := box30328_21_gram479_run0Rows.map Grid.ofRows
private theorem box30328_21_gram479_run0_eq : (box30328_21_gram478_left.bind (run row30328Orientation.signs 19 0xa0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a0a0b5b2a5b0a5ba75b075)) = box30328_21_gram479_run0 := by decide +kernel

private theorem box30328_21_gram479_run : box30328_21_gram478_left.bind (run row30328Orientation.signs 19 0xa0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a0a0b5b2a5b0a5ba75b075) = box30328_21_gram479_run0 :=
  box30328_21_gram479_run0_eq

private def box30328_21_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram479_run0 0 0 0 5 (150695091889019) false).map Grid.toRows)
private def box30328_21_gram479_left : Option (Grid 12) := box30328_21_gram479_leftRows.map Grid.ofRows
private theorem box30328_21_gram479_left_eq : splitChild? row30328Orientation.signs box30328_21_gram479_run0 0 0 0 5 (150695091889019) false = box30328_21_gram479_left := by decide +kernel

private def box30328_21_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram479_run0 0 0 0 5 (150695091889019) true).map Grid.toRows)
private def box30328_21_gram479_right : Option (Grid 12) := box30328_21_gram479_rightRows.map Grid.ofRows
private theorem box30328_21_gram479_right_eq : splitChild? row30328Orientation.signs box30328_21_gram479_run0 0 0 0 5 (150695091889019) true = box30328_21_gram479_right := by decide +kernel

private def box30328_21_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram479_left.bind (run row30328Orientation.signs 27 0xa3b753b73172b3a032a0a3b7b3a0a3b7b3a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a03120a0b5a372b052b2a072a032a02150))).map Grid.toRows)
private def box30328_21_gram480_run0 : Option (Grid 12) := box30328_21_gram480_run0Rows.map Grid.ofRows
private theorem box30328_21_gram480_run0_eq : (box30328_21_gram479_left.bind (run row30328Orientation.signs 27 0xa3b753b73172b3a032a0a3b7b3a0a3b7b3a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a03120a0b5a372b052b2a072a032a02150)) = box30328_21_gram480_run0 := by decide +kernel

private theorem box30328_21_gram480_run : box30328_21_gram479_left.bind (run row30328Orientation.signs 27 0xa3b753b73172b3a032a0a3b7b3a0a3b7b3a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a03120a0b5a372b052b2a072a032a02150) = box30328_21_gram480_run0 :=
  box30328_21_gram480_run0_eq

private def box30328_21_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram480_run0 0 0 0 7 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram480_left : Option (Grid 12) := box30328_21_gram480_leftRows.map Grid.ofRows
private theorem box30328_21_gram480_left_eq : splitChild? row30328Orientation.signs box30328_21_gram480_run0 0 0 0 7 (127832457398717) false = box30328_21_gram480_left := by decide +kernel

private def box30328_21_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram480_run0 0 0 0 7 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram480_right : Option (Grid 12) := box30328_21_gram480_rightRows.map Grid.ofRows
private theorem box30328_21_gram480_right_eq : splitChild? row30328Orientation.signs box30328_21_gram480_run0 0 0 0 7 (127832457398717) true = box30328_21_gram480_right := by decide +kernel

private def box30328_21_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram480_left.bind (run row30328Orientation.signs 27 0x6073605263b8658386a063b8a853a3726372a8b086a0a8b78073a85387535310321053b76052b37031707130b073a6726572317272a0))).map Grid.toRows)
private def box30328_21_gram481_run0 : Option (Grid 12) := box30328_21_gram481_run0Rows.map Grid.ofRows
private theorem box30328_21_gram481_run0_eq : (box30328_21_gram480_left.bind (run row30328Orientation.signs 27 0x6073605263b8658386a063b8a853a3726372a8b086a0a8b78073a85387535310321053b76052b37031707130b073a6726572317272a0)) = box30328_21_gram481_run0 := by decide +kernel

private theorem box30328_21_gram481_run : box30328_21_gram480_left.bind (run row30328Orientation.signs 27 0x6073605263b8658386a063b8a853a3726372a8b086a0a8b78073a85387535310321053b76052b37031707130b073a6726572317272a0) = box30328_21_gram481_run0 :=
  box30328_21_gram481_run0_eq

def box30328_21_gram481 : Tree 12 := .close 27 0x6073605263b8658386a063b8a853a3726372a8b086a0a8b78073a85387535310321053b76052b37031707130b073a6726572317272a0
private theorem box30328_21_gram481_checked : box30328_21_gram481.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram480_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram481_run (by decide +kernel)

private def box30328_21_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram480_right.bind (run row30328Orientation.signs 32 0x80b6b08680736073605287b086b086a063b880b680736572a072b052605287b086a0b2a072a0b3706370a8b7b2a7b0a5a0738073a8538753a6726572a3726072b3a0725072305310))).map Grid.toRows)
private def box30328_21_gram482_run0 : Option (Grid 12) := box30328_21_gram482_run0Rows.map Grid.ofRows
private theorem box30328_21_gram482_run0_eq : (box30328_21_gram480_right.bind (run row30328Orientation.signs 32 0x80b6b08680736073605287b086b086a063b880b680736572a072b052605287b086a0b2a072a0b3706370a8b7b2a7b0a5a0738073a8538753a6726572a3726072b3a0725072305310)) = box30328_21_gram482_run0 := by decide +kernel

private def box30328_21_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram482_run0.bind (run row30328Orientation.signs 4 0x80b6b08680736073))).map Grid.toRows)
private def box30328_21_gram482_run32 : Option (Grid 12) := box30328_21_gram482_run32Rows.map Grid.ofRows
private theorem box30328_21_gram482_run32_eq : (box30328_21_gram482_run0.bind (run row30328Orientation.signs 4 0x80b6b08680736073)) = box30328_21_gram482_run32 := by decide +kernel

private theorem box30328_21_gram482_run : box30328_21_gram480_right.bind (run row30328Orientation.signs 36 0x80b6b08680736073605287b086b086a063b880b680736572a072b052605287b086a0b2a072a0b3706370a8b7b2a7b0a5a0738073a8538753a6726572a3726072b3a0725072305310) = box30328_21_gram482_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x80b6b08680736073605287b086b086a063b880b680736572a072b052605287b086a0b2a072a0b3706370a8b7b2a7b0a5a0738073a8538753a6726572a3726072b3a0725072305310 box30328_21_gram482_run0_eq (box30328_21_gram482_run32_eq)

def box30328_21_gram482 : Tree 12 := .close 36 0x80b6b08680736073605287b086b086a063b880b680736572a072b052605287b086a0b2a072a0b3706370a8b7b2a7b0a5a0738073a8538753a6726572a3726072b3a0725072305310
private theorem box30328_21_gram482_checked : box30328_21_gram482.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram480_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram482_run (by decide +kernel)

def box30328_21_gram480 : Tree 12 := .split 27 0xa3b753b73172b3a032a0a3b7b3a0a3b7b3a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a03120a0b5a372b052b2a072a032a02150 0 7 (127832457398717) box30328_21_gram481 box30328_21_gram482
private theorem box30328_21_gram480_checked : box30328_21_gram480.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram479_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram480_run box30328_21_gram480_left_eq box30328_21_gram480_right_eq box30328_21_gram481_checked box30328_21_gram482_checked

private def box30328_21_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram479_right.bind (run row30328Orientation.signs 32 0x87628760726082508730763063b880b68276807360737263865360528732653287b0b3a032a063708730531063b853b782b680b66572a3723172605286a0b3a032a0a2b572b5a0b571a58073a853a6726572a372b0526052a8b087b065a0b2a032a05310a8b753b772b5a0b5827380736572a3723172b052605287b0a1b0b3a0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a0725071502150))).map Grid.toRows)
private def box30328_21_gram483_run0 : Option (Grid 12) := box30328_21_gram483_run0Rows.map Grid.ofRows
private theorem box30328_21_gram483_run0_eq : (box30328_21_gram479_right.bind (run row30328Orientation.signs 32 0x87628760726082508730763063b880b68276807360737263865360528732653287b0b3a032a063708730531063b853b782b680b66572a3723172605286a0b3a032a0a2b572b5a0b571a58073a853a6726572a372b0526052a8b087b065a0b2a032a05310a8b753b772b5a0b5827380736572a3723172b052605287b0a1b0b3a0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a0725071502150)) = box30328_21_gram483_run0 := by decide +kernel

private def box30328_21_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram483_run0.bind (run row30328Orientation.signs 32 0x87628760726082508730763063b880b68276807360737263865360528732653287b0b3a032a063708730531063b853b782b680b66572a3723172605286a0b3a032a0a2b572b5a0b571a58073a853a6726572a372b0526052a8b087b065a0))).map Grid.toRows)
private def box30328_21_gram483_run32 : Option (Grid 12) := box30328_21_gram483_run32Rows.map Grid.ofRows
private theorem box30328_21_gram483_run32_eq : (box30328_21_gram483_run0.bind (run row30328Orientation.signs 32 0x87628760726082508730763063b880b68276807360737263865360528732653287b0b3a032a063708730531063b853b782b680b66572a3723172605286a0b3a032a0a2b572b5a0b571a58073a853a6726572a372b0526052a8b087b065a0)) = box30328_21_gram483_run32 := by decide +kernel

private def box30328_21_gram483_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram483_run32.bind (run row30328Orientation.signs 15 0x87628760726082508730763063b880b68276807360737263865360528732))).map Grid.toRows)
private def box30328_21_gram483_run64 : Option (Grid 12) := box30328_21_gram483_run64Rows.map Grid.ofRows
private theorem box30328_21_gram483_run64_eq : (box30328_21_gram483_run32.bind (run row30328Orientation.signs 15 0x87628760726082508730763063b880b68276807360737263865360528732)) = box30328_21_gram483_run64 := by decide +kernel

private theorem box30328_21_gram483_run : box30328_21_gram479_right.bind (run row30328Orientation.signs 79 0x87628760726082508730763063b880b68276807360737263865360528732653287b0b3a032a063708730531063b853b782b680b66572a3723172605286a0b3a032a0a2b572b5a0b571a58073a853a6726572a372b0526052a8b087b065a0b2a032a05310a8b753b772b5a0b5827380736572a3723172b052605287b0a1b0b3a0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a0725071502150) = box30328_21_gram483_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x87628760726082508730763063b880b68276807360737263865360528732653287b0b3a032a063708730531063b853b782b680b66572a3723172605286a0b3a032a0a2b572b5a0b571a58073a853a6726572a372b0526052a8b087b065a0b2a032a05310a8b753b772b5a0b5827380736572a3723172b052605287b0a1b0b3a0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a0725071502150 box30328_21_gram483_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x87628760726082508730763063b880b68276807360737263865360528732653287b0b3a032a063708730531063b853b782b680b66572a3723172605286a0b3a032a0a2b572b5a0b571a58073a853a6726572a372b0526052a8b087b065a0 box30328_21_gram483_run32_eq (box30328_21_gram483_run64_eq))

def box30328_21_gram483 : Tree 12 := .close 79 0x87628760726082508730763063b880b68276807360737263865360528732653287b0b3a032a063708730531063b853b782b680b66572a3723172605286a0b3a032a0a2b572b5a0b571a58073a853a6726572a372b0526052a8b087b065a0b2a032a05310a8b753b772b5a0b5827380736572a3723172b052605287b0a1b0b3a0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a0725071502150
private theorem box30328_21_gram483_checked : box30328_21_gram483.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram479_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram483_run (by decide +kernel)

def box30328_21_gram479 : Tree 12 := .split 19 0xa0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a0a0b5b2a5b0a5ba75b075 0 5 (150695091889019) box30328_21_gram480 box30328_21_gram483
private theorem box30328_21_gram479_checked : box30328_21_gram479.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram478_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram479_run box30328_21_gram479_left_eq box30328_21_gram479_right_eq box30328_21_gram480_checked box30328_21_gram483_checked

private def box30328_21_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram478_right.bind (run row30328Orientation.signs 6 0x65a7b3a787b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram484_run0 : Option (Grid 12) := box30328_21_gram484_run0Rows.map Grid.ofRows
private theorem box30328_21_gram484_run0_eq : (box30328_21_gram478_right.bind (run row30328Orientation.signs 6 0x65a7b3a787b5a0b5b2a5ba75)) = box30328_21_gram484_run0 := by decide +kernel

private theorem box30328_21_gram484_run : box30328_21_gram478_right.bind (run row30328Orientation.signs 6 0x65a7b3a787b5a0b5b2a5ba75) = box30328_21_gram484_run0 :=
  box30328_21_gram484_run0_eq

private def box30328_21_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram484_run0 0 0 0 5 (150695091889019) false).map Grid.toRows)
private def box30328_21_gram484_left : Option (Grid 12) := box30328_21_gram484_leftRows.map Grid.ofRows
private theorem box30328_21_gram484_left_eq : splitChild? row30328Orientation.signs box30328_21_gram484_run0 0 0 0 5 (150695091889019) false = box30328_21_gram484_left := by decide +kernel

private def box30328_21_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram484_run0 0 0 0 5 (150695091889019) true).map Grid.toRows)
private def box30328_21_gram484_right : Option (Grid 12) := box30328_21_gram484_rightRows.map Grid.ofRows
private theorem box30328_21_gram484_right_eq : splitChild? row30328Orientation.signs box30328_21_gram484_run0 0 0 0 5 (150695091889019) true = box30328_21_gram484_right := by decide +kernel

private def box30328_21_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram484_left.bind (run row30328Orientation.signs 7 0xa0b5b05272a0b2a6a0b5b0522150))).map Grid.toRows)
private def box30328_21_gram485_run0 : Option (Grid 12) := box30328_21_gram485_run0Rows.map Grid.ofRows
private theorem box30328_21_gram485_run0_eq : (box30328_21_gram484_left.bind (run row30328Orientation.signs 7 0xa0b5b05272a0b2a6a0b5b0522150)) = box30328_21_gram485_run0 := by decide +kernel

private theorem box30328_21_gram485_run : box30328_21_gram484_left.bind (run row30328Orientation.signs 7 0xa0b5b05272a0b2a6a0b5b0522150) = box30328_21_gram485_run0 :=
  box30328_21_gram485_run0_eq

private def box30328_21_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram485_run0 0 0 0 7 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram485_left : Option (Grid 12) := box30328_21_gram485_leftRows.map Grid.ofRows
private theorem box30328_21_gram485_left_eq : splitChild? row30328Orientation.signs box30328_21_gram485_run0 0 0 0 7 (127832457398717) false = box30328_21_gram485_left := by decide +kernel

private def box30328_21_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram485_run0 0 0 0 7 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram485_right : Option (Grid 12) := box30328_21_gram485_rightRows.map Grid.ofRows
private theorem box30328_21_gram485_right_eq : splitChild? row30328Orientation.signs box30328_21_gram485_run0 0 0 0 7 (127832457398717) true = box30328_21_gram485_right := by decide +kernel

private def box30328_21_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram485_left.bind (run row30328Orientation.signs 32 0x763063b860738653637260726532b370b3105310321063b853b7b3a5b1a58675b0736572a372b3a072a032a031705310a2b571a5b275a372a1723172a072b052b27172a032a071a5a372a172a07272a071203120))).map Grid.toRows)
private def box30328_21_gram486_run0 : Option (Grid 12) := box30328_21_gram486_run0Rows.map Grid.ofRows
private theorem box30328_21_gram486_run0_eq : (box30328_21_gram485_left.bind (run row30328Orientation.signs 32 0x763063b860738653637260726532b370b3105310321063b853b7b3a5b1a58675b0736572a372b3a072a032a031705310a2b571a5b275a372a1723172a072b052b27172a032a071a5a372a172a07272a071203120)) = box30328_21_gram486_run0 := by decide +kernel

private def box30328_21_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram486_run0.bind (run row30328Orientation.signs 10 0x763063b860738653637260726532b370b3105310))).map Grid.toRows)
private def box30328_21_gram486_run32 : Option (Grid 12) := box30328_21_gram486_run32Rows.map Grid.ofRows
private theorem box30328_21_gram486_run32_eq : (box30328_21_gram486_run0.bind (run row30328Orientation.signs 10 0x763063b860738653637260726532b370b3105310)) = box30328_21_gram486_run32 := by decide +kernel

private theorem box30328_21_gram486_run : box30328_21_gram485_left.bind (run row30328Orientation.signs 42 0x763063b860738653637260726532b370b3105310321063b853b7b3a5b1a58675b0736572a372b3a072a032a031705310a2b571a5b275a372a1723172a072b052b27172a032a071a5a372a172a07272a071203120) = box30328_21_gram486_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x763063b860738653637260726532b370b3105310321063b853b7b3a5b1a58675b0736572a372b3a072a032a031705310a2b571a5b275a372a1723172a072b052b27172a032a071a5a372a172a07272a071203120 box30328_21_gram486_run0_eq (box30328_21_gram486_run32_eq)

def box30328_21_gram486 : Tree 12 := .close 42 0x763063b860738653637260726532b370b3105310321063b853b7b3a5b1a58675b0736572a372b3a072a032a031705310a2b571a5b275a372a1723172a072b052b27172a032a071a5a372a172a07272a071203120
private theorem box30328_21_gram486_checked : box30328_21_gram486.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram485_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram486_run (by decide +kernel)

private def box30328_21_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram485_right.bind (run row30328Orientation.signs 32 0x876565838763637287327632653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052b3a0b2a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b2a7b0a7a0738073a072327072303120))).map Grid.toRows)
private def box30328_21_gram487_run0 : Option (Grid 12) := box30328_21_gram487_run0Rows.map Grid.ofRows
private theorem box30328_21_gram487_run0_eq : (box30328_21_gram485_right.bind (run row30328Orientation.signs 32 0x876565838763637287327632653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052b3a0b2a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b2a7b0a7a0738073a072327072303120)) = box30328_21_gram487_run0 := by decide +kernel

private def box30328_21_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram487_run0.bind (run row30328Orientation.signs 15 0x876565838763637287327632653272a032a087308230531063b853b782b6))).map Grid.toRows)
private def box30328_21_gram487_run32 : Option (Grid 12) := box30328_21_gram487_run32Rows.map Grid.ofRows
private theorem box30328_21_gram487_run32_eq : (box30328_21_gram487_run0.bind (run row30328Orientation.signs 15 0x876565838763637287327632653272a032a087308230531063b853b782b6)) = box30328_21_gram487_run32 := by decide +kernel

private theorem box30328_21_gram487_run : box30328_21_gram485_right.bind (run row30328Orientation.signs 47 0x876565838763637287327632653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052b3a0b2a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b2a7b0a7a0738073a072327072303120) = box30328_21_gram487_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x876565838763637287327632653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052b3a0b2a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b2a7b0a7a0738073a072327072303120 box30328_21_gram487_run0_eq (box30328_21_gram487_run32_eq)

def box30328_21_gram487 : Tree 12 := .close 47 0x876565838763637287327632653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052b3a0b2a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b2a7b0a7a0738073a072327072303120
private theorem box30328_21_gram487_checked : box30328_21_gram487.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram485_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram487_run (by decide +kernel)

def box30328_21_gram485 : Tree 12 := .split 7 0xa0b5b05272a0b2a6a0b5b0522150 0 7 (127832457398717) box30328_21_gram486 box30328_21_gram487
private theorem box30328_21_gram485_checked : box30328_21_gram485.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram484_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram485_run box30328_21_gram485_left_eq box30328_21_gram485_right_eq box30328_21_gram486_checked box30328_21_gram487_checked

private def box30328_21_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram484_right.bind (run row30328Orientation.signs 32 0xa8b7a3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a0a3b7a0b5b1a5b052a1b0b3a0b2a0a3b7a2b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_21_gram488_run0 : Option (Grid 12) := box30328_21_gram488_run0Rows.map Grid.ofRows
private theorem box30328_21_gram488_run0_eq : (box30328_21_gram484_right.bind (run row30328Orientation.signs 32 0xa8b7a3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a0a3b7a0b5b1a5b052a1b0b3a0b2a0a3b7a2b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150)) = box30328_21_gram488_run0 := by decide +kernel

private def box30328_21_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram488_run0.bind (run row30328Orientation.signs 32 0xa8b7a3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a0a3b7a0b5b1a5b052a1b0b3a0b2a0a3b7a2b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5))).map Grid.toRows)
private def box30328_21_gram488_run32 : Option (Grid 12) := box30328_21_gram488_run32Rows.map Grid.ofRows
private theorem box30328_21_gram488_run32_eq : (box30328_21_gram488_run0.bind (run row30328Orientation.signs 32 0xa8b7a3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a0a3b7a0b5b1a5b052a1b0b3a0b2a0a3b7a2b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5)) = box30328_21_gram488_run32 := by decide +kernel

private def box30328_21_gram488_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram488_run32.bind (run row30328Orientation.signs 32 0xa8b7a3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b073b052))).map Grid.toRows)
private def box30328_21_gram488_run64 : Option (Grid 12) := box30328_21_gram488_run64Rows.map Grid.ofRows
private theorem box30328_21_gram488_run64_eq : (box30328_21_gram488_run32.bind (run row30328Orientation.signs 32 0xa8b7a3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b073b052)) = box30328_21_gram488_run64 := by decide +kernel

private def box30328_21_gram488_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram488_run64.bind (run row30328Orientation.signs 2 0xa8b7a3b7))).map Grid.toRows)
private def box30328_21_gram488_run96 : Option (Grid 12) := box30328_21_gram488_run96Rows.map Grid.ofRows
private theorem box30328_21_gram488_run96_eq : (box30328_21_gram488_run64.bind (run row30328Orientation.signs 2 0xa8b7a3b7)) = box30328_21_gram488_run96 := by decide +kernel

private theorem box30328_21_gram488_run : box30328_21_gram484_right.bind (run row30328Orientation.signs 98 0xa8b7a3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a0a3b7a0b5b1a5b052a1b0b3a0b2a0a3b7a2b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150) = box30328_21_gram488_run96 :=
  run_from_eq row30328Orientation.signs 32 66 0xa8b7a3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a0a3b7a0b5b1a5b052a1b0b3a0b2a0a3b7a2b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150 box30328_21_gram488_run0_eq (run_from_eq row30328Orientation.signs 32 34 0xa8b7a3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a0a3b7a0b5b1a5b052a1b0b3a0b2a0a3b7a2b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5 box30328_21_gram488_run32_eq (run_from_eq row30328Orientation.signs 32 2 0xa8b7a3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b073b052 box30328_21_gram488_run64_eq (box30328_21_gram488_run96_eq)))

private def box30328_21_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram488_run96 0 0 0 7 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram488_left : Option (Grid 12) := box30328_21_gram488_leftRows.map Grid.ofRows
private theorem box30328_21_gram488_left_eq : splitChild? row30328Orientation.signs box30328_21_gram488_run96 0 0 0 7 (127832457398717) false = box30328_21_gram488_left := by decide +kernel

private def box30328_21_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram488_run96 0 0 0 7 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram488_right : Option (Grid 12) := box30328_21_gram488_rightRows.map Grid.ofRows
private theorem box30328_21_gram488_right_eq : splitChild? row30328Orientation.signs box30328_21_gram488_run96 0 0 0 7 (127832457398717) true = box30328_21_gram488_right := by decide +kernel

private def box30328_21_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram488_left.bind (run row30328Orientation.signs 31 0x807387628052763263b882b687658673825365726372b3a072a032a0531063b853a7a2b58675b275876582a3a8536572a372a07272a03170823071305310))).map Grid.toRows)
private def box30328_21_gram489_run0 : Option (Grid 12) := box30328_21_gram489_run0Rows.map Grid.ofRows
private theorem box30328_21_gram489_run0_eq : (box30328_21_gram488_left.bind (run row30328Orientation.signs 31 0x807387628052763263b882b687658673825365726372b3a072a032a0531063b853a7a2b58675b275876582a3a8536572a372a07272a03170823071305310)) = box30328_21_gram489_run0 := by decide +kernel

private theorem box30328_21_gram489_run : box30328_21_gram488_left.bind (run row30328Orientation.signs 31 0x807387628052763263b882b687658673825365726372b3a072a032a0531063b853a7a2b58675b275876582a3a8536572a372a07272a03170823071305310) = box30328_21_gram489_run0 :=
  box30328_21_gram489_run0_eq

def box30328_21_gram489 : Tree 12 := .close 31 0x807387628052763263b882b687658673825365726372b3a072a032a0531063b853a7a2b58675b275876582a3a8536572a372a07272a03170823071305310
private theorem box30328_21_gram489_checked : box30328_21_gram489.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram488_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram489_run (by decide +kernel)

private def box30328_21_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram488_right.bind (run row30328Orientation.signs 32 0x807387628052763286b086a072a032a063b882b6a2b5b0a5b27580738253a372a072b0526052a8b087b086a065a0b3a0b2a072a032a082305310a8b753b7b2a7a2b5a0b5b0a5a0738073a8538753a6726572a37231726072b052b3a0b2a072a032a072305310))).map Grid.toRows)
private def box30328_21_gram490_run0 : Option (Grid 12) := box30328_21_gram490_run0Rows.map Grid.ofRows
private theorem box30328_21_gram490_run0_eq : (box30328_21_gram488_right.bind (run row30328Orientation.signs 32 0x807387628052763286b086a072a032a063b882b6a2b5b0a5b27580738253a372a072b0526052a8b087b086a065a0b3a0b2a072a032a082305310a8b753b7b2a7a2b5a0b5b0a5a0738073a8538753a6726572a37231726072b052b3a0b2a072a032a072305310)) = box30328_21_gram490_run0 := by decide +kernel

private def box30328_21_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram490_run0.bind (run row30328Orientation.signs 19 0x807387628052763286b086a072a032a063b882b6a2b5b0a5b27580738253a372a072b0526052))).map Grid.toRows)
private def box30328_21_gram490_run32 : Option (Grid 12) := box30328_21_gram490_run32Rows.map Grid.ofRows
private theorem box30328_21_gram490_run32_eq : (box30328_21_gram490_run0.bind (run row30328Orientation.signs 19 0x807387628052763286b086a072a032a063b882b6a2b5b0a5b27580738253a372a072b0526052)) = box30328_21_gram490_run32 := by decide +kernel

private theorem box30328_21_gram490_run : box30328_21_gram488_right.bind (run row30328Orientation.signs 51 0x807387628052763286b086a072a032a063b882b6a2b5b0a5b27580738253a372a072b0526052a8b087b086a065a0b3a0b2a072a032a082305310a8b753b7b2a7a2b5a0b5b0a5a0738073a8538753a6726572a37231726072b052b3a0b2a072a032a072305310) = box30328_21_gram490_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x807387628052763286b086a072a032a063b882b6a2b5b0a5b27580738253a372a072b0526052a8b087b086a065a0b3a0b2a072a032a082305310a8b753b7b2a7a2b5a0b5b0a5a0738073a8538753a6726572a37231726072b052b3a0b2a072a032a072305310 box30328_21_gram490_run0_eq (box30328_21_gram490_run32_eq)

def box30328_21_gram490 : Tree 12 := .close 51 0x807387628052763286b086a072a032a063b882b6a2b5b0a5b27580738253a372a072b0526052a8b087b086a065a0b3a0b2a072a032a082305310a8b753b7b2a7a2b5a0b5b0a5a0738073a8538753a6726572a37231726072b052b3a0b2a072a032a072305310
private theorem box30328_21_gram490_checked : box30328_21_gram490.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram488_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram490_run (by decide +kernel)

def box30328_21_gram488 : Tree 12 := .split 98 0xa8b7a3b753b7a2b5a0b571a5b0733172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a0a3b7a0b5b1a5b052a1b0b3a0b2a0a3b7a2b5b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150 0 7 (127832457398717) box30328_21_gram489 box30328_21_gram490
private theorem box30328_21_gram488_checked : box30328_21_gram488.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram484_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram488_run box30328_21_gram488_left_eq box30328_21_gram488_right_eq box30328_21_gram489_checked box30328_21_gram490_checked

def box30328_21_gram484 : Tree 12 := .split 6 0x65a7b3a787b5a0b5b2a5ba75 0 5 (150695091889019) box30328_21_gram485 box30328_21_gram488
private theorem box30328_21_gram484_checked : box30328_21_gram484.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram478_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram484_run box30328_21_gram484_left_eq box30328_21_gram484_right_eq box30328_21_gram485_checked box30328_21_gram488_checked

def box30328_21_gram478 : Tree 12 := .split 2 0x63723270 5 7 (-144809477712410) box30328_21_gram479 box30328_21_gram484
private theorem box30328_21_gram478_checked : box30328_21_gram478.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram477_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram478_run box30328_21_gram478_left_eq box30328_21_gram478_right_eq box30328_21_gram479_checked box30328_21_gram484_checked

private def box30328_21_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram477_right.bind (run row30328Orientation.signs 13 0xb0766572a07272a0a0726052a85072a6a0738073a67265727230))).map Grid.toRows)
private def box30328_21_gram491_run0 : Option (Grid 12) := box30328_21_gram491_run0Rows.map Grid.ofRows
private theorem box30328_21_gram491_run0_eq : (box30328_21_gram477_right.bind (run row30328Orientation.signs 13 0xb0766572a07272a0a0726052a85072a6a0738073a67265727230)) = box30328_21_gram491_run0 := by decide +kernel

private theorem box30328_21_gram491_run : box30328_21_gram477_right.bind (run row30328Orientation.signs 13 0xb0766572a07272a0a0726052a85072a6a0738073a67265727230) = box30328_21_gram491_run0 :=
  box30328_21_gram491_run0_eq

private def box30328_21_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram491_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram491_left : Option (Grid 12) := box30328_21_gram491_leftRows.map Grid.ofRows
private theorem box30328_21_gram491_left_eq : splitChild? row30328Orientation.signs box30328_21_gram491_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram491_left := by decide +kernel

private def box30328_21_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram491_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram491_right : Option (Grid 12) := box30328_21_gram491_rightRows.map Grid.ofRows
private theorem box30328_21_gram491_right_eq : splitChild? row30328Orientation.signs box30328_21_gram491_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram491_right := by decide +kernel

private def box30328_21_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram491_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram492_run0 : Option (Grid 12) := box30328_21_gram492_run0Rows.map Grid.ofRows
private theorem box30328_21_gram492_run0_eq : (box30328_21_gram491_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram492_run0 := by decide +kernel

private theorem box30328_21_gram492_run : box30328_21_gram491_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram492_run0 :=
  box30328_21_gram492_run0_eq

def box30328_21_gram492 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram492_checked : box30328_21_gram492.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram491_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram492_run (by decide +kernel)

private def box30328_21_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram491_right.bind (run row30328Orientation.signs 32 0x852082b680b68073b052605287b086b086a0b2a08250823080b6a0b5b0a58073a6726572b052a8b087b086a0b2a072a03270a8b7b2a7b0a787b5a0b5b0a5ba75a672605272a0))).map Grid.toRows)
private def box30328_21_gram493_run0 : Option (Grid 12) := box30328_21_gram493_run0Rows.map Grid.ofRows
private theorem box30328_21_gram493_run0_eq : (box30328_21_gram491_right.bind (run row30328Orientation.signs 32 0x852082b680b68073b052605287b086b086a0b2a08250823080b6a0b5b0a58073a6726572b052a8b087b086a0b2a072a03270a8b7b2a7b0a787b5a0b5b0a5ba75a672605272a0)) = box30328_21_gram493_run0 := by decide +kernel

private def box30328_21_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram493_run0.bind (run row30328Orientation.signs 3 0x852082b680b6))).map Grid.toRows)
private def box30328_21_gram493_run32 : Option (Grid 12) := box30328_21_gram493_run32Rows.map Grid.ofRows
private theorem box30328_21_gram493_run32_eq : (box30328_21_gram493_run0.bind (run row30328Orientation.signs 3 0x852082b680b6)) = box30328_21_gram493_run32 := by decide +kernel

private theorem box30328_21_gram493_run : box30328_21_gram491_right.bind (run row30328Orientation.signs 35 0x852082b680b68073b052605287b086b086a0b2a08250823080b6a0b5b0a58073a6726572b052a8b087b086a0b2a072a03270a8b7b2a7b0a787b5a0b5b0a5ba75a672605272a0) = box30328_21_gram493_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x852082b680b68073b052605287b086b086a0b2a08250823080b6a0b5b0a58073a6726572b052a8b087b086a0b2a072a03270a8b7b2a7b0a787b5a0b5b0a5ba75a672605272a0 box30328_21_gram493_run0_eq (box30328_21_gram493_run32_eq)

def box30328_21_gram493 : Tree 12 := .close 35 0x852082b680b68073b052605287b086b086a0b2a08250823080b6a0b5b0a58073a6726572b052a8b087b086a0b2a072a03270a8b7b2a7b0a787b5a0b5b0a5ba75a672605272a0
private theorem box30328_21_gram493_checked : box30328_21_gram493.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram491_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram493_run (by decide +kernel)

def box30328_21_gram491 : Tree 12 := .split 13 0xb0766572a07272a0a0726052a85072a6a0738073a67265727230 5 7 (-144809477712410) box30328_21_gram492 box30328_21_gram493
private theorem box30328_21_gram491_checked : box30328_21_gram491.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram477_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram491_run box30328_21_gram491_left_eq box30328_21_gram491_right_eq box30328_21_gram492_checked box30328_21_gram493_checked

def box30328_21_gram477 : Tree 12 := .split 0 0x0 0 7 (139263774643868) box30328_21_gram478 box30328_21_gram491
theorem box30328_21_gram477_checked : box30328_21_gram477.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram459_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram477_run box30328_21_gram477_left_eq box30328_21_gram477_right_eq box30328_21_gram478_checked box30328_21_gram491_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
