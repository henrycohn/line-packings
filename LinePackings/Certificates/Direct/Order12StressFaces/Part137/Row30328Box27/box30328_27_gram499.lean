module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram498_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_27_gram499_run0 : Option (Grid 12) := box30328_27_gram499_run0Rows.map Grid.ofRows
private theorem box30328_27_gram499_run0_eq : (box30328_27_gram498_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_27_gram499_run0 := by decide +kernel

private theorem box30328_27_gram499_run : box30328_27_gram498_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_27_gram499_run0 :=
  box30328_27_gram499_run0_eq

private def box30328_27_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram499_run0 0 0 0 5 (175073129379815) false).map Grid.toRows)
private def box30328_27_gram499_left : Option (Grid 12) := box30328_27_gram499_leftRows.map Grid.ofRows
private theorem box30328_27_gram499_left_eq : splitChild? row30328Orientation.signs box30328_27_gram499_run0 0 0 0 5 (175073129379815) false = box30328_27_gram499_left := by decide +kernel

private def box30328_27_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram499_run0 0 0 0 5 (175073129379815) true).map Grid.toRows)
private def box30328_27_gram499_right : Option (Grid 12) := box30328_27_gram499_rightRows.map Grid.ofRows
private theorem box30328_27_gram499_right_eq : splitChild? row30328Orientation.signs box30328_27_gram499_run0 0 0 0 5 (175073129379815) true = box30328_27_gram499_right := by decide +kernel

private def box30328_27_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram499_left.bind (run row30328Orientation.signs 32 0xa0726072b052b271b07171b072a0a072b052b271b071a051a17271b072a072b5a0b571a56372b052a051a1b0b2a03270712072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b052a051a1b0b2a0b0a5b052a051a120b210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_27_gram500_run0 : Option (Grid 12) := box30328_27_gram500_run0Rows.map Grid.ofRows
private theorem box30328_27_gram500_run0_eq : (box30328_27_gram499_left.bind (run row30328Orientation.signs 32 0xa0726072b052b271b07171b072a0a072b052b271b071a051a17271b072a072b5a0b571a56372b052a051a1b0b2a03270712072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b052a051a1b0b2a0b0a5b052a051a120b210a0b5b0a5b0522150)) = box30328_27_gram500_run0 := by decide +kernel

private def box30328_27_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram500_run0.bind (run row30328Orientation.signs 15 0xa0726072b052b271b07171b072a0a072b052b271b071a051a17271b072a0))).map Grid.toRows)
private def box30328_27_gram500_run32 : Option (Grid 12) := box30328_27_gram500_run32Rows.map Grid.ofRows
private theorem box30328_27_gram500_run32_eq : (box30328_27_gram500_run0.bind (run row30328Orientation.signs 15 0xa0726072b052b271b07171b072a0a072b052b271b071a051a17271b072a0)) = box30328_27_gram500_run32 := by decide +kernel

private theorem box30328_27_gram500_run : box30328_27_gram499_left.bind (run row30328Orientation.signs 47 0xa0726072b052b271b07171b072a0a072b052b271b071a051a17271b072a072b5a0b571a56372b052a051a1b0b2a03270712072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b052a051a1b0b2a0b0a5b052a051a120b210a0b5b0a5b0522150) = box30328_27_gram500_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0xa0726072b052b271b07171b072a0a072b052b271b071a051a17271b072a072b5a0b571a56372b052a051a1b0b2a03270712072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b052a051a1b0b2a0b0a5b052a051a120b210a0b5b0a5b0522150 box30328_27_gram500_run0_eq (box30328_27_gram500_run32_eq)

private def box30328_27_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram500_run32 0 0 0 7 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram500_left : Option (Grid 12) := box30328_27_gram500_leftRows.map Grid.ofRows
private theorem box30328_27_gram500_left_eq : splitChild? row30328Orientation.signs box30328_27_gram500_run32 0 0 0 7 (84708178831131) false = box30328_27_gram500_left := by decide +kernel

private def box30328_27_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram500_run32 0 0 0 7 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram500_right : Option (Grid 12) := box30328_27_gram500_rightRows.map Grid.ofRows
private theorem box30328_27_gram500_right_eq : splitChild? row30328Orientation.signs box30328_27_gram500_run32 0 0 0 7 (84708178831131) true = box30328_27_gram500_right := by decide +kernel

private def box30328_27_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram500_left.bind (run row30328Orientation.signs 32 0x8563865353828532653263707630321063b882b6865382536572607282a072a0b37031708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a072b052b271b071a05187b0a1b071b072a0b37063703170b3105310a2b5b1a5a1753172a0726072b052b271b07171b072a032703170652071207210))).map Grid.toRows)
private def box30328_27_gram501_run0 : Option (Grid 12) := box30328_27_gram501_run0Rows.map Grid.ofRows
private theorem box30328_27_gram501_run0_eq : (box30328_27_gram500_left.bind (run row30328Orientation.signs 32 0x8563865353828532653263707630321063b882b6865382536572607282a072a0b37031708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a072b052b271b071a05187b0a1b071b072a0b37063703170b3105310a2b5b1a5a1753172a0726072b052b271b07171b072a032703170652071207210)) = box30328_27_gram501_run0 := by decide +kernel

private def box30328_27_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram501_run0.bind (run row30328Orientation.signs 28 0x8563865353828532653263707630321063b882b6865382536572607282a072a0b37031708230b3105310321063b8a8b7a2b5b1a5a1758673))).map Grid.toRows)
private def box30328_27_gram501_run32 : Option (Grid 12) := box30328_27_gram501_run32Rows.map Grid.ofRows
private theorem box30328_27_gram501_run32_eq : (box30328_27_gram501_run0.bind (run row30328Orientation.signs 28 0x8563865353828532653263707630321063b882b6865382536572607282a072a0b37031708230b3105310321063b8a8b7a2b5b1a5a1758673)) = box30328_27_gram501_run32 := by decide +kernel

private theorem box30328_27_gram501_run : box30328_27_gram500_left.bind (run row30328Orientation.signs 60 0x8563865353828532653263707630321063b882b6865382536572607282a072a0b37031708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a072b052b271b071a05187b0a1b071b072a0b37063703170b3105310a2b5b1a5a1753172a0726072b052b271b07171b072a032703170652071207210) = box30328_27_gram501_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x8563865353828532653263707630321063b882b6865382536572607282a072a0b37031708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a072b052b271b071a05187b0a1b071b072a0b37063703170b3105310a2b5b1a5a1753172a0726072b052b271b07171b072a032703170652071207210 box30328_27_gram501_run0_eq (box30328_27_gram501_run32_eq)

def box30328_27_gram501 : Tree 12 := .close 60 0x8563865353828532653263707630321063b882b6865382536572607282a072a0b37031708230b3105310321063b8a8b7a2b5b1a5a17586738073a853a072b052b271b071a05187b0a1b071b072a0b37063703170b3105310a2b5b1a5a1753172a0726072b052b271b07171b072a032703170652071207210
private theorem box30328_27_gram501_checked : box30328_27_gram501.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram500_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram501_run (by decide +kernel)

private def box30328_27_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram500_right.bind (run row30328Orientation.signs 7 0x3172a051a17271b072a032706520))).map Grid.toRows)
private def box30328_27_gram502_run0 : Option (Grid 12) := box30328_27_gram502_run0Rows.map Grid.ofRows
private theorem box30328_27_gram502_run0_eq : (box30328_27_gram500_right.bind (run row30328Orientation.signs 7 0x3172a051a17271b072a032706520)) = box30328_27_gram502_run0 := by decide +kernel

private theorem box30328_27_gram502_run : box30328_27_gram500_right.bind (run row30328Orientation.signs 7 0x3172a051a17271b072a032706520) = box30328_27_gram502_run0 :=
  box30328_27_gram502_run0_eq

private def box30328_27_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram502_run0 0 0 5 7 (-158351945938245) false).map Grid.toRows)
private def box30328_27_gram502_left : Option (Grid 12) := box30328_27_gram502_leftRows.map Grid.ofRows
private theorem box30328_27_gram502_left_eq : splitChild? row30328Orientation.signs box30328_27_gram502_run0 0 0 5 7 (-158351945938245) false = box30328_27_gram502_left := by decide +kernel

private def box30328_27_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram502_run0 0 0 5 7 (-158351945938245) true).map Grid.toRows)
private def box30328_27_gram502_right : Option (Grid 12) := box30328_27_gram502_rightRows.map Grid.ofRows
private theorem box30328_27_gram502_right_eq : splitChild? row30328Orientation.signs box30328_27_gram502_run0 0 0 5 7 (-158351945938245) true = box30328_27_gram502_right := by decide +kernel

private def box30328_27_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram502_left.bind (run row30328Orientation.signs 32 0x60526520658787656073876365728732653263708730321063b882b680b6b3a5867380738753607272a0b37063703170b310531063b8a2b5a0b5b0a586736072b052a051a1b071b0b2a072a063703170b310a2b5a0b5b1a5b0a531726072b052a051a1b0b2a072a03270a2b572b5a0b5b1a571a5b0a5ba7587535370))).map Grid.toRows)
private def box30328_27_gram503_run0 : Option (Grid 12) := box30328_27_gram503_run0Rows.map Grid.ofRows
private theorem box30328_27_gram503_run0_eq : (box30328_27_gram502_left.bind (run row30328Orientation.signs 32 0x60526520658787656073876365728732653263708730321063b882b680b6b3a5867380738753607272a0b37063703170b310531063b8a2b5a0b5b0a586736072b052a051a1b071b0b2a072a063703170b310a2b5a0b5b1a5b0a531726072b052a051a1b0b2a072a03270a2b572b5a0b5b1a571a5b0a5ba7587535370)) = box30328_27_gram503_run0 := by decide +kernel

private def box30328_27_gram503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram503_run0.bind (run row30328Orientation.signs 30 0x60526520658787656073876365728732653263708730321063b882b680b6b3a5867380738753607272a0b37063703170b310531063b8a2b5a0b5b0a5))).map Grid.toRows)
private def box30328_27_gram503_run32 : Option (Grid 12) := box30328_27_gram503_run32Rows.map Grid.ofRows
private theorem box30328_27_gram503_run32_eq : (box30328_27_gram503_run0.bind (run row30328Orientation.signs 30 0x60526520658787656073876365728732653263708730321063b882b680b6b3a5867380738753607272a0b37063703170b310531063b8a2b5a0b5b0a5)) = box30328_27_gram503_run32 := by decide +kernel

private theorem box30328_27_gram503_run : box30328_27_gram502_left.bind (run row30328Orientation.signs 62 0x60526520658787656073876365728732653263708730321063b882b680b6b3a5867380738753607272a0b37063703170b310531063b8a2b5a0b5b0a586736072b052a051a1b071b0b2a072a063703170b310a2b5a0b5b1a5b0a531726072b052a051a1b0b2a072a03270a2b572b5a0b5b1a571a5b0a5ba7587535370) = box30328_27_gram503_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x60526520658787656073876365728732653263708730321063b882b680b6b3a5867380738753607272a0b37063703170b310531063b8a2b5a0b5b0a586736072b052a051a1b071b0b2a072a063703170b310a2b5a0b5b1a5b0a531726072b052a051a1b0b2a072a03270a2b572b5a0b5b1a571a5b0a5ba7587535370 box30328_27_gram503_run0_eq (box30328_27_gram503_run32_eq)

def box30328_27_gram503 : Tree 12 := .close 62 0x60526520658787656073876365728732653263708730321063b882b680b6b3a5867380738753607272a0b37063703170b310531063b8a2b5a0b5b0a586736072b052a051a1b071b0b2a072a063703170b310a2b5a0b5b1a5b0a531726072b052a051a1b0b2a072a03270a2b572b5a0b5b1a571a5b0a5ba7587535370
private theorem box30328_27_gram503_checked : box30328_27_gram503.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram502_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram503_run (by decide +kernel)

private def box30328_27_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram502_right.bind (run row30328Orientation.signs 32 0x53b7b386538685767685867587638732653232a063708730763063b8a3b782b680b6a2b5b2758673807387536072a051a1b072a0b3706370b310531063b88675b3a26572a372a0726072b052b271b071a05171b072a032703170b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175))).map Grid.toRows)
private def box30328_27_gram504_run0 : Option (Grid 12) := box30328_27_gram504_run0Rows.map Grid.ofRows
private theorem box30328_27_gram504_run0_eq : (box30328_27_gram502_right.bind (run row30328Orientation.signs 32 0x53b7b386538685767685867587638732653232a063708730763063b8a3b782b680b6a2b5b2758673807387536072a051a1b072a0b3706370b310531063b88675b3a26572a372a0726072b052b271b071a05171b072a032703170b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175)) = box30328_27_gram504_run0 := by decide +kernel

private def box30328_27_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram504_run0.bind (run row30328Orientation.signs 23 0x53b7b386538685767685867587638732653232a063708730763063b8a3b782b680b6a2b5b2758673807387536072))).map Grid.toRows)
private def box30328_27_gram504_run32 : Option (Grid 12) := box30328_27_gram504_run32Rows.map Grid.ofRows
private theorem box30328_27_gram504_run32_eq : (box30328_27_gram504_run0.bind (run row30328Orientation.signs 23 0x53b7b386538685767685867587638732653232a063708730763063b8a3b782b680b6a2b5b2758673807387536072)) = box30328_27_gram504_run32 := by decide +kernel

private theorem box30328_27_gram504_run : box30328_27_gram502_right.bind (run row30328Orientation.signs 55 0x53b7b386538685767685867587638732653232a063708730763063b8a3b782b680b6a2b5b2758673807387536072a051a1b072a0b3706370b310531063b88675b3a26572a372a0726072b052b271b071a05171b072a032703170b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175) = box30328_27_gram504_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x53b7b386538685767685867587638732653232a063708730763063b8a3b782b680b6a2b5b2758673807387536072a051a1b072a0b3706370b310531063b88675b3a26572a372a0726072b052b271b071a05171b072a032703170b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175 box30328_27_gram504_run0_eq (box30328_27_gram504_run32_eq)

def box30328_27_gram504 : Tree 12 := .close 55 0x53b7b386538685767685867587638732653232a063708730763063b8a3b782b680b6a2b5b2758673807387536072a051a1b072a0b3706370b310531063b88675b3a26572a372a0726072b052b271b071a05171b072a032703170b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a175
private theorem box30328_27_gram504_checked : box30328_27_gram504.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram502_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram504_run (by decide +kernel)

def box30328_27_gram502 : Tree 12 := .split 7 0x3172a051a17271b072a032706520 5 7 (-158351945938245) box30328_27_gram503 box30328_27_gram504
private theorem box30328_27_gram502_checked : box30328_27_gram502.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram500_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram502_run box30328_27_gram502_left_eq box30328_27_gram502_right_eq box30328_27_gram503_checked box30328_27_gram504_checked

def box30328_27_gram500 : Tree 12 := .split 47 0xa0726072b052b271b07171b072a0a072b052b271b071a051a17271b072a072b5a0b571a56372b052a051a1b0b2a03270712072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b052a051a1b0b2a0b0a5b052a051a120b210a0b5b0a5b0522150 0 7 (84708178831131) box30328_27_gram501 box30328_27_gram502
private theorem box30328_27_gram500_checked : box30328_27_gram500.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram499_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram500_run box30328_27_gram500_left_eq box30328_27_gram500_right_eq box30328_27_gram501_checked box30328_27_gram502_checked

private def box30328_27_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram499_right.bind (run row30328Orientation.signs 25 0x71a56372a1b072a03270721072b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_27_gram505_run0 : Option (Grid 12) := box30328_27_gram505_run0Rows.map Grid.ofRows
private theorem box30328_27_gram505_run0_eq : (box30328_27_gram499_right.bind (run row30328Orientation.signs 25 0x71a56372a1b072a03270721072b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b0522150)) = box30328_27_gram505_run0 := by decide +kernel

private theorem box30328_27_gram505_run : box30328_27_gram499_right.bind (run row30328Orientation.signs 25 0x71a56372a1b072a03270721072b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b0522150) = box30328_27_gram505_run0 :=
  box30328_27_gram505_run0_eq

private def box30328_27_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram505_run0 0 0 0 7 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram505_left : Option (Grid 12) := box30328_27_gram505_leftRows.map Grid.ofRows
private theorem box30328_27_gram505_left_eq : splitChild? row30328Orientation.signs box30328_27_gram505_run0 0 0 0 7 (84708178831131) false = box30328_27_gram505_left := by decide +kernel

private def box30328_27_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram505_run0 0 0 0 7 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram505_right : Option (Grid 12) := box30328_27_gram505_rightRows.map Grid.ofRows
private theorem box30328_27_gram505_right_eq : splitChild? row30328Orientation.signs box30328_27_gram505_run0 0 0 0 7 (84708178831131) true = box30328_27_gram505_right := by decide +kernel

private def box30328_27_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram505_left.bind (run row30328Orientation.signs 32 0xa0726072b052b071a051a1b071b0b2a072a0a2b5a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0b052b071a051a1b071b0b2a0a072b052b271b071a05171207210))).map Grid.toRows)
private def box30328_27_gram506_run0 : Option (Grid 12) := box30328_27_gram506_run0Rows.map Grid.ofRows
private theorem box30328_27_gram506_run0_eq : (box30328_27_gram505_left.bind (run row30328Orientation.signs 32 0xa0726072b052b071a051a1b071b0b2a072a0a2b5a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0b052b071a051a1b071b0b2a0a072b052b271b071a05171207210)) = box30328_27_gram506_run0 := by decide +kernel

private def box30328_27_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram506_run0.bind (run row30328Orientation.signs 15 0xa0726072b052b071a051a1b071b0b2a072a0a2b5a072b052b071a051a1b0))).map Grid.toRows)
private def box30328_27_gram506_run32 : Option (Grid 12) := box30328_27_gram506_run32Rows.map Grid.ofRows
private theorem box30328_27_gram506_run32_eq : (box30328_27_gram506_run0.bind (run row30328Orientation.signs 15 0xa0726072b052b071a051a1b071b0b2a072a0a2b5a072b052b071a051a1b0)) = box30328_27_gram506_run32 := by decide +kernel

private theorem box30328_27_gram506_run : box30328_27_gram505_left.bind (run row30328Orientation.signs 47 0xa0726072b052b071a051a1b071b0b2a072a0a2b5a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0b052b071a051a1b071b0b2a0a072b052b271b071a05171207210) = box30328_27_gram506_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0xa0726072b052b071a051a1b071b0b2a072a0a2b5a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0b052b071a051a1b071b0b2a0a072b052b271b071a05171207210 box30328_27_gram506_run0_eq (box30328_27_gram506_run32_eq)

private def box30328_27_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram506_run32 0 0 5 7 (-158351945938245) false).map Grid.toRows)
private def box30328_27_gram506_left : Option (Grid 12) := box30328_27_gram506_leftRows.map Grid.ofRows
private theorem box30328_27_gram506_left_eq : splitChild? row30328Orientation.signs box30328_27_gram506_run32 0 0 5 7 (-158351945938245) false = box30328_27_gram506_left := by decide +kernel

private def box30328_27_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram506_run32 0 0 5 7 (-158351945938245) true).map Grid.toRows)
private def box30328_27_gram506_right : Option (Grid 12) := box30328_27_gram506_rightRows.map Grid.ofRows
private theorem box30328_27_gram506_right_eq : splitChild? row30328Orientation.signs box30328_27_gram506_run32 0 0 5 7 (-158351945938245) true = box30328_27_gram506_right := by decide +kernel

private def box30328_27_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram506_left.bind (run row30328Orientation.signs 32 0x85638653538265728532653282a063707630321063b853b782b6a2b5b3a586738073a8538753b37063708730b310531063b8a0726072b0528052b2a072a0b3703170b31082b6a2b5b1a5b0a5867382533172a051a1b071b0b2a082a072a0327063b8a8b7b3a782b672b5a0b5b3a5b1a571a5b0a5ba7586738073a8538753a372637053703270))).map Grid.toRows)
private def box30328_27_gram507_run0 : Option (Grid 12) := box30328_27_gram507_run0Rows.map Grid.ofRows
private theorem box30328_27_gram507_run0_eq : (box30328_27_gram506_left.bind (run row30328Orientation.signs 32 0x85638653538265728532653282a063707630321063b853b782b6a2b5b3a586738073a8538753b37063708730b310531063b8a0726072b0528052b2a072a0b3703170b31082b6a2b5b1a5b0a5867382533172a051a1b071b0b2a082a072a0327063b8a8b7b3a782b672b5a0b5b3a5b1a571a5b0a5ba7586738073a8538753a372637053703270)) = box30328_27_gram507_run0 := by decide +kernel

private def box30328_27_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram507_run0.bind (run row30328Orientation.signs 32 0x85638653538265728532653282a063707630321063b853b782b6a2b5b3a586738073a8538753b37063708730b310531063b8a0726072b0528052b2a072a0b3703170b31082b6))).map Grid.toRows)
private def box30328_27_gram507_run32 : Option (Grid 12) := box30328_27_gram507_run32Rows.map Grid.ofRows
private theorem box30328_27_gram507_run32_eq : (box30328_27_gram507_run0.bind (run row30328Orientation.signs 32 0x85638653538265728532653282a063707630321063b853b782b6a2b5b3a586738073a8538753b37063708730b310531063b8a0726072b0528052b2a072a0b3703170b31082b6)) = box30328_27_gram507_run32 := by decide +kernel

private def box30328_27_gram507_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram507_run32.bind (run row30328Orientation.signs 3 0x856386535382))).map Grid.toRows)
private def box30328_27_gram507_run64 : Option (Grid 12) := box30328_27_gram507_run64Rows.map Grid.ofRows
private theorem box30328_27_gram507_run64_eq : (box30328_27_gram507_run32.bind (run row30328Orientation.signs 3 0x856386535382)) = box30328_27_gram507_run64 := by decide +kernel

private theorem box30328_27_gram507_run : box30328_27_gram506_left.bind (run row30328Orientation.signs 67 0x85638653538265728532653282a063707630321063b853b782b6a2b5b3a586738073a8538753b37063708730b310531063b8a0726072b0528052b2a072a0b3703170b31082b6a2b5b1a5b0a5867382533172a051a1b071b0b2a082a072a0327063b8a8b7b3a782b672b5a0b5b3a5b1a571a5b0a5ba7586738073a8538753a372637053703270) = box30328_27_gram507_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x85638653538265728532653282a063707630321063b853b782b6a2b5b3a586738073a8538753b37063708730b310531063b8a0726072b0528052b2a072a0b3703170b31082b6a2b5b1a5b0a5867382533172a051a1b071b0b2a082a072a0327063b8a8b7b3a782b672b5a0b5b3a5b1a571a5b0a5ba7586738073a8538753a372637053703270 box30328_27_gram507_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x85638653538265728532653282a063707630321063b853b782b6a2b5b3a586738073a8538753b37063708730b310531063b8a0726072b0528052b2a072a0b3703170b31082b6 box30328_27_gram507_run32_eq (box30328_27_gram507_run64_eq))

def box30328_27_gram507 : Tree 12 := .close 67 0x85638653538265728532653282a063707630321063b853b782b6a2b5b3a586738073a8538753b37063708730b310531063b8a0726072b0528052b2a072a0b3703170b31082b6a2b5b1a5b0a5867382533172a051a1b071b0b2a082a072a0327063b8a8b7b3a782b672b5a0b5b3a5b1a571a5b0a5ba7586738073a8538753a372637053703270
private theorem box30328_27_gram507_checked : box30328_27_gram507.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram506_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram507_run (by decide +kernel)

private def box30328_27_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram506_right.bind (run row30328Orientation.signs 32 0x8653538265728532653263707630321063b882b68673607387538253607282a072a0b37063703170b3105310321063b8a8b753b7a2b586738073a853a0726072b052b071a05187b0a1b071b0b2a072a0b37063703170b31063b8a2b5b1a5b275a1758673b3a2a3723172a0726072b052b271b071a05171b072a063703270b3a782b6a2b572b5b1a571a5ba75b275a17587536072b052a051a1b071b0b2a072a05370))).map Grid.toRows)
private def box30328_27_gram508_run0 : Option (Grid 12) := box30328_27_gram508_run0Rows.map Grid.ofRows
private theorem box30328_27_gram508_run0_eq : (box30328_27_gram506_right.bind (run row30328Orientation.signs 32 0x8653538265728532653263707630321063b882b68673607387538253607282a072a0b37063703170b3105310321063b8a8b753b7a2b586738073a853a0726072b052b071a05187b0a1b071b0b2a072a0b37063703170b31063b8a2b5b1a5b275a1758673b3a2a3723172a0726072b052b271b071a05171b072a063703270b3a782b6a2b572b5b1a571a5ba75b275a17587536072b052a051a1b071b0b2a072a05370)) = box30328_27_gram508_run0 := by decide +kernel

private def box30328_27_gram508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram508_run0.bind (run row30328Orientation.signs 32 0x8653538265728532653263707630321063b882b68673607387538253607282a072a0b37063703170b3105310321063b8a8b753b7a2b586738073a853a0726072b052b071a05187b0a1b071b0b2a072a0b37063703170b31063b8a2b5b1a5b275a175))).map Grid.toRows)
private def box30328_27_gram508_run32 : Option (Grid 12) := box30328_27_gram508_run32Rows.map Grid.ofRows
private theorem box30328_27_gram508_run32_eq : (box30328_27_gram508_run0.bind (run row30328Orientation.signs 32 0x8653538265728532653263707630321063b882b68673607387538253607282a072a0b37063703170b3105310321063b8a8b753b7a2b586738073a853a0726072b052b071a05187b0a1b071b0b2a072a0b37063703170b31063b8a2b5b1a5b275a175)) = box30328_27_gram508_run32 := by decide +kernel

private def box30328_27_gram508_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram508_run32.bind (run row30328Orientation.signs 17 0x8653538265728532653263707630321063b882b68673607387538253607282a072a0))).map Grid.toRows)
private def box30328_27_gram508_run64 : Option (Grid 12) := box30328_27_gram508_run64Rows.map Grid.ofRows
private theorem box30328_27_gram508_run64_eq : (box30328_27_gram508_run32.bind (run row30328Orientation.signs 17 0x8653538265728532653263707630321063b882b68673607387538253607282a072a0)) = box30328_27_gram508_run64 := by decide +kernel

private theorem box30328_27_gram508_run : box30328_27_gram506_right.bind (run row30328Orientation.signs 81 0x8653538265728532653263707630321063b882b68673607387538253607282a072a0b37063703170b3105310321063b8a8b753b7a2b586738073a853a0726072b052b071a05187b0a1b071b0b2a072a0b37063703170b31063b8a2b5b1a5b275a1758673b3a2a3723172a0726072b052b271b071a05171b072a063703270b3a782b6a2b572b5b1a571a5ba75b275a17587536072b052a051a1b071b0b2a072a05370) = box30328_27_gram508_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x8653538265728532653263707630321063b882b68673607387538253607282a072a0b37063703170b3105310321063b8a8b753b7a2b586738073a853a0726072b052b071a05187b0a1b071b0b2a072a0b37063703170b31063b8a2b5b1a5b275a1758673b3a2a3723172a0726072b052b271b071a05171b072a063703270b3a782b6a2b572b5b1a571a5ba75b275a17587536072b052a051a1b071b0b2a072a05370 box30328_27_gram508_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x8653538265728532653263707630321063b882b68673607387538253607282a072a0b37063703170b3105310321063b8a8b753b7a2b586738073a853a0726072b052b071a05187b0a1b071b0b2a072a0b37063703170b31063b8a2b5b1a5b275a175 box30328_27_gram508_run32_eq (box30328_27_gram508_run64_eq))

def box30328_27_gram508 : Tree 12 := .close 81 0x8653538265728532653263707630321063b882b68673607387538253607282a072a0b37063703170b3105310321063b8a8b753b7a2b586738073a853a0726072b052b071a05187b0a1b071b0b2a072a0b37063703170b31063b8a2b5b1a5b275a1758673b3a2a3723172a0726072b052b271b071a05171b072a063703270b3a782b6a2b572b5b1a571a5ba75b275a17587536072b052a051a1b071b0b2a072a05370
private theorem box30328_27_gram508_checked : box30328_27_gram508.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram506_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram508_run (by decide +kernel)

def box30328_27_gram506 : Tree 12 := .split 47 0xa0726072b052b071a051a1b071b0b2a072a0a2b5a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0b052b071a051a1b071b0b2a0a072b052b271b071a05171207210 5 7 (-158351945938245) box30328_27_gram507 box30328_27_gram508
private theorem box30328_27_gram506_checked : box30328_27_gram506.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram505_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram506_run box30328_27_gram506_left_eq box30328_27_gram506_right_eq box30328_27_gram507_checked box30328_27_gram508_checked

private def box30328_27_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram505_right.bind (run row30328Orientation.signs 19 0xb052a051a1b0b2a072a0a0b5b0a56072b052a051a1b0b2a072a08230a0b5b0a58073a05187b0))).map Grid.toRows)
private def box30328_27_gram509_run0 : Option (Grid 12) := box30328_27_gram509_run0Rows.map Grid.ofRows
private theorem box30328_27_gram509_run0_eq : (box30328_27_gram505_right.bind (run row30328Orientation.signs 19 0xb052a051a1b0b2a072a0a0b5b0a56072b052a051a1b0b2a072a08230a0b5b0a58073a05187b0)) = box30328_27_gram509_run0 := by decide +kernel

private theorem box30328_27_gram509_run : box30328_27_gram505_right.bind (run row30328Orientation.signs 19 0xb052a051a1b0b2a072a0a0b5b0a56072b052a051a1b0b2a072a08230a0b5b0a58073a05187b0) = box30328_27_gram509_run0 :=
  box30328_27_gram509_run0_eq

private def box30328_27_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram509_run0 0 0 5 7 (-158351945938245) false).map Grid.toRows)
private def box30328_27_gram509_left : Option (Grid 12) := box30328_27_gram509_leftRows.map Grid.ofRows
private theorem box30328_27_gram509_left_eq : splitChild? row30328Orientation.signs box30328_27_gram509_run0 0 0 5 7 (-158351945938245) false = box30328_27_gram509_left := by decide +kernel

private def box30328_27_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram509_run0 0 0 5 7 (-158351945938245) true).map Grid.toRows)
private def box30328_27_gram509_right : Option (Grid 12) := box30328_27_gram509_rightRows.map Grid.ofRows
private theorem box30328_27_gram509_right_eq : splitChild? row30328Orientation.signs box30328_27_gram509_run0 0 0 5 7 (-158351945938245) true = box30328_27_gram509_right := by decide +kernel

private def box30328_27_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram509_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram510_run0 : Option (Grid 12) := box30328_27_gram510_run0Rows.map Grid.ofRows
private theorem box30328_27_gram510_run0_eq : (box30328_27_gram509_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram510_run0 := by decide +kernel

private theorem box30328_27_gram510_run : box30328_27_gram509_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram510_run0 :=
  box30328_27_gram510_run0_eq

def box30328_27_gram510 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram510_checked : box30328_27_gram510.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram509_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram510_run (by decide +kernel)

private def box30328_27_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram509_right.bind (run row30328Orientation.signs 32 0x7086768586758765807360738763657260728052653282a0637087608730763063b882b6b3a586738073a85387536072805272a06370b3105310321063b882b6a2b5b1a5b0a5867382536072b052a051a1b0b2a072a0637032703170b31063b8a2b5a0b5b1a5b0a5867331726072b052a051a1b071b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a5b3a2a37231726072b052a051a1b071b0b2a082a072a086703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_27_gram511_run0 : Option (Grid 12) := box30328_27_gram511_run0Rows.map Grid.ofRows
private theorem box30328_27_gram511_run0_eq : (box30328_27_gram509_right.bind (run row30328Orientation.signs 32 0x7086768586758765807360738763657260728052653282a0637087608730763063b882b6b3a586738073a85387536072805272a06370b3105310321063b882b6a2b5b1a5b0a5867382536072b052a051a1b0b2a072a0637032703170b31063b8a2b5a0b5b1a5b0a5867331726072b052a051a1b071b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a5b3a2a37231726072b052a051a1b071b0b2a082a072a086703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370)) = box30328_27_gram511_run0 := by decide +kernel

private def box30328_27_gram511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram511_run0.bind (run row30328Orientation.signs 32 0x7086768586758765807360738763657260728052653282a0637087608730763063b882b6b3a586738073a85387536072805272a06370b3105310321063b882b6a2b5b1a5b0a5867382536072b052a051a1b0b2a072a0637032703170b31063b8a2b5a0b5b1a5b0a5867331726072b052a051a1b071b0b2a072a063703270))).map Grid.toRows)
private def box30328_27_gram511_run32 : Option (Grid 12) := box30328_27_gram511_run32Rows.map Grid.ofRows
private theorem box30328_27_gram511_run32_eq : (box30328_27_gram511_run0.bind (run row30328Orientation.signs 32 0x7086768586758765807360738763657260728052653282a0637087608730763063b882b6b3a586738073a85387536072805272a06370b3105310321063b882b6a2b5b1a5b0a5867382536072b052a051a1b0b2a072a0637032703170b31063b8a2b5a0b5b1a5b0a5867331726072b052a051a1b071b0b2a072a063703270)) = box30328_27_gram511_run32 := by decide +kernel

private def box30328_27_gram511_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram511_run32.bind (run row30328Orientation.signs 31 0x7086768586758765807360738763657260728052653282a0637087608730763063b882b6b3a586738073a85387536072805272a06370b3105310321063b8))).map Grid.toRows)
private def box30328_27_gram511_run64 : Option (Grid 12) := box30328_27_gram511_run64Rows.map Grid.ofRows
private theorem box30328_27_gram511_run64_eq : (box30328_27_gram511_run32.bind (run row30328Orientation.signs 31 0x7086768586758765807360738763657260728052653282a0637087608730763063b882b6b3a586738073a85387536072805272a06370b3105310321063b8)) = box30328_27_gram511_run64 := by decide +kernel

private theorem box30328_27_gram511_run : box30328_27_gram509_right.bind (run row30328Orientation.signs 95 0x7086768586758765807360738763657260728052653282a0637087608730763063b882b6b3a586738073a85387536072805272a06370b3105310321063b882b6a2b5b1a5b0a5867382536072b052a051a1b0b2a072a0637032703170b31063b8a2b5a0b5b1a5b0a5867331726072b052a051a1b071b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a5b3a2a37231726072b052a051a1b071b0b2a082a072a086703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370) = box30328_27_gram511_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x7086768586758765807360738763657260728052653282a0637087608730763063b882b6b3a586738073a85387536072805272a06370b3105310321063b882b6a2b5b1a5b0a5867382536072b052a051a1b0b2a072a0637032703170b31063b8a2b5a0b5b1a5b0a5867331726072b052a051a1b071b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a5b3a2a37231726072b052a051a1b071b0b2a082a072a086703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370 box30328_27_gram511_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x7086768586758765807360738763657260728052653282a0637087608730763063b882b6b3a586738073a85387536072805272a06370b3105310321063b882b6a2b5b1a5b0a5867382536072b052a051a1b0b2a072a0637032703170b31063b8a2b5a0b5b1a5b0a5867331726072b052a051a1b071b0b2a072a063703270 box30328_27_gram511_run32_eq (box30328_27_gram511_run64_eq))

def box30328_27_gram511 : Tree 12 := .close 95 0x7086768586758765807360738763657260728052653282a0637087608730763063b882b6b3a586738073a85387536072805272a06370b3105310321063b882b6a2b5b1a5b0a5867382536072b052a051a1b0b2a072a0637032703170b31063b8a2b5a0b5b1a5b0a5867331726072b052a051a1b071b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a5b3a2a37231726072b052a051a1b071b0b2a082a072a086703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370
private theorem box30328_27_gram511_checked : box30328_27_gram511.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram509_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram511_run (by decide +kernel)

def box30328_27_gram509 : Tree 12 := .split 19 0xb052a051a1b0b2a072a0a0b5b0a56072b052a051a1b0b2a072a08230a0b5b0a58073a05187b0 5 7 (-158351945938245) box30328_27_gram510 box30328_27_gram511
private theorem box30328_27_gram509_checked : box30328_27_gram509.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram505_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram509_run box30328_27_gram509_left_eq box30328_27_gram509_right_eq box30328_27_gram510_checked box30328_27_gram511_checked

def box30328_27_gram505 : Tree 12 := .split 25 0x71a56372a1b072a03270721072b571a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a0a0b5b0a5b0522150 0 7 (84708178831131) box30328_27_gram506 box30328_27_gram509
private theorem box30328_27_gram505_checked : box30328_27_gram505.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram499_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram505_run box30328_27_gram505_left_eq box30328_27_gram505_right_eq box30328_27_gram506_checked box30328_27_gram509_checked

def box30328_27_gram499 : Tree 12 := .split 2 0xb2a5ba75 0 5 (175073129379815) box30328_27_gram500 box30328_27_gram505
theorem box30328_27_gram499_checked : box30328_27_gram499.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram498_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram499_run box30328_27_gram499_left_eq box30328_27_gram499_right_eq box30328_27_gram500_checked box30328_27_gram505_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
