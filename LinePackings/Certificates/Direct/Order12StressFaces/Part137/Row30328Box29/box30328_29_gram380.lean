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
private theorem box30328_29_gram380_run : box30328_29_gram346_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram346_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram346_right

private def box30328_29_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram346_right 0 0 5 7 (-189358586733260) false).map Grid.toRows)
private def box30328_29_gram380_left : Option (Grid 12) := box30328_29_gram380_leftRows.map Grid.ofRows
private theorem box30328_29_gram380_left_eq : splitChild? row30328Orientation.signs box30328_29_gram346_right 0 0 5 7 (-189358586733260) false = box30328_29_gram380_left := by decide +kernel

private def box30328_29_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram346_right 0 0 5 7 (-189358586733260) true).map Grid.toRows)
private def box30328_29_gram380_right : Option (Grid 12) := box30328_29_gram380_rightRows.map Grid.ofRows
private theorem box30328_29_gram380_right_eq : splitChild? row30328Orientation.signs box30328_29_gram346_right 0 0 5 7 (-189358586733260) true = box30328_29_gram380_right := by decide +kernel

private def box30328_29_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram380_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram381_run0 : Option (Grid 12) := box30328_29_gram381_run0Rows.map Grid.ofRows
private theorem box30328_29_gram381_run0_eq : (box30328_29_gram380_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram381_run0 := by decide +kernel

private theorem box30328_29_gram381_run : box30328_29_gram380_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram381_run0 :=
  box30328_29_gram381_run0_eq

def box30328_29_gram381 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram381_checked : box30328_29_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram380_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram381_run (by decide +kernel)

private def box30328_29_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram380_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram382_run0 : Option (Grid 12) := box30328_29_gram382_run0Rows.map Grid.ofRows
private theorem box30328_29_gram382_run0_eq : (box30328_29_gram380_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_29_gram382_run0 := by decide +kernel

private def box30328_29_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram382_run0.bind (run row30328Orientation.signs 3 0xa0b5b0a5b052))).map Grid.toRows)
private def box30328_29_gram382_run32 : Option (Grid 12) := box30328_29_gram382_run32Rows.map Grid.ofRows
private theorem box30328_29_gram382_run32_eq : (box30328_29_gram382_run0.bind (run row30328Orientation.signs 3 0xa0b5b0a5b052)) = box30328_29_gram382_run32 := by decide +kernel

private theorem box30328_29_gram382_run : box30328_29_gram380_right.bind (run row30328Orientation.signs 35 0xa0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_29_gram382_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0xa0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75 box30328_29_gram382_run0_eq (box30328_29_gram382_run32_eq)

private def box30328_29_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram382_run32 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram382_left : Option (Grid 12) := box30328_29_gram382_leftRows.map Grid.ofRows
private theorem box30328_29_gram382_left_eq : splitChild? row30328Orientation.signs box30328_29_gram382_run32 0 0 0 7 (108078129635756) false = box30328_29_gram382_left := by decide +kernel

private def box30328_29_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram382_run32 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram382_right : Option (Grid 12) := box30328_29_gram382_rightRows.map Grid.ofRows
private theorem box30328_29_gram382_right_eq : splitChild? row30328Orientation.signs box30328_29_gram382_run32 0 0 0 7 (108078129635756) true = box30328_29_gram382_right := by decide +kernel

private def box30328_29_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram382_left.bind (run row30328Orientation.signs 6 0xa1b0b2a0b052a051a1b0b2a0))).map Grid.toRows)
private def box30328_29_gram383_run0 : Option (Grid 12) := box30328_29_gram383_run0Rows.map Grid.ofRows
private theorem box30328_29_gram383_run0_eq : (box30328_29_gram382_left.bind (run row30328Orientation.signs 6 0xa1b0b2a0b052a051a1b0b2a0)) = box30328_29_gram383_run0 := by decide +kernel

private theorem box30328_29_gram383_run : box30328_29_gram382_left.bind (run row30328Orientation.signs 6 0xa1b0b2a0b052a051a1b0b2a0) = box30328_29_gram383_run0 :=
  box30328_29_gram383_run0_eq

private def box30328_29_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram383_run0 0 0 0 5 (153078703905422) false).map Grid.toRows)
private def box30328_29_gram383_left : Option (Grid 12) := box30328_29_gram383_leftRows.map Grid.ofRows
private theorem box30328_29_gram383_left_eq : splitChild? row30328Orientation.signs box30328_29_gram383_run0 0 0 0 5 (153078703905422) false = box30328_29_gram383_left := by decide +kernel

private def box30328_29_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram383_run0 0 0 0 5 (153078703905422) true).map Grid.toRows)
private def box30328_29_gram383_right : Option (Grid 12) := box30328_29_gram383_rightRows.map Grid.ofRows
private theorem box30328_29_gram383_right_eq : splitChild? row30328Orientation.signs box30328_29_gram383_run0 0 0 0 5 (153078703905422) true = box30328_29_gram383_right := by decide +kernel

private def box30328_29_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram383_left.bind (run row30328Orientation.signs 9 0xa1b0b3a0b2a0a3703120a0b5b052a0512150))).map Grid.toRows)
private def box30328_29_gram384_run0 : Option (Grid 12) := box30328_29_gram384_run0Rows.map Grid.ofRows
private theorem box30328_29_gram384_run0_eq : (box30328_29_gram383_left.bind (run row30328Orientation.signs 9 0xa1b0b3a0b2a0a3703120a0b5b052a0512150)) = box30328_29_gram384_run0 := by decide +kernel

private theorem box30328_29_gram384_run : box30328_29_gram383_left.bind (run row30328Orientation.signs 9 0xa1b0b3a0b2a0a3703120a0b5b052a0512150) = box30328_29_gram384_run0 :=
  box30328_29_gram384_run0_eq

private def box30328_29_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram384_run0 0 0 5 7 (-179373169228637) false).map Grid.toRows)
private def box30328_29_gram384_left : Option (Grid 12) := box30328_29_gram384_leftRows.map Grid.ofRows
private theorem box30328_29_gram384_left_eq : splitChild? row30328Orientation.signs box30328_29_gram384_run0 0 0 5 7 (-179373169228637) false = box30328_29_gram384_left := by decide +kernel

private def box30328_29_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram384_run0 0 0 5 7 (-179373169228637) true).map Grid.toRows)
private def box30328_29_gram384_right : Option (Grid 12) := box30328_29_gram384_rightRows.map Grid.ofRows
private theorem box30328_29_gram384_right_eq : splitChild? row30328Orientation.signs box30328_29_gram384_run0 0 0 5 7 (-179373169228637) true = box30328_29_gram384_right := by decide +kernel

private def box30328_29_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram384_left.bind (run row30328Orientation.signs 32 0x8520827676856583865380528732853265326370321063b860b882b68253605286b086a0b3703170b07582738073a8538753a67265723152605265705370327072507150))).map Grid.toRows)
private def box30328_29_gram385_run0 : Option (Grid 12) := box30328_29_gram385_run0Rows.map Grid.ofRows
private theorem box30328_29_gram385_run0_eq : (box30328_29_gram384_left.bind (run row30328Orientation.signs 32 0x8520827676856583865380528732853265326370321063b860b882b68253605286b086a0b3703170b07582738073a8538753a67265723152605265705370327072507150)) = box30328_29_gram385_run0 := by decide +kernel

private def box30328_29_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram385_run0.bind (run row30328Orientation.signs 2 0x85208276))).map Grid.toRows)
private def box30328_29_gram385_run32 : Option (Grid 12) := box30328_29_gram385_run32Rows.map Grid.ofRows
private theorem box30328_29_gram385_run32_eq : (box30328_29_gram385_run0.bind (run row30328Orientation.signs 2 0x85208276)) = box30328_29_gram385_run32 := by decide +kernel

private theorem box30328_29_gram385_run : box30328_29_gram384_left.bind (run row30328Orientation.signs 34 0x8520827676856583865380528732853265326370321063b860b882b68253605286b086a0b3703170b07582738073a8538753a67265723152605265705370327072507150) = box30328_29_gram385_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x8520827676856583865380528732853265326370321063b860b882b68253605286b086a0b3703170b07582738073a8538753a67265723152605265705370327072507150 box30328_29_gram385_run0_eq (box30328_29_gram385_run32_eq)

def box30328_29_gram385 : Tree 12 := .close 34 0x8520827676856583865380528732853265326370321063b860b882b68253605286b086a0b3703170b07582738073a8538753a67265723152605265705370327072507150
private theorem box30328_29_gram385_checked : box30328_29_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram384_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram385_run (by decide +kernel)

private def box30328_29_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram384_right.bind (run row30328Orientation.signs 32 0x60526587876560736532873063b88073867287628052873282b6865386a072a063b880738753a2538253637286a065a08230531032108073a85387533170a3b753b7a6723172607271b072a032a0b370a370a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram386_run0 : Option (Grid 12) := box30328_29_gram386_run0Rows.map Grid.ofRows
private theorem box30328_29_gram386_run0_eq : (box30328_29_gram384_right.bind (run row30328Orientation.signs 32 0x60526587876560736532873063b88073867287628052873282b6865386a072a063b880738753a2538253637286a065a08230531032108073a85387533170a3b753b7a6723172607271b072a032a0b370a370a8b572b5a0b571a5b0a5ba75)) = box30328_29_gram386_run0 := by decide +kernel

private def box30328_29_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram386_run0.bind (run row30328Orientation.signs 15 0x60526587876560736532873063b88073867287628052873282b6865386a0))).map Grid.toRows)
private def box30328_29_gram386_run32 : Option (Grid 12) := box30328_29_gram386_run32Rows.map Grid.ofRows
private theorem box30328_29_gram386_run32_eq : (box30328_29_gram386_run0.bind (run row30328Orientation.signs 15 0x60526587876560736532873063b88073867287628052873282b6865386a0)) = box30328_29_gram386_run32 := by decide +kernel

private theorem box30328_29_gram386_run : box30328_29_gram384_right.bind (run row30328Orientation.signs 47 0x60526587876560736532873063b88073867287628052873282b6865386a072a063b880738753a2538253637286a065a08230531032108073a85387533170a3b753b7a6723172607271b072a032a0b370a370a8b572b5a0b571a5b0a5ba75) = box30328_29_gram386_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x60526587876560736532873063b88073867287628052873282b6865386a072a063b880738753a2538253637286a065a08230531032108073a85387533170a3b753b7a6723172607271b072a032a0b370a370a8b572b5a0b571a5b0a5ba75 box30328_29_gram386_run0_eq (box30328_29_gram386_run32_eq)

def box30328_29_gram386 : Tree 12 := .close 47 0x60526587876560736532873063b88073867287628052873282b6865386a072a063b880738753a2538253637286a065a08230531032108073a85387533170a3b753b7a6723172607271b072a032a0b370a370a8b572b5a0b571a5b0a5ba75
private theorem box30328_29_gram386_checked : box30328_29_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram384_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram386_run (by decide +kernel)

def box30328_29_gram384 : Tree 12 := .split 9 0xa1b0b3a0b2a0a3703120a0b5b052a0512150 5 7 (-179373169228637) box30328_29_gram385 box30328_29_gram386
private theorem box30328_29_gram384_checked : box30328_29_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram383_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram384_run box30328_29_gram384_left_eq box30328_29_gram384_right_eq box30328_29_gram385_checked box30328_29_gram386_checked

private def box30328_29_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram383_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram387_run0 : Option (Grid 12) := box30328_29_gram387_run0Rows.map Grid.ofRows
private theorem box30328_29_gram387_run0_eq : (box30328_29_gram383_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram387_run0 := by decide +kernel

private theorem box30328_29_gram387_run : box30328_29_gram383_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram387_run0 :=
  box30328_29_gram387_run0_eq

def box30328_29_gram387 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram387_checked : box30328_29_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram383_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram387_run (by decide +kernel)

def box30328_29_gram383 : Tree 12 := .split 6 0xa1b0b2a0b052a051a1b0b2a0 0 5 (153078703905422) box30328_29_gram384 box30328_29_gram387
private theorem box30328_29_gram383_checked : box30328_29_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram382_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram383_run box30328_29_gram383_left_eq box30328_29_gram383_right_eq box30328_29_gram384_checked box30328_29_gram387_checked

private def box30328_29_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram382_right.bind (run row30328Orientation.signs 31 0x87608750873080b660738653605263b865a3658386a0637063b8a8536052b3a08670a8b7b0a5a07380738753a6726572a372637260725370327072507230))).map Grid.toRows)
private def box30328_29_gram388_run0 : Option (Grid 12) := box30328_29_gram388_run0Rows.map Grid.ofRows
private theorem box30328_29_gram388_run0_eq : (box30328_29_gram382_right.bind (run row30328Orientation.signs 31 0x87608750873080b660738653605263b865a3658386a0637063b8a8536052b3a08670a8b7b0a5a07380738753a6726572a372637260725370327072507230)) = box30328_29_gram388_run0 := by decide +kernel

private theorem box30328_29_gram388_run : box30328_29_gram382_right.bind (run row30328Orientation.signs 31 0x87608750873080b660738653605263b865a3658386a0637063b8a8536052b3a08670a8b7b0a5a07380738753a6726572a372637260725370327072507230) = box30328_29_gram388_run0 :=
  box30328_29_gram388_run0_eq

def box30328_29_gram388 : Tree 12 := .close 31 0x87608750873080b660738653605263b865a3658386a0637063b8a8536052b3a08670a8b7b0a5a07380738753a6726572a372637260725370327072507230
private theorem box30328_29_gram388_checked : box30328_29_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram382_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram388_run (by decide +kernel)

def box30328_29_gram382 : Tree 12 := .split 35 0xa0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75 0 7 (108078129635756) box30328_29_gram383 box30328_29_gram388
private theorem box30328_29_gram382_checked : box30328_29_gram382.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram380_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram382_run box30328_29_gram382_left_eq box30328_29_gram382_right_eq box30328_29_gram383_checked box30328_29_gram388_checked

def box30328_29_gram380 : Tree 12 := .split 0 0x0 5 7 (-189358586733260) box30328_29_gram381 box30328_29_gram382
theorem box30328_29_gram380_checked : box30328_29_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram346_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram380_run box30328_29_gram380_left_eq box30328_29_gram380_right_eq box30328_29_gram381_checked box30328_29_gram382_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
