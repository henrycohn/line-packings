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
private def box30328_10_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram224_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_10_gram236_run0 : Option (Grid 12) := box30328_10_gram236_run0Rows.map Grid.ofRows
private theorem box30328_10_gram236_run0_eq : (box30328_10_gram224_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_10_gram236_run0 := by decide +kernel

private theorem box30328_10_gram236_run : box30328_10_gram224_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_10_gram236_run0 :=
  box30328_10_gram236_run0_eq

private def box30328_10_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram236_run0 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram236_left : Option (Grid 12) := box30328_10_gram236_leftRows.map Grid.ofRows
private theorem box30328_10_gram236_left_eq : splitChild? row30328Orientation.signs box30328_10_gram236_run0 0 0 5 7 (-139057128377980) false = box30328_10_gram236_left := by decide +kernel

private def box30328_10_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram236_run0 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram236_right : Option (Grid 12) := box30328_10_gram236_rightRows.map Grid.ofRows
private theorem box30328_10_gram236_right_eq : splitChild? row30328Orientation.signs box30328_10_gram236_run0 0 0 5 7 (-139057128377980) true = box30328_10_gram236_right := by decide +kernel

private def box30328_10_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram236_left.bind (run row30328Orientation.signs 20 0x6372607232708230a8b772b5a0b571a58073b0a287b0a1b0b2a03270b0a772b5a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_10_gram237_run0 : Option (Grid 12) := box30328_10_gram237_run0Rows.map Grid.ofRows
private theorem box30328_10_gram237_run0_eq : (box30328_10_gram236_left.bind (run row30328Orientation.signs 20 0x6372607232708230a8b772b5a0b571a58073b0a287b0a1b0b2a03270b0a772b5a0b5b0a5ba75b075)) = box30328_10_gram237_run0 := by decide +kernel

private theorem box30328_10_gram237_run : box30328_10_gram236_left.bind (run row30328Orientation.signs 20 0x6372607232708230a8b772b5a0b571a58073b0a287b0a1b0b2a03270b0a772b5a0b5b0a5ba75b075) = box30328_10_gram237_run0 :=
  box30328_10_gram237_run0_eq

private def box30328_10_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram237_run0 0 0 0 5 (194142516477333) false).map Grid.toRows)
private def box30328_10_gram237_left : Option (Grid 12) := box30328_10_gram237_leftRows.map Grid.ofRows
private theorem box30328_10_gram237_left_eq : splitChild? row30328Orientation.signs box30328_10_gram237_run0 0 0 0 5 (194142516477333) false = box30328_10_gram237_left := by decide +kernel

private def box30328_10_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram237_run0 0 0 0 5 (194142516477333) true).map Grid.toRows)
private def box30328_10_gram237_right : Option (Grid 12) := box30328_10_gram237_rightRows.map Grid.ofRows
private theorem box30328_10_gram237_right_eq : splitChild? row30328Orientation.signs box30328_10_gram237_run0 0 0 0 5 (194142516477333) true = box30328_10_gram237_right := by decide +kernel

private def box30328_10_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram237_left.bind (run row30328Orientation.signs 32 0x50626587607387b0873063b880738653805287b086708730b31063b882b6b1a5867380738253b052805287b0a1b0b2a082a0b310531063b882b6a2b5a0b5b1a5a8533172b0528052a1b0b2a082a08670637071306520b310531082b6a2b5a0b5a85331726072b052b2a0867053703270725071502150))).map Grid.toRows)
private def box30328_10_gram238_run0 : Option (Grid 12) := box30328_10_gram238_run0Rows.map Grid.ofRows
private theorem box30328_10_gram238_run0_eq : (box30328_10_gram237_left.bind (run row30328Orientation.signs 32 0x50626587607387b0873063b880738653805287b086708730b31063b882b6b1a5867380738253b052805287b0a1b0b2a082a0b310531063b882b6a2b5a0b5b1a5a8533172b0528052a1b0b2a082a08670637071306520b310531082b6a2b5a0b5a85331726072b052b2a0867053703270725071502150)) = box30328_10_gram238_run0 := by decide +kernel

private def box30328_10_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram238_run0.bind (run row30328Orientation.signs 27 0x50626587607387b0873063b880738653805287b086708730b31063b882b6b1a5867380738253b052805287b0a1b0b2a082a0b3105310))).map Grid.toRows)
private def box30328_10_gram238_run32 : Option (Grid 12) := box30328_10_gram238_run32Rows.map Grid.ofRows
private theorem box30328_10_gram238_run32_eq : (box30328_10_gram238_run0.bind (run row30328Orientation.signs 27 0x50626587607387b0873063b880738653805287b086708730b31063b882b6b1a5867380738253b052805287b0a1b0b2a082a0b3105310)) = box30328_10_gram238_run32 := by decide +kernel

private theorem box30328_10_gram238_run : box30328_10_gram237_left.bind (run row30328Orientation.signs 59 0x50626587607387b0873063b880738653805287b086708730b31063b882b6b1a5867380738253b052805287b0a1b0b2a082a0b310531063b882b6a2b5a0b5b1a5a8533172b0528052a1b0b2a082a08670637071306520b310531082b6a2b5a0b5a85331726072b052b2a0867053703270725071502150) = box30328_10_gram238_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x50626587607387b0873063b880738653805287b086708730b31063b882b6b1a5867380738253b052805287b0a1b0b2a082a0b310531063b882b6a2b5a0b5b1a5a8533172b0528052a1b0b2a082a08670637071306520b310531082b6a2b5a0b5a85331726072b052b2a0867053703270725071502150 box30328_10_gram238_run0_eq (box30328_10_gram238_run32_eq)

def box30328_10_gram238 : Tree 12 := .close 59 0x50626587607387b0873063b880738653805287b086708730b31063b882b6b1a5867380738253b052805287b0a1b0b2a082a0b310531063b882b6a2b5a0b5b1a5a8533172b0528052a1b0b2a082a08670637071306520b310531082b6a2b5a0b5a85331726072b052b2a0867053703270725071502150
private theorem box30328_10_gram238_checked : box30328_10_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram237_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram238_run (by decide +kernel)

private def box30328_10_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram237_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_10_gram239_run0 : Option (Grid 12) := box30328_10_gram239_run0Rows.map Grid.ofRows
private theorem box30328_10_gram239_run0_eq : (box30328_10_gram237_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_10_gram239_run0 := by decide +kernel

private theorem box30328_10_gram239_run : box30328_10_gram237_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_10_gram239_run0 :=
  box30328_10_gram239_run0_eq

def box30328_10_gram239 : Tree 12 := .close 1 0x7150
private theorem box30328_10_gram239_checked : box30328_10_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram237_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram239_run (by decide +kernel)

def box30328_10_gram237 : Tree 12 := .split 20 0x6372607232708230a8b772b5a0b571a58073b0a287b0a1b0b2a03270b0a772b5a0b5b0a5ba75b075 0 5 (194142516477333) box30328_10_gram238 box30328_10_gram239
private theorem box30328_10_gram237_checked : box30328_10_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram236_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram237_run box30328_10_gram237_left_eq box30328_10_gram237_right_eq box30328_10_gram238_checked box30328_10_gram239_checked

private def box30328_10_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram236_right.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b5a0b571a5867531726072b052a1b0b2a072a06370652063b8b376a2b572b5a0b571a56072b052a1b0b2a063b8b376a2b572b5a0b5b0a58675b052b2a072a063703270713065206072b052b2a0a2b572b5a0b5b052b2a0b052b2a03120a0b5b0a56372b052b2a0327072b5a0b5b0a5b2a072a065b7b3a7b0a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_10_gram240_run0 : Option (Grid 12) := box30328_10_gram240_run0Rows.map Grid.ofRows
private theorem box30328_10_gram240_run0_eq : (box30328_10_gram236_right.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b5a0b571a5867531726072b052a1b0b2a072a06370652063b8b376a2b572b5a0b571a56072b052a1b0b2a063b8b376a2b572b5a0b5b0a58675b052b2a072a063703270713065206072b052b2a0a2b572b5a0b5b052b2a0b052b2a03120a0b5b0a56372b052b2a0327072b5a0b5b0a5b2a072a065b7b3a7b0a7a0b5b0a5ba75)) = box30328_10_gram240_run0 := by decide +kernel

private def box30328_10_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram240_run0.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b5a0b571a5867531726072b052a1b0b2a072a06370652063b8b376a2b572b5a0b571a56072b052a1b0b2a063b8b376a2b572b5a0b5b0a58675b052b2a072a0))).map Grid.toRows)
private def box30328_10_gram240_run32 : Option (Grid 12) := box30328_10_gram240_run32Rows.map Grid.ofRows
private theorem box30328_10_gram240_run32_eq : (box30328_10_gram240_run0.bind (run row30328Orientation.signs 32 0x63b8b376a2b572b5a0b571a5867531726072b052a1b0b2a072a06370652063b8b376a2b572b5a0b571a56072b052a1b0b2a063b8b376a2b572b5a0b5b0a58675b052b2a072a0)) = box30328_10_gram240_run32 := by decide +kernel

private def box30328_10_gram240_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram240_run32.bind (run row30328Orientation.signs 3 0x63b8b376a2b5))).map Grid.toRows)
private def box30328_10_gram240_run64 : Option (Grid 12) := box30328_10_gram240_run64Rows.map Grid.ofRows
private theorem box30328_10_gram240_run64_eq : (box30328_10_gram240_run32.bind (run row30328Orientation.signs 3 0x63b8b376a2b5)) = box30328_10_gram240_run64 := by decide +kernel

private theorem box30328_10_gram240_run : box30328_10_gram236_right.bind (run row30328Orientation.signs 67 0x63b8b376a2b572b5a0b571a5867531726072b052a1b0b2a072a06370652063b8b376a2b572b5a0b571a56072b052a1b0b2a063b8b376a2b572b5a0b5b0a58675b052b2a072a063703270713065206072b052b2a0a2b572b5a0b5b052b2a0b052b2a03120a0b5b0a56372b052b2a0327072b5a0b5b0a5b2a072a065b7b3a7b0a7a0b5b0a5ba75) = box30328_10_gram240_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x63b8b376a2b572b5a0b571a5867531726072b052a1b0b2a072a06370652063b8b376a2b572b5a0b571a56072b052a1b0b2a063b8b376a2b572b5a0b5b0a58675b052b2a072a063703270713065206072b052b2a0a2b572b5a0b5b052b2a0b052b2a03120a0b5b0a56372b052b2a0327072b5a0b5b0a5b2a072a065b7b3a7b0a7a0b5b0a5ba75 box30328_10_gram240_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x63b8b376a2b572b5a0b571a5867531726072b052a1b0b2a072a06370652063b8b376a2b572b5a0b571a56072b052a1b0b2a063b8b376a2b572b5a0b5b0a58675b052b2a072a0 box30328_10_gram240_run32_eq (box30328_10_gram240_run64_eq))

private def box30328_10_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram240_run64 0 0 0 5 (194142516477333) false).map Grid.toRows)
private def box30328_10_gram240_left : Option (Grid 12) := box30328_10_gram240_leftRows.map Grid.ofRows
private theorem box30328_10_gram240_left_eq : splitChild? row30328Orientation.signs box30328_10_gram240_run64 0 0 0 5 (194142516477333) false = box30328_10_gram240_left := by decide +kernel

private def box30328_10_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram240_run64 0 0 0 5 (194142516477333) true).map Grid.toRows)
private def box30328_10_gram240_right : Option (Grid 12) := box30328_10_gram240_rightRows.map Grid.ofRows
private theorem box30328_10_gram240_right_eq : splitChild? row30328Orientation.signs box30328_10_gram240_run64 0 0 0 5 (194142516477333) true = box30328_10_gram240_right := by decide +kernel

private def box30328_10_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram240_left.bind (run row30328Orientation.signs 32 0x63b88673807331726072b052b2a072a06370b31063b8a2b5a0b5b1a5b0a5a17587653172b052b2a0327071306520b310b1a571a5867531726072b052a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a0a2b572b5a0b5b1a571a5b0a5b052a1b0b2a072a0a2b5a0b5b052b2a032702150))).map Grid.toRows)
private def box30328_10_gram241_run0 : Option (Grid 12) := box30328_10_gram241_run0Rows.map Grid.ofRows
private theorem box30328_10_gram241_run0_eq : (box30328_10_gram240_left.bind (run row30328Orientation.signs 32 0x63b88673807331726072b052b2a072a06370b31063b8a2b5a0b5b1a5b0a5a17587653172b052b2a0327071306520b310b1a571a5867531726072b052a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a0a2b572b5a0b5b1a571a5b0a5b052a1b0b2a072a0a2b5a0b5b052b2a032702150)) = box30328_10_gram241_run0 := by decide +kernel

private def box30328_10_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram241_run0.bind (run row30328Orientation.signs 30 0x63b88673807331726072b052b2a072a06370b31063b8a2b5a0b5b1a5b0a5a17587653172b052b2a0327071306520b310b1a571a5867531726072b052))).map Grid.toRows)
private def box30328_10_gram241_run32 : Option (Grid 12) := box30328_10_gram241_run32Rows.map Grid.ofRows
private theorem box30328_10_gram241_run32_eq : (box30328_10_gram241_run0.bind (run row30328Orientation.signs 30 0x63b88673807331726072b052b2a072a06370b31063b8a2b5a0b5b1a5b0a5a17587653172b052b2a0327071306520b310b1a571a5867531726072b052)) = box30328_10_gram241_run32 := by decide +kernel

private theorem box30328_10_gram241_run : box30328_10_gram240_left.bind (run row30328Orientation.signs 62 0x63b88673807331726072b052b2a072a06370b31063b8a2b5a0b5b1a5b0a5a17587653172b052b2a0327071306520b310b1a571a5867531726072b052a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a0a2b572b5a0b5b1a571a5b0a5b052a1b0b2a072a0a2b5a0b5b052b2a032702150) = box30328_10_gram241_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x63b88673807331726072b052b2a072a06370b31063b8a2b5a0b5b1a5b0a5a17587653172b052b2a0327071306520b310b1a571a5867531726072b052a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a0a2b572b5a0b5b1a571a5b0a5b052a1b0b2a072a0a2b5a0b5b052b2a032702150 box30328_10_gram241_run0_eq (box30328_10_gram241_run32_eq)

private def box30328_10_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram241_run32 0 0 0 7 (100724403282854) false).map Grid.toRows)
private def box30328_10_gram241_left : Option (Grid 12) := box30328_10_gram241_leftRows.map Grid.ofRows
private theorem box30328_10_gram241_left_eq : splitChild? row30328Orientation.signs box30328_10_gram241_run32 0 0 0 7 (100724403282854) false = box30328_10_gram241_left := by decide +kernel

private def box30328_10_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram241_run32 0 0 0 7 (100724403282854) true).map Grid.toRows)
private def box30328_10_gram241_right : Option (Grid 12) := box30328_10_gram241_rightRows.map Grid.ofRows
private theorem box30328_10_gram241_right_eq : splitChild? row30328Orientation.signs box30328_10_gram241_run32 0 0 0 7 (100724403282854) true = box30328_10_gram241_right := by decide +kernel

private def box30328_10_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram241_left.bind (run row30328Orientation.signs 26 0x82b6b265658386538253653282a063705310321063b8a8b782b6a2b587658673a8536572a0726072b27172a06370317071305310))).map Grid.toRows)
private def box30328_10_gram242_run0 : Option (Grid 12) := box30328_10_gram242_run0Rows.map Grid.ofRows
private theorem box30328_10_gram242_run0_eq : (box30328_10_gram241_left.bind (run row30328Orientation.signs 26 0x82b6b265658386538253653282a063705310321063b8a8b782b6a2b587658673a8536572a0726072b27172a06370317071305310)) = box30328_10_gram242_run0 := by decide +kernel

private theorem box30328_10_gram242_run : box30328_10_gram241_left.bind (run row30328Orientation.signs 26 0x82b6b265658386538253653282a063705310321063b8a8b782b6a2b587658673a8536572a0726072b27172a06370317071305310) = box30328_10_gram242_run0 :=
  box30328_10_gram242_run0_eq

def box30328_10_gram242 : Tree 12 := .close 26 0x82b6b265658386538253653282a063705310321063b8a8b782b6a2b587658673a8536572a0726072b27172a06370317071305310
private theorem box30328_10_gram242_checked : box30328_10_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram241_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram242_run (by decide +kernel)

private def box30328_10_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram241_right.bind (run row30328Orientation.signs 20 0x76306385607386536072653272a063705310321063b8a0b5b0a58673a073607387b063703170b310))).map Grid.toRows)
private def box30328_10_gram243_run0 : Option (Grid 12) := box30328_10_gram243_run0Rows.map Grid.ofRows
private theorem box30328_10_gram243_run0_eq : (box30328_10_gram241_right.bind (run row30328Orientation.signs 20 0x76306385607386536072653272a063705310321063b8a0b5b0a58673a073607387b063703170b310)) = box30328_10_gram243_run0 := by decide +kernel

private theorem box30328_10_gram243_run : box30328_10_gram241_right.bind (run row30328Orientation.signs 20 0x76306385607386536072653272a063705310321063b8a0b5b0a58673a073607387b063703170b310) = box30328_10_gram243_run0 :=
  box30328_10_gram243_run0_eq

def box30328_10_gram243 : Tree 12 := .close 20 0x76306385607386536072653272a063705310321063b8a0b5b0a58673a073607387b063703170b310
private theorem box30328_10_gram243_checked : box30328_10_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram241_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram243_run (by decide +kernel)

def box30328_10_gram241 : Tree 12 := .split 62 0x63b88673807331726072b052b2a072a06370b31063b8a2b5a0b5b1a5b0a5a17587653172b052b2a0327071306520b310b1a571a5867531726072b052a1b0b2a072a0327071306520a2b5a0b5b1a571a5b0a531726072b052a1b0b2a0a2b572b5a0b5b1a571a5b0a5b052a1b0b2a072a0a2b5a0b5b052b2a032702150 0 7 (100724403282854) box30328_10_gram242 box30328_10_gram243
private theorem box30328_10_gram241_checked : box30328_10_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram240_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram241_run box30328_10_gram241_left_eq box30328_10_gram241_right_eq box30328_10_gram242_checked box30328_10_gram243_checked

private def box30328_10_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram240_right.bind (run row30328Orientation.signs 32 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073a853a37231726072b05287b0a1b0b2a072a0637071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520))).map Grid.toRows)
private def box30328_10_gram244_run0 : Option (Grid 12) := box30328_10_gram244_run0Rows.map Grid.ofRows
private theorem box30328_10_gram244_run0_eq : (box30328_10_gram240_right.bind (run row30328Orientation.signs 32 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073a853a37231726072b05287b0a1b0b2a072a0637071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520)) = box30328_10_gram244_run0 := by decide +kernel

private def box30328_10_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram244_run0.bind (run row30328Orientation.signs 32 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073))).map Grid.toRows)
private def box30328_10_gram244_run32 : Option (Grid 12) := box30328_10_gram244_run32Rows.map Grid.ofRows
private theorem box30328_10_gram244_run32_eq : (box30328_10_gram244_run0.bind (run row30328Orientation.signs 32 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073)) = box30328_10_gram244_run32 := by decide +kernel

private def box30328_10_gram244_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram244_run32.bind (run row30328Orientation.signs 31 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b8))).map Grid.toRows)
private def box30328_10_gram244_run64 : Option (Grid 12) := box30328_10_gram244_run64Rows.map Grid.ofRows
private theorem box30328_10_gram244_run64_eq : (box30328_10_gram244_run32.bind (run row30328Orientation.signs 31 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b8)) = box30328_10_gram244_run64 := by decide +kernel

private theorem box30328_10_gram244_run : box30328_10_gram240_right.bind (run row30328Orientation.signs 95 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073a853a37231726072b05287b0a1b0b2a072a0637071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520) = box30328_10_gram244_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073a853a37231726072b05287b0a1b0b2a072a0637071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520 box30328_10_gram244_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073 box30328_10_gram244_run32_eq (box30328_10_gram244_run64_eq))

def box30328_10_gram244 : Tree 12 := .close 95 0x8752728082708730852082b672858073805287b082a08670873082b6a2b5a0b5b0a586738073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b052805287b0b2a082a072a0637032707130531063b8a8b782b6b376a2b572b5a0b571a5b0a586738073a853a37231726072b05287b0a1b0b2a072a0637071303120531063b8b376a2b572b5a0b571a5b0a5867531726072a152b052b2a072a063703270215071306520
private theorem box30328_10_gram244_checked : box30328_10_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram240_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram244_run (by decide +kernel)

def box30328_10_gram240 : Tree 12 := .split 67 0x63b8b376a2b572b5a0b571a5867531726072b052a1b0b2a072a06370652063b8b376a2b572b5a0b571a56072b052a1b0b2a063b8b376a2b572b5a0b5b0a58675b052b2a072a063703270713065206072b052b2a0a2b572b5a0b5b052b2a0b052b2a03120a0b5b0a56372b052b2a0327072b5a0b5b0a5b2a072a065b7b3a7b0a7a0b5b0a5ba75 0 5 (194142516477333) box30328_10_gram241 box30328_10_gram244
private theorem box30328_10_gram240_checked : box30328_10_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram236_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram240_run box30328_10_gram240_left_eq box30328_10_gram240_right_eq box30328_10_gram241_checked box30328_10_gram244_checked

def box30328_10_gram236 : Tree 12 := .split 1 0xa073 5 7 (-139057128377980) box30328_10_gram237 box30328_10_gram240
theorem box30328_10_gram236_checked : box30328_10_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram224_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram236_run box30328_10_gram236_left_eq box30328_10_gram236_right_eq box30328_10_gram237_checked box30328_10_gram240_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
