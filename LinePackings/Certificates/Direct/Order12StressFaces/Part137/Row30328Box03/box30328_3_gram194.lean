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
private def box30328_3_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram193_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_3_gram194_run0 : Option (Grid 12) := box30328_3_gram194_run0Rows.map Grid.ofRows
private theorem box30328_3_gram194_run0_eq : (box30328_3_gram193_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_3_gram194_run0 := by decide +kernel

private theorem box30328_3_gram194_run : box30328_3_gram193_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_3_gram194_run0 :=
  box30328_3_gram194_run0_eq

private def box30328_3_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram194_run0 0 0 0 5 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram194_left : Option (Grid 12) := box30328_3_gram194_leftRows.map Grid.ofRows
private theorem box30328_3_gram194_left_eq : splitChild? row30328Orientation.signs box30328_3_gram194_run0 0 0 0 5 (133535555458154) false = box30328_3_gram194_left := by decide +kernel

private def box30328_3_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram194_run0 0 0 0 5 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram194_right : Option (Grid 12) := box30328_3_gram194_rightRows.map Grid.ofRows
private theorem box30328_3_gram194_right_eq : splitChild? row30328Orientation.signs box30328_3_gram194_run0 0 0 0 5 (133535555458154) true = box30328_3_gram194_right := by decide +kernel

private def box30328_3_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram194_left.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_3_gram195_run0 : Option (Grid 12) := box30328_3_gram195_run0Rows.map Grid.ofRows
private theorem box30328_3_gram195_run0_eq : (box30328_3_gram194_left.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_3_gram195_run0 := by decide +kernel

private theorem box30328_3_gram195_run : box30328_3_gram194_left.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_3_gram195_run0 :=
  box30328_3_gram195_run0_eq

private def box30328_3_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram195_run0 0 0 0 7 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram195_left : Option (Grid 12) := box30328_3_gram195_leftRows.map Grid.ofRows
private theorem box30328_3_gram195_left_eq : splitChild? row30328Orientation.signs box30328_3_gram195_run0 0 0 0 7 (133535555458154) false = box30328_3_gram195_left := by decide +kernel

private def box30328_3_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram195_run0 0 0 0 7 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram195_right : Option (Grid 12) := box30328_3_gram195_rightRows.map Grid.ofRows
private theorem box30328_3_gram195_right_eq : splitChild? row30328Orientation.signs box30328_3_gram195_run0 0 0 0 7 (133535555458154) true = box30328_3_gram195_right := by decide +kernel

private def box30328_3_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram195_left.bind (run row30328Orientation.signs 13 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a072))).map Grid.toRows)
private def box30328_3_gram196_run0 : Option (Grid 12) := box30328_3_gram196_run0Rows.map Grid.ofRows
private theorem box30328_3_gram196_run0_eq : (box30328_3_gram195_left.bind (run row30328Orientation.signs 13 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a072)) = box30328_3_gram196_run0 := by decide +kernel

private theorem box30328_3_gram196_run : box30328_3_gram195_left.bind (run row30328Orientation.signs 13 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a072) = box30328_3_gram196_run0 :=
  box30328_3_gram196_run0_eq

private def box30328_3_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram196_run0 0 0 5 7 (-181594186095601) false).map Grid.toRows)
private def box30328_3_gram196_left : Option (Grid 12) := box30328_3_gram196_leftRows.map Grid.ofRows
private theorem box30328_3_gram196_left_eq : splitChild? row30328Orientation.signs box30328_3_gram196_run0 0 0 5 7 (-181594186095601) false = box30328_3_gram196_left := by decide +kernel

private def box30328_3_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram196_run0 0 0 5 7 (-181594186095601) true).map Grid.toRows)
private def box30328_3_gram196_right : Option (Grid 12) := box30328_3_gram196_rightRows.map Grid.ofRows
private theorem box30328_3_gram196_right_eq : splitChild? row30328Orientation.signs box30328_3_gram196_run0 0 0 5 7 (-181594186095601) true = box30328_3_gram196_right := by decide +kernel

private def box30328_3_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram196_left.bind (run row30328Orientation.signs 32 0x7063605263b865838653637265b032a0865063b853b772b565a2a372a072a6b0b3708650b25072b5b073b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b0523270b2a572a5ba75))).map Grid.toRows)
private def box30328_3_gram197_run0 : Option (Grid 12) := box30328_3_gram197_run0Rows.map Grid.ofRows
private theorem box30328_3_gram197_run0_eq : (box30328_3_gram196_left.bind (run row30328Orientation.signs 32 0x7063605263b865838653637265b032a0865063b853b772b565a2a372a072a6b0b3708650b25072b5b073b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b0523270b2a572a5ba75)) = box30328_3_gram197_run0 := by decide +kernel

private def box30328_3_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram197_run0.bind (run row30328Orientation.signs 6 0x7063605263b8658386536372))).map Grid.toRows)
private def box30328_3_gram197_run32 : Option (Grid 12) := box30328_3_gram197_run32Rows.map Grid.ofRows
private theorem box30328_3_gram197_run32_eq : (box30328_3_gram197_run0.bind (run row30328Orientation.signs 6 0x7063605263b8658386536372)) = box30328_3_gram197_run32 := by decide +kernel

private theorem box30328_3_gram197_run : box30328_3_gram196_left.bind (run row30328Orientation.signs 38 0x7063605263b865838653637265b032a0865063b853b772b565a2a372a072a6b0b3708650b25072b5b073b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b0523270b2a572a5ba75) = box30328_3_gram197_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x7063605263b865838653637265b032a0865063b853b772b565a2a372a072a6b0b3708650b25072b5b073b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b0523270b2a572a5ba75 box30328_3_gram197_run0_eq (box30328_3_gram197_run32_eq)

def box30328_3_gram197 : Tree 12 := .close 38 0x7063605263b865838653637265b032a0865063b853b772b565a2a372a072a6b0b3708650b25072b5b073b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b0523270b2a572a5ba75
private theorem box30328_3_gram197_checked : box30328_3_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram196_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram197_run (by decide +kernel)

private def box30328_3_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram196_right.bind (run row30328Orientation.signs 32 0x327672b56385b26565838653637265325320321063b88650315031a580536572a37263726072a1b05320321031b772b580738753b250713053b731b771a5b073a1b071b0b370b31031b771a5b073b052a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a072a03270b210b073a372a072b052a051a1b0b3a072a0b210b073a372a072b052b3a072a0b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0))).map Grid.toRows)
private def box30328_3_gram198_run0 : Option (Grid 12) := box30328_3_gram198_run0Rows.map Grid.ofRows
private theorem box30328_3_gram198_run0_eq : (box30328_3_gram196_right.bind (run row30328Orientation.signs 32 0x327672b56385b26565838653637265325320321063b88650315031a580536572a37263726072a1b05320321031b772b580738753b250713053b731b771a5b073a1b071b0b370b31031b771a5b073b052a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a072a03270b210b073a372a072b052a051a1b0b3a072a0b210b073a372a072b052b3a072a0b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0)) = box30328_3_gram198_run0 := by decide +kernel

private def box30328_3_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram198_run0.bind (run row30328Orientation.signs 32 0x327672b56385b26565838653637265325320321063b88650315031a580536572a37263726072a1b05320321031b772b580738753b250713053b731b771a5b073a1b071b0b370b31031b771a5b073b052a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a0))).map Grid.toRows)
private def box30328_3_gram198_run32 : Option (Grid 12) := box30328_3_gram198_run32Rows.map Grid.ofRows
private theorem box30328_3_gram198_run32_eq : (box30328_3_gram198_run0.bind (run row30328Orientation.signs 32 0x327672b56385b26565838653637265325320321063b88650315031a580536572a37263726072a1b05320321031b772b580738753b250713053b731b771a5b073a1b071b0b370b31031b771a5b073b052a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a0)) = box30328_3_gram198_run32 := by decide +kernel

private def box30328_3_gram198_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram198_run32.bind (run row30328Orientation.signs 20 0x327672b56385b26565838653637265325320321063b88650315031a580536572a37263726072a1b0))).map Grid.toRows)
private def box30328_3_gram198_run64 : Option (Grid 12) := box30328_3_gram198_run64Rows.map Grid.ofRows
private theorem box30328_3_gram198_run64_eq : (box30328_3_gram198_run32.bind (run row30328Orientation.signs 20 0x327672b56385b26565838653637265325320321063b88650315031a580536572a37263726072a1b0)) = box30328_3_gram198_run64 := by decide +kernel

private theorem box30328_3_gram198_run : box30328_3_gram196_right.bind (run row30328Orientation.signs 84 0x327672b56385b26565838653637265325320321063b88650315031a580536572a37263726072a1b05320321031b772b580738753b250713053b731b771a5b073a1b071b0b370b31031b771a5b073b052a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a072a03270b210b073a372a072b052a051a1b0b3a072a0b210b073a372a072b052b3a072a0b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0) = box30328_3_gram198_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x327672b56385b26565838653637265325320321063b88650315031a580536572a37263726072a1b05320321031b772b580738753b250713053b731b771a5b073a1b071b0b370b31031b771a5b073b052a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a072a03270b210b073a372a072b052a051a1b0b3a072a0b210b073a372a072b052b3a072a0b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0 box30328_3_gram198_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x327672b56385b26565838653637265325320321063b88650315031a580536572a37263726072a1b05320321031b772b580738753b250713053b731b771a5b073a1b071b0b370b31031b771a5b073b052a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a0 box30328_3_gram198_run32_eq (box30328_3_gram198_run64_eq))

def box30328_3_gram198 : Tree 12 := .close 84 0x327672b56385b26565838653637265325320321063b88650315031a580536572a37263726072a1b05320321031b772b580738753b250713053b731b771a5b073a1b071b0b370b31031b771a5b073b052a1b071b0b3a0b21071a5b073a372a072b052a051a1b0b3a072a03270b210b073a372a072b052a051a1b0b3a072a0b210b073a372a072b052b3a072a0b210b073b3a2a372a072b052a05172a03270a1b5b2a5ba75a07272a0
private theorem box30328_3_gram198_checked : box30328_3_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram196_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram198_run (by decide +kernel)

def box30328_3_gram196 : Tree 12 := .split 13 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a072 5 7 (-181594186095601) box30328_3_gram197 box30328_3_gram198
private theorem box30328_3_gram196_checked : box30328_3_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram195_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram196_run box30328_3_gram196_left_eq box30328_3_gram196_right_eq box30328_3_gram197_checked box30328_3_gram198_checked

private def box30328_3_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram195_right.bind (run row30328Orientation.signs 32 0x60b8b08780b68765b073807360737063b05287b0b3a0865087306520b21063b880b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_3_gram199_run0 : Option (Grid 12) := box30328_3_gram199_run0Rows.map Grid.ofRows
private theorem box30328_3_gram199_run0_eq : (box30328_3_gram195_right.bind (run row30328Orientation.signs 32 0x60b8b08780b68765b073807360737063b05287b0b3a0865087306520b21063b880b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230)) = box30328_3_gram199_run0 := by decide +kernel

private def box30328_3_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram199_run0.bind (run row30328Orientation.signs 14 0x60b8b08780b68765b073807360737063b05287b0b3a0865087306520))).map Grid.toRows)
private def box30328_3_gram199_run32 : Option (Grid 12) := box30328_3_gram199_run32Rows.map Grid.ofRows
private theorem box30328_3_gram199_run32_eq : (box30328_3_gram199_run0.bind (run row30328Orientation.signs 14 0x60b8b08780b68765b073807360737063b05287b0b3a0865087306520)) = box30328_3_gram199_run32 := by decide +kernel

private theorem box30328_3_gram199_run : box30328_3_gram195_right.bind (run row30328Orientation.signs 46 0x60b8b08780b68765b073807360737063b05287b0b3a0865087306520b21063b880b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230) = box30328_3_gram199_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x60b8b08780b68765b073807360737063b05287b0b3a0865087306520b21063b880b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230 box30328_3_gram199_run0_eq (box30328_3_gram199_run32_eq)

def box30328_3_gram199 : Tree 12 := .close 46 0x60b8b08780b68765b073807360737063b05287b0b3a0865087306520b21063b880b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230
private theorem box30328_3_gram199_checked : box30328_3_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram195_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram199_run (by decide +kernel)

def box30328_3_gram195 : Tree 12 := .split 3 0x3120b0522150 0 7 (133535555458154) box30328_3_gram196 box30328_3_gram199
private theorem box30328_3_gram195_checked : box30328_3_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram194_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram195_run box30328_3_gram195_left_eq box30328_3_gram195_right_eq box30328_3_gram196_checked box30328_3_gram199_checked

private def box30328_3_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram194_right.bind (run row30328Orientation.signs 2 0x61522150))).map Grid.toRows)
private def box30328_3_gram200_run0 : Option (Grid 12) := box30328_3_gram200_run0Rows.map Grid.ofRows
private theorem box30328_3_gram200_run0_eq : (box30328_3_gram194_right.bind (run row30328Orientation.signs 2 0x61522150)) = box30328_3_gram200_run0 := by decide +kernel

private theorem box30328_3_gram200_run : box30328_3_gram194_right.bind (run row30328Orientation.signs 2 0x61522150) = box30328_3_gram200_run0 :=
  box30328_3_gram200_run0_eq

private def box30328_3_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram200_run0 0 0 0 7 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram200_left : Option (Grid 12) := box30328_3_gram200_leftRows.map Grid.ofRows
private theorem box30328_3_gram200_left_eq : splitChild? row30328Orientation.signs box30328_3_gram200_run0 0 0 0 7 (133535555458154) false = box30328_3_gram200_left := by decide +kernel

private def box30328_3_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram200_run0 0 0 0 7 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram200_right : Option (Grid 12) := box30328_3_gram200_rightRows.map Grid.ofRows
private theorem box30328_3_gram200_right_eq : splitChild? row30328Orientation.signs box30328_3_gram200_run0 0 0 0 7 (133535555458154) true = box30328_3_gram200_right := by decide +kernel

private def box30328_3_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram200_left.bind (run row30328Orientation.signs 2 0x32707250))).map Grid.toRows)
private def box30328_3_gram201_run0 : Option (Grid 12) := box30328_3_gram201_run0Rows.map Grid.ofRows
private theorem box30328_3_gram201_run0_eq : (box30328_3_gram200_left.bind (run row30328Orientation.signs 2 0x32707250)) = box30328_3_gram201_run0 := by decide +kernel

private theorem box30328_3_gram201_run : box30328_3_gram200_left.bind (run row30328Orientation.signs 2 0x32707250) = box30328_3_gram201_run0 :=
  box30328_3_gram201_run0_eq

private def box30328_3_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram201_run0 0 0 5 7 (-181594186095601) false).map Grid.toRows)
private def box30328_3_gram201_left : Option (Grid 12) := box30328_3_gram201_leftRows.map Grid.ofRows
private theorem box30328_3_gram201_left_eq : splitChild? row30328Orientation.signs box30328_3_gram201_run0 0 0 5 7 (-181594186095601) false = box30328_3_gram201_left := by decide +kernel

private def box30328_3_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram201_run0 0 0 5 7 (-181594186095601) true).map Grid.toRows)
private def box30328_3_gram201_right : Option (Grid 12) := box30328_3_gram201_rightRows.map Grid.ofRows
private theorem box30328_3_gram201_right_eq : splitChild? row30328Orientation.signs box30328_3_gram201_run0 0 0 5 7 (-181594186095601) true = box30328_3_gram201_right := by decide +kernel

private def box30328_3_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram201_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_3_gram202_run0 : Option (Grid 12) := box30328_3_gram202_run0Rows.map Grid.ofRows
private theorem box30328_3_gram202_run0_eq : (box30328_3_gram201_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_3_gram202_run0 := by decide +kernel

private theorem box30328_3_gram202_run : box30328_3_gram201_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_3_gram202_run0 :=
  box30328_3_gram202_run0_eq

def box30328_3_gram202 : Tree 12 := .close 1 0x7150
private theorem box30328_3_gram202_checked : box30328_3_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram201_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram202_run (by decide +kernel)

private def box30328_3_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram201_right.bind (run row30328Orientation.signs 32 0xa37232a04296a37292a6a6b0605272b5a6726572a1b0b2a032a053b772b5a0b5a372b052a051a1b0b3a0b2a072b5b073b3a0b2a032a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5a372b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_3_gram203_run0 : Option (Grid 12) := box30328_3_gram203_run0Rows.map Grid.ofRows
private theorem box30328_3_gram203_run0_eq : (box30328_3_gram201_right.bind (run row30328Orientation.signs 32 0xa37232a04296a37292a6a6b0605272b5a6726572a1b0b2a032a053b772b5a0b5a372b052a051a1b0b3a0b2a072b5b073b3a0b2a032a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5a372b052b2a5b0a5ba75)) = box30328_3_gram203_run0 := by decide +kernel

private def box30328_3_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram203_run0.bind (run row30328Orientation.signs 12 0xa37232a04296a37292a6a6b0605272b5a6726572a1b0b2a0))).map Grid.toRows)
private def box30328_3_gram203_run32 : Option (Grid 12) := box30328_3_gram203_run32Rows.map Grid.ofRows
private theorem box30328_3_gram203_run32_eq : (box30328_3_gram203_run0.bind (run row30328Orientation.signs 12 0xa37232a04296a37292a6a6b0605272b5a6726572a1b0b2a0)) = box30328_3_gram203_run32 := by decide +kernel

private theorem box30328_3_gram203_run : box30328_3_gram201_right.bind (run row30328Orientation.signs 44 0xa37232a04296a37292a6a6b0605272b5a6726572a1b0b2a032a053b772b5a0b5a372b052a051a1b0b3a0b2a072b5b073b3a0b2a032a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5a372b052b2a5b0a5ba75) = box30328_3_gram203_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0xa37232a04296a37292a6a6b0605272b5a6726572a1b0b2a032a053b772b5a0b5a372b052a051a1b0b3a0b2a072b5b073b3a0b2a032a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5a372b052b2a5b0a5ba75 box30328_3_gram203_run0_eq (box30328_3_gram203_run32_eq)

private def box30328_3_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram203_run32 0 0 0 5 (145367422040525) false).map Grid.toRows)
private def box30328_3_gram203_left : Option (Grid 12) := box30328_3_gram203_leftRows.map Grid.ofRows
private theorem box30328_3_gram203_left_eq : splitChild? row30328Orientation.signs box30328_3_gram203_run32 0 0 0 5 (145367422040525) false = box30328_3_gram203_left := by decide +kernel

private def box30328_3_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram203_run32 0 0 0 5 (145367422040525) true).map Grid.toRows)
private def box30328_3_gram203_right : Option (Grid 12) := box30328_3_gram203_rightRows.map Grid.ofRows
private theorem box30328_3_gram203_right_eq : splitChild? row30328Orientation.signs box30328_3_gram203_run32 0 0 0 5 (145367422040525) true = box30328_3_gram203_right := by decide +kernel

private def box30328_3_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram203_left.bind (run row30328Orientation.signs 32 0x60b880b6867380736372876286a063b882b6a8538253a372a8b072a032a08650a8b780738753a25365a053106572a37286b1a6b072a032a0317071303120a0b561723172b052a05121508230))).map Grid.toRows)
private def box30328_3_gram204_run0 : Option (Grid 12) := box30328_3_gram204_run0Rows.map Grid.ofRows
private theorem box30328_3_gram204_run0_eq : (box30328_3_gram203_left.bind (run row30328Orientation.signs 32 0x60b880b6867380736372876286a063b882b6a8538253a372a8b072a032a08650a8b780738753a25365a053106572a37286b1a6b072a032a0317071303120a0b561723172b052a05121508230)) = box30328_3_gram204_run0 := by decide +kernel

private def box30328_3_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram204_run0.bind (run row30328Orientation.signs 6 0x60b880b68673807363728762))).map Grid.toRows)
private def box30328_3_gram204_run32 : Option (Grid 12) := box30328_3_gram204_run32Rows.map Grid.ofRows
private theorem box30328_3_gram204_run32_eq : (box30328_3_gram204_run0.bind (run row30328Orientation.signs 6 0x60b880b68673807363728762)) = box30328_3_gram204_run32 := by decide +kernel

private theorem box30328_3_gram204_run : box30328_3_gram203_left.bind (run row30328Orientation.signs 38 0x60b880b6867380736372876286a063b882b6a8538253a372a8b072a032a08650a8b780738753a25365a053106572a37286b1a6b072a032a0317071303120a0b561723172b052a05121508230) = box30328_3_gram204_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x60b880b6867380736372876286a063b882b6a8538253a372a8b072a032a08650a8b780738753a25365a053106572a37286b1a6b072a032a0317071303120a0b561723172b052a05121508230 box30328_3_gram204_run0_eq (box30328_3_gram204_run32_eq)

def box30328_3_gram204 : Tree 12 := .close 38 0x60b880b6867380736372876286a063b882b6a8538253a372a8b072a032a08650a8b780738753a25365a053106572a37286b1a6b072a032a0317071303120a0b561723172b052a05121508230
private theorem box30328_3_gram204_checked : box30328_3_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram203_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram204_run (by decide +kernel)

private def box30328_3_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram203_right.bind (run row30328Orientation.signs 32 0xa14242b1b4717461a241a421b2a07460421064a942a961a992a640a671a5a194a25374a2a672a37291726172a432a6b032a064a942a953b792a672b5a0b571a5a25397a2a672a372b0526052a432a051a6b0a1b0b3a0b2a032a043b853b792a6429672b5a0b5b0a5a253a6726572a372b0526052a051a6b0a1b0b3a0b2a032a064a953b792a672b5a0b5b0a5a2536572a372b0526052a432a051a6b0a1b065a0b3a0b2a032a043b853b772b5a0b5b0a5a253a372b0526052a051a6b0a1b0b3a0b2a032a0652053104210a0b5b0a53172b0526052a05140512150))).map Grid.toRows)
private def box30328_3_gram205_run0 : Option (Grid 12) := box30328_3_gram205_run0Rows.map Grid.ofRows
private theorem box30328_3_gram205_run0_eq : (box30328_3_gram203_right.bind (run row30328Orientation.signs 32 0xa14242b1b4717461a241a421b2a07460421064a942a961a992a640a671a5a194a25374a2a672a37291726172a432a6b032a064a942a953b792a672b5a0b571a5a25397a2a672a372b0526052a432a051a6b0a1b0b3a0b2a032a043b853b792a6429672b5a0b5b0a5a253a6726572a372b0526052a051a6b0a1b0b3a0b2a032a064a953b792a672b5a0b5b0a5a2536572a372b0526052a432a051a6b0a1b065a0b3a0b2a032a043b853b772b5a0b5b0a5a253a372b0526052a051a6b0a1b0b3a0b2a032a0652053104210a0b5b0a53172b0526052a05140512150)) = box30328_3_gram205_run0 := by decide +kernel

private def box30328_3_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram205_run0.bind (run row30328Orientation.signs 32 0xa14242b1b4717461a241a421b2a07460421064a942a961a992a640a671a5a194a25374a2a672a37291726172a432a6b032a064a942a953b792a672b5a0b571a5a25397a2a672a372b0526052a432a051a6b0a1b0b3a0b2a032a043b853b792a6429672b5a0b5b0a5a253a6726572a372b0526052a051a6b0a1b0b3a0b2a032a064a953b792a672b5a0b5b0a5a2536572a372b0526052a432a051))).map Grid.toRows)
private def box30328_3_gram205_run32 : Option (Grid 12) := box30328_3_gram205_run32Rows.map Grid.ofRows
private theorem box30328_3_gram205_run32_eq : (box30328_3_gram205_run0.bind (run row30328Orientation.signs 32 0xa14242b1b4717461a241a421b2a07460421064a942a961a992a640a671a5a194a25374a2a672a37291726172a432a6b032a064a942a953b792a672b5a0b571a5a25397a2a672a372b0526052a432a051a6b0a1b0b3a0b2a032a043b853b792a6429672b5a0b5b0a5a253a6726572a372b0526052a051a6b0a1b0b3a0b2a032a064a953b792a672b5a0b5b0a5a2536572a372b0526052a432a051)) = box30328_3_gram205_run32 := by decide +kernel

private def box30328_3_gram205_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram205_run32.bind (run row30328Orientation.signs 32 0xa14242b1b4717461a241a421b2a07460421064a942a961a992a640a671a5a194a25374a2a672a37291726172a432a6b032a064a942a953b792a672b5a0b571a5a25397a2a672a372b0526052a432a051a6b0a1b0b3a0b2a032a0))).map Grid.toRows)
private def box30328_3_gram205_run64 : Option (Grid 12) := box30328_3_gram205_run64Rows.map Grid.ofRows
private theorem box30328_3_gram205_run64_eq : (box30328_3_gram205_run32.bind (run row30328Orientation.signs 32 0xa14242b1b4717461a241a421b2a07460421064a942a961a992a640a671a5a194a25374a2a672a37291726172a432a6b032a064a942a953b792a672b5a0b571a5a25397a2a672a372b0526052a432a051a6b0a1b0b3a0b2a032a0)) = box30328_3_gram205_run64 := by decide +kernel

private def box30328_3_gram205_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram205_run64.bind (run row30328Orientation.signs 13 0xa14242b1b4717461a241a421b2a07460421064a942a961a992a6))).map Grid.toRows)
private def box30328_3_gram205_run96 : Option (Grid 12) := box30328_3_gram205_run96Rows.map Grid.ofRows
private theorem box30328_3_gram205_run96_eq : (box30328_3_gram205_run64.bind (run row30328Orientation.signs 13 0xa14242b1b4717461a241a421b2a07460421064a942a961a992a6)) = box30328_3_gram205_run96 := by decide +kernel

private theorem box30328_3_gram205_run : box30328_3_gram203_right.bind (run row30328Orientation.signs 109 0xa14242b1b4717461a241a421b2a07460421064a942a961a992a640a671a5a194a25374a2a672a37291726172a432a6b032a064a942a953b792a672b5a0b571a5a25397a2a672a372b0526052a432a051a6b0a1b0b3a0b2a032a043b853b792a6429672b5a0b5b0a5a253a6726572a372b0526052a051a6b0a1b0b3a0b2a032a064a953b792a672b5a0b5b0a5a2536572a372b0526052a432a051a6b0a1b065a0b3a0b2a032a043b853b772b5a0b5b0a5a253a372b0526052a051a6b0a1b0b3a0b2a032a0652053104210a0b5b0a53172b0526052a05140512150) = box30328_3_gram205_run96 :=
  run_from_eq row30328Orientation.signs 32 77 0xa14242b1b4717461a241a421b2a07460421064a942a961a992a640a671a5a194a25374a2a672a37291726172a432a6b032a064a942a953b792a672b5a0b571a5a25397a2a672a372b0526052a432a051a6b0a1b0b3a0b2a032a043b853b792a6429672b5a0b5b0a5a253a6726572a372b0526052a051a6b0a1b0b3a0b2a032a064a953b792a672b5a0b5b0a5a2536572a372b0526052a432a051a6b0a1b065a0b3a0b2a032a043b853b772b5a0b5b0a5a253a372b0526052a051a6b0a1b0b3a0b2a032a0652053104210a0b5b0a53172b0526052a05140512150 box30328_3_gram205_run0_eq (run_from_eq row30328Orientation.signs 32 45 0xa14242b1b4717461a241a421b2a07460421064a942a961a992a640a671a5a194a25374a2a672a37291726172a432a6b032a064a942a953b792a672b5a0b571a5a25397a2a672a372b0526052a432a051a6b0a1b0b3a0b2a032a043b853b792a6429672b5a0b5b0a5a253a6726572a372b0526052a051a6b0a1b0b3a0b2a032a064a953b792a672b5a0b5b0a5a2536572a372b0526052a432a051 box30328_3_gram205_run32_eq (run_from_eq row30328Orientation.signs 32 13 0xa14242b1b4717461a241a421b2a07460421064a942a961a992a640a671a5a194a25374a2a672a37291726172a432a6b032a064a942a953b792a672b5a0b571a5a25397a2a672a372b0526052a432a051a6b0a1b0b3a0b2a032a0 box30328_3_gram205_run64_eq (box30328_3_gram205_run96_eq)))

def box30328_3_gram205 : Tree 12 := .close 109 0xa14242b1b4717461a241a421b2a07460421064a942a961a992a640a671a5a194a25374a2a672a37291726172a432a6b032a064a942a953b792a672b5a0b571a5a25397a2a672a372b0526052a432a051a6b0a1b0b3a0b2a032a043b853b792a6429672b5a0b5b0a5a253a6726572a372b0526052a051a6b0a1b0b3a0b2a032a064a953b792a672b5a0b5b0a5a2536572a372b0526052a432a051a6b0a1b065a0b3a0b2a032a043b853b772b5a0b5b0a5a253a372b0526052a051a6b0a1b0b3a0b2a032a0652053104210a0b5b0a53172b0526052a05140512150
private theorem box30328_3_gram205_checked : box30328_3_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram203_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram205_run (by decide +kernel)

def box30328_3_gram203 : Tree 12 := .split 44 0xa37232a04296a37292a6a6b0605272b5a6726572a1b0b2a032a053b772b5a0b5a372b052a051a1b0b3a0b2a072b5b073b3a0b2a032a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5a372b052b2a5b0a5ba75 0 5 (145367422040525) box30328_3_gram204 box30328_3_gram205
private theorem box30328_3_gram203_checked : box30328_3_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram201_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram203_run box30328_3_gram203_left_eq box30328_3_gram203_right_eq box30328_3_gram204_checked box30328_3_gram205_checked

def box30328_3_gram201 : Tree 12 := .split 2 0x32707250 5 7 (-181594186095601) box30328_3_gram202 box30328_3_gram203
private theorem box30328_3_gram201_checked : box30328_3_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram200_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram201_run box30328_3_gram201_left_eq box30328_3_gram201_right_eq box30328_3_gram202_checked box30328_3_gram203_checked

private def box30328_3_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram200_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_3_gram206_run0 : Option (Grid 12) := box30328_3_gram206_run0Rows.map Grid.ofRows
private theorem box30328_3_gram206_run0_eq : (box30328_3_gram200_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_3_gram206_run0 := by decide +kernel

private theorem box30328_3_gram206_run : box30328_3_gram200_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_3_gram206_run0 :=
  box30328_3_gram206_run0_eq

def box30328_3_gram206 : Tree 12 := .close 1 0x7150
private theorem box30328_3_gram206_checked : box30328_3_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram200_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram206_run (by decide +kernel)

def box30328_3_gram200 : Tree 12 := .split 2 0x61522150 0 7 (133535555458154) box30328_3_gram201 box30328_3_gram206
private theorem box30328_3_gram200_checked : box30328_3_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram194_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram200_run box30328_3_gram200_left_eq box30328_3_gram200_right_eq box30328_3_gram201_checked box30328_3_gram206_checked

def box30328_3_gram194 : Tree 12 := .split 2 0xb2a5ba75 0 5 (133535555458154) box30328_3_gram195 box30328_3_gram200
theorem box30328_3_gram194_checked : box30328_3_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram193_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram194_run box30328_3_gram194_left_eq box30328_3_gram194_right_eq box30328_3_gram195_checked box30328_3_gram200_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
