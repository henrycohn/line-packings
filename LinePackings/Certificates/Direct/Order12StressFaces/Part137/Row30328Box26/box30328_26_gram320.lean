module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_26_gram320_run : box30328_26_gram319_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram319_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram319_left

private def box30328_26_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram319_left 0 0 0 5 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram320_left : Option (Grid 12) := box30328_26_gram320_leftRows.map Grid.ofRows
private theorem box30328_26_gram320_left_eq : splitChild? row30328Orientation.signs box30328_26_gram319_left 0 0 0 5 (140865401964689) false = box30328_26_gram320_left := by decide +kernel

private def box30328_26_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram319_left 0 0 0 5 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram320_right : Option (Grid 12) := box30328_26_gram320_rightRows.map Grid.ofRows
private theorem box30328_26_gram320_right_eq : splitChild? row30328Orientation.signs box30328_26_gram319_left 0 0 0 5 (140865401964689) true = box30328_26_gram320_right := by decide +kernel

private def box30328_26_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram320_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_26_gram321_run0 : Option (Grid 12) := box30328_26_gram321_run0Rows.map Grid.ofRows
private theorem box30328_26_gram321_run0_eq : (box30328_26_gram320_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_26_gram321_run0 := by decide +kernel

private theorem box30328_26_gram321_run : box30328_26_gram320_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_26_gram321_run0 :=
  box30328_26_gram321_run0_eq

private def box30328_26_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram321_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram321_left : Option (Grid 12) := box30328_26_gram321_leftRows.map Grid.ofRows
private theorem box30328_26_gram321_left_eq : splitChild? row30328Orientation.signs box30328_26_gram321_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram321_left := by decide +kernel

private def box30328_26_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram321_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram321_right : Option (Grid 12) := box30328_26_gram321_rightRows.map Grid.ofRows
private theorem box30328_26_gram321_right_eq : splitChild? row30328Orientation.signs box30328_26_gram321_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram321_right := by decide +kernel

private def box30328_26_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram321_left.bind (run row30328Orientation.signs 25 0x70a5a075a07250717120a2b572b571a5b275a051a1b07210a0b772b571a5b052a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram322_run0 : Option (Grid 12) := box30328_26_gram322_run0Rows.map Grid.ofRows
private theorem box30328_26_gram322_run0_eq : (box30328_26_gram321_left.bind (run row30328Orientation.signs 25 0x70a5a075a07250717120a2b572b571a5b275a051a1b07210a0b772b571a5b052a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_26_gram322_run0 := by decide +kernel

private theorem box30328_26_gram322_run : box30328_26_gram321_left.bind (run row30328Orientation.signs 25 0x70a5a075a07250717120a2b572b571a5b275a051a1b07210a0b772b571a5b052a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_26_gram322_run0 :=
  box30328_26_gram322_run0_eq

def box30328_26_gram322 : Tree 12 := .close 25 0x70a5a075a07250717120a2b572b571a5b275a051a1b07210a0b772b571a5b052a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_26_gram322_checked : box30328_26_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram321_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram322_run (by decide +kernel)

private def box30328_26_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram321_right.bind (run row30328Orientation.signs 11 0x70a5a075a051a120a0b7b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram323_run0 : Option (Grid 12) := box30328_26_gram323_run0Rows.map Grid.ofRows
private theorem box30328_26_gram323_run0_eq : (box30328_26_gram321_right.bind (run row30328Orientation.signs 11 0x70a5a075a051a120a0b7b0a5b052a051a1b5b2a5ba75)) = box30328_26_gram323_run0 := by decide +kernel

private theorem box30328_26_gram323_run : box30328_26_gram321_right.bind (run row30328Orientation.signs 11 0x70a5a075a051a120a0b7b0a5b052a051a1b5b2a5ba75) = box30328_26_gram323_run0 :=
  box30328_26_gram323_run0_eq

def box30328_26_gram323 : Tree 12 := .close 11 0x70a5a075a051a120a0b7b0a5b052a051a1b5b2a5ba75
private theorem box30328_26_gram323_checked : box30328_26_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram321_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram323_run (by decide +kernel)

def box30328_26_gram321 : Tree 12 := .split 1 0x2150 5 7 (-147645824329605) box30328_26_gram322 box30328_26_gram323
private theorem box30328_26_gram321_checked : box30328_26_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram320_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram321_run box30328_26_gram321_left_eq box30328_26_gram321_right_eq box30328_26_gram322_checked box30328_26_gram323_checked

private def box30328_26_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram320_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_26_gram324_run0 : Option (Grid 12) := box30328_26_gram324_run0Rows.map Grid.ofRows
private theorem box30328_26_gram324_run0_eq : (box30328_26_gram320_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_26_gram324_run0 := by decide +kernel

private theorem box30328_26_gram324_run : box30328_26_gram320_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_26_gram324_run0 :=
  box30328_26_gram324_run0_eq

private def box30328_26_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram324_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram324_left : Option (Grid 12) := box30328_26_gram324_leftRows.map Grid.ofRows
private theorem box30328_26_gram324_left_eq : splitChild? row30328Orientation.signs box30328_26_gram324_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram324_left := by decide +kernel

private def box30328_26_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram324_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram324_right : Option (Grid 12) := box30328_26_gram324_rightRows.map Grid.ofRows
private theorem box30328_26_gram324_right_eq : splitChild? row30328Orientation.signs box30328_26_gram324_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram324_right := by decide +kernel

private def box30328_26_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram324_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram325_run0 : Option (Grid 12) := box30328_26_gram325_run0Rows.map Grid.ofRows
private theorem box30328_26_gram325_run0_eq : (box30328_26_gram324_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_26_gram325_run0 := by decide +kernel

private theorem box30328_26_gram325_run : box30328_26_gram324_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_26_gram325_run0 :=
  box30328_26_gram325_run0_eq

private def box30328_26_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram325_run0 0 0 0 5 (152183712950925) false).map Grid.toRows)
private def box30328_26_gram325_left : Option (Grid 12) := box30328_26_gram325_leftRows.map Grid.ofRows
private theorem box30328_26_gram325_left_eq : splitChild? row30328Orientation.signs box30328_26_gram325_run0 0 0 0 5 (152183712950925) false = box30328_26_gram325_left := by decide +kernel

private def box30328_26_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram325_run0 0 0 0 5 (152183712950925) true).map Grid.toRows)
private def box30328_26_gram325_right : Option (Grid 12) := box30328_26_gram325_rightRows.map Grid.ofRows
private theorem box30328_26_gram325_right_eq : splitChild? row30328Orientation.signs box30328_26_gram325_run0 0 0 0 5 (152183712950925) true = box30328_26_gram325_right := by decide +kernel

private def box30328_26_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram325_left.bind (run row30328Orientation.signs 32 0x2185827581949872857291728172873272a0321031b782b692a6a2b5b1a5b275a17587658273865397a2657263725372a072a6b071b072a032a0b3703170531063b831b792a6a2b5b1a58675b275a1758765a6726572a372a0726072b07171b0b3a072a032a0ba70a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a05171b0a1207210a0b771a5a172b052b27171b072a071203120a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_26_gram326_run0 : Option (Grid 12) := box30328_26_gram326_run0Rows.map Grid.ofRows
private theorem box30328_26_gram326_run0_eq : (box30328_26_gram325_left.bind (run row30328Orientation.signs 32 0x2185827581949872857291728172873272a0321031b782b692a6a2b5b1a5b275a17587658273865397a2657263725372a072a6b071b072a032a0b3703170531063b831b792a6a2b5b1a58675b275a1758765a6726572a372a0726072b07171b0b3a072a032a0ba70a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a05171b0a1207210a0b771a5a172b052b27171b072a071203120a0b7b0a7b052a0512150)) = box30328_26_gram326_run0 := by decide +kernel

private def box30328_26_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram326_run0.bind (run row30328Orientation.signs 32 0x2185827581949872857291728172873272a0321031b782b692a6a2b5b1a5b275a17587658273865397a2657263725372a072a6b071b072a032a0b3703170531063b831b792a6a2b5b1a58675b275a1758765a6726572a372a0726072b07171b0b3a0))).map Grid.toRows)
private def box30328_26_gram326_run32 : Option (Grid 12) := box30328_26_gram326_run32Rows.map Grid.ofRows
private theorem box30328_26_gram326_run32_eq : (box30328_26_gram326_run0.bind (run row30328Orientation.signs 32 0x2185827581949872857291728172873272a0321031b782b692a6a2b5b1a5b275a17587658273865397a2657263725372a072a6b071b072a032a0b3703170531063b831b792a6a2b5b1a58675b275a1758765a6726572a372a0726072b07171b0b3a0)) = box30328_26_gram326_run32 := by decide +kernel

private def box30328_26_gram326_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram326_run32.bind (run row30328Orientation.signs 17 0x2185827581949872857291728172873272a0321031b782b692a6a2b5b1a5b275a175))).map Grid.toRows)
private def box30328_26_gram326_run64 : Option (Grid 12) := box30328_26_gram326_run64Rows.map Grid.ofRows
private theorem box30328_26_gram326_run64_eq : (box30328_26_gram326_run32.bind (run row30328Orientation.signs 17 0x2185827581949872857291728172873272a0321031b782b692a6a2b5b1a5b275a175)) = box30328_26_gram326_run64 := by decide +kernel

private theorem box30328_26_gram326_run : box30328_26_gram325_left.bind (run row30328Orientation.signs 81 0x2185827581949872857291728172873272a0321031b782b692a6a2b5b1a5b275a17587658273865397a2657263725372a072a6b071b072a032a0b3703170531063b831b792a6a2b5b1a58675b275a1758765a6726572a372a0726072b07171b0b3a072a032a0ba70a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a05171b0a1207210a0b771a5a172b052b27171b072a071203120a0b7b0a7b052a0512150) = box30328_26_gram326_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x2185827581949872857291728172873272a0321031b782b692a6a2b5b1a5b275a17587658273865397a2657263725372a072a6b071b072a032a0b3703170531063b831b792a6a2b5b1a58675b275a1758765a6726572a372a0726072b07171b0b3a072a032a0ba70a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a05171b0a1207210a0b771a5a172b052b27171b072a071203120a0b7b0a7b052a0512150 box30328_26_gram326_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x2185827581949872857291728172873272a0321031b782b692a6a2b5b1a5b275a17587658273865397a2657263725372a072a6b071b072a032a0b3703170531063b831b792a6a2b5b1a58675b275a1758765a6726572a372a0726072b07171b0b3a0 box30328_26_gram326_run32_eq (box30328_26_gram326_run64_eq))

def box30328_26_gram326 : Tree 12 := .close 81 0x2185827581949872857291728172873272a0321031b782b692a6a2b5b1a5b275a17587658273865397a2657263725372a072a6b071b072a032a0b3703170531063b831b792a6a2b5b1a58675b275a1758765a6726572a372a0726072b07171b0b3a072a032a0ba70a370a0b7b0a7a2b572b5b1a571a5b275a175b052b271a05171b0a1207210a0b771a5a172b052b27171b072a071203120a0b7b0a7b052a0512150
private theorem box30328_26_gram326_checked : box30328_26_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram325_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram326_run (by decide +kernel)

private def box30328_26_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram325_right.bind (run row30328Orientation.signs 32 0x80738052853232a082767685728587658653a25382535382a372637287328532653232a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05165b071b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a0726072b052b271b071a05165b071b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a072b571a56372a172a072b052b271b071a051a1b071b072a03270721072b5a0b571a5b0a5b052b271a051a1b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_26_gram327_run0 : Option (Grid 12) := box30328_26_gram327_run0Rows.map Grid.ofRows
private theorem box30328_26_gram327_run0_eq : (box30328_26_gram325_right.bind (run row30328Orientation.signs 32 0x80738052853232a082767685728587658653a25382535382a372637287328532653232a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05165b071b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a0726072b052b271b071a05165b071b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a072b571a56372a172a072b052b271b071a051a1b071b072a03270721072b5a0b571a5b0a5b052b271a051a1b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_26_gram327_run0 := by decide +kernel

private def box30328_26_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram327_run0.bind (run row30328Orientation.signs 32 0x80738052853232a082767685728587658653a25382535382a372637287328532653232a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05165b071b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a0726072b052b271b071a05165b071b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a072b571a56372a172a072))).map Grid.toRows)
private def box30328_26_gram327_run32 : Option (Grid 12) := box30328_26_gram327_run32Rows.map Grid.ofRows
private theorem box30328_26_gram327_run32_eq : (box30328_26_gram327_run0.bind (run row30328Orientation.signs 32 0x80738052853232a082767685728587658653a25382535382a372637287328532653232a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05165b071b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a0726072b052b271b071a05165b071b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a072b571a56372a172a072)) = box30328_26_gram327_run32 := by decide +kernel

private def box30328_26_gram327_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram327_run32.bind (run row30328Orientation.signs 32 0x80738052853232a082767685728587658653a25382535382a372637287328532653232a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05165b071b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a0726072b052b271b071a05165b071b0b3a072a032a063703170a2b5b1a5))).map Grid.toRows)
private def box30328_26_gram327_run64 : Option (Grid 12) := box30328_26_gram327_run64Rows.map Grid.ofRows
private theorem box30328_26_gram327_run64_eq : (box30328_26_gram327_run32.bind (run row30328Orientation.signs 32 0x80738052853232a082767685728587658653a25382535382a372637287328532653232a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05165b071b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a0726072b052b271b071a05165b071b0b3a072a032a063703170a2b5b1a5)) = box30328_26_gram327_run64 := by decide +kernel

private def box30328_26_gram327_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram327_run64.bind (run row30328Orientation.signs 32 0x80738052853232a082767685728587658653a25382535382a372637287328532653232a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071))).map Grid.toRows)
private def box30328_26_gram327_run96 : Option (Grid 12) := box30328_26_gram327_run96Rows.map Grid.ofRows
private theorem box30328_26_gram327_run96_eq : (box30328_26_gram327_run64.bind (run row30328Orientation.signs 32 0x80738052853232a082767685728587658653a25382535382a372637287328532653232a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071)) = box30328_26_gram327_run96 := by decide +kernel

private def box30328_26_gram327_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram327_run96.bind (run row30328Orientation.signs 13 0x80738052853232a082767685728587658653a25382535382a372))).map Grid.toRows)
private def box30328_26_gram327_run128 : Option (Grid 12) := box30328_26_gram327_run128Rows.map Grid.ofRows
private theorem box30328_26_gram327_run128_eq : (box30328_26_gram327_run96.bind (run row30328Orientation.signs 13 0x80738052853232a082767685728587658653a25382535382a372)) = box30328_26_gram327_run128 := by decide +kernel

private theorem box30328_26_gram327_run : box30328_26_gram325_right.bind (run row30328Orientation.signs 141 0x80738052853232a082767685728587658653a25382535382a372637287328532653232a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05165b071b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a0726072b052b271b071a05165b071b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a072b571a56372a172a072b052b271b071a051a1b071b072a03270721072b5a0b571a5b0a5b052b271a051a1b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_26_gram327_run128 :=
  run_from_eq row30328Orientation.signs 32 109 0x80738052853232a082767685728587658653a25382535382a372637287328532653232a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05165b071b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a0726072b052b271b071a05165b071b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a072b571a56372a172a072b052b271b071a051a1b071b072a03270721072b5a0b571a5b0a5b052b271a051a1b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_26_gram327_run0_eq (run_from_eq row30328Orientation.signs 32 77 0x80738052853232a082767685728587658653a25382535382a372637287328532653232a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05165b071b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a0726072b052b271b071a05165b071b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a072b571a56372a172a072 box30328_26_gram327_run32_eq (run_from_eq row30328Orientation.signs 32 45 0x80738052853232a082767685728587658653a25382535382a372637287328532653232a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05165b071b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a0726072b052b271b071a05165b071b0b3a072a032a063703170a2b5b1a5 box30328_26_gram327_run64_eq (run_from_eq row30328Orientation.signs 32 13 0x80738052853232a082767685728587658653a25382535382a372637287328532653232a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071 box30328_26_gram327_run96_eq (box30328_26_gram327_run128_eq))))

def box30328_26_gram327 : Tree 12 := .close 141 0x80738052853232a082767685728587658653a25382535382a372637287328532653232a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05165b071b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a0726072b052b271b071a05165b071b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a05171b072a032a0a2b5b1a5a175a372a072b052b271b071a051a1b071b072a072b571a56372a172a072b052b271b071a051a1b071b072a03270721072b5a0b571a5b0a5b052b271a051a1b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150
private theorem box30328_26_gram327_checked : box30328_26_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram325_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram327_run (by decide +kernel)

def box30328_26_gram325 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (152183712950925) box30328_26_gram326 box30328_26_gram327
private theorem box30328_26_gram325_checked : box30328_26_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram324_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram325_run box30328_26_gram325_left_eq box30328_26_gram325_right_eq box30328_26_gram326_checked box30328_26_gram327_checked

private def box30328_26_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram324_right.bind (run row30328Orientation.signs 32 0x652060b8658780b660758765867380736572637260725072b0527052873282a072a032a0a830a0b7b0a782b680b6a2b5a8758675b275876580736572a3726072b052a05172a032a0ba70a370a120a0b7a2b572b58675b27587656572b052a051a1b072a0b210b0a7a051a120a0b772b5b052b2a6a051a6b765a7a1b5ba75))).map Grid.toRows)
private def box30328_26_gram328_run0 : Option (Grid 12) := box30328_26_gram328_run0Rows.map Grid.ofRows
private theorem box30328_26_gram328_run0_eq : (box30328_26_gram324_right.bind (run row30328Orientation.signs 32 0x652060b8658780b660758765867380736572637260725072b0527052873282a072a032a0a830a0b7b0a782b680b6a2b5a8758675b275876580736572a3726072b052a05172a032a0ba70a370a120a0b7a2b572b58675b27587656572b052a051a1b072a0b210b0a7a051a120a0b772b5b052b2a6a051a6b765a7a1b5ba75)) = box30328_26_gram328_run0 := by decide +kernel

private def box30328_26_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram328_run0.bind (run row30328Orientation.signs 31 0x652060b8658780b660758765867380736572637260725072b0527052873282a072a032a0a830a0b7b0a782b680b6a2b5a8758675b275876580736572a372))).map Grid.toRows)
private def box30328_26_gram328_run32 : Option (Grid 12) := box30328_26_gram328_run32Rows.map Grid.ofRows
private theorem box30328_26_gram328_run32_eq : (box30328_26_gram328_run0.bind (run row30328Orientation.signs 31 0x652060b8658780b660758765867380736572637260725072b0527052873282a072a032a0a830a0b7b0a782b680b6a2b5a8758675b275876580736572a372)) = box30328_26_gram328_run32 := by decide +kernel

private theorem box30328_26_gram328_run : box30328_26_gram324_right.bind (run row30328Orientation.signs 63 0x652060b8658780b660758765867380736572637260725072b0527052873282a072a032a0a830a0b7b0a782b680b6a2b5a8758675b275876580736572a3726072b052a05172a032a0ba70a370a120a0b7a2b572b58675b27587656572b052a051a1b072a0b210b0a7a051a120a0b772b5b052b2a6a051a6b765a7a1b5ba75) = box30328_26_gram328_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x652060b8658780b660758765867380736572637260725072b0527052873282a072a032a0a830a0b7b0a782b680b6a2b5a8758675b275876580736572a3726072b052a05172a032a0ba70a370a120a0b7a2b572b58675b27587656572b052a051a1b072a0b210b0a7a051a120a0b772b5b052b2a6a051a6b765a7a1b5ba75 box30328_26_gram328_run0_eq (box30328_26_gram328_run32_eq)

def box30328_26_gram328 : Tree 12 := .close 63 0x652060b8658780b660758765867380736572637260725072b0527052873282a072a032a0a830a0b7b0a782b680b6a2b5a8758675b275876580736572a3726072b052a05172a032a0ba70a370a120a0b7a2b572b58675b27587656572b052a051a1b072a0b210b0a7a051a120a0b772b5b052b2a6a051a6b765a7a1b5ba75
private theorem box30328_26_gram328_checked : box30328_26_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram324_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram328_run (by decide +kernel)

def box30328_26_gram324 : Tree 12 := .split 1 0x2150 5 7 (-147645824329605) box30328_26_gram325 box30328_26_gram328
private theorem box30328_26_gram324_checked : box30328_26_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram320_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram324_run box30328_26_gram324_left_eq box30328_26_gram324_right_eq box30328_26_gram325_checked box30328_26_gram328_checked

def box30328_26_gram320 : Tree 12 := .split 0 0x0 0 5 (140865401964689) box30328_26_gram321 box30328_26_gram324
theorem box30328_26_gram320_checked : box30328_26_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram319_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram320_run box30328_26_gram320_left_eq box30328_26_gram320_right_eq box30328_26_gram321_checked box30328_26_gram324_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
