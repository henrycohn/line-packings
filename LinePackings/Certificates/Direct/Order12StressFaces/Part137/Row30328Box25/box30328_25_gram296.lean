module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_25_gram296_run : box30328_25_gram295_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram295_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram295_left

private def box30328_25_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram295_left 0 0 0 5 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram296_left : Option (Grid 12) := box30328_25_gram296_leftRows.map Grid.ofRows
private theorem box30328_25_gram296_left_eq : splitChild? row30328Orientation.signs box30328_25_gram295_left 0 0 0 5 (140544712837054) false = box30328_25_gram296_left := by decide +kernel

private def box30328_25_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram295_left 0 0 0 5 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram296_right : Option (Grid 12) := box30328_25_gram296_rightRows.map Grid.ofRows
private theorem box30328_25_gram296_right_eq : splitChild? row30328Orientation.signs box30328_25_gram295_left 0 0 0 5 (140544712837054) true = box30328_25_gram296_right := by decide +kernel

private def box30328_25_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram296_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_25_gram297_run0 : Option (Grid 12) := box30328_25_gram297_run0Rows.map Grid.ofRows
private theorem box30328_25_gram297_run0_eq : (box30328_25_gram296_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_25_gram297_run0 := by decide +kernel

private theorem box30328_25_gram297_run : box30328_25_gram296_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_25_gram297_run0 :=
  box30328_25_gram297_run0_eq

private def box30328_25_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram297_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram297_left : Option (Grid 12) := box30328_25_gram297_leftRows.map Grid.ofRows
private theorem box30328_25_gram297_left_eq : splitChild? row30328Orientation.signs box30328_25_gram297_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram297_left := by decide +kernel

private def box30328_25_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram297_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram297_right : Option (Grid 12) := box30328_25_gram297_rightRows.map Grid.ofRows
private theorem box30328_25_gram297_right_eq : splitChild? row30328Orientation.signs box30328_25_gram297_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram297_right := by decide +kernel

private def box30328_25_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram297_left.bind (run row30328Orientation.signs 20 0x50a770a5a075a072a051a1b07210a0b772b571a5b052a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram298_run0 : Option (Grid 12) := box30328_25_gram298_run0Rows.map Grid.ofRows
private theorem box30328_25_gram298_run0_eq : (box30328_25_gram297_left.bind (run row30328Orientation.signs 20 0x50a770a5a075a072a051a1b07210a0b772b571a5b052a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_25_gram298_run0 := by decide +kernel

private theorem box30328_25_gram298_run : box30328_25_gram297_left.bind (run row30328Orientation.signs 20 0x50a770a5a075a072a051a1b07210a0b772b571a5b052a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_25_gram298_run0 :=
  box30328_25_gram298_run0_eq

def box30328_25_gram298 : Tree 12 := .close 20 0x50a770a5a075a072a051a1b07210a0b772b571a5b052a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_25_gram298_checked : box30328_25_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram297_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram298_run (by decide +kernel)

private def box30328_25_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram297_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75))).map Grid.toRows)
private def box30328_25_gram299_run0 : Option (Grid 12) := box30328_25_gram299_run0Rows.map Grid.ofRows
private theorem box30328_25_gram299_run0_eq : (box30328_25_gram297_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75)) = box30328_25_gram299_run0 := by decide +kernel

private theorem box30328_25_gram299_run : box30328_25_gram297_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75) = box30328_25_gram299_run0 :=
  box30328_25_gram299_run0_eq

def box30328_25_gram299 : Tree 12 := .close 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75
private theorem box30328_25_gram299_checked : box30328_25_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram297_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram299_run (by decide +kernel)

def box30328_25_gram297 : Tree 12 := .split 1 0x2150 5 7 (-147067109458813) box30328_25_gram298 box30328_25_gram299
private theorem box30328_25_gram297_checked : box30328_25_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram296_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram297_run box30328_25_gram297_left_eq box30328_25_gram297_right_eq box30328_25_gram298_checked box30328_25_gram299_checked

private def box30328_25_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram296_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_25_gram300_run0 : Option (Grid 12) := box30328_25_gram300_run0Rows.map Grid.ofRows
private theorem box30328_25_gram300_run0_eq : (box30328_25_gram296_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_25_gram300_run0 := by decide +kernel

private theorem box30328_25_gram300_run : box30328_25_gram296_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_25_gram300_run0 :=
  box30328_25_gram300_run0_eq

private def box30328_25_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram300_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram300_left : Option (Grid 12) := box30328_25_gram300_leftRows.map Grid.ofRows
private theorem box30328_25_gram300_left_eq : splitChild? row30328Orientation.signs box30328_25_gram300_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram300_left := by decide +kernel

private def box30328_25_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram300_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram300_right : Option (Grid 12) := box30328_25_gram300_rightRows.map Grid.ofRows
private theorem box30328_25_gram300_right_eq : splitChild? row30328Orientation.signs box30328_25_gram300_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram300_right := by decide +kernel

private def box30328_25_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram300_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram301_run0 : Option (Grid 12) := box30328_25_gram301_run0Rows.map Grid.ofRows
private theorem box30328_25_gram301_run0_eq : (box30328_25_gram300_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_25_gram301_run0 := by decide +kernel

private theorem box30328_25_gram301_run : box30328_25_gram300_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_25_gram301_run0 :=
  box30328_25_gram301_run0_eq

private def box30328_25_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram301_run0 0 0 0 5 (151885685685651) false).map Grid.toRows)
private def box30328_25_gram301_left : Option (Grid 12) := box30328_25_gram301_leftRows.map Grid.ofRows
private theorem box30328_25_gram301_left_eq : splitChild? row30328Orientation.signs box30328_25_gram301_run0 0 0 0 5 (151885685685651) false = box30328_25_gram301_left := by decide +kernel

private def box30328_25_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram301_run0 0 0 0 5 (151885685685651) true).map Grid.toRows)
private def box30328_25_gram301_right : Option (Grid 12) := box30328_25_gram301_rightRows.map Grid.ofRows
private theorem box30328_25_gram301_right_eq : splitChild? row30328Orientation.signs box30328_25_gram301_run0 0 0 0 5 (151885685685651) true = box30328_25_gram301_right := by decide +kernel

private def box30328_25_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram301_left.bind (run row30328Orientation.signs 32 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a07253a072a032a063b8a2b58675b27587656572a372a072b3a072a032a0ba70a0b7a2b572b5b275a372b052b271b071a0513270a1207210a0b772b571a5a172b052b27171b072a07120a0b7b0a7b052a05153702150))).map Grid.toRows)
private def box30328_25_gram302_run0 : Option (Grid 12) := box30328_25_gram302_run0Rows.map Grid.ofRows
private theorem box30328_25_gram302_run0_eq : (box30328_25_gram301_left.bind (run row30328Orientation.signs 32 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a07253a072a032a063b8a2b58675b27587656572a372a072b3a072a032a0ba70a0b7a2b572b5b275a372b052b271b071a0513270a1207210a0b772b571a5a172b052b27171b072a07120a0b7b0a7b052a05153702150)) = box30328_25_gram302_run0 := by decide +kernel

private def box30328_25_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram302_run0.bind (run row30328Orientation.signs 31 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a07253a072a032a063b8a2b58675b27587656572a372))).map Grid.toRows)
private def box30328_25_gram302_run32 : Option (Grid 12) := box30328_25_gram302_run32Rows.map Grid.ofRows
private theorem box30328_25_gram302_run32_eq : (box30328_25_gram302_run0.bind (run row30328Orientation.signs 31 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a07253a072a032a063b8a2b58675b27587656572a372)) = box30328_25_gram302_run32 := by decide +kernel

private theorem box30328_25_gram302_run : box30328_25_gram301_left.bind (run row30328Orientation.signs 63 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a07253a072a032a063b8a2b58675b27587656572a372a072b3a072a032a0ba70a0b7a2b572b5b275a372b052b271b071a0513270a1207210a0b772b571a5a172b052b27171b072a07120a0b7b0a7b052a05153702150) = box30328_25_gram302_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a07253a072a032a063b8a2b58675b27587656572a372a072b3a072a032a0ba70a0b7a2b572b5b275a372b052b271b071a0513270a1207210a0b772b571a5a172b052b27171b072a07120a0b7b0a7b052a05153702150 box30328_25_gram302_run0_eq (box30328_25_gram302_run32_eq)

def box30328_25_gram302 : Tree 12 := .close 63 0x6583856353826372537276328532653272a032a063b882b6a2b5b275827386536572a37263725372a07253a072a032a063b8a2b58675b27587656572a372a072b3a072a032a0ba70a0b7a2b572b5b275a372b052b271b071a0513270a1207210a0b772b571a5a172b052b27171b072a07120a0b7b0a7b052a05153702150
private theorem box30328_25_gram302_checked : box30328_25_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram301_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram302_run (by decide +kernel)

private def box30328_25_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram301_right.bind (run row30328Orientation.signs 32 0x32868276327672b576856385b265658372638653825353826372873276328532653272a032a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05171b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a072b052b271b071a05171b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a051a1b071b065a072a032a072b5b1a571a5a175a3726372a0726072b052b271b071a051a1b071b032707210a0b772b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_25_gram303_run0 : Option (Grid 12) := box30328_25_gram303_run0Rows.map Grid.ofRows
private theorem box30328_25_gram303_run0_eq : (box30328_25_gram301_right.bind (run row30328Orientation.signs 32 0x32868276327672b576856385b265658372638653825353826372873276328532653272a032a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05171b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a072b052b271b071a05171b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a051a1b071b065a072a032a072b5b1a571a5a175a3726372a0726072b052b271b071a051a1b071b032707210a0b772b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_25_gram303_run0 := by decide +kernel

private def box30328_25_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram303_run0.bind (run row30328Orientation.signs 32 0x32868276327672b576856385b265658372638653825353826372873276328532653272a032a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05171b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a072b052b271b071a05171b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a051a1b071b065a072a032a072b5b1a571a5a175a3726372a0726072b052))).map Grid.toRows)
private def box30328_25_gram303_run32 : Option (Grid 12) := box30328_25_gram303_run32Rows.map Grid.ofRows
private theorem box30328_25_gram303_run32_eq : (box30328_25_gram303_run0.bind (run row30328Orientation.signs 32 0x32868276327672b576856385b265658372638653825353826372873276328532653272a032a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05171b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a072b052b271b071a05171b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a051a1b071b065a072a032a072b5b1a571a5a175a3726372a0726072b052)) = box30328_25_gram303_run32 := by decide +kernel

private def box30328_25_gram303_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram303_run32.bind (run row30328Orientation.signs 32 0x32868276327672b576856385b265658372638653825353826372873276328532653272a032a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05171b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a072b052b271b071a05171b0b3a0))).map Grid.toRows)
private def box30328_25_gram303_run64 : Option (Grid 12) := box30328_25_gram303_run64Rows.map Grid.ofRows
private theorem box30328_25_gram303_run64_eq : (box30328_25_gram303_run32.bind (run row30328Orientation.signs 32 0x32868276327672b576856385b265658372638653825353826372873276328532653272a032a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05171b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a072b052b271b071a05171b0b3a0)) = box30328_25_gram303_run64 := by decide +kernel

private def box30328_25_gram303_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram303_run64.bind (run row30328Orientation.signs 32 0x32868276327672b576856385b265658372638653825353826372873276328532653272a032a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5))).map Grid.toRows)
private def box30328_25_gram303_run96 : Option (Grid 12) := box30328_25_gram303_run96Rows.map Grid.ofRows
private theorem box30328_25_gram303_run96_eq : (box30328_25_gram303_run64.bind (run row30328Orientation.signs 32 0x32868276327672b576856385b265658372638653825353826372873276328532653272a032a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5)) = box30328_25_gram303_run96 := by decide +kernel

private def box30328_25_gram303_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram303_run96.bind (run row30328Orientation.signs 5 0x32868276327672b57685))).map Grid.toRows)
private def box30328_25_gram303_run128 : Option (Grid 12) := box30328_25_gram303_run128Rows.map Grid.ofRows
private theorem box30328_25_gram303_run128_eq : (box30328_25_gram303_run96.bind (run row30328Orientation.signs 5 0x32868276327672b57685)) = box30328_25_gram303_run128 := by decide +kernel

private theorem box30328_25_gram303_run : box30328_25_gram301_right.bind (run row30328Orientation.signs 133 0x32868276327672b576856385b265658372638653825353826372873276328532653272a032a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05171b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a072b052b271b071a05171b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a051a1b071b065a072a032a072b5b1a571a5a175a3726372a0726072b052b271b071a051a1b071b032707210a0b772b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_25_gram303_run128 :=
  run_from_eq row30328Orientation.signs 32 101 0x32868276327672b576856385b265658372638653825353826372873276328532653272a032a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05171b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a072b052b271b071a05171b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a051a1b071b065a072a032a072b5b1a571a5a175a3726372a0726072b052b271b071a051a1b071b032707210a0b772b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_25_gram303_run0_eq (run_from_eq row30328Orientation.signs 32 69 0x32868276327672b576856385b265658372638653825353826372873276328532653272a032a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05171b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a072b052b271b071a05171b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a051a1b071b065a072a032a072b5b1a571a5a175a3726372a0726072b052 box30328_25_gram303_run32_eq (run_from_eq row30328Orientation.signs 32 37 0x32868276327672b576856385b265658372638653825353826372873276328532653272a032a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05171b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a072b052b271b071a05171b0b3a0 box30328_25_gram303_run64_eq (run_from_eq row30328Orientation.signs 32 5 0x32868276327672b576856385b265658372638653825353826372873276328532653272a032a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5 box30328_25_gram303_run96_eq (box30328_25_gram303_run128_eq))))

def box30328_25_gram303 : Tree 12 := .close 133 0x32868276327672b576856385b265658372638653825353826372873276328532653272a032a063b882b6a2b5b275865382536572a3726372a072a05172a032a0b310531063b831b7a2b5b1a5b275a17586738273a3726372a072b071a05171b072a032a0b370b31063b8a2b5b1a5b275a1758765867363a26572a372a072b052b271b071a05171b0b3a072a032a063703170a2b5b1a5b275a17587656572a3723172a0726072b052b271b071a051a1b071b065a072a032a072b5b1a571a5a175a3726372a0726072b052b271b071a051a1b071b032707210a0b772b571a5b0a5a172b052b271a051a1b071b072a0712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150
private theorem box30328_25_gram303_checked : box30328_25_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram301_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram303_run (by decide +kernel)

def box30328_25_gram301 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (151885685685651) box30328_25_gram302 box30328_25_gram303
private theorem box30328_25_gram301_checked : box30328_25_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram300_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram301_run box30328_25_gram301_left_eq box30328_25_gram301_right_eq box30328_25_gram302_checked box30328_25_gram303_checked

private def box30328_25_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram300_right.bind (run row30328Orientation.signs 32 0x607565838572657263725372873275a053a072a032a08730531063b831b7a0b782b680b6a2b5b1a571a58675b27587656572a3726072b052a051b3a072a032a0ba70a370a120a0b7a2b572b5b275b052a051a1b072a0b210b0a7a051a120a0b772b5b052b2a6a051a6b7a1b5ba75))).map Grid.toRows)
private def box30328_25_gram304_run0 : Option (Grid 12) := box30328_25_gram304_run0Rows.map Grid.ofRows
private theorem box30328_25_gram304_run0_eq : (box30328_25_gram300_right.bind (run row30328Orientation.signs 32 0x607565838572657263725372873275a053a072a032a08730531063b831b7a0b782b680b6a2b5b1a571a58675b27587656572a3726072b052a051b3a072a032a0ba70a370a120a0b7a2b572b5b275b052a051a1b072a0b210b0a7a051a120a0b772b5b052b2a6a051a6b7a1b5ba75)) = box30328_25_gram304_run0 := by decide +kernel

private def box30328_25_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram304_run0.bind (run row30328Orientation.signs 23 0x607565838572657263725372873275a053a072a032a08730531063b831b7a0b782b680b6a2b5b1a571a58675b275))).map Grid.toRows)
private def box30328_25_gram304_run32 : Option (Grid 12) := box30328_25_gram304_run32Rows.map Grid.ofRows
private theorem box30328_25_gram304_run32_eq : (box30328_25_gram304_run0.bind (run row30328Orientation.signs 23 0x607565838572657263725372873275a053a072a032a08730531063b831b7a0b782b680b6a2b5b1a571a58675b275)) = box30328_25_gram304_run32 := by decide +kernel

private theorem box30328_25_gram304_run : box30328_25_gram300_right.bind (run row30328Orientation.signs 55 0x607565838572657263725372873275a053a072a032a08730531063b831b7a0b782b680b6a2b5b1a571a58675b27587656572a3726072b052a051b3a072a032a0ba70a370a120a0b7a2b572b5b275b052a051a1b072a0b210b0a7a051a120a0b772b5b052b2a6a051a6b7a1b5ba75) = box30328_25_gram304_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x607565838572657263725372873275a053a072a032a08730531063b831b7a0b782b680b6a2b5b1a571a58675b27587656572a3726072b052a051b3a072a032a0ba70a370a120a0b7a2b572b5b275b052a051a1b072a0b210b0a7a051a120a0b772b5b052b2a6a051a6b7a1b5ba75 box30328_25_gram304_run0_eq (box30328_25_gram304_run32_eq)

def box30328_25_gram304 : Tree 12 := .close 55 0x607565838572657263725372873275a053a072a032a08730531063b831b7a0b782b680b6a2b5b1a571a58675b27587656572a3726072b052a051b3a072a032a0ba70a370a120a0b7a2b572b5b275b052a051a1b072a0b210b0a7a051a120a0b772b5b052b2a6a051a6b7a1b5ba75
private theorem box30328_25_gram304_checked : box30328_25_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram300_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram304_run (by decide +kernel)

def box30328_25_gram300 : Tree 12 := .split 1 0x2150 5 7 (-147067109458813) box30328_25_gram301 box30328_25_gram304
private theorem box30328_25_gram300_checked : box30328_25_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram296_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram300_run box30328_25_gram300_left_eq box30328_25_gram300_right_eq box30328_25_gram301_checked box30328_25_gram304_checked

def box30328_25_gram296 : Tree 12 := .split 0 0x0 0 5 (140544712837054) box30328_25_gram297 box30328_25_gram300
theorem box30328_25_gram296_checked : box30328_25_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram295_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram296_run box30328_25_gram296_left_eq box30328_25_gram296_right_eq box30328_25_gram297_checked box30328_25_gram300_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
