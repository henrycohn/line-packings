module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram281_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_23_gram287_run0 : Option (Grid 12) := box30328_23_gram287_run0Rows.map Grid.ofRows
private theorem box30328_23_gram287_run0_eq : (box30328_23_gram281_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_23_gram287_run0 := by decide +kernel

private theorem box30328_23_gram287_run : box30328_23_gram281_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_23_gram287_run0 :=
  box30328_23_gram287_run0_eq

private def box30328_23_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram287_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram287_left : Option (Grid 12) := box30328_23_gram287_leftRows.map Grid.ofRows
private theorem box30328_23_gram287_left_eq : splitChild? row30328Orientation.signs box30328_23_gram287_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram287_left := by decide +kernel

private def box30328_23_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram287_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram287_right : Option (Grid 12) := box30328_23_gram287_rightRows.map Grid.ofRows
private theorem box30328_23_gram287_right_eq : splitChild? row30328Orientation.signs box30328_23_gram287_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram287_right := by decide +kernel

private def box30328_23_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram287_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram288_run0 : Option (Grid 12) := box30328_23_gram288_run0Rows.map Grid.ofRows
private theorem box30328_23_gram288_run0_eq : (box30328_23_gram287_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_23_gram288_run0 := by decide +kernel

private theorem box30328_23_gram288_run : box30328_23_gram287_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_23_gram288_run0 :=
  box30328_23_gram288_run0_eq

private def box30328_23_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram288_run0 0 0 0 5 (151290085734442) false).map Grid.toRows)
private def box30328_23_gram288_left : Option (Grid 12) := box30328_23_gram288_leftRows.map Grid.ofRows
private theorem box30328_23_gram288_left_eq : splitChild? row30328Orientation.signs box30328_23_gram288_run0 0 0 0 5 (151290085734442) false = box30328_23_gram288_left := by decide +kernel

private def box30328_23_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram288_run0 0 0 0 5 (151290085734442) true).map Grid.toRows)
private def box30328_23_gram288_right : Option (Grid 12) := box30328_23_gram288_rightRows.map Grid.ofRows
private theorem box30328_23_gram288_right_eq : splitChild? row30328Orientation.signs box30328_23_gram288_run0 0 0 0 5 (151290085734442) true = box30328_23_gram288_right := by decide +kernel

private def box30328_23_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram288_left.bind (run row30328Orientation.signs 32 0x317271b0b3a0a37272a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_23_gram289_run0 : Option (Grid 12) := box30328_23_gram289_run0Rows.map Grid.ofRows
private theorem box30328_23_gram289_run0_eq : (box30328_23_gram288_left.bind (run row30328Orientation.signs 32 0x317271b0b3a0a37272a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_23_gram289_run0 := by decide +kernel

private def box30328_23_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram289_run0.bind (run row30328Orientation.signs 32 0x317271b0b3a0a37272a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5))).map Grid.toRows)
private def box30328_23_gram289_run32 : Option (Grid 12) := box30328_23_gram289_run32Rows.map Grid.ofRows
private theorem box30328_23_gram289_run32_eq : (box30328_23_gram289_run0.bind (run row30328Orientation.signs 32 0x317271b0b3a0a37272a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5)) = box30328_23_gram289_run32 := by decide +kernel

private def box30328_23_gram289_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram289_run32.bind (run row30328Orientation.signs 2 0x317271b0))).map Grid.toRows)
private def box30328_23_gram289_run64 : Option (Grid 12) := box30328_23_gram289_run64Rows.map Grid.ofRows
private theorem box30328_23_gram289_run64_eq : (box30328_23_gram289_run32.bind (run row30328Orientation.signs 2 0x317271b0)) = box30328_23_gram289_run64 := by decide +kernel

private theorem box30328_23_gram289_run : box30328_23_gram288_left.bind (run row30328Orientation.signs 66 0x317271b0b3a0a37272a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_23_gram289_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x317271b0b3a0a37272a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_23_gram289_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x317271b0b3a0a37272a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5 box30328_23_gram289_run32_eq (box30328_23_gram289_run64_eq))

private def box30328_23_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram289_run64 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram289_left : Option (Grid 12) := box30328_23_gram289_leftRows.map Grid.ofRows
private theorem box30328_23_gram289_left_eq : splitChild? row30328Orientation.signs box30328_23_gram289_run64 0 0 0 7 (105745263104631) false = box30328_23_gram289_left := by decide +kernel

private def box30328_23_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram289_run64 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram289_right : Option (Grid 12) := box30328_23_gram289_rightRows.map Grid.ofRows
private theorem box30328_23_gram289_right_eq : splitChild? row30328Orientation.signs box30328_23_gram289_run64 0 0 0 7 (105745263104631) true = box30328_23_gram289_right := by decide +kernel

private def box30328_23_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram289_left.bind (run row30328Orientation.signs 30 0x80738762805282b686538253865063b8867382738073875363a265726372607265b065a072a0b37053103210a2b5a0726072b271b07171b072a03170))).map Grid.toRows)
private def box30328_23_gram290_run0 : Option (Grid 12) := box30328_23_gram290_run0Rows.map Grid.ofRows
private theorem box30328_23_gram290_run0_eq : (box30328_23_gram289_left.bind (run row30328Orientation.signs 30 0x80738762805282b686538253865063b8867382738073875363a265726372607265b065a072a0b37053103210a2b5a0726072b271b07171b072a03170)) = box30328_23_gram290_run0 := by decide +kernel

private theorem box30328_23_gram290_run : box30328_23_gram289_left.bind (run row30328Orientation.signs 30 0x80738762805282b686538253865063b8867382738073875363a265726372607265b065a072a0b37053103210a2b5a0726072b271b07171b072a03170) = box30328_23_gram290_run0 :=
  box30328_23_gram290_run0_eq

def box30328_23_gram290 : Tree 12 := .close 30 0x80738762805282b686538253865063b8867382738073875363a265726372607265b065a072a0b37053103210a2b5a0726072b271b07171b072a03170
private theorem box30328_23_gram290_checked : box30328_23_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram289_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram290_run (by decide +kernel)

private def box30328_23_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram289_right.bind (run row30328Orientation.signs 28 0x807387628052763263b882b68653653263b886a0a8538253a67263726072a8b782a382738073a8538753a372b37053103210a8b7b0733170))).map Grid.toRows)
private def box30328_23_gram291_run0 : Option (Grid 12) := box30328_23_gram291_run0Rows.map Grid.ofRows
private theorem box30328_23_gram291_run0_eq : (box30328_23_gram289_right.bind (run row30328Orientation.signs 28 0x807387628052763263b882b68653653263b886a0a8538253a67263726072a8b782a382738073a8538753a372b37053103210a8b7b0733170)) = box30328_23_gram291_run0 := by decide +kernel

private theorem box30328_23_gram291_run : box30328_23_gram289_right.bind (run row30328Orientation.signs 28 0x807387628052763263b882b68653653263b886a0a8538253a67263726072a8b782a382738073a8538753a372b37053103210a8b7b0733170) = box30328_23_gram291_run0 :=
  box30328_23_gram291_run0_eq

def box30328_23_gram291 : Tree 12 := .close 28 0x807387628052763263b882b68653653263b886a0a8538253a67263726072a8b782a382738073a8538753a372b37053103210a8b7b0733170
private theorem box30328_23_gram291_checked : box30328_23_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram289_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram291_run (by decide +kernel)

def box30328_23_gram289 : Tree 12 := .split 66 0x317271b0b3a0a37272a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032707120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (105745263104631) box30328_23_gram290 box30328_23_gram291
private theorem box30328_23_gram289_checked : box30328_23_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram288_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram289_run box30328_23_gram289_left_eq box30328_23_gram289_right_eq box30328_23_gram290_checked box30328_23_gram291_checked

private def box30328_23_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram288_right.bind (run row30328Orientation.signs 32 0xa051a1b0a0b5b0a5a372b052a051a1b0b2a072a032a072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_23_gram292_run0 : Option (Grid 12) := box30328_23_gram292_run0Rows.map Grid.ofRows
private theorem box30328_23_gram292_run0_eq : (box30328_23_gram288_right.bind (run row30328Orientation.signs 32 0xa051a1b0a0b5b0a5a372b052a051a1b0b2a072a032a072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150)) = box30328_23_gram292_run0 := by decide +kernel

private def box30328_23_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram292_run0.bind (run row30328Orientation.signs 7 0xa051a1b0a0b5b0a5a372b052a051))).map Grid.toRows)
private def box30328_23_gram292_run32 : Option (Grid 12) := box30328_23_gram292_run32Rows.map Grid.ofRows
private theorem box30328_23_gram292_run32_eq : (box30328_23_gram292_run0.bind (run row30328Orientation.signs 7 0xa051a1b0a0b5b0a5a372b052a051)) = box30328_23_gram292_run32 := by decide +kernel

private theorem box30328_23_gram292_run : box30328_23_gram288_right.bind (run row30328Orientation.signs 39 0xa051a1b0a0b5b0a5a372b052a051a1b0b2a072a032a072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150) = box30328_23_gram292_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0xa051a1b0a0b5b0a5a372b052a051a1b0b2a072a032a072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150 box30328_23_gram292_run0_eq (box30328_23_gram292_run32_eq)

private def box30328_23_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram292_run32 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram292_left : Option (Grid 12) := box30328_23_gram292_leftRows.map Grid.ofRows
private theorem box30328_23_gram292_left_eq : splitChild? row30328Orientation.signs box30328_23_gram292_run32 0 0 0 7 (105745263104631) false = box30328_23_gram292_left := by decide +kernel

private def box30328_23_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram292_run32 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram292_right : Option (Grid 12) := box30328_23_gram292_rightRows.map Grid.ofRows
private theorem box30328_23_gram292_right_eq : splitChild? row30328Orientation.signs box30328_23_gram292_run32 0 0 0 7 (105745263104631) true = box30328_23_gram292_right := by decide +kernel

private def box30328_23_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram292_left.bind (run row30328Orientation.signs 32 0x327672b576856385b265658386535382853265326370873063b882b6807386538052653263b853b782b665a386738253b37063b8867382738753a3726072b052b271b07171b0b3a072a0637053103210b1a5a372a172a0726072b052b271b071a05171b072a032703170a2b5b1a5a1723172a072b052b271b07171b072a032a0))).map Grid.toRows)
private def box30328_23_gram293_run0 : Option (Grid 12) := box30328_23_gram293_run0Rows.map Grid.ofRows
private theorem box30328_23_gram293_run0_eq : (box30328_23_gram292_left.bind (run row30328Orientation.signs 32 0x327672b576856385b265658386535382853265326370873063b882b6807386538052653263b853b782b665a386738253b37063b8867382738753a3726072b052b271b07171b0b3a072a0637053103210b1a5a372a172a0726072b052b271b071a05171b072a032703170a2b5b1a5a1723172a072b052b271b07171b072a032a0)) = box30328_23_gram293_run0 := by decide +kernel

private def box30328_23_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram293_run0.bind (run row30328Orientation.signs 32 0x327672b576856385b265658386535382853265326370873063b882b6807386538052653263b853b782b665a386738253b37063b8867382738753a3726072b052))).map Grid.toRows)
private def box30328_23_gram293_run32 : Option (Grid 12) := box30328_23_gram293_run32Rows.map Grid.ofRows
private theorem box30328_23_gram293_run32_eq : (box30328_23_gram293_run0.bind (run row30328Orientation.signs 32 0x327672b576856385b265658386535382853265326370873063b882b6807386538052653263b853b782b665a386738253b37063b8867382738753a3726072b052)) = box30328_23_gram293_run32 := by decide +kernel

private theorem box30328_23_gram293_run : box30328_23_gram292_left.bind (run row30328Orientation.signs 64 0x327672b576856385b265658386535382853265326370873063b882b6807386538052653263b853b782b665a386738253b37063b8867382738753a3726072b052b271b07171b0b3a072a0637053103210b1a5a372a172a0726072b052b271b071a05171b072a032703170a2b5b1a5a1723172a072b052b271b07171b072a032a0) = box30328_23_gram293_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x327672b576856385b265658386535382853265326370873063b882b6807386538052653263b853b782b665a386738253b37063b8867382738753a3726072b052b271b07171b0b3a072a0637053103210b1a5a372a172a0726072b052b271b071a05171b072a032703170a2b5b1a5a1723172a072b052b271b07171b072a032a0 box30328_23_gram293_run0_eq (box30328_23_gram293_run32_eq)

def box30328_23_gram293 : Tree 12 := .close 64 0x327672b576856385b265658386535382853265326370873063b882b6807386538052653263b853b782b665a386738253b37063b8867382738753a3726072b052b271b07171b0b3a072a0637053103210b1a5a372a172a0726072b052b271b071a05171b072a032703170a2b5b1a5a1723172a072b052b271b07171b072a032a0
private theorem box30328_23_gram293_checked : box30328_23_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram292_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram293_run (by decide +kernel)

private def box30328_23_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram292_right.bind (run row30328Orientation.signs 5 0xb3a0a37232a0a37232a0))).map Grid.toRows)
private def box30328_23_gram294_run0 : Option (Grid 12) := box30328_23_gram294_run0Rows.map Grid.ofRows
private theorem box30328_23_gram294_run0_eq : (box30328_23_gram292_right.bind (run row30328Orientation.signs 5 0xb3a0a37232a0a37232a0)) = box30328_23_gram294_run0 := by decide +kernel

private theorem box30328_23_gram294_run : box30328_23_gram292_right.bind (run row30328Orientation.signs 5 0xb3a0a37232a0a37232a0) = box30328_23_gram294_run0 :=
  box30328_23_gram294_run0_eq

private def box30328_23_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram294_run0 0 0 5 7 (-156309288355104) false).map Grid.toRows)
private def box30328_23_gram294_left : Option (Grid 12) := box30328_23_gram294_leftRows.map Grid.ofRows
private theorem box30328_23_gram294_left_eq : splitChild? row30328Orientation.signs box30328_23_gram294_run0 0 0 5 7 (-156309288355104) false = box30328_23_gram294_left := by decide +kernel

private def box30328_23_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram294_run0 0 0 5 7 (-156309288355104) true).map Grid.toRows)
private def box30328_23_gram294_right : Option (Grid 12) := box30328_23_gram294_rightRows.map Grid.ofRows
private theorem box30328_23_gram294_right_eq : splitChild? row30328Orientation.signs box30328_23_gram294_run0 0 0 5 7 (-156309288355104) true = box30328_23_gram294_right := by decide +kernel

private def box30328_23_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram294_left.bind (run row30328Orientation.signs 32 0x80738762805282b6875386538253653265a05310321063b853b76052a051a1b086a065a0b37063703170b0a5a853a6726572a3723172b0526052a051a8b0a1b0b3a0b2a082a032a0a8b765a772b5a0b5b1a571a5b0a5ba7582738073a85387536572537072507150))).map Grid.toRows)
private def box30328_23_gram295_run0 : Option (Grid 12) := box30328_23_gram295_run0Rows.map Grid.ofRows
private theorem box30328_23_gram295_run0_eq : (box30328_23_gram294_left.bind (run row30328Orientation.signs 32 0x80738762805282b6875386538253653265a05310321063b853b76052a051a1b086a065a0b37063703170b0a5a853a6726572a3723172b0526052a051a8b0a1b0b3a0b2a082a032a0a8b765a772b5a0b5b1a571a5b0a5ba7582738073a85387536572537072507150)) = box30328_23_gram295_run0 := by decide +kernel

private def box30328_23_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram295_run0.bind (run row30328Orientation.signs 20 0x80738762805282b6875386538253653265a05310321063b853b76052a051a1b086a065a0b3706370))).map Grid.toRows)
private def box30328_23_gram295_run32 : Option (Grid 12) := box30328_23_gram295_run32Rows.map Grid.ofRows
private theorem box30328_23_gram295_run32_eq : (box30328_23_gram295_run0.bind (run row30328Orientation.signs 20 0x80738762805282b6875386538253653265a05310321063b853b76052a051a1b086a065a0b3706370)) = box30328_23_gram295_run32 := by decide +kernel

private theorem box30328_23_gram295_run : box30328_23_gram294_left.bind (run row30328Orientation.signs 52 0x80738762805282b6875386538253653265a05310321063b853b76052a051a1b086a065a0b37063703170b0a5a853a6726572a3723172b0526052a051a8b0a1b0b3a0b2a082a032a0a8b765a772b5a0b5b1a571a5b0a5ba7582738073a85387536572537072507150) = box30328_23_gram295_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x80738762805282b6875386538253653265a05310321063b853b76052a051a1b086a065a0b37063703170b0a5a853a6726572a3723172b0526052a051a8b0a1b0b3a0b2a082a032a0a8b765a772b5a0b5b1a571a5b0a5ba7582738073a85387536572537072507150 box30328_23_gram295_run0_eq (box30328_23_gram295_run32_eq)

def box30328_23_gram295 : Tree 12 := .close 52 0x80738762805282b6875386538253653265a05310321063b853b76052a051a1b086a065a0b37063703170b0a5a853a6726572a3723172b0526052a051a8b0a1b0b3a0b2a082a032a0a8b765a772b5a0b5b1a571a5b0a5ba7582738073a85387536572537072507150
private theorem box30328_23_gram295_checked : box30328_23_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram294_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram295_run (by decide +kernel)

private def box30328_23_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram294_right.bind (run row30328Orientation.signs 32 0x652060b86587b0a58675876580738762b0528052605287326532b2a072a0873063b882b680b6a2b586738073875382536052a051b370637082305310321063b886738073875365a263a26572b0526052b3a0b2a072a063703170531053b7a2b56572a37231726072a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b5b1a571a5b0a5ba75))).map Grid.toRows)
private def box30328_23_gram296_run0 : Option (Grid 12) := box30328_23_gram296_run0Rows.map Grid.ofRows
private theorem box30328_23_gram296_run0_eq : (box30328_23_gram294_right.bind (run row30328Orientation.signs 32 0x652060b86587b0a58675876580738762b0528052605287326532b2a072a0873063b882b680b6a2b586738073875382536052a051b370637082305310321063b886738073875365a263a26572b0526052b3a0b2a072a063703170531053b7a2b56572a37231726072a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b5b1a571a5b0a5ba75)) = box30328_23_gram296_run0 := by decide +kernel

private def box30328_23_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram296_run0.bind (run row30328Orientation.signs 32 0x652060b86587b0a58675876580738762b0528052605287326532b2a072a0873063b882b680b6a2b586738073875382536052a051b370637082305310321063b886738073875365a2))).map Grid.toRows)
private def box30328_23_gram296_run32 : Option (Grid 12) := box30328_23_gram296_run32Rows.map Grid.ofRows
private theorem box30328_23_gram296_run32_eq : (box30328_23_gram296_run0.bind (run row30328Orientation.signs 32 0x652060b86587b0a58675876580738762b0528052605287326532b2a072a0873063b882b680b6a2b586738073875382536052a051b370637082305310321063b886738073875365a2)) = box30328_23_gram296_run32 := by decide +kernel

private def box30328_23_gram296_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram296_run32.bind (run row30328Orientation.signs 4 0x652060b86587b0a5))).map Grid.toRows)
private def box30328_23_gram296_run64 : Option (Grid 12) := box30328_23_gram296_run64Rows.map Grid.ofRows
private theorem box30328_23_gram296_run64_eq : (box30328_23_gram296_run32.bind (run row30328Orientation.signs 4 0x652060b86587b0a5)) = box30328_23_gram296_run64 := by decide +kernel

private theorem box30328_23_gram296_run : box30328_23_gram294_right.bind (run row30328Orientation.signs 68 0x652060b86587b0a58675876580738762b0528052605287326532b2a072a0873063b882b680b6a2b586738073875382536052a051b370637082305310321063b886738073875365a263a26572b0526052b3a0b2a072a063703170531053b7a2b56572a37231726072a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b5b1a571a5b0a5ba75) = box30328_23_gram296_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x652060b86587b0a58675876580738762b0528052605287326532b2a072a0873063b882b680b6a2b586738073875382536052a051b370637082305310321063b886738073875365a263a26572b0526052b3a0b2a072a063703170531053b7a2b56572a37231726072a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b5b1a571a5b0a5ba75 box30328_23_gram296_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x652060b86587b0a58675876580738762b0528052605287326532b2a072a0873063b882b680b6a2b586738073875382536052a051b370637082305310321063b886738073875365a2 box30328_23_gram296_run32_eq (box30328_23_gram296_run64_eq))

def box30328_23_gram296 : Tree 12 := .close 68 0x652060b86587b0a58675876580738762b0528052605287326532b2a072a0873063b882b680b6a2b586738073875382536052a051b370637082305310321063b886738073875365a263a26572b0526052b3a0b2a072a063703170531053b7a2b56572a37231726072a1b071b0b3a0b2a072a032a0a3b765a7b3a7a2b572b5a0b5b1a571a5b0a5ba75
private theorem box30328_23_gram296_checked : box30328_23_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram294_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram296_run (by decide +kernel)

def box30328_23_gram294 : Tree 12 := .split 5 0xb3a0a37232a0a37232a0 5 7 (-156309288355104) box30328_23_gram295 box30328_23_gram296
private theorem box30328_23_gram294_checked : box30328_23_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram292_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram294_run box30328_23_gram294_left_eq box30328_23_gram294_right_eq box30328_23_gram295_checked box30328_23_gram296_checked

def box30328_23_gram292 : Tree 12 := .split 39 0xa051a1b0a0b5b0a5a372b052a051a1b0b2a072a032a072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150 0 7 (105745263104631) box30328_23_gram293 box30328_23_gram294
private theorem box30328_23_gram292_checked : box30328_23_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram288_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram292_run box30328_23_gram292_left_eq box30328_23_gram292_right_eq box30328_23_gram293_checked box30328_23_gram294_checked

def box30328_23_gram288 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (151290085734442) box30328_23_gram289 box30328_23_gram292
private theorem box30328_23_gram288_checked : box30328_23_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram287_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram288_run box30328_23_gram288_left_eq box30328_23_gram288_right_eq box30328_23_gram289_checked box30328_23_gram292_checked

private def box30328_23_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram287_right.bind (run row30328Orientation.signs 5 0x65b765a7b3a787b5ba75))).map Grid.toRows)
private def box30328_23_gram297_run0 : Option (Grid 12) := box30328_23_gram297_run0Rows.map Grid.ofRows
private theorem box30328_23_gram297_run0_eq : (box30328_23_gram287_right.bind (run row30328Orientation.signs 5 0x65b765a7b3a787b5ba75)) = box30328_23_gram297_run0 := by decide +kernel

private theorem box30328_23_gram297_run : box30328_23_gram287_right.bind (run row30328Orientation.signs 5 0x65b765a7b3a787b5ba75) = box30328_23_gram297_run0 :=
  box30328_23_gram297_run0_eq

private def box30328_23_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram297_run0 0 0 0 5 (151290085734442) false).map Grid.toRows)
private def box30328_23_gram297_left : Option (Grid 12) := box30328_23_gram297_leftRows.map Grid.ofRows
private theorem box30328_23_gram297_left_eq : splitChild? row30328Orientation.signs box30328_23_gram297_run0 0 0 0 5 (151290085734442) false = box30328_23_gram297_left := by decide +kernel

private def box30328_23_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram297_run0 0 0 0 5 (151290085734442) true).map Grid.toRows)
private def box30328_23_gram297_right : Option (Grid 12) := box30328_23_gram297_rightRows.map Grid.ofRows
private theorem box30328_23_gram297_right_eq : splitChild? row30328Orientation.signs box30328_23_gram297_run0 0 0 0 5 (151290085734442) true = box30328_23_gram297_right := by decide +kernel

private def box30328_23_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram297_left.bind (run row30328Orientation.signs 4 0xa120a0b5b0522150))).map Grid.toRows)
private def box30328_23_gram298_run0 : Option (Grid 12) := box30328_23_gram298_run0Rows.map Grid.ofRows
private theorem box30328_23_gram298_run0_eq : (box30328_23_gram297_left.bind (run row30328Orientation.signs 4 0xa120a0b5b0522150)) = box30328_23_gram298_run0 := by decide +kernel

private theorem box30328_23_gram298_run : box30328_23_gram297_left.bind (run row30328Orientation.signs 4 0xa120a0b5b0522150) = box30328_23_gram298_run0 :=
  box30328_23_gram298_run0_eq

private def box30328_23_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram298_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram298_left : Option (Grid 12) := box30328_23_gram298_leftRows.map Grid.ofRows
private theorem box30328_23_gram298_left_eq : splitChild? row30328Orientation.signs box30328_23_gram298_run0 0 0 0 7 (105745263104631) false = box30328_23_gram298_left := by decide +kernel

private def box30328_23_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram298_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram298_right : Option (Grid 12) := box30328_23_gram298_rightRows.map Grid.ofRows
private theorem box30328_23_gram298_right_eq : splitChild? row30328Orientation.signs box30328_23_gram298_run0 0 0 0 7 (105745263104631) true = box30328_23_gram298_right := by decide +kernel

private def box30328_23_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram298_left.bind (run row30328Orientation.signs 10 0xb0a7b075a075b052a051b210a1b7b0a771a57120))).map Grid.toRows)
private def box30328_23_gram299_run0 : Option (Grid 12) := box30328_23_gram299_run0Rows.map Grid.ofRows
private theorem box30328_23_gram299_run0_eq : (box30328_23_gram298_left.bind (run row30328Orientation.signs 10 0xb0a7b075a075b052a051b210a1b7b0a771a57120)) = box30328_23_gram299_run0 := by decide +kernel

private theorem box30328_23_gram299_run : box30328_23_gram298_left.bind (run row30328Orientation.signs 10 0xb0a7b075a075b052a051b210a1b7b0a771a57120) = box30328_23_gram299_run0 :=
  box30328_23_gram299_run0_eq

def box30328_23_gram299 : Tree 12 := .close 10 0xb0a7b075a075b052a051b210a1b7b0a771a57120
private theorem box30328_23_gram299_checked : box30328_23_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram298_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram299_run (by decide +kernel)

private def box30328_23_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram298_right.bind (run row30328Orientation.signs 32 0x87508730852082b680b68765b073807360738653825365726372607282a072a032a0b3708230531063b8a8b7a3b753b7a0b7a2b572b58675b2758765807365723172b05287b071b0b3a072a032a0a370b210b0a772b5b1a571a5b052a051b2a0a120a0b7b0523120b210b0a7a073))).map Grid.toRows)
private def box30328_23_gram300_run0 : Option (Grid 12) := box30328_23_gram300_run0Rows.map Grid.ofRows
private theorem box30328_23_gram300_run0_eq : (box30328_23_gram298_right.bind (run row30328Orientation.signs 32 0x87508730852082b680b68765b073807360738653825365726372607282a072a032a0b3708230531063b8a8b7a3b753b7a0b7a2b572b58675b2758765807365723172b05287b071b0b3a072a032a0a370b210b0a772b5b1a571a5b052a051b2a0a120a0b7b0523120b210b0a7a073)) = box30328_23_gram300_run0 := by decide +kernel

private def box30328_23_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram300_run0.bind (run row30328Orientation.signs 23 0x87508730852082b680b68765b073807360738653825365726372607282a072a032a0b3708230531063b8a8b7a3b7))).map Grid.toRows)
private def box30328_23_gram300_run32 : Option (Grid 12) := box30328_23_gram300_run32Rows.map Grid.ofRows
private theorem box30328_23_gram300_run32_eq : (box30328_23_gram300_run0.bind (run row30328Orientation.signs 23 0x87508730852082b680b68765b073807360738653825365726372607282a072a032a0b3708230531063b8a8b7a3b7)) = box30328_23_gram300_run32 := by decide +kernel

private theorem box30328_23_gram300_run : box30328_23_gram298_right.bind (run row30328Orientation.signs 55 0x87508730852082b680b68765b073807360738653825365726372607282a072a032a0b3708230531063b8a8b7a3b753b7a0b7a2b572b58675b2758765807365723172b05287b071b0b3a072a032a0a370b210b0a772b5b1a571a5b052a051b2a0a120a0b7b0523120b210b0a7a073) = box30328_23_gram300_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x87508730852082b680b68765b073807360738653825365726372607282a072a032a0b3708230531063b8a8b7a3b753b7a0b7a2b572b58675b2758765807365723172b05287b071b0b3a072a032a0a370b210b0a772b5b1a571a5b052a051b2a0a120a0b7b0523120b210b0a7a073 box30328_23_gram300_run0_eq (box30328_23_gram300_run32_eq)

def box30328_23_gram300 : Tree 12 := .close 55 0x87508730852082b680b68765b073807360738653825365726372607282a072a032a0b3708230531063b8a8b7a3b753b7a0b7a2b572b58675b2758765807365723172b05287b071b0b3a072a032a0a370b210b0a772b5b1a571a5b052a051b2a0a120a0b7b0523120b210b0a7a073
private theorem box30328_23_gram300_checked : box30328_23_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram298_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram300_run (by decide +kernel)

def box30328_23_gram298 : Tree 12 := .split 4 0xa120a0b5b0522150 0 7 (105745263104631) box30328_23_gram299 box30328_23_gram300
private theorem box30328_23_gram298_checked : box30328_23_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram297_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram298_run box30328_23_gram298_left_eq box30328_23_gram298_right_eq box30328_23_gram299_checked box30328_23_gram300_checked

private def box30328_23_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram297_right.bind (run row30328Orientation.signs 7 0xb05272a0b2a6a0b5a67272a02150))).map Grid.toRows)
private def box30328_23_gram301_run0 : Option (Grid 12) := box30328_23_gram301_run0Rows.map Grid.ofRows
private theorem box30328_23_gram301_run0_eq : (box30328_23_gram297_right.bind (run row30328Orientation.signs 7 0xb05272a0b2a6a0b5a67272a02150)) = box30328_23_gram301_run0 := by decide +kernel

private theorem box30328_23_gram301_run : box30328_23_gram297_right.bind (run row30328Orientation.signs 7 0xb05272a0b2a6a0b5a67272a02150) = box30328_23_gram301_run0 :=
  box30328_23_gram301_run0_eq

private def box30328_23_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram301_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram301_left : Option (Grid 12) := box30328_23_gram301_leftRows.map Grid.ofRows
private theorem box30328_23_gram301_left_eq : splitChild? row30328Orientation.signs box30328_23_gram301_run0 0 0 0 7 (105745263104631) false = box30328_23_gram301_left := by decide +kernel

private def box30328_23_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram301_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram301_right : Option (Grid 12) := box30328_23_gram301_rightRows.map Grid.ofRows
private theorem box30328_23_gram301_right_eq : splitChild? row30328Orientation.signs box30328_23_gram301_run0 0 0 0 7 (105745263104631) true = box30328_23_gram301_right := by decide +kernel

private def box30328_23_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram301_left.bind (run row30328Orientation.signs 32 0x80b6b086807676858675807360736072b0528732653265b072a032a063708730531063b8a0b782b680b6a2b58675b275876580736572a3726072b052b271a05165b0b3a072a032a0a3703170a1207120a0b7a2b572b571a5b27531726072b052b271a051a1b071b032707210a0b7b0a772b571a5a172b052b271a051a1b071207210a0b7b0a772b571a5b052b271a0517210a1b771a5a1207120a0b772b56372b0523270b210b0a772a0))).map Grid.toRows)
private def box30328_23_gram302_run0 : Option (Grid 12) := box30328_23_gram302_run0Rows.map Grid.ofRows
private theorem box30328_23_gram302_run0_eq : (box30328_23_gram301_left.bind (run row30328Orientation.signs 32 0x80b6b086807676858675807360736072b0528732653265b072a032a063708730531063b8a0b782b680b6a2b58675b275876580736572a3726072b052b271a05165b0b3a072a032a0a3703170a1207120a0b7a2b572b571a5b27531726072b052b271a051a1b071b032707210a0b7b0a772b571a5a172b052b271a051a1b071207210a0b7b0a772b571a5b052b271a0517210a1b771a5a1207120a0b772b56372b0523270b210b0a772a0)) = box30328_23_gram302_run0 := by decide +kernel

private def box30328_23_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram302_run0.bind (run row30328Orientation.signs 32 0x80b6b086807676858675807360736072b0528732653265b072a032a063708730531063b8a0b782b680b6a2b58675b275876580736572a3726072b052b271a05165b0b3a072a032a0a3703170a1207120a0b7a2b572b571a5b27531726072b052b271a051a1b071b03270))).map Grid.toRows)
private def box30328_23_gram302_run32 : Option (Grid 12) := box30328_23_gram302_run32Rows.map Grid.ofRows
private theorem box30328_23_gram302_run32_eq : (box30328_23_gram302_run0.bind (run row30328Orientation.signs 32 0x80b6b086807676858675807360736072b0528732653265b072a032a063708730531063b8a0b782b680b6a2b58675b275876580736572a3726072b052b271a05165b0b3a072a032a0a3703170a1207120a0b7a2b572b571a5b27531726072b052b271a051a1b071b03270)) = box30328_23_gram302_run32 := by decide +kernel

private def box30328_23_gram302_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram302_run32.bind (run row30328Orientation.signs 21 0x80b6b086807676858675807360736072b0528732653265b072a032a063708730531063b8a0b782b680b6))).map Grid.toRows)
private def box30328_23_gram302_run64 : Option (Grid 12) := box30328_23_gram302_run64Rows.map Grid.ofRows
private theorem box30328_23_gram302_run64_eq : (box30328_23_gram302_run32.bind (run row30328Orientation.signs 21 0x80b6b086807676858675807360736072b0528732653265b072a032a063708730531063b8a0b782b680b6)) = box30328_23_gram302_run64 := by decide +kernel

private theorem box30328_23_gram302_run : box30328_23_gram301_left.bind (run row30328Orientation.signs 85 0x80b6b086807676858675807360736072b0528732653265b072a032a063708730531063b8a0b782b680b6a2b58675b275876580736572a3726072b052b271a05165b0b3a072a032a0a3703170a1207120a0b7a2b572b571a5b27531726072b052b271a051a1b071b032707210a0b7b0a772b571a5a172b052b271a051a1b071207210a0b7b0a772b571a5b052b271a0517210a1b771a5a1207120a0b772b56372b0523270b210b0a772a0) = box30328_23_gram302_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x80b6b086807676858675807360736072b0528732653265b072a032a063708730531063b8a0b782b680b6a2b58675b275876580736572a3726072b052b271a05165b0b3a072a032a0a3703170a1207120a0b7a2b572b571a5b27531726072b052b271a051a1b071b032707210a0b7b0a772b571a5a172b052b271a051a1b071207210a0b7b0a772b571a5b052b271a0517210a1b771a5a1207120a0b772b56372b0523270b210b0a772a0 box30328_23_gram302_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x80b6b086807676858675807360736072b0528732653265b072a032a063708730531063b8a0b782b680b6a2b58675b275876580736572a3726072b052b271a05165b0b3a072a032a0a3703170a1207120a0b7a2b572b571a5b27531726072b052b271a051a1b071b03270 box30328_23_gram302_run32_eq (box30328_23_gram302_run64_eq))

def box30328_23_gram302 : Tree 12 := .close 85 0x80b6b086807676858675807360736072b0528732653265b072a032a063708730531063b8a0b782b680b6a2b58675b275876580736572a3726072b052b271a05165b0b3a072a032a0a3703170a1207120a0b7a2b572b571a5b27531726072b052b271a051a1b071b032707210a0b7b0a772b571a5a172b052b271a051a1b071207210a0b7b0a772b571a5b052b271a0517210a1b771a5a1207120a0b772b56372b0523270b210b0a772a0
private theorem box30328_23_gram302_checked : box30328_23_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram301_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram302_run (by decide +kernel)

private def box30328_23_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram301_right.bind (run row30328Orientation.signs 22 0xb2a7a17272a0a0b571a5a672a172b052b2a771a5a17272a0a0b5b0527120b210b0a7a0738073637232707230))).map Grid.toRows)
private def box30328_23_gram303_run0 : Option (Grid 12) := box30328_23_gram303_run0Rows.map Grid.ofRows
private theorem box30328_23_gram303_run0_eq : (box30328_23_gram301_right.bind (run row30328Orientation.signs 22 0xb2a7a17272a0a0b571a5a672a172b052b2a771a5a17272a0a0b5b0527120b210b0a7a0738073637232707230)) = box30328_23_gram303_run0 := by decide +kernel

private theorem box30328_23_gram303_run : box30328_23_gram301_right.bind (run row30328Orientation.signs 22 0xb2a7a17272a0a0b571a5a672a172b052b2a771a5a17272a0a0b5b0527120b210b0a7a0738073637232707230) = box30328_23_gram303_run0 :=
  box30328_23_gram303_run0_eq

private def box30328_23_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram303_run0 0 0 5 7 (-135544558088462) false).map Grid.toRows)
private def box30328_23_gram303_left : Option (Grid 12) := box30328_23_gram303_leftRows.map Grid.ofRows
private theorem box30328_23_gram303_left_eq : splitChild? row30328Orientation.signs box30328_23_gram303_run0 0 0 5 7 (-135544558088462) false = box30328_23_gram303_left := by decide +kernel

private def box30328_23_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram303_run0 0 0 5 7 (-135544558088462) true).map Grid.toRows)
private def box30328_23_gram303_right : Option (Grid 12) := box30328_23_gram303_rightRows.map Grid.ofRows
private theorem box30328_23_gram303_right_eq : splitChild? row30328Orientation.signs box30328_23_gram303_run0 0 0 5 7 (-135544558088462) true = box30328_23_gram303_right := by decide +kernel

private def box30328_23_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram303_left.bind (run row30328Orientation.signs 32 0x763063b86073865360726532b370b3105310321063b8b1a58673b073b3a072a06370317063b8867587656572a372a1723172a0726072b052a051a1b071b0b3a072a0a370a0b7a2b572b571a5b275b052a051a1b0b2a072a03270b3a7b0a7a0b5ba75))).map Grid.toRows)
private def box30328_23_gram304_run0 : Option (Grid 12) := box30328_23_gram304_run0Rows.map Grid.ofRows
private theorem box30328_23_gram304_run0_eq : (box30328_23_gram303_left.bind (run row30328Orientation.signs 32 0x763063b86073865360726532b370b3105310321063b8b1a58673b073b3a072a06370317063b8867587656572a372a1723172a0726072b052a051a1b071b0b3a072a0a370a0b7a2b572b571a5b275b052a051a1b0b2a072a03270b3a7b0a7a0b5ba75)) = box30328_23_gram304_run0 := by decide +kernel

private def box30328_23_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram304_run0.bind (run row30328Orientation.signs 17 0x763063b86073865360726532b370b3105310321063b8b1a58673b073b3a072a06370))).map Grid.toRows)
private def box30328_23_gram304_run32 : Option (Grid 12) := box30328_23_gram304_run32Rows.map Grid.ofRows
private theorem box30328_23_gram304_run32_eq : (box30328_23_gram304_run0.bind (run row30328Orientation.signs 17 0x763063b86073865360726532b370b3105310321063b8b1a58673b073b3a072a06370)) = box30328_23_gram304_run32 := by decide +kernel

private theorem box30328_23_gram304_run : box30328_23_gram303_left.bind (run row30328Orientation.signs 49 0x763063b86073865360726532b370b3105310321063b8b1a58673b073b3a072a06370317063b8867587656572a372a1723172a0726072b052a051a1b071b0b3a072a0a370a0b7a2b572b571a5b275b052a051a1b0b2a072a03270b3a7b0a7a0b5ba75) = box30328_23_gram304_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x763063b86073865360726532b370b3105310321063b8b1a58673b073b3a072a06370317063b8867587656572a372a1723172a0726072b052a051a1b071b0b3a072a0a370a0b7a2b572b571a5b275b052a051a1b0b2a072a03270b3a7b0a7a0b5ba75 box30328_23_gram304_run0_eq (box30328_23_gram304_run32_eq)

def box30328_23_gram304 : Tree 12 := .close 49 0x763063b86073865360726532b370b3105310321063b8b1a58673b073b3a072a06370317063b8867587656572a372a1723172a0726072b052a051a1b071b0b3a072a0a370a0b7a2b572b571a5b275b052a051a1b0b2a072a03270b3a7b0a7a0b5ba75
private theorem box30328_23_gram304_checked : box30328_23_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram303_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram304_run (by decide +kernel)

private def box30328_23_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram303_right.bind (run row30328Orientation.signs 32 0x763063b860b8b0a780b686758073607360a26572b052a051a6b0b3a072a0a37063708730a12063b8a0b7b0a7a2b572b58675b275876580736572b05280526052a051a1b0b3a0b2a082a072a0a3708230a8b765b7a0b7b3a7b0a782b6b2a6a8b5a2b572b5b1a5ba75867587656572b052))).map Grid.toRows)
private def box30328_23_gram305_run0 : Option (Grid 12) := box30328_23_gram305_run0Rows.map Grid.ofRows
private theorem box30328_23_gram305_run0_eq : (box30328_23_gram303_right.bind (run row30328Orientation.signs 32 0x763063b860b8b0a780b686758073607360a26572b052a051a6b0b3a072a0a37063708730a12063b8a0b7b0a7a2b572b58675b275876580736572b05280526052a051a1b0b3a0b2a082a072a0a3708230a8b765b7a0b7b3a7b0a782b6b2a6a8b5a2b572b5b1a5ba75867587656572b052)) = box30328_23_gram305_run0 := by decide +kernel

private def box30328_23_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram305_run0.bind (run row30328Orientation.signs 24 0x763063b860b8b0a780b686758073607360a26572b052a051a6b0b3a072a0a37063708730a12063b8a0b7b0a7a2b572b5))).map Grid.toRows)
private def box30328_23_gram305_run32 : Option (Grid 12) := box30328_23_gram305_run32Rows.map Grid.ofRows
private theorem box30328_23_gram305_run32_eq : (box30328_23_gram305_run0.bind (run row30328Orientation.signs 24 0x763063b860b8b0a780b686758073607360a26572b052a051a6b0b3a072a0a37063708730a12063b8a0b7b0a7a2b572b5)) = box30328_23_gram305_run32 := by decide +kernel

private theorem box30328_23_gram305_run : box30328_23_gram303_right.bind (run row30328Orientation.signs 56 0x763063b860b8b0a780b686758073607360a26572b052a051a6b0b3a072a0a37063708730a12063b8a0b7b0a7a2b572b58675b275876580736572b05280526052a051a1b0b3a0b2a082a072a0a3708230a8b765b7a0b7b3a7b0a782b6b2a6a8b5a2b572b5b1a5ba75867587656572b052) = box30328_23_gram305_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x763063b860b8b0a780b686758073607360a26572b052a051a6b0b3a072a0a37063708730a12063b8a0b7b0a7a2b572b58675b275876580736572b05280526052a051a1b0b3a0b2a082a072a0a3708230a8b765b7a0b7b3a7b0a782b6b2a6a8b5a2b572b5b1a5ba75867587656572b052 box30328_23_gram305_run0_eq (box30328_23_gram305_run32_eq)

def box30328_23_gram305 : Tree 12 := .close 56 0x763063b860b8b0a780b686758073607360a26572b052a051a6b0b3a072a0a37063708730a12063b8a0b7b0a7a2b572b58675b275876580736572b05280526052a051a1b0b3a0b2a082a072a0a3708230a8b765b7a0b7b3a7b0a782b6b2a6a8b5a2b572b5b1a5ba75867587656572b052
private theorem box30328_23_gram305_checked : box30328_23_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram303_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram305_run (by decide +kernel)

def box30328_23_gram303 : Tree 12 := .split 22 0xb2a7a17272a0a0b571a5a672a172b052b2a771a5a17272a0a0b5b0527120b210b0a7a0738073637232707230 5 7 (-135544558088462) box30328_23_gram304 box30328_23_gram305
private theorem box30328_23_gram303_checked : box30328_23_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram301_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram303_run box30328_23_gram303_left_eq box30328_23_gram303_right_eq box30328_23_gram304_checked box30328_23_gram305_checked

def box30328_23_gram301 : Tree 12 := .split 7 0xb05272a0b2a6a0b5a67272a02150 0 7 (105745263104631) box30328_23_gram302 box30328_23_gram303
private theorem box30328_23_gram301_checked : box30328_23_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram297_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram301_run box30328_23_gram301_left_eq box30328_23_gram301_right_eq box30328_23_gram302_checked box30328_23_gram303_checked

def box30328_23_gram297 : Tree 12 := .split 5 0x65b765a7b3a787b5ba75 0 5 (151290085734442) box30328_23_gram298 box30328_23_gram301
private theorem box30328_23_gram297_checked : box30328_23_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram287_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram297_run box30328_23_gram297_left_eq box30328_23_gram297_right_eq box30328_23_gram298_checked box30328_23_gram301_checked

def box30328_23_gram287 : Tree 12 := .split 2 0xa0737230 5 7 (-145926923221783) box30328_23_gram288 box30328_23_gram297
theorem box30328_23_gram287_checked : box30328_23_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram281_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram287_run box30328_23_gram287_left_eq box30328_23_gram287_right_eq box30328_23_gram288_checked box30328_23_gram297_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
