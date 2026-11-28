module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

/-! # Gram checks for row 30328 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_0_gram146_run : box30328_0_gram132_right.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram132_right :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram132_right

private def box30328_0_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram132_right 0 0 0 5 (180177260714721) false).map Grid.toRows)
private def box30328_0_gram146_left : Option (Grid 12) := box30328_0_gram146_leftRows.map Grid.ofRows
private theorem box30328_0_gram146_left_eq : splitChild? row30328Orientation.signs box30328_0_gram132_right 0 0 0 5 (180177260714721) false = box30328_0_gram146_left := by decide +kernel

private def box30328_0_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram132_right 0 0 0 5 (180177260714721) true).map Grid.toRows)
private def box30328_0_gram146_right : Option (Grid 12) := box30328_0_gram146_rightRows.map Grid.ofRows
private theorem box30328_0_gram146_right_eq : splitChild? row30328Orientation.signs box30328_0_gram132_right 0 0 0 5 (180177260714721) true = box30328_0_gram146_right := by decide +kernel

private def box30328_0_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram146_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150))).map Grid.toRows)
private def box30328_0_gram147_run0 : Option (Grid 12) := box30328_0_gram147_run0Rows.map Grid.ofRows
private theorem box30328_0_gram147_run0_eq : (box30328_0_gram146_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150)) = box30328_0_gram147_run0 := by decide +kernel

private theorem box30328_0_gram147_run : box30328_0_gram146_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150) = box30328_0_gram147_run0 :=
  box30328_0_gram147_run0_eq

private def box30328_0_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram147_run0 0 0 0 7 (84995899205686) false).map Grid.toRows)
private def box30328_0_gram147_left : Option (Grid 12) := box30328_0_gram147_leftRows.map Grid.ofRows
private theorem box30328_0_gram147_left_eq : splitChild? row30328Orientation.signs box30328_0_gram147_run0 0 0 0 7 (84995899205686) false = box30328_0_gram147_left := by decide +kernel

private def box30328_0_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram147_run0 0 0 0 7 (84995899205686) true).map Grid.toRows)
private def box30328_0_gram147_right : Option (Grid 12) := box30328_0_gram147_rightRows.map Grid.ofRows
private theorem box30328_0_gram147_right_eq : splitChild? row30328Orientation.signs box30328_0_gram147_run0 0 0 0 7 (84995899205686) true = box30328_0_gram147_right := by decide +kernel

private def box30328_0_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram147_left.bind (run row30328Orientation.signs 2 0x72a07120))).map Grid.toRows)
private def box30328_0_gram148_run0 : Option (Grid 12) := box30328_0_gram148_run0Rows.map Grid.ofRows
private theorem box30328_0_gram148_run0_eq : (box30328_0_gram147_left.bind (run row30328Orientation.signs 2 0x72a07120)) = box30328_0_gram148_run0 := by decide +kernel

private theorem box30328_0_gram148_run : box30328_0_gram147_left.bind (run row30328Orientation.signs 2 0x72a07120) = box30328_0_gram148_run0 :=
  box30328_0_gram148_run0_eq

private def box30328_0_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram148_run0 0 0 5 7 (-134414407414795) false).map Grid.toRows)
private def box30328_0_gram148_left : Option (Grid 12) := box30328_0_gram148_leftRows.map Grid.ofRows
private theorem box30328_0_gram148_left_eq : splitChild? row30328Orientation.signs box30328_0_gram148_run0 0 0 5 7 (-134414407414795) false = box30328_0_gram148_left := by decide +kernel

private def box30328_0_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram148_run0 0 0 5 7 (-134414407414795) true).map Grid.toRows)
private def box30328_0_gram148_right : Option (Grid 12) := box30328_0_gram148_rightRows.map Grid.ofRows
private theorem box30328_0_gram148_right_eq : splitChild? row30328Orientation.signs box30328_0_gram148_run0 0 0 5 7 (-134414407414795) true = box30328_0_gram148_right := by decide +kernel

private def box30328_0_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram148_left.bind (run row30328Orientation.signs 32 0xb26565838653657263725372b27172a032a0a2702170531063b872b5b1a571a58675a175b3a26572a3723172a072b271a051a1b071b03270b1706520721072b571a5a172a0726072b052b271b071a0517120721072b571a5a172b2a17120721072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_0_gram149_run0 : Option (Grid 12) := box30328_0_gram149_run0Rows.map Grid.ofRows
private theorem box30328_0_gram149_run0_eq : (box30328_0_gram148_left.bind (run row30328Orientation.signs 32 0xb26565838653657263725372b27172a032a0a2702170531063b872b5b1a571a58675a175b3a26572a3723172a072b271a051a1b071b03270b1706520721072b571a5a172a0726072b052b271b071a0517120721072b571a5a172b2a17120721072b5a1b5b2a571a5b0a5ba75)) = box30328_0_gram149_run0 := by decide +kernel

private def box30328_0_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram149_run0.bind (run row30328Orientation.signs 22 0xb26565838653657263725372b27172a032a0a2702170531063b872b5b1a571a58675a175b3a26572a3723172))).map Grid.toRows)
private def box30328_0_gram149_run32 : Option (Grid 12) := box30328_0_gram149_run32Rows.map Grid.ofRows
private theorem box30328_0_gram149_run32_eq : (box30328_0_gram149_run0.bind (run row30328Orientation.signs 22 0xb26565838653657263725372b27172a032a0a2702170531063b872b5b1a571a58675a175b3a26572a3723172)) = box30328_0_gram149_run32 := by decide +kernel

private theorem box30328_0_gram149_run : box30328_0_gram148_left.bind (run row30328Orientation.signs 54 0xb26565838653657263725372b27172a032a0a2702170531063b872b5b1a571a58675a175b3a26572a3723172a072b271a051a1b071b03270b1706520721072b571a5a172a0726072b052b271b071a0517120721072b571a5a172b2a17120721072b5a1b5b2a571a5b0a5ba75) = box30328_0_gram149_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0xb26565838653657263725372b27172a032a0a2702170531063b872b5b1a571a58675a175b3a26572a3723172a072b271a051a1b071b03270b1706520721072b571a5a172a0726072b052b271b071a0517120721072b571a5a172b2a17120721072b5a1b5b2a571a5b0a5ba75 box30328_0_gram149_run0_eq (box30328_0_gram149_run32_eq)

def box30328_0_gram149 : Tree 12 := .close 54 0xb26565838653657263725372b27172a032a0a2702170531063b872b5b1a571a58675a175b3a26572a3723172a072b271a051a1b071b03270b1706520721072b571a5a172a0726072b052b271b071a0517120721072b571a5a172b2a17120721072b5a1b5b2a571a5b0a5ba75
private theorem box30328_0_gram149_checked : box30328_0_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram148_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram149_run (by decide +kernel)

private def box30328_0_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram148_right.bind (run row30328Orientation.signs 12 0x21707250715072b571a5a1b7b2a77120721072b571a5ba75))).map Grid.toRows)
private def box30328_0_gram150_run0 : Option (Grid 12) := box30328_0_gram150_run0Rows.map Grid.ofRows
private theorem box30328_0_gram150_run0_eq : (box30328_0_gram148_right.bind (run row30328Orientation.signs 12 0x21707250715072b571a5a1b7b2a77120721072b571a5ba75)) = box30328_0_gram150_run0 := by decide +kernel

private theorem box30328_0_gram150_run : box30328_0_gram148_right.bind (run row30328Orientation.signs 12 0x21707250715072b571a5a1b7b2a77120721072b571a5ba75) = box30328_0_gram150_run0 :=
  box30328_0_gram150_run0_eq

def box30328_0_gram150 : Tree 12 := .close 12 0x21707250715072b571a5a1b7b2a77120721072b571a5ba75
private theorem box30328_0_gram150_checked : box30328_0_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram148_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram150_run (by decide +kernel)

def box30328_0_gram148 : Tree 12 := .split 2 0x72a07120 5 7 (-134414407414795) box30328_0_gram149 box30328_0_gram150
private theorem box30328_0_gram148_checked : box30328_0_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram147_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram148_run box30328_0_gram148_left_eq box30328_0_gram148_right_eq box30328_0_gram149_checked box30328_0_gram150_checked

private def box30328_0_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram147_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_0_gram151_run0 : Option (Grid 12) := box30328_0_gram151_run0Rows.map Grid.ofRows
private theorem box30328_0_gram151_run0_eq : (box30328_0_gram147_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_0_gram151_run0 := by decide +kernel

private theorem box30328_0_gram151_run : box30328_0_gram147_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_0_gram151_run0 :=
  box30328_0_gram151_run0_eq

private def box30328_0_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram151_run0 0 0 5 7 (-134414407414795) false).map Grid.toRows)
private def box30328_0_gram151_left : Option (Grid 12) := box30328_0_gram151_leftRows.map Grid.ofRows
private theorem box30328_0_gram151_left_eq : splitChild? row30328Orientation.signs box30328_0_gram151_run0 0 0 5 7 (-134414407414795) false = box30328_0_gram151_left := by decide +kernel

private def box30328_0_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram151_run0 0 0 5 7 (-134414407414795) true).map Grid.toRows)
private def box30328_0_gram151_right : Option (Grid 12) := box30328_0_gram151_rightRows.map Grid.ofRows
private theorem box30328_0_gram151_right_eq : splitChild? row30328Orientation.signs box30328_0_gram151_run0 0 0 5 7 (-134414407414795) true = box30328_0_gram151_right := by decide +kernel

private def box30328_0_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram151_left.bind (run row30328Orientation.signs 32 0xa2b5b1a5827380738753a372a0726072b052b071a051a1b071b0b2a072a032a05310a372a072b052b071a051a1b0b2a072a032a03170713072b571a5a3723172a072b052b271b071a051a1b072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a0713072b571a53172a072b052a051a1b0b2a072a03270713072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a03120a0b5b052b2a0327072b5a0b5b05272a0b2a5b0a5ba75))).map Grid.toRows)
private def box30328_0_gram152_run0 : Option (Grid 12) := box30328_0_gram152_run0Rows.map Grid.ofRows
private theorem box30328_0_gram152_run0_eq : (box30328_0_gram151_left.bind (run row30328Orientation.signs 32 0xa2b5b1a5827380738753a372a0726072b052b071a051a1b071b0b2a072a032a05310a372a072b052b071a051a1b0b2a072a032a03170713072b571a5a3723172a072b052b271b071a051a1b072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a0713072b571a53172a072b052a051a1b0b2a072a03270713072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a03120a0b5b052b2a0327072b5a0b5b05272a0b2a5b0a5ba75)) = box30328_0_gram152_run0 := by decide +kernel

private def box30328_0_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram152_run0.bind (run row30328Orientation.signs 32 0xa2b5b1a5827380738753a372a0726072b052b071a051a1b071b0b2a072a032a05310a372a072b052b071a051a1b0b2a072a032a03170713072b571a5a3723172a072b052b271b071a051a1b072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a0713072b571a53172a072b052a051a1b0b2a072a0))).map Grid.toRows)
private def box30328_0_gram152_run32 : Option (Grid 12) := box30328_0_gram152_run32Rows.map Grid.ofRows
private theorem box30328_0_gram152_run32_eq : (box30328_0_gram152_run0.bind (run row30328Orientation.signs 32 0xa2b5b1a5827380738753a372a0726072b052b071a051a1b071b0b2a072a032a05310a372a072b052b071a051a1b0b2a072a032a03170713072b571a5a3723172a072b052b271b071a051a1b072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a0713072b571a53172a072b052a051a1b0b2a072a0)) = box30328_0_gram152_run32 := by decide +kernel

private def box30328_0_gram152_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram152_run32.bind (run row30328Orientation.signs 32 0xa2b5b1a5827380738753a372a0726072b052b071a051a1b071b0b2a072a032a05310a372a072b052b071a051a1b0b2a072a032a03170713072b571a5a3723172a072b052b271b071a051a1b072a032707130))).map Grid.toRows)
private def box30328_0_gram152_run64 : Option (Grid 12) := box30328_0_gram152_run64Rows.map Grid.ofRows
private theorem box30328_0_gram152_run64_eq : (box30328_0_gram152_run32.bind (run row30328Orientation.signs 32 0xa2b5b1a5827380738753a372a0726072b052b071a051a1b071b0b2a072a032a05310a372a072b052b071a051a1b0b2a072a032a03170713072b571a5a3723172a072b052b271b071a051a1b072a032707130)) = box30328_0_gram152_run64 := by decide +kernel

private def box30328_0_gram152_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram152_run64.bind (run row30328Orientation.signs 9 0xa2b5b1a5827380738753a372a0726072b052))).map Grid.toRows)
private def box30328_0_gram152_run96 : Option (Grid 12) := box30328_0_gram152_run96Rows.map Grid.ofRows
private theorem box30328_0_gram152_run96_eq : (box30328_0_gram152_run64.bind (run row30328Orientation.signs 9 0xa2b5b1a5827380738753a372a0726072b052)) = box30328_0_gram152_run96 := by decide +kernel

private theorem box30328_0_gram152_run : box30328_0_gram151_left.bind (run row30328Orientation.signs 105 0xa2b5b1a5827380738753a372a0726072b052b071a051a1b071b0b2a072a032a05310a372a072b052b071a051a1b0b2a072a032a03170713072b571a5a3723172a072b052b271b071a051a1b072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a0713072b571a53172a072b052a051a1b0b2a072a03270713072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a03120a0b5b052b2a0327072b5a0b5b05272a0b2a5b0a5ba75) = box30328_0_gram152_run96 :=
  run_from_eq row30328Orientation.signs 32 73 0xa2b5b1a5827380738753a372a0726072b052b071a051a1b071b0b2a072a032a05310a372a072b052b071a051a1b0b2a072a032a03170713072b571a5a3723172a072b052b271b071a051a1b072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a0713072b571a53172a072b052a051a1b0b2a072a03270713072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a03120a0b5b052b2a0327072b5a0b5b05272a0b2a5b0a5ba75 box30328_0_gram152_run0_eq (run_from_eq row30328Orientation.signs 32 41 0xa2b5b1a5827380738753a372a0726072b052b071a051a1b071b0b2a072a032a05310a372a072b052b071a051a1b0b2a072a032a03170713072b571a5a3723172a072b052b271b071a051a1b072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a0713072b571a53172a072b052a051a1b0b2a072a0 box30328_0_gram152_run32_eq (run_from_eq row30328Orientation.signs 32 9 0xa2b5b1a5827380738753a372a0726072b052b071a051a1b071b0b2a072a032a05310a372a072b052b071a051a1b0b2a072a032a03170713072b571a5a3723172a072b052b271b071a051a1b072a032707130 box30328_0_gram152_run64_eq (box30328_0_gram152_run96_eq)))

private def box30328_0_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram152_run96 0 0 0 5 (168279590526091) false).map Grid.toRows)
private def box30328_0_gram152_left : Option (Grid 12) := box30328_0_gram152_leftRows.map Grid.ofRows
private theorem box30328_0_gram152_left_eq : splitChild? row30328Orientation.signs box30328_0_gram152_run96 0 0 0 5 (168279590526091) false = box30328_0_gram152_left := by decide +kernel

private def box30328_0_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram152_run96 0 0 0 5 (168279590526091) true).map Grid.toRows)
private def box30328_0_gram152_right : Option (Grid 12) := box30328_0_gram152_rightRows.map Grid.ofRows
private theorem box30328_0_gram152_right_eq : splitChild? row30328Orientation.signs box30328_0_gram152_run96 0 0 0 5 (168279590526091) true = box30328_0_gram152_right := by decide +kernel

private def box30328_0_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram152_left.bind (run row30328Orientation.signs 12 0x8762873272a032a082b6a2538253a372a05132a086705310))).map Grid.toRows)
private def box30328_0_gram153_run0 : Option (Grid 12) := box30328_0_gram153_run0Rows.map Grid.ofRows
private theorem box30328_0_gram153_run0_eq : (box30328_0_gram152_left.bind (run row30328Orientation.signs 12 0x8762873272a032a082b6a2538253a372a05132a086705310)) = box30328_0_gram153_run0 := by decide +kernel

private theorem box30328_0_gram153_run : box30328_0_gram152_left.bind (run row30328Orientation.signs 12 0x8762873272a032a082b6a2538253a372a05132a086705310) = box30328_0_gram153_run0 :=
  box30328_0_gram153_run0_eq

def box30328_0_gram153 : Tree 12 := .close 12 0x8762873272a032a082b6a2538253a372a05132a086705310
private theorem box30328_0_gram153_checked : box30328_0_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram152_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram153_run (by decide +kernel)

private def box30328_0_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram152_right.bind (run row30328Orientation.signs 27 0x87637682867263728762873272a032a0873063b882b680b680738753a2538253a372a0726072b071a051a1b072a032a08670b3105310))).map Grid.toRows)
private def box30328_0_gram154_run0 : Option (Grid 12) := box30328_0_gram154_run0Rows.map Grid.ofRows
private theorem box30328_0_gram154_run0_eq : (box30328_0_gram152_right.bind (run row30328Orientation.signs 27 0x87637682867263728762873272a032a0873063b882b680b680738753a2538253a372a0726072b071a051a1b072a032a08670b3105310)) = box30328_0_gram154_run0 := by decide +kernel

private theorem box30328_0_gram154_run : box30328_0_gram152_right.bind (run row30328Orientation.signs 27 0x87637682867263728762873272a032a0873063b882b680b680738753a2538253a372a0726072b071a051a1b072a032a08670b3105310) = box30328_0_gram154_run0 :=
  box30328_0_gram154_run0_eq

def box30328_0_gram154 : Tree 12 := .close 27 0x87637682867263728762873272a032a0873063b882b680b680738753a2538253a372a0726072b071a051a1b072a032a08670b3105310
private theorem box30328_0_gram154_checked : box30328_0_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram152_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram154_run (by decide +kernel)

def box30328_0_gram152 : Tree 12 := .split 105 0xa2b5b1a5827380738753a372a0726072b052b071a051a1b071b0b2a072a032a05310a372a072b052b071a051a1b0b2a072a032a03170713072b571a5a3723172a072b052b271b071a051a1b072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a0713072b571a53172a072b052a051a1b0b2a072a03270713072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b052b2a03120a0b5b052b2a0327072b5a0b5b05272a0b2a5b0a5ba75 0 5 (168279590526091) box30328_0_gram153 box30328_0_gram154
private theorem box30328_0_gram152_checked : box30328_0_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram151_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram152_run box30328_0_gram152_left_eq box30328_0_gram152_right_eq box30328_0_gram153_checked box30328_0_gram154_checked

private def box30328_0_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram151_right.bind (run row30328Orientation.signs 9 0x6372327072b5b2a772a065b7b3a7a0b5ba75))).map Grid.toRows)
private def box30328_0_gram155_run0 : Option (Grid 12) := box30328_0_gram155_run0Rows.map Grid.ofRows
private theorem box30328_0_gram155_run0_eq : (box30328_0_gram151_right.bind (run row30328Orientation.signs 9 0x6372327072b5b2a772a065b7b3a7a0b5ba75)) = box30328_0_gram155_run0 := by decide +kernel

private theorem box30328_0_gram155_run : box30328_0_gram151_right.bind (run row30328Orientation.signs 9 0x6372327072b5b2a772a065b7b3a7a0b5ba75) = box30328_0_gram155_run0 :=
  box30328_0_gram155_run0_eq

private def box30328_0_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram155_run0 0 0 0 5 (168279590526091) false).map Grid.toRows)
private def box30328_0_gram155_left : Option (Grid 12) := box30328_0_gram155_leftRows.map Grid.ofRows
private theorem box30328_0_gram155_left_eq : splitChild? row30328Orientation.signs box30328_0_gram155_run0 0 0 0 5 (168279590526091) false = box30328_0_gram155_left := by decide +kernel

private def box30328_0_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram155_run0 0 0 0 5 (168279590526091) true).map Grid.toRows)
private def box30328_0_gram155_right : Option (Grid 12) := box30328_0_gram155_rightRows.map Grid.ofRows
private theorem box30328_0_gram155_right_eq : splitChild? row30328Orientation.signs box30328_0_gram155_run0 0 0 0 5 (168279590526091) true = box30328_0_gram155_right := by decide +kernel

private def box30328_0_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram155_left.bind (run row30328Orientation.signs 32 0x653232a06570763063b8a0b753a7a2b5b3a58675b2756572a3726072b052a05132705310721072b571a5a1723172b27132707120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_0_gram156_run0 : Option (Grid 12) := box30328_0_gram156_run0Rows.map Grid.ofRows
private theorem box30328_0_gram156_run0_eq : (box30328_0_gram155_left.bind (run row30328Orientation.signs 32 0x653232a06570763063b8a0b753a7a2b5b3a58675b2756572a3726072b052a05132705310721072b571a5a1723172b27132707120721072b571a5a152b2512150)) = box30328_0_gram156_run0 := by decide +kernel

private theorem box30328_0_gram156_run : box30328_0_gram155_left.bind (run row30328Orientation.signs 32 0x653232a06570763063b8a0b753a7a2b5b3a58675b2756572a3726072b052a05132705310721072b571a5a1723172b27132707120721072b571a5a152b2512150) = box30328_0_gram156_run0 :=
  box30328_0_gram156_run0_eq

def box30328_0_gram156 : Tree 12 := .close 32 0x653232a06570763063b8a0b753a7a2b5b3a58675b2756572a3726072b052a05132705310721072b571a5a1723172b27132707120721072b571a5a152b2512150
private theorem box30328_0_gram156_checked : box30328_0_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram155_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram156_run (by decide +kernel)

private def box30328_0_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram155_right.bind (run row30328Orientation.signs 32 0x87657683658387638732653232a06370873063b853a782b680b6a2b5b3a58675b27587656572a372a0726072b052b271b071a0513270652071205310721072b5b1a571a5a1723172b27132707120721072b571a5a152b0526052b2512150))).map Grid.toRows)
private def box30328_0_gram157_run0 : Option (Grid 12) := box30328_0_gram157_run0Rows.map Grid.ofRows
private theorem box30328_0_gram157_run0_eq : (box30328_0_gram155_right.bind (run row30328Orientation.signs 32 0x87657683658387638732653232a06370873063b853a782b680b6a2b5b3a58675b27587656572a372a0726072b052b271b071a0513270652071205310721072b5b1a571a5a1723172b27132707120721072b571a5a152b0526052b2512150)) = box30328_0_gram157_run0 := by decide +kernel

private def box30328_0_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram157_run0.bind (run row30328Orientation.signs 15 0x87657683658387638732653232a06370873063b853a782b680b6a2b5b3a5))).map Grid.toRows)
private def box30328_0_gram157_run32 : Option (Grid 12) := box30328_0_gram157_run32Rows.map Grid.ofRows
private theorem box30328_0_gram157_run32_eq : (box30328_0_gram157_run0.bind (run row30328Orientation.signs 15 0x87657683658387638732653232a06370873063b853a782b680b6a2b5b3a5)) = box30328_0_gram157_run32 := by decide +kernel

private theorem box30328_0_gram157_run : box30328_0_gram155_right.bind (run row30328Orientation.signs 47 0x87657683658387638732653232a06370873063b853a782b680b6a2b5b3a58675b27587656572a372a0726072b052b271b071a0513270652071205310721072b5b1a571a5a1723172b27132707120721072b571a5a152b0526052b2512150) = box30328_0_gram157_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x87657683658387638732653232a06370873063b853a782b680b6a2b5b3a58675b27587656572a372a0726072b052b271b071a0513270652071205310721072b5b1a571a5a1723172b27132707120721072b571a5a152b0526052b2512150 box30328_0_gram157_run0_eq (box30328_0_gram157_run32_eq)

def box30328_0_gram157 : Tree 12 := .close 47 0x87657683658387638732653232a06370873063b853a782b680b6a2b5b3a58675b27587656572a372a0726072b052b271b071a0513270652071205310721072b5b1a571a5a1723172b27132707120721072b571a5a152b0526052b2512150
private theorem box30328_0_gram157_checked : box30328_0_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram155_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram157_run (by decide +kernel)

def box30328_0_gram155 : Tree 12 := .split 9 0x6372327072b5b2a772a065b7b3a7a0b5ba75 0 5 (168279590526091) box30328_0_gram156 box30328_0_gram157
private theorem box30328_0_gram155_checked : box30328_0_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram151_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram155_run box30328_0_gram155_left_eq box30328_0_gram155_right_eq box30328_0_gram156_checked box30328_0_gram157_checked

def box30328_0_gram151 : Tree 12 := .split 1 0xa073 5 7 (-134414407414795) box30328_0_gram152 box30328_0_gram155
private theorem box30328_0_gram151_checked : box30328_0_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram147_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram151_run box30328_0_gram151_left_eq box30328_0_gram151_right_eq box30328_0_gram152_checked box30328_0_gram155_checked

def box30328_0_gram147 : Tree 12 := .split 5 0xa05172b5a152b2512150 0 7 (84995899205686) box30328_0_gram148 box30328_0_gram151
private theorem box30328_0_gram147_checked : box30328_0_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram146_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram147_run box30328_0_gram147_left_eq box30328_0_gram147_right_eq box30328_0_gram148_checked box30328_0_gram151_checked

private def box30328_0_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram146_right.bind (run row30328Orientation.signs 5 0xa152b052a052b2512150))).map Grid.toRows)
private def box30328_0_gram158_run0 : Option (Grid 12) := box30328_0_gram158_run0Rows.map Grid.ofRows
private theorem box30328_0_gram158_run0_eq : (box30328_0_gram146_right.bind (run row30328Orientation.signs 5 0xa152b052a052b2512150)) = box30328_0_gram158_run0 := by decide +kernel

private theorem box30328_0_gram158_run : box30328_0_gram146_right.bind (run row30328Orientation.signs 5 0xa152b052a052b2512150) = box30328_0_gram158_run0 :=
  box30328_0_gram158_run0_eq

private def box30328_0_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram158_run0 0 0 0 7 (84995899205686) false).map Grid.toRows)
private def box30328_0_gram158_left : Option (Grid 12) := box30328_0_gram158_leftRows.map Grid.ofRows
private theorem box30328_0_gram158_left_eq : splitChild? row30328Orientation.signs box30328_0_gram158_run0 0 0 0 7 (84995899205686) false = box30328_0_gram158_left := by decide +kernel

private def box30328_0_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram158_run0 0 0 0 7 (84995899205686) true).map Grid.toRows)
private def box30328_0_gram158_right : Option (Grid 12) := box30328_0_gram158_rightRows.map Grid.ofRows
private theorem box30328_0_gram158_right_eq : splitChild? row30328Orientation.signs box30328_0_gram158_run0 0 0 0 7 (84995899205686) true = box30328_0_gram158_right := by decide +kernel

private def box30328_0_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram158_left.bind (run row30328Orientation.signs 1 0x6120))).map Grid.toRows)
private def box30328_0_gram159_run0 : Option (Grid 12) := box30328_0_gram159_run0Rows.map Grid.ofRows
private theorem box30328_0_gram159_run0_eq : (box30328_0_gram158_left.bind (run row30328Orientation.signs 1 0x6120)) = box30328_0_gram159_run0 := by decide +kernel

private theorem box30328_0_gram159_run : box30328_0_gram158_left.bind (run row30328Orientation.signs 1 0x6120) = box30328_0_gram159_run0 :=
  box30328_0_gram159_run0_eq

private def box30328_0_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram159_run0 0 0 5 7 (-134414407414795) false).map Grid.toRows)
private def box30328_0_gram159_left : Option (Grid 12) := box30328_0_gram159_leftRows.map Grid.ofRows
private theorem box30328_0_gram159_left_eq : splitChild? row30328Orientation.signs box30328_0_gram159_run0 0 0 5 7 (-134414407414795) false = box30328_0_gram159_left := by decide +kernel

private def box30328_0_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram159_run0 0 0 5 7 (-134414407414795) true).map Grid.toRows)
private def box30328_0_gram159_right : Option (Grid 12) := box30328_0_gram159_rightRows.map Grid.ofRows
private theorem box30328_0_gram159_right_eq : splitChild? row30328Orientation.signs box30328_0_gram159_run0 0 0 5 7 (-134414407414795) true = box30328_0_gram159_right := by decide +kernel

private def box30328_0_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram159_left.bind (run row30328Orientation.signs 2 0xa1b2ba75))).map Grid.toRows)
private def box30328_0_gram160_run0 : Option (Grid 12) := box30328_0_gram160_run0Rows.map Grid.ofRows
private theorem box30328_0_gram160_run0_eq : (box30328_0_gram159_left.bind (run row30328Orientation.signs 2 0xa1b2ba75)) = box30328_0_gram160_run0 := by decide +kernel

private theorem box30328_0_gram160_run : box30328_0_gram159_left.bind (run row30328Orientation.signs 2 0xa1b2ba75) = box30328_0_gram160_run0 :=
  box30328_0_gram160_run0_eq

private def box30328_0_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram160_run0 0 0 0 5 (192074930903350) false).map Grid.toRows)
private def box30328_0_gram160_left : Option (Grid 12) := box30328_0_gram160_leftRows.map Grid.ofRows
private theorem box30328_0_gram160_left_eq : splitChild? row30328Orientation.signs box30328_0_gram160_run0 0 0 0 5 (192074930903350) false = box30328_0_gram160_left := by decide +kernel

private def box30328_0_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram160_run0 0 0 0 5 (192074930903350) true).map Grid.toRows)
private def box30328_0_gram160_right : Option (Grid 12) := box30328_0_gram160_rightRows.map Grid.ofRows
private theorem box30328_0_gram160_right_eq : splitChild? row30328Orientation.signs box30328_0_gram160_run0 0 0 0 5 (192074930903350) true = box30328_0_gram160_right := by decide +kernel

private def box30328_0_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram160_left.bind (run row30328Orientation.signs 32 0x706260717261762172a061a9a672a17291726172a072a051a6b0a1b071b0a2b572b571a597a2a0726072b052b271b071a051a1b07120721092a672b5a0b571a5b0a5a1b2b052b2a1a0512150))).map Grid.toRows)
private def box30328_0_gram161_run0 : Option (Grid 12) := box30328_0_gram161_run0Rows.map Grid.ofRows
private theorem box30328_0_gram161_run0_eq : (box30328_0_gram160_left.bind (run row30328Orientation.signs 32 0x706260717261762172a061a9a672a17291726172a072a051a6b0a1b071b0a2b572b571a597a2a0726072b052b271b071a051a1b07120721092a672b5a0b571a5b0a5a1b2b052b2a1a0512150)) = box30328_0_gram161_run0 := by decide +kernel

private def box30328_0_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram161_run0.bind (run row30328Orientation.signs 6 0x706260717261762172a061a9))).map Grid.toRows)
private def box30328_0_gram161_run32 : Option (Grid 12) := box30328_0_gram161_run32Rows.map Grid.ofRows
private theorem box30328_0_gram161_run32_eq : (box30328_0_gram161_run0.bind (run row30328Orientation.signs 6 0x706260717261762172a061a9)) = box30328_0_gram161_run32 := by decide +kernel

private theorem box30328_0_gram161_run : box30328_0_gram160_left.bind (run row30328Orientation.signs 38 0x706260717261762172a061a9a672a17291726172a072a051a6b0a1b071b0a2b572b571a597a2a0726072b052b271b071a051a1b07120721092a672b5a0b571a5b0a5a1b2b052b2a1a0512150) = box30328_0_gram161_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x706260717261762172a061a9a672a17291726172a072a051a6b0a1b071b0a2b572b571a597a2a0726072b052b271b071a051a1b07120721092a672b5a0b571a5b0a5a1b2b052b2a1a0512150 box30328_0_gram161_run0_eq (box30328_0_gram161_run32_eq)

def box30328_0_gram161 : Tree 12 := .close 38 0x706260717261762172a061a9a672a17291726172a072a051a6b0a1b071b0a2b572b571a597a2a0726072b052b271b071a051a1b07120721092a672b5a0b571a5b0a5a1b2b052b2a1a0512150
private theorem box30328_0_gram161_checked : box30328_0_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram160_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram161_run (by decide +kernel)

private def box30328_0_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram160_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b082a072a087303210a8b782b680b692a686738073a85397a2a072b052b271b071a051a6b0a1b071b072a063703170531063b892a6a2b5b1a586758765a6726572a1723172a0726072b052b271b0717251a051ba21a1b071306520b31072b571a563723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a152b052b2512150))).map Grid.toRows)
private def box30328_0_gram162_run0 : Option (Grid 12) := box30328_0_gram162_run0Rows.map Grid.ofRows
private theorem box30328_0_gram162_run0_eq : (box30328_0_gram160_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b082a072a087303210a8b782b680b692a686738073a85397a2a072b052b271b071a051a6b0a1b071b072a063703170531063b892a6a2b5b1a586758765a6726572a1723172a0726072b052b271b0717251a051ba21a1b071306520b31072b571a563723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a152b052b2512150)) = box30328_0_gram162_run0 := by decide +kernel

private def box30328_0_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram162_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b082a072a087303210a8b782b680b692a686738073a85397a2a072b052b271b071a051a6b0a1b071b072a063703170531063b892a6a2b5b1a586758765a6726572a1723172a0726072))).map Grid.toRows)
private def box30328_0_gram162_run32 : Option (Grid 12) := box30328_0_gram162_run32Rows.map Grid.ofRows
private theorem box30328_0_gram162_run32_eq : (box30328_0_gram162_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b082a072a087303210a8b782b680b692a686738073a85397a2a072b052b271b071a051a6b0a1b071b072a063703170531063b892a6a2b5b1a586758765a6726572a1723172a0726072)) = box30328_0_gram162_run32 := by decide +kernel

private def box30328_0_gram162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram162_run32.bind (run row30328Orientation.signs 10 0x9184987291728172873271b082a072a087303210))).map Grid.toRows)
private def box30328_0_gram162_run64 : Option (Grid 12) := box30328_0_gram162_run64Rows.map Grid.ofRows
private theorem box30328_0_gram162_run64_eq : (box30328_0_gram162_run32.bind (run row30328Orientation.signs 10 0x9184987291728172873271b082a072a087303210)) = box30328_0_gram162_run64 := by decide +kernel

private theorem box30328_0_gram162_run : box30328_0_gram160_right.bind (run row30328Orientation.signs 74 0x9184987291728172873271b082a072a087303210a8b782b680b692a686738073a85397a2a072b052b271b071a051a6b0a1b071b072a063703170531063b892a6a2b5b1a586758765a6726572a1723172a0726072b052b271b0717251a051ba21a1b071306520b31072b571a563723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a152b052b2512150) = box30328_0_gram162_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x9184987291728172873271b082a072a087303210a8b782b680b692a686738073a85397a2a072b052b271b071a051a6b0a1b071b072a063703170531063b892a6a2b5b1a586758765a6726572a1723172a0726072b052b271b0717251a051ba21a1b071306520b31072b571a563723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a152b052b2512150 box30328_0_gram162_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x9184987291728172873271b082a072a087303210a8b782b680b692a686738073a85397a2a072b052b271b071a051a6b0a1b071b072a063703170531063b892a6a2b5b1a586758765a6726572a1723172a0726072 box30328_0_gram162_run32_eq (box30328_0_gram162_run64_eq))

def box30328_0_gram162 : Tree 12 := .close 74 0x9184987291728172873271b082a072a087303210a8b782b680b692a686738073a85397a2a072b052b271b071a051a6b0a1b071b072a063703170531063b892a6a2b5b1a586758765a6726572a1723172a0726072b052b271b0717251a051ba21a1b071306520b31072b571a563723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a5a152b052b2512150
private theorem box30328_0_gram162_checked : box30328_0_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram160_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram162_run (by decide +kernel)

def box30328_0_gram160 : Tree 12 := .split 2 0xa1b2ba75 0 5 (192074930903350) box30328_0_gram161 box30328_0_gram162
private theorem box30328_0_gram160_checked : box30328_0_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram159_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram160_run box30328_0_gram160_left_eq box30328_0_gram160_right_eq box30328_0_gram161_checked box30328_0_gram162_checked

private def box30328_0_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram159_right.bind (run row30328Orientation.signs 6 0x71303120327072a072b5ba75))).map Grid.toRows)
private def box30328_0_gram163_run0 : Option (Grid 12) := box30328_0_gram163_run0Rows.map Grid.ofRows
private theorem box30328_0_gram163_run0_eq : (box30328_0_gram159_right.bind (run row30328Orientation.signs 6 0x71303120327072a072b5ba75)) = box30328_0_gram163_run0 := by decide +kernel

private theorem box30328_0_gram163_run : box30328_0_gram159_right.bind (run row30328Orientation.signs 6 0x71303120327072a072b5ba75) = box30328_0_gram163_run0 :=
  box30328_0_gram163_run0_eq

private def box30328_0_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram163_run0 0 0 0 5 (192074930903350) false).map Grid.toRows)
private def box30328_0_gram163_left : Option (Grid 12) := box30328_0_gram163_leftRows.map Grid.ofRows
private theorem box30328_0_gram163_left_eq : splitChild? row30328Orientation.signs box30328_0_gram163_run0 0 0 0 5 (192074930903350) false = box30328_0_gram163_left := by decide +kernel

private def box30328_0_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram163_run0 0 0 0 5 (192074930903350) true).map Grid.toRows)
private def box30328_0_gram163_right : Option (Grid 12) := box30328_0_gram163_rightRows.map Grid.ofRows
private theorem box30328_0_gram163_right_eq : splitChild? row30328Orientation.signs box30328_0_gram163_run0 0 0 0 5 (192074930903350) true = box30328_0_gram163_right := by decide +kernel

private def box30328_0_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram163_left.bind (run row30328Orientation.signs 27 0x807380a2a872a0728732a05132708730a8b782b680b6a2b572b58675a175876565726072b052b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_0_gram164_run0 : Option (Grid 12) := box30328_0_gram164_run0Rows.map Grid.ofRows
private theorem box30328_0_gram164_run0_eq : (box30328_0_gram163_left.bind (run row30328Orientation.signs 27 0x807380a2a872a0728732a05132708730a8b782b680b6a2b572b58675a175876565726072b052b2717120721072b571a5a152b2512150)) = box30328_0_gram164_run0 := by decide +kernel

private theorem box30328_0_gram164_run : box30328_0_gram163_left.bind (run row30328Orientation.signs 27 0x807380a2a872a0728732a05132708730a8b782b680b6a2b572b58675a175876565726072b052b2717120721072b571a5a152b2512150) = box30328_0_gram164_run0 :=
  box30328_0_gram164_run0_eq

def box30328_0_gram164 : Tree 12 := .close 27 0x807380a2a872a0728732a05132708730a8b782b680b6a2b572b58675a175876565726072b052b2717120721072b571a5a152b2512150
private theorem box30328_0_gram164_checked : box30328_0_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram163_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram164_run (by decide +kernel)

private def box30328_0_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram163_right.bind (run row30328Orientation.signs 32 0x85328270876087305310321082b680b6807386536572b052637031705310721063b872b571a586758765b3a26572a3726372a17231726072b271b0713270652071207210a2b572b571a5a152b0526052b2512150))).map Grid.toRows)
private def box30328_0_gram165_run0 : Option (Grid 12) := box30328_0_gram165_run0Rows.map Grid.ofRows
private theorem box30328_0_gram165_run0_eq : (box30328_0_gram163_right.bind (run row30328Orientation.signs 32 0x85328270876087305310321082b680b6807386536572b052637031705310721063b872b571a586758765b3a26572a3726372a17231726072b271b0713270652071207210a2b572b571a5a152b0526052b2512150)) = box30328_0_gram165_run0 := by decide +kernel

private def box30328_0_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram165_run0.bind (run row30328Orientation.signs 10 0x85328270876087305310321082b680b680738653))).map Grid.toRows)
private def box30328_0_gram165_run32 : Option (Grid 12) := box30328_0_gram165_run32Rows.map Grid.ofRows
private theorem box30328_0_gram165_run32_eq : (box30328_0_gram165_run0.bind (run row30328Orientation.signs 10 0x85328270876087305310321082b680b680738653)) = box30328_0_gram165_run32 := by decide +kernel

private theorem box30328_0_gram165_run : box30328_0_gram163_right.bind (run row30328Orientation.signs 42 0x85328270876087305310321082b680b6807386536572b052637031705310721063b872b571a586758765b3a26572a3726372a17231726072b271b0713270652071207210a2b572b571a5a152b0526052b2512150) = box30328_0_gram165_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x85328270876087305310321082b680b6807386536572b052637031705310721063b872b571a586758765b3a26572a3726372a17231726072b271b0713270652071207210a2b572b571a5a152b0526052b2512150 box30328_0_gram165_run0_eq (box30328_0_gram165_run32_eq)

def box30328_0_gram165 : Tree 12 := .close 42 0x85328270876087305310321082b680b6807386536572b052637031705310721063b872b571a586758765b3a26572a3726372a17231726072b271b0713270652071207210a2b572b571a5a152b0526052b2512150
private theorem box30328_0_gram165_checked : box30328_0_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram163_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram165_run (by decide +kernel)

def box30328_0_gram163 : Tree 12 := .split 6 0x71303120327072a072b5ba75 0 5 (192074930903350) box30328_0_gram164 box30328_0_gram165
private theorem box30328_0_gram163_checked : box30328_0_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram159_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram163_run box30328_0_gram163_left_eq box30328_0_gram163_right_eq box30328_0_gram164_checked box30328_0_gram165_checked

def box30328_0_gram159 : Tree 12 := .split 1 0x6120 5 7 (-134414407414795) box30328_0_gram160 box30328_0_gram163
private theorem box30328_0_gram159_checked : box30328_0_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram158_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram159_run box30328_0_gram159_left_eq box30328_0_gram159_right_eq box30328_0_gram160_checked box30328_0_gram163_checked

private def box30328_0_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram158_right.bind (run row30328Orientation.signs 2 0x72a0a073))).map Grid.toRows)
private def box30328_0_gram166_run0 : Option (Grid 12) := box30328_0_gram166_run0Rows.map Grid.ofRows
private theorem box30328_0_gram166_run0_eq : (box30328_0_gram158_right.bind (run row30328Orientation.signs 2 0x72a0a073)) = box30328_0_gram166_run0 := by decide +kernel

private theorem box30328_0_gram166_run : box30328_0_gram158_right.bind (run row30328Orientation.signs 2 0x72a0a073) = box30328_0_gram166_run0 :=
  box30328_0_gram166_run0_eq

private def box30328_0_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram166_run0 0 0 5 7 (-134414407414795) false).map Grid.toRows)
private def box30328_0_gram166_left : Option (Grid 12) := box30328_0_gram166_leftRows.map Grid.ofRows
private theorem box30328_0_gram166_left_eq : splitChild? row30328Orientation.signs box30328_0_gram166_run0 0 0 5 7 (-134414407414795) false = box30328_0_gram166_left := by decide +kernel

private def box30328_0_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram166_run0 0 0 5 7 (-134414407414795) true).map Grid.toRows)
private def box30328_0_gram166_right : Option (Grid 12) := box30328_0_gram166_rightRows.map Grid.ofRows
private theorem box30328_0_gram166_right_eq : splitChild? row30328Orientation.signs box30328_0_gram166_run0 0 0 5 7 (-134414407414795) true = box30328_0_gram166_right := by decide +kernel

private def box30328_0_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram166_left.bind (run row30328Orientation.signs 32 0x853282713270726087307230762082b6328560738653805263b882b682a086706370b3a58073a85387536520b31053103170713031726072b052725132707130317272513270823071303172725132707130217580733172b2a072a032707130a8b7a0b571a563723172b05287b0a1b0b2a0312072b5a0b571a5b052a1b0b2a072a03270b0a772b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_0_gram167_run0 : Option (Grid 12) := box30328_0_gram167_run0Rows.map Grid.ofRows
private theorem box30328_0_gram167_run0_eq : (box30328_0_gram166_left.bind (run row30328Orientation.signs 32 0x853282713270726087307230762082b6328560738653805263b882b682a086706370b3a58073a85387536520b31053103170713031726072b052725132707130317272513270823071303172725132707130217580733172b2a072a032707130a8b7a0b571a563723172b05287b0a1b0b2a0312072b5a0b571a5b052a1b0b2a072a03270b0a772b5a0b5b0a5ba75)) = box30328_0_gram167_run0 := by decide +kernel

private def box30328_0_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram167_run0.bind (run row30328Orientation.signs 32 0x853282713270726087307230762082b6328560738653805263b882b682a086706370b3a58073a85387536520b31053103170713031726072b0527251327071303172725132708230713031727251))).map Grid.toRows)
private def box30328_0_gram167_run32 : Option (Grid 12) := box30328_0_gram167_run32Rows.map Grid.ofRows
private theorem box30328_0_gram167_run32_eq : (box30328_0_gram167_run0.bind (run row30328Orientation.signs 32 0x853282713270726087307230762082b6328560738653805263b882b682a086706370b3a58073a85387536520b31053103170713031726072b0527251327071303172725132708230713031727251)) = box30328_0_gram167_run32 := by decide +kernel

private def box30328_0_gram167_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram167_run32.bind (run row30328Orientation.signs 7 0x8532827132707260873072307620))).map Grid.toRows)
private def box30328_0_gram167_run64 : Option (Grid 12) := box30328_0_gram167_run64Rows.map Grid.ofRows
private theorem box30328_0_gram167_run64_eq : (box30328_0_gram167_run32.bind (run row30328Orientation.signs 7 0x8532827132707260873072307620)) = box30328_0_gram167_run64 := by decide +kernel

private theorem box30328_0_gram167_run : box30328_0_gram166_left.bind (run row30328Orientation.signs 71 0x853282713270726087307230762082b6328560738653805263b882b682a086706370b3a58073a85387536520b31053103170713031726072b052725132707130317272513270823071303172725132707130217580733172b2a072a032707130a8b7a0b571a563723172b05287b0a1b0b2a0312072b5a0b571a5b052a1b0b2a072a03270b0a772b5a0b5b0a5ba75) = box30328_0_gram167_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x853282713270726087307230762082b6328560738653805263b882b682a086706370b3a58073a85387536520b31053103170713031726072b052725132707130317272513270823071303172725132707130217580733172b2a072a032707130a8b7a0b571a563723172b05287b0a1b0b2a0312072b5a0b571a5b052a1b0b2a072a03270b0a772b5a0b5b0a5ba75 box30328_0_gram167_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x853282713270726087307230762082b6328560738653805263b882b682a086706370b3a58073a85387536520b31053103170713031726072b0527251327071303172725132708230713031727251 box30328_0_gram167_run32_eq (box30328_0_gram167_run64_eq))

def box30328_0_gram167 : Tree 12 := .close 71 0x853282713270726087307230762082b6328560738653805263b882b682a086706370b3a58073a85387536520b31053103170713031726072b052725132707130317272513270823071303172725132707130217580733172b2a072a032707130a8b7a0b571a563723172b05287b0a1b0b2a0312072b5a0b571a5b052a1b0b2a072a03270b0a772b5a0b5b0a5ba75
private theorem box30328_0_gram167_checked : box30328_0_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram166_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram167_run (by decide +kernel)

private def box30328_0_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram166_right.bind (run row30328Orientation.signs 32 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b3768765607386536072637031706520531063b8b37672b58673607331726072b271b07172a0637063b8b376a2b572b5a0b5b1a571a5a17586736072b052b27163703270713063b8b37672b5b1a571a58673a17231726072b27172a063703270713063b8b37672b5a0b571a58673a17231726072b052b27172a063703270713063b8b37672b5a0b571a58675a17231726072b052b27172a0637032707130652063b8b37672b5a0b571a58675a17231726072b052b2a072a0637032707130652063b8b37672b5a0b571a5b0a58675a17231726072b052b2a072a06370327071306520312072b5a0b5b0a563726072b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_0_gram168_run0 : Option (Grid 12) := box30328_0_gram168_run0Rows.map Grid.ofRows
private theorem box30328_0_gram168_run0_eq : (box30328_0_gram166_right.bind (run row30328Orientation.signs 32 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b3768765607386536072637031706520531063b8b37672b58673607331726072b271b07172a0637063b8b376a2b572b5a0b5b1a571a5a17586736072b052b27163703270713063b8b37672b5b1a571a58673a17231726072b27172a063703270713063b8b37672b5a0b571a58673a17231726072b052b27172a063703270713063b8b37672b5a0b571a58675a17231726072b052b27172a0637032707130652063b8b37672b5a0b571a58675a17231726072b052b2a072a0637032707130652063b8b37672b5a0b571a5b0a58675a17231726072b052b2a072a06370327071306520312072b5a0b5b0a563726072b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75)) = box30328_0_gram168_run0 := by decide +kernel

private def box30328_0_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram168_run0.bind (run row30328Orientation.signs 32 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b3768765607386536072637031706520531063b8b37672b58673607331726072b271b07172a0637063b8b376a2b572b5a0b5b1a571a5a17586736072b052b27163703270713063b8b37672b5b1a571a58673a17231726072b27172a063703270713063b8b37672b5a0b571a58673a17231726072b052b27172a063703270713063b8b37672b5a0b571a58675a17231726072b052b27172a0637032707130652063b8b37672b5a0b571a58675a17231726072b052b2a072a0637032707130652063b8b37672b5a0b5))).map Grid.toRows)
private def box30328_0_gram168_run32 : Option (Grid 12) := box30328_0_gram168_run32Rows.map Grid.ofRows
private theorem box30328_0_gram168_run32_eq : (box30328_0_gram168_run0.bind (run row30328Orientation.signs 32 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b3768765607386536072637031706520531063b8b37672b58673607331726072b271b07172a0637063b8b376a2b572b5a0b5b1a571a5a17586736072b052b27163703270713063b8b37672b5b1a571a58673a17231726072b27172a063703270713063b8b37672b5a0b571a58673a17231726072b052b27172a063703270713063b8b37672b5a0b571a58675a17231726072b052b27172a0637032707130652063b8b37672b5a0b571a58675a17231726072b052b2a072a0637032707130652063b8b37672b5a0b5)) = box30328_0_gram168_run32 := by decide +kernel

private def box30328_0_gram168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram168_run32.bind (run row30328Orientation.signs 32 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b3768765607386536072637031706520531063b8b37672b58673607331726072b271b07172a0637063b8b376a2b572b5a0b5b1a571a5a17586736072b052b27163703270713063b8b37672b5b1a571a58673a17231726072b27172a063703270713063b8b37672b5a0b571a58673a17231726072b052b27172a063703270713063b8b37672b5a0b5))).map Grid.toRows)
private def box30328_0_gram168_run64 : Option (Grid 12) := box30328_0_gram168_run64Rows.map Grid.ofRows
private theorem box30328_0_gram168_run64_eq : (box30328_0_gram168_run32.bind (run row30328Orientation.signs 32 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b3768765607386536072637031706520531063b8b37672b58673607331726072b271b07172a0637063b8b376a2b572b5a0b5b1a571a5a17586736072b052b27163703270713063b8b37672b5b1a571a58673a17231726072b27172a063703270713063b8b37672b5a0b571a58673a17231726072b052b27172a063703270713063b8b37672b5a0b5)) = box30328_0_gram168_run64 := by decide +kernel

private def box30328_0_gram168_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram168_run64.bind (run row30328Orientation.signs 32 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b3768765607386536072637031706520531063b8b37672b58673607331726072b271b07172a0637063b8b376a2b572b5a0b5b1a571a5a17586736072b052b27163703270713063b8))).map Grid.toRows)
private def box30328_0_gram168_run96 : Option (Grid 12) := box30328_0_gram168_run96Rows.map Grid.ofRows
private theorem box30328_0_gram168_run96_eq : (box30328_0_gram168_run64.bind (run row30328Orientation.signs 32 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b3768765607386536072637031706520531063b8b37672b58673607331726072b271b07172a0637063b8b376a2b572b5a0b5b1a571a5a17586736072b052b27163703270713063b8)) = box30328_0_gram168_run96 := by decide +kernel

private def box30328_0_gram168_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram168_run96.bind (run row30328Orientation.signs 19 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b376876560738653))).map Grid.toRows)
private def box30328_0_gram168_run128 : Option (Grid 12) := box30328_0_gram168_run128Rows.map Grid.ofRows
private theorem box30328_0_gram168_run128_eq : (box30328_0_gram168_run96.bind (run row30328Orientation.signs 19 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b376876560738653)) = box30328_0_gram168_run128 := by decide +kernel

private theorem box30328_0_gram168_run : box30328_0_gram166_right.bind (run row30328Orientation.signs 147 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b3768765607386536072637031706520531063b8b37672b58673607331726072b271b07172a0637063b8b376a2b572b5a0b5b1a571a5a17586736072b052b27163703270713063b8b37672b5b1a571a58673a17231726072b27172a063703270713063b8b37672b5a0b571a58673a17231726072b052b27172a063703270713063b8b37672b5a0b571a58675a17231726072b052b27172a0637032707130652063b8b37672b5a0b571a58675a17231726072b052b2a072a0637032707130652063b8b37672b5a0b571a5b0a58675a17231726072b052b2a072a06370327071306520312072b5a0b5b0a563726072b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75) = box30328_0_gram168_run128 :=
  run_from_eq row30328Orientation.signs 32 115 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b3768765607386536072637031706520531063b8b37672b58673607331726072b271b07172a0637063b8b376a2b572b5a0b5b1a571a5a17586736072b052b27163703270713063b8b37672b5b1a571a58673a17231726072b27172a063703270713063b8b37672b5a0b571a58673a17231726072b052b27172a063703270713063b8b37672b5a0b571a58675a17231726072b052b27172a0637032707130652063b8b37672b5a0b571a58675a17231726072b052b2a072a0637032707130652063b8b37672b5a0b571a5b0a58675a17231726072b052b2a072a06370327071306520312072b5a0b5b0a563726072b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75 box30328_0_gram168_run0_eq (run_from_eq row30328Orientation.signs 32 83 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b3768765607386536072637031706520531063b8b37672b58673607331726072b271b07172a0637063b8b376a2b572b5a0b5b1a571a5a17586736072b052b27163703270713063b8b37672b5b1a571a58673a17231726072b27172a063703270713063b8b37672b5a0b571a58673a17231726072b052b27172a063703270713063b8b37672b5a0b571a58675a17231726072b052b27172a0637032707130652063b8b37672b5a0b571a58675a17231726072b052b2a072a0637032707130652063b8b37672b5a0b5 box30328_0_gram168_run32_eq (run_from_eq row30328Orientation.signs 32 51 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b3768765607386536072637031706520531063b8b37672b58673607331726072b271b07172a0637063b8b376a2b572b5a0b5b1a571a5a17586736072b052b27163703270713063b8b37672b5b1a571a58673a17231726072b27172a063703270713063b8b37672b5a0b571a58673a17231726072b052b27172a063703270713063b8b37672b5a0b5 box30328_0_gram168_run64_eq (run_from_eq row30328Orientation.signs 32 19 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b3768765607386536072637031706520531063b8b37672b58673607331726072b271b07172a0637063b8b376a2b572b5a0b5b1a571a5a17586736072b052b27163703270713063b8 box30328_0_gram168_run96_eq (box30328_0_gram168_run128_eq))))

def box30328_0_gram168 : Tree 12 := .close 147 0x632060b880b6b08632858273807360738653b06263706520531063b882b6b3768765607386536072637031706520531063b8b37672b58673607331726072b271b07172a0637063b8b376a2b572b5a0b5b1a571a5a17586736072b052b27163703270713063b8b37672b5b1a571a58673a17231726072b27172a063703270713063b8b37672b5a0b571a58673a17231726072b052b27172a063703270713063b8b37672b5a0b571a58675a17231726072b052b27172a0637032707130652063b8b37672b5a0b571a58675a17231726072b052b2a072a0637032707130652063b8b37672b5a0b571a5b0a58675a17231726072b052b2a072a06370327071306520312072b5a0b5b0a563726072b052b2a072a0327065b7b3a7b0a787b572b5a0b571a5b0a5ba75
private theorem box30328_0_gram168_checked : box30328_0_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram166_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram168_run (by decide +kernel)

def box30328_0_gram166 : Tree 12 := .split 2 0x72a0a073 5 7 (-134414407414795) box30328_0_gram167 box30328_0_gram168
private theorem box30328_0_gram166_checked : box30328_0_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram158_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram166_run box30328_0_gram166_left_eq box30328_0_gram166_right_eq box30328_0_gram167_checked box30328_0_gram168_checked

def box30328_0_gram158 : Tree 12 := .split 5 0xa152b052a052b2512150 0 7 (84995899205686) box30328_0_gram159 box30328_0_gram166
private theorem box30328_0_gram158_checked : box30328_0_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram146_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram158_run box30328_0_gram158_left_eq box30328_0_gram158_right_eq box30328_0_gram159_checked box30328_0_gram166_checked

def box30328_0_gram146 : Tree 12 := .split 0 0x0 0 5 (180177260714721) box30328_0_gram147 box30328_0_gram158
theorem box30328_0_gram146_checked : box30328_0_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram132_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram146_run box30328_0_gram146_left_eq box30328_0_gram146_right_eq box30328_0_gram147_checked box30328_0_gram158_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
