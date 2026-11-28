module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_20_gram324_run : box30328_20_gram323_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram323_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram323_left

private def box30328_20_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram323_left 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram324_left : Option (Grid 12) := box30328_20_gram324_leftRows.map Grid.ofRows
private theorem box30328_20_gram324_left_eq : splitChild? row30328Orientation.signs box30328_20_gram323_left 0 0 5 7 (-144259190227577) false = box30328_20_gram324_left := by decide +kernel

private def box30328_20_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram323_left 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram324_right : Option (Grid 12) := box30328_20_gram324_rightRows.map Grid.ofRows
private theorem box30328_20_gram324_right_eq : splitChild? row30328Orientation.signs box30328_20_gram323_left 0 0 5 7 (-144259190227577) true = box30328_20_gram324_right := by decide +kernel

private def box30328_20_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram324_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_20_gram325_run0 : Option (Grid 12) := box30328_20_gram325_run0Rows.map Grid.ofRows
private theorem box30328_20_gram325_run0_eq : (box30328_20_gram324_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_20_gram325_run0 := by decide +kernel

private theorem box30328_20_gram325_run : box30328_20_gram324_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_20_gram325_run0 :=
  box30328_20_gram325_run0_eq

private def box30328_20_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram325_run0 0 0 0 5 (173305477418108) false).map Grid.toRows)
private def box30328_20_gram325_left : Option (Grid 12) := box30328_20_gram325_leftRows.map Grid.ofRows
private theorem box30328_20_gram325_left_eq : splitChild? row30328Orientation.signs box30328_20_gram325_run0 0 0 0 5 (173305477418108) false = box30328_20_gram325_left := by decide +kernel

private def box30328_20_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram325_run0 0 0 0 5 (173305477418108) true).map Grid.toRows)
private def box30328_20_gram325_right : Option (Grid 12) := box30328_20_gram325_rightRows.map Grid.ofRows
private theorem box30328_20_gram325_right_eq : splitChild? row30328Orientation.signs box30328_20_gram325_run0 0 0 0 5 (173305477418108) true = box30328_20_gram325_right := by decide +kernel

private def box30328_20_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram325_left.bind (run row30328Orientation.signs 32 0x85638653538263727632653272a032a063b882b6a2b586538253a37263726532b271a05171b072a032a0b310531063b831b7a2b5b1a586738273a372a172a072b052b271b071a051a1b071b072a032a0b3706370b31063b8a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a372a1723172a072b052b271b071a051a1b071b072a032706520721072b571a56372a0726072b052b271b071a051a1b071b0721072b5a0b571a5b0a5a172b052b271a051a1b07120721072b571a5b0a5a051a1b0b2a03270721072b5a0b571a5b0a5b052b2a1a0512150))).map Grid.toRows)
private def box30328_20_gram326_run0 : Option (Grid 12) := box30328_20_gram326_run0Rows.map Grid.ofRows
private theorem box30328_20_gram326_run0_eq : (box30328_20_gram325_left.bind (run row30328Orientation.signs 32 0x85638653538263727632653272a032a063b882b6a2b586538253a37263726532b271a05171b072a032a0b310531063b831b7a2b5b1a586738273a372a172a072b052b271b071a051a1b071b072a032a0b3706370b31063b8a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a372a1723172a072b052b271b071a051a1b071b072a032706520721072b571a56372a0726072b052b271b071a051a1b071b0721072b5a0b571a5b0a5a172b052b271a051a1b07120721072b571a5b0a5a051a1b0b2a03270721072b5a0b571a5b0a5b052b2a1a0512150)) = box30328_20_gram326_run0 := by decide +kernel

private def box30328_20_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram326_run0.bind (run row30328Orientation.signs 32 0x85638653538263727632653272a032a063b882b6a2b586538253a37263726532b271a05171b072a032a0b310531063b831b7a2b5b1a586738273a372a172a072b052b271b071a051a1b071b072a032a0b3706370b31063b8a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a372a1723172a072b052b271b071a051a1b071b072a032706520721072b571a56372a0726072b052b271))).map Grid.toRows)
private def box30328_20_gram326_run32 : Option (Grid 12) := box30328_20_gram326_run32Rows.map Grid.ofRows
private theorem box30328_20_gram326_run32_eq : (box30328_20_gram326_run0.bind (run row30328Orientation.signs 32 0x85638653538263727632653272a032a063b882b6a2b586538253a37263726532b271a05171b072a032a0b310531063b831b7a2b5b1a586738273a372a172a072b052b271b071a051a1b071b072a032a0b3706370b31063b8a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a372a1723172a072b052b271b071a051a1b071b072a032706520721072b571a56372a0726072b052b271)) = box30328_20_gram326_run32 := by decide +kernel

private def box30328_20_gram326_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram326_run32.bind (run row30328Orientation.signs 32 0x85638653538263727632653272a032a063b882b6a2b586538253a37263726532b271a05171b072a032a0b310531063b831b7a2b5b1a586738273a372a172a072b052b271b071a051a1b071b072a032a0b3706370b31063b8a2b5b1a5867587656572a372a172a0726072b052))).map Grid.toRows)
private def box30328_20_gram326_run64 : Option (Grid 12) := box30328_20_gram326_run64Rows.map Grid.ofRows
private theorem box30328_20_gram326_run64_eq : (box30328_20_gram326_run32.bind (run row30328Orientation.signs 32 0x85638653538263727632653272a032a063b882b6a2b586538253a37263726532b271a05171b072a032a0b310531063b831b7a2b5b1a586738273a372a172a072b052b271b071a051a1b071b072a032a0b3706370b31063b8a2b5b1a5867587656572a372a172a0726072b052)) = box30328_20_gram326_run64 := by decide +kernel

private def box30328_20_gram326_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram326_run64.bind (run row30328Orientation.signs 22 0x85638653538263727632653272a032a063b882b6a2b586538253a37263726532b271a05171b072a032a0b310))).map Grid.toRows)
private def box30328_20_gram326_run96 : Option (Grid 12) := box30328_20_gram326_run96Rows.map Grid.ofRows
private theorem box30328_20_gram326_run96_eq : (box30328_20_gram326_run64.bind (run row30328Orientation.signs 22 0x85638653538263727632653272a032a063b882b6a2b586538253a37263726532b271a05171b072a032a0b310)) = box30328_20_gram326_run96 := by decide +kernel

private theorem box30328_20_gram326_run : box30328_20_gram325_left.bind (run row30328Orientation.signs 118 0x85638653538263727632653272a032a063b882b6a2b586538253a37263726532b271a05171b072a032a0b310531063b831b7a2b5b1a586738273a372a172a072b052b271b071a051a1b071b072a032a0b3706370b31063b8a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a372a1723172a072b052b271b071a051a1b071b072a032706520721072b571a56372a0726072b052b271b071a051a1b071b0721072b5a0b571a5b0a5a172b052b271a051a1b07120721072b571a5b0a5a051a1b0b2a03270721072b5a0b571a5b0a5b052b2a1a0512150) = box30328_20_gram326_run96 :=
  run_from_eq row30328Orientation.signs 32 86 0x85638653538263727632653272a032a063b882b6a2b586538253a37263726532b271a05171b072a032a0b310531063b831b7a2b5b1a586738273a372a172a072b052b271b071a051a1b071b072a032a0b3706370b31063b8a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a372a1723172a072b052b271b071a051a1b071b072a032706520721072b571a56372a0726072b052b271b071a051a1b071b0721072b5a0b571a5b0a5a172b052b271a051a1b07120721072b571a5b0a5a051a1b0b2a03270721072b5a0b571a5b0a5b052b2a1a0512150 box30328_20_gram326_run0_eq (run_from_eq row30328Orientation.signs 32 54 0x85638653538263727632653272a032a063b882b6a2b586538253a37263726532b271a05171b072a032a0b310531063b831b7a2b5b1a586738273a372a172a072b052b271b071a051a1b071b072a032a0b3706370b31063b8a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a372a1723172a072b052b271b071a051a1b071b072a032706520721072b571a56372a0726072b052b271 box30328_20_gram326_run32_eq (run_from_eq row30328Orientation.signs 32 22 0x85638653538263727632653272a032a063b882b6a2b586538253a37263726532b271a05171b072a032a0b310531063b831b7a2b5b1a586738273a372a172a072b052b271b071a051a1b071b072a032a0b3706370b31063b8a2b5b1a5867587656572a372a172a0726072b052 box30328_20_gram326_run64_eq (box30328_20_gram326_run96_eq)))

def box30328_20_gram326 : Tree 12 := .close 118 0x85638653538263727632653272a032a063b882b6a2b586538253a37263726532b271a05171b072a032a0b310531063b831b7a2b5b1a586738273a372a172a072b052b271b071a051a1b071b072a032a0b3706370b31063b8a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a372a1723172a072b052b271b071a051a1b071b072a032706520721072b571a56372a0726072b052b271b071a051a1b071b0721072b5a0b571a5b0a5a172b052b271a051a1b07120721072b571a5b0a5a051a1b0b2a03270721072b5a0b571a5b0a5b052b2a1a0512150
private theorem box30328_20_gram326_checked : box30328_20_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram325_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram326_run (by decide +kernel)

private def box30328_20_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram325_right.bind (run row30328Orientation.signs 32 0x6072b052a051a1b0b2a072a072b5a0b571a5b0a56372b052a051a1b0b2a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0b0a5a051a1b0a0b5b0a5b052b2a12150))).map Grid.toRows)
private def box30328_20_gram327_run0 : Option (Grid 12) := box30328_20_gram327_run0Rows.map Grid.ofRows
private theorem box30328_20_gram327_run0_eq : (box30328_20_gram325_right.bind (run row30328Orientation.signs 32 0x6072b052a051a1b0b2a072a072b5a0b571a5b0a56372b052a051a1b0b2a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0b0a5a051a1b0a0b5b0a5b052b2a12150)) = box30328_20_gram327_run0 := by decide +kernel

private def box30328_20_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram327_run0.bind (run row30328Orientation.signs 2 0x6072b052))).map Grid.toRows)
private def box30328_20_gram327_run32 : Option (Grid 12) := box30328_20_gram327_run32Rows.map Grid.ofRows
private theorem box30328_20_gram327_run32_eq : (box30328_20_gram327_run0.bind (run row30328Orientation.signs 2 0x6072b052)) = box30328_20_gram327_run32 := by decide +kernel

private theorem box30328_20_gram327_run : box30328_20_gram325_right.bind (run row30328Orientation.signs 34 0x6072b052a051a1b0b2a072a072b5a0b571a5b0a56372b052a051a1b0b2a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0b0a5a051a1b0a0b5b0a5b052b2a12150) = box30328_20_gram327_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x6072b052a051a1b0b2a072a072b5a0b571a5b0a56372b052a051a1b0b2a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0b0a5a051a1b0a0b5b0a5b052b2a12150 box30328_20_gram327_run0_eq (box30328_20_gram327_run32_eq)

private def box30328_20_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram327_run32 0 0 0 7 (81674856769580) false).map Grid.toRows)
private def box30328_20_gram327_left : Option (Grid 12) := box30328_20_gram327_leftRows.map Grid.ofRows
private theorem box30328_20_gram327_left_eq : splitChild? row30328Orientation.signs box30328_20_gram327_run32 0 0 0 7 (81674856769580) false = box30328_20_gram327_left := by decide +kernel

private def box30328_20_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram327_run32 0 0 0 7 (81674856769580) true).map Grid.toRows)
private def box30328_20_gram327_right : Option (Grid 12) := box30328_20_gram327_rightRows.map Grid.ofRows
private theorem box30328_20_gram327_right_eq : splitChild? row30328Orientation.signs box30328_20_gram327_run32 0 0 0 7 (81674856769580) true = box30328_20_gram327_right := by decide +kernel

private def box30328_20_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram327_left.bind (run row30328Orientation.signs 32 0x765353826532321063b882b6865382536572653282a0b37063703170b3105310321063b853b782b6a2b586738073a853a0726072b052b271b071a05187b0a1b071b072a0b37063703170b3105310a8b7a2b5b1a5a1723172a0726072b052b271b071a05187b0a1b071b072a0327065207210))).map Grid.toRows)
private def box30328_20_gram328_run0 : Option (Grid 12) := box30328_20_gram328_run0Rows.map Grid.ofRows
private theorem box30328_20_gram328_run0_eq : (box30328_20_gram327_left.bind (run row30328Orientation.signs 32 0x765353826532321063b882b6865382536572653282a0b37063703170b3105310321063b853b782b6a2b586738073a853a0726072b052b271b071a05187b0a1b071b072a0b37063703170b3105310a8b7a2b5b1a5a1723172a0726072b052b271b071a05187b0a1b071b072a0327065207210)) = box30328_20_gram328_run0 := by decide +kernel

private def box30328_20_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram328_run0.bind (run row30328Orientation.signs 25 0x765353826532321063b882b6865382536572653282a0b37063703170b3105310321063b853b782b6a2b586738073a853a072))).map Grid.toRows)
private def box30328_20_gram328_run32 : Option (Grid 12) := box30328_20_gram328_run32Rows.map Grid.ofRows
private theorem box30328_20_gram328_run32_eq : (box30328_20_gram328_run0.bind (run row30328Orientation.signs 25 0x765353826532321063b882b6865382536572653282a0b37063703170b3105310321063b853b782b6a2b586738073a853a072)) = box30328_20_gram328_run32 := by decide +kernel

private theorem box30328_20_gram328_run : box30328_20_gram327_left.bind (run row30328Orientation.signs 57 0x765353826532321063b882b6865382536572653282a0b37063703170b3105310321063b853b782b6a2b586738073a853a0726072b052b271b071a05187b0a1b071b072a0b37063703170b3105310a8b7a2b5b1a5a1723172a0726072b052b271b071a05187b0a1b071b072a0327065207210) = box30328_20_gram328_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x765353826532321063b882b6865382536572653282a0b37063703170b3105310321063b853b782b6a2b586738073a853a0726072b052b271b071a05187b0a1b071b072a0b37063703170b3105310a8b7a2b5b1a5a1723172a0726072b052b271b071a05187b0a1b071b072a0327065207210 box30328_20_gram328_run0_eq (box30328_20_gram328_run32_eq)

def box30328_20_gram328 : Tree 12 := .close 57 0x765353826532321063b882b6865382536572653282a0b37063703170b3105310321063b853b782b6a2b586738073a853a0726072b052b271b071a05187b0a1b071b072a0b37063703170b3105310a8b7a2b5b1a5a1723172a0726072b052b271b071a05187b0a1b071b072a0327065207210
private theorem box30328_20_gram328_checked : box30328_20_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram327_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram328_run (by decide +kernel)

private def box30328_20_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram327_right.bind (run row30328Orientation.signs 32 0x65838653538285326532637063b882b686538253657260726532652063b8b3a5867382738753b3105310321072a0637031703172b052b071a051a1b071b0b2a03270))).map Grid.toRows)
private def box30328_20_gram329_run0 : Option (Grid 12) := box30328_20_gram329_run0Rows.map Grid.ofRows
private theorem box30328_20_gram329_run0_eq : (box30328_20_gram327_right.bind (run row30328Orientation.signs 32 0x65838653538285326532637063b882b686538253657260726532652063b8b3a5867382738753b3105310321072a0637031703172b052b071a051a1b071b0b2a03270)) = box30328_20_gram329_run0 := by decide +kernel

private def box30328_20_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram329_run0.bind (run row30328Orientation.signs 1 0x6583))).map Grid.toRows)
private def box30328_20_gram329_run32 : Option (Grid 12) := box30328_20_gram329_run32Rows.map Grid.ofRows
private theorem box30328_20_gram329_run32_eq : (box30328_20_gram329_run0.bind (run row30328Orientation.signs 1 0x6583)) = box30328_20_gram329_run32 := by decide +kernel

private theorem box30328_20_gram329_run : box30328_20_gram327_right.bind (run row30328Orientation.signs 33 0x65838653538285326532637063b882b686538253657260726532652063b8b3a5867382738753b3105310321072a0637031703172b052b071a051a1b071b0b2a03270) = box30328_20_gram329_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x65838653538285326532637063b882b686538253657260726532652063b8b3a5867382738753b3105310321072a0637031703172b052b071a051a1b071b0b2a03270 box30328_20_gram329_run0_eq (box30328_20_gram329_run32_eq)

def box30328_20_gram329 : Tree 12 := .close 33 0x65838653538285326532637063b882b686538253657260726532652063b8b3a5867382738753b3105310321072a0637031703172b052b071a051a1b071b0b2a03270
private theorem box30328_20_gram329_checked : box30328_20_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram327_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram329_run (by decide +kernel)

def box30328_20_gram327 : Tree 12 := .split 34 0x6072b052a051a1b0b2a072a072b5a0b571a5b0a56372b052a051a1b0b2a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0b0a5a051a1b0a0b5b0a5b052b2a12150 0 7 (81674856769580) box30328_20_gram328 box30328_20_gram329
private theorem box30328_20_gram327_checked : box30328_20_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram325_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram327_run box30328_20_gram327_left_eq box30328_20_gram327_right_eq box30328_20_gram328_checked box30328_20_gram329_checked

def box30328_20_gram325 : Tree 12 := .split 2 0xa1b5ba75 0 5 (173305477418108) box30328_20_gram326 box30328_20_gram327
private theorem box30328_20_gram325_checked : box30328_20_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram324_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram325_run box30328_20_gram325_left_eq box30328_20_gram325_right_eq box30328_20_gram326_checked box30328_20_gram327_checked

private def box30328_20_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram324_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75))).map Grid.toRows)
private def box30328_20_gram330_run0 : Option (Grid 12) := box30328_20_gram330_run0Rows.map Grid.ofRows
private theorem box30328_20_gram330_run0_eq : (box30328_20_gram324_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75)) = box30328_20_gram330_run0 := by decide +kernel

private theorem box30328_20_gram330_run : box30328_20_gram324_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75) = box30328_20_gram330_run0 :=
  box30328_20_gram330_run0_eq

private def box30328_20_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram330_run0 0 0 0 5 (173305477418108) false).map Grid.toRows)
private def box30328_20_gram330_left : Option (Grid 12) := box30328_20_gram330_leftRows.map Grid.ofRows
private theorem box30328_20_gram330_left_eq : splitChild? row30328Orientation.signs box30328_20_gram330_run0 0 0 0 5 (173305477418108) false = box30328_20_gram330_left := by decide +kernel

private def box30328_20_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram330_run0 0 0 0 5 (173305477418108) true).map Grid.toRows)
private def box30328_20_gram330_right : Option (Grid 12) := box30328_20_gram330_rightRows.map Grid.ofRows
private theorem box30328_20_gram330_right_eq : splitChild? row30328Orientation.signs box30328_20_gram330_run0 0 0 0 5 (173305477418108) true = box30328_20_gram330_right := by decide +kernel

private def box30328_20_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram330_left.bind (run row30328Orientation.signs 32 0x7086807676858675876580736572873272a032a0873082b680b6a2b58675b27587656572a372a0726072b052b271b071a0513270721072b571a5a175a172b2717120721072b571a5b0a5a172b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_20_gram331_run0 : Option (Grid 12) := box30328_20_gram331_run0Rows.map Grid.ofRows
private theorem box30328_20_gram331_run0_eq : (box30328_20_gram330_left.bind (run row30328Orientation.signs 32 0x7086807676858675876580736572873272a032a0873082b680b6a2b58675b27587656572a372a0726072b052b271b071a0513270721072b571a5a175a172b2717120721072b571a5b0a5a172b2717120721072b571a5a152b2512150)) = box30328_20_gram331_run0 := by decide +kernel

private def box30328_20_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram331_run0.bind (run row30328Orientation.signs 14 0x7086807676858675876580736572873272a032a0873082b680b6a2b5))).map Grid.toRows)
private def box30328_20_gram331_run32 : Option (Grid 12) := box30328_20_gram331_run32Rows.map Grid.ofRows
private theorem box30328_20_gram331_run32_eq : (box30328_20_gram331_run0.bind (run row30328Orientation.signs 14 0x7086807676858675876580736572873272a032a0873082b680b6a2b5)) = box30328_20_gram331_run32 := by decide +kernel

private theorem box30328_20_gram331_run : box30328_20_gram330_left.bind (run row30328Orientation.signs 46 0x7086807676858675876580736572873272a032a0873082b680b6a2b58675b27587656572a372a0726072b052b271b071a0513270721072b571a5a175a172b2717120721072b571a5b0a5a172b2717120721072b571a5a152b2512150) = box30328_20_gram331_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x7086807676858675876580736572873272a032a0873082b680b6a2b58675b27587656572a372a0726072b052b271b071a0513270721072b571a5a175a172b2717120721072b571a5b0a5a172b2717120721072b571a5a152b2512150 box30328_20_gram331_run0_eq (box30328_20_gram331_run32_eq)

def box30328_20_gram331 : Tree 12 := .close 46 0x7086807676858675876580736572873272a032a0873082b680b6a2b58675b27587656572a372a0726072b052b271b071a0513270721072b571a5a175a172b2717120721072b571a5b0a5a172b2717120721072b571a5a152b2512150
private theorem box30328_20_gram331_checked : box30328_20_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram330_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram331_run (by decide +kernel)

private def box30328_20_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram330_right.bind (run row30328Orientation.signs 32 0x91849872917281728732984171b082a072a032a08130a8b7a3b782b680b68673807397a29172b3703170b31063b831b7a2b5b2758765867397a26572b052b271b071a05171b072a06370b31063b892a6a2b5b1a58675b275a1758765a67265723172a0726072b052b271b071a05132707120b3107210b3a7a2b572b5b1a571a5b275a1756372a1723172b052b271b071327065207120721072b571a5a1726072b2717120721072b571a5b0a5a172b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_20_gram332_run0 : Option (Grid 12) := box30328_20_gram332_run0Rows.map Grid.ofRows
private theorem box30328_20_gram332_run0_eq : (box30328_20_gram330_right.bind (run row30328Orientation.signs 32 0x91849872917281728732984171b082a072a032a08130a8b7a3b782b680b68673807397a29172b3703170b31063b831b7a2b5b2758765867397a26572b052b271b071a05171b072a06370b31063b892a6a2b5b1a58675b275a1758765a67265723172a0726072b052b271b071a05132707120b3107210b3a7a2b572b5b1a571a5b275a1756372a1723172b052b271b071327065207120721072b571a5a1726072b2717120721072b571a5b0a5a172b2717120721072b571a5a152b2512150)) = box30328_20_gram332_run0 := by decide +kernel

private def box30328_20_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram332_run0.bind (run row30328Orientation.signs 32 0x91849872917281728732984171b082a072a032a08130a8b7a3b782b680b68673807397a29172b3703170b31063b831b7a2b5b2758765867397a26572b052b271b071a05171b072a06370b31063b892a6a2b5b1a58675b275a1758765a67265723172a0726072b052b271b071a05132707120b3107210b3a7a2b572b5b1a5))).map Grid.toRows)
private def box30328_20_gram332_run32 : Option (Grid 12) := box30328_20_gram332_run32Rows.map Grid.ofRows
private theorem box30328_20_gram332_run32_eq : (box30328_20_gram332_run0.bind (run row30328Orientation.signs 32 0x91849872917281728732984171b082a072a032a08130a8b7a3b782b680b68673807397a29172b3703170b31063b831b7a2b5b2758765867397a26572b052b271b071a05171b072a06370b31063b892a6a2b5b1a58675b275a1758765a67265723172a0726072b052b271b071a05132707120b3107210b3a7a2b572b5b1a5)) = box30328_20_gram332_run32 := by decide +kernel

private def box30328_20_gram332_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram332_run32.bind (run row30328Orientation.signs 31 0x91849872917281728732984171b082a072a032a08130a8b7a3b782b680b68673807397a29172b3703170b31063b831b7a2b5b2758765867397a26572b052))).map Grid.toRows)
private def box30328_20_gram332_run64 : Option (Grid 12) := box30328_20_gram332_run64Rows.map Grid.ofRows
private theorem box30328_20_gram332_run64_eq : (box30328_20_gram332_run32.bind (run row30328Orientation.signs 31 0x91849872917281728732984171b082a072a032a08130a8b7a3b782b680b68673807397a29172b3703170b31063b831b7a2b5b2758765867397a26572b052)) = box30328_20_gram332_run64 := by decide +kernel

private theorem box30328_20_gram332_run : box30328_20_gram330_right.bind (run row30328Orientation.signs 95 0x91849872917281728732984171b082a072a032a08130a8b7a3b782b680b68673807397a29172b3703170b31063b831b7a2b5b2758765867397a26572b052b271b071a05171b072a06370b31063b892a6a2b5b1a58675b275a1758765a67265723172a0726072b052b271b071a05132707120b3107210b3a7a2b572b5b1a571a5b275a1756372a1723172b052b271b071327065207120721072b571a5a1726072b2717120721072b571a5b0a5a172b2717120721072b571a5a152b2512150) = box30328_20_gram332_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x91849872917281728732984171b082a072a032a08130a8b7a3b782b680b68673807397a29172b3703170b31063b831b7a2b5b2758765867397a26572b052b271b071a05171b072a06370b31063b892a6a2b5b1a58675b275a1758765a67265723172a0726072b052b271b071a05132707120b3107210b3a7a2b572b5b1a571a5b275a1756372a1723172b052b271b071327065207120721072b571a5a1726072b2717120721072b571a5b0a5a172b2717120721072b571a5a152b2512150 box30328_20_gram332_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x91849872917281728732984171b082a072a032a08130a8b7a3b782b680b68673807397a29172b3703170b31063b831b7a2b5b2758765867397a26572b052b271b071a05171b072a06370b31063b892a6a2b5b1a58675b275a1758765a67265723172a0726072b052b271b071a05132707120b3107210b3a7a2b572b5b1a5 box30328_20_gram332_run32_eq (box30328_20_gram332_run64_eq))

def box30328_20_gram332 : Tree 12 := .close 95 0x91849872917281728732984171b082a072a032a08130a8b7a3b782b680b68673807397a29172b3703170b31063b831b7a2b5b2758765867397a26572b052b271b071a05171b072a06370b31063b892a6a2b5b1a58675b275a1758765a67265723172a0726072b052b271b071a05132707120b3107210b3a7a2b572b5b1a571a5b275a1756372a1723172b052b271b071327065207120721072b571a5a1726072b2717120721072b571a5b0a5a172b2717120721072b571a5a152b2512150
private theorem box30328_20_gram332_checked : box30328_20_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram330_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram332_run (by decide +kernel)

def box30328_20_gram330 : Tree 12 := .split 3 0x72a0a0b5ba75 0 5 (173305477418108) box30328_20_gram331 box30328_20_gram332
private theorem box30328_20_gram330_checked : box30328_20_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram324_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram330_run box30328_20_gram330_left_eq box30328_20_gram330_right_eq box30328_20_gram331_checked box30328_20_gram332_checked

def box30328_20_gram324 : Tree 12 := .split 0 0x0 5 7 (-144259190227577) box30328_20_gram325 box30328_20_gram330
theorem box30328_20_gram324_checked : box30328_20_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram323_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram324_run box30328_20_gram324_left_eq box30328_20_gram324_right_eq box30328_20_gram325_checked box30328_20_gram330_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
