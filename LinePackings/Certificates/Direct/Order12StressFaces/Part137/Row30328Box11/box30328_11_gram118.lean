module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram108_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_11_gram118_run0 : Option (Grid 12) := box30328_11_gram118_run0Rows.map Grid.ofRows
private theorem box30328_11_gram118_run0_eq : (box30328_11_gram108_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_11_gram118_run0 := by decide +kernel

private theorem box30328_11_gram118_run : box30328_11_gram108_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_11_gram118_run0 :=
  box30328_11_gram118_run0_eq

private def box30328_11_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram118_run0 0 0 0 5 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram118_left : Option (Grid 12) := box30328_11_gram118_leftRows.map Grid.ofRows
private theorem box30328_11_gram118_left_eq : splitChild? row30328Orientation.signs box30328_11_gram118_run0 0 0 0 5 (136074157382387) false = box30328_11_gram118_left := by decide +kernel

private def box30328_11_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram118_run0 0 0 0 5 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram118_right : Option (Grid 12) := box30328_11_gram118_rightRows.map Grid.ofRows
private theorem box30328_11_gram118_right_eq : splitChild? row30328Orientation.signs box30328_11_gram118_run0 0 0 0 5 (136074157382387) true = box30328_11_gram118_right := by decide +kernel

private def box30328_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram118_left.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_11_gram119_run0 : Option (Grid 12) := box30328_11_gram119_run0Rows.map Grid.ofRows
private theorem box30328_11_gram119_run0_eq : (box30328_11_gram118_left.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_11_gram119_run0 := by decide +kernel

private theorem box30328_11_gram119_run : box30328_11_gram118_left.bind (run row30328Orientation.signs 2 0x31202150) = box30328_11_gram119_run0 :=
  box30328_11_gram119_run0_eq

private def box30328_11_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram119_run0 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram119_left : Option (Grid 12) := box30328_11_gram119_leftRows.map Grid.ofRows
private theorem box30328_11_gram119_left_eq : splitChild? row30328Orientation.signs box30328_11_gram119_run0 0 0 5 7 (-183854079001750) false = box30328_11_gram119_left := by decide +kernel

private def box30328_11_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram119_run0 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram119_right : Option (Grid 12) := box30328_11_gram119_rightRows.map Grid.ofRows
private theorem box30328_11_gram119_right_eq : splitChild? row30328Orientation.signs box30328_11_gram119_run0 0 0 5 7 (-183854079001750) true = box30328_11_gram119_right := by decide +kernel

private def box30328_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram119_left.bind (run row30328Orientation.signs 9 0xa0b5b0a5b052a051a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram120_run0 : Option (Grid 12) := box30328_11_gram120_run0Rows.map Grid.ofRows
private theorem box30328_11_gram120_run0_eq : (box30328_11_gram119_left.bind (run row30328Orientation.signs 9 0xa0b5b0a5b052a051a8b572b5a1b5b2a5ba75)) = box30328_11_gram120_run0 := by decide +kernel

private theorem box30328_11_gram120_run : box30328_11_gram119_left.bind (run row30328Orientation.signs 9 0xa0b5b0a5b052a051a8b572b5a1b5b2a5ba75) = box30328_11_gram120_run0 :=
  box30328_11_gram120_run0_eq

private def box30328_11_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram120_run0 0 0 0 7 (101108986783525) false).map Grid.toRows)
private def box30328_11_gram120_left : Option (Grid 12) := box30328_11_gram120_leftRows.map Grid.ofRows
private theorem box30328_11_gram120_left_eq : splitChild? row30328Orientation.signs box30328_11_gram120_run0 0 0 0 7 (101108986783525) false = box30328_11_gram120_left := by decide +kernel

private def box30328_11_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram120_run0 0 0 0 7 (101108986783525) true).map Grid.toRows)
private def box30328_11_gram120_right : Option (Grid 12) := box30328_11_gram120_rightRows.map Grid.ofRows
private theorem box30328_11_gram120_right_eq : splitChild? row30328Orientation.signs box30328_11_gram120_run0 0 0 0 7 (101108986783525) true = box30328_11_gram120_right := by decide +kernel

private def box30328_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram120_left.bind (run row30328Orientation.signs 19 0x53b7b073b370317031b772b571a5b073a1b071b0b3a0b2a0a37071a5b073a072b3a072a0a370))).map Grid.toRows)
private def box30328_11_gram121_run0 : Option (Grid 12) := box30328_11_gram121_run0Rows.map Grid.ofRows
private theorem box30328_11_gram121_run0_eq : (box30328_11_gram120_left.bind (run row30328Orientation.signs 19 0x53b7b073b370317031b772b571a5b073a1b071b0b3a0b2a0a37071a5b073a072b3a072a0a370)) = box30328_11_gram121_run0 := by decide +kernel

private theorem box30328_11_gram121_run : box30328_11_gram120_left.bind (run row30328Orientation.signs 19 0x53b7b073b370317031b772b571a5b073a1b071b0b3a0b2a0a37071a5b073a072b3a072a0a370) = box30328_11_gram121_run0 :=
  box30328_11_gram121_run0_eq

private def box30328_11_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram121_run0 0 0 0 5 (124419100516100) false).map Grid.toRows)
private def box30328_11_gram121_left : Option (Grid 12) := box30328_11_gram121_leftRows.map Grid.ofRows
private theorem box30328_11_gram121_left_eq : splitChild? row30328Orientation.signs box30328_11_gram121_run0 0 0 0 5 (124419100516100) false = box30328_11_gram121_left := by decide +kernel

private def box30328_11_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram121_run0 0 0 0 5 (124419100516100) true).map Grid.toRows)
private def box30328_11_gram121_right : Option (Grid 12) := box30328_11_gram121_rightRows.map Grid.ofRows
private theorem box30328_11_gram121_right_eq : splitChild? row30328Orientation.signs box30328_11_gram121_run0 0 0 0 5 (124419100516100) true = box30328_11_gram121_right := by decide +kernel

private def box30328_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram121_left.bind (run row30328Orientation.signs 32 0x60736382867260528250852063b882b680b66085658380738672607287628732653272a063b882b686736372a072873272a087b3a2538253a372a07272a0b370823053203210b052a0512150))).map Grid.toRows)
private def box30328_11_gram122_run0 : Option (Grid 12) := box30328_11_gram122_run0Rows.map Grid.ofRows
private theorem box30328_11_gram122_run0_eq : (box30328_11_gram121_left.bind (run row30328Orientation.signs 32 0x60736382867260528250852063b882b680b66085658380738672607287628732653272a063b882b686736372a072873272a087b3a2538253a372a07272a0b370823053203210b052a0512150)) = box30328_11_gram122_run0 := by decide +kernel

private def box30328_11_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram122_run0.bind (run row30328Orientation.signs 6 0x607363828672605282508520))).map Grid.toRows)
private def box30328_11_gram122_run32 : Option (Grid 12) := box30328_11_gram122_run32Rows.map Grid.ofRows
private theorem box30328_11_gram122_run32_eq : (box30328_11_gram122_run0.bind (run row30328Orientation.signs 6 0x607363828672605282508520)) = box30328_11_gram122_run32 := by decide +kernel

private theorem box30328_11_gram122_run : box30328_11_gram121_left.bind (run row30328Orientation.signs 38 0x60736382867260528250852063b882b680b66085658380738672607287628732653272a063b882b686736372a072873272a087b3a2538253a372a07272a0b370823053203210b052a0512150) = box30328_11_gram122_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x60736382867260528250852063b882b680b66085658380738672607287628732653272a063b882b686736372a072873272a087b3a2538253a372a07272a0b370823053203210b052a0512150 box30328_11_gram122_run0_eq (box30328_11_gram122_run32_eq)

def box30328_11_gram122 : Tree 12 := .close 38 0x60736382867260528250852063b882b680b66085658380738672607287628732653272a063b882b686736372a072873272a087b3a2538253a372a07272a0b370823053203210b052a0512150
private theorem box30328_11_gram122_checked : box30328_11_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram121_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram122_run (by decide +kernel)

private def box30328_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram121_right.bind (run row30328Orientation.signs 27 0x63b886baa853a372a6b065b072a0a25365a2a0726072a6b072a0ba70ba5053b7a253a372a072607272a0b37031203210b052a0512150))).map Grid.toRows)
private def box30328_11_gram123_run0 : Option (Grid 12) := box30328_11_gram123_run0Rows.map Grid.ofRows
private theorem box30328_11_gram123_run0_eq : (box30328_11_gram121_right.bind (run row30328Orientation.signs 27 0x63b886baa853a372a6b065b072a0a25365a2a0726072a6b072a0ba70ba5053b7a253a372a072607272a0b37031203210b052a0512150)) = box30328_11_gram123_run0 := by decide +kernel

private theorem box30328_11_gram123_run : box30328_11_gram121_right.bind (run row30328Orientation.signs 27 0x63b886baa853a372a6b065b072a0a25365a2a0726072a6b072a0ba70ba5053b7a253a372a072607272a0b37031203210b052a0512150) = box30328_11_gram123_run0 :=
  box30328_11_gram123_run0_eq

private def box30328_11_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram123_run0 0 0 5 7 (-194929288790930) false).map Grid.toRows)
private def box30328_11_gram123_left : Option (Grid 12) := box30328_11_gram123_leftRows.map Grid.ofRows
private theorem box30328_11_gram123_left_eq : splitChild? row30328Orientation.signs box30328_11_gram123_run0 0 0 5 7 (-194929288790930) false = box30328_11_gram123_left := by decide +kernel

private def box30328_11_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram123_run0 0 0 5 7 (-194929288790930) true).map Grid.toRows)
private def box30328_11_gram123_right : Option (Grid 12) := box30328_11_gram123_rightRows.map Grid.ofRows
private theorem box30328_11_gram123_right_eq : splitChild? row30328Orientation.signs box30328_11_gram123_run0 0 0 5 7 (-194929288790930) true = box30328_11_gram123_right := by decide +kernel

private def box30328_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram123_left.bind (run row30328Orientation.signs 32 0x807676b5876565837083807386726372876280526052873276326532321063b882b672b5658386538253637265b0b2a072a03170823053b772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_11_gram124_run0 : Option (Grid 12) := box30328_11_gram124_run0Rows.map Grid.ofRows
private theorem box30328_11_gram124_run0_eq : (box30328_11_gram123_left.bind (run row30328Orientation.signs 32 0x807676b5876565837083807386726372876280526052873276326532321063b882b672b5658386538253637265b0b2a072a03170823053b772b5a0b571a5b0a5ba75)) = box30328_11_gram124_run0 := by decide +kernel

private def box30328_11_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram124_run0.bind (run row30328Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30328_11_gram124_run32 : Option (Grid 12) := box30328_11_gram124_run32Rows.map Grid.ofRows
private theorem box30328_11_gram124_run32_eq : (box30328_11_gram124_run0.bind (run row30328Orientation.signs 1 0x8076)) = box30328_11_gram124_run32 := by decide +kernel

private theorem box30328_11_gram124_run : box30328_11_gram123_left.bind (run row30328Orientation.signs 33 0x807676b5876565837083807386726372876280526052873276326532321063b882b672b5658386538253637265b0b2a072a03170823053b772b5a0b571a5b0a5ba75) = box30328_11_gram124_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x807676b5876565837083807386726372876280526052873276326532321063b882b672b5658386538253637265b0b2a072a03170823053b772b5a0b571a5b0a5ba75 box30328_11_gram124_run0_eq (box30328_11_gram124_run32_eq)

def box30328_11_gram124 : Tree 12 := .close 33 0x807676b5876565837083807386726372876280526052873276326532321063b882b672b5658386538253637265b0b2a072a03170823053b772b5a0b571a5b0a5ba75
private theorem box30328_11_gram124_checked : box30328_11_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram123_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram124_run (by decide +kernel)

private def box30328_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram123_right.bind (run row30328Orientation.signs 17 0x7653536263526532321063b865838653637272a0317086ba53b772b5a0b571a5ba75))).map Grid.toRows)
private def box30328_11_gram125_run0 : Option (Grid 12) := box30328_11_gram125_run0Rows.map Grid.ofRows
private theorem box30328_11_gram125_run0_eq : (box30328_11_gram123_right.bind (run row30328Orientation.signs 17 0x7653536263526532321063b865838653637272a0317086ba53b772b5a0b571a5ba75)) = box30328_11_gram125_run0 := by decide +kernel

private theorem box30328_11_gram125_run : box30328_11_gram123_right.bind (run row30328Orientation.signs 17 0x7653536263526532321063b865838653637272a0317086ba53b772b5a0b571a5ba75) = box30328_11_gram125_run0 :=
  box30328_11_gram125_run0_eq

def box30328_11_gram125 : Tree 12 := .close 17 0x7653536263526532321063b865838653637272a0317086ba53b772b5a0b571a5ba75
private theorem box30328_11_gram125_checked : box30328_11_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram123_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram125_run (by decide +kernel)

def box30328_11_gram123 : Tree 12 := .split 27 0x63b886baa853a372a6b065b072a0a25365a2a0726072a6b072a0ba70ba5053b7a253a372a072607272a0b37031203210b052a0512150 5 7 (-194929288790930) box30328_11_gram124 box30328_11_gram125
private theorem box30328_11_gram123_checked : box30328_11_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram121_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram123_run box30328_11_gram123_left_eq box30328_11_gram123_right_eq box30328_11_gram124_checked box30328_11_gram125_checked

def box30328_11_gram121 : Tree 12 := .split 19 0x53b7b073b370317031b772b571a5b073a1b071b0b3a0b2a0a37071a5b073a072b3a072a0a370 0 5 (124419100516100) box30328_11_gram122 box30328_11_gram123
private theorem box30328_11_gram121_checked : box30328_11_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram120_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram121_run box30328_11_gram121_left_eq box30328_11_gram121_right_eq box30328_11_gram122_checked box30328_11_gram123_checked

private def box30328_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram120_right.bind (run row30328Orientation.signs 32 0x63b86572607265b086a032a0317072b531a5a853a672a372a0726072b2a032a053b772b565a2a372a072a6b071b0b2a072a032a0b37071a5b073a372a0726072b052a051a1b0b3a0b2a072a032a0b0738073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_11_gram126_run0 : Option (Grid 12) := box30328_11_gram126_run0Rows.map Grid.ofRows
private theorem box30328_11_gram126_run0_eq : (box30328_11_gram120_right.bind (run row30328Orientation.signs 32 0x63b86572607265b086a032a0317072b531a5a853a672a372a0726072b2a032a053b772b565a2a372a072a6b071b0b2a072a032a0b37071a5b073a372a0726072b052a051a1b0b3a0b2a072a032a0b0738073b3a2a372a07232707230)) = box30328_11_gram126_run0 := by decide +kernel

private def box30328_11_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram126_run0.bind (run row30328Orientation.signs 14 0x63b86572607265b086a032a0317072b531a5a853a672a372a0726072))).map Grid.toRows)
private def box30328_11_gram126_run32 : Option (Grid 12) := box30328_11_gram126_run32Rows.map Grid.ofRows
private theorem box30328_11_gram126_run32_eq : (box30328_11_gram126_run0.bind (run row30328Orientation.signs 14 0x63b86572607265b086a032a0317072b531a5a853a672a372a0726072)) = box30328_11_gram126_run32 := by decide +kernel

private theorem box30328_11_gram126_run : box30328_11_gram120_right.bind (run row30328Orientation.signs 46 0x63b86572607265b086a032a0317072b531a5a853a672a372a0726072b2a032a053b772b565a2a372a072a6b071b0b2a072a032a0b37071a5b073a372a0726072b052a051a1b0b3a0b2a072a032a0b0738073b3a2a372a07232707230) = box30328_11_gram126_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x63b86572607265b086a032a0317072b531a5a853a672a372a0726072b2a032a053b772b565a2a372a072a6b071b0b2a072a032a0b37071a5b073a372a0726072b052a051a1b0b3a0b2a072a032a0b0738073b3a2a372a07232707230 box30328_11_gram126_run0_eq (box30328_11_gram126_run32_eq)

private def box30328_11_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram126_run32 0 0 0 5 (124419100516100) false).map Grid.toRows)
private def box30328_11_gram126_left : Option (Grid 12) := box30328_11_gram126_leftRows.map Grid.ofRows
private theorem box30328_11_gram126_left_eq : splitChild? row30328Orientation.signs box30328_11_gram126_run32 0 0 0 5 (124419100516100) false = box30328_11_gram126_left := by decide +kernel

private def box30328_11_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram126_run32 0 0 0 5 (124419100516100) true).map Grid.toRows)
private def box30328_11_gram126_right : Option (Grid 12) := box30328_11_gram126_rightRows.map Grid.ofRows
private theorem box30328_11_gram126_right_eq : splitChild? row30328Orientation.signs box30328_11_gram126_run32 0 0 0 5 (124419100516100) true = box30328_11_gram126_right := by decide +kernel

private def box30328_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram126_left.bind (run row30328Orientation.signs 18 0x63203276638565836073856386536372763265325320321063b88653637265b086502150))).map Grid.toRows)
private def box30328_11_gram127_run0 : Option (Grid 12) := box30328_11_gram127_run0Rows.map Grid.ofRows
private theorem box30328_11_gram127_run0_eq : (box30328_11_gram126_left.bind (run row30328Orientation.signs 18 0x63203276638565836073856386536372763265325320321063b88653637265b086502150)) = box30328_11_gram127_run0 := by decide +kernel

private theorem box30328_11_gram127_run : box30328_11_gram126_left.bind (run row30328Orientation.signs 18 0x63203276638565836073856386536372763265325320321063b88653637265b086502150) = box30328_11_gram127_run0 :=
  box30328_11_gram127_run0_eq

def box30328_11_gram127 : Tree 12 := .close 18 0x63203276638565836073856386536372763265325320321063b88653637265b086502150
private theorem box30328_11_gram127_checked : box30328_11_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram126_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram127_run (by decide +kernel)

private def box30328_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram126_right.bind (run row30328Orientation.signs 18 0x7063605263b86583865363b886ba53b7a853a3726372a6b0b370ba503210b052a0512150))).map Grid.toRows)
private def box30328_11_gram128_run0 : Option (Grid 12) := box30328_11_gram128_run0Rows.map Grid.ofRows
private theorem box30328_11_gram128_run0_eq : (box30328_11_gram126_right.bind (run row30328Orientation.signs 18 0x7063605263b86583865363b886ba53b7a853a3726372a6b0b370ba503210b052a0512150)) = box30328_11_gram128_run0 := by decide +kernel

private theorem box30328_11_gram128_run : box30328_11_gram126_right.bind (run row30328Orientation.signs 18 0x7063605263b86583865363b886ba53b7a853a3726372a6b0b370ba503210b052a0512150) = box30328_11_gram128_run0 :=
  box30328_11_gram128_run0_eq

def box30328_11_gram128 : Tree 12 := .close 18 0x7063605263b86583865363b886ba53b7a853a3726372a6b0b370ba503210b052a0512150
private theorem box30328_11_gram128_checked : box30328_11_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram126_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram128_run (by decide +kernel)

def box30328_11_gram126 : Tree 12 := .split 46 0x63b86572607265b086a032a0317072b531a5a853a672a372a0726072b2a032a053b772b565a2a372a072a6b071b0b2a072a032a0b37071a5b073a372a0726072b052a051a1b0b3a0b2a072a032a0b0738073b3a2a372a07232707230 0 5 (124419100516100) box30328_11_gram127 box30328_11_gram128
private theorem box30328_11_gram126_checked : box30328_11_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram120_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram126_run box30328_11_gram126_left_eq box30328_11_gram126_right_eq box30328_11_gram127_checked box30328_11_gram128_checked

def box30328_11_gram120 : Tree 12 := .split 9 0xa0b5b0a5b052a051a8b572b5a1b5b2a5ba75 0 7 (101108986783525) box30328_11_gram121 box30328_11_gram126
private theorem box30328_11_gram120_checked : box30328_11_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram119_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram120_run box30328_11_gram120_left_eq box30328_11_gram120_right_eq box30328_11_gram121_checked box30328_11_gram126_checked

private def box30328_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram119_right.bind (run row30328Orientation.signs 10 0x72a0a072721071a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram129_run0 : Option (Grid 12) := box30328_11_gram129_run0Rows.map Grid.ofRows
private theorem box30328_11_gram129_run0_eq : (box30328_11_gram119_right.bind (run row30328Orientation.signs 10 0x72a0a072721071a5b052a05172b5a1b5b2a5ba75)) = box30328_11_gram129_run0 := by decide +kernel

private theorem box30328_11_gram129_run : box30328_11_gram119_right.bind (run row30328Orientation.signs 10 0x72a0a072721071a5b052a05172b5a1b5b2a5ba75) = box30328_11_gram129_run0 :=
  box30328_11_gram129_run0_eq

private def box30328_11_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram129_run0 0 0 0 7 (101108986783525) false).map Grid.toRows)
private def box30328_11_gram129_left : Option (Grid 12) := box30328_11_gram129_leftRows.map Grid.ofRows
private theorem box30328_11_gram129_left_eq : splitChild? row30328Orientation.signs box30328_11_gram129_run0 0 0 0 7 (101108986783525) false = box30328_11_gram129_left := by decide +kernel

private def box30328_11_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram129_run0 0 0 0 7 (101108986783525) true).map Grid.toRows)
private def box30328_11_gram129_right : Option (Grid 12) := box30328_11_gram129_rightRows.map Grid.ofRows
private theorem box30328_11_gram129_right_eq : splitChild? row30328Orientation.signs box30328_11_gram129_run0 0 0 0 7 (101108986783525) true = box30328_11_gram129_right := by decide +kernel

private def box30328_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram129_left.bind (run row30328Orientation.signs 32 0x3120327676b572b56385b26565838653637265b05320321063b853b7867587b36072b07165b071b065a072a0a670b3703170b31031b772b571a5a0726072b052b271b071a051a1b071b072b571a5b073b3a2a372a172a072b052b271327071207210))).map Grid.toRows)
private def box30328_11_gram130_run0 : Option (Grid 12) := box30328_11_gram130_run0Rows.map Grid.ofRows
private theorem box30328_11_gram130_run0_eq : (box30328_11_gram129_left.bind (run row30328Orientation.signs 32 0x3120327676b572b56385b26565838653637265b05320321063b853b7867587b36072b07165b071b065a072a0a670b3703170b31031b772b571a5a0726072b052b271b071a051a1b071b072b571a5b073b3a2a372a172a072b052b271327071207210)) = box30328_11_gram130_run0 := by decide +kernel

private def box30328_11_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram130_run0.bind (run row30328Orientation.signs 17 0x3120327676b572b56385b26565838653637265b05320321063b853b7867587b36072))).map Grid.toRows)
private def box30328_11_gram130_run32 : Option (Grid 12) := box30328_11_gram130_run32Rows.map Grid.ofRows
private theorem box30328_11_gram130_run32_eq : (box30328_11_gram130_run0.bind (run row30328Orientation.signs 17 0x3120327676b572b56385b26565838653637265b05320321063b853b7867587b36072)) = box30328_11_gram130_run32 := by decide +kernel

private theorem box30328_11_gram130_run : box30328_11_gram129_left.bind (run row30328Orientation.signs 49 0x3120327676b572b56385b26565838653637265b05320321063b853b7867587b36072b07165b071b065a072a0a670b3703170b31031b772b571a5a0726072b052b271b071a051a1b071b072b571a5b073b3a2a372a172a072b052b271327071207210) = box30328_11_gram130_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x3120327676b572b56385b26565838653637265b05320321063b853b7867587b36072b07165b071b065a072a0a670b3703170b31031b772b571a5a0726072b052b271b071a051a1b071b072b571a5b073b3a2a372a172a072b052b271327071207210 box30328_11_gram130_run0_eq (box30328_11_gram130_run32_eq)

def box30328_11_gram130 : Tree 12 := .close 49 0x3120327676b572b56385b26565838653637265b05320321063b853b7867587b36072b07165b071b065a072a0a670b3703170b31031b772b571a5a0726072b052b271b071a051a1b071b072b571a5b073b3a2a372a172a072b052b271327071207210
private theorem box30328_11_gram130_checked : box30328_11_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram129_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram130_run (by decide +kernel)

private def box30328_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram129_right.bind (run row30328Orientation.signs 32 0x652060b880b665838673807363726072876286a072a063b882b686738073a8538753a2538253a3726372823053203210a8b753b787b372a0b370317031b7b073a072607271b072a0b37072b571a5b073b052a051a1b0b3a0b2a0b0738073b3a2a672a372a07232707230))).map Grid.toRows)
private def box30328_11_gram131_run0 : Option (Grid 12) := box30328_11_gram131_run0Rows.map Grid.ofRows
private theorem box30328_11_gram131_run0_eq : (box30328_11_gram129_right.bind (run row30328Orientation.signs 32 0x652060b880b665838673807363726072876286a072a063b882b686738073a8538753a2538253a3726372823053203210a8b753b787b372a0b370317031b7b073a072607271b072a0b37072b571a5b073b052a051a1b0b3a0b2a0b0738073b3a2a672a372a07232707230)) = box30328_11_gram131_run0 := by decide +kernel

private def box30328_11_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram131_run0.bind (run row30328Orientation.signs 21 0x652060b880b665838673807363726072876286a072a063b882b686738073a8538753a2538253a3726372))).map Grid.toRows)
private def box30328_11_gram131_run32 : Option (Grid 12) := box30328_11_gram131_run32Rows.map Grid.ofRows
private theorem box30328_11_gram131_run32_eq : (box30328_11_gram131_run0.bind (run row30328Orientation.signs 21 0x652060b880b665838673807363726072876286a072a063b882b686738073a8538753a2538253a3726372)) = box30328_11_gram131_run32 := by decide +kernel

private theorem box30328_11_gram131_run : box30328_11_gram129_right.bind (run row30328Orientation.signs 53 0x652060b880b665838673807363726072876286a072a063b882b686738073a8538753a2538253a3726372823053203210a8b753b787b372a0b370317031b7b073a072607271b072a0b37072b571a5b073b052a051a1b0b3a0b2a0b0738073b3a2a672a372a07232707230) = box30328_11_gram131_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x652060b880b665838673807363726072876286a072a063b882b686738073a8538753a2538253a3726372823053203210a8b753b787b372a0b370317031b7b073a072607271b072a0b37072b571a5b073b052a051a1b0b3a0b2a0b0738073b3a2a672a372a07232707230 box30328_11_gram131_run0_eq (box30328_11_gram131_run32_eq)

def box30328_11_gram131 : Tree 12 := .close 53 0x652060b880b665838673807363726072876286a072a063b882b686738073a8538753a2538253a3726372823053203210a8b753b787b372a0b370317031b7b073a072607271b072a0b37072b571a5b073b052a051a1b0b3a0b2a0b0738073b3a2a672a372a07232707230
private theorem box30328_11_gram131_checked : box30328_11_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram129_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram131_run (by decide +kernel)

def box30328_11_gram129 : Tree 12 := .split 10 0x72a0a072721071a5b052a05172b5a1b5b2a5ba75 0 7 (101108986783525) box30328_11_gram130 box30328_11_gram131
private theorem box30328_11_gram129_checked : box30328_11_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram119_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram129_run box30328_11_gram129_left_eq box30328_11_gram129_right_eq box30328_11_gram130_checked box30328_11_gram131_checked

def box30328_11_gram119 : Tree 12 := .split 2 0x31202150 5 7 (-183854079001750) box30328_11_gram120 box30328_11_gram129
private theorem box30328_11_gram119_checked : box30328_11_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram118_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram119_run box30328_11_gram119_left_eq box30328_11_gram119_right_eq box30328_11_gram120_checked box30328_11_gram129_checked

private theorem box30328_11_gram132_run : box30328_11_gram118_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram118_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram118_right

private def box30328_11_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram118_right 0 0 5 7 (-183854079001750) false).map Grid.toRows)
private def box30328_11_gram132_left : Option (Grid 12) := box30328_11_gram132_leftRows.map Grid.ofRows
private theorem box30328_11_gram132_left_eq : splitChild? row30328Orientation.signs box30328_11_gram118_right 0 0 5 7 (-183854079001750) false = box30328_11_gram132_left := by decide +kernel

private def box30328_11_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram118_right 0 0 5 7 (-183854079001750) true).map Grid.toRows)
private def box30328_11_gram132_right : Option (Grid 12) := box30328_11_gram132_rightRows.map Grid.ofRows
private theorem box30328_11_gram132_right_eq : splitChild? row30328Orientation.signs box30328_11_gram118_right 0 0 5 7 (-183854079001750) true = box30328_11_gram132_right := by decide +kernel

private def box30328_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram132_left.bind (run row30328Orientation.signs 18 0xb3a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram133_run0 : Option (Grid 12) := box30328_11_gram133_run0Rows.map Grid.ofRows
private theorem box30328_11_gram133_run0_eq : (box30328_11_gram132_left.bind (run row30328Orientation.signs 18 0xb3a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_11_gram133_run0 := by decide +kernel

private theorem box30328_11_gram133_run : box30328_11_gram132_left.bind (run row30328Orientation.signs 18 0xb3a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_11_gram133_run0 :=
  box30328_11_gram133_run0_eq

private def box30328_11_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram133_run0 0 0 0 7 (101108986783525) false).map Grid.toRows)
private def box30328_11_gram133_left : Option (Grid 12) := box30328_11_gram133_leftRows.map Grid.ofRows
private theorem box30328_11_gram133_left_eq : splitChild? row30328Orientation.signs box30328_11_gram133_run0 0 0 0 7 (101108986783525) false = box30328_11_gram133_left := by decide +kernel

private def box30328_11_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram133_run0 0 0 0 7 (101108986783525) true).map Grid.toRows)
private def box30328_11_gram133_right : Option (Grid 12) := box30328_11_gram133_rightRows.map Grid.ofRows
private theorem box30328_11_gram133_right_eq : splitChild? row30328Orientation.signs box30328_11_gram133_run0 0 0 0 7 (101108986783525) true = box30328_11_gram133_right := by decide +kernel

private def box30328_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram133_left.bind (run row30328Orientation.signs 5 0x317053b731b771b0b370))).map Grid.toRows)
private def box30328_11_gram134_run0 : Option (Grid 12) := box30328_11_gram134_run0Rows.map Grid.ofRows
private theorem box30328_11_gram134_run0_eq : (box30328_11_gram133_left.bind (run row30328Orientation.signs 5 0x317053b731b771b0b370)) = box30328_11_gram134_run0 := by decide +kernel

private theorem box30328_11_gram134_run : box30328_11_gram133_left.bind (run row30328Orientation.signs 5 0x317053b731b771b0b370) = box30328_11_gram134_run0 :=
  box30328_11_gram134_run0_eq

private def box30328_11_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram134_run0 0 0 0 5 (147729214248674) false).map Grid.toRows)
private def box30328_11_gram134_left : Option (Grid 12) := box30328_11_gram134_leftRows.map Grid.ofRows
private theorem box30328_11_gram134_left_eq : splitChild? row30328Orientation.signs box30328_11_gram134_run0 0 0 0 5 (147729214248674) false = box30328_11_gram134_left := by decide +kernel

private def box30328_11_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram134_run0 0 0 0 5 (147729214248674) true).map Grid.toRows)
private def box30328_11_gram134_right : Option (Grid 12) := box30328_11_gram134_rightRows.map Grid.ofRows
private theorem box30328_11_gram134_right_eq : splitChild? row30328Orientation.signs box30328_11_gram134_run0 0 0 0 5 (147729214248674) true = box30328_11_gram134_right := by decide +kernel

private def box30328_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram134_left.bind (run row30328Orientation.signs 32 0x807387628052825082b68073867287628052873282b68253867286a0321082b68073a8538753825386a03150321053b787b3a853a672a372607272a0b370823031203210a0b5b0a580738753b052a05121505310))).map Grid.toRows)
private def box30328_11_gram135_run0 : Option (Grid 12) := box30328_11_gram135_run0Rows.map Grid.ofRows
private theorem box30328_11_gram135_run0_eq : (box30328_11_gram134_left.bind (run row30328Orientation.signs 32 0x807387628052825082b68073867287628052873282b68253867286a0321082b68073a8538753825386a03150321053b787b3a853a672a372607272a0b370823031203210a0b5b0a580738753b052a05121505310)) = box30328_11_gram135_run0 := by decide +kernel

private def box30328_11_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram135_run0.bind (run row30328Orientation.signs 10 0x807387628052825082b680738672876280528732))).map Grid.toRows)
private def box30328_11_gram135_run32 : Option (Grid 12) := box30328_11_gram135_run32Rows.map Grid.ofRows
private theorem box30328_11_gram135_run32_eq : (box30328_11_gram135_run0.bind (run row30328Orientation.signs 10 0x807387628052825082b680738672876280528732)) = box30328_11_gram135_run32 := by decide +kernel

private theorem box30328_11_gram135_run : box30328_11_gram134_left.bind (run row30328Orientation.signs 42 0x807387628052825082b68073867287628052873282b68253867286a0321082b68073a8538753825386a03150321053b787b3a853a672a372607272a0b370823031203210a0b5b0a580738753b052a05121505310) = box30328_11_gram135_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x807387628052825082b68073867287628052873282b68253867286a0321082b68073a8538753825386a03150321053b787b3a853a672a372607272a0b370823031203210a0b5b0a580738753b052a05121505310 box30328_11_gram135_run0_eq (box30328_11_gram135_run32_eq)

def box30328_11_gram135 : Tree 12 := .close 42 0x807387628052825082b68073867287628052873282b68253867286a0321082b68073a8538753825386a03150321053b787b3a853a672a372607272a0b370823031203210a0b5b0a580738753b052a05121505310
private theorem box30328_11_gram135_checked : box30328_11_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram134_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram135_run (by decide +kernel)

private def box30328_11_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram134_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram136_run0 : Option (Grid 12) := box30328_11_gram136_run0Rows.map Grid.ofRows
private theorem box30328_11_gram136_run0_eq : (box30328_11_gram134_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram136_run0 := by decide +kernel

private theorem box30328_11_gram136_run : box30328_11_gram134_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram136_run0 :=
  box30328_11_gram136_run0_eq

def box30328_11_gram136 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram136_checked : box30328_11_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram134_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram136_run (by decide +kernel)

def box30328_11_gram134 : Tree 12 := .split 5 0x317053b731b771b0b370 0 5 (147729214248674) box30328_11_gram135 box30328_11_gram136
private theorem box30328_11_gram134_checked : box30328_11_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram133_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram134_run box30328_11_gram134_left_eq box30328_11_gram134_right_eq box30328_11_gram135_checked box30328_11_gram136_checked

private def box30328_11_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram133_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_11_gram137_run0 : Option (Grid 12) := box30328_11_gram137_run0Rows.map Grid.ofRows
private theorem box30328_11_gram137_run0_eq : (box30328_11_gram133_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_11_gram137_run0 := by decide +kernel

private theorem box30328_11_gram137_run : box30328_11_gram133_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_11_gram137_run0 :=
  box30328_11_gram137_run0_eq

def box30328_11_gram137 : Tree 12 := .close 1 0x7150
private theorem box30328_11_gram137_checked : box30328_11_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram133_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram137_run (by decide +kernel)

def box30328_11_gram133 : Tree 12 := .split 18 0xb3a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75 0 7 (101108986783525) box30328_11_gram134 box30328_11_gram137
private theorem box30328_11_gram133_checked : box30328_11_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram132_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram133_run box30328_11_gram133_left_eq box30328_11_gram133_right_eq box30328_11_gram134_checked box30328_11_gram137_checked

private def box30328_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram132_right.bind (run row30328Orientation.signs 32 0xb3a031b7b073a37271b0b3a072a032a0a372327072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_11_gram138_run0 : Option (Grid 12) := box30328_11_gram138_run0Rows.map Grid.ofRows
private theorem box30328_11_gram138_run0_eq : (box30328_11_gram132_right.bind (run row30328Orientation.signs 32 0xb3a031b7b073a37271b0b3a072a032a0a372327072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_11_gram138_run0 := by decide +kernel

private theorem box30328_11_gram138_run : box30328_11_gram132_right.bind (run row30328Orientation.signs 32 0xb3a031b7b073a37271b0b3a072a032a0a372327072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_11_gram138_run0 :=
  box30328_11_gram138_run0_eq

private def box30328_11_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram138_run0 0 0 0 7 (101108986783525) false).map Grid.toRows)
private def box30328_11_gram138_left : Option (Grid 12) := box30328_11_gram138_leftRows.map Grid.ofRows
private theorem box30328_11_gram138_left_eq : splitChild? row30328Orientation.signs box30328_11_gram138_run0 0 0 0 7 (101108986783525) false = box30328_11_gram138_left := by decide +kernel

private def box30328_11_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram138_run0 0 0 0 7 (101108986783525) true).map Grid.toRows)
private def box30328_11_gram138_right : Option (Grid 12) := box30328_11_gram138_rightRows.map Grid.ofRows
private theorem box30328_11_gram138_right_eq : splitChild? row30328Orientation.signs box30328_11_gram138_run0 0 0 0 7 (101108986783525) true = box30328_11_gram138_right := by decide +kernel

private def box30328_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram138_left.bind (run row30328Orientation.signs 32 0x80b66085658386738073637260728762b05287326532b07171b065a0b2a072a032a063b882b6a2538253a372a072b052b071a051a6b0a1b071b072a032a0867053b787b3827380738753a253a3726372a0726072a051a1b0b2a072a032a0b370531053b7a372a072b052b07171b0b2a072a032a0b3703170))).map Grid.toRows)
private def box30328_11_gram139_run0 : Option (Grid 12) := box30328_11_gram139_run0Rows.map Grid.ofRows
private theorem box30328_11_gram139_run0_eq : (box30328_11_gram138_left.bind (run row30328Orientation.signs 32 0x80b66085658386738073637260728762b05287326532b07171b065a0b2a072a032a063b882b6a2538253a372a072b052b071a051a6b0a1b071b072a032a0867053b787b3827380738753a253a3726372a0726072a051a1b0b2a072a032a0b370531053b7a372a072b052b07171b0b2a072a032a0b3703170)) = box30328_11_gram139_run0 := by decide +kernel

private def box30328_11_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram139_run0.bind (run row30328Orientation.signs 28 0x80b66085658386738073637260728762b05287326532b07171b065a0b2a072a032a063b882b6a2538253a372a072b052b071a051a6b0a1b0))).map Grid.toRows)
private def box30328_11_gram139_run32 : Option (Grid 12) := box30328_11_gram139_run32Rows.map Grid.ofRows
private theorem box30328_11_gram139_run32_eq : (box30328_11_gram139_run0.bind (run row30328Orientation.signs 28 0x80b66085658386738073637260728762b05287326532b07171b065a0b2a072a032a063b882b6a2538253a372a072b052b071a051a6b0a1b0)) = box30328_11_gram139_run32 := by decide +kernel

private theorem box30328_11_gram139_run : box30328_11_gram138_left.bind (run row30328Orientation.signs 60 0x80b66085658386738073637260728762b05287326532b07171b065a0b2a072a032a063b882b6a2538253a372a072b052b071a051a6b0a1b071b072a032a0867053b787b3827380738753a253a3726372a0726072a051a1b0b2a072a032a0b370531053b7a372a072b052b07171b0b2a072a032a0b3703170) = box30328_11_gram139_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x80b66085658386738073637260728762b05287326532b07171b065a0b2a072a032a063b882b6a2538253a372a072b052b071a051a6b0a1b071b072a032a0867053b787b3827380738753a253a3726372a0726072a051a1b0b2a072a032a0b370531053b7a372a072b052b07171b0b2a072a032a0b3703170 box30328_11_gram139_run0_eq (box30328_11_gram139_run32_eq)

def box30328_11_gram139 : Tree 12 := .close 60 0x80b66085658386738073637260728762b05287326532b07171b065a0b2a072a032a063b882b6a2538253a372a072b052b071a051a6b0a1b071b072a032a0867053b787b3827380738753a253a3726372a0726072a051a1b0b2a072a032a0b370531053b7a372a072b052b07171b0b2a072a032a0b3703170
private theorem box30328_11_gram139_checked : box30328_11_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram138_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram139_run (by decide +kernel)

private def box30328_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram138_right.bind (run row30328Orientation.signs 15 0xa8b753b7a6726072b370823080738753a372b052b2a05310b07332a03170))).map Grid.toRows)
private def box30328_11_gram140_run0 : Option (Grid 12) := box30328_11_gram140_run0Rows.map Grid.ofRows
private theorem box30328_11_gram140_run0_eq : (box30328_11_gram138_right.bind (run row30328Orientation.signs 15 0xa8b753b7a6726072b370823080738753a372b052b2a05310b07332a03170)) = box30328_11_gram140_run0 := by decide +kernel

private theorem box30328_11_gram140_run : box30328_11_gram138_right.bind (run row30328Orientation.signs 15 0xa8b753b7a6726072b370823080738753a372b052b2a05310b07332a03170) = box30328_11_gram140_run0 :=
  box30328_11_gram140_run0_eq

private def box30328_11_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram140_run0 0 0 0 5 (147729214248674) false).map Grid.toRows)
private def box30328_11_gram140_left : Option (Grid 12) := box30328_11_gram140_leftRows.map Grid.ofRows
private theorem box30328_11_gram140_left_eq : splitChild? row30328Orientation.signs box30328_11_gram140_run0 0 0 0 5 (147729214248674) false = box30328_11_gram140_left := by decide +kernel

private def box30328_11_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram140_run0 0 0 0 5 (147729214248674) true).map Grid.toRows)
private def box30328_11_gram140_right : Option (Grid 12) := box30328_11_gram140_rightRows.map Grid.ofRows
private theorem box30328_11_gram140_right_eq : splitChild? row30328Orientation.signs box30328_11_gram140_run0 0 0 0 5 (147729214248674) true = box30328_11_gram140_right := by decide +kernel

private def box30328_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram140_left.bind (run row30328Orientation.signs 32 0x70b6b0866085768365838673807363726072876280528732653272a063b882b6a2538253a372637286a0321053b7a853a37272a0b37031203210a8b7a0b58753b052a0512150))).map Grid.toRows)
private def box30328_11_gram141_run0 : Option (Grid 12) := box30328_11_gram141_run0Rows.map Grid.ofRows
private theorem box30328_11_gram141_run0_eq : (box30328_11_gram140_left.bind (run row30328Orientation.signs 32 0x70b6b0866085768365838673807363726072876280528732653272a063b882b6a2538253a372637286a0321053b7a853a37272a0b37031203210a8b7a0b58753b052a0512150)) = box30328_11_gram141_run0 := by decide +kernel

private def box30328_11_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram141_run0.bind (run row30328Orientation.signs 3 0x70b6b0866085))).map Grid.toRows)
private def box30328_11_gram141_run32 : Option (Grid 12) := box30328_11_gram141_run32Rows.map Grid.ofRows
private theorem box30328_11_gram141_run32_eq : (box30328_11_gram141_run0.bind (run row30328Orientation.signs 3 0x70b6b0866085)) = box30328_11_gram141_run32 := by decide +kernel

private theorem box30328_11_gram141_run : box30328_11_gram140_left.bind (run row30328Orientation.signs 35 0x70b6b0866085768365838673807363726072876280528732653272a063b882b6a2538253a372637286a0321053b7a853a37272a0b37031203210a8b7a0b58753b052a0512150) = box30328_11_gram141_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x70b6b0866085768365838673807363726072876280528732653272a063b882b6a2538253a372637286a0321053b7a853a37272a0b37031203210a8b7a0b58753b052a0512150 box30328_11_gram141_run0_eq (box30328_11_gram141_run32_eq)

def box30328_11_gram141 : Tree 12 := .close 35 0x70b6b0866085768365838673807363726072876280528732653272a063b882b6a2538253a372637286a0321053b7a853a37272a0b37031203210a8b7a0b58753b052a0512150
private theorem box30328_11_gram141_checked : box30328_11_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram140_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram141_run (by decide +kernel)

private def box30328_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram140_right.bind (run row30328Orientation.signs 13 0x80738762805282b6825386a03210a0b58073a853875321505310))).map Grid.toRows)
private def box30328_11_gram142_run0 : Option (Grid 12) := box30328_11_gram142_run0Rows.map Grid.ofRows
private theorem box30328_11_gram142_run0_eq : (box30328_11_gram140_right.bind (run row30328Orientation.signs 13 0x80738762805282b6825386a03210a0b58073a853875321505310)) = box30328_11_gram142_run0 := by decide +kernel

private theorem box30328_11_gram142_run : box30328_11_gram140_right.bind (run row30328Orientation.signs 13 0x80738762805282b6825386a03210a0b58073a853875321505310) = box30328_11_gram142_run0 :=
  box30328_11_gram142_run0_eq

def box30328_11_gram142 : Tree 12 := .close 13 0x80738762805282b6825386a03210a0b58073a853875321505310
private theorem box30328_11_gram142_checked : box30328_11_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram140_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram142_run (by decide +kernel)

def box30328_11_gram140 : Tree 12 := .split 15 0xa8b753b7a6726072b370823080738753a372b052b2a05310b07332a03170 0 5 (147729214248674) box30328_11_gram141 box30328_11_gram142
private theorem box30328_11_gram140_checked : box30328_11_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram138_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram140_run box30328_11_gram140_left_eq box30328_11_gram140_right_eq box30328_11_gram141_checked box30328_11_gram142_checked

def box30328_11_gram138 : Tree 12 := .split 32 0xb3a031b7b073a37271b0b3a072a032a0a372327072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 7 (101108986783525) box30328_11_gram139 box30328_11_gram140
private theorem box30328_11_gram138_checked : box30328_11_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram132_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram138_run box30328_11_gram138_left_eq box30328_11_gram138_right_eq box30328_11_gram139_checked box30328_11_gram140_checked

def box30328_11_gram132 : Tree 12 := .split 0 0x0 5 7 (-183854079001750) box30328_11_gram133 box30328_11_gram138
private theorem box30328_11_gram132_checked : box30328_11_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram118_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram132_run box30328_11_gram132_left_eq box30328_11_gram132_right_eq box30328_11_gram133_checked box30328_11_gram138_checked

def box30328_11_gram118 : Tree 12 := .split 2 0x80737230 0 5 (136074157382387) box30328_11_gram119 box30328_11_gram132
theorem box30328_11_gram118_checked : box30328_11_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram108_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram118_run box30328_11_gram118_left_eq box30328_11_gram118_right_eq box30328_11_gram119_checked box30328_11_gram132_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
