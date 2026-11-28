module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram211_right.bind (run row30328Orientation.signs 5 0x72a071a5a051a1b5ba75))).map Grid.toRows)
private def box30328_24_gram231_run0 : Option (Grid 12) := box30328_24_gram231_run0Rows.map Grid.ofRows
private theorem box30328_24_gram231_run0_eq : (box30328_24_gram211_right.bind (run row30328Orientation.signs 5 0x72a071a5a051a1b5ba75)) = box30328_24_gram231_run0 := by decide +kernel

private theorem box30328_24_gram231_run : box30328_24_gram211_right.bind (run row30328Orientation.signs 5 0x72a071a5a051a1b5ba75) = box30328_24_gram231_run0 :=
  box30328_24_gram231_run0_eq

private def box30328_24_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram231_run0 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram231_left : Option (Grid 12) := box30328_24_gram231_leftRows.map Grid.ofRows
private theorem box30328_24_gram231_left_eq : splitChild? row30328Orientation.signs box30328_24_gram231_run0 0 0 0 7 (106133392324145) false = box30328_24_gram231_left := by decide +kernel

private def box30328_24_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram231_run0 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram231_right : Option (Grid 12) := box30328_24_gram231_rightRows.map Grid.ofRows
private theorem box30328_24_gram231_right_eq : splitChild? row30328Orientation.signs box30328_24_gram231_run0 0 0 0 7 (106133392324145) true = box30328_24_gram231_right := by decide +kernel

private def box30328_24_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram231_left.bind (run row30328Orientation.signs 6 0xa07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_24_gram232_run0 : Option (Grid 12) := box30328_24_gram232_run0Rows.map Grid.ofRows
private theorem box30328_24_gram232_run0_eq : (box30328_24_gram231_left.bind (run row30328Orientation.signs 6 0xa07272a0a07272a0a07272a0)) = box30328_24_gram232_run0 := by decide +kernel

private theorem box30328_24_gram232_run : box30328_24_gram231_left.bind (run row30328Orientation.signs 6 0xa07272a0a07272a0a07272a0) = box30328_24_gram232_run0 :=
  box30328_24_gram232_run0_eq

private def box30328_24_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram232_run0 0 0 0 5 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram232_left : Option (Grid 12) := box30328_24_gram232_leftRows.map Grid.ofRows
private theorem box30328_24_gram232_left_eq : splitChild? row30328Orientation.signs box30328_24_gram232_run0 0 0 0 5 (128860601135484) false = box30328_24_gram232_left := by decide +kernel

private def box30328_24_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram232_run0 0 0 0 5 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram232_right : Option (Grid 12) := box30328_24_gram232_rightRows.map Grid.ofRows
private theorem box30328_24_gram232_right_eq : splitChild? row30328Orientation.signs box30328_24_gram232_run0 0 0 0 5 (128860601135484) true = box30328_24_gram232_right := by decide +kernel

private def box30328_24_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram232_left.bind (run row30328Orientation.signs 32 0x852080b68276768560528732653286b063b882b6658380738653876265b086a072a063b882b68673a85365a263a2a672a3726372a072607280528732a8b78753a2538253a37282305320321080738753317053b731b7b073b370b073a051b3a07120721072b571a5a372a172a072b052b271b071a05132703120721071a5b0a5a172a05172a0a1207120a0512150))).map Grid.toRows)
private def box30328_24_gram233_run0 : Option (Grid 12) := box30328_24_gram233_run0Rows.map Grid.ofRows
private theorem box30328_24_gram233_run0_eq : (box30328_24_gram232_left.bind (run row30328Orientation.signs 32 0x852080b68276768560528732653286b063b882b6658380738653876265b086a072a063b882b68673a85365a263a2a672a3726372a072607280528732a8b78753a2538253a37282305320321080738753317053b731b7b073b370b073a051b3a07120721072b571a5a372a172a072b052b271b071a05132703120721071a5b0a5a172a05172a0a1207120a0512150)) = box30328_24_gram233_run0 := by decide +kernel

private def box30328_24_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram233_run0.bind (run row30328Orientation.signs 32 0x852080b68276768560528732653286b063b882b6658380738653876265b086a072a063b882b68673a85365a263a2a672a3726372a072607280528732a8b78753a2538253a3728230532032108073))).map Grid.toRows)
private def box30328_24_gram233_run32 : Option (Grid 12) := box30328_24_gram233_run32Rows.map Grid.ofRows
private theorem box30328_24_gram233_run32_eq : (box30328_24_gram233_run0.bind (run row30328Orientation.signs 32 0x852080b68276768560528732653286b063b882b6658380738653876265b086a072a063b882b68673a85365a263a2a672a3726372a072607280528732a8b78753a2538253a3728230532032108073)) = box30328_24_gram233_run32 := by decide +kernel

private def box30328_24_gram233_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram233_run32.bind (run row30328Orientation.signs 7 0x852080b682767685605287326532))).map Grid.toRows)
private def box30328_24_gram233_run64 : Option (Grid 12) := box30328_24_gram233_run64Rows.map Grid.ofRows
private theorem box30328_24_gram233_run64_eq : (box30328_24_gram233_run32.bind (run row30328Orientation.signs 7 0x852080b682767685605287326532)) = box30328_24_gram233_run64 := by decide +kernel

private theorem box30328_24_gram233_run : box30328_24_gram232_left.bind (run row30328Orientation.signs 71 0x852080b68276768560528732653286b063b882b6658380738653876265b086a072a063b882b68673a85365a263a2a672a3726372a072607280528732a8b78753a2538253a37282305320321080738753317053b731b7b073b370b073a051b3a07120721072b571a5a372a172a072b052b271b071a05132703120721071a5b0a5a172a05172a0a1207120a0512150) = box30328_24_gram233_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x852080b68276768560528732653286b063b882b6658380738653876265b086a072a063b882b68673a85365a263a2a672a3726372a072607280528732a8b78753a2538253a37282305320321080738753317053b731b7b073b370b073a051b3a07120721072b571a5a372a172a072b052b271b071a05132703120721071a5b0a5a172a05172a0a1207120a0512150 box30328_24_gram233_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x852080b68276768560528732653286b063b882b6658380738653876265b086a072a063b882b68673a85365a263a2a672a3726372a072607280528732a8b78753a2538253a3728230532032108073 box30328_24_gram233_run32_eq (box30328_24_gram233_run64_eq))

def box30328_24_gram233 : Tree 12 := .close 71 0x852080b68276768560528732653286b063b882b6658380738653876265b086a072a063b882b68673a85365a263a2a672a3726372a072607280528732a8b78753a2538253a37282305320321080738753317053b731b7b073b370b073a051b3a07120721072b571a5a372a172a072b052b271b071a05132703120721071a5b0a5a172a05172a0a1207120a0512150
private theorem box30328_24_gram233_checked : box30328_24_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram232_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram233_run (by decide +kernel)

private def box30328_24_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram232_right.bind (run row30328Orientation.signs 32 0x53103210317031b771b0b073b370b073b3a0a372a072b071a05171b072a0327072b5a0b571a5a172b052b271b071a05171b072a0a0b571a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b27172a071203120a0512150))).map Grid.toRows)
private def box30328_24_gram234_run0 : Option (Grid 12) := box30328_24_gram234_run0Rows.map Grid.ofRows
private theorem box30328_24_gram234_run0_eq : (box30328_24_gram232_right.bind (run row30328Orientation.signs 32 0x53103210317031b771b0b073b370b073b3a0a372a072b071a05171b072a0327072b5a0b571a5a172b052b271b071a05171b072a0a0b571a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b27172a071203120a0512150)) = box30328_24_gram234_run0 := by decide +kernel

private def box30328_24_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram234_run0.bind (run row30328Orientation.signs 13 0x53103210317031b771b0b073b370b073b3a0a372a072b071a051))).map Grid.toRows)
private def box30328_24_gram234_run32 : Option (Grid 12) := box30328_24_gram234_run32Rows.map Grid.ofRows
private theorem box30328_24_gram234_run32_eq : (box30328_24_gram234_run0.bind (run row30328Orientation.signs 13 0x53103210317031b771b0b073b370b073b3a0a372a072b071a051)) = box30328_24_gram234_run32 := by decide +kernel

private theorem box30328_24_gram234_run : box30328_24_gram232_right.bind (run row30328Orientation.signs 45 0x53103210317031b771b0b073b370b073b3a0a372a072b071a05171b072a0327072b5a0b571a5a172b052b271b071a05171b072a0a0b571a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b27172a071203120a0512150) = box30328_24_gram234_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x53103210317031b771b0b073b370b073b3a0a372a072b071a05171b072a0327072b5a0b571a5a172b052b271b071a05171b072a0a0b571a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b27172a071203120a0512150 box30328_24_gram234_run0_eq (box30328_24_gram234_run32_eq)

private def box30328_24_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram234_run32 0 0 5 7 (-177449993514018) false).map Grid.toRows)
private def box30328_24_gram234_left : Option (Grid 12) := box30328_24_gram234_leftRows.map Grid.ofRows
private theorem box30328_24_gram234_left_eq : splitChild? row30328Orientation.signs box30328_24_gram234_run32 0 0 5 7 (-177449993514018) false = box30328_24_gram234_left := by decide +kernel

private def box30328_24_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram234_run32 0 0 5 7 (-177449993514018) true).map Grid.toRows)
private def box30328_24_gram234_right : Option (Grid 12) := box30328_24_gram234_rightRows.map Grid.ofRows
private theorem box30328_24_gram234_right_eq : splitChild? row30328Orientation.signs box30328_24_gram234_run32 0 0 5 7 (-177449993514018) true = box30328_24_gram234_right := by decide +kernel

private def box30328_24_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram234_left.bind (run row30328Orientation.signs 32 0x768087608730763063b860b880b680738762605286b086a082b6658386738073a85382536572a37263726072876286a072a0321063b882b686738073a8538753a2538253a672a37263726072317053b7a8b572b5a0b571a5ba7582738753))).map Grid.toRows)
private def box30328_24_gram235_run0 : Option (Grid 12) := box30328_24_gram235_run0Rows.map Grid.ofRows
private theorem box30328_24_gram235_run0_eq : (box30328_24_gram234_left.bind (run row30328Orientation.signs 32 0x768087608730763063b860b880b680738762605286b086a082b6658386738073a85382536572a37263726072876286a072a0321063b882b686738073a8538753a2538253a672a37263726072317053b7a8b572b5a0b571a5ba7582738753)) = box30328_24_gram235_run0 := by decide +kernel

private def box30328_24_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram235_run0.bind (run row30328Orientation.signs 15 0x768087608730763063b860b880b680738762605286b086a082b665838673))).map Grid.toRows)
private def box30328_24_gram235_run32 : Option (Grid 12) := box30328_24_gram235_run32Rows.map Grid.ofRows
private theorem box30328_24_gram235_run32_eq : (box30328_24_gram235_run0.bind (run row30328Orientation.signs 15 0x768087608730763063b860b880b680738762605286b086a082b665838673)) = box30328_24_gram235_run32 := by decide +kernel

private theorem box30328_24_gram235_run : box30328_24_gram234_left.bind (run row30328Orientation.signs 47 0x768087608730763063b860b880b680738762605286b086a082b6658386738073a85382536572a37263726072876286a072a0321063b882b686738073a8538753a2538253a672a37263726072317053b7a8b572b5a0b571a5ba7582738753) = box30328_24_gram235_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x768087608730763063b860b880b680738762605286b086a082b6658386738073a85382536572a37263726072876286a072a0321063b882b686738073a8538753a2538253a672a37263726072317053b7a8b572b5a0b571a5ba7582738753 box30328_24_gram235_run0_eq (box30328_24_gram235_run32_eq)

def box30328_24_gram235 : Tree 12 := .close 47 0x768087608730763063b860b880b680738762605286b086a082b6658386738073a85382536572a37263726072876286a072a0321063b882b686738073a8538753a2538253a672a37263726072317053b7a8b572b5a0b571a5ba7582738753
private theorem box30328_24_gram235_checked : box30328_24_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram234_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram235_run (by decide +kernel)

private def box30328_24_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram234_right.bind (run row30328Orientation.signs 29 0x80738762805272a082b68653a253825365b065a0321086ba63b886738273a8538753a3726372a0726072b0713170721053b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_24_gram236_run0 : Option (Grid 12) := box30328_24_gram236_run0Rows.map Grid.ofRows
private theorem box30328_24_gram236_run0_eq : (box30328_24_gram234_right.bind (run row30328Orientation.signs 29 0x80738762805272a082b68653a253825365b065a0321086ba63b886738273a8538753a3726372a0726072b0713170721053b7a8b572b571a5ba75)) = box30328_24_gram236_run0 := by decide +kernel

private theorem box30328_24_gram236_run : box30328_24_gram234_right.bind (run row30328Orientation.signs 29 0x80738762805272a082b68653a253825365b065a0321086ba63b886738273a8538753a3726372a0726072b0713170721053b7a8b572b571a5ba75) = box30328_24_gram236_run0 :=
  box30328_24_gram236_run0_eq

def box30328_24_gram236 : Tree 12 := .close 29 0x80738762805272a082b68653a253825365b065a0321086ba63b886738273a8538753a3726372a0726072b0713170721053b7a8b572b571a5ba75
private theorem box30328_24_gram236_checked : box30328_24_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram234_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram236_run (by decide +kernel)

def box30328_24_gram234 : Tree 12 := .split 45 0x53103210317031b771b0b073b370b073b3a0a372a072b071a05171b072a0327072b5a0b571a5a172b052b271b071a05171b072a0a0b571a5a172b052b271a05171b072a0a0b571a5b0a5a172b052b27172a071203120a0512150 5 7 (-177449993514018) box30328_24_gram235 box30328_24_gram236
private theorem box30328_24_gram234_checked : box30328_24_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram232_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram234_run box30328_24_gram234_left_eq box30328_24_gram234_right_eq box30328_24_gram235_checked box30328_24_gram236_checked

def box30328_24_gram232 : Tree 12 := .split 6 0xa07272a0a07272a0a07272a0 0 5 (128860601135484) box30328_24_gram233 box30328_24_gram234
private theorem box30328_24_gram232_checked : box30328_24_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram231_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram232_run box30328_24_gram232_left_eq box30328_24_gram232_right_eq box30328_24_gram233_checked box30328_24_gram234_checked

private def box30328_24_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram231_right.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0b3a7a372a07272a06372a07232707230))).map Grid.toRows)
private def box30328_24_gram237_run0 : Option (Grid 12) := box30328_24_gram237_run0Rows.map Grid.ofRows
private theorem box30328_24_gram237_run0_eq : (box30328_24_gram231_right.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0b3a7a372a07272a06372a07232707230)) = box30328_24_gram237_run0 := by decide +kernel

private theorem box30328_24_gram237_run : box30328_24_gram231_right.bind (run row30328Orientation.signs 12 0xa07272a0a07272a0b3a7a372a07272a06372a07232707230) = box30328_24_gram237_run0 :=
  box30328_24_gram237_run0_eq

private def box30328_24_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram237_run0 0 0 0 5 (128860601135484) false).map Grid.toRows)
private def box30328_24_gram237_left : Option (Grid 12) := box30328_24_gram237_leftRows.map Grid.ofRows
private theorem box30328_24_gram237_left_eq : splitChild? row30328Orientation.signs box30328_24_gram237_run0 0 0 0 5 (128860601135484) false = box30328_24_gram237_left := by decide +kernel

private def box30328_24_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram237_run0 0 0 0 5 (128860601135484) true).map Grid.toRows)
private def box30328_24_gram237_right : Option (Grid 12) := box30328_24_gram237_rightRows.map Grid.ofRows
private theorem box30328_24_gram237_right_eq : splitChild? row30328Orientation.signs box30328_24_gram237_run0 0 0 0 5 (128860601135484) true = box30328_24_gram237_right := by decide +kernel

private def box30328_24_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram237_left.bind (run row30328Orientation.signs 32 0xb3706370b25053b7b073b370b073a051b3a0b073a372a172a0726072b052b271a051b3a072a0327071a5b073a372a172a072a05172a0a12071203120b052a0512150))).map Grid.toRows)
private def box30328_24_gram238_run0 : Option (Grid 12) := box30328_24_gram238_run0Rows.map Grid.ofRows
private theorem box30328_24_gram238_run0_eq : (box30328_24_gram237_left.bind (run row30328Orientation.signs 32 0xb3706370b25053b7b073b370b073a051b3a0b073a372a172a0726072b052b271a051b3a072a0327071a5b073a372a172a072a05172a0a12071203120b052a0512150)) = box30328_24_gram238_run0 := by decide +kernel

private def box30328_24_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram238_run0.bind (run row30328Orientation.signs 1 0xb370))).map Grid.toRows)
private def box30328_24_gram238_run32 : Option (Grid 12) := box30328_24_gram238_run32Rows.map Grid.ofRows
private theorem box30328_24_gram238_run32_eq : (box30328_24_gram238_run0.bind (run row30328Orientation.signs 1 0xb370)) = box30328_24_gram238_run32 := by decide +kernel

private theorem box30328_24_gram238_run : box30328_24_gram237_left.bind (run row30328Orientation.signs 33 0xb3706370b25053b7b073b370b073a051b3a0b073a372a172a0726072b052b271a051b3a072a0327071a5b073a372a172a072a05172a0a12071203120b052a0512150) = box30328_24_gram238_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xb3706370b25053b7b073b370b073a051b3a0b073a372a172a0726072b052b271a051b3a072a0327071a5b073a372a172a072a05172a0a12071203120b052a0512150 box30328_24_gram238_run0_eq (box30328_24_gram238_run32_eq)

private def box30328_24_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram238_run32 0 0 5 7 (-177449993514018) false).map Grid.toRows)
private def box30328_24_gram238_left : Option (Grid 12) := box30328_24_gram238_leftRows.map Grid.ofRows
private theorem box30328_24_gram238_left_eq : splitChild? row30328Orientation.signs box30328_24_gram238_run32 0 0 5 7 (-177449993514018) false = box30328_24_gram238_left := by decide +kernel

private def box30328_24_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram238_run32 0 0 5 7 (-177449993514018) true).map Grid.toRows)
private def box30328_24_gram238_right : Option (Grid 12) := box30328_24_gram238_rightRows.map Grid.ofRows
private theorem box30328_24_gram238_right_eq : splitChild? row30328Orientation.signs box30328_24_gram238_run32 0 0 5 7 (-177449993514018) true = box30328_24_gram238_right := by decide +kernel

private def box30328_24_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram238_left.bind (run row30328Orientation.signs 32 0x53b7b387538686758765658353826370873076206520321082763176607386538052637087306520612063b882b660738653805265326370321063b882b66073865382533172321063b88053317286a0637032108073a8538753a672a37261723172a07260728230321053b731b7a8b572b571a5ba7580738753))).map Grid.toRows)
private def box30328_24_gram239_run0 : Option (Grid 12) := box30328_24_gram239_run0Rows.map Grid.ofRows
private theorem box30328_24_gram239_run0_eq : (box30328_24_gram238_left.bind (run row30328Orientation.signs 32 0x53b7b387538686758765658353826370873076206520321082763176607386538052637087306520612063b882b660738653805265326370321063b882b66073865382533172321063b88053317286a0637032108073a8538753a672a37261723172a07260728230321053b731b7a8b572b571a5ba7580738753)) = box30328_24_gram239_run0 := by decide +kernel

private def box30328_24_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram239_run0.bind (run row30328Orientation.signs 29 0x53b7b387538686758765658353826370873076206520321082763176607386538052637087306520612063b882b6607386538052653263703210))).map Grid.toRows)
private def box30328_24_gram239_run32 : Option (Grid 12) := box30328_24_gram239_run32Rows.map Grid.ofRows
private theorem box30328_24_gram239_run32_eq : (box30328_24_gram239_run0.bind (run row30328Orientation.signs 29 0x53b7b387538686758765658353826370873076206520321082763176607386538052637087306520612063b882b6607386538052653263703210)) = box30328_24_gram239_run32 := by decide +kernel

private theorem box30328_24_gram239_run : box30328_24_gram238_left.bind (run row30328Orientation.signs 61 0x53b7b387538686758765658353826370873076206520321082763176607386538052637087306520612063b882b660738653805265326370321063b882b66073865382533172321063b88053317286a0637032108073a8538753a672a37261723172a07260728230321053b731b7a8b572b571a5ba7580738753) = box30328_24_gram239_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x53b7b387538686758765658353826370873076206520321082763176607386538052637087306520612063b882b660738653805265326370321063b882b66073865382533172321063b88053317286a0637032108073a8538753a672a37261723172a07260728230321053b731b7a8b572b571a5ba7580738753 box30328_24_gram239_run0_eq (box30328_24_gram239_run32_eq)

def box30328_24_gram239 : Tree 12 := .close 61 0x53b7b387538686758765658353826370873076206520321082763176607386538052637087306520612063b882b660738653805265326370321063b882b66073865382533172321063b88053317286a0637032108073a8538753a672a37261723172a07260728230321053b731b7a8b572b571a5ba7580738753
private theorem box30328_24_gram239_checked : box30328_24_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram238_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram239_run (by decide +kernel)

private def box30328_24_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram238_right.bind (run row30328Orientation.signs 32 0x8653538285626352653263b882b665838253637286a05310321063b8867382738073a8538753a672a07260723170531072103210a3b753b731b7a8b571a5ba75))).map Grid.toRows)
private def box30328_24_gram240_run0 : Option (Grid 12) := box30328_24_gram240_run0Rows.map Grid.ofRows
private theorem box30328_24_gram240_run0_eq : (box30328_24_gram238_right.bind (run row30328Orientation.signs 32 0x8653538285626352653263b882b665838253637286a05310321063b8867382738073a8538753a672a07260723170531072103210a3b753b731b7a8b571a5ba75)) = box30328_24_gram240_run0 := by decide +kernel

private theorem box30328_24_gram240_run : box30328_24_gram238_right.bind (run row30328Orientation.signs 32 0x8653538285626352653263b882b665838253637286a05310321063b8867382738073a8538753a672a07260723170531072103210a3b753b731b7a8b571a5ba75) = box30328_24_gram240_run0 :=
  box30328_24_gram240_run0_eq

def box30328_24_gram240 : Tree 12 := .close 32 0x8653538285626352653263b882b665838253637286a05310321063b8867382738073a8538753a672a07260723170531072103210a3b753b731b7a8b571a5ba75
private theorem box30328_24_gram240_checked : box30328_24_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram238_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram240_run (by decide +kernel)

def box30328_24_gram238 : Tree 12 := .split 33 0xb3706370b25053b7b073b370b073a051b3a0b073a372a172a0726072b052b271a051b3a072a0327071a5b073a372a172a072a05172a0a12071203120b052a0512150 5 7 (-177449993514018) box30328_24_gram239 box30328_24_gram240
private theorem box30328_24_gram238_checked : box30328_24_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram237_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram238_run box30328_24_gram238_left_eq box30328_24_gram238_right_eq box30328_24_gram239_checked box30328_24_gram240_checked

private def box30328_24_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram237_right.bind (run row30328Orientation.signs 32 0xb370b073b052a051a1b0b3a0b2a0b073a372a072b052a051b3a0b2a072a032a0b073a372a172a072b052a051b3a0b2a072a071a5a172b052a051b2a0a12071203120b0a5a372a072327072502150))).map Grid.toRows)
private def box30328_24_gram241_run0 : Option (Grid 12) := box30328_24_gram241_run0Rows.map Grid.ofRows
private theorem box30328_24_gram241_run0_eq : (box30328_24_gram237_right.bind (run row30328Orientation.signs 32 0xb370b073b052a051a1b0b3a0b2a0b073a372a072b052a051b3a0b2a072a032a0b073a372a172a072b052a051b3a0b2a072a071a5a172b052a051b2a0a12071203120b0a5a372a072327072502150)) = box30328_24_gram241_run0 := by decide +kernel

private def box30328_24_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram241_run0.bind (run row30328Orientation.signs 7 0xb370b073b052a051a1b0b3a0b2a0))).map Grid.toRows)
private def box30328_24_gram241_run32 : Option (Grid 12) := box30328_24_gram241_run32Rows.map Grid.ofRows
private theorem box30328_24_gram241_run32_eq : (box30328_24_gram241_run0.bind (run row30328Orientation.signs 7 0xb370b073b052a051a1b0b3a0b2a0)) = box30328_24_gram241_run32 := by decide +kernel

private theorem box30328_24_gram241_run : box30328_24_gram237_right.bind (run row30328Orientation.signs 39 0xb370b073b052a051a1b0b3a0b2a0b073a372a072b052a051b3a0b2a072a032a0b073a372a172a072b052a051b3a0b2a072a071a5a172b052a051b2a0a12071203120b0a5a372a072327072502150) = box30328_24_gram241_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0xb370b073b052a051a1b0b3a0b2a0b073a372a072b052a051b3a0b2a072a032a0b073a372a172a072b052a051b3a0b2a072a071a5a172b052a051b2a0a12071203120b0a5a372a072327072502150 box30328_24_gram241_run0_eq (box30328_24_gram241_run32_eq)

private def box30328_24_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram241_run32 0 0 5 7 (-177449993514018) false).map Grid.toRows)
private def box30328_24_gram241_left : Option (Grid 12) := box30328_24_gram241_leftRows.map Grid.ofRows
private theorem box30328_24_gram241_left_eq : splitChild? row30328Orientation.signs box30328_24_gram241_run32 0 0 5 7 (-177449993514018) false = box30328_24_gram241_left := by decide +kernel

private def box30328_24_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram241_run32 0 0 5 7 (-177449993514018) true).map Grid.toRows)
private def box30328_24_gram241_right : Option (Grid 12) := box30328_24_gram241_rightRows.map Grid.ofRows
private theorem box30328_24_gram241_right_eq : splitChild? row30328Orientation.signs box30328_24_gram241_run32 0 0 5 7 (-177449993514018) true = box30328_24_gram241_right := by decide +kernel

private def box30328_24_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram241_left.bind (run row30328Orientation.signs 31 0x7063605263b86583865363726532321063b886a0317053b78073a8538753a3723172605232a0b37053b7a8b5a0b571a5b0a5ba75a6726572a37272507150))).map Grid.toRows)
private def box30328_24_gram242_run0 : Option (Grid 12) := box30328_24_gram242_run0Rows.map Grid.ofRows
private theorem box30328_24_gram242_run0_eq : (box30328_24_gram241_left.bind (run row30328Orientation.signs 31 0x7063605263b86583865363726532321063b886a0317053b78073a8538753a3723172605232a0b37053b7a8b5a0b571a5b0a5ba75a6726572a37272507150)) = box30328_24_gram242_run0 := by decide +kernel

private theorem box30328_24_gram242_run : box30328_24_gram241_left.bind (run row30328Orientation.signs 31 0x7063605263b86583865363726532321063b886a0317053b78073a8538753a3723172605232a0b37053b7a8b5a0b571a5b0a5ba75a6726572a37272507150) = box30328_24_gram242_run0 :=
  box30328_24_gram242_run0_eq

def box30328_24_gram242 : Tree 12 := .close 31 0x7063605263b86583865363726532321063b886a0317053b78073a8538753a3723172605232a0b37053b7a8b5a0b571a5b0a5ba75a6726572a37272507150
private theorem box30328_24_gram242_checked : box30328_24_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram241_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram242_run (by decide +kernel)

private def box30328_24_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram241_right.bind (run row30328Orientation.signs 32 0x76536382538286728732653263b88276865382536372873265325310321063b882b686a0317082308073a8538753a6723172607272a032a0a3b753b7a8b5a0b571a5ba75))).map Grid.toRows)
private def box30328_24_gram243_run0 : Option (Grid 12) := box30328_24_gram243_run0Rows.map Grid.ofRows
private theorem box30328_24_gram243_run0_eq : (box30328_24_gram241_right.bind (run row30328Orientation.signs 32 0x76536382538286728732653263b88276865382536372873265325310321063b882b686a0317082308073a8538753a6723172607272a032a0a3b753b7a8b5a0b571a5ba75)) = box30328_24_gram243_run0 := by decide +kernel

private def box30328_24_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram243_run0.bind (run row30328Orientation.signs 2 0x76536382))).map Grid.toRows)
private def box30328_24_gram243_run32 : Option (Grid 12) := box30328_24_gram243_run32Rows.map Grid.ofRows
private theorem box30328_24_gram243_run32_eq : (box30328_24_gram243_run0.bind (run row30328Orientation.signs 2 0x76536382)) = box30328_24_gram243_run32 := by decide +kernel

private theorem box30328_24_gram243_run : box30328_24_gram241_right.bind (run row30328Orientation.signs 34 0x76536382538286728732653263b88276865382536372873265325310321063b882b686a0317082308073a8538753a6723172607272a032a0a3b753b7a8b5a0b571a5ba75) = box30328_24_gram243_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x76536382538286728732653263b88276865382536372873265325310321063b882b686a0317082308073a8538753a6723172607272a032a0a3b753b7a8b5a0b571a5ba75 box30328_24_gram243_run0_eq (box30328_24_gram243_run32_eq)

def box30328_24_gram243 : Tree 12 := .close 34 0x76536382538286728732653263b88276865382536372873265325310321063b882b686a0317082308073a8538753a6723172607272a032a0a3b753b7a8b5a0b571a5ba75
private theorem box30328_24_gram243_checked : box30328_24_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram241_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram243_run (by decide +kernel)

def box30328_24_gram241 : Tree 12 := .split 39 0xb370b073b052a051a1b0b3a0b2a0b073a372a072b052a051b3a0b2a072a032a0b073a372a172a072b052a051b3a0b2a072a071a5a172b052a051b2a0a12071203120b0a5a372a072327072502150 5 7 (-177449993514018) box30328_24_gram242 box30328_24_gram243
private theorem box30328_24_gram241_checked : box30328_24_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram237_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram241_run box30328_24_gram241_left_eq box30328_24_gram241_right_eq box30328_24_gram242_checked box30328_24_gram243_checked

def box30328_24_gram237 : Tree 12 := .split 12 0xa07272a0a07272a0b3a7a372a07272a06372a07232707230 0 5 (128860601135484) box30328_24_gram238 box30328_24_gram241
private theorem box30328_24_gram237_checked : box30328_24_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram231_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram237_run box30328_24_gram237_left_eq box30328_24_gram237_right_eq box30328_24_gram238_checked box30328_24_gram241_checked

def box30328_24_gram231 : Tree 12 := .split 5 0x72a071a5a051a1b5ba75 0 7 (106133392324145) box30328_24_gram232 box30328_24_gram237
theorem box30328_24_gram231_checked : box30328_24_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram211_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram231_run box30328_24_gram231_left_eq box30328_24_gram231_right_eq box30328_24_gram232_checked box30328_24_gram237_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
