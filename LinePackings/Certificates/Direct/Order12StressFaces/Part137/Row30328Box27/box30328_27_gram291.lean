module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram273_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_27_gram291_run0 : Option (Grid 12) := box30328_27_gram291_run0Rows.map Grid.ofRows
private theorem box30328_27_gram291_run0_eq : (box30328_27_gram273_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_27_gram291_run0 := by decide +kernel

private theorem box30328_27_gram291_run : box30328_27_gram273_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_27_gram291_run0 :=
  box30328_27_gram291_run0_eq

private def box30328_27_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram291_run0 0 0 0 5 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram291_left : Option (Grid 12) := box30328_27_gram291_leftRows.map Grid.ofRows
private theorem box30328_27_gram291_left_eq : splitChild? row30328Orientation.signs box30328_27_gram291_run0 0 0 0 5 (129890654105473) false = box30328_27_gram291_left := by decide +kernel

private def box30328_27_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram291_run0 0 0 0 5 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram291_right : Option (Grid 12) := box30328_27_gram291_rightRows.map Grid.ofRows
private theorem box30328_27_gram291_right_eq : splitChild? row30328Orientation.signs box30328_27_gram291_run0 0 0 0 5 (129890654105473) true = box30328_27_gram291_right := by decide +kernel

private def box30328_27_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram291_left.bind (run row30328Orientation.signs 3 0x72a0a0512150))).map Grid.toRows)
private def box30328_27_gram292_run0 : Option (Grid 12) := box30328_27_gram292_run0Rows.map Grid.ofRows
private theorem box30328_27_gram292_run0_eq : (box30328_27_gram291_left.bind (run row30328Orientation.signs 3 0x72a0a0512150)) = box30328_27_gram292_run0 := by decide +kernel

private theorem box30328_27_gram292_run : box30328_27_gram291_left.bind (run row30328Orientation.signs 3 0x72a0a0512150) = box30328_27_gram292_run0 :=
  box30328_27_gram292_run0_eq

private def box30328_27_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram292_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram292_left : Option (Grid 12) := box30328_27_gram292_leftRows.map Grid.ofRows
private theorem box30328_27_gram292_left_eq : splitChild? row30328Orientation.signs box30328_27_gram292_run0 0 0 0 7 (107299416468302) false = box30328_27_gram292_left := by decide +kernel

private def box30328_27_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram292_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram292_right : Option (Grid 12) := box30328_27_gram292_rightRows.map Grid.ofRows
private theorem box30328_27_gram292_right_eq : splitChild? row30328Orientation.signs box30328_27_gram292_run0 0 0 0 7 (107299416468302) true = box30328_27_gram292_right := by decide +kernel

private def box30328_27_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram292_left.bind (run row30328Orientation.signs 24 0xb3a0b073a372b3a0a072b052b271a0513270721071a5a372a172721071a5b0a5a1723120721071a5a172327071207210))).map Grid.toRows)
private def box30328_27_gram293_run0 : Option (Grid 12) := box30328_27_gram293_run0Rows.map Grid.ofRows
private theorem box30328_27_gram293_run0_eq : (box30328_27_gram292_left.bind (run row30328Orientation.signs 24 0xb3a0b073a372b3a0a072b052b271a0513270721071a5a372a172721071a5b0a5a1723120721071a5a172327071207210)) = box30328_27_gram293_run0 := by decide +kernel

private theorem box30328_27_gram293_run : box30328_27_gram292_left.bind (run row30328Orientation.signs 24 0xb3a0b073a372b3a0a072b052b271a0513270721071a5a372a172721071a5b0a5a1723120721071a5a172327071207210) = box30328_27_gram293_run0 :=
  box30328_27_gram293_run0_eq

private def box30328_27_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram293_run0 0 0 5 7 (-178595161897176) false).map Grid.toRows)
private def box30328_27_gram293_left : Option (Grid 12) := box30328_27_gram293_leftRows.map Grid.ofRows
private theorem box30328_27_gram293_left_eq : splitChild? row30328Orientation.signs box30328_27_gram293_run0 0 0 5 7 (-178595161897176) false = box30328_27_gram293_left := by decide +kernel

private def box30328_27_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram293_run0 0 0 5 7 (-178595161897176) true).map Grid.toRows)
private def box30328_27_gram293_right : Option (Grid 12) := box30328_27_gram293_rightRows.map Grid.ofRows
private theorem box30328_27_gram293_right_eq : splitChild? row30328Orientation.signs box30328_27_gram293_run0 0 0 5 7 (-178595161897176) true = box30328_27_gram293_right := by decide +kernel

private def box30328_27_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram293_left.bind (run row30328Orientation.signs 32 0x8076768560858765708380738672876280526052873276328532653263b8658772868276873286b086a082b686738073876286a063b882b68673a85387538253a372637282305320321080738753317053b731b7b073b3a0a672a372a072607271207210a8b572b571a5ba75))).map Grid.toRows)
private def box30328_27_gram294_run0 : Option (Grid 12) := box30328_27_gram294_run0Rows.map Grid.ofRows
private theorem box30328_27_gram294_run0_eq : (box30328_27_gram293_left.bind (run row30328Orientation.signs 32 0x8076768560858765708380738672876280526052873276328532653263b8658772868276873286b086a082b686738073876286a063b882b68673a85387538253a372637282305320321080738753317053b731b7b073b3a0a672a372a072607271207210a8b572b571a5ba75)) = box30328_27_gram294_run0 := by decide +kernel

private def box30328_27_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram294_run0.bind (run row30328Orientation.signs 22 0x8076768560858765708380738672876280526052873276328532653263b8658772868276873286b086a082b6))).map Grid.toRows)
private def box30328_27_gram294_run32 : Option (Grid 12) := box30328_27_gram294_run32Rows.map Grid.ofRows
private theorem box30328_27_gram294_run32_eq : (box30328_27_gram294_run0.bind (run row30328Orientation.signs 22 0x8076768560858765708380738672876280526052873276328532653263b8658772868276873286b086a082b6)) = box30328_27_gram294_run32 := by decide +kernel

private theorem box30328_27_gram294_run : box30328_27_gram293_left.bind (run row30328Orientation.signs 54 0x8076768560858765708380738672876280526052873276328532653263b8658772868276873286b086a082b686738073876286a063b882b68673a85387538253a372637282305320321080738753317053b731b7b073b3a0a672a372a072607271207210a8b572b571a5ba75) = box30328_27_gram294_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x8076768560858765708380738672876280526052873276328532653263b8658772868276873286b086a082b686738073876286a063b882b68673a85387538253a372637282305320321080738753317053b731b7b073b3a0a672a372a072607271207210a8b572b571a5ba75 box30328_27_gram294_run0_eq (box30328_27_gram294_run32_eq)

def box30328_27_gram294 : Tree 12 := .close 54 0x8076768560858765708380738672876280526052873276328532653263b8658772868276873286b086a082b686738073876286a063b882b68673a85387538253a372637282305320321080738753317053b731b7b073b3a0a672a372a072607271207210a8b572b571a5ba75
private theorem box30328_27_gram294_checked : box30328_27_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram293_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram294_run (by decide +kernel)

private def box30328_27_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram293_right.bind (run row30328Orientation.signs 29 0x82767683827386728762873263b882b6867387538253637282305320321053b780738753b3a0a37031707120721053b731b7a0b772b571a5ba75))).map Grid.toRows)
private def box30328_27_gram295_run0 : Option (Grid 12) := box30328_27_gram295_run0Rows.map Grid.ofRows
private theorem box30328_27_gram295_run0_eq : (box30328_27_gram293_right.bind (run row30328Orientation.signs 29 0x82767683827386728762873263b882b6867387538253637282305320321053b780738753b3a0a37031707120721053b731b7a0b772b571a5ba75)) = box30328_27_gram295_run0 := by decide +kernel

private theorem box30328_27_gram295_run : box30328_27_gram293_right.bind (run row30328Orientation.signs 29 0x82767683827386728762873263b882b6867387538253637282305320321053b780738753b3a0a37031707120721053b731b7a0b772b571a5ba75) = box30328_27_gram295_run0 :=
  box30328_27_gram295_run0_eq

def box30328_27_gram295 : Tree 12 := .close 29 0x82767683827386728762873263b882b6867387538253637282305320321053b780738753b3a0a37031707120721053b731b7a0b772b571a5ba75
private theorem box30328_27_gram295_checked : box30328_27_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram293_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram295_run (by decide +kernel)

def box30328_27_gram293 : Tree 12 := .split 24 0xb3a0b073a372b3a0a072b052b271a0513270721071a5a372a172721071a5b0a5a1723120721071a5a172327071207210 5 7 (-178595161897176) box30328_27_gram294 box30328_27_gram295
private theorem box30328_27_gram293_checked : box30328_27_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram292_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram293_run box30328_27_gram293_left_eq box30328_27_gram293_right_eq box30328_27_gram294_checked box30328_27_gram295_checked

private def box30328_27_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram292_right.bind (run row30328Orientation.signs 32 0xb250b073b370b073b3a0b052b210b073a372a051b3a072a032a0a372a172a072b052b27172a032a071a5b073a051a12071203120b3a7a3726372a072327072507230))).map Grid.toRows)
private def box30328_27_gram296_run0 : Option (Grid 12) := box30328_27_gram296_run0Rows.map Grid.ofRows
private theorem box30328_27_gram296_run0_eq : (box30328_27_gram292_right.bind (run row30328Orientation.signs 32 0xb250b073b370b073b3a0b052b210b073a372a051b3a072a032a0a372a172a072b052b27172a032a071a5b073a051a12071203120b3a7a3726372a072327072507230)) = box30328_27_gram296_run0 := by decide +kernel

private def box30328_27_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram296_run0.bind (run row30328Orientation.signs 1 0xb250))).map Grid.toRows)
private def box30328_27_gram296_run32 : Option (Grid 12) := box30328_27_gram296_run32Rows.map Grid.ofRows
private theorem box30328_27_gram296_run32_eq : (box30328_27_gram296_run0.bind (run row30328Orientation.signs 1 0xb250)) = box30328_27_gram296_run32 := by decide +kernel

private theorem box30328_27_gram296_run : box30328_27_gram292_right.bind (run row30328Orientation.signs 33 0xb250b073b370b073b3a0b052b210b073a372a051b3a072a032a0a372a172a072b052b27172a032a071a5b073a051a12071203120b3a7a3726372a072327072507230) = box30328_27_gram296_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xb250b073b370b073b3a0b052b210b073a372a051b3a072a032a0a372a172a072b052b27172a032a071a5b073a051a12071203120b3a7a3726372a072327072507230 box30328_27_gram296_run0_eq (box30328_27_gram296_run32_eq)

private def box30328_27_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram296_run32 0 0 5 7 (-178595161897176) false).map Grid.toRows)
private def box30328_27_gram296_left : Option (Grid 12) := box30328_27_gram296_leftRows.map Grid.ofRows
private theorem box30328_27_gram296_left_eq : splitChild? row30328Orientation.signs box30328_27_gram296_run32 0 0 5 7 (-178595161897176) false = box30328_27_gram296_left := by decide +kernel

private def box30328_27_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram296_run32 0 0 5 7 (-178595161897176) true).map Grid.toRows)
private def box30328_27_gram296_right : Option (Grid 12) := box30328_27_gram296_rightRows.map Grid.ofRows
private theorem box30328_27_gram296_right_eq : splitChild? row30328Orientation.signs box30328_27_gram296_run32 0 0 5 7 (-178595161897176) true = box30328_27_gram296_right := by decide +kernel

private def box30328_27_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram296_left.bind (run row30328Orientation.signs 32 0x5320321053b7b38732878276317672b57685638586758765b26587306520612080736073805263b882b6876586536370652063b8607386728732873063b882b68653805263b882b6825386a032a0637082308073a8538753a6726572a3726172a0726072321053b731b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_27_gram297_run0 : Option (Grid 12) := box30328_27_gram297_run0Rows.map Grid.ofRows
private theorem box30328_27_gram297_run0_eq : (box30328_27_gram296_left.bind (run row30328Orientation.signs 32 0x5320321053b7b38732878276317672b57685638586758765b26587306520612080736073805263b882b6876586536370652063b8607386728732873063b882b68653805263b882b6825386a032a0637082308073a8538753a6726572a3726172a0726072321053b731b7a8b572b571a5ba75)) = box30328_27_gram297_run0 := by decide +kernel

private def box30328_27_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram297_run0.bind (run row30328Orientation.signs 25 0x5320321053b7b38732878276317672b57685638586758765b26587306520612080736073805263b882b68765865363706520))).map Grid.toRows)
private def box30328_27_gram297_run32 : Option (Grid 12) := box30328_27_gram297_run32Rows.map Grid.ofRows
private theorem box30328_27_gram297_run32_eq : (box30328_27_gram297_run0.bind (run row30328Orientation.signs 25 0x5320321053b7b38732878276317672b57685638586758765b26587306520612080736073805263b882b68765865363706520)) = box30328_27_gram297_run32 := by decide +kernel

private theorem box30328_27_gram297_run : box30328_27_gram296_left.bind (run row30328Orientation.signs 57 0x5320321053b7b38732878276317672b57685638586758765b26587306520612080736073805263b882b6876586536370652063b8607386728732873063b882b68653805263b882b6825386a032a0637082308073a8538753a6726572a3726172a0726072321053b731b7a8b572b571a5ba75) = box30328_27_gram297_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x5320321053b7b38732878276317672b57685638586758765b26587306520612080736073805263b882b6876586536370652063b8607386728732873063b882b68653805263b882b6825386a032a0637082308073a8538753a6726572a3726172a0726072321053b731b7a8b572b571a5ba75 box30328_27_gram297_run0_eq (box30328_27_gram297_run32_eq)

def box30328_27_gram297 : Tree 12 := .close 57 0x5320321053b7b38732878276317672b57685638586758765b26587306520612080736073805263b882b6876586536370652063b8607386728732873063b882b68653805263b882b6825386a032a0637082308073a8538753a6726572a3726172a0726072321053b731b7a8b572b571a5ba75
private theorem box30328_27_gram297_checked : box30328_27_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram296_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram297_run (by decide +kernel)

private def box30328_27_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram296_right.bind (run row30328Orientation.signs 32 0x875287327286827676b587656583865382536372873265325320321063b882b6825386a0317082308073a8538753a6723172a0726072531072103210a3b753b731b7a8b571a5ba75))).map Grid.toRows)
private def box30328_27_gram298_run0 : Option (Grid 12) := box30328_27_gram298_run0Rows.map Grid.ofRows
private theorem box30328_27_gram298_run0_eq : (box30328_27_gram296_right.bind (run row30328Orientation.signs 32 0x875287327286827676b587656583865382536372873265325320321063b882b6825386a0317082308073a8538753a6723172a0726072531072103210a3b753b731b7a8b571a5ba75)) = box30328_27_gram298_run0 := by decide +kernel

private def box30328_27_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram298_run0.bind (run row30328Orientation.signs 4 0x8752873272868276))).map Grid.toRows)
private def box30328_27_gram298_run32 : Option (Grid 12) := box30328_27_gram298_run32Rows.map Grid.ofRows
private theorem box30328_27_gram298_run32_eq : (box30328_27_gram298_run0.bind (run row30328Orientation.signs 4 0x8752873272868276)) = box30328_27_gram298_run32 := by decide +kernel

private theorem box30328_27_gram298_run : box30328_27_gram296_right.bind (run row30328Orientation.signs 36 0x875287327286827676b587656583865382536372873265325320321063b882b6825386a0317082308073a8538753a6723172a0726072531072103210a3b753b731b7a8b571a5ba75) = box30328_27_gram298_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x875287327286827676b587656583865382536372873265325320321063b882b6825386a0317082308073a8538753a6723172a0726072531072103210a3b753b731b7a8b571a5ba75 box30328_27_gram298_run0_eq (box30328_27_gram298_run32_eq)

def box30328_27_gram298 : Tree 12 := .close 36 0x875287327286827676b587656583865382536372873265325320321063b882b6825386a0317082308073a8538753a6723172a0726072531072103210a3b753b731b7a8b571a5ba75
private theorem box30328_27_gram298_checked : box30328_27_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram296_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram298_run (by decide +kernel)

def box30328_27_gram296 : Tree 12 := .split 33 0xb250b073b370b073b3a0b052b210b073a372a051b3a072a032a0a372a172a072b052b27172a032a071a5b073a051a12071203120b3a7a3726372a072327072507230 5 7 (-178595161897176) box30328_27_gram297 box30328_27_gram298
private theorem box30328_27_gram296_checked : box30328_27_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram292_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram296_run box30328_27_gram296_left_eq box30328_27_gram296_right_eq box30328_27_gram297_checked box30328_27_gram298_checked

def box30328_27_gram292 : Tree 12 := .split 3 0x72a0a0512150 0 7 (107299416468302) box30328_27_gram293 box30328_27_gram296
private theorem box30328_27_gram292_checked : box30328_27_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram291_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram292_run box30328_27_gram292_left_eq box30328_27_gram292_right_eq box30328_27_gram293_checked box30328_27_gram296_checked

private def box30328_27_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram291_right.bind (run row30328Orientation.signs 32 0xa0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5b052a0512150))).map Grid.toRows)
private def box30328_27_gram299_run0 : Option (Grid 12) := box30328_27_gram299_run0Rows.map Grid.ofRows
private theorem box30328_27_gram299_run0_eq : (box30328_27_gram291_right.bind (run row30328Orientation.signs 32 0xa0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5b052a0512150)) = box30328_27_gram299_run0 := by decide +kernel

private def box30328_27_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram299_run0.bind (run row30328Orientation.signs 23 0xa0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052))).map Grid.toRows)
private def box30328_27_gram299_run32 : Option (Grid 12) := box30328_27_gram299_run32Rows.map Grid.ofRows
private theorem box30328_27_gram299_run32_eq : (box30328_27_gram299_run0.bind (run row30328Orientation.signs 23 0xa0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052)) = box30328_27_gram299_run32 := by decide +kernel

private theorem box30328_27_gram299_run : box30328_27_gram291_right.bind (run row30328Orientation.signs 55 0xa0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5b052a0512150) = box30328_27_gram299_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0xa0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5b052a0512150 box30328_27_gram299_run0_eq (box30328_27_gram299_run32_eq)

private def box30328_27_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram299_run32 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram299_left : Option (Grid 12) := box30328_27_gram299_leftRows.map Grid.ofRows
private theorem box30328_27_gram299_left_eq : splitChild? row30328Orientation.signs box30328_27_gram299_run32 0 0 0 7 (107299416468302) false = box30328_27_gram299_left := by decide +kernel

private def box30328_27_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram299_run32 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram299_right : Option (Grid 12) := box30328_27_gram299_rightRows.map Grid.ofRows
private theorem box30328_27_gram299_right_eq : splitChild? row30328Orientation.signs box30328_27_gram299_run32 0 0 0 7 (107299416468302) true = box30328_27_gram299_right := by decide +kernel

private def box30328_27_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram299_left.bind (run row30328Orientation.signs 7 0xa051a172b052b27171b072a03120))).map Grid.toRows)
private def box30328_27_gram300_run0 : Option (Grid 12) := box30328_27_gram300_run0Rows.map Grid.ofRows
private theorem box30328_27_gram300_run0_eq : (box30328_27_gram299_left.bind (run row30328Orientation.signs 7 0xa051a172b052b27171b072a03120)) = box30328_27_gram300_run0 := by decide +kernel

private theorem box30328_27_gram300_run : box30328_27_gram299_left.bind (run row30328Orientation.signs 7 0xa051a172b052b27171b072a03120) = box30328_27_gram300_run0 :=
  box30328_27_gram300_run0_eq

private def box30328_27_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram300_run0 0 0 5 7 (-178595161897176) false).map Grid.toRows)
private def box30328_27_gram300_left : Option (Grid 12) := box30328_27_gram300_leftRows.map Grid.ofRows
private theorem box30328_27_gram300_left_eq : splitChild? row30328Orientation.signs box30328_27_gram300_run0 0 0 5 7 (-178595161897176) false = box30328_27_gram300_left := by decide +kernel

private def box30328_27_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram300_run0 0 0 5 7 (-178595161897176) true).map Grid.toRows)
private def box30328_27_gram300_right : Option (Grid 12) := box30328_27_gram300_rightRows.map Grid.ofRows
private theorem box30328_27_gram300_right_eq : splitChild? row30328Orientation.signs box30328_27_gram300_run0 0 0 5 7 (-178595161897176) true = box30328_27_gram300_right := by decide +kernel

private def box30328_27_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram300_left.bind (run row30328Orientation.signs 19 0x63b886a08073a8538753a3b753b7b370a6726072b3a072a0a370a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_27_gram301_run0 : Option (Grid 12) := box30328_27_gram301_run0Rows.map Grid.ofRows
private theorem box30328_27_gram301_run0_eq : (box30328_27_gram300_left.bind (run row30328Orientation.signs 19 0x63b886a08073a8538753a3b753b7b370a6726072b3a072a0a370a8b572b5a0b571a5b0a5ba75)) = box30328_27_gram301_run0 := by decide +kernel

private theorem box30328_27_gram301_run : box30328_27_gram300_left.bind (run row30328Orientation.signs 19 0x63b886a08073a8538753a3b753b7b370a6726072b3a072a0a370a8b572b5a0b571a5b0a5ba75) = box30328_27_gram301_run0 :=
  box30328_27_gram301_run0_eq

private def box30328_27_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram301_run0 0 0 0 5 (135538463514766) false).map Grid.toRows)
private def box30328_27_gram301_left : Option (Grid 12) := box30328_27_gram301_leftRows.map Grid.ofRows
private theorem box30328_27_gram301_left_eq : splitChild? row30328Orientation.signs box30328_27_gram301_run0 0 0 0 5 (135538463514766) false = box30328_27_gram301_left := by decide +kernel

private def box30328_27_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram301_run0 0 0 0 5 (135538463514766) true).map Grid.toRows)
private def box30328_27_gram301_right : Option (Grid 12) := box30328_27_gram301_rightRows.map Grid.ofRows
private theorem box30328_27_gram301_right_eq : splitChild? row30328Orientation.signs box30328_27_gram301_run0 0 0 0 5 (135538463514766) true = box30328_27_gram301_right := by decide +kernel

private def box30328_27_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram301_left.bind (run row30328Orientation.signs 32 0x307676856385658370836073865353826372876280526052873276328532653263b8658772868276876572638653825353826372873265325310321063b882b68653825365b063703170823063b853b73172607271b086a065a072a032a0b370a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_27_gram302_run0 : Option (Grid 12) := box30328_27_gram302_run0Rows.map Grid.ofRows
private theorem box30328_27_gram302_run0_eq : (box30328_27_gram301_left.bind (run row30328Orientation.signs 32 0x307676856385658370836073865353826372876280526052873276328532653263b8658772868276876572638653825353826372873265325310321063b882b68653825365b063703170823063b853b73172607271b086a065a072a032a0b370a0b5b0a5b052a0512150)) = box30328_27_gram302_run0 := by decide +kernel

private def box30328_27_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram302_run0.bind (run row30328Orientation.signs 21 0x307676856385658370836073865353826372876280526052873276328532653263b86587728682768765))).map Grid.toRows)
private def box30328_27_gram302_run32 : Option (Grid 12) := box30328_27_gram302_run32Rows.map Grid.ofRows
private theorem box30328_27_gram302_run32_eq : (box30328_27_gram302_run0.bind (run row30328Orientation.signs 21 0x307676856385658370836073865353826372876280526052873276328532653263b86587728682768765)) = box30328_27_gram302_run32 := by decide +kernel

private theorem box30328_27_gram302_run : box30328_27_gram301_left.bind (run row30328Orientation.signs 53 0x307676856385658370836073865353826372876280526052873276328532653263b8658772868276876572638653825353826372873265325310321063b882b68653825365b063703170823063b853b73172607271b086a065a072a032a0b370a0b5b0a5b052a0512150) = box30328_27_gram302_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x307676856385658370836073865353826372876280526052873276328532653263b8658772868276876572638653825353826372873265325310321063b882b68653825365b063703170823063b853b73172607271b086a065a072a032a0b370a0b5b0a5b052a0512150 box30328_27_gram302_run0_eq (box30328_27_gram302_run32_eq)

def box30328_27_gram302 : Tree 12 := .close 53 0x307676856385658370836073865353826372876280526052873276328532653263b8658772868276876572638653825353826372873265325310321063b882b68653825365b063703170823063b853b73172607271b086a065a072a032a0b370a0b5b0a5b052a0512150
private theorem box30328_27_gram302_checked : box30328_27_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram301_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram302_run (by decide +kernel)

private def box30328_27_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram301_right.bind (run row30328Orientation.signs 29 0x80738052827687657263865382538732653265b05310321063b882b660738653317063b88653317265b071b065a032a06370b250a0b5b0a52150))).map Grid.toRows)
private def box30328_27_gram303_run0 : Option (Grid 12) := box30328_27_gram303_run0Rows.map Grid.ofRows
private theorem box30328_27_gram303_run0_eq : (box30328_27_gram301_right.bind (run row30328Orientation.signs 29 0x80738052827687657263865382538732653265b05310321063b882b660738653317063b88653317265b071b065a032a06370b250a0b5b0a52150)) = box30328_27_gram303_run0 := by decide +kernel

private theorem box30328_27_gram303_run : box30328_27_gram301_right.bind (run row30328Orientation.signs 29 0x80738052827687657263865382538732653265b05310321063b882b660738653317063b88653317265b071b065a032a06370b250a0b5b0a52150) = box30328_27_gram303_run0 :=
  box30328_27_gram303_run0_eq

def box30328_27_gram303 : Tree 12 := .close 29 0x80738052827687657263865382538732653265b05310321063b882b660738653317063b88653317265b071b065a032a06370b250a0b5b0a52150
private theorem box30328_27_gram303_checked : box30328_27_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram301_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram303_run (by decide +kernel)

def box30328_27_gram301 : Tree 12 := .split 19 0x63b886a08073a8538753a3b753b7b370a6726072b3a072a0a370a8b572b5a0b571a5b0a5ba75 0 5 (135538463514766) box30328_27_gram302 box30328_27_gram303
private theorem box30328_27_gram301_checked : box30328_27_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram300_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram301_run box30328_27_gram301_left_eq box30328_27_gram301_right_eq box30328_27_gram302_checked box30328_27_gram303_checked

private def box30328_27_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram300_right.bind (run row30328Orientation.signs 32 0x80b6b0868675658380738762805260528732653263b860b882b680b66583867380736372876286a072a063b882b686738073a8538753a2538253a6726572a3726372a0726072b07172a0b3708230713053103210a8b780738753317053b7317271b0b3a0a3703270b0a772b5a0b571a5ba75))).map Grid.toRows)
private def box30328_27_gram304_run0 : Option (Grid 12) := box30328_27_gram304_run0Rows.map Grid.ofRows
private theorem box30328_27_gram304_run0_eq : (box30328_27_gram300_right.bind (run row30328Orientation.signs 32 0x80b6b0868675658380738762805260528732653263b860b882b680b66583867380736372876286a072a063b882b686738073a8538753a2538253a6726572a3726372a0726072b07172a0b3708230713053103210a8b780738753317053b7317271b0b3a0a3703270b0a772b5a0b571a5ba75)) = box30328_27_gram304_run0 := by decide +kernel

private def box30328_27_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram304_run0.bind (run row30328Orientation.signs 25 0x80b6b0868675658380738762805260528732653263b860b882b680b66583867380736372876286a072a063b882b686738073))).map Grid.toRows)
private def box30328_27_gram304_run32 : Option (Grid 12) := box30328_27_gram304_run32Rows.map Grid.ofRows
private theorem box30328_27_gram304_run32_eq : (box30328_27_gram304_run0.bind (run row30328Orientation.signs 25 0x80b6b0868675658380738762805260528732653263b860b882b680b66583867380736372876286a072a063b882b686738073)) = box30328_27_gram304_run32 := by decide +kernel

private theorem box30328_27_gram304_run : box30328_27_gram300_right.bind (run row30328Orientation.signs 57 0x80b6b0868675658380738762805260528732653263b860b882b680b66583867380736372876286a072a063b882b686738073a8538753a2538253a6726572a3726372a0726072b07172a0b3708230713053103210a8b780738753317053b7317271b0b3a0a3703270b0a772b5a0b571a5ba75) = box30328_27_gram304_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x80b6b0868675658380738762805260528732653263b860b882b680b66583867380736372876286a072a063b882b686738073a8538753a2538253a6726572a3726372a0726072b07172a0b3708230713053103210a8b780738753317053b7317271b0b3a0a3703270b0a772b5a0b571a5ba75 box30328_27_gram304_run0_eq (box30328_27_gram304_run32_eq)

def box30328_27_gram304 : Tree 12 := .close 57 0x80b6b0868675658380738762805260528732653263b860b882b680b66583867380736372876286a072a063b882b686738073a8538753a2538253a6726572a3726372a0726072b07172a0b3708230713053103210a8b780738753317053b7317271b0b3a0a3703270b0a772b5a0b571a5ba75
private theorem box30328_27_gram304_checked : box30328_27_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram300_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram304_run (by decide +kernel)

def box30328_27_gram300 : Tree 12 := .split 7 0xa051a172b052b27171b072a03120 5 7 (-178595161897176) box30328_27_gram301 box30328_27_gram304
private theorem box30328_27_gram300_checked : box30328_27_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram299_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram300_run box30328_27_gram300_left_eq box30328_27_gram300_right_eq box30328_27_gram301_checked box30328_27_gram304_checked

private def box30328_27_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram299_right.bind (run row30328Orientation.signs 32 0xb370b073b3a0a37272a032a0a0b5a372b052a051a1b0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032707230))).map Grid.toRows)
private def box30328_27_gram305_run0 : Option (Grid 12) := box30328_27_gram305_run0Rows.map Grid.ofRows
private theorem box30328_27_gram305_run0_eq : (box30328_27_gram299_right.bind (run row30328Orientation.signs 32 0xb370b073b3a0a37272a032a0a0b5a372b052a051a1b0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032707230)) = box30328_27_gram305_run0 := by decide +kernel

private def box30328_27_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram305_run0.bind (run row30328Orientation.signs 2 0xb370b073))).map Grid.toRows)
private def box30328_27_gram305_run32 : Option (Grid 12) := box30328_27_gram305_run32Rows.map Grid.ofRows
private theorem box30328_27_gram305_run32_eq : (box30328_27_gram305_run0.bind (run row30328Orientation.signs 2 0xb370b073)) = box30328_27_gram305_run32 := by decide +kernel

private theorem box30328_27_gram305_run : box30328_27_gram299_right.bind (run row30328Orientation.signs 34 0xb370b073b3a0a37272a032a0a0b5a372b052a051a1b0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032707230) = box30328_27_gram305_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0xb370b073b3a0a37272a032a0a0b5a372b052a051a1b0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032707230 box30328_27_gram305_run0_eq (box30328_27_gram305_run32_eq)

private def box30328_27_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram305_run32 0 0 5 7 (-178595161897176) false).map Grid.toRows)
private def box30328_27_gram305_left : Option (Grid 12) := box30328_27_gram305_leftRows.map Grid.ofRows
private theorem box30328_27_gram305_left_eq : splitChild? row30328Orientation.signs box30328_27_gram305_run32 0 0 5 7 (-178595161897176) false = box30328_27_gram305_left := by decide +kernel

private def box30328_27_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram305_run32 0 0 5 7 (-178595161897176) true).map Grid.toRows)
private def box30328_27_gram305_right : Option (Grid 12) := box30328_27_gram305_rightRows.map Grid.ofRows
private theorem box30328_27_gram305_right_eq : splitChild? row30328Orientation.signs box30328_27_gram305_run32 0 0 5 7 (-178595161897176) true = box30328_27_gram305_right := by decide +kernel

private def box30328_27_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram305_left.bind (run row30328Orientation.signs 32 0x856363707630652063b8607386726052873263b882b665838653825365b065a06370321063b8605231708650823071a5b0a5ba758073875365723172a07260725370327072507150))).map Grid.toRows)
private def box30328_27_gram306_run0 : Option (Grid 12) := box30328_27_gram306_run0Rows.map Grid.ofRows
private theorem box30328_27_gram306_run0_eq : (box30328_27_gram305_left.bind (run row30328Orientation.signs 32 0x856363707630652063b8607386726052873263b882b665838653825365b065a06370321063b8605231708650823071a5b0a5ba758073875365723172a07260725370327072507150)) = box30328_27_gram306_run0 := by decide +kernel

private def box30328_27_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram306_run0.bind (run row30328Orientation.signs 4 0x8563637076306520))).map Grid.toRows)
private def box30328_27_gram306_run32 : Option (Grid 12) := box30328_27_gram306_run32Rows.map Grid.ofRows
private theorem box30328_27_gram306_run32_eq : (box30328_27_gram306_run0.bind (run row30328Orientation.signs 4 0x8563637076306520)) = box30328_27_gram306_run32 := by decide +kernel

private theorem box30328_27_gram306_run : box30328_27_gram305_left.bind (run row30328Orientation.signs 36 0x856363707630652063b8607386726052873263b882b665838653825365b065a06370321063b8605231708650823071a5b0a5ba758073875365723172a07260725370327072507150) = box30328_27_gram306_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x856363707630652063b8607386726052873263b882b665838653825365b065a06370321063b8605231708650823071a5b0a5ba758073875365723172a07260725370327072507150 box30328_27_gram306_run0_eq (box30328_27_gram306_run32_eq)

def box30328_27_gram306 : Tree 12 := .close 36 0x856363707630652063b8607386726052873263b882b665838653825365b065a06370321063b8605231708650823071a5b0a5ba758073875365723172a07260725370327072507150
private theorem box30328_27_gram306_checked : box30328_27_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram305_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram306_run (by decide +kernel)

private def box30328_27_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram305_right.bind (run row30328Orientation.signs 31 0x6073605263b8658786758765873065206073805263b882b68653637063b8825386a082308073a8538753a672605232a0a3b753b765a7a8b5a0b5ba756572))).map Grid.toRows)
private def box30328_27_gram307_run0 : Option (Grid 12) := box30328_27_gram307_run0Rows.map Grid.ofRows
private theorem box30328_27_gram307_run0_eq : (box30328_27_gram305_right.bind (run row30328Orientation.signs 31 0x6073605263b8658786758765873065206073805263b882b68653637063b8825386a082308073a8538753a672605232a0a3b753b765a7a8b5a0b5ba756572)) = box30328_27_gram307_run0 := by decide +kernel

private theorem box30328_27_gram307_run : box30328_27_gram305_right.bind (run row30328Orientation.signs 31 0x6073605263b8658786758765873065206073805263b882b68653637063b8825386a082308073a8538753a672605232a0a3b753b765a7a8b5a0b5ba756572) = box30328_27_gram307_run0 :=
  box30328_27_gram307_run0_eq

def box30328_27_gram307 : Tree 12 := .close 31 0x6073605263b8658786758765873065206073805263b882b68653637063b8825386a082308073a8538753a672605232a0a3b753b765a7a8b5a0b5ba756572
private theorem box30328_27_gram307_checked : box30328_27_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram305_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram307_run (by decide +kernel)

def box30328_27_gram305 : Tree 12 := .split 34 0xb370b073b3a0a37272a032a0a0b5a372b052a051a1b0b2a072a032a0a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b0a5a372b052a051a1b0b2a072a032707230 5 7 (-178595161897176) box30328_27_gram306 box30328_27_gram307
private theorem box30328_27_gram305_checked : box30328_27_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram299_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram305_run box30328_27_gram305_left_eq box30328_27_gram305_right_eq box30328_27_gram306_checked box30328_27_gram307_checked

def box30328_27_gram299 : Tree 12 := .split 55 0xa0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5b052a0512150 0 7 (107299416468302) box30328_27_gram300 box30328_27_gram305
private theorem box30328_27_gram299_checked : box30328_27_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram291_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram299_run box30328_27_gram299_left_eq box30328_27_gram299_right_eq box30328_27_gram300_checked box30328_27_gram305_checked

def box30328_27_gram291 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (129890654105473) box30328_27_gram292 box30328_27_gram299
theorem box30328_27_gram291_checked : box30328_27_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram273_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram291_run box30328_27_gram291_left_eq box30328_27_gram291_right_eq box30328_27_gram292_checked box30328_27_gram299_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
