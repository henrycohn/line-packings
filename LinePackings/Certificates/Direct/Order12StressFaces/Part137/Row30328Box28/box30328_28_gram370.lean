module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram369_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_28_gram370_run0 : Option (Grid 12) := box30328_28_gram370_run0Rows.map Grid.ofRows
private theorem box30328_28_gram370_run0_eq : (box30328_28_gram369_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_28_gram370_run0 := by decide +kernel

private theorem box30328_28_gram370_run : box30328_28_gram369_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_28_gram370_run0 :=
  box30328_28_gram370_run0_eq

private def box30328_28_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram370_run0 0 0 0 7 (96415740332583) false).map Grid.toRows)
private def box30328_28_gram370_left : Option (Grid 12) := box30328_28_gram370_leftRows.map Grid.ofRows
private theorem box30328_28_gram370_left_eq : splitChild? row30328Orientation.signs box30328_28_gram370_run0 0 0 0 7 (96415740332583) false = box30328_28_gram370_left := by decide +kernel

private def box30328_28_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram370_run0 0 0 0 7 (96415740332583) true).map Grid.toRows)
private def box30328_28_gram370_right : Option (Grid 12) := box30328_28_gram370_rightRows.map Grid.ofRows
private theorem box30328_28_gram370_right_eq : splitChild? row30328Orientation.signs box30328_28_gram370_run0 0 0 0 7 (96415740332583) true = box30328_28_gram370_right := by decide +kernel

private theorem box30328_28_gram371_run : box30328_28_gram370_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram370_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram370_left

private def box30328_28_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram370_left 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram371_left : Option (Grid 12) := box30328_28_gram371_leftRows.map Grid.ofRows
private theorem box30328_28_gram371_left_eq : splitChild? row30328Orientation.signs box30328_28_gram370_left 0 0 5 7 (-148820689048518) false = box30328_28_gram371_left := by decide +kernel

private def box30328_28_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram370_left 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram371_right : Option (Grid 12) := box30328_28_gram371_rightRows.map Grid.ofRows
private theorem box30328_28_gram371_right_eq : splitChild? row30328Orientation.signs box30328_28_gram370_left 0 0 5 7 (-148820689048518) true = box30328_28_gram371_right := by decide +kernel

private def box30328_28_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram371_left.bind (run row30328Orientation.signs 32 0x60756583765353828572637260726052873276326532321063b831b782b6865382536372537265b071b072a05320b3105310321063b886738273b37063703170b31063b831b7a2b5b1a58675b275a175876565726372a0726072b071b3a032a0ba70a37071207210a0b7a2b572b5b1a571a5b275a175b052a051a1207120b2107210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram372_run0 : Option (Grid 12) := box30328_28_gram372_run0Rows.map Grid.ofRows
private theorem box30328_28_gram372_run0_eq : (box30328_28_gram371_left.bind (run row30328Orientation.signs 32 0x60756583765353828572637260726052873276326532321063b831b782b6865382536372537265b071b072a05320b3105310321063b886738273b37063703170b31063b831b7a2b5b1a58675b275a175876565726372a0726072b071b3a032a0ba70a37071207210a0b7a2b572b5b1a571a5b275a175b052a051a1207120b2107210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_28_gram372_run0 := by decide +kernel

private def box30328_28_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram372_run0.bind (run row30328Orientation.signs 32 0x60756583765353828572637260726052873276326532321063b831b782b6865382536372537265b071b072a05320b3105310321063b886738273b37063703170b31063b831b7a2b5b1a58675b275a175876565726372a0726072b071b3a032a0))).map Grid.toRows)
private def box30328_28_gram372_run32 : Option (Grid 12) := box30328_28_gram372_run32Rows.map Grid.ofRows
private theorem box30328_28_gram372_run32_eq : (box30328_28_gram372_run0.bind (run row30328Orientation.signs 32 0x60756583765353828572637260726052873276326532321063b831b782b6865382536372537265b071b072a05320b3105310321063b886738273b37063703170b31063b831b7a2b5b1a58675b275a175876565726372a0726072b071b3a032a0)) = box30328_28_gram372_run32 := by decide +kernel

private def box30328_28_gram372_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram372_run32.bind (run row30328Orientation.signs 16 0x60756583765353828572637260726052873276326532321063b831b782b68653))).map Grid.toRows)
private def box30328_28_gram372_run64 : Option (Grid 12) := box30328_28_gram372_run64Rows.map Grid.ofRows
private theorem box30328_28_gram372_run64_eq : (box30328_28_gram372_run32.bind (run row30328Orientation.signs 16 0x60756583765353828572637260726052873276326532321063b831b782b68653)) = box30328_28_gram372_run64 := by decide +kernel

private theorem box30328_28_gram372_run : box30328_28_gram371_left.bind (run row30328Orientation.signs 80 0x60756583765353828572637260726052873276326532321063b831b782b6865382536372537265b071b072a05320b3105310321063b886738273b37063703170b31063b831b7a2b5b1a58675b275a175876565726372a0726072b071b3a032a0ba70a37071207210a0b7a2b572b5b1a571a5b275a175b052a051a1207120b2107210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_28_gram372_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x60756583765353828572637260726052873276326532321063b831b782b6865382536372537265b071b072a05320b3105310321063b886738273b37063703170b31063b831b7a2b5b1a58675b275a175876565726372a0726072b071b3a032a0ba70a37071207210a0b7a2b572b5b1a571a5b275a175b052a051a1207120b2107210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75 box30328_28_gram372_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x60756583765353828572637260726052873276326532321063b831b782b6865382536372537265b071b072a05320b3105310321063b886738273b37063703170b31063b831b7a2b5b1a58675b275a175876565726372a0726072b071b3a032a0 box30328_28_gram372_run32_eq (box30328_28_gram372_run64_eq))

def box30328_28_gram372 : Tree 12 := .close 80 0x60756583765353828572637260726052873276326532321063b831b782b6865382536372537265b071b072a05320b3105310321063b886738273b37063703170b31063b831b7a2b5b1a58675b275a175876565726372a0726072b071b3a032a0ba70a37071207210a0b7a2b572b5b1a571a5b275a175b052a051a1207120b2107210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_28_gram372_checked : box30328_28_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram371_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram372_run (by decide +kernel)

private def box30328_28_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram371_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75))).map Grid.toRows)
private def box30328_28_gram373_run0 : Option (Grid 12) := box30328_28_gram373_run0Rows.map Grid.ofRows
private theorem box30328_28_gram373_run0_eq : (box30328_28_gram371_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75)) = box30328_28_gram373_run0 := by decide +kernel

private theorem box30328_28_gram373_run : box30328_28_gram371_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75) = box30328_28_gram373_run0 :=
  box30328_28_gram373_run0_eq

def box30328_28_gram373 : Tree 12 := .close 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75
private theorem box30328_28_gram373_checked : box30328_28_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram371_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram373_run (by decide +kernel)

def box30328_28_gram371 : Tree 12 := .split 0 0x0 5 7 (-148820689048518) box30328_28_gram372 box30328_28_gram373
private theorem box30328_28_gram371_checked : box30328_28_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram370_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram371_run box30328_28_gram371_left_eq box30328_28_gram371_right_eq box30328_28_gram372_checked box30328_28_gram373_checked

private def box30328_28_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram370_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_28_gram374_run0 : Option (Grid 12) := box30328_28_gram374_run0Rows.map Grid.ofRows
private theorem box30328_28_gram374_run0_eq : (box30328_28_gram370_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_28_gram374_run0 := by decide +kernel

private theorem box30328_28_gram374_run : box30328_28_gram370_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_28_gram374_run0 :=
  box30328_28_gram374_run0_eq

private def box30328_28_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram374_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram374_left : Option (Grid 12) := box30328_28_gram374_leftRows.map Grid.ofRows
private theorem box30328_28_gram374_left_eq : splitChild? row30328Orientation.signs box30328_28_gram374_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram374_left := by decide +kernel

private def box30328_28_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram374_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram374_right : Option (Grid 12) := box30328_28_gram374_rightRows.map Grid.ofRows
private theorem box30328_28_gram374_right_eq : splitChild? row30328Orientation.signs box30328_28_gram374_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram374_right := by decide +kernel

private def box30328_28_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram374_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram375_run0 : Option (Grid 12) := box30328_28_gram375_run0Rows.map Grid.ofRows
private theorem box30328_28_gram375_run0_eq : (box30328_28_gram374_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_28_gram375_run0 := by decide +kernel

private theorem box30328_28_gram375_run : box30328_28_gram374_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_28_gram375_run0 :=
  box30328_28_gram375_run0_eq

private def box30328_28_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram375_run0 0 0 0 5 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram375_left : Option (Grid 12) := box30328_28_gram375_leftRows.map Grid.ofRows
private theorem box30328_28_gram375_left_eq : splitChild? row30328Orientation.signs box30328_28_gram375_run0 0 0 0 5 (130234429369519) false = box30328_28_gram375_left := by decide +kernel

private def box30328_28_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram375_run0 0 0 0 5 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram375_right : Option (Grid 12) := box30328_28_gram375_rightRows.map Grid.ofRows
private theorem box30328_28_gram375_right_eq : splitChild? row30328Orientation.signs box30328_28_gram375_run0 0 0 0 5 (130234429369519) true = box30328_28_gram375_right := by decide +kernel

private def box30328_28_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram375_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150))).map Grid.toRows)
private def box30328_28_gram376_run0 : Option (Grid 12) := box30328_28_gram376_run0Rows.map Grid.ofRows
private theorem box30328_28_gram376_run0_eq : (box30328_28_gram375_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150)) = box30328_28_gram376_run0 := by decide +kernel

private theorem box30328_28_gram376_run : box30328_28_gram375_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150) = box30328_28_gram376_run0 :=
  box30328_28_gram376_run0_eq

private def box30328_28_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram376_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram376_left : Option (Grid 12) := box30328_28_gram376_leftRows.map Grid.ofRows
private theorem box30328_28_gram376_left_eq : splitChild? row30328Orientation.signs box30328_28_gram376_run0 0 0 0 7 (107688636678228) false = box30328_28_gram376_left := by decide +kernel

private def box30328_28_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram376_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram376_right : Option (Grid 12) := box30328_28_gram376_rightRows.map Grid.ofRows
private theorem box30328_28_gram376_right_eq : splitChild? row30328Orientation.signs box30328_28_gram376_run0 0 0 0 7 (107688636678228) true = box30328_28_gram376_right := by decide +kernel

private def box30328_28_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram376_left.bind (run row30328Orientation.signs 32 0x65736372653253705320321063b853b78653637231705320b310321063b853b731b7b1a58675a1756572b3a0a37071207210a0b7b0a772b571a5a172b052b271a05131207210a1b771a5a17271207210))).map Grid.toRows)
private def box30328_28_gram377_run0 : Option (Grid 12) := box30328_28_gram377_run0Rows.map Grid.ofRows
private theorem box30328_28_gram377_run0_eq : (box30328_28_gram376_left.bind (run row30328Orientation.signs 32 0x65736372653253705320321063b853b78653637231705320b310321063b853b731b7b1a58675a1756572b3a0a37071207210a0b7b0a772b571a5a172b052b271a05131207210a1b771a5a17271207210)) = box30328_28_gram377_run0 := by decide +kernel

private def box30328_28_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram377_run0.bind (run row30328Orientation.signs 8 0x65736372653253705320321063b853b7))).map Grid.toRows)
private def box30328_28_gram377_run32 : Option (Grid 12) := box30328_28_gram377_run32Rows.map Grid.ofRows
private theorem box30328_28_gram377_run32_eq : (box30328_28_gram377_run0.bind (run row30328Orientation.signs 8 0x65736372653253705320321063b853b7)) = box30328_28_gram377_run32 := by decide +kernel

private theorem box30328_28_gram377_run : box30328_28_gram376_left.bind (run row30328Orientation.signs 40 0x65736372653253705320321063b853b78653637231705320b310321063b853b731b7b1a58675a1756572b3a0a37071207210a0b7b0a772b571a5a172b052b271a05131207210a1b771a5a17271207210) = box30328_28_gram377_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x65736372653253705320321063b853b78653637231705320b310321063b853b731b7b1a58675a1756572b3a0a37071207210a0b7b0a772b571a5a172b052b271a05131207210a1b771a5a17271207210 box30328_28_gram377_run0_eq (box30328_28_gram377_run32_eq)

def box30328_28_gram377 : Tree 12 := .close 40 0x65736372653253705320321063b853b78653637231705320b310321063b853b731b7b1a58675a1756572b3a0a37071207210a0b7b0a772b571a5a172b052b271a05131207210a1b771a5a17271207210
private theorem box30328_28_gram377_checked : box30328_28_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram376_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram377_run (by decide +kernel)

private def box30328_28_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram376_right.bind (run row30328Orientation.signs 32 0x86535382856263528532653263b882b665838653825363a286ba53b7a853a253a3726372b35265b0823053203210a8b780738753317053b7b0733172b3a053103210a3723172a0726072b052b271b071a05132707210b0a771a5a172a051721071a5a17272a071203120a0737230))).map Grid.toRows)
private def box30328_28_gram378_run0 : Option (Grid 12) := box30328_28_gram378_run0Rows.map Grid.ofRows
private theorem box30328_28_gram378_run0_eq : (box30328_28_gram376_right.bind (run row30328Orientation.signs 32 0x86535382856263528532653263b882b665838653825363a286ba53b7a853a253a3726372b35265b0823053203210a8b780738753317053b7b0733172b3a053103210a3723172a0726072b052b271b071a05132707210b0a771a5a172a051721071a5a17272a071203120a0737230)) = box30328_28_gram378_run0 := by decide +kernel

private def box30328_28_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram378_run0.bind (run row30328Orientation.signs 23 0x86535382856263528532653263b882b665838653825363a286ba53b7a853a253a3726372b35265b0823053203210))).map Grid.toRows)
private def box30328_28_gram378_run32 : Option (Grid 12) := box30328_28_gram378_run32Rows.map Grid.ofRows
private theorem box30328_28_gram378_run32_eq : (box30328_28_gram378_run0.bind (run row30328Orientation.signs 23 0x86535382856263528532653263b882b665838653825363a286ba53b7a853a253a3726372b35265b0823053203210)) = box30328_28_gram378_run32 := by decide +kernel

private theorem box30328_28_gram378_run : box30328_28_gram376_right.bind (run row30328Orientation.signs 55 0x86535382856263528532653263b882b665838653825363a286ba53b7a853a253a3726372b35265b0823053203210a8b780738753317053b7b0733172b3a053103210a3723172a0726072b052b271b071a05132707210b0a771a5a172a051721071a5a17272a071203120a0737230) = box30328_28_gram378_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x86535382856263528532653263b882b665838653825363a286ba53b7a853a253a3726372b35265b0823053203210a8b780738753317053b7b0733172b3a053103210a3723172a0726072b052b271b071a05132707210b0a771a5a172a051721071a5a17272a071203120a0737230 box30328_28_gram378_run0_eq (box30328_28_gram378_run32_eq)

def box30328_28_gram378 : Tree 12 := .close 55 0x86535382856263528532653263b882b665838653825363a286ba53b7a853a253a3726372b35265b0823053203210a8b780738753317053b7b0733172b3a053103210a3723172a0726072b052b271b071a05132707210b0a771a5a172a051721071a5a17272a071203120a0737230
private theorem box30328_28_gram378_checked : box30328_28_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram376_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram378_run (by decide +kernel)

def box30328_28_gram376 : Tree 12 := .split 5 0x72a0a0b5b052a0512150 0 7 (107688636678228) box30328_28_gram377 box30328_28_gram378
private theorem box30328_28_gram376_checked : box30328_28_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram375_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram376_run box30328_28_gram376_left_eq box30328_28_gram376_right_eq box30328_28_gram377_checked box30328_28_gram378_checked

private def box30328_28_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram375_right.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150))).map Grid.toRows)
private def box30328_28_gram379_run0 : Option (Grid 12) := box30328_28_gram379_run0Rows.map Grid.ofRows
private theorem box30328_28_gram379_run0_eq : (box30328_28_gram375_right.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150)) = box30328_28_gram379_run0 := by decide +kernel

private theorem box30328_28_gram379_run : box30328_28_gram375_right.bind (run row30328Orientation.signs 5 0x72a0a0b5b052a0512150) = box30328_28_gram379_run0 :=
  box30328_28_gram379_run0_eq

private def box30328_28_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram379_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram379_left : Option (Grid 12) := box30328_28_gram379_leftRows.map Grid.ofRows
private theorem box30328_28_gram379_left_eq : splitChild? row30328Orientation.signs box30328_28_gram379_run0 0 0 0 7 (107688636678228) false = box30328_28_gram379_left := by decide +kernel

private def box30328_28_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram379_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram379_right : Option (Grid 12) := box30328_28_gram379_rightRows.map Grid.ofRows
private theorem box30328_28_gram379_right_eq : splitChild? row30328Orientation.signs box30328_28_gram379_run0 0 0 0 7 (107688636678228) true = box30328_28_gram379_right := by decide +kernel

private def box30328_28_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram379_left.bind (run row30328Orientation.signs 32 0x32877286827672b5768586758765b265658353826372873276328532653263b882b6865363a2657286a072a080a3a853a2538253a672a3726372a072607272a0a8b7827380738753a253a372a072b31053103210a2b5b27565b0317031726072b071a05132707120721072b571a5a172b052b271712031207210b0a772b571a5a172b271721071a5a172721071a5a17272a07120))).map Grid.toRows)
private def box30328_28_gram380_run0 : Option (Grid 12) := box30328_28_gram380_run0Rows.map Grid.ofRows
private theorem box30328_28_gram380_run0_eq : (box30328_28_gram379_left.bind (run row30328Orientation.signs 32 0x32877286827672b5768586758765b265658353826372873276328532653263b882b6865363a2657286a072a080a3a853a2538253a672a3726372a072607272a0a8b7827380738753a253a372a072b31053103210a2b5b27565b0317031726072b071a05132707120721072b571a5a172b052b271712031207210b0a772b571a5a172b271721071a5a172721071a5a17272a07120)) = box30328_28_gram380_run0 := by decide +kernel

private def box30328_28_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram380_run0.bind (run row30328Orientation.signs 32 0x32877286827672b5768586758765b265658353826372873276328532653263b882b6865363a2657286a072a080a3a853a2538253a672a3726372a072607272a0a8b7827380738753a253a372a072b31053103210))).map Grid.toRows)
private def box30328_28_gram380_run32 : Option (Grid 12) := box30328_28_gram380_run32Rows.map Grid.ofRows
private theorem box30328_28_gram380_run32_eq : (box30328_28_gram380_run0.bind (run row30328Orientation.signs 32 0x32877286827672b5768586758765b265658353826372873276328532653263b882b6865363a2657286a072a080a3a853a2538253a672a3726372a072607272a0a8b7827380738753a253a372a072b31053103210)) = box30328_28_gram380_run32 := by decide +kernel

private def box30328_28_gram380_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram380_run32.bind (run row30328Orientation.signs 10 0x32877286827672b5768586758765b26565835382))).map Grid.toRows)
private def box30328_28_gram380_run64 : Option (Grid 12) := box30328_28_gram380_run64Rows.map Grid.ofRows
private theorem box30328_28_gram380_run64_eq : (box30328_28_gram380_run32.bind (run row30328Orientation.signs 10 0x32877286827672b5768586758765b26565835382)) = box30328_28_gram380_run64 := by decide +kernel

private theorem box30328_28_gram380_run : box30328_28_gram379_left.bind (run row30328Orientation.signs 74 0x32877286827672b5768586758765b265658353826372873276328532653263b882b6865363a2657286a072a080a3a853a2538253a672a3726372a072607272a0a8b7827380738753a253a372a072b31053103210a2b5b27565b0317031726072b071a05132707120721072b571a5a172b052b271712031207210b0a772b571a5a172b271721071a5a172721071a5a17272a07120) = box30328_28_gram380_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x32877286827672b5768586758765b265658353826372873276328532653263b882b6865363a2657286a072a080a3a853a2538253a672a3726372a072607272a0a8b7827380738753a253a372a072b31053103210a2b5b27565b0317031726072b071a05132707120721072b571a5a172b052b271712031207210b0a772b571a5a172b271721071a5a172721071a5a17272a07120 box30328_28_gram380_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x32877286827672b5768586758765b265658353826372873276328532653263b882b6865363a2657286a072a080a3a853a2538253a672a3726372a072607272a0a8b7827380738753a253a372a072b31053103210 box30328_28_gram380_run32_eq (box30328_28_gram380_run64_eq))

def box30328_28_gram380 : Tree 12 := .close 74 0x32877286827672b5768586758765b265658353826372873276328532653263b882b6865363a2657286a072a080a3a853a2538253a672a3726372a072607272a0a8b7827380738753a253a372a072b31053103210a2b5b27565b0317031726072b071a05132707120721072b571a5a172b052b271712031207210b0a772b571a5a172b271721071a5a172721071a5a17272a07120
private theorem box30328_28_gram380_checked : box30328_28_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram379_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram380_run (by decide +kernel)

private def box30328_28_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram379_right.bind (run row30328Orientation.signs 32 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a0327071a5a172a072a05172a071a5a172a072a05172a0a172a072a05172a071a5a172a072a05172a0a17271a5a172a07272a071203120a0736372a07232707230))).map Grid.toRows)
private def box30328_28_gram381_run0 : Option (Grid 12) := box30328_28_gram381_run0Rows.map Grid.ofRows
private theorem box30328_28_gram381_run0_eq : (box30328_28_gram379_right.bind (run row30328Orientation.signs 32 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a0327071a5a172a072a05172a071a5a172a072a05172a0a172a072a05172a071a5a172a072a05172a0a17271a5a172a07272a071203120a0736372a07232707230)) = box30328_28_gram381_run0 := by decide +kernel

private def box30328_28_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram381_run0.bind (run row30328Orientation.signs 32 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a0))).map Grid.toRows)
private def box30328_28_gram381_run32 : Option (Grid 12) := box30328_28_gram381_run32Rows.map Grid.ofRows
private theorem box30328_28_gram381_run32_eq : (box30328_28_gram381_run0.bind (run row30328Orientation.signs 32 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a0)) = box30328_28_gram381_run32 := by decide +kernel

private def box30328_28_gram381_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram381_run32.bind (run row30328Orientation.signs 7 0x71a5b073a372a172a072b052b271))).map Grid.toRows)
private def box30328_28_gram381_run64 : Option (Grid 12) := box30328_28_gram381_run64Rows.map Grid.ofRows
private theorem box30328_28_gram381_run64_eq : (box30328_28_gram381_run32.bind (run row30328Orientation.signs 7 0x71a5b073a372a172a072b052b271)) = box30328_28_gram381_run64 := by decide +kernel

private theorem box30328_28_gram381_run : box30328_28_gram379_right.bind (run row30328Orientation.signs 71 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a0327071a5a172a072a05172a071a5a172a072a05172a0a172a072a05172a071a5a172a072a05172a0a17271a5a172a07272a071203120a0736372a07232707230) = box30328_28_gram381_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a0327071a5a172a072a05172a071a5a172a072a05172a0a172a072a05172a071a5a172a072a05172a0a17271a5a172a07272a071203120a0736372a07232707230 box30328_28_gram381_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a0 box30328_28_gram381_run32_eq (box30328_28_gram381_run64_eq))

private def box30328_28_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram381_run64 0 0 5 7 (-158874691505272) false).map Grid.toRows)
private def box30328_28_gram381_left : Option (Grid 12) := box30328_28_gram381_leftRows.map Grid.ofRows
private theorem box30328_28_gram381_left_eq : splitChild? row30328Orientation.signs box30328_28_gram381_run64 0 0 5 7 (-158874691505272) false = box30328_28_gram381_left := by decide +kernel

private def box30328_28_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram381_run64 0 0 5 7 (-158874691505272) true).map Grid.toRows)
private def box30328_28_gram381_right : Option (Grid 12) := box30328_28_gram381_rightRows.map Grid.ofRows
private theorem box30328_28_gram381_right_eq : splitChild? row30328Orientation.signs box30328_28_gram381_run64 0 0 5 7 (-158874691505272) true = box30328_28_gram381_right := by decide +kernel

private def box30328_28_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram381_left.bind (run row30328Orientation.signs 32 0x7063605263b865838653637265325310321063b886a031708073a85387533172a8b071b032a0a3b753b7b07380738753b37053b7b0736572b3a0a3b7a0b571a5b0736072b052a051a1b0b3a0b2a072a0a3b7a0b5b073b052a051a1b0b3a0b2a0a8b5a0b5b0a5ba75a672))).map Grid.toRows)
private def box30328_28_gram382_run0 : Option (Grid 12) := box30328_28_gram382_run0Rows.map Grid.ofRows
private theorem box30328_28_gram382_run0_eq : (box30328_28_gram381_left.bind (run row30328Orientation.signs 32 0x7063605263b865838653637265325310321063b886a031708073a85387533172a8b071b032a0a3b753b7b07380738753b37053b7b0736572b3a0a3b7a0b571a5b0736072b052a051a1b0b3a0b2a072a0a3b7a0b5b073b052a051a1b0b3a0b2a0a8b5a0b5b0a5ba75a672)) = box30328_28_gram382_run0 := by decide +kernel

private def box30328_28_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram382_run0.bind (run row30328Orientation.signs 21 0x7063605263b865838653637265325310321063b886a031708073a85387533172a8b071b032a0a3b753b7))).map Grid.toRows)
private def box30328_28_gram382_run32 : Option (Grid 12) := box30328_28_gram382_run32Rows.map Grid.ofRows
private theorem box30328_28_gram382_run32_eq : (box30328_28_gram382_run0.bind (run row30328Orientation.signs 21 0x7063605263b865838653637265325310321063b886a031708073a85387533172a8b071b032a0a3b753b7)) = box30328_28_gram382_run32 := by decide +kernel

private theorem box30328_28_gram382_run : box30328_28_gram381_left.bind (run row30328Orientation.signs 53 0x7063605263b865838653637265325310321063b886a031708073a85387533172a8b071b032a0a3b753b7b07380738753b37053b7b0736572b3a0a3b7a0b571a5b0736072b052a051a1b0b3a0b2a072a0a3b7a0b5b073b052a051a1b0b3a0b2a0a8b5a0b5b0a5ba75a672) = box30328_28_gram382_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x7063605263b865838653637265325310321063b886a031708073a85387533172a8b071b032a0a3b753b7b07380738753b37053b7b0736572b3a0a3b7a0b571a5b0736072b052a051a1b0b3a0b2a072a0a3b7a0b5b073b052a051a1b0b3a0b2a0a8b5a0b5b0a5ba75a672 box30328_28_gram382_run0_eq (box30328_28_gram382_run32_eq)

def box30328_28_gram382 : Tree 12 := .close 53 0x7063605263b865838653637265325310321063b886a031708073a85387533172a8b071b032a0a3b753b7b07380738753b37053b7b0736572b3a0a3b7a0b571a5b0736072b052a051a1b0b3a0b2a072a0a3b7a0b5b073b052a051a1b0b3a0b2a0a8b5a0b5b0a5ba75a672
private theorem box30328_28_gram382_checked : box30328_28_gram382.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram381_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram382_run (by decide +kernel)

private def box30328_28_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram381_right.bind (run row30328Orientation.signs 32 0x653263b8658386536372653286505320321063b853b786738073875363a26572b3706370317053b7b0a7a2b572b531726072b052a051b3a05310b2107210a3b731b7a0b765a7b3a7b0a7b1a571a5ba75a175b052b271a051b3a072a0))).map Grid.toRows)
private def box30328_28_gram383_run0 : Option (Grid 12) := box30328_28_gram383_run0Rows.map Grid.ofRows
private theorem box30328_28_gram383_run0_eq : (box30328_28_gram381_right.bind (run row30328Orientation.signs 32 0x653263b8658386536372653286505320321063b853b786738073875363a26572b3706370317053b7b0a7a2b572b531726072b052a051b3a05310b2107210a3b731b7a0b765a7b3a7b0a7b1a571a5ba75a175b052b271a051b3a072a0)) = box30328_28_gram383_run0 := by decide +kernel

private def box30328_28_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram383_run0.bind (run row30328Orientation.signs 14 0x653263b8658386536372653286505320321063b853b7867380738753))).map Grid.toRows)
private def box30328_28_gram383_run32 : Option (Grid 12) := box30328_28_gram383_run32Rows.map Grid.ofRows
private theorem box30328_28_gram383_run32_eq : (box30328_28_gram383_run0.bind (run row30328Orientation.signs 14 0x653263b8658386536372653286505320321063b853b7867380738753)) = box30328_28_gram383_run32 := by decide +kernel

private theorem box30328_28_gram383_run : box30328_28_gram381_right.bind (run row30328Orientation.signs 46 0x653263b8658386536372653286505320321063b853b786738073875363a26572b3706370317053b7b0a7a2b572b531726072b052a051b3a05310b2107210a3b731b7a0b765a7b3a7b0a7b1a571a5ba75a175b052b271a051b3a072a0) = box30328_28_gram383_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x653263b8658386536372653286505320321063b853b786738073875363a26572b3706370317053b7b0a7a2b572b531726072b052a051b3a05310b2107210a3b731b7a0b765a7b3a7b0a7b1a571a5ba75a175b052b271a051b3a072a0 box30328_28_gram383_run0_eq (box30328_28_gram383_run32_eq)

def box30328_28_gram383 : Tree 12 := .close 46 0x653263b8658386536372653286505320321063b853b786738073875363a26572b3706370317053b7b0a7a2b572b531726072b052a051b3a05310b2107210a3b731b7a0b765a7b3a7b0a7b1a571a5ba75a175b052b271a051b3a072a0
private theorem box30328_28_gram383_checked : box30328_28_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram381_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram383_run (by decide +kernel)

def box30328_28_gram381 : Tree 12 := .split 71 0x71a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072b052b271a051b3a072a032a071a5b073a372a172a072a051b3a072a032a071a5a372a172a072b052b271a05172a0327071a5a172a072a05172a071a5a172a072a05172a0a172a072a05172a071a5a172a072a05172a0a17271a5a172a07272a071203120a0736372a07232707230 5 7 (-158874691505272) box30328_28_gram382 box30328_28_gram383
private theorem box30328_28_gram381_checked : box30328_28_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram379_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram381_run box30328_28_gram381_left_eq box30328_28_gram381_right_eq box30328_28_gram382_checked box30328_28_gram383_checked

def box30328_28_gram379 : Tree 12 := .split 5 0x72a0a0b5b052a0512150 0 7 (107688636678228) box30328_28_gram380 box30328_28_gram381
private theorem box30328_28_gram379_checked : box30328_28_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram375_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram379_run box30328_28_gram379_left_eq box30328_28_gram379_right_eq box30328_28_gram380_checked box30328_28_gram381_checked

def box30328_28_gram375 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (130234429369519) box30328_28_gram376 box30328_28_gram379
private theorem box30328_28_gram375_checked : box30328_28_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram374_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram375_run box30328_28_gram375_left_eq box30328_28_gram375_right_eq box30328_28_gram376_checked box30328_28_gram379_checked

private def box30328_28_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram374_right.bind (run row30328Orientation.signs 32 0xa0b7b2a672b5a672b2a672b5a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a672b5a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a672b5a672b05272a0a0b7b2a6a672b05272a0b2a6a672a05172b5a0b5b052a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram384_run0 : Option (Grid 12) := box30328_28_gram384_run0Rows.map Grid.ofRows
private theorem box30328_28_gram384_run0_eq : (box30328_28_gram374_right.bind (run row30328Orientation.signs 32 0xa0b7b2a672b5a672b2a672b5a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a672b5a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a672b5a672b05272a0a0b7b2a6a672b05272a0b2a6a672a05172b5a0b5b052a1b5b2a5ba75)) = box30328_28_gram384_run0 := by decide +kernel

private def box30328_28_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram384_run0.bind (run row30328Orientation.signs 31 0xa0b7b2a672b5a672b2a672b5a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a672b5a672b05272a0b2a672b5))).map Grid.toRows)
private def box30328_28_gram384_run32 : Option (Grid 12) := box30328_28_gram384_run32Rows.map Grid.ofRows
private theorem box30328_28_gram384_run32_eq : (box30328_28_gram384_run0.bind (run row30328Orientation.signs 31 0xa0b7b2a672b5a672b2a672b5a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a672b5a672b05272a0b2a672b5)) = box30328_28_gram384_run32 := by decide +kernel

private theorem box30328_28_gram384_run : box30328_28_gram374_right.bind (run row30328Orientation.signs 63 0xa0b7b2a672b5a672b2a672b5a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a672b5a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a672b5a672b05272a0a0b7b2a6a672b05272a0b2a6a672a05172b5a0b5b052a1b5b2a5ba75) = box30328_28_gram384_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0xa0b7b2a672b5a672b2a672b5a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a672b5a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a672b5a672b05272a0a0b7b2a6a672b05272a0b2a6a672a05172b5a0b5b052a1b5b2a5ba75 box30328_28_gram384_run0_eq (box30328_28_gram384_run32_eq)

private def box30328_28_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram384_run32 0 0 0 5 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram384_left : Option (Grid 12) := box30328_28_gram384_leftRows.map Grid.ofRows
private theorem box30328_28_gram384_left_eq : splitChild? row30328Orientation.signs box30328_28_gram384_run32 0 0 0 5 (130234429369519) false = box30328_28_gram384_left := by decide +kernel

private def box30328_28_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram384_run32 0 0 0 5 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram384_right : Option (Grid 12) := box30328_28_gram384_rightRows.map Grid.ofRows
private theorem box30328_28_gram384_right_eq : splitChild? row30328Orientation.signs box30328_28_gram384_run32 0 0 0 5 (130234429369519) true = box30328_28_gram384_right := by decide +kernel

private def box30328_28_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram384_left.bind (run row30328Orientation.signs 14 0x50b7b0a770a5a075b052a051a120b210a0b7b0a7b052a0512150a120))).map Grid.toRows)
private def box30328_28_gram385_run0 : Option (Grid 12) := box30328_28_gram385_run0Rows.map Grid.ofRows
private theorem box30328_28_gram385_run0_eq : (box30328_28_gram384_left.bind (run row30328Orientation.signs 14 0x50b7b0a770a5a075b052a051a120b210a0b7b0a7b052a0512150a120)) = box30328_28_gram385_run0 := by decide +kernel

private theorem box30328_28_gram385_run : box30328_28_gram384_left.bind (run row30328Orientation.signs 14 0x50b7b0a770a5a075b052a051a120b210a0b7b0a7b052a0512150a120) = box30328_28_gram385_run0 :=
  box30328_28_gram385_run0_eq

def box30328_28_gram385 : Tree 12 := .close 14 0x50b7b0a770a5a075b052a051a120b210a0b7b0a7b052a0512150a120
private theorem box30328_28_gram385_checked : box30328_28_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram384_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram385_run (by decide +kernel)

private def box30328_28_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram384_right.bind (run row30328Orientation.signs 32 0x76507630652063b86587b387b3a586758765657360735382a372637260728732653272a032a082508230531063b853b731b782b680b6a2b5b3a5b275807386536572a3726372607272a032a0531063b853b7a0b7a2b572b58675b27587656572a3723172b05265b071b0b3a072a032a0b210a0b7b0a7a2b572b5b1a571a5a3726072b052a05172a032a0a370a1203120b210a0b7b3a7b0a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a02150))).map Grid.toRows)
private def box30328_28_gram386_run0 : Option (Grid 12) := box30328_28_gram386_run0Rows.map Grid.ofRows
private theorem box30328_28_gram386_run0_eq : (box30328_28_gram384_right.bind (run row30328Orientation.signs 32 0x76507630652063b86587b387b3a586758765657360735382a372637260728732653272a032a082508230531063b853b731b782b680b6a2b5b3a5b275807386536572a3726372607272a032a0531063b853b7a0b7a2b572b58675b27587656572a3723172b05265b071b0b3a072a032a0b210a0b7b0a7a2b572b5b1a571a5a3726072b052a05172a032a0a370a1203120b210a0b7b3a7b0a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a02150)) = box30328_28_gram386_run0 := by decide +kernel

private def box30328_28_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram386_run0.bind (run row30328Orientation.signs 32 0x76507630652063b86587b387b3a586758765657360735382a372637260728732653272a032a082508230531063b853b731b782b680b6a2b5b3a5b275807386536572a3726372607272a032a0531063b853b7a0b7a2b572b58675b27587656572a3723172b05265b071b0b3a072a032a0b210a0b7b0a7a2b572b5))).map Grid.toRows)
private def box30328_28_gram386_run32 : Option (Grid 12) := box30328_28_gram386_run32Rows.map Grid.ofRows
private theorem box30328_28_gram386_run32_eq : (box30328_28_gram386_run0.bind (run row30328Orientation.signs 32 0x76507630652063b86587b387b3a586758765657360735382a372637260728732653272a032a082508230531063b853b731b782b680b6a2b5b3a5b275807386536572a3726372607272a032a0531063b853b7a0b7a2b572b58675b27587656572a3723172b05265b071b0b3a072a032a0b210a0b7b0a7a2b572b5)) = box30328_28_gram386_run32 := by decide +kernel

private def box30328_28_gram386_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram386_run32.bind (run row30328Orientation.signs 29 0x76507630652063b86587b387b3a586758765657360735382a372637260728732653272a032a082508230531063b853b731b782b680b6a2b5b3a5))).map Grid.toRows)
private def box30328_28_gram386_run64 : Option (Grid 12) := box30328_28_gram386_run64Rows.map Grid.ofRows
private theorem box30328_28_gram386_run64_eq : (box30328_28_gram386_run32.bind (run row30328Orientation.signs 29 0x76507630652063b86587b387b3a586758765657360735382a372637260728732653272a032a082508230531063b853b731b782b680b6a2b5b3a5)) = box30328_28_gram386_run64 := by decide +kernel

private theorem box30328_28_gram386_run : box30328_28_gram384_right.bind (run row30328Orientation.signs 93 0x76507630652063b86587b387b3a586758765657360735382a372637260728732653272a032a082508230531063b853b731b782b680b6a2b5b3a5b275807386536572a3726372607272a032a0531063b853b7a0b7a2b572b58675b27587656572a3723172b05265b071b0b3a072a032a0b210a0b7b0a7a2b572b5b1a571a5a3726072b052a05172a032a0a370a1203120b210a0b7b3a7b0a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a02150) = box30328_28_gram386_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0x76507630652063b86587b387b3a586758765657360735382a372637260728732653272a032a082508230531063b853b731b782b680b6a2b5b3a5b275807386536572a3726372607272a032a0531063b853b7a0b7a2b572b58675b27587656572a3723172b05265b071b0b3a072a032a0b210a0b7b0a7a2b572b5b1a571a5a3726072b052a05172a032a0a370a1203120b210a0b7b3a7b0a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a02150 box30328_28_gram386_run0_eq (run_from_eq row30328Orientation.signs 32 29 0x76507630652063b86587b387b3a586758765657360735382a372637260728732653272a032a082508230531063b853b731b782b680b6a2b5b3a5b275807386536572a3726372607272a032a0531063b853b7a0b7a2b572b58675b27587656572a3723172b05265b071b0b3a072a032a0b210a0b7b0a7a2b572b5 box30328_28_gram386_run32_eq (box30328_28_gram386_run64_eq))

def box30328_28_gram386 : Tree 12 := .close 93 0x76507630652063b86587b387b3a586758765657360735382a372637260728732653272a032a082508230531063b853b731b782b680b6a2b5b3a5b275807386536572a3726372607272a032a0531063b853b7a0b7a2b572b58675b27587656572a3723172b05265b071b0b3a072a032a0b210a0b7b0a7a2b572b5b1a571a5a3726072b052a05172a032a0a370a1203120b210a0b7b3a7b0a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a02150
private theorem box30328_28_gram386_checked : box30328_28_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram384_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram386_run (by decide +kernel)

def box30328_28_gram384 : Tree 12 := .split 63 0xa0b7b2a672b5a672b2a672b5a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a672b5a672b05272a0b2a672b5a672a05172a0a120a0b7b2a672b5a672b052a05172a0a120a0b7b2a672b5a672b05272a0a0b7b2a6a672b05272a0b2a6a672a05172b5a0b5b052a1b5b2a5ba75 0 5 (130234429369519) box30328_28_gram385 box30328_28_gram386
private theorem box30328_28_gram384_checked : box30328_28_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram374_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram384_run box30328_28_gram384_left_eq box30328_28_gram384_right_eq box30328_28_gram385_checked box30328_28_gram386_checked

def box30328_28_gram374 : Tree 12 := .split 1 0x7230 5 7 (-148820689048518) box30328_28_gram375 box30328_28_gram384
private theorem box30328_28_gram374_checked : box30328_28_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram370_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram374_run box30328_28_gram374_left_eq box30328_28_gram374_right_eq box30328_28_gram375_checked box30328_28_gram384_checked

def box30328_28_gram370 : Tree 12 := .split 1 0x2150 0 7 (96415740332583) box30328_28_gram371 box30328_28_gram374
theorem box30328_28_gram370_checked : box30328_28_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram369_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram370_run box30328_28_gram370_left_eq box30328_28_gram370_right_eq box30328_28_gram371_checked box30328_28_gram374_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
