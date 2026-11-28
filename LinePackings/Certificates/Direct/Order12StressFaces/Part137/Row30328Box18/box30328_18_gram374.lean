module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram373_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_18_gram374_run0 : Option (Grid 12) := box30328_18_gram374_run0Rows.map Grid.ofRows
private theorem box30328_18_gram374_run0_eq : (box30328_18_gram373_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_18_gram374_run0 := by decide +kernel

private theorem box30328_18_gram374_run : box30328_18_gram373_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_18_gram374_run0 :=
  box30328_18_gram374_run0_eq

private def box30328_18_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram374_run0 0 0 0 5 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram374_left : Option (Grid 12) := box30328_18_gram374_leftRows.map Grid.ofRows
private theorem box30328_18_gram374_left_eq : splitChild? row30328Orientation.signs box30328_18_gram374_run0 0 0 0 5 (138304980232201) false = box30328_18_gram374_left := by decide +kernel

private def box30328_18_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram374_run0 0 0 0 5 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram374_right : Option (Grid 12) := box30328_18_gram374_rightRows.map Grid.ofRows
private theorem box30328_18_gram374_right_eq : splitChild? row30328Orientation.signs box30328_18_gram374_run0 0 0 0 5 (138304980232201) true = box30328_18_gram374_right := by decide +kernel

private def box30328_18_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram374_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_18_gram375_run0 : Option (Grid 12) := box30328_18_gram375_run0Rows.map Grid.ofRows
private theorem box30328_18_gram375_run0_eq : (box30328_18_gram374_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_18_gram375_run0 := by decide +kernel

private theorem box30328_18_gram375_run : box30328_18_gram374_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_18_gram375_run0 :=
  box30328_18_gram375_run0_eq

private def box30328_18_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram375_run0 0 0 0 7 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram375_left : Option (Grid 12) := box30328_18_gram375_leftRows.map Grid.ofRows
private theorem box30328_18_gram375_left_eq : splitChild? row30328Orientation.signs box30328_18_gram375_run0 0 0 0 7 (138304980232201) false = box30328_18_gram375_left := by decide +kernel

private def box30328_18_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram375_run0 0 0 0 7 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram375_right : Option (Grid 12) := box30328_18_gram375_rightRows.map Grid.ofRows
private theorem box30328_18_gram375_right_eq : splitChild? row30328Orientation.signs box30328_18_gram375_run0 0 0 0 7 (138304980232201) true = box30328_18_gram375_right := by decide +kernel

private def box30328_18_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram375_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_18_gram376_run0 : Option (Grid 12) := box30328_18_gram376_run0Rows.map Grid.ofRows
private theorem box30328_18_gram376_run0_eq : (box30328_18_gram375_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_18_gram376_run0 := by decide +kernel

private theorem box30328_18_gram376_run : box30328_18_gram375_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_18_gram376_run0 :=
  box30328_18_gram376_run0_eq

private def box30328_18_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram376_run0 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram376_left : Option (Grid 12) := box30328_18_gram376_leftRows.map Grid.ofRows
private theorem box30328_18_gram376_left_eq : splitChild? row30328Orientation.signs box30328_18_gram376_run0 0 0 5 7 (-185923450892641) false = box30328_18_gram376_left := by decide +kernel

private def box30328_18_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram376_run0 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram376_right : Option (Grid 12) := box30328_18_gram376_rightRows.map Grid.ofRows
private theorem box30328_18_gram376_right_eq : splitChild? row30328Orientation.signs box30328_18_gram376_run0 0 0 5 7 (-185923450892641) true = box30328_18_gram376_right := by decide +kernel

private def box30328_18_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram376_left.bind (run row30328Orientation.signs 32 0x80b6b07380736073706363708750763063b880b68653865063b865b065a0865065a2b052a6b06370b21053b7b0736372b0526052b271a051b3a071a5b0a5ba756572a372a172a072b052b2715370327072507150))).map Grid.toRows)
private def box30328_18_gram377_run0 : Option (Grid 12) := box30328_18_gram377_run0Rows.map Grid.ofRows
private theorem box30328_18_gram377_run0_eq : (box30328_18_gram376_left.bind (run row30328Orientation.signs 32 0x80b6b07380736073706363708750763063b880b68653865063b865b065a0865065a2b052a6b06370b21053b7b0736372b0526052b271a051b3a071a5b0a5ba756572a372a172a072b052b2715370327072507150)) = box30328_18_gram377_run0 := by decide +kernel

private def box30328_18_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram377_run0.bind (run row30328Orientation.signs 10 0x80b6b07380736073706363708750763063b880b6))).map Grid.toRows)
private def box30328_18_gram377_run32 : Option (Grid 12) := box30328_18_gram377_run32Rows.map Grid.ofRows
private theorem box30328_18_gram377_run32_eq : (box30328_18_gram377_run0.bind (run row30328Orientation.signs 10 0x80b6b07380736073706363708750763063b880b6)) = box30328_18_gram377_run32 := by decide +kernel

private theorem box30328_18_gram377_run : box30328_18_gram376_left.bind (run row30328Orientation.signs 42 0x80b6b07380736073706363708750763063b880b68653865063b865b065a0865065a2b052a6b06370b21053b7b0736372b0526052b271a051b3a071a5b0a5ba756572a372a172a072b052b2715370327072507150) = box30328_18_gram377_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x80b6b07380736073706363708750763063b880b68653865063b865b065a0865065a2b052a6b06370b21053b7b0736372b0526052b271a051b3a071a5b0a5ba756572a372a172a072b052b2715370327072507150 box30328_18_gram377_run0_eq (box30328_18_gram377_run32_eq)

def box30328_18_gram377 : Tree 12 := .close 42 0x80b6b07380736073706363708750763063b880b68653865063b865b065a0865065a2b052a6b06370b21053b7b0736372b0526052b271a051b3a071a5b0a5ba756572a372a172a072b052b2715370327072507150
private theorem box30328_18_gram377_checked : box30328_18_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram376_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram377_run (by decide +kernel)

private def box30328_18_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram376_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75))).map Grid.toRows)
private def box30328_18_gram378_run0 : Option (Grid 12) := box30328_18_gram378_run0Rows.map Grid.ofRows
private theorem box30328_18_gram378_run0_eq : (box30328_18_gram376_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75)) = box30328_18_gram378_run0 := by decide +kernel

private theorem box30328_18_gram378_run : box30328_18_gram376_right.bind (run row30328Orientation.signs 3 0xb2a5b0a5ba75) = box30328_18_gram378_run0 :=
  box30328_18_gram378_run0_eq

private def box30328_18_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram378_run0 0 0 0 5 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram378_left : Option (Grid 12) := box30328_18_gram378_leftRows.map Grid.ofRows
private theorem box30328_18_gram378_left_eq : splitChild? row30328Orientation.signs box30328_18_gram378_run0 0 0 0 5 (126806222895172) false = box30328_18_gram378_left := by decide +kernel

private def box30328_18_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram378_run0 0 0 0 5 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram378_right : Option (Grid 12) := box30328_18_gram378_rightRows.map Grid.ofRows
private theorem box30328_18_gram378_right_eq : splitChild? row30328Orientation.signs box30328_18_gram378_run0 0 0 0 5 (126806222895172) true = box30328_18_gram378_right := by decide +kernel

private def box30328_18_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram378_left.bind (run row30328Orientation.signs 32 0x63b88073875331726052a05186505310321072b571a5807387536572a17231726052b25071305310321053b772b571a5b073a1723172b3a0b2507130321072b571a5b0736572a372a1723172b3a032a0b25072b571a5b073a372a172a072a051a1b0b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a032a0b25072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150))).map Grid.toRows)
private def box30328_18_gram379_run0 : Option (Grid 12) := box30328_18_gram379_run0Rows.map Grid.ofRows
private theorem box30328_18_gram379_run0_eq : (box30328_18_gram378_left.bind (run row30328Orientation.signs 32 0x63b88073875331726052a05186505310321072b571a5807387536572a17231726052b25071305310321053b772b571a5b073a1723172b3a0b2507130321072b571a5b0736572a372a1723172b3a032a0b25072b571a5b073a372a172a072a051a1b0b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a032a0b25072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150)) = box30328_18_gram379_run0 := by decide +kernel

private def box30328_18_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram379_run0.bind (run row30328Orientation.signs 32 0x63b88073875331726052a05186505310321072b571a5807387536572a17231726052b25071305310321053b772b571a5b073a1723172b3a0b2507130321072b571a5b0736572a372a1723172b3a032a0b25072b571a5b073a372a172a072a051a1b0b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a032a0b25072b5a0b5b073a372b052))).map Grid.toRows)
private def box30328_18_gram379_run32 : Option (Grid 12) := box30328_18_gram379_run32Rows.map Grid.ofRows
private theorem box30328_18_gram379_run32_eq : (box30328_18_gram379_run0.bind (run row30328Orientation.signs 32 0x63b88073875331726052a05186505310321072b571a5807387536572a17231726052b25071305310321053b772b571a5b073a1723172b3a0b2507130321072b571a5b0736572a372a1723172b3a032a0b25072b571a5b073a372a172a072a051a1b0b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a032a0b25072b5a0b5b073a372b052)) = box30328_18_gram379_run32 := by decide +kernel

private def box30328_18_gram379_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram379_run32.bind (run row30328Orientation.signs 32 0x63b88073875331726052a05186505310321072b571a5807387536572a17231726052b25071305310321053b772b571a5b073a1723172b3a0b2507130321072b571a5b0736572))).map Grid.toRows)
private def box30328_18_gram379_run64 : Option (Grid 12) := box30328_18_gram379_run64Rows.map Grid.ofRows
private theorem box30328_18_gram379_run64_eq : (box30328_18_gram379_run32.bind (run row30328Orientation.signs 32 0x63b88073875331726052a05186505310321072b571a5807387536572a17231726052b25071305310321053b772b571a5b073a1723172b3a0b2507130321072b571a5b0736572)) = box30328_18_gram379_run64 := by decide +kernel

private def box30328_18_gram379_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram379_run64.bind (run row30328Orientation.signs 3 0x63b880738753))).map Grid.toRows)
private def box30328_18_gram379_run96 : Option (Grid 12) := box30328_18_gram379_run96Rows.map Grid.ofRows
private theorem box30328_18_gram379_run96_eq : (box30328_18_gram379_run64.bind (run row30328Orientation.signs 3 0x63b880738753)) = box30328_18_gram379_run96 := by decide +kernel

private theorem box30328_18_gram379_run : box30328_18_gram378_left.bind (run row30328Orientation.signs 99 0x63b88073875331726052a05186505310321072b571a5807387536572a17231726052b25071305310321053b772b571a5b073a1723172b3a0b2507130321072b571a5b0736572a372a1723172b3a032a0b25072b571a5b073a372a172a072a051a1b0b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a032a0b25072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150) = box30328_18_gram379_run96 :=
  run_from_eq row30328Orientation.signs 32 67 0x63b88073875331726052a05186505310321072b571a5807387536572a17231726052b25071305310321053b772b571a5b073a1723172b3a0b2507130321072b571a5b0736572a372a1723172b3a032a0b25072b571a5b073a372a172a072a051a1b0b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a032a0b25072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150 box30328_18_gram379_run0_eq (run_from_eq row30328Orientation.signs 32 35 0x63b88073875331726052a05186505310321072b571a5807387536572a17231726052b25071305310321053b772b571a5b073a1723172b3a0b2507130321072b571a5b0736572a372a1723172b3a032a0b25072b571a5b073a372a172a072a051a1b0b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a032a0b25072b5a0b5b073a372b052 box30328_18_gram379_run32_eq (run_from_eq row30328Orientation.signs 32 3 0x63b88073875331726052a05186505310321072b571a5807387536572a17231726052b25071305310321053b772b571a5b073a1723172b3a0b2507130321072b571a5b0736572 box30328_18_gram379_run64_eq (box30328_18_gram379_run96_eq)))

private def box30328_18_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram379_run96 0 0 0 7 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram379_left : Option (Grid 12) := box30328_18_gram379_leftRows.map Grid.ofRows
private theorem box30328_18_gram379_left_eq : splitChild? row30328Orientation.signs box30328_18_gram379_run96 0 0 0 7 (126806222895172) false = box30328_18_gram379_left := by decide +kernel

private def box30328_18_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram379_run96 0 0 0 7 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram379_right : Option (Grid 12) := box30328_18_gram379_rightRows.map Grid.ofRows
private theorem box30328_18_gram379_right_eq : splitChild? row30328Orientation.signs box30328_18_gram379_run96 0 0 0 7 (126806222895172) true = box30328_18_gram379_right := by decide +kernel

private def box30328_18_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram379_left.bind (run row30328Orientation.signs 26 0x763063b860b880b660b5b0656583865380536372605265b072a05320321063b86583b0736372a072607231708650712053103210))).map Grid.toRows)
private def box30328_18_gram380_run0 : Option (Grid 12) := box30328_18_gram380_run0Rows.map Grid.ofRows
private theorem box30328_18_gram380_run0_eq : (box30328_18_gram379_left.bind (run row30328Orientation.signs 26 0x763063b860b880b660b5b0656583865380536372605265b072a05320321063b86583b0736372a072607231708650712053103210)) = box30328_18_gram380_run0 := by decide +kernel

private theorem box30328_18_gram380_run : box30328_18_gram379_left.bind (run row30328Orientation.signs 26 0x763063b860b880b660b5b0656583865380536372605265b072a05320321063b86583b0736372a072607231708650712053103210) = box30328_18_gram380_run0 :=
  box30328_18_gram380_run0_eq

def box30328_18_gram380 : Tree 12 := .close 26 0x763063b860b880b660b5b0656583865380536372605265b072a05320321063b86583b0736372a072607231708650712053103210
private theorem box30328_18_gram380_checked : box30328_18_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram379_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram380_run (by decide +kernel)

private def box30328_18_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram379_right.bind (run row30328Orientation.signs 15 0x763063b860b880b6865380536372b05265b053203210b2a7317260727230))).map Grid.toRows)
private def box30328_18_gram381_run0 : Option (Grid 12) := box30328_18_gram381_run0Rows.map Grid.ofRows
private theorem box30328_18_gram381_run0_eq : (box30328_18_gram379_right.bind (run row30328Orientation.signs 15 0x763063b860b880b6865380536372b05265b053203210b2a7317260727230)) = box30328_18_gram381_run0 := by decide +kernel

private theorem box30328_18_gram381_run : box30328_18_gram379_right.bind (run row30328Orientation.signs 15 0x763063b860b880b6865380536372b05265b053203210b2a7317260727230) = box30328_18_gram381_run0 :=
  box30328_18_gram381_run0_eq

def box30328_18_gram381 : Tree 12 := .close 15 0x763063b860b880b6865380536372b05265b053203210b2a7317260727230
private theorem box30328_18_gram381_checked : box30328_18_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram379_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram381_run (by decide +kernel)

def box30328_18_gram379 : Tree 12 := .split 99 0x63b88073875331726052a05186505310321072b571a5807387536572a17231726052b25071305310321053b772b571a5b073a1723172b3a0b2507130321072b571a5b0736572a372a1723172b3a032a0b25072b571a5b073a372a172a072a051a1b0b3a0b25072b5a0b571a5b073a372b052a051a1b0b3a032a0b25072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a03270b21072b5a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a071203120a0b5a372b052327072502150 0 7 (126806222895172) box30328_18_gram380 box30328_18_gram381
private theorem box30328_18_gram379_checked : box30328_18_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram378_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram379_run box30328_18_gram379_left_eq box30328_18_gram379_right_eq box30328_18_gram380_checked box30328_18_gram381_checked

private def box30328_18_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram378_right.bind (run row30328Orientation.signs 27 0x8073875365a053b7a051a1b0b3a0a0b5b052a051a1b0b2a0a0b5b073a372b0526052b3a0b2a032a0a0b5b0a56572a372b05232707250))).map Grid.toRows)
private def box30328_18_gram382_run0 : Option (Grid 12) := box30328_18_gram382_run0Rows.map Grid.ofRows
private theorem box30328_18_gram382_run0_eq : (box30328_18_gram378_right.bind (run row30328Orientation.signs 27 0x8073875365a053b7a051a1b0b3a0a0b5b052a051a1b0b2a0a0b5b073a372b0526052b3a0b2a032a0a0b5b0a56572a372b05232707250)) = box30328_18_gram382_run0 := by decide +kernel

private theorem box30328_18_gram382_run : box30328_18_gram378_right.bind (run row30328Orientation.signs 27 0x8073875365a053b7a051a1b0b3a0a0b5b052a051a1b0b2a0a0b5b073a372b0526052b3a0b2a032a0a0b5b0a56572a372b05232707250) = box30328_18_gram382_run0 :=
  box30328_18_gram382_run0_eq

private def box30328_18_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram382_run0 0 0 0 7 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram382_left : Option (Grid 12) := box30328_18_gram382_leftRows.map Grid.ofRows
private theorem box30328_18_gram382_left_eq : splitChild? row30328Orientation.signs box30328_18_gram382_run0 0 0 0 7 (126806222895172) false = box30328_18_gram382_left := by decide +kernel

private def box30328_18_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram382_run0 0 0 0 7 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram382_right : Option (Grid 12) := box30328_18_gram382_rightRows.map Grid.ofRows
private theorem box30328_18_gram382_right_eq : splitChild? row30328Orientation.signs box30328_18_gram382_run0 0 0 0 7 (126806222895172) true = box30328_18_gram382_right := by decide +kernel

private def box30328_18_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram382_left.bind (run row30328Orientation.signs 22 0x7063605263b8658386536370865063b88073875365b065a086506052a6b065a053b7b0736572a07272a0b370))).map Grid.toRows)
private def box30328_18_gram383_run0 : Option (Grid 12) := box30328_18_gram383_run0Rows.map Grid.ofRows
private theorem box30328_18_gram383_run0_eq : (box30328_18_gram382_left.bind (run row30328Orientation.signs 22 0x7063605263b8658386536370865063b88073875365b065a086506052a6b065a053b7b0736572a07272a0b370)) = box30328_18_gram383_run0 := by decide +kernel

private theorem box30328_18_gram383_run : box30328_18_gram382_left.bind (run row30328Orientation.signs 22 0x7063605263b8658386536370865063b88073875365b065a086506052a6b065a053b7b0736572a07272a0b370) = box30328_18_gram383_run0 :=
  box30328_18_gram383_run0_eq

def box30328_18_gram383 : Tree 12 := .close 22 0x7063605263b8658386536370865063b88073875365b065a086506052a6b065a053b7b0736572a07272a0b370
private theorem box30328_18_gram383_checked : box30328_18_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram382_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram383_run (by decide +kernel)

private def box30328_18_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram382_right.bind (run row30328Orientation.signs 23 0x763063b88653605265b086a065a063b8a8b7b073a0738073a8538753a67265726372a07260725370865072507230))).map Grid.toRows)
private def box30328_18_gram384_run0 : Option (Grid 12) := box30328_18_gram384_run0Rows.map Grid.ofRows
private theorem box30328_18_gram384_run0_eq : (box30328_18_gram382_right.bind (run row30328Orientation.signs 23 0x763063b88653605265b086a065a063b8a8b7b073a0738073a8538753a67265726372a07260725370865072507230)) = box30328_18_gram384_run0 := by decide +kernel

private theorem box30328_18_gram384_run : box30328_18_gram382_right.bind (run row30328Orientation.signs 23 0x763063b88653605265b086a065a063b8a8b7b073a0738073a8538753a67265726372a07260725370865072507230) = box30328_18_gram384_run0 :=
  box30328_18_gram384_run0_eq

def box30328_18_gram384 : Tree 12 := .close 23 0x763063b88653605265b086a065a063b8a8b7b073a0738073a8538753a67265726372a07260725370865072507230
private theorem box30328_18_gram384_checked : box30328_18_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram382_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram384_run (by decide +kernel)

def box30328_18_gram382 : Tree 12 := .split 27 0x8073875365a053b7a051a1b0b3a0a0b5b052a051a1b0b2a0a0b5b073a372b0526052b3a0b2a032a0a0b5b0a56572a372b05232707250 0 7 (126806222895172) box30328_18_gram383 box30328_18_gram384
private theorem box30328_18_gram382_checked : box30328_18_gram382.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram378_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram382_run box30328_18_gram382_left_eq box30328_18_gram382_right_eq box30328_18_gram383_checked box30328_18_gram384_checked

def box30328_18_gram378 : Tree 12 := .split 3 0xb2a5b0a5ba75 0 5 (126806222895172) box30328_18_gram379 box30328_18_gram382
private theorem box30328_18_gram378_checked : box30328_18_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram376_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram378_run box30328_18_gram378_left_eq box30328_18_gram378_right_eq box30328_18_gram379_checked box30328_18_gram382_checked

def box30328_18_gram376 : Tree 12 := .split 2 0x63723270 5 7 (-185923450892641) box30328_18_gram377 box30328_18_gram378
private theorem box30328_18_gram376_checked : box30328_18_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram375_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram376_run box30328_18_gram376_left_eq box30328_18_gram376_right_eq box30328_18_gram377_checked box30328_18_gram378_checked

private def box30328_18_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram375_right.bind (run row30328Orientation.signs 30 0x63b886b086a0b3a063a0a850a83063b880b6b073b0526052b271b3a086507120b2a7b0a7b0a5a0738073a6726572a372a07260727152327072507230))).map Grid.toRows)
private def box30328_18_gram385_run0 : Option (Grid 12) := box30328_18_gram385_run0Rows.map Grid.ofRows
private theorem box30328_18_gram385_run0_eq : (box30328_18_gram375_right.bind (run row30328Orientation.signs 30 0x63b886b086a0b3a063a0a850a83063b880b6b073b0526052b271b3a086507120b2a7b0a7b0a5a0738073a6726572a372a07260727152327072507230)) = box30328_18_gram385_run0 := by decide +kernel

private theorem box30328_18_gram385_run : box30328_18_gram375_right.bind (run row30328Orientation.signs 30 0x63b886b086a0b3a063a0a850a83063b880b6b073b0526052b271b3a086507120b2a7b0a7b0a5a0738073a6726572a372a07260727152327072507230) = box30328_18_gram385_run0 :=
  box30328_18_gram385_run0_eq

def box30328_18_gram385 : Tree 12 := .close 30 0x63b886b086a0b3a063a0a850a83063b880b6b073b0526052b271b3a086507120b2a7b0a7b0a5a0738073a6726572a372a07260727152327072507230
private theorem box30328_18_gram385_checked : box30328_18_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram375_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram385_run (by decide +kernel)

def box30328_18_gram375 : Tree 12 := .split 1 0x2150 0 7 (138304980232201) box30328_18_gram376 box30328_18_gram385
private theorem box30328_18_gram375_checked : box30328_18_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram374_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram375_run box30328_18_gram375_left_eq box30328_18_gram375_right_eq box30328_18_gram376_checked box30328_18_gram385_checked

private def box30328_18_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram374_right.bind (run row30328Orientation.signs 3 0x637232707250))).map Grid.toRows)
private def box30328_18_gram386_run0 : Option (Grid 12) := box30328_18_gram386_run0Rows.map Grid.ofRows
private theorem box30328_18_gram386_run0_eq : (box30328_18_gram374_right.bind (run row30328Orientation.signs 3 0x637232707250)) = box30328_18_gram386_run0 := by decide +kernel

private theorem box30328_18_gram386_run : box30328_18_gram374_right.bind (run row30328Orientation.signs 3 0x637232707250) = box30328_18_gram386_run0 :=
  box30328_18_gram386_run0_eq

private def box30328_18_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram386_run0 0 0 0 7 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram386_left : Option (Grid 12) := box30328_18_gram386_leftRows.map Grid.ofRows
private theorem box30328_18_gram386_left_eq : splitChild? row30328Orientation.signs box30328_18_gram386_run0 0 0 0 7 (138304980232201) false = box30328_18_gram386_left := by decide +kernel

private def box30328_18_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram386_run0 0 0 0 7 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram386_right : Option (Grid 12) := box30328_18_gram386_rightRows.map Grid.ofRows
private theorem box30328_18_gram386_right_eq : splitChild? row30328Orientation.signs box30328_18_gram386_run0 0 0 0 7 (138304980232201) true = box30328_18_gram386_right := by decide +kernel

private def box30328_18_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram386_left.bind (run row30328Orientation.signs 6 0xa37232a0a0b5a372b0527250))).map Grid.toRows)
private def box30328_18_gram387_run0 : Option (Grid 12) := box30328_18_gram387_run0Rows.map Grid.ofRows
private theorem box30328_18_gram387_run0_eq : (box30328_18_gram386_left.bind (run row30328Orientation.signs 6 0xa37232a0a0b5a372b0527250)) = box30328_18_gram387_run0 := by decide +kernel

private theorem box30328_18_gram387_run : box30328_18_gram386_left.bind (run row30328Orientation.signs 6 0xa37232a0a0b5a372b0527250) = box30328_18_gram387_run0 :=
  box30328_18_gram387_run0_eq

private def box30328_18_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram387_run0 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram387_left : Option (Grid 12) := box30328_18_gram387_leftRows.map Grid.ofRows
private theorem box30328_18_gram387_left_eq : splitChild? row30328Orientation.signs box30328_18_gram387_run0 0 0 5 7 (-185923450892641) false = box30328_18_gram387_left := by decide +kernel

private def box30328_18_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram387_run0 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram387_right : Option (Grid 12) := box30328_18_gram387_rightRows.map Grid.ofRows
private theorem box30328_18_gram387_right_eq : splitChild? row30328Orientation.signs box30328_18_gram387_run0 0 0 5 7 (-185923450892641) true = box30328_18_gram387_right := by decide +kernel

private def box30328_18_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram387_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram388_run0 : Option (Grid 12) := box30328_18_gram388_run0Rows.map Grid.ofRows
private theorem box30328_18_gram388_run0_eq : (box30328_18_gram387_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram388_run0 := by decide +kernel

private theorem box30328_18_gram388_run : box30328_18_gram387_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram388_run0 :=
  box30328_18_gram388_run0_eq

def box30328_18_gram388 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram388_checked : box30328_18_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram387_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram388_run (by decide +kernel)

private def box30328_18_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram387_right.bind (run row30328Orientation.signs 15 0x53b7a6b0a1b0b3a0b2a0a0b5a372b0526052b2a032a0a0b5b0a5ba756572))).map Grid.toRows)
private def box30328_18_gram389_run0 : Option (Grid 12) := box30328_18_gram389_run0Rows.map Grid.ofRows
private theorem box30328_18_gram389_run0_eq : (box30328_18_gram387_right.bind (run row30328Orientation.signs 15 0x53b7a6b0a1b0b3a0b2a0a0b5a372b0526052b2a032a0a0b5b0a5ba756572)) = box30328_18_gram389_run0 := by decide +kernel

private theorem box30328_18_gram389_run : box30328_18_gram387_right.bind (run row30328Orientation.signs 15 0x53b7a6b0a1b0b3a0b2a0a0b5a372b0526052b2a032a0a0b5b0a5ba756572) = box30328_18_gram389_run0 :=
  box30328_18_gram389_run0_eq

private def box30328_18_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram389_run0 0 0 0 5 (149803737569230) false).map Grid.toRows)
private def box30328_18_gram389_left : Option (Grid 12) := box30328_18_gram389_leftRows.map Grid.ofRows
private theorem box30328_18_gram389_left_eq : splitChild? row30328Orientation.signs box30328_18_gram389_run0 0 0 0 5 (149803737569230) false = box30328_18_gram389_left := by decide +kernel

private def box30328_18_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram389_run0 0 0 0 5 (149803737569230) true).map Grid.toRows)
private def box30328_18_gram389_right : Option (Grid 12) := box30328_18_gram389_rightRows.map Grid.ofRows
private theorem box30328_18_gram389_right_eq : splitChild? row30328Orientation.signs box30328_18_gram389_run0 0 0 0 5 (149803737569230) true = box30328_18_gram389_right := by decide +kernel

private def box30328_18_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram389_left.bind (run row30328Orientation.signs 21 0x763063b860738653605263b865836370865063b865b065a08650a0b5b0a580738753b052a05165a05370))).map Grid.toRows)
private def box30328_18_gram390_run0 : Option (Grid 12) := box30328_18_gram390_run0Rows.map Grid.ofRows
private theorem box30328_18_gram390_run0_eq : (box30328_18_gram389_left.bind (run row30328Orientation.signs 21 0x763063b860738653605263b865836370865063b865b065a08650a0b5b0a580738753b052a05165a05370)) = box30328_18_gram390_run0 := by decide +kernel

private theorem box30328_18_gram390_run : box30328_18_gram389_left.bind (run row30328Orientation.signs 21 0x763063b860738653605263b865836370865063b865b065a08650a0b5b0a580738753b052a05165a05370) = box30328_18_gram390_run0 :=
  box30328_18_gram390_run0_eq

def box30328_18_gram390 : Tree 12 := .close 21 0x763063b860738653605263b865836370865063b865b065a08650a0b5b0a580738753b052a05165a05370
private theorem box30328_18_gram390_checked : box30328_18_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram389_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram390_run (by decide +kernel)

private def box30328_18_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram389_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram391_run0 : Option (Grid 12) := box30328_18_gram391_run0Rows.map Grid.ofRows
private theorem box30328_18_gram391_run0_eq : (box30328_18_gram389_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram391_run0 := by decide +kernel

private theorem box30328_18_gram391_run : box30328_18_gram389_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram391_run0 :=
  box30328_18_gram391_run0_eq

def box30328_18_gram391 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram391_checked : box30328_18_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram389_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram391_run (by decide +kernel)

def box30328_18_gram389 : Tree 12 := .split 15 0x53b7a6b0a1b0b3a0b2a0a0b5a372b0526052b2a032a0a0b5b0a5ba756572 0 5 (149803737569230) box30328_18_gram390 box30328_18_gram391
private theorem box30328_18_gram389_checked : box30328_18_gram389.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram387_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram389_run box30328_18_gram389_left_eq box30328_18_gram389_right_eq box30328_18_gram390_checked box30328_18_gram391_checked

def box30328_18_gram387 : Tree 12 := .split 6 0xa37232a0a0b5a372b0527250 5 7 (-185923450892641) box30328_18_gram388 box30328_18_gram389
private theorem box30328_18_gram387_checked : box30328_18_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram386_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram387_run box30328_18_gram387_left_eq box30328_18_gram387_right_eq box30328_18_gram388_checked box30328_18_gram389_checked

private def box30328_18_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram386_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram392_run0 : Option (Grid 12) := box30328_18_gram392_run0Rows.map Grid.ofRows
private theorem box30328_18_gram392_run0_eq : (box30328_18_gram386_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram392_run0 := by decide +kernel

private theorem box30328_18_gram392_run : box30328_18_gram386_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram392_run0 :=
  box30328_18_gram392_run0_eq

def box30328_18_gram392 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram392_checked : box30328_18_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram386_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram392_run (by decide +kernel)

def box30328_18_gram386 : Tree 12 := .split 3 0x637232707250 0 7 (138304980232201) box30328_18_gram387 box30328_18_gram392
private theorem box30328_18_gram386_checked : box30328_18_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram374_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram386_run box30328_18_gram386_left_eq box30328_18_gram386_right_eq box30328_18_gram387_checked box30328_18_gram392_checked

def box30328_18_gram374 : Tree 12 := .split 2 0xb2a5ba75 0 5 (138304980232201) box30328_18_gram375 box30328_18_gram386
theorem box30328_18_gram374_checked : box30328_18_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram373_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram374_run box30328_18_gram374_left_eq box30328_18_gram374_right_eq box30328_18_gram375_checked box30328_18_gram386_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
