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
private theorem box30328_24_gram294_run : box30328_24_gram293_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram293_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram293_left

private def box30328_24_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram293_left 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram294_left : Option (Grid 12) := box30328_24_gram294_leftRows.map Grid.ofRows
private theorem box30328_24_gram294_left_eq : splitChild? row30328Orientation.signs box30328_24_gram293_left 0 0 5 7 (-146494155052863) false = box30328_24_gram294_left := by decide +kernel

private def box30328_24_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram293_left 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram294_right : Option (Grid 12) := box30328_24_gram294_rightRows.map Grid.ofRows
private theorem box30328_24_gram294_right_eq : splitChild? row30328Orientation.signs box30328_24_gram293_left 0 0 5 7 (-146494155052863) true = box30328_24_gram294_right := by decide +kernel

private def box30328_24_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram294_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram295_run0 : Option (Grid 12) := box30328_24_gram295_run0Rows.map Grid.ofRows
private theorem box30328_24_gram295_run0_eq : (box30328_24_gram294_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_24_gram295_run0 := by decide +kernel

private theorem box30328_24_gram295_run : box30328_24_gram294_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_24_gram295_run0 :=
  box30328_24_gram295_run0_eq

private def box30328_24_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram295_run0 0 0 0 5 (151587809946824) false).map Grid.toRows)
private def box30328_24_gram295_left : Option (Grid 12) := box30328_24_gram295_leftRows.map Grid.ofRows
private theorem box30328_24_gram295_left_eq : splitChild? row30328Orientation.signs box30328_24_gram295_run0 0 0 0 5 (151587809946824) false = box30328_24_gram295_left := by decide +kernel

private def box30328_24_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram295_run0 0 0 0 5 (151587809946824) true).map Grid.toRows)
private def box30328_24_gram295_right : Option (Grid 12) := box30328_24_gram295_rightRows.map Grid.ofRows
private theorem box30328_24_gram295_right_eq : splitChild? row30328Orientation.signs box30328_24_gram295_run0 0 0 0 5 (151587809946824) true = box30328_24_gram295_right := by decide +kernel

private def box30328_24_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram295_left.bind (run row30328Orientation.signs 32 0x852082b680b6b265658380738653825365726372537260726052b07172a05310321063b831b7a2b5b1a5b275a1758765867382736572637271b072a032a0ba70b37031707120b31031b7a0b7b0a7a2b572b5b1a571a5b275a17587656572b052b271a05171b0b3a072a0ba70a370a150a0b772b5b052b271a05171b072a0a12071203120a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_24_gram296_run0 : Option (Grid 12) := box30328_24_gram296_run0Rows.map Grid.ofRows
private theorem box30328_24_gram296_run0_eq : (box30328_24_gram295_left.bind (run row30328Orientation.signs 32 0x852082b680b6b265658380738653825365726372537260726052b07172a05310321063b831b7a2b5b1a5b275a1758765867382736572637271b072a032a0ba70b37031707120b31031b7a0b7b0a7a2b572b5b1a571a5b275a17587656572b052b271a05171b0b3a072a0ba70a370a150a0b772b5b052b271a05171b072a0a12071203120a0b7b0a7b052a0512150)) = box30328_24_gram296_run0 := by decide +kernel

private def box30328_24_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram296_run0.bind (run row30328Orientation.signs 32 0x852082b680b6b265658380738653825365726372537260726052b07172a05310321063b831b7a2b5b1a5b275a1758765867382736572637271b072a032a0ba70b37031707120b31031b7a0b7b0a7))).map Grid.toRows)
private def box30328_24_gram296_run32 : Option (Grid 12) := box30328_24_gram296_run32Rows.map Grid.ofRows
private theorem box30328_24_gram296_run32_eq : (box30328_24_gram296_run0.bind (run row30328Orientation.signs 32 0x852082b680b6b265658380738653825365726372537260726052b07172a05310321063b831b7a2b5b1a5b275a1758765867382736572637271b072a032a0ba70b37031707120b31031b7a0b7b0a7)) = box30328_24_gram296_run32 := by decide +kernel

private def box30328_24_gram296_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram296_run32.bind (run row30328Orientation.signs 7 0x852082b680b6b265658380738653))).map Grid.toRows)
private def box30328_24_gram296_run64 : Option (Grid 12) := box30328_24_gram296_run64Rows.map Grid.ofRows
private theorem box30328_24_gram296_run64_eq : (box30328_24_gram296_run32.bind (run row30328Orientation.signs 7 0x852082b680b6b265658380738653)) = box30328_24_gram296_run64 := by decide +kernel

private theorem box30328_24_gram296_run : box30328_24_gram295_left.bind (run row30328Orientation.signs 71 0x852082b680b6b265658380738653825365726372537260726052b07172a05310321063b831b7a2b5b1a5b275a1758765867382736572637271b072a032a0ba70b37031707120b31031b7a0b7b0a7a2b572b5b1a571a5b275a17587656572b052b271a05171b0b3a072a0ba70a370a150a0b772b5b052b271a05171b072a0a12071203120a0b7b0a7b052a0512150) = box30328_24_gram296_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x852082b680b6b265658380738653825365726372537260726052b07172a05310321063b831b7a2b5b1a5b275a1758765867382736572637271b072a032a0ba70b37031707120b31031b7a0b7b0a7a2b572b5b1a571a5b275a17587656572b052b271a05171b0b3a072a0ba70a370a150a0b772b5b052b271a05171b072a0a12071203120a0b7b0a7b052a0512150 box30328_24_gram296_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x852082b680b6b265658380738653825365726372537260726052b07172a05310321063b831b7a2b5b1a5b275a1758765867382736572637271b072a032a0ba70b37031707120b31031b7a0b7b0a7 box30328_24_gram296_run32_eq (box30328_24_gram296_run64_eq))

def box30328_24_gram296 : Tree 12 := .close 71 0x852082b680b6b265658380738653825365726372537260726052b07172a05310321063b831b7a2b5b1a5b275a1758765867382736572637271b072a032a0ba70b37031707120b31031b7a0b7b0a7a2b572b5b1a571a5b275a17587656572b052b271a05171b0b3a072a0ba70a370a150a0b772b5b052b271a05171b072a0a12071203120a0b7b0a7b052a0512150
private theorem box30328_24_gram296_checked : box30328_24_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram295_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram296_run (by decide +kernel)

private def box30328_24_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram295_right.bind (run row30328Orientation.signs 32 0x819498729172817287628732763271b072a032a063b882b692a6a2b5b2758653825397a2a6726572a3726372a072b052b071a051a6b072a032a0ba70b310531063b831b7a2b5b1a5b275a17586738273a3726372a0726072b052b271b071a05171b072a032a0b3703170b31092a6a2b5b1a5b275a1758765a6726572a3723172a072b052b271b071a051a1b071b072a032a0a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b032707210a0b772b571a5a172b052b271b0717120721072b571a5a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_24_gram297_run0 : Option (Grid 12) := box30328_24_gram297_run0Rows.map Grid.ofRows
private theorem box30328_24_gram297_run0_eq : (box30328_24_gram295_right.bind (run row30328Orientation.signs 32 0x819498729172817287628732763271b072a032a063b882b692a6a2b5b2758653825397a2a6726572a3726372a072b052b071a051a6b072a032a0ba70b310531063b831b7a2b5b1a5b275a17586738273a3726372a0726072b052b271b071a05171b072a032a0b3703170b31092a6a2b5b1a5b275a1758765a6726572a3723172a072b052b271b071a051a1b071b072a032a0a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b032707210a0b772b571a5a172b052b271b0717120721072b571a5a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_24_gram297_run0 := by decide +kernel

private def box30328_24_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram297_run0.bind (run row30328Orientation.signs 32 0x819498729172817287628732763271b072a032a063b882b692a6a2b5b2758653825397a2a6726572a3726372a072b052b071a051a6b072a032a0ba70b310531063b831b7a2b5b1a5b275a17586738273a3726372a0726072b052b271b071a05171b072a032a0b3703170b31092a6a2b5b1a5b275a1758765a6726572a3723172a072b052b271b071a051a1b071b072a032a0a2b572b5b1a5))).map Grid.toRows)
private def box30328_24_gram297_run32 : Option (Grid 12) := box30328_24_gram297_run32Rows.map Grid.ofRows
private theorem box30328_24_gram297_run32_eq : (box30328_24_gram297_run0.bind (run row30328Orientation.signs 32 0x819498729172817287628732763271b072a032a063b882b692a6a2b5b2758653825397a2a6726572a3726372a072b052b071a051a6b072a032a0ba70b310531063b831b7a2b5b1a5b275a17586738273a3726372a0726072b052b271b071a05171b072a032a0b3703170b31092a6a2b5b1a5b275a1758765a6726572a3723172a072b052b271b071a051a1b071b072a032a0a2b572b5b1a5)) = box30328_24_gram297_run32 := by decide +kernel

private def box30328_24_gram297_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram297_run32.bind (run row30328Orientation.signs 32 0x819498729172817287628732763271b072a032a063b882b692a6a2b5b2758653825397a2a6726572a3726372a072b052b071a051a6b072a032a0ba70b310531063b831b7a2b5b1a5b275a17586738273a3726372a0726072))).map Grid.toRows)
private def box30328_24_gram297_run64 : Option (Grid 12) := box30328_24_gram297_run64Rows.map Grid.ofRows
private theorem box30328_24_gram297_run64_eq : (box30328_24_gram297_run32.bind (run row30328Orientation.signs 32 0x819498729172817287628732763271b072a032a063b882b692a6a2b5b2758653825397a2a6726572a3726372a072b052b071a051a6b072a032a0ba70b310531063b831b7a2b5b1a5b275a17586738273a3726372a0726072)) = box30328_24_gram297_run64 := by decide +kernel

private def box30328_24_gram297_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram297_run64.bind (run row30328Orientation.signs 12 0x819498729172817287628732763271b072a032a063b882b6))).map Grid.toRows)
private def box30328_24_gram297_run96 : Option (Grid 12) := box30328_24_gram297_run96Rows.map Grid.ofRows
private theorem box30328_24_gram297_run96_eq : (box30328_24_gram297_run64.bind (run row30328Orientation.signs 12 0x819498729172817287628732763271b072a032a063b882b6)) = box30328_24_gram297_run96 := by decide +kernel

private theorem box30328_24_gram297_run : box30328_24_gram295_right.bind (run row30328Orientation.signs 108 0x819498729172817287628732763271b072a032a063b882b692a6a2b5b2758653825397a2a6726572a3726372a072b052b071a051a6b072a032a0ba70b310531063b831b7a2b5b1a5b275a17586738273a3726372a0726072b052b271b071a05171b072a032a0b3703170b31092a6a2b5b1a5b275a1758765a6726572a3723172a072b052b271b071a051a1b071b072a032a0a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b032707210a0b772b571a5a172b052b271b0717120721072b571a5a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_24_gram297_run96 :=
  run_from_eq row30328Orientation.signs 32 76 0x819498729172817287628732763271b072a032a063b882b692a6a2b5b2758653825397a2a6726572a3726372a072b052b071a051a6b072a032a0ba70b310531063b831b7a2b5b1a5b275a17586738273a3726372a0726072b052b271b071a05171b072a032a0b3703170b31092a6a2b5b1a5b275a1758765a6726572a3723172a072b052b271b071a051a1b071b072a032a0a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b032707210a0b772b571a5a172b052b271b0717120721072b571a5a051a1b0b2a0a0b5b0a5b052a0512150 box30328_24_gram297_run0_eq (run_from_eq row30328Orientation.signs 32 44 0x819498729172817287628732763271b072a032a063b882b692a6a2b5b2758653825397a2a6726572a3726372a072b052b071a051a6b072a032a0ba70b310531063b831b7a2b5b1a5b275a17586738273a3726372a0726072b052b271b071a05171b072a032a0b3703170b31092a6a2b5b1a5b275a1758765a6726572a3723172a072b052b271b071a051a1b071b072a032a0a2b572b5b1a5 box30328_24_gram297_run32_eq (run_from_eq row30328Orientation.signs 32 12 0x819498729172817287628732763271b072a032a063b882b692a6a2b5b2758653825397a2a6726572a3726372a072b052b071a051a6b072a032a0ba70b310531063b831b7a2b5b1a5b275a17586738273a3726372a0726072 box30328_24_gram297_run64_eq (box30328_24_gram297_run96_eq)))

def box30328_24_gram297 : Tree 12 := .close 108 0x819498729172817287628732763271b072a032a063b882b692a6a2b5b2758653825397a2a6726572a3726372a072b052b071a051a6b072a032a0ba70b310531063b831b7a2b5b1a5b275a17586738273a3726372a0726072b052b271b071a05171b072a032a0b3703170b31092a6a2b5b1a5b275a1758765a6726572a3723172a072b052b271b071a051a1b071b072a032a0a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b032707210a0b772b571a5a172b052b271b0717120721072b571a5a051a1b0b2a0a0b5b0a5b052a0512150
private theorem box30328_24_gram297_checked : box30328_24_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram295_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram297_run (by decide +kernel)

def box30328_24_gram295 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (151587809946824) box30328_24_gram296 box30328_24_gram297
private theorem box30328_24_gram295_checked : box30328_24_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram294_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram295_run box30328_24_gram295_left_eq box30328_24_gram295_right_eq box30328_24_gram296_checked box30328_24_gram297_checked

private def box30328_24_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram294_right.bind (run row30328Orientation.signs 28 0x50b7b0a770a5a0755072a05172a0a120a0b7a2b572b5b275b052a051a1b072a0b210b0a7a051a120a0b772b5b052b2a6a051a6b7a1b5ba75))).map Grid.toRows)
private def box30328_24_gram298_run0 : Option (Grid 12) := box30328_24_gram298_run0Rows.map Grid.ofRows
private theorem box30328_24_gram298_run0_eq : (box30328_24_gram294_right.bind (run row30328Orientation.signs 28 0x50b7b0a770a5a0755072a05172a0a120a0b7a2b572b5b275b052a051a1b072a0b210b0a7a051a120a0b772b5b052b2a6a051a6b7a1b5ba75)) = box30328_24_gram298_run0 := by decide +kernel

private theorem box30328_24_gram298_run : box30328_24_gram294_right.bind (run row30328Orientation.signs 28 0x50b7b0a770a5a0755072a05172a0a120a0b7a2b572b5b275b052a051a1b072a0b210b0a7a051a120a0b772b5b052b2a6a051a6b7a1b5ba75) = box30328_24_gram298_run0 :=
  box30328_24_gram298_run0_eq

def box30328_24_gram298 : Tree 12 := .close 28 0x50b7b0a770a5a0755072a05172a0a120a0b7a2b572b5b275b052a051a1b072a0b210b0a7a051a120a0b772b5b052b2a6a051a6b7a1b5ba75
private theorem box30328_24_gram298_checked : box30328_24_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram294_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram298_run (by decide +kernel)

def box30328_24_gram294 : Tree 12 := .split 0 0x0 5 7 (-146494155052863) box30328_24_gram295 box30328_24_gram298
theorem box30328_24_gram294_checked : box30328_24_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram293_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram294_run box30328_24_gram294_left_eq box30328_24_gram294_right_eq box30328_24_gram295_checked box30328_24_gram298_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
