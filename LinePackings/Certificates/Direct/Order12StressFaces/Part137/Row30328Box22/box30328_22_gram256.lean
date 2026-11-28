module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_22_gram256_run : box30328_22_gram255_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram255_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram255_left

private def box30328_22_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram255_left 0 0 0 5 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram256_left : Option (Grid 12) := box30328_22_gram256_leftRows.map Grid.ofRows
private theorem box30328_22_gram256_left_eq : splitChild? row30328Orientation.signs box30328_22_gram255_left 0 0 0 5 (139583736444561) false = box30328_22_gram256_left := by decide +kernel

private def box30328_22_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram255_left 0 0 0 5 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram256_right : Option (Grid 12) := box30328_22_gram256_rightRows.map Grid.ofRows
private theorem box30328_22_gram256_right_eq : splitChild? row30328Orientation.signs box30328_22_gram255_left 0 0 0 5 (139583736444561) true = box30328_22_gram256_right := by decide +kernel

private def box30328_22_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram256_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_22_gram257_run0 : Option (Grid 12) := box30328_22_gram257_run0Rows.map Grid.ofRows
private theorem box30328_22_gram257_run0_eq : (box30328_22_gram256_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_22_gram257_run0 := by decide +kernel

private theorem box30328_22_gram257_run : box30328_22_gram256_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_22_gram257_run0 :=
  box30328_22_gram257_run0_eq

private def box30328_22_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram257_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram257_left : Option (Grid 12) := box30328_22_gram257_leftRows.map Grid.ofRows
private theorem box30328_22_gram257_left_eq : splitChild? row30328Orientation.signs box30328_22_gram257_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram257_left := by decide +kernel

private def box30328_22_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram257_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram257_right : Option (Grid 12) := box30328_22_gram257_rightRows.map Grid.ofRows
private theorem box30328_22_gram257_right_eq : splitChild? row30328Orientation.signs box30328_22_gram257_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram257_right := by decide +kernel

private def box30328_22_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram257_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram258_run0 : Option (Grid 12) := box30328_22_gram258_run0Rows.map Grid.ofRows
private theorem box30328_22_gram258_run0_eq : (box30328_22_gram257_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_22_gram258_run0 := by decide +kernel

private theorem box30328_22_gram258_run : box30328_22_gram257_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_22_gram258_run0 :=
  box30328_22_gram258_run0_eq

def box30328_22_gram258 : Tree 12 := .close 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_22_gram258_checked : box30328_22_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram257_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram258_run (by decide +kernel)

private def box30328_22_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram257_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75))).map Grid.toRows)
private def box30328_22_gram259_run0 : Option (Grid 12) := box30328_22_gram259_run0Rows.map Grid.ofRows
private theorem box30328_22_gram259_run0_eq : (box30328_22_gram257_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75)) = box30328_22_gram259_run0 := by decide +kernel

private theorem box30328_22_gram259_run : box30328_22_gram257_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75) = box30328_22_gram259_run0 :=
  box30328_22_gram259_run0_eq

def box30328_22_gram259 : Tree 12 := .close 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75
private theorem box30328_22_gram259_checked : box30328_22_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram257_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram259_run (by decide +kernel)

def box30328_22_gram257 : Tree 12 := .split 1 0x2150 5 7 (-145365376474197) box30328_22_gram258 box30328_22_gram259
private theorem box30328_22_gram257_checked : box30328_22_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram256_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram257_run box30328_22_gram257_left_eq box30328_22_gram257_right_eq box30328_22_gram258_checked box30328_22_gram259_checked

private def box30328_22_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram256_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_22_gram260_run0 : Option (Grid 12) := box30328_22_gram260_run0Rows.map Grid.ofRows
private theorem box30328_22_gram260_run0_eq : (box30328_22_gram256_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_22_gram260_run0 := by decide +kernel

private theorem box30328_22_gram260_run : box30328_22_gram256_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_22_gram260_run0 :=
  box30328_22_gram260_run0_eq

private def box30328_22_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram260_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram260_left : Option (Grid 12) := box30328_22_gram260_leftRows.map Grid.ofRows
private theorem box30328_22_gram260_left_eq : splitChild? row30328Orientation.signs box30328_22_gram260_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram260_left := by decide +kernel

private def box30328_22_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram260_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram260_right : Option (Grid 12) := box30328_22_gram260_rightRows.map Grid.ofRows
private theorem box30328_22_gram260_right_eq : splitChild? row30328Orientation.signs box30328_22_gram260_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram260_right := by decide +kernel

private def box30328_22_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram260_left.bind (run row30328Orientation.signs 12 0x72a0a07272a0a0b771a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram261_run0 : Option (Grid 12) := box30328_22_gram261_run0Rows.map Grid.ofRows
private theorem box30328_22_gram261_run0_eq : (box30328_22_gram260_left.bind (run row30328Orientation.signs 12 0x72a0a07272a0a0b771a5b052a051712072b5a1b5b2a5ba75)) = box30328_22_gram261_run0 := by decide +kernel

private theorem box30328_22_gram261_run : box30328_22_gram260_left.bind (run row30328Orientation.signs 12 0x72a0a07272a0a0b771a5b052a051712072b5a1b5b2a5ba75) = box30328_22_gram261_run0 :=
  box30328_22_gram261_run0_eq

private def box30328_22_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram261_run0 0 0 0 5 (150992513048507) false).map Grid.toRows)
private def box30328_22_gram261_left : Option (Grid 12) := box30328_22_gram261_leftRows.map Grid.ofRows
private theorem box30328_22_gram261_left_eq : splitChild? row30328Orientation.signs box30328_22_gram261_run0 0 0 0 5 (150992513048507) false = box30328_22_gram261_left := by decide +kernel

private def box30328_22_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram261_run0 0 0 0 5 (150992513048507) true).map Grid.toRows)
private def box30328_22_gram261_right : Option (Grid 12) := box30328_22_gram261_rightRows.map Grid.ofRows
private theorem box30328_22_gram261_right_eq : splitChild? row30328Orientation.signs box30328_22_gram261_run0 0 0 0 5 (150992513048507) true = box30328_22_gram261_right := by decide +kernel

private def box30328_22_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram261_left.bind (run row30328Orientation.signs 32 0x60856075658380738653657263725372705176b071b072a032a0531063b831b7a2b572b5b1a571a58675b275a17587656572a372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a370a270b170a0b7b0a772b571a5b052b271a05171b072a0a1207120a0b7b0a7b052b271a0512150))).map Grid.toRows)
private def box30328_22_gram262_run0 : Option (Grid 12) := box30328_22_gram262_run0Rows.map Grid.ofRows
private theorem box30328_22_gram262_run0_eq : (box30328_22_gram261_left.bind (run row30328Orientation.signs 32 0x60856075658380738653657263725372705176b071b072a032a0531063b831b7a2b572b5b1a571a58675b275a17587656572a372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a370a270b170a0b7b0a772b571a5b052b271a05171b072a0a1207120a0b7b0a7b052b271a0512150)) = box30328_22_gram262_run0 := by decide +kernel

private def box30328_22_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram262_run0.bind (run row30328Orientation.signs 26 0x60856075658380738653657263725372705176b071b072a032a0531063b831b7a2b572b5b1a571a58675b275a17587656572a372))).map Grid.toRows)
private def box30328_22_gram262_run32 : Option (Grid 12) := box30328_22_gram262_run32Rows.map Grid.ofRows
private theorem box30328_22_gram262_run32_eq : (box30328_22_gram262_run0.bind (run row30328Orientation.signs 26 0x60856075658380738653657263725372705176b071b072a032a0531063b831b7a2b572b5b1a571a58675b275a17587656572a372)) = box30328_22_gram262_run32 := by decide +kernel

private theorem box30328_22_gram262_run : box30328_22_gram261_left.bind (run row30328Orientation.signs 58 0x60856075658380738653657263725372705176b071b072a032a0531063b831b7a2b572b5b1a571a58675b275a17587656572a372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a370a270b170a0b7b0a772b571a5b052b271a05171b072a0a1207120a0b7b0a7b052b271a0512150) = box30328_22_gram262_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x60856075658380738653657263725372705176b071b072a032a0531063b831b7a2b572b5b1a571a58675b275a17587656572a372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a370a270b170a0b7b0a772b571a5b052b271a05171b072a0a1207120a0b7b0a7b052b271a0512150 box30328_22_gram262_run0_eq (box30328_22_gram262_run32_eq)

def box30328_22_gram262 : Tree 12 := .close 58 0x60856075658380738653657263725372705176b071b072a032a0531063b831b7a2b572b5b1a571a58675b275a17587656572a372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a370a270b170a0b7b0a772b571a5b052b271a05171b072a0a1207120a0b7b0a7b052b271a0512150
private theorem box30328_22_gram262_checked : box30328_22_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram261_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram262_run (by decide +kernel)

private def box30328_22_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram261_right.bind (run row30328Orientation.signs 32 0x81767685819461949184658386535382987263729172817261728732653271b064a072a032a0a480a830531063b881b731b782b680b692a6a2b5b2758765867382738073a85397a2a6726572a37263725372b071a0514051a6b0a1b072a032a0ba70b3703170b310531063b892a6a2b5b1a58675b275a1758765a6726572a3723172a0726072b05254b1b271b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b032707210a0b772b571a5b0a5a172b052b271a051a1b07120721072b5a0b571a5b0a5a172b052b271a0512150))).map Grid.toRows)
private def box30328_22_gram263_run0 : Option (Grid 12) := box30328_22_gram263_run0Rows.map Grid.ofRows
private theorem box30328_22_gram263_run0_eq : (box30328_22_gram261_right.bind (run row30328Orientation.signs 32 0x81767685819461949184658386535382987263729172817261728732653271b064a072a032a0a480a830531063b881b731b782b680b692a6a2b5b2758765867382738073a85397a2a6726572a37263725372b071a0514051a6b0a1b072a032a0ba70b3703170b310531063b892a6a2b5b1a58675b275a1758765a6726572a3723172a0726072b05254b1b271b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b032707210a0b772b571a5b0a5a172b052b271a051a1b07120721072b5a0b571a5b0a5a172b052b271a0512150)) = box30328_22_gram263_run0 := by decide +kernel

private def box30328_22_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram263_run0.bind (run row30328Orientation.signs 32 0x81767685819461949184658386535382987263729172817261728732653271b064a072a032a0a480a830531063b881b731b782b680b692a6a2b5b2758765867382738073a85397a2a6726572a37263725372b071a0514051a6b0a1b072a032a0ba70b3703170b310531063b892a6a2b5b1a58675b275a1758765a6726572a3723172a0726072b05254b1b271b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5))).map Grid.toRows)
private def box30328_22_gram263_run32 : Option (Grid 12) := box30328_22_gram263_run32Rows.map Grid.ofRows
private theorem box30328_22_gram263_run32_eq : (box30328_22_gram263_run0.bind (run row30328Orientation.signs 32 0x81767685819461949184658386535382987263729172817261728732653271b064a072a032a0a480a830531063b881b731b782b680b692a6a2b5b2758765867382738073a85397a2a6726572a37263725372b071a0514051a6b0a1b072a032a0ba70b3703170b310531063b892a6a2b5b1a58675b275a1758765a6726572a3723172a0726072b05254b1b271b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5)) = box30328_22_gram263_run32 := by decide +kernel

private def box30328_22_gram263_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram263_run32.bind (run row30328Orientation.signs 32 0x81767685819461949184658386535382987263729172817261728732653271b064a072a032a0a480a830531063b881b731b782b680b692a6a2b5b2758765867382738073a85397a2a6726572a37263725372b071a0514051a6b0a1b072a032a0ba70b370))).map Grid.toRows)
private def box30328_22_gram263_run64 : Option (Grid 12) := box30328_22_gram263_run64Rows.map Grid.ofRows
private theorem box30328_22_gram263_run64_eq : (box30328_22_gram263_run32.bind (run row30328Orientation.signs 32 0x81767685819461949184658386535382987263729172817261728732653271b064a072a032a0a480a830531063b881b731b782b680b692a6a2b5b2758765867382738073a85397a2a6726572a37263725372b071a0514051a6b0a1b072a032a0ba70b370)) = box30328_22_gram263_run64 := by decide +kernel

private def box30328_22_gram263_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram263_run64.bind (run row30328Orientation.signs 18 0x81767685819461949184658386535382987263729172817261728732653271b064a072a0))).map Grid.toRows)
private def box30328_22_gram263_run96 : Option (Grid 12) := box30328_22_gram263_run96Rows.map Grid.ofRows
private theorem box30328_22_gram263_run96_eq : (box30328_22_gram263_run64.bind (run row30328Orientation.signs 18 0x81767685819461949184658386535382987263729172817261728732653271b064a072a0)) = box30328_22_gram263_run96 := by decide +kernel

private theorem box30328_22_gram263_run : box30328_22_gram261_right.bind (run row30328Orientation.signs 114 0x81767685819461949184658386535382987263729172817261728732653271b064a072a032a0a480a830531063b881b731b782b680b692a6a2b5b2758765867382738073a85397a2a6726572a37263725372b071a0514051a6b0a1b072a032a0ba70b3703170b310531063b892a6a2b5b1a58675b275a1758765a6726572a3723172a0726072b05254b1b271b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b032707210a0b772b571a5b0a5a172b052b271a051a1b07120721072b5a0b571a5b0a5a172b052b271a0512150) = box30328_22_gram263_run96 :=
  run_from_eq row30328Orientation.signs 32 82 0x81767685819461949184658386535382987263729172817261728732653271b064a072a032a0a480a830531063b881b731b782b680b692a6a2b5b2758765867382738073a85397a2a6726572a37263725372b071a0514051a6b0a1b072a032a0ba70b3703170b310531063b892a6a2b5b1a58675b275a1758765a6726572a3723172a0726072b05254b1b271b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b032707210a0b772b571a5b0a5a172b052b271a051a1b07120721072b5a0b571a5b0a5a172b052b271a0512150 box30328_22_gram263_run0_eq (run_from_eq row30328Orientation.signs 32 50 0x81767685819461949184658386535382987263729172817261728732653271b064a072a032a0a480a830531063b881b731b782b680b692a6a2b5b2758765867382738073a85397a2a6726572a37263725372b071a0514051a6b0a1b072a032a0ba70b3703170b310531063b892a6a2b5b1a58675b275a1758765a6726572a3723172a0726072b05254b1b271b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5 box30328_22_gram263_run32_eq (run_from_eq row30328Orientation.signs 32 18 0x81767685819461949184658386535382987263729172817261728732653271b064a072a032a0a480a830531063b881b731b782b680b692a6a2b5b2758765867382738073a85397a2a6726572a37263725372b071a0514051a6b0a1b072a032a0ba70b370 box30328_22_gram263_run64_eq (box30328_22_gram263_run96_eq)))

def box30328_22_gram263 : Tree 12 := .close 114 0x81767685819461949184658386535382987263729172817261728732653271b064a072a032a0a480a830531063b881b731b782b680b692a6a2b5b2758765867382738073a85397a2a6726572a37263725372b071a0514051a6b0a1b072a032a0ba70b3703170b310531063b892a6a2b5b1a58675b275a1758765a6726572a3723172a0726072b05254b1b271b071a051a1b071b0b3a072a032a0ba70a2b572b5b1a571a5b275a175a372a072b052b271b071a051a1b071b032707210a0b772b571a5b0a5a172b052b271a051a1b07120721072b5a0b571a5b0a5a172b052b271a0512150
private theorem box30328_22_gram263_checked : box30328_22_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram261_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram263_run (by decide +kernel)

def box30328_22_gram261 : Tree 12 := .split 12 0x72a0a07272a0a0b771a5b052a051712072b5a1b5b2a5ba75 0 5 (150992513048507) box30328_22_gram262 box30328_22_gram263
private theorem box30328_22_gram261_checked : box30328_22_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram260_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram261_run box30328_22_gram261_left_eq box30328_22_gram261_right_eq box30328_22_gram262_checked box30328_22_gram263_checked

private def box30328_22_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram260_right.bind (run row30328Orientation.signs 22 0x7150712050b7b0a772b570b571a5b075b052a051a1b0b210b0a7a051a120a0b7b052b2a6a051a6b7a1b5ba75))).map Grid.toRows)
private def box30328_22_gram264_run0 : Option (Grid 12) := box30328_22_gram264_run0Rows.map Grid.ofRows
private theorem box30328_22_gram264_run0_eq : (box30328_22_gram260_right.bind (run row30328Orientation.signs 22 0x7150712050b7b0a772b570b571a5b075b052a051a1b0b210b0a7a051a120a0b7b052b2a6a051a6b7a1b5ba75)) = box30328_22_gram264_run0 := by decide +kernel

private theorem box30328_22_gram264_run : box30328_22_gram260_right.bind (run row30328Orientation.signs 22 0x7150712050b7b0a772b570b571a5b075b052a051a1b0b210b0a7a051a120a0b7b052b2a6a051a6b7a1b5ba75) = box30328_22_gram264_run0 :=
  box30328_22_gram264_run0_eq

def box30328_22_gram264 : Tree 12 := .close 22 0x7150712050b7b0a772b570b571a5b075b052a051a1b0b210b0a7a051a120a0b7b052b2a6a051a6b7a1b5ba75
private theorem box30328_22_gram264_checked : box30328_22_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram260_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram264_run (by decide +kernel)

def box30328_22_gram260 : Tree 12 := .split 1 0x2150 5 7 (-145365376474197) box30328_22_gram261 box30328_22_gram264
private theorem box30328_22_gram260_checked : box30328_22_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram256_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram260_run box30328_22_gram260_left_eq box30328_22_gram260_right_eq box30328_22_gram261_checked box30328_22_gram264_checked

def box30328_22_gram256 : Tree 12 := .split 0 0x0 0 5 (139583736444561) box30328_22_gram257 box30328_22_gram260
theorem box30328_22_gram256_checked : box30328_22_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram255_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram256_run box30328_22_gram256_left_eq box30328_22_gram256_right_eq box30328_22_gram257_checked box30328_22_gram260_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
