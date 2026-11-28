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
private def box30328_22_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram265_left.bind (run row30328Orientation.signs 7 0xa67272a0a0b5b0a5a0b5b0522150))).map Grid.toRows)
private def box30328_22_gram266_run0 : Option (Grid 12) := box30328_22_gram266_run0Rows.map Grid.ofRows
private theorem box30328_22_gram266_run0_eq : (box30328_22_gram265_left.bind (run row30328Orientation.signs 7 0xa67272a0a0b5b0a5a0b5b0522150)) = box30328_22_gram266_run0 := by decide +kernel

private theorem box30328_22_gram266_run : box30328_22_gram265_left.bind (run row30328Orientation.signs 7 0xa67272a0a0b5b0a5a0b5b0522150) = box30328_22_gram266_run0 :=
  box30328_22_gram266_run0_eq

private def box30328_22_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram266_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram266_left : Option (Grid 12) := box30328_22_gram266_leftRows.map Grid.ofRows
private theorem box30328_22_gram266_left_eq : splitChild? row30328Orientation.signs box30328_22_gram266_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram266_left := by decide +kernel

private def box30328_22_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram266_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram266_right : Option (Grid 12) := box30328_22_gram266_rightRows.map Grid.ofRows
private theorem box30328_22_gram266_right_eq : splitChild? row30328Orientation.signs box30328_22_gram266_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram266_right := by decide +kernel

private def box30328_22_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram266_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_22_gram267_run0 : Option (Grid 12) := box30328_22_gram267_run0Rows.map Grid.ofRows
private theorem box30328_22_gram267_run0_eq : (box30328_22_gram266_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_22_gram267_run0 := by decide +kernel

private theorem box30328_22_gram267_run : box30328_22_gram266_left.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_22_gram267_run0 :=
  box30328_22_gram267_run0_eq

private def box30328_22_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram267_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram267_left : Option (Grid 12) := box30328_22_gram267_leftRows.map Grid.ofRows
private theorem box30328_22_gram267_left_eq : splitChild? row30328Orientation.signs box30328_22_gram267_run0 0 0 0 7 (105357406632722) false = box30328_22_gram267_left := by decide +kernel

private def box30328_22_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram267_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram267_right : Option (Grid 12) := box30328_22_gram267_rightRows.map Grid.ofRows
private theorem box30328_22_gram267_right_eq : splitChild? row30328Orientation.signs box30328_22_gram267_run0 0 0 0 7 (105357406632722) true = box30328_22_gram267_right := by decide +kernel

private def box30328_22_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram267_left.bind (run row30328Orientation.signs 32 0x85628532657060b882b680b6658380738653825363725320321063b88675876582a38273a85387536572a37272a032a03170a8b753b731b7a2b571a5b275a372a0726072b071a051a1b0b3a072a032a0a3705320a0b7a2b572b571a5b275b052a051a1b071b03270b2107210a0b7b0a771a5b052a051b2a0a1203120a0b7b052b210b0a7a051a1b77120))).map Grid.toRows)
private def box30328_22_gram268_run0 : Option (Grid 12) := box30328_22_gram268_run0Rows.map Grid.ofRows
private theorem box30328_22_gram268_run0_eq : (box30328_22_gram267_left.bind (run row30328Orientation.signs 32 0x85628532657060b882b680b6658380738653825363725320321063b88675876582a38273a85387536572a37272a032a03170a8b753b731b7a2b571a5b275a372a0726072b071a051a1b0b3a072a032a0a3705320a0b7a2b572b571a5b275b052a051a1b071b03270b2107210a0b7b0a771a5b052a051b2a0a1203120a0b7b052b210b0a7a051a1b77120)) = box30328_22_gram268_run0 := by decide +kernel

private def box30328_22_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram268_run0.bind (run row30328Orientation.signs 32 0x85628532657060b882b680b6658380738653825363725320321063b88675876582a38273a85387536572a37272a032a03170a8b753b731b7a2b571a5b275a372a0726072b071a051a1b0))).map Grid.toRows)
private def box30328_22_gram268_run32 : Option (Grid 12) := box30328_22_gram268_run32Rows.map Grid.ofRows
private theorem box30328_22_gram268_run32_eq : (box30328_22_gram268_run0.bind (run row30328Orientation.signs 32 0x85628532657060b882b680b6658380738653825363725320321063b88675876582a38273a85387536572a37272a032a03170a8b753b731b7a2b571a5b275a372a0726072b071a051a1b0)) = box30328_22_gram268_run32 := by decide +kernel

private def box30328_22_gram268_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram268_run32.bind (run row30328Orientation.signs 5 0x85628532657060b882b6))).map Grid.toRows)
private def box30328_22_gram268_run64 : Option (Grid 12) := box30328_22_gram268_run64Rows.map Grid.ofRows
private theorem box30328_22_gram268_run64_eq : (box30328_22_gram268_run32.bind (run row30328Orientation.signs 5 0x85628532657060b882b6)) = box30328_22_gram268_run64 := by decide +kernel

private theorem box30328_22_gram268_run : box30328_22_gram267_left.bind (run row30328Orientation.signs 69 0x85628532657060b882b680b6658380738653825363725320321063b88675876582a38273a85387536572a37272a032a03170a8b753b731b7a2b571a5b275a372a0726072b071a051a1b0b3a072a032a0a3705320a0b7a2b572b571a5b275b052a051a1b071b03270b2107210a0b7b0a771a5b052a051b2a0a1203120a0b7b052b210b0a7a051a1b77120) = box30328_22_gram268_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x85628532657060b882b680b6658380738653825363725320321063b88675876582a38273a85387536572a37272a032a03170a8b753b731b7a2b571a5b275a372a0726072b071a051a1b0b3a072a032a0a3705320a0b7a2b572b571a5b275b052a051a1b071b03270b2107210a0b7b0a771a5b052a051b2a0a1203120a0b7b052b210b0a7a051a1b77120 box30328_22_gram268_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x85628532657060b882b680b6658380738653825363725320321063b88675876582a38273a85387536572a37272a032a03170a8b753b731b7a2b571a5b275a372a0726072b071a051a1b0 box30328_22_gram268_run32_eq (box30328_22_gram268_run64_eq))

def box30328_22_gram268 : Tree 12 := .close 69 0x85628532657060b882b680b6658380738653825363725320321063b88675876582a38273a85387536572a37272a032a03170a8b753b731b7a2b571a5b275a372a0726072b071a051a1b0b3a072a032a0a3705320a0b7a2b572b571a5b275b052a051a1b071b03270b2107210a0b7b0a771a5b052a051b2a0a1203120a0b7b052b210b0a7a051a1b77120
private theorem box30328_22_gram268_checked : box30328_22_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram267_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram268_run (by decide +kernel)

private def box30328_22_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram267_right.bind (run row30328Orientation.signs 32 0x71a5b052a051b2a0a120b073a072b3a072a0a372a072b052a051b2a072a03270a120a072b052a05172a0a120a072a05172a0a120a072b271a05172a0a120a072a05172a0a120a07272a0a07272a07120b0a7a0738073a0727230))).map Grid.toRows)
private def box30328_22_gram269_run0 : Option (Grid 12) := box30328_22_gram269_run0Rows.map Grid.ofRows
private theorem box30328_22_gram269_run0_eq : (box30328_22_gram267_right.bind (run row30328Orientation.signs 32 0x71a5b052a051b2a0a120b073a072b3a072a0a372a072b052a051b2a072a03270a120a072b052a05172a0a120a072a05172a0a120a072b271a05172a0a120a072a05172a0a120a07272a0a07272a07120b0a7a0738073a0727230)) = box30328_22_gram269_run0 := by decide +kernel

private def box30328_22_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram269_run0.bind (run row30328Orientation.signs 13 0x71a5b052a051b2a0a120b073a072b3a072a0a372a072b052a051))).map Grid.toRows)
private def box30328_22_gram269_run32 : Option (Grid 12) := box30328_22_gram269_run32Rows.map Grid.ofRows
private theorem box30328_22_gram269_run32_eq : (box30328_22_gram269_run0.bind (run row30328Orientation.signs 13 0x71a5b052a051b2a0a120b073a072b3a072a0a372a072b052a051)) = box30328_22_gram269_run32 := by decide +kernel

private theorem box30328_22_gram269_run : box30328_22_gram267_right.bind (run row30328Orientation.signs 45 0x71a5b052a051b2a0a120b073a072b3a072a0a372a072b052a051b2a072a03270a120a072b052a05172a0a120a072a05172a0a120a072b271a05172a0a120a072a05172a0a120a07272a0a07272a07120b0a7a0738073a0727230) = box30328_22_gram269_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x71a5b052a051b2a0a120b073a072b3a072a0a372a072b052a051b2a072a03270a120a072b052a05172a0a120a072a05172a0a120a072b271a05172a0a120a072a05172a0a120a07272a0a07272a07120b0a7a0738073a0727230 box30328_22_gram269_run0_eq (box30328_22_gram269_run32_eq)

private def box30328_22_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram269_run32 0 0 0 5 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram269_left : Option (Grid 12) := box30328_22_gram269_leftRows.map Grid.ofRows
private theorem box30328_22_gram269_left_eq : splitChild? row30328Orientation.signs box30328_22_gram269_run32 0 0 0 5 (128174959840615) false = box30328_22_gram269_left := by decide +kernel

private def box30328_22_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram269_run32 0 0 0 5 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram269_right : Option (Grid 12) := box30328_22_gram269_rightRows.map Grid.ofRows
private theorem box30328_22_gram269_right_eq : splitChild? row30328Orientation.signs box30328_22_gram269_run32 0 0 0 5 (128174959840615) true = box30328_22_gram269_right := by decide +kernel

private def box30328_22_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram269_left.bind (run row30328Orientation.signs 28 0x827686758753825365b0537082305320321053b76072b071b3a0317071a53172a072b052b271a0513270a12071203120721071a5a1722150))).map Grid.toRows)
private def box30328_22_gram270_run0 : Option (Grid 12) := box30328_22_gram270_run0Rows.map Grid.ofRows
private theorem box30328_22_gram270_run0_eq : (box30328_22_gram269_left.bind (run row30328Orientation.signs 28 0x827686758753825365b0537082305320321053b76072b071b3a0317071a53172a072b052b271a0513270a12071203120721071a5a1722150)) = box30328_22_gram270_run0 := by decide +kernel

private theorem box30328_22_gram270_run : box30328_22_gram269_left.bind (run row30328Orientation.signs 28 0x827686758753825365b0537082305320321053b76072b071b3a0317071a53172a072b052b271a0513270a12071203120721071a5a1722150) = box30328_22_gram270_run0 :=
  box30328_22_gram270_run0_eq

def box30328_22_gram270 : Tree 12 := .close 28 0x827686758753825365b0537082305320321053b76072b071b3a0317071a53172a072b052b271a0513270a12071203120721071a5a1722150
private theorem box30328_22_gram270_checked : box30328_22_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram269_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram270_run (by decide +kernel)

private def box30328_22_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram269_right.bind (run row30328Orientation.signs 32 0x652060b880b665838073876286a072a063b882b68673a8536372a0726072805272a0a8b78753a2538253a672a37282305310321053b7b073b3703170b0733172a072a051b3a07210a0b772b571a5a372a172b052b271b071a051327071203120721071a5b073a172b3a072a02150))).map Grid.toRows)
private def box30328_22_gram271_run0 : Option (Grid 12) := box30328_22_gram271_run0Rows.map Grid.ofRows
private theorem box30328_22_gram271_run0_eq : (box30328_22_gram269_right.bind (run row30328Orientation.signs 32 0x652060b880b665838073876286a072a063b882b68673a8536372a0726072805272a0a8b78753a2538253a672a37282305310321053b7b073b3703170b0733172a072a051b3a07210a0b772b571a5a372a172b052b271b071a051327071203120721071a5b073a172b3a072a02150)) = box30328_22_gram271_run0 := by decide +kernel

private def box30328_22_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram271_run0.bind (run row30328Orientation.signs 23 0x652060b880b665838073876286a072a063b882b68673a8536372a0726072805272a0a8b78753a2538253a672a372))).map Grid.toRows)
private def box30328_22_gram271_run32 : Option (Grid 12) := box30328_22_gram271_run32Rows.map Grid.ofRows
private theorem box30328_22_gram271_run32_eq : (box30328_22_gram271_run0.bind (run row30328Orientation.signs 23 0x652060b880b665838073876286a072a063b882b68673a8536372a0726072805272a0a8b78753a2538253a672a372)) = box30328_22_gram271_run32 := by decide +kernel

private theorem box30328_22_gram271_run : box30328_22_gram269_right.bind (run row30328Orientation.signs 55 0x652060b880b665838073876286a072a063b882b68673a8536372a0726072805272a0a8b78753a2538253a672a37282305310321053b7b073b3703170b0733172a072a051b3a07210a0b772b571a5a372a172b052b271b071a051327071203120721071a5b073a172b3a072a02150) = box30328_22_gram271_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x652060b880b665838073876286a072a063b882b68673a8536372a0726072805272a0a8b78753a2538253a672a37282305310321053b7b073b3703170b0733172a072a051b3a07210a0b772b571a5a372a172b052b271b071a051327071203120721071a5b073a172b3a072a02150 box30328_22_gram271_run0_eq (box30328_22_gram271_run32_eq)

def box30328_22_gram271 : Tree 12 := .close 55 0x652060b880b665838073876286a072a063b882b68673a8536372a0726072805272a0a8b78753a2538253a672a37282305310321053b7b073b3703170b0733172a072a051b3a07210a0b772b571a5a372a172b052b271b071a051327071203120721071a5b073a172b3a072a02150
private theorem box30328_22_gram271_checked : box30328_22_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram269_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram271_run (by decide +kernel)

def box30328_22_gram269 : Tree 12 := .split 45 0x71a5b052a051b2a0a120b073a072b3a072a0a372a072b052a051b2a072a03270a120a072b052a05172a0a120a072a05172a0a120a072b271a05172a0a120a072a05172a0a120a07272a0a07272a07120b0a7a0738073a0727230 0 5 (128174959840615) box30328_22_gram270 box30328_22_gram271
private theorem box30328_22_gram269_checked : box30328_22_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram267_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram269_run box30328_22_gram269_left_eq box30328_22_gram269_right_eq box30328_22_gram270_checked box30328_22_gram271_checked

def box30328_22_gram267 : Tree 12 := .split 3 0x71a5a1b5ba75 0 7 (105357406632722) box30328_22_gram268 box30328_22_gram269
private theorem box30328_22_gram267_checked : box30328_22_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram266_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram267_run box30328_22_gram267_left_eq box30328_22_gram267_right_eq box30328_22_gram268_checked box30328_22_gram269_checked

private def box30328_22_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram266_right.bind (run row30328Orientation.signs 32 0x60756583657263725372607275a072a032a05320321063b853b731b7a0b7a2b572b5b1a571a5b0a58675b275a1756572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6b052a6b7b2a6b0a5ba75))).map Grid.toRows)
private def box30328_22_gram272_run0 : Option (Grid 12) := box30328_22_gram272_run0Rows.map Grid.ofRows
private theorem box30328_22_gram272_run0_eq : (box30328_22_gram266_right.bind (run row30328Orientation.signs 32 0x60756583657263725372607275a072a032a05320321063b853b731b7a0b7a2b572b5b1a571a5b0a58675b275a1756572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6b052a6b7b2a6b0a5ba75)) = box30328_22_gram272_run0 := by decide +kernel

private def box30328_22_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram272_run0.bind (run row30328Orientation.signs 32 0x60756583657263725372607275a072a032a05320321063b853b731b7a0b7a2b572b5b1a571a5b0a58675b275a1756572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7))).map Grid.toRows)
private def box30328_22_gram272_run32 : Option (Grid 12) := box30328_22_gram272_run32Rows.map Grid.ofRows
private theorem box30328_22_gram272_run32_eq : (box30328_22_gram272_run0.bind (run row30328Orientation.signs 32 0x60756583657263725372607275a072a032a05320321063b853b731b7a0b7a2b572b5b1a571a5b0a58675b275a1756572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7)) = box30328_22_gram272_run32 := by decide +kernel

private def box30328_22_gram272_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram272_run32.bind (run row30328Orientation.signs 10 0x60756583657263725372607275a072a032a05320))).map Grid.toRows)
private def box30328_22_gram272_run64 : Option (Grid 12) := box30328_22_gram272_run64Rows.map Grid.ofRows
private theorem box30328_22_gram272_run64_eq : (box30328_22_gram272_run32.bind (run row30328Orientation.signs 10 0x60756583657263725372607275a072a032a05320)) = box30328_22_gram272_run64 := by decide +kernel

private theorem box30328_22_gram272_run : box30328_22_gram266_right.bind (run row30328Orientation.signs 74 0x60756583657263725372607275a072a032a05320321063b853b731b7a0b7a2b572b5b1a571a5b0a58675b275a1756572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6b052a6b7b2a6b0a5ba75) = box30328_22_gram272_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x60756583657263725372607275a072a032a05320321063b853b731b7a0b7a2b572b5b1a571a5b0a58675b275a1756572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6b052a6b7b2a6b0a5ba75 box30328_22_gram272_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x60756583657263725372607275a072a032a05320321063b853b731b7a0b7a2b572b5b1a571a5b0a58675b275a1756572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7 box30328_22_gram272_run32_eq (box30328_22_gram272_run64_eq))

def box30328_22_gram272 : Tree 12 := .close 74 0x60756583657263725372607275a072a032a05320321063b853b731b7a0b7a2b572b5b1a571a5b0a58675b275a1756572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6b052a6b7b2a6b0a5ba75
private theorem box30328_22_gram272_checked : box30328_22_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram266_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram272_run (by decide +kernel)

def box30328_22_gram266 : Tree 12 := .split 7 0xa67272a0a0b5b0a5a0b5b0522150 5 7 (-145365376474197) box30328_22_gram267 box30328_22_gram272
theorem box30328_22_gram266_checked : box30328_22_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram265_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram266_run box30328_22_gram266_left_eq box30328_22_gram266_right_eq box30328_22_gram267_checked box30328_22_gram272_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
