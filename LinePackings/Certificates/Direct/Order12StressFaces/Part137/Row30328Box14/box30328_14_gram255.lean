module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_14_gram255_run : box30328_14_gram254_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram254_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram254_left

private def box30328_14_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram254_left 0 0 0 7 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram255_left : Option (Grid 12) := box30328_14_gram255_leftRows.map Grid.ofRows
private theorem box30328_14_gram255_left_eq : splitChild? row30328Orientation.signs box30328_14_gram254_left 0 0 0 7 (90676120585678) false = box30328_14_gram255_left := by decide +kernel

private def box30328_14_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram254_left 0 0 0 7 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram255_right : Option (Grid 12) := box30328_14_gram255_rightRows.map Grid.ofRows
private theorem box30328_14_gram255_right_eq : splitChild? row30328Orientation.signs box30328_14_gram254_left 0 0 0 7 (90676120585678) true = box30328_14_gram255_right := by decide +kernel

private theorem box30328_14_gram256_run : box30328_14_gram255_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram255_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram255_left

private def box30328_14_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram255_left 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram256_left : Option (Grid 12) := box30328_14_gram256_leftRows.map Grid.ofRows
private theorem box30328_14_gram256_left_eq : splitChild? row30328Orientation.signs box30328_14_gram255_left 0 0 5 7 (-141073294250229) false = box30328_14_gram256_left := by decide +kernel

private def box30328_14_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram255_left 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram256_right : Option (Grid 12) := box30328_14_gram256_rightRows.map Grid.ofRows
private theorem box30328_14_gram256_right_eq : splitChild? row30328Orientation.signs box30328_14_gram255_left 0 0 5 7 (-141073294250229) true = box30328_14_gram256_right := by decide +kernel

private def box30328_14_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram256_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_14_gram257_run0 : Option (Grid 12) := box30328_14_gram257_run0Rows.map Grid.ofRows
private theorem box30328_14_gram257_run0_eq : (box30328_14_gram256_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_14_gram257_run0 := by decide +kernel

private theorem box30328_14_gram257_run : box30328_14_gram256_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_14_gram257_run0 :=
  box30328_14_gram257_run0_eq

private def box30328_14_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram257_run0 0 0 0 5 (171793892884059) false).map Grid.toRows)
private def box30328_14_gram257_left : Option (Grid 12) := box30328_14_gram257_leftRows.map Grid.ofRows
private theorem box30328_14_gram257_left_eq : splitChild? row30328Orientation.signs box30328_14_gram257_run0 0 0 0 5 (171793892884059) false = box30328_14_gram257_left := by decide +kernel

private def box30328_14_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram257_run0 0 0 0 5 (171793892884059) true).map Grid.toRows)
private def box30328_14_gram257_right : Option (Grid 12) := box30328_14_gram257_rightRows.map Grid.ofRows
private theorem box30328_14_gram257_right_eq : splitChild? row30328Orientation.signs box30328_14_gram257_run0 0 0 0 5 (171793892884059) true = box30328_14_gram257_right := by decide +kernel

private def box30328_14_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram257_left.bind (run row30328Orientation.signs 32 0x856386535382637276328532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a3726372a172a0726072b052b271a05171b072a032a0b3703170b310531063b8a8b7a2b5b1a586758765b3a26572a372a1723172b271b071a051a1b03270652071207210a0b772b571a5a1726072b052b271b0717120721072b571a5b0a5a1b2b2a1a0512150))).map Grid.toRows)
private def box30328_14_gram258_run0 : Option (Grid 12) := box30328_14_gram258_run0Rows.map Grid.ofRows
private theorem box30328_14_gram258_run0_eq : (box30328_14_gram257_left.bind (run row30328Orientation.signs 32 0x856386535382637276328532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a3726372a172a0726072b052b271a05171b072a032a0b3703170b310531063b8a8b7a2b5b1a586758765b3a26572a372a1723172b271b071a051a1b03270652071207210a0b772b571a5a1726072b052b271b0717120721072b571a5b0a5a1b2b2a1a0512150)) = box30328_14_gram258_run0 := by decide +kernel

private def box30328_14_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram258_run0.bind (run row30328Orientation.signs 32 0x856386535382637276328532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a3726372a172a0726072b052b271a05171b072a032a0b3703170b310531063b8a8b7a2b5b1a5))).map Grid.toRows)
private def box30328_14_gram258_run32 : Option (Grid 12) := box30328_14_gram258_run32Rows.map Grid.ofRows
private theorem box30328_14_gram258_run32_eq : (box30328_14_gram258_run0.bind (run row30328Orientation.signs 32 0x856386535382637276328532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a3726372a172a0726072b052b271a05171b072a032a0b3703170b310531063b8a8b7a2b5b1a5)) = box30328_14_gram258_run32 := by decide +kernel

private def box30328_14_gram258_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram258_run32.bind (run row30328Orientation.signs 6 0x856386535382637276328532))).map Grid.toRows)
private def box30328_14_gram258_run64 : Option (Grid 12) := box30328_14_gram258_run64Rows.map Grid.ofRows
private theorem box30328_14_gram258_run64_eq : (box30328_14_gram258_run32.bind (run row30328Orientation.signs 6 0x856386535382637276328532)) = box30328_14_gram258_run64 := by decide +kernel

private theorem box30328_14_gram258_run : box30328_14_gram257_left.bind (run row30328Orientation.signs 70 0x856386535382637276328532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a3726372a172a0726072b052b271a05171b072a032a0b3703170b310531063b8a8b7a2b5b1a586758765b3a26572a372a1723172b271b071a051a1b03270652071207210a0b772b571a5a1726072b052b271b0717120721072b571a5b0a5a1b2b2a1a0512150) = box30328_14_gram258_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x856386535382637276328532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a3726372a172a0726072b052b271a05171b072a032a0b3703170b310531063b8a8b7a2b5b1a586758765b3a26572a372a1723172b271b071a051a1b03270652071207210a0b772b571a5a1726072b052b271b0717120721072b571a5b0a5a1b2b2a1a0512150 box30328_14_gram258_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x856386535382637276328532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a3726372a172a0726072b052b271a05171b072a032a0b3703170b310531063b8a8b7a2b5b1a5 box30328_14_gram258_run32_eq (box30328_14_gram258_run64_eq))

def box30328_14_gram258 : Tree 12 := .close 70 0x856386535382637276328532653282a032a0531063b831b782b680b6a2b5b1a586738073a853a3726372a172a0726072b052b271a05171b072a032a0b3703170b310531063b8a8b7a2b5b1a586758765b3a26572a372a1723172b271b071a051a1b03270652071207210a0b772b571a5a1726072b052b271b0717120721072b571a5b0a5a1b2b2a1a0512150
private theorem box30328_14_gram258_checked : box30328_14_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram257_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram258_run (by decide +kernel)

private def box30328_14_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram257_right.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b6a2b5865382536572a372a072b271a05172a032a0b3706370b31063b8a2b5867382738753a372a172a0726072b052b271b071a051a1b071b072a0b3706370b31053103210a2b5b1a5b052b271b071a051a1b071b072a031703172a0726072b052b271b071a051327065207120721072b571a56372a172b052b27172b571a5a1726072b27132707120721072b571a5a1b2b2a12150))).map Grid.toRows)
private def box30328_14_gram259_run0 : Option (Grid 12) := box30328_14_gram259_run0Rows.map Grid.ofRows
private theorem box30328_14_gram259_run0_eq : (box30328_14_gram257_right.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b6a2b5865382536572a372a072b271a05172a032a0b3706370b31063b8a2b5867382738753a372a172a0726072b052b271b071a051a1b071b072a0b3706370b31053103210a2b5b1a5b052b271b071a051a1b071b072a031703172a0726072b052b271b071a051327065207120721072b571a56372a172b052b27172b571a5a1726072b27132707120721072b571a5a1b2b2a12150)) = box30328_14_gram259_run0 := by decide +kernel

private def box30328_14_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram259_run0.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b6a2b5865382536572a372a072b271a05172a032a0b3706370b31063b8a2b5867382738753a372a172a0726072b052b271b071a051a1b071b072a0b3706370b31053103210a2b5b1a5b052b271b071a051a1b071b0))).map Grid.toRows)
private def box30328_14_gram259_run32 : Option (Grid 12) := box30328_14_gram259_run32Rows.map Grid.ofRows
private theorem box30328_14_gram259_run32_eq : (box30328_14_gram259_run0.bind (run row30328Orientation.signs 32 0x76535382653232a063b882b6a2b5865382536572a372a072b271a05172a032a0b3706370b31063b8a2b5867382738753a372a172a0726072b052b271b071a051a1b071b072a0b3706370b31053103210a2b5b1a5b052b271b071a051a1b071b0)) = box30328_14_gram259_run32 := by decide +kernel

private def box30328_14_gram259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram259_run32.bind (run row30328Orientation.signs 16 0x76535382653232a063b882b6a2b5865382536572a372a072b271a05172a032a0))).map Grid.toRows)
private def box30328_14_gram259_run64 : Option (Grid 12) := box30328_14_gram259_run64Rows.map Grid.ofRows
private theorem box30328_14_gram259_run64_eq : (box30328_14_gram259_run32.bind (run row30328Orientation.signs 16 0x76535382653232a063b882b6a2b5865382536572a372a072b271a05172a032a0)) = box30328_14_gram259_run64 := by decide +kernel

private theorem box30328_14_gram259_run : box30328_14_gram257_right.bind (run row30328Orientation.signs 80 0x76535382653232a063b882b6a2b5865382536572a372a072b271a05172a032a0b3706370b31063b8a2b5867382738753a372a172a0726072b052b271b071a051a1b071b072a0b3706370b31053103210a2b5b1a5b052b271b071a051a1b071b072a031703172a0726072b052b271b071a051327065207120721072b571a56372a172b052b27172b571a5a1726072b27132707120721072b571a5a1b2b2a12150) = box30328_14_gram259_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x76535382653232a063b882b6a2b5865382536572a372a072b271a05172a032a0b3706370b31063b8a2b5867382738753a372a172a0726072b052b271b071a051a1b071b072a0b3706370b31053103210a2b5b1a5b052b271b071a051a1b071b072a031703172a0726072b052b271b071a051327065207120721072b571a56372a172b052b27172b571a5a1726072b27132707120721072b571a5a1b2b2a12150 box30328_14_gram259_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x76535382653232a063b882b6a2b5865382536572a372a072b271a05172a032a0b3706370b31063b8a2b5867382738753a372a172a0726072b052b271b071a051a1b071b072a0b3706370b31053103210a2b5b1a5b052b271b071a051a1b071b0 box30328_14_gram259_run32_eq (box30328_14_gram259_run64_eq))

def box30328_14_gram259 : Tree 12 := .close 80 0x76535382653232a063b882b6a2b5865382536572a372a072b271a05172a032a0b3706370b31063b8a2b5867382738753a372a172a0726072b052b271b071a051a1b071b072a0b3706370b31053103210a2b5b1a5b052b271b071a051a1b071b072a031703172a0726072b052b271b071a051327065207120721072b571a56372a172b052b27172b571a5a1726072b27132707120721072b571a5a1b2b2a12150
private theorem box30328_14_gram259_checked : box30328_14_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram257_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram259_run (by decide +kernel)

def box30328_14_gram257 : Tree 12 := .split 2 0xa1b5ba75 0 5 (171793892884059) box30328_14_gram258 box30328_14_gram259
private theorem box30328_14_gram257_checked : box30328_14_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram256_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram257_run box30328_14_gram257_left_eq box30328_14_gram257_right_eq box30328_14_gram258_checked box30328_14_gram259_checked

private def box30328_14_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram256_right.bind (run row30328Orientation.signs 5 0x72a0a0b5807387b5ba75))).map Grid.toRows)
private def box30328_14_gram260_run0 : Option (Grid 12) := box30328_14_gram260_run0Rows.map Grid.ofRows
private theorem box30328_14_gram260_run0_eq : (box30328_14_gram256_right.bind (run row30328Orientation.signs 5 0x72a0a0b5807387b5ba75)) = box30328_14_gram260_run0 := by decide +kernel

private theorem box30328_14_gram260_run : box30328_14_gram256_right.bind (run row30328Orientation.signs 5 0x72a0a0b5807387b5ba75) = box30328_14_gram260_run0 :=
  box30328_14_gram260_run0_eq

private def box30328_14_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram260_run0 0 0 0 5 (171793892884059) false).map Grid.toRows)
private def box30328_14_gram260_left : Option (Grid 12) := box30328_14_gram260_leftRows.map Grid.ofRows
private theorem box30328_14_gram260_left_eq : splitChild? row30328Orientation.signs box30328_14_gram260_run0 0 0 0 5 (171793892884059) false = box30328_14_gram260_left := by decide +kernel

private def box30328_14_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram260_run0 0 0 0 5 (171793892884059) true).map Grid.toRows)
private def box30328_14_gram260_right : Option (Grid 12) := box30328_14_gram260_rightRows.map Grid.ofRows
private theorem box30328_14_gram260_right_eq : splitChild? row30328Orientation.signs box30328_14_gram260_run0 0 0 0 5 (171793892884059) true = box30328_14_gram260_right := by decide +kernel

private def box30328_14_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram260_left.bind (run row30328Orientation.signs 13 0x7150712072b571a5a172b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_14_gram261_run0 : Option (Grid 12) := box30328_14_gram261_run0Rows.map Grid.ofRows
private theorem box30328_14_gram261_run0_eq : (box30328_14_gram260_left.bind (run row30328Orientation.signs 13 0x7150712072b571a5a172b2717120721072b571a5a152b2512150)) = box30328_14_gram261_run0 := by decide +kernel

private theorem box30328_14_gram261_run : box30328_14_gram260_left.bind (run row30328Orientation.signs 13 0x7150712072b571a5a172b2717120721072b571a5a152b2512150) = box30328_14_gram261_run0 :=
  box30328_14_gram261_run0_eq

def box30328_14_gram261 : Tree 12 := .close 13 0x7150712072b571a5a172b2717120721072b571a5a152b2512150
private theorem box30328_14_gram261_checked : box30328_14_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram260_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram261_run (by decide +kernel)

private def box30328_14_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram260_right.bind (run row30328Orientation.signs 32 0x70868076768586758765807365726072873282a072a032a0a830873082b680b6a2b572b5a8758675b27587656572a372a0726072b052b271a051a1b032707210a0b7a2b572b5b1a571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_14_gram262_run0 : Option (Grid 12) := box30328_14_gram262_run0Rows.map Grid.ofRows
private theorem box30328_14_gram262_run0_eq : (box30328_14_gram260_right.bind (run row30328Orientation.signs 32 0x70868076768586758765807365726072873282a072a032a0a830873082b680b6a2b572b5a8758675b27587656572a372a0726072b052b271a051a1b032707210a0b7a2b572b5b1a571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150)) = box30328_14_gram262_run0 := by decide +kernel

private def box30328_14_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram262_run0.bind (run row30328Orientation.signs 18 0x70868076768586758765807365726072873282a072a032a0a830873082b680b6a2b572b5))).map Grid.toRows)
private def box30328_14_gram262_run32 : Option (Grid 12) := box30328_14_gram262_run32Rows.map Grid.ofRows
private theorem box30328_14_gram262_run32_eq : (box30328_14_gram262_run0.bind (run row30328Orientation.signs 18 0x70868076768586758765807365726072873282a072a032a0a830873082b680b6a2b572b5)) = box30328_14_gram262_run32 := by decide +kernel

private theorem box30328_14_gram262_run : box30328_14_gram260_right.bind (run row30328Orientation.signs 50 0x70868076768586758765807365726072873282a072a032a0a830873082b680b6a2b572b5a8758675b27587656572a372a0726072b052b271a051a1b032707210a0b7a2b572b5b1a571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150) = box30328_14_gram262_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x70868076768586758765807365726072873282a072a032a0a830873082b680b6a2b572b5a8758675b27587656572a372a0726072b052b271a051a1b032707210a0b7a2b572b5b1a571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150 box30328_14_gram262_run0_eq (box30328_14_gram262_run32_eq)

def box30328_14_gram262 : Tree 12 := .close 50 0x70868076768586758765807365726072873282a072a032a0a830873082b680b6a2b572b5a8758675b27587656572a372a0726072b052b271a051a1b032707210a0b7a2b572b5b1a571a5a172b052b271b071a0517120721072b571a5b0a5a152b2512150
private theorem box30328_14_gram262_checked : box30328_14_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram260_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram262_run (by decide +kernel)

def box30328_14_gram260 : Tree 12 := .split 5 0x72a0a0b5807387b5ba75 0 5 (171793892884059) box30328_14_gram261 box30328_14_gram262
private theorem box30328_14_gram260_checked : box30328_14_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram256_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram260_run box30328_14_gram260_left_eq box30328_14_gram260_right_eq box30328_14_gram261_checked box30328_14_gram262_checked

def box30328_14_gram256 : Tree 12 := .split 0 0x0 5 7 (-141073294250229) box30328_14_gram257 box30328_14_gram260
private theorem box30328_14_gram256_checked : box30328_14_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram255_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram256_run box30328_14_gram256_left_eq box30328_14_gram256_right_eq box30328_14_gram257_checked box30328_14_gram260_checked

private def box30328_14_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram255_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_14_gram263_run0 : Option (Grid 12) := box30328_14_gram263_run0Rows.map Grid.ofRows
private theorem box30328_14_gram263_run0_eq : (box30328_14_gram255_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_14_gram263_run0 := by decide +kernel

private theorem box30328_14_gram263_run : box30328_14_gram255_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_14_gram263_run0 :=
  box30328_14_gram263_run0_eq

private def box30328_14_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram263_run0 0 0 5 7 (-141073294250229) false).map Grid.toRows)
private def box30328_14_gram263_left : Option (Grid 12) := box30328_14_gram263_leftRows.map Grid.ofRows
private theorem box30328_14_gram263_left_eq : splitChild? row30328Orientation.signs box30328_14_gram263_run0 0 0 5 7 (-141073294250229) false = box30328_14_gram263_left := by decide +kernel

private def box30328_14_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram263_run0 0 0 5 7 (-141073294250229) true).map Grid.toRows)
private def box30328_14_gram263_right : Option (Grid 12) := box30328_14_gram263_rightRows.map Grid.ofRows
private theorem box30328_14_gram263_right_eq : splitChild? row30328Orientation.signs box30328_14_gram263_run0 0 0 5 7 (-141073294250229) true = box30328_14_gram263_right := by decide +kernel

private def box30328_14_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram263_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_14_gram264_run0 : Option (Grid 12) := box30328_14_gram264_run0Rows.map Grid.ofRows
private theorem box30328_14_gram264_run0_eq : (box30328_14_gram263_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_14_gram264_run0 := by decide +kernel

private theorem box30328_14_gram264_run : box30328_14_gram263_left.bind (run row30328Orientation.signs 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_14_gram264_run0 :=
  box30328_14_gram264_run0_eq

private def box30328_14_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram264_run0 0 0 0 5 (171793892884059) false).map Grid.toRows)
private def box30328_14_gram264_left : Option (Grid 12) := box30328_14_gram264_leftRows.map Grid.ofRows
private theorem box30328_14_gram264_left_eq : splitChild? row30328Orientation.signs box30328_14_gram264_run0 0 0 0 5 (171793892884059) false = box30328_14_gram264_left := by decide +kernel

private def box30328_14_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram264_run0 0 0 0 5 (171793892884059) true).map Grid.toRows)
private def box30328_14_gram264_right : Option (Grid 12) := box30328_14_gram264_rightRows.map Grid.ofRows
private theorem box30328_14_gram264_right_eq : splitChild? row30328Orientation.signs box30328_14_gram264_run0 0 0 0 5 (171793892884059) true = box30328_14_gram264_right := by decide +kernel

private def box30328_14_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram264_left.bind (run row30328Orientation.signs 32 0x728676857285865382535382873285326532652063b882b686728732b3a072a0873082b686738052a051a1b063b882b6a0b5825386706370823080738753a3726072b3105310321072a03170317271b032a0a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_14_gram265_run0 : Option (Grid 12) := box30328_14_gram265_run0Rows.map Grid.ofRows
private theorem box30328_14_gram265_run0_eq : (box30328_14_gram264_left.bind (run row30328Orientation.signs 32 0x728676857285865382535382873285326532652063b882b686728732b3a072a0873082b686738052a051a1b063b882b6a0b5825386706370823080738753a3726072b3105310321072a03170317271b032a0a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a02150)) = box30328_14_gram265_run0 := by decide +kernel

private def box30328_14_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram265_run0.bind (run row30328Orientation.signs 32 0x728676857285865382535382873285326532652063b882b686728732b3a072a0873082b686738052a051a1b063b882b6a0b5825386706370823080738753a372))).map Grid.toRows)
private def box30328_14_gram265_run32 : Option (Grid 12) := box30328_14_gram265_run32Rows.map Grid.ofRows
private theorem box30328_14_gram265_run32_eq : (box30328_14_gram265_run0.bind (run row30328Orientation.signs 32 0x728676857285865382535382873285326532652063b882b686728732b3a072a0873082b686738052a051a1b063b882b6a0b5825386706370823080738753a372)) = box30328_14_gram265_run32 := by decide +kernel

private theorem box30328_14_gram265_run : box30328_14_gram264_left.bind (run row30328Orientation.signs 64 0x728676857285865382535382873285326532652063b882b686728732b3a072a0873082b686738052a051a1b063b882b6a0b5825386706370823080738753a3726072b3105310321072a03170317271b032a0a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a02150) = box30328_14_gram265_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x728676857285865382535382873285326532652063b882b686728732b3a072a0873082b686738052a051a1b063b882b6a0b5825386706370823080738753a3726072b3105310321072a03170317271b032a0a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a02150 box30328_14_gram265_run0_eq (box30328_14_gram265_run32_eq)

def box30328_14_gram265 : Tree 12 := .close 64 0x728676857285865382535382873285326532652063b882b686728732b3a072a0873082b686738052a051a1b063b882b6a0b5825386706370823080738753a3726072b3105310321072a03170317271b032a0a372b052a051a1b0b2a072a032a0a370712072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a02150
private theorem box30328_14_gram265_checked : box30328_14_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram264_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram265_run (by decide +kernel)

private def box30328_14_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram264_right.bind (run row30328Orientation.signs 32 0xb052a051a1b0b2a0a2b572b5a0b5b1a571a5b0a5b052a051a1b0b2a08230a0b5b0a5b052a051a1b0b2a0a0b5b0a58073b052a05187b0a1b0b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_14_gram266_run0 : Option (Grid 12) := box30328_14_gram266_run0Rows.map Grid.ofRows
private theorem box30328_14_gram266_run0_eq : (box30328_14_gram264_right.bind (run row30328Orientation.signs 32 0xb052a051a1b0b2a0a2b572b5a0b5b1a571a5b0a5b052a051a1b0b2a08230a0b5b0a5b052a051a1b0b2a0a0b5b0a58073b052a05187b0a1b0b2a0a0b5b0a52150)) = box30328_14_gram266_run0 := by decide +kernel

private theorem box30328_14_gram266_run : box30328_14_gram264_right.bind (run row30328Orientation.signs 32 0xb052a051a1b0b2a0a2b572b5a0b5b1a571a5b0a5b052a051a1b0b2a08230a0b5b0a5b052a051a1b0b2a0a0b5b0a58073b052a05187b0a1b0b2a0a0b5b0a52150) = box30328_14_gram266_run0 :=
  box30328_14_gram266_run0_eq

private def box30328_14_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram266_run0 0 0 0 7 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram266_left : Option (Grid 12) := box30328_14_gram266_leftRows.map Grid.ofRows
private theorem box30328_14_gram266_left_eq : splitChild? row30328Orientation.signs box30328_14_gram266_run0 0 0 0 7 (102264373771161) false = box30328_14_gram266_left := by decide +kernel

private def box30328_14_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram266_run0 0 0 0 7 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram266_right : Option (Grid 12) := box30328_14_gram266_rightRows.map Grid.ofRows
private theorem box30328_14_gram266_right_eq : splitChild? row30328Orientation.signs box30328_14_gram266_run0 0 0 0 7 (102264373771161) true = box30328_14_gram266_right := by decide +kernel

private def box30328_14_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram266_left.bind (run row30328Orientation.signs 32 0x65838653538285326532652063b882b6b3a586738753825382a05310321063b8a8b7a2b5a0b5a853867063703170b310531080733172607287b071b0b2a072a0a37032707210))).map Grid.toRows)
private def box30328_14_gram267_run0 : Option (Grid 12) := box30328_14_gram267_run0Rows.map Grid.ofRows
private theorem box30328_14_gram267_run0_eq : (box30328_14_gram266_left.bind (run row30328Orientation.signs 32 0x65838653538285326532652063b882b6b3a586738753825382a05310321063b8a8b7a2b5a0b5a853867063703170b310531080733172607287b071b0b2a072a0a37032707210)) = box30328_14_gram267_run0 := by decide +kernel

private def box30328_14_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram267_run0.bind (run row30328Orientation.signs 3 0x658386535382))).map Grid.toRows)
private def box30328_14_gram267_run32 : Option (Grid 12) := box30328_14_gram267_run32Rows.map Grid.ofRows
private theorem box30328_14_gram267_run32_eq : (box30328_14_gram267_run0.bind (run row30328Orientation.signs 3 0x658386535382)) = box30328_14_gram267_run32 := by decide +kernel

private theorem box30328_14_gram267_run : box30328_14_gram266_left.bind (run row30328Orientation.signs 35 0x65838653538285326532652063b882b6b3a586738753825382a05310321063b8a8b7a2b5a0b5a853867063703170b310531080733172607287b071b0b2a072a0a37032707210) = box30328_14_gram267_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x65838653538285326532652063b882b6b3a586738753825382a05310321063b8a8b7a2b5a0b5a853867063703170b310531080733172607287b071b0b2a072a0a37032707210 box30328_14_gram267_run0_eq (box30328_14_gram267_run32_eq)

def box30328_14_gram267 : Tree 12 := .close 35 0x65838653538285326532652063b882b6b3a586738753825382a05310321063b8a8b7a2b5a0b5a853867063703170b310531080733172607287b071b0b2a072a0a37032707210
private theorem box30328_14_gram267_checked : box30328_14_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram266_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram267_run (by decide +kernel)

private def box30328_14_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram266_right.bind (run row30328Orientation.signs 32 0x768086708760875087307630852063b860b882b6b3a586738073875382538052b370b3105310321063b882b6b1a58253b052a1b0b2a086706370317082508230b310a2b5a0b5b1a5b0a5a0738073875331726072b052a1b0b2a0537032707250))).map Grid.toRows)
private def box30328_14_gram268_run0 : Option (Grid 12) := box30328_14_gram268_run0Rows.map Grid.ofRows
private theorem box30328_14_gram268_run0_eq : (box30328_14_gram266_right.bind (run row30328Orientation.signs 32 0x768086708760875087307630852063b860b882b6b3a586738073875382538052b370b3105310321063b882b6b1a58253b052a1b0b2a086706370317082508230b310a2b5a0b5b1a5b0a5a0738073875331726072b052a1b0b2a0537032707250)) = box30328_14_gram268_run0 := by decide +kernel

private def box30328_14_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram268_run0.bind (run row30328Orientation.signs 16 0x768086708760875087307630852063b860b882b6b3a586738073875382538052))).map Grid.toRows)
private def box30328_14_gram268_run32 : Option (Grid 12) := box30328_14_gram268_run32Rows.map Grid.ofRows
private theorem box30328_14_gram268_run32_eq : (box30328_14_gram268_run0.bind (run row30328Orientation.signs 16 0x768086708760875087307630852063b860b882b6b3a586738073875382538052)) = box30328_14_gram268_run32 := by decide +kernel

private theorem box30328_14_gram268_run : box30328_14_gram266_right.bind (run row30328Orientation.signs 48 0x768086708760875087307630852063b860b882b6b3a586738073875382538052b370b3105310321063b882b6b1a58253b052a1b0b2a086706370317082508230b310a2b5a0b5b1a5b0a5a0738073875331726072b052a1b0b2a0537032707250) = box30328_14_gram268_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x768086708760875087307630852063b860b882b6b3a586738073875382538052b370b3105310321063b882b6b1a58253b052a1b0b2a086706370317082508230b310a2b5a0b5b1a5b0a5a0738073875331726072b052a1b0b2a0537032707250 box30328_14_gram268_run0_eq (box30328_14_gram268_run32_eq)

def box30328_14_gram268 : Tree 12 := .close 48 0x768086708760875087307630852063b860b882b6b3a586738073875382538052b370b3105310321063b882b6b1a58253b052a1b0b2a086706370317082508230b310a2b5a0b5b1a5b0a5a0738073875331726072b052a1b0b2a0537032707250
private theorem box30328_14_gram268_checked : box30328_14_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram266_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram268_run (by decide +kernel)

def box30328_14_gram266 : Tree 12 := .split 32 0xb052a051a1b0b2a0a2b572b5a0b5b1a571a5b0a5b052a051a1b0b2a08230a0b5b0a5b052a051a1b0b2a0a0b5b0a58073b052a05187b0a1b0b2a0a0b5b0a52150 0 7 (102264373771161) box30328_14_gram267 box30328_14_gram268
private theorem box30328_14_gram266_checked : box30328_14_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram264_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram266_run box30328_14_gram266_left_eq box30328_14_gram266_right_eq box30328_14_gram267_checked box30328_14_gram268_checked

def box30328_14_gram264 : Tree 12 := .split 14 0x6372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (171793892884059) box30328_14_gram265 box30328_14_gram266
private theorem box30328_14_gram264_checked : box30328_14_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram263_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram264_run box30328_14_gram264_left_eq box30328_14_gram264_right_eq box30328_14_gram265_checked box30328_14_gram266_checked

private def box30328_14_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram263_right.bind (run row30328Orientation.signs 3 0x65b7b3a7ba75))).map Grid.toRows)
private def box30328_14_gram269_run0 : Option (Grid 12) := box30328_14_gram269_run0Rows.map Grid.ofRows
private theorem box30328_14_gram269_run0_eq : (box30328_14_gram263_right.bind (run row30328Orientation.signs 3 0x65b7b3a7ba75)) = box30328_14_gram269_run0 := by decide +kernel

private theorem box30328_14_gram269_run : box30328_14_gram263_right.bind (run row30328Orientation.signs 3 0x65b7b3a7ba75) = box30328_14_gram269_run0 :=
  box30328_14_gram269_run0_eq

private def box30328_14_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram269_run0 0 0 0 5 (171793892884059) false).map Grid.toRows)
private def box30328_14_gram269_left : Option (Grid 12) := box30328_14_gram269_leftRows.map Grid.ofRows
private theorem box30328_14_gram269_left_eq : splitChild? row30328Orientation.signs box30328_14_gram269_run0 0 0 0 5 (171793892884059) false = box30328_14_gram269_left := by decide +kernel

private def box30328_14_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram269_run0 0 0 0 5 (171793892884059) true).map Grid.toRows)
private def box30328_14_gram269_right : Option (Grid 12) := box30328_14_gram269_rightRows.map Grid.ofRows
private theorem box30328_14_gram269_right_eq : splitChild? row30328Orientation.signs box30328_14_gram269_run0 0 0 0 5 (171793892884059) true = box30328_14_gram269_right := by decide +kernel

private def box30328_14_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram269_left.bind (run row30328Orientation.signs 8 0x72a072b5a0b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_14_gram270_run0 : Option (Grid 12) := box30328_14_gram270_run0Rows.map Grid.ofRows
private theorem box30328_14_gram270_run0_eq : (box30328_14_gram269_left.bind (run row30328Orientation.signs 8 0x72a072b5a0b571a5a152b052b2512150)) = box30328_14_gram270_run0 := by decide +kernel

private theorem box30328_14_gram270_run : box30328_14_gram269_left.bind (run row30328Orientation.signs 8 0x72a072b5a0b571a5a152b052b2512150) = box30328_14_gram270_run0 :=
  box30328_14_gram270_run0_eq

private def box30328_14_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram270_run0 0 0 0 7 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram270_left : Option (Grid 12) := box30328_14_gram270_leftRows.map Grid.ofRows
private theorem box30328_14_gram270_left_eq : splitChild? row30328Orientation.signs box30328_14_gram270_run0 0 0 0 7 (102264373771161) false = box30328_14_gram270_left := by decide +kernel

private def box30328_14_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram270_run0 0 0 0 7 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram270_right : Option (Grid 12) := box30328_14_gram270_rightRows.map Grid.ofRows
private theorem box30328_14_gram270_right_eq : splitChild? row30328Orientation.signs box30328_14_gram270_run0 0 0 0 7 (102264373771161) true = box30328_14_gram270_right := by decide +kernel

private def box30328_14_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram270_left.bind (run row30328Orientation.signs 32 0x8076768586758765807365726072873272a032a0873082b680b6a2b572b58675b27587656572a372a0726072b052b271b071a0513270a12071207210a0b7a2b572b571a5a172b052b2717120721072b571a5a172b27172a07120))).map Grid.toRows)
private def box30328_14_gram271_run0 : Option (Grid 12) := box30328_14_gram271_run0Rows.map Grid.ofRows
private theorem box30328_14_gram271_run0_eq : (box30328_14_gram270_left.bind (run row30328Orientation.signs 32 0x8076768586758765807365726072873272a032a0873082b680b6a2b572b58675b27587656572a372a0726072b052b271b071a0513270a12071207210a0b7a2b572b571a5a172b052b2717120721072b571a5a172b27172a07120)) = box30328_14_gram271_run0 := by decide +kernel

private def box30328_14_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram271_run0.bind (run row30328Orientation.signs 13 0x8076768586758765807365726072873272a032a0873082b680b6))).map Grid.toRows)
private def box30328_14_gram271_run32 : Option (Grid 12) := box30328_14_gram271_run32Rows.map Grid.ofRows
private theorem box30328_14_gram271_run32_eq : (box30328_14_gram271_run0.bind (run row30328Orientation.signs 13 0x8076768586758765807365726072873272a032a0873082b680b6)) = box30328_14_gram271_run32 := by decide +kernel

private theorem box30328_14_gram271_run : box30328_14_gram270_left.bind (run row30328Orientation.signs 45 0x8076768586758765807365726072873272a032a0873082b680b6a2b572b58675b27587656572a372a0726072b052b271b071a0513270a12071207210a0b7a2b572b571a5a172b052b2717120721072b571a5a172b27172a07120) = box30328_14_gram271_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x8076768586758765807365726072873272a032a0873082b680b6a2b572b58675b27587656572a372a0726072b052b271b071a0513270a12071207210a0b7a2b572b571a5a172b052b2717120721072b571a5a172b27172a07120 box30328_14_gram271_run0_eq (box30328_14_gram271_run32_eq)

def box30328_14_gram271 : Tree 12 := .close 45 0x8076768586758765807365726072873272a032a0873082b680b6a2b572b58675b27587656572a372a0726072b052b271b071a0513270a12071207210a0b7a2b572b571a5a172b052b2717120721072b571a5a172b27172a07120
private theorem box30328_14_gram271_checked : box30328_14_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram270_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram271_run (by decide +kernel)

private def box30328_14_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram270_right.bind (run row30328Orientation.signs 32 0x8076768586758765658380736073876386538732653263708250873082305310321063b882b680b687658673807365726072b05272a063703170b31063b8a2b572b5b1a571a58675b275a17587656572a1723172a0726072b052b271b3a072a0327071306520a2b572b5a0b571a5a372a17231726072b05272a032707120b2a772b5a0b571a5a172b052b2a072a07120b0a7a0b5b0a5a073637232707230))).map Grid.toRows)
private def box30328_14_gram272_run0 : Option (Grid 12) := box30328_14_gram272_run0Rows.map Grid.ofRows
private theorem box30328_14_gram272_run0_eq : (box30328_14_gram270_right.bind (run row30328Orientation.signs 32 0x8076768586758765658380736073876386538732653263708250873082305310321063b882b680b687658673807365726072b05272a063703170b31063b8a2b572b5b1a571a58675b275a17587656572a1723172a0726072b052b271b3a072a0327071306520a2b572b5a0b571a5a372a17231726072b05272a032707120b2a772b5a0b571a5a172b052b2a072a07120b0a7a0b5b0a5a073637232707230)) = box30328_14_gram272_run0 := by decide +kernel

private def box30328_14_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram272_run0.bind (run row30328Orientation.signs 32 0x8076768586758765658380736073876386538732653263708250873082305310321063b882b680b687658673807365726072b05272a063703170b31063b8a2b572b5b1a571a58675b275a17587656572a1723172a0726072b052b271b3a0))).map Grid.toRows)
private def box30328_14_gram272_run32 : Option (Grid 12) := box30328_14_gram272_run32Rows.map Grid.ofRows
private theorem box30328_14_gram272_run32_eq : (box30328_14_gram272_run0.bind (run row30328Orientation.signs 32 0x8076768586758765658380736073876386538732653263708250873082305310321063b882b680b687658673807365726072b05272a063703170b31063b8a2b572b5b1a571a58675b275a17587656572a1723172a0726072b052b271b3a0)) = box30328_14_gram272_run32 := by decide +kernel

private def box30328_14_gram272_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram272_run32.bind (run row30328Orientation.signs 15 0x807676858675876565838073607387638653873265326370825087308230))).map Grid.toRows)
private def box30328_14_gram272_run64 : Option (Grid 12) := box30328_14_gram272_run64Rows.map Grid.ofRows
private theorem box30328_14_gram272_run64_eq : (box30328_14_gram272_run32.bind (run row30328Orientation.signs 15 0x807676858675876565838073607387638653873265326370825087308230)) = box30328_14_gram272_run64 := by decide +kernel

private theorem box30328_14_gram272_run : box30328_14_gram270_right.bind (run row30328Orientation.signs 79 0x8076768586758765658380736073876386538732653263708250873082305310321063b882b680b687658673807365726072b05272a063703170b31063b8a2b572b5b1a571a58675b275a17587656572a1723172a0726072b052b271b3a072a0327071306520a2b572b5a0b571a5a372a17231726072b05272a032707120b2a772b5a0b571a5a172b052b2a072a07120b0a7a0b5b0a5a073637232707230) = box30328_14_gram272_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x8076768586758765658380736073876386538732653263708250873082305310321063b882b680b687658673807365726072b05272a063703170b31063b8a2b572b5b1a571a58675b275a17587656572a1723172a0726072b052b271b3a072a0327071306520a2b572b5a0b571a5a372a17231726072b05272a032707120b2a772b5a0b571a5a172b052b2a072a07120b0a7a0b5b0a5a073637232707230 box30328_14_gram272_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x8076768586758765658380736073876386538732653263708250873082305310321063b882b680b687658673807365726072b05272a063703170b31063b8a2b572b5b1a571a58675b275a17587656572a1723172a0726072b052b271b3a0 box30328_14_gram272_run32_eq (box30328_14_gram272_run64_eq))

def box30328_14_gram272 : Tree 12 := .close 79 0x8076768586758765658380736073876386538732653263708250873082305310321063b882b680b687658673807365726072b05272a063703170b31063b8a2b572b5b1a571a58675b275a17587656572a1723172a0726072b052b271b3a072a0327071306520a2b572b5a0b571a5a372a17231726072b05272a032707120b2a772b5a0b571a5a172b052b2a072a07120b0a7a0b5b0a5a073637232707230
private theorem box30328_14_gram272_checked : box30328_14_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram270_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram272_run (by decide +kernel)

def box30328_14_gram270 : Tree 12 := .split 8 0x72a072b5a0b571a5a152b052b2512150 0 7 (102264373771161) box30328_14_gram271 box30328_14_gram272
private theorem box30328_14_gram270_checked : box30328_14_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram269_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram270_run box30328_14_gram270_left_eq box30328_14_gram270_right_eq box30328_14_gram271_checked box30328_14_gram272_checked

private def box30328_14_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram269_right.bind (run row30328Orientation.signs 20 0x72b571a5b052a1b0b2a0a0b56372b052b2a03270b0a5b052b2a072a072b5a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_14_gram273_run0 : Option (Grid 12) := box30328_14_gram273_run0Rows.map Grid.ofRows
private theorem box30328_14_gram273_run0_eq : (box30328_14_gram269_right.bind (run row30328Orientation.signs 20 0x72b571a5b052a1b0b2a0a0b56372b052b2a03270b0a5b052b2a072a072b5a0b5b0a5b052b2512150)) = box30328_14_gram273_run0 := by decide +kernel

private theorem box30328_14_gram273_run : box30328_14_gram269_right.bind (run row30328Orientation.signs 20 0x72b571a5b052a1b0b2a0a0b56372b052b2a03270b0a5b052b2a072a072b5a0b5b0a5b052b2512150) = box30328_14_gram273_run0 :=
  box30328_14_gram273_run0_eq

private def box30328_14_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram273_run0 0 0 0 7 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram273_left : Option (Grid 12) := box30328_14_gram273_leftRows.map Grid.ofRows
private theorem box30328_14_gram273_left_eq : splitChild? row30328Orientation.signs box30328_14_gram273_run0 0 0 0 7 (102264373771161) false = box30328_14_gram273_left := by decide +kernel

private def box30328_14_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram273_run0 0 0 0 7 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram273_right : Option (Grid 12) := box30328_14_gram273_rightRows.map Grid.ofRows
private theorem box30328_14_gram273_right_eq : splitChild? row30328Orientation.signs box30328_14_gram273_run0 0 0 0 7 (102264373771161) true = box30328_14_gram273_right := by decide +kernel

private def box30328_14_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram273_left.bind (run row30328Orientation.signs 32 0x658385638653653263705310321063b88673607263703170b31063b872b5b1a571a5867587656572a17231726072b052b271b071327065207120b310721072b5b1a571a5a17231726072b052b27172a0327071207210))).map Grid.toRows)
private def box30328_14_gram274_run0 : Option (Grid 12) := box30328_14_gram274_run0Rows.map Grid.ofRows
private theorem box30328_14_gram274_run0_eq : (box30328_14_gram273_left.bind (run row30328Orientation.signs 32 0x658385638653653263705310321063b88673607263703170b31063b872b5b1a571a5867587656572a17231726072b052b271b071327065207120b310721072b5b1a571a5a17231726072b052b27172a0327071207210)) = box30328_14_gram274_run0 := by decide +kernel

private def box30328_14_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram274_run0.bind (run row30328Orientation.signs 11 0x658385638653653263705310321063b8867360726370))).map Grid.toRows)
private def box30328_14_gram274_run32 : Option (Grid 12) := box30328_14_gram274_run32Rows.map Grid.ofRows
private theorem box30328_14_gram274_run32_eq : (box30328_14_gram274_run0.bind (run row30328Orientation.signs 11 0x658385638653653263705310321063b8867360726370)) = box30328_14_gram274_run32 := by decide +kernel

private theorem box30328_14_gram274_run : box30328_14_gram273_left.bind (run row30328Orientation.signs 43 0x658385638653653263705310321063b88673607263703170b31063b872b5b1a571a5867587656572a17231726072b052b271b071327065207120b310721072b5b1a571a5a17231726072b052b27172a0327071207210) = box30328_14_gram274_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x658385638653653263705310321063b88673607263703170b31063b872b5b1a571a5867587656572a17231726072b052b271b071327065207120b310721072b5b1a571a5a17231726072b052b27172a0327071207210 box30328_14_gram274_run0_eq (box30328_14_gram274_run32_eq)

def box30328_14_gram274 : Tree 12 := .close 43 0x658385638653653263705310321063b88673607263703170b31063b872b5b1a571a5867587656572a17231726072b052b271b071327065207120b310721072b5b1a571a5a17231726072b052b27172a0327071207210
private theorem box30328_14_gram274_checked : box30328_14_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram273_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram274_run (by decide +kernel)

private def box30328_14_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram273_right.bind (run row30328Orientation.signs 32 0x853232a0852082b6807386538253a37280526532825082305310321063b882b6876586738073657272a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a370637071306520312072b5a0b571a5b0a5a0736072a1b0b2a03270))).map Grid.toRows)
private def box30328_14_gram275_run0 : Option (Grid 12) := box30328_14_gram275_run0Rows.map Grid.ofRows
private theorem box30328_14_gram275_run0_eq : (box30328_14_gram273_right.bind (run row30328Orientation.signs 32 0x853232a0852082b6807386538253a37280526532825082305310321063b882b6876586738073657272a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a370637071306520312072b5a0b571a5b0a5a0736072a1b0b2a03270)) = box30328_14_gram275_run0 := by decide +kernel

private def box30328_14_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram275_run0.bind (run row30328Orientation.signs 25 0x853232a0852082b6807386538253a37280526532825082305310321063b882b6876586738073657272a0637031707130b310))).map Grid.toRows)
private def box30328_14_gram275_run32 : Option (Grid 12) := box30328_14_gram275_run32Rows.map Grid.ofRows
private theorem box30328_14_gram275_run32_eq : (box30328_14_gram275_run0.bind (run row30328Orientation.signs 25 0x853232a0852082b6807386538253a37280526532825082305310321063b882b6876586738073657272a0637031707130b310)) = box30328_14_gram275_run32 := by decide +kernel

private theorem box30328_14_gram275_run : box30328_14_gram273_right.bind (run row30328Orientation.signs 57 0x853232a0852082b6807386538253a37280526532825082305310321063b882b6876586738073657272a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a370637071306520312072b5a0b571a5b0a5a0736072a1b0b2a03270) = box30328_14_gram275_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x853232a0852082b6807386538253a37280526532825082305310321063b882b6876586738073657272a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a370637071306520312072b5a0b571a5b0a5a0736072a1b0b2a03270 box30328_14_gram275_run0_eq (box30328_14_gram275_run32_eq)

def box30328_14_gram275 : Tree 12 := .close 57 0x853232a0852082b6807386538253a37280526532825082305310321063b882b6876586738073657272a0637031707130b31063b8b376a2b572b5a0b5b1a571a58675b27587656572a17231726072b052b2a072a032a0a370637071306520312072b5a0b571a5b0a5a0736072a1b0b2a03270
private theorem box30328_14_gram275_checked : box30328_14_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram273_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram275_run (by decide +kernel)

def box30328_14_gram273 : Tree 12 := .split 20 0x72b571a5b052a1b0b2a0a0b56372b052b2a03270b0a5b052b2a072a072b5a0b5b0a5b052b2512150 0 7 (102264373771161) box30328_14_gram274 box30328_14_gram275
private theorem box30328_14_gram273_checked : box30328_14_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram269_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram273_run box30328_14_gram273_left_eq box30328_14_gram273_right_eq box30328_14_gram274_checked box30328_14_gram275_checked

def box30328_14_gram269 : Tree 12 := .split 3 0x65b7b3a7ba75 0 5 (171793892884059) box30328_14_gram270 box30328_14_gram273
private theorem box30328_14_gram269_checked : box30328_14_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram263_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram269_run box30328_14_gram269_left_eq box30328_14_gram269_right_eq box30328_14_gram270_checked box30328_14_gram273_checked

def box30328_14_gram263 : Tree 12 := .split 1 0xa073 5 7 (-141073294250229) box30328_14_gram264 box30328_14_gram269
private theorem box30328_14_gram263_checked : box30328_14_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram255_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram263_run box30328_14_gram263_left_eq box30328_14_gram263_right_eq box30328_14_gram264_checked box30328_14_gram269_checked

def box30328_14_gram255 : Tree 12 := .split 0 0x0 0 7 (90676120585678) box30328_14_gram256 box30328_14_gram263
theorem box30328_14_gram255_checked : box30328_14_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram254_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram255_run box30328_14_gram255_left_eq box30328_14_gram255_right_eq box30328_14_gram256_checked box30328_14_gram263_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
