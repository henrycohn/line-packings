module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram179_left.bind (run row30328Orientation.signs 32 0x72b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072b052a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5a072b052a051ba7072b5a1b5b2a5b0a5a07272a0ba70a07272a0b0a5b052a0512150))).map Grid.toRows)
private def box30328_26_gram180_run0 : Option (Grid 12) := box30328_26_gram180_run0Rows.map Grid.ofRows
private theorem box30328_26_gram180_run0_eq : (box30328_26_gram179_left.bind (run row30328Orientation.signs 32 0x72b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072b052a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5a072b052a051ba7072b5a1b5b2a5b0a5a07272a0ba70a07272a0b0a5b052a0512150)) = box30328_26_gram180_run0 := by decide +kernel

private def box30328_26_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram180_run0.bind (run row30328Orientation.signs 32 0x72b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072b052a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052))).map Grid.toRows)
private def box30328_26_gram180_run32 : Option (Grid 12) := box30328_26_gram180_run32Rows.map Grid.ofRows
private theorem box30328_26_gram180_run32_eq : (box30328_26_gram180_run0.bind (run row30328Orientation.signs 32 0x72b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072b052a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052)) = box30328_26_gram180_run32 := by decide +kernel

private def box30328_26_gram180_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram180_run32.bind (run row30328Orientation.signs 29 0x72b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072b052a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5))).map Grid.toRows)
private def box30328_26_gram180_run64 : Option (Grid 12) := box30328_26_gram180_run64Rows.map Grid.ofRows
private theorem box30328_26_gram180_run64_eq : (box30328_26_gram180_run32.bind (run row30328Orientation.signs 29 0x72b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072b052a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5)) = box30328_26_gram180_run64 := by decide +kernel

private theorem box30328_26_gram180_run : box30328_26_gram179_left.bind (run row30328Orientation.signs 93 0x72b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072b052a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5a072b052a051ba7072b5a1b5b2a5b0a5a07272a0ba70a07272a0b0a5b052a0512150) = box30328_26_gram180_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0x72b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072b052a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5a072b052a051ba7072b5a1b5b2a5b0a5a07272a0ba70a07272a0b0a5b052a0512150 box30328_26_gram180_run0_eq (run_from_eq row30328Orientation.signs 32 29 0x72b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072b052a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052 box30328_26_gram180_run32_eq (box30328_26_gram180_run64_eq))

private def box30328_26_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram180_run64 0 0 0 7 (50318914074800) false).map Grid.toRows)
private def box30328_26_gram180_left : Option (Grid 12) := box30328_26_gram180_leftRows.map Grid.ofRows
private theorem box30328_26_gram180_left_eq : splitChild? row30328Orientation.signs box30328_26_gram180_run64 0 0 0 7 (50318914074800) false = box30328_26_gram180_left := by decide +kernel

private def box30328_26_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram180_run64 0 0 0 7 (50318914074800) true).map Grid.toRows)
private def box30328_26_gram180_right : Option (Grid 12) := box30328_26_gram180_rightRows.map Grid.ofRows
private theorem box30328_26_gram180_right_eq : splitChild? row30328Orientation.signs box30328_26_gram180_run64 0 0 0 7 (50318914074800) true = box30328_26_gram180_right := by decide +kernel

private def box30328_26_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram180_left.bind (run row30328Orientation.signs 13 0xa075a07275a072a050a772b570a5a072b271a051a1b072a0ba70))).map Grid.toRows)
private def box30328_26_gram181_run0 : Option (Grid 12) := box30328_26_gram181_run0Rows.map Grid.ofRows
private theorem box30328_26_gram181_run0_eq : (box30328_26_gram180_left.bind (run row30328Orientation.signs 13 0xa075a07275a072a050a772b570a5a072b271a051a1b072a0ba70)) = box30328_26_gram181_run0 := by decide +kernel

private theorem box30328_26_gram181_run : box30328_26_gram180_left.bind (run row30328Orientation.signs 13 0xa075a07275a072a050a772b570a5a072b271a051a1b072a0ba70) = box30328_26_gram181_run0 :=
  box30328_26_gram181_run0_eq

def box30328_26_gram181 : Tree 12 := .close 13 0xa075a07275a072a050a772b570a5a072b271a051a1b072a0ba70
private theorem box30328_26_gram181_checked : box30328_26_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram180_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram181_run (by decide +kernel)

private def box30328_26_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram180_right.bind (run row30328Orientation.signs 16 0x72a0a072a051a1b071b0b2a0ba7072b5b0a5b052b271a05171b072a0ba70a120))).map Grid.toRows)
private def box30328_26_gram182_run0 : Option (Grid 12) := box30328_26_gram182_run0Rows.map Grid.ofRows
private theorem box30328_26_gram182_run0_eq : (box30328_26_gram180_right.bind (run row30328Orientation.signs 16 0x72a0a072a051a1b071b0b2a0ba7072b5b0a5b052b271a05171b072a0ba70a120)) = box30328_26_gram182_run0 := by decide +kernel

private theorem box30328_26_gram182_run : box30328_26_gram180_right.bind (run row30328Orientation.signs 16 0x72a0a072a051a1b071b0b2a0ba7072b5b0a5b052b271a05171b072a0ba70a120) = box30328_26_gram182_run0 :=
  box30328_26_gram182_run0_eq

private def box30328_26_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram182_run0 0 0 5 7 (-188398786697939) false).map Grid.toRows)
private def box30328_26_gram182_left : Option (Grid 12) := box30328_26_gram182_leftRows.map Grid.ofRows
private theorem box30328_26_gram182_left_eq : splitChild? row30328Orientation.signs box30328_26_gram182_run0 0 0 5 7 (-188398786697939) false = box30328_26_gram182_left := by decide +kernel

private def box30328_26_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram182_run0 0 0 5 7 (-188398786697939) true).map Grid.toRows)
private def box30328_26_gram182_right : Option (Grid 12) := box30328_26_gram182_rightRows.map Grid.ofRows
private theorem box30328_26_gram182_right_eq : splitChild? row30328Orientation.signs box30328_26_gram182_run0 0 0 5 7 (-188398786697939) true = box30328_26_gram182_right := by decide +kernel

private def box30328_26_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram182_left.bind (run row30328Orientation.signs 32 0x53b7a372b3a032a0a37232a0a37232a086b5a37232a06370a3726372607276b032a0a3726072605276b065b032a0a37271b072a032a092a6a372a07260726052b071a6b076b065b071b072a032a0a672a372a07260726052b07176b065b071b072a032a0a370a0726072b07171b072a0a270b17072b571a5ba75))).map Grid.toRows)
private def box30328_26_gram183_run0 : Option (Grid 12) := box30328_26_gram183_run0Rows.map Grid.ofRows
private theorem box30328_26_gram183_run0_eq : (box30328_26_gram182_left.bind (run row30328Orientation.signs 32 0x53b7a372b3a032a0a37232a0a37232a086b5a37232a06370a3726372607276b032a0a3726072605276b065b032a0a37271b072a032a092a6a372a07260726052b071a6b076b065b071b072a032a0a672a372a07260726052b07176b065b071b072a032a0a370a0726072b07171b072a0a270b17072b571a5ba75)) = box30328_26_gram183_run0 := by decide +kernel

private def box30328_26_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram183_run0.bind (run row30328Orientation.signs 29 0x53b7a372b3a032a0a37232a0a37232a086b5a37232a06370a3726372607276b032a0a3726072605276b065b032a0a37271b072a032a092a6a372))).map Grid.toRows)
private def box30328_26_gram183_run32 : Option (Grid 12) := box30328_26_gram183_run32Rows.map Grid.ofRows
private theorem box30328_26_gram183_run32_eq : (box30328_26_gram183_run0.bind (run row30328Orientation.signs 29 0x53b7a372b3a032a0a37232a0a37232a086b5a37232a06370a3726372607276b032a0a3726072605276b065b032a0a37271b072a032a092a6a372)) = box30328_26_gram183_run32 := by decide +kernel

private theorem box30328_26_gram183_run : box30328_26_gram182_left.bind (run row30328Orientation.signs 61 0x53b7a372b3a032a0a37232a0a37232a086b5a37232a06370a3726372607276b032a0a3726072605276b065b032a0a37271b072a032a092a6a372a07260726052b071a6b076b065b071b072a032a0a672a372a07260726052b07176b065b071b072a032a0a370a0726072b07171b072a0a270b17072b571a5ba75) = box30328_26_gram183_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x53b7a372b3a032a0a37232a0a37232a086b5a37232a06370a3726372607276b032a0a3726072605276b065b032a0a37271b072a032a092a6a372a07260726052b071a6b076b065b071b072a032a0a672a372a07260726052b07176b065b071b072a032a0a370a0726072b07171b072a0a270b17072b571a5ba75 box30328_26_gram183_run0_eq (box30328_26_gram183_run32_eq)

private def box30328_26_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram183_run32 0 0 0 5 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram183_left : Option (Grid 12) := box30328_26_gram183_leftRows.map Grid.ofRows
private theorem box30328_26_gram183_left_eq : splitChild? row30328Orientation.signs box30328_26_gram183_run32 0 0 0 5 (129547090978453) false = box30328_26_gram183_left := by decide +kernel

private def box30328_26_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram183_run32 0 0 0 5 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram183_right : Option (Grid 12) := box30328_26_gram183_rightRows.map Grid.ofRows
private theorem box30328_26_gram183_right_eq : splitChild? row30328Orientation.signs box30328_26_gram183_run32 0 0 0 5 (129547090978453) true = box30328_26_gram183_right := by decide +kernel

private def box30328_26_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram183_left.bind (run row30328Orientation.signs 32 0x9184987291728172873297a092b682b690b6865382536372b9a0321063b882b68765865390a26372a07276b065b053a0b2a0ba70a2703170ba5071207210321063b831b78653a3726372b052a05165b032a02150))).map Grid.toRows)
private def box30328_26_gram184_run0 : Option (Grid 12) := box30328_26_gram184_run0Rows.map Grid.ofRows
private theorem box30328_26_gram184_run0_eq : (box30328_26_gram183_left.bind (run row30328Orientation.signs 32 0x9184987291728172873297a092b682b690b6865382536372b9a0321063b882b68765865390a26372a07276b065b053a0b2a0ba70a2703170ba5071207210321063b831b78653a3726372b052a05165b032a02150)) = box30328_26_gram184_run0 := by decide +kernel

private def box30328_26_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram184_run0.bind (run row30328Orientation.signs 10 0x9184987291728172873297a092b682b690b68653))).map Grid.toRows)
private def box30328_26_gram184_run32 : Option (Grid 12) := box30328_26_gram184_run32Rows.map Grid.ofRows
private theorem box30328_26_gram184_run32_eq : (box30328_26_gram184_run0.bind (run row30328Orientation.signs 10 0x9184987291728172873297a092b682b690b68653)) = box30328_26_gram184_run32 := by decide +kernel

private theorem box30328_26_gram184_run : box30328_26_gram183_left.bind (run row30328Orientation.signs 42 0x9184987291728172873297a092b682b690b6865382536372b9a0321063b882b68765865390a26372a07276b065b053a0b2a0ba70a2703170ba5071207210321063b831b78653a3726372b052a05165b032a02150) = box30328_26_gram184_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x9184987291728172873297a092b682b690b6865382536372b9a0321063b882b68765865390a26372a07276b065b053a0b2a0ba70a2703170ba5071207210321063b831b78653a3726372b052a05165b032a02150 box30328_26_gram184_run0_eq (box30328_26_gram184_run32_eq)

def box30328_26_gram184 : Tree 12 := .close 42 0x9184987291728172873297a092b682b690b6865382536372b9a0321063b882b68765865390a26372a07276b065b053a0b2a0ba70a2703170ba5071207210321063b831b78653a3726372b052a05165b032a02150
private theorem box30328_26_gram184_checked : box30328_26_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram183_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram184_run (by decide +kernel)

private def box30328_26_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram183_right.bind (run row30328Orientation.signs 32 0x218581949184987291728172873282b692768653825376b065b097a082b690b690768653637290726072b07176b065b071b0b9a097a0b2a072a063b853b786536372a072907297a032a0b37090a2a372b3a072a032a0ba70a270b170b052a0512150))).map Grid.toRows)
private def box30328_26_gram185_run0 : Option (Grid 12) := box30328_26_gram185_run0Rows.map Grid.ofRows
private theorem box30328_26_gram185_run0_eq : (box30328_26_gram183_right.bind (run row30328Orientation.signs 32 0x218581949184987291728172873282b692768653825376b065b097a082b690b690768653637290726072b07176b065b071b0b9a097a0b2a072a063b853b786536372a072907297a032a0b37090a2a372b3a072a032a0ba70a270b170b052a0512150)) = box30328_26_gram185_run0 := by decide +kernel

private def box30328_26_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram185_run0.bind (run row30328Orientation.signs 17 0x218581949184987291728172873282b692768653825376b065b097a082b690b69076))).map Grid.toRows)
private def box30328_26_gram185_run32 : Option (Grid 12) := box30328_26_gram185_run32Rows.map Grid.ofRows
private theorem box30328_26_gram185_run32_eq : (box30328_26_gram185_run0.bind (run row30328Orientation.signs 17 0x218581949184987291728172873282b692768653825376b065b097a082b690b69076)) = box30328_26_gram185_run32 := by decide +kernel

private theorem box30328_26_gram185_run : box30328_26_gram183_right.bind (run row30328Orientation.signs 49 0x218581949184987291728172873282b692768653825376b065b097a082b690b690768653637290726072b07176b065b071b0b9a097a0b2a072a063b853b786536372a072907297a032a0b37090a2a372b3a072a032a0ba70a270b170b052a0512150) = box30328_26_gram185_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x218581949184987291728172873282b692768653825376b065b097a082b690b690768653637290726072b07176b065b071b0b9a097a0b2a072a063b853b786536372a072907297a032a0b37090a2a372b3a072a032a0ba70a270b170b052a0512150 box30328_26_gram185_run0_eq (box30328_26_gram185_run32_eq)

def box30328_26_gram185 : Tree 12 := .close 49 0x218581949184987291728172873282b692768653825376b065b097a082b690b690768653637290726072b07176b065b071b0b9a097a0b2a072a063b853b786536372a072907297a032a0b37090a2a372b3a072a032a0ba70a270b170b052a0512150
private theorem box30328_26_gram185_checked : box30328_26_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram183_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram185_run (by decide +kernel)

def box30328_26_gram183 : Tree 12 := .split 61 0x53b7a372b3a032a0a37232a0a37232a086b5a37232a06370a3726372607276b032a0a3726072605276b065b032a0a37271b072a032a092a6a372a07260726052b071a6b076b065b071b072a032a0a672a372a07260726052b07176b065b071b072a032a0a370a0726072b07171b072a0a270b17072b571a5ba75 0 5 (129547090978453) box30328_26_gram184 box30328_26_gram185
private theorem box30328_26_gram183_checked : box30328_26_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram182_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram183_run box30328_26_gram183_left_eq box30328_26_gram183_right_eq box30328_26_gram184_checked box30328_26_gram185_checked

private def box30328_26_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram182_right.bind (run row30328Orientation.signs 6 0x20a7a2b572b5ba75b275a075))).map Grid.toRows)
private def box30328_26_gram186_run0 : Option (Grid 12) := box30328_26_gram186_run0Rows.map Grid.ofRows
private theorem box30328_26_gram186_run0_eq : (box30328_26_gram182_right.bind (run row30328Orientation.signs 6 0x20a7a2b572b5ba75b275a075)) = box30328_26_gram186_run0 := by decide +kernel

private theorem box30328_26_gram186_run : box30328_26_gram182_right.bind (run row30328Orientation.signs 6 0x20a7a2b572b5ba75b275a075) = box30328_26_gram186_run0 :=
  box30328_26_gram186_run0_eq

def box30328_26_gram186 : Tree 12 := .close 6 0x20a7a2b572b5ba75b275a075
private theorem box30328_26_gram186_checked : box30328_26_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram182_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram186_run (by decide +kernel)

def box30328_26_gram182 : Tree 12 := .split 16 0x72a0a072a051a1b071b0b2a0ba7072b5b0a5b052b271a05171b072a0ba70a120 5 7 (-188398786697939) box30328_26_gram183 box30328_26_gram186
private theorem box30328_26_gram182_checked : box30328_26_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram180_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram182_run box30328_26_gram182_left_eq box30328_26_gram182_right_eq box30328_26_gram183_checked box30328_26_gram186_checked

def box30328_26_gram180 : Tree 12 := .split 93 0x72b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a072b052a05172a0ba70a12072b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a072b052a05172a0ba7072b5a1b5b2a5a072b052a051ba7072b5a1b5b2a5b0a5a07272a0ba70a07272a0b0a5b052a0512150 0 7 (50318914074800) box30328_26_gram181 box30328_26_gram182
theorem box30328_26_gram180_checked : box30328_26_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram179_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram180_run box30328_26_gram180_left_eq box30328_26_gram180_right_eq box30328_26_gram181_checked box30328_26_gram182_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
