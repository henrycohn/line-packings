module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram267_left.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_23_gram268_run0 : Option (Grid 12) := box30328_23_gram268_run0Rows.map Grid.ofRows
private theorem box30328_23_gram268_run0_eq : (box30328_23_gram267_left.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_23_gram268_run0 := by decide +kernel

private theorem box30328_23_gram268_run : box30328_23_gram267_left.bind (run row30328Orientation.signs 2 0x31202150) = box30328_23_gram268_run0 :=
  box30328_23_gram268_run0_eq

private def box30328_23_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram268_run0 0 0 0 7 (94359057447178) false).map Grid.toRows)
private def box30328_23_gram268_left : Option (Grid 12) := box30328_23_gram268_leftRows.map Grid.ofRows
private theorem box30328_23_gram268_left_eq : splitChild? row30328Orientation.signs box30328_23_gram268_run0 0 0 0 7 (94359057447178) false = box30328_23_gram268_left := by decide +kernel

private def box30328_23_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram268_run0 0 0 0 7 (94359057447178) true).map Grid.toRows)
private def box30328_23_gram268_right : Option (Grid 12) := box30328_23_gram268_rightRows.map Grid.ofRows
private theorem box30328_23_gram268_right_eq : splitChild? row30328Orientation.signs box30328_23_gram268_run0 0 0 0 7 (94359057447178) true = box30328_23_gram268_right := by decide +kernel

private theorem box30328_23_gram269_run : box30328_23_gram268_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram268_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram268_left

private def box30328_23_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram268_left 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram269_left : Option (Grid 12) := box30328_23_gram269_leftRows.map Grid.ofRows
private theorem box30328_23_gram269_left_eq : splitChild? row30328Orientation.signs box30328_23_gram268_left 0 0 5 7 (-145926923221783) false = box30328_23_gram269_left := by decide +kernel

private def box30328_23_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram268_left 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram269_right : Option (Grid 12) := box30328_23_gram269_rightRows.map Grid.ofRows
private theorem box30328_23_gram269_right_eq : splitChild? row30328Orientation.signs box30328_23_gram268_left 0 0 5 7 (-145926923221783) true = box30328_23_gram269_right := by decide +kernel

private def box30328_23_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram269_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram270_run0 : Option (Grid 12) := box30328_23_gram270_run0Rows.map Grid.ofRows
private theorem box30328_23_gram270_run0_eq : (box30328_23_gram269_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_23_gram270_run0 := by decide +kernel

private theorem box30328_23_gram270_run : box30328_23_gram269_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_23_gram270_run0 :=
  box30328_23_gram270_run0_eq

def box30328_23_gram270 : Tree 12 := .close 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_23_gram270_checked : box30328_23_gram270.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram269_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram270_run (by decide +kernel)

private def box30328_23_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram269_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75))).map Grid.toRows)
private def box30328_23_gram271_run0 : Option (Grid 12) := box30328_23_gram271_run0Rows.map Grid.ofRows
private theorem box30328_23_gram271_run0_eq : (box30328_23_gram269_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75)) = box30328_23_gram271_run0 := by decide +kernel

private theorem box30328_23_gram271_run : box30328_23_gram269_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75) = box30328_23_gram271_run0 :=
  box30328_23_gram271_run0_eq

def box30328_23_gram271 : Tree 12 := .close 9 0x70a5a075a051a120a0b7a0b5b052b2a5ba75
private theorem box30328_23_gram271_checked : box30328_23_gram271.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram269_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram271_run (by decide +kernel)

def box30328_23_gram269 : Tree 12 := .split 0 0x0 5 7 (-145926923221783) box30328_23_gram270 box30328_23_gram271
private theorem box30328_23_gram269_checked : box30328_23_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram268_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram269_run box30328_23_gram269_left_eq box30328_23_gram269_right_eq box30328_23_gram270_checked box30328_23_gram271_checked

private def box30328_23_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram268_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a073a67272507230))).map Grid.toRows)
private def box30328_23_gram272_run0 : Option (Grid 12) := box30328_23_gram272_run0Rows.map Grid.ofRows
private theorem box30328_23_gram272_run0_eq : (box30328_23_gram268_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a073a67272507230)) = box30328_23_gram272_run0 := by decide +kernel

private theorem box30328_23_gram272_run : box30328_23_gram268_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a073a67272507230) = box30328_23_gram272_run0 :=
  box30328_23_gram272_run0_eq

private def box30328_23_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram272_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram272_left : Option (Grid 12) := box30328_23_gram272_leftRows.map Grid.ofRows
private theorem box30328_23_gram272_left_eq : splitChild? row30328Orientation.signs box30328_23_gram272_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram272_left := by decide +kernel

private def box30328_23_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram272_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram272_right : Option (Grid 12) := box30328_23_gram272_rightRows.map Grid.ofRows
private theorem box30328_23_gram272_right_eq : splitChild? row30328Orientation.signs box30328_23_gram272_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram272_right := by decide +kernel

private def box30328_23_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram272_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75))).map Grid.toRows)
private def box30328_23_gram273_run0 : Option (Grid 12) := box30328_23_gram273_run0Rows.map Grid.ofRows
private theorem box30328_23_gram273_run0_eq : (box30328_23_gram272_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75)) = box30328_23_gram273_run0 := by decide +kernel

private theorem box30328_23_gram273_run : box30328_23_gram272_left.bind (run row30328Orientation.signs 4 0x71a5a051a1b5ba75) = box30328_23_gram273_run0 :=
  box30328_23_gram273_run0_eq

private def box30328_23_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram273_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram273_left : Option (Grid 12) := box30328_23_gram273_leftRows.map Grid.ofRows
private theorem box30328_23_gram273_left_eq : splitChild? row30328Orientation.signs box30328_23_gram273_run0 0 0 0 7 (105745263104631) false = box30328_23_gram273_left := by decide +kernel

private def box30328_23_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram273_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram273_right : Option (Grid 12) := box30328_23_gram273_rightRows.map Grid.ofRows
private theorem box30328_23_gram273_right_eq : splitChild? row30328Orientation.signs box30328_23_gram273_run0 0 0 0 7 (105745263104631) true = box30328_23_gram273_right := by decide +kernel

private def box30328_23_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram273_left.bind (run row30328Orientation.signs 32 0xa0b7b0a771a5b052a051b2a0a120a0b7b0a7b052a051a1b0b210a0b7b0a7b052a051b2a0a120a0b7b052b210b0a7a051a120a07272a0a072a05172a0a120a07272a0a051a120a07272a0a072a05172a0a1b7a07271207210))).map Grid.toRows)
private def box30328_23_gram274_run0 : Option (Grid 12) := box30328_23_gram274_run0Rows.map Grid.ofRows
private theorem box30328_23_gram274_run0_eq : (box30328_23_gram273_left.bind (run row30328Orientation.signs 32 0xa0b7b0a771a5b052a051b2a0a120a0b7b0a7b052a051a1b0b210a0b7b0a7b052a051b2a0a120a0b7b052b210b0a7a051a120a07272a0a072a05172a0a120a07272a0a051a120a07272a0a072a05172a0a1b7a07271207210)) = box30328_23_gram274_run0 := by decide +kernel

private def box30328_23_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram274_run0.bind (run row30328Orientation.signs 12 0xa0b7b0a771a5b052a051b2a0a120a0b7b0a7b052a051a1b0))).map Grid.toRows)
private def box30328_23_gram274_run32 : Option (Grid 12) := box30328_23_gram274_run32Rows.map Grid.ofRows
private theorem box30328_23_gram274_run32_eq : (box30328_23_gram274_run0.bind (run row30328Orientation.signs 12 0xa0b7b0a771a5b052a051b2a0a120a0b7b0a7b052a051a1b0)) = box30328_23_gram274_run32 := by decide +kernel

private theorem box30328_23_gram274_run : box30328_23_gram273_left.bind (run row30328Orientation.signs 44 0xa0b7b0a771a5b052a051b2a0a120a0b7b0a7b052a051a1b0b210a0b7b0a7b052a051b2a0a120a0b7b052b210b0a7a051a120a07272a0a072a05172a0a120a07272a0a051a120a07272a0a072a05172a0a1b7a07271207210) = box30328_23_gram274_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0xa0b7b0a771a5b052a051b2a0a120a0b7b0a7b052a051a1b0b210a0b7b0a7b052a051b2a0a120a0b7b052b210b0a7a051a120a07272a0a072a05172a0a120a07272a0a051a120a07272a0a072a05172a0a1b7a07271207210 box30328_23_gram274_run0_eq (box30328_23_gram274_run32_eq)

private def box30328_23_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram274_run32 0 0 0 5 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram274_left : Option (Grid 12) := box30328_23_gram274_leftRows.map Grid.ofRows
private theorem box30328_23_gram274_left_eq : splitChild? row30328Orientation.signs box30328_23_gram274_run32 0 0 0 5 (128517674419536) false = box30328_23_gram274_left := by decide +kernel

private def box30328_23_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram274_run32 0 0 0 5 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram274_right : Option (Grid 12) := box30328_23_gram274_rightRows.map Grid.ofRows
private theorem box30328_23_gram274_right_eq : splitChild? row30328Orientation.signs box30328_23_gram274_run32 0 0 0 5 (128517674419536) true = box30328_23_gram274_right := by decide +kernel

private def box30328_23_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram274_left.bind (run row30328Orientation.signs 11 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051))).map Grid.toRows)
private def box30328_23_gram275_run0 : Option (Grid 12) := box30328_23_gram275_run0Rows.map Grid.ofRows
private theorem box30328_23_gram275_run0_eq : (box30328_23_gram274_left.bind (run row30328Orientation.signs 11 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051)) = box30328_23_gram275_run0 := by decide +kernel

private theorem box30328_23_gram275_run : box30328_23_gram274_left.bind (run row30328Orientation.signs 11 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051) = box30328_23_gram275_run0 :=
  box30328_23_gram275_run0_eq

def box30328_23_gram275 : Tree 12 := .close 11 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051
private theorem box30328_23_gram275_checked : box30328_23_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram274_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram275_run (by decide +kernel)

private def box30328_23_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram274_right.bind (run row30328Orientation.signs 32 0x76507620652060b880b672b5b26565838073865363726072b0715310321063b8b1a58675a17587656572b3a0a370317071207210a0b772b571a5a1723172b052b271327071203120721072b571a5a172b27171b072a02150))).map Grid.toRows)
private def box30328_23_gram276_run0 : Option (Grid 12) := box30328_23_gram276_run0Rows.map Grid.ofRows
private theorem box30328_23_gram276_run0_eq : (box30328_23_gram274_right.bind (run row30328Orientation.signs 32 0x76507620652060b880b672b5b26565838073865363726072b0715310321063b8b1a58675a17587656572b3a0a370317071207210a0b772b571a5a1723172b052b271327071203120721072b571a5a172b27171b072a02150)) = box30328_23_gram276_run0 := by decide +kernel

private def box30328_23_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram276_run0.bind (run row30328Orientation.signs 12 0x76507620652060b880b672b5b26565838073865363726072))).map Grid.toRows)
private def box30328_23_gram276_run32 : Option (Grid 12) := box30328_23_gram276_run32Rows.map Grid.ofRows
private theorem box30328_23_gram276_run32_eq : (box30328_23_gram276_run0.bind (run row30328Orientation.signs 12 0x76507620652060b880b672b5b26565838073865363726072)) = box30328_23_gram276_run32 := by decide +kernel

private theorem box30328_23_gram276_run : box30328_23_gram274_right.bind (run row30328Orientation.signs 44 0x76507620652060b880b672b5b26565838073865363726072b0715310321063b8b1a58675a17587656572b3a0a370317071207210a0b772b571a5a1723172b052b271327071203120721072b571a5a172b27171b072a02150) = box30328_23_gram276_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x76507620652060b880b672b5b26565838073865363726072b0715310321063b8b1a58675a17587656572b3a0a370317071207210a0b772b571a5a1723172b052b271327071203120721072b571a5a172b27171b072a02150 box30328_23_gram276_run0_eq (box30328_23_gram276_run32_eq)

def box30328_23_gram276 : Tree 12 := .close 44 0x76507620652060b880b672b5b26565838073865363726072b0715310321063b8b1a58675a17587656572b3a0a370317071207210a0b772b571a5a1723172b052b271327071203120721072b571a5a172b27171b072a02150
private theorem box30328_23_gram276_checked : box30328_23_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram274_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram276_run (by decide +kernel)

def box30328_23_gram274 : Tree 12 := .split 44 0xa0b7b0a771a5b052a051b2a0a120a0b7b0a7b052a051a1b0b210a0b7b0a7b052a051b2a0a120a0b7b052b210b0a7a051a120a07272a0a072a05172a0a120a07272a0a051a120a07272a0a072a05172a0a1b7a07271207210 0 5 (128517674419536) box30328_23_gram275 box30328_23_gram276
private theorem box30328_23_gram274_checked : box30328_23_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram273_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram274_run box30328_23_gram274_left_eq box30328_23_gram274_right_eq box30328_23_gram275_checked box30328_23_gram276_checked

private def box30328_23_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram273_right.bind (run row30328Orientation.signs 10 0x71a5a120a07272a0a07272a07120a073a0727230))).map Grid.toRows)
private def box30328_23_gram277_run0 : Option (Grid 12) := box30328_23_gram277_run0Rows.map Grid.ofRows
private theorem box30328_23_gram277_run0_eq : (box30328_23_gram273_right.bind (run row30328Orientation.signs 10 0x71a5a120a07272a0a07272a07120a073a0727230)) = box30328_23_gram277_run0 := by decide +kernel

private theorem box30328_23_gram277_run : box30328_23_gram273_right.bind (run row30328Orientation.signs 10 0x71a5a120a07272a0a07272a07120a073a0727230) = box30328_23_gram277_run0 :=
  box30328_23_gram277_run0_eq

private def box30328_23_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram277_run0 0 0 0 5 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram277_left : Option (Grid 12) := box30328_23_gram277_leftRows.map Grid.ofRows
private theorem box30328_23_gram277_left_eq : splitChild? row30328Orientation.signs box30328_23_gram277_run0 0 0 0 5 (128517674419536) false = box30328_23_gram277_left := by decide +kernel

private def box30328_23_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram277_run0 0 0 0 5 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram277_right : Option (Grid 12) := box30328_23_gram277_rightRows.map Grid.ofRows
private theorem box30328_23_gram277_right_eq : splitChild? row30328Orientation.signs box30328_23_gram277_run0 0 0 0 5 (128517674419536) true = box30328_23_gram277_right := by decide +kernel

private def box30328_23_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram277_left.bind (run row30328Orientation.signs 28 0x8276867587538253537082305320321053b7807365b03170b31031726072b052b271b07132707210b0a7b1a571a5a175a120712031202150))).map Grid.toRows)
private def box30328_23_gram278_run0 : Option (Grid 12) := box30328_23_gram278_run0Rows.map Grid.ofRows
private theorem box30328_23_gram278_run0_eq : (box30328_23_gram277_left.bind (run row30328Orientation.signs 28 0x8276867587538253537082305320321053b7807365b03170b31031726072b052b271b07132707210b0a7b1a571a5a175a120712031202150)) = box30328_23_gram278_run0 := by decide +kernel

private theorem box30328_23_gram278_run : box30328_23_gram277_left.bind (run row30328Orientation.signs 28 0x8276867587538253537082305320321053b7807365b03170b31031726072b052b271b07132707210b0a7b1a571a5a175a120712031202150) = box30328_23_gram278_run0 :=
  box30328_23_gram278_run0_eq

def box30328_23_gram278 : Tree 12 := .close 28 0x8276867587538253537082305320321053b7807365b03170b31031726072b052b271b07132707210b0a7b1a571a5a175a120712031202150
private theorem box30328_23_gram278_checked : box30328_23_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram277_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram278_run (by decide +kernel)

private def box30328_23_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram277_right.bind (run row30328Orientation.signs 32 0x827672b5b2657683658386738273637287628732653272a063b882b6a253a3726372a07286a08073a8538753a2538253a672a372a0726072823053103210a8b753b78073875372a0b3703170531053b7b0733172a051b3a032a072b571a5a372a172a072b052b271b071a0513270721071a5a17271203120721071a5b0a5a17272a02150))).map Grid.toRows)
private def box30328_23_gram279_run0 : Option (Grid 12) := box30328_23_gram279_run0Rows.map Grid.ofRows
private theorem box30328_23_gram279_run0_eq : (box30328_23_gram277_right.bind (run row30328Orientation.signs 32 0x827672b5b2657683658386738273637287628732653272a063b882b6a253a3726372a07286a08073a8538753a2538253a672a372a0726072823053103210a8b753b78073875372a0b3703170531053b7b0733172a051b3a032a072b571a5a372a172a072b052b271b071a0513270721071a5a17271203120721071a5b0a5a17272a02150)) = box30328_23_gram279_run0 := by decide +kernel

private def box30328_23_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram279_run0.bind (run row30328Orientation.signs 32 0x827672b5b2657683658386738273637287628732653272a063b882b6a253a3726372a07286a08073a8538753a2538253a672a372a0726072823053103210a8b753b78073))).map Grid.toRows)
private def box30328_23_gram279_run32 : Option (Grid 12) := box30328_23_gram279_run32Rows.map Grid.ofRows
private theorem box30328_23_gram279_run32_eq : (box30328_23_gram279_run0.bind (run row30328Orientation.signs 32 0x827672b5b2657683658386738273637287628732653272a063b882b6a253a3726372a07286a08073a8538753a2538253a672a372a0726072823053103210a8b753b78073)) = box30328_23_gram279_run32 := by decide +kernel

private def box30328_23_gram279_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram279_run32.bind (run row30328Orientation.signs 2 0x827672b5))).map Grid.toRows)
private def box30328_23_gram279_run64 : Option (Grid 12) := box30328_23_gram279_run64Rows.map Grid.ofRows
private theorem box30328_23_gram279_run64_eq : (box30328_23_gram279_run32.bind (run row30328Orientation.signs 2 0x827672b5)) = box30328_23_gram279_run64 := by decide +kernel

private theorem box30328_23_gram279_run : box30328_23_gram277_right.bind (run row30328Orientation.signs 66 0x827672b5b2657683658386738273637287628732653272a063b882b6a253a3726372a07286a08073a8538753a2538253a672a372a0726072823053103210a8b753b78073875372a0b3703170531053b7b0733172a051b3a032a072b571a5a372a172a072b052b271b071a0513270721071a5a17271203120721071a5b0a5a17272a02150) = box30328_23_gram279_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x827672b5b2657683658386738273637287628732653272a063b882b6a253a3726372a07286a08073a8538753a2538253a672a372a0726072823053103210a8b753b78073875372a0b3703170531053b7b0733172a051b3a032a072b571a5a372a172a072b052b271b071a0513270721071a5a17271203120721071a5b0a5a17272a02150 box30328_23_gram279_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x827672b5b2657683658386738273637287628732653272a063b882b6a253a3726372a07286a08073a8538753a2538253a672a372a0726072823053103210a8b753b78073 box30328_23_gram279_run32_eq (box30328_23_gram279_run64_eq))

def box30328_23_gram279 : Tree 12 := .close 66 0x827672b5b2657683658386738273637287628732653272a063b882b6a253a3726372a07286a08073a8538753a2538253a672a372a0726072823053103210a8b753b78073875372a0b3703170531053b7b0733172a051b3a032a072b571a5a372a172a072b052b271b071a0513270721071a5a17271203120721071a5b0a5a17272a02150
private theorem box30328_23_gram279_checked : box30328_23_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram277_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram279_run (by decide +kernel)

def box30328_23_gram277 : Tree 12 := .split 10 0x71a5a120a07272a0a07272a07120a073a0727230 0 5 (128517674419536) box30328_23_gram278 box30328_23_gram279
private theorem box30328_23_gram277_checked : box30328_23_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram273_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram277_run box30328_23_gram277_left_eq box30328_23_gram277_right_eq box30328_23_gram278_checked box30328_23_gram279_checked

def box30328_23_gram273 : Tree 12 := .split 4 0x71a5a051a1b5ba75 0 7 (105745263104631) box30328_23_gram274 box30328_23_gram277
private theorem box30328_23_gram273_checked : box30328_23_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram272_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram273_run box30328_23_gram273_left_eq box30328_23_gram273_right_eq box30328_23_gram274_checked box30328_23_gram277_checked

private def box30328_23_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram272_right.bind (run row30328Orientation.signs 32 0x7053538285325310321053b782b68273865365726372537272a032a0b37031705320b31063b853b731b7b0a7a2b5b1a571a58675b27587656572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6a0b5b052a6b7b2a6ba75a672))).map Grid.toRows)
private def box30328_23_gram280_run0 : Option (Grid 12) := box30328_23_gram280_run0Rows.map Grid.ofRows
private theorem box30328_23_gram280_run0_eq : (box30328_23_gram272_right.bind (run row30328Orientation.signs 32 0x7053538285325310321053b782b68273865365726372537272a032a0b37031705320b31063b853b731b7b0a7a2b5b1a571a58675b27587656572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6a0b5b052a6b7b2a6ba75a672)) = box30328_23_gram280_run0 := by decide +kernel

private def box30328_23_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram280_run0.bind (run row30328Orientation.signs 32 0x7053538285325310321053b782b68273865365726372537272a032a0b37031705320b31063b853b731b7b0a7a2b5b1a571a58675b27587656572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7b052))).map Grid.toRows)
private def box30328_23_gram280_run32 : Option (Grid 12) := box30328_23_gram280_run32Rows.map Grid.ofRows
private theorem box30328_23_gram280_run32_eq : (box30328_23_gram280_run0.bind (run row30328Orientation.signs 32 0x7053538285325310321053b782b68273865365726372537272a032a0b37031705320b31063b853b731b7b0a7a2b5b1a571a58675b27587656572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7b052)) = box30328_23_gram280_run32 := by decide +kernel

private def box30328_23_gram280_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram280_run32.bind (run row30328Orientation.signs 16 0x7053538285325310321053b782b68273865365726372537272a032a0b3703170))).map Grid.toRows)
private def box30328_23_gram280_run64 : Option (Grid 12) := box30328_23_gram280_run64Rows.map Grid.ofRows
private theorem box30328_23_gram280_run64_eq : (box30328_23_gram280_run32.bind (run row30328Orientation.signs 16 0x7053538285325310321053b782b68273865365726372537272a032a0b3703170)) = box30328_23_gram280_run64 := by decide +kernel

private theorem box30328_23_gram280_run : box30328_23_gram272_right.bind (run row30328Orientation.signs 80 0x7053538285325310321053b782b68273865365726372537272a032a0b37031705320b31063b853b731b7b0a7a2b5b1a571a58675b27587656572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6a0b5b052a6b7b2a6ba75a672) = box30328_23_gram280_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x7053538285325310321053b782b68273865365726372537272a032a0b37031705320b31063b853b731b7b0a7a2b5b1a571a58675b27587656572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6a0b5b052a6b7b2a6ba75a672 box30328_23_gram280_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x7053538285325310321053b782b68273865365726372537272a032a0b37031705320b31063b853b731b7b0a7a2b5b1a571a58675b27587656572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7b052 box30328_23_gram280_run32_eq (box30328_23_gram280_run64_eq))

def box30328_23_gram280 : Tree 12 := .close 80 0x7053538285325310321053b782b68273865365726372537272a032a0b37031705320b31063b853b731b7b0a7a2b5b1a571a58675b27587656572a372a051b3a072a032a0a370a1207120a0b7b3a7a2b572b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120a0b7b2a6a672b05272a0a0b7b2a6a672b05272a0a0b7b2a6a0b5b052a6b7b2a6ba75a672
private theorem box30328_23_gram280_checked : box30328_23_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram272_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram280_run (by decide +kernel)

def box30328_23_gram272 : Tree 12 := .split 7 0x72a6a67272a6a073a67272507230 5 7 (-145926923221783) box30328_23_gram273 box30328_23_gram280
private theorem box30328_23_gram272_checked : box30328_23_gram272.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram268_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram272_run box30328_23_gram272_left_eq box30328_23_gram272_right_eq box30328_23_gram273_checked box30328_23_gram280_checked

def box30328_23_gram268 : Tree 12 := .split 2 0x31202150 0 7 (94359057447178) box30328_23_gram269 box30328_23_gram272
theorem box30328_23_gram268_checked : box30328_23_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram267_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram268_run box30328_23_gram268_left_eq box30328_23_gram268_right_eq box30328_23_gram269_checked box30328_23_gram272_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
