module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_10_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram283_left.bind (run row30328Orientation.signs 3 0x3120a0b52150))).map Grid.toRows)
private def box30328_10_gram284_run0 : Option (Grid 12) := box30328_10_gram284_run0Rows.map Grid.ofRows
private theorem box30328_10_gram284_run0_eq : (box30328_10_gram283_left.bind (run row30328Orientation.signs 3 0x3120a0b52150)) = box30328_10_gram284_run0 := by decide +kernel

private theorem box30328_10_gram284_run : box30328_10_gram283_left.bind (run row30328Orientation.signs 3 0x3120a0b52150) = box30328_10_gram284_run0 :=
  box30328_10_gram284_run0_eq

private def box30328_10_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram284_run0 0 0 0 7 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram284_left : Option (Grid 12) := box30328_10_gram284_leftRows.map Grid.ofRows
private theorem box30328_10_gram284_left_eq : splitChild? row30328Orientation.signs box30328_10_gram284_run0 0 0 0 7 (135756195730783) false = box30328_10_gram284_left := by decide +kernel

private def box30328_10_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram284_run0 0 0 0 7 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram284_right : Option (Grid 12) := box30328_10_gram284_rightRows.map Grid.ofRows
private theorem box30328_10_gram284_right_eq : splitChild? row30328Orientation.signs box30328_10_gram284_run0 0 0 0 7 (135756195730783) true = box30328_10_gram284_right := by decide +kernel

private def box30328_10_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram284_left.bind (run row30328Orientation.signs 26 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a03270a07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_10_gram285_run0 : Option (Grid 12) := box30328_10_gram285_run0Rows.map Grid.ofRows
private theorem box30328_10_gram285_run0_eq : (box30328_10_gram284_left.bind (run row30328Orientation.signs 26 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a03270a07272a0a07272a0a07272a0)) = box30328_10_gram285_run0 := by decide +kernel

private theorem box30328_10_gram285_run : box30328_10_gram284_left.bind (run row30328Orientation.signs 26 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a03270a07272a0a07272a0a07272a0) = box30328_10_gram285_run0 :=
  box30328_10_gram285_run0_eq

private def box30328_10_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram285_run0 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram285_left : Option (Grid 12) := box30328_10_gram285_leftRows.map Grid.ofRows
private theorem box30328_10_gram285_left_eq : splitChild? row30328Orientation.signs box30328_10_gram285_run0 0 0 5 7 (-139057128377980) false = box30328_10_gram285_left := by decide +kernel

private def box30328_10_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram285_run0 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram285_right : Option (Grid 12) := box30328_10_gram285_rightRows.map Grid.ofRows
private theorem box30328_10_gram285_right_eq : splitChild? row30328Orientation.signs box30328_10_gram285_run0 0 0 5 7 (-139057128377980) true = box30328_10_gram285_right := by decide +kernel

private def box30328_10_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram285_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_10_gram286_run0 : Option (Grid 12) := box30328_10_gram286_run0Rows.map Grid.ofRows
private theorem box30328_10_gram286_run0_eq : (box30328_10_gram285_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_10_gram286_run0 := by decide +kernel

private theorem box30328_10_gram286_run : box30328_10_gram285_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_10_gram286_run0 :=
  box30328_10_gram286_run0_eq

private def box30328_10_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram286_run0 0 0 0 5 (124078931581473) false).map Grid.toRows)
private def box30328_10_gram286_left : Option (Grid 12) := box30328_10_gram286_leftRows.map Grid.ofRows
private theorem box30328_10_gram286_left_eq : splitChild? row30328Orientation.signs box30328_10_gram286_run0 0 0 0 5 (124078931581473) false = box30328_10_gram286_left := by decide +kernel

private def box30328_10_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram286_run0 0 0 0 5 (124078931581473) true).map Grid.toRows)
private def box30328_10_gram286_right : Option (Grid 12) := box30328_10_gram286_rightRows.map Grid.ofRows
private theorem box30328_10_gram286_right_eq : splitChild? row30328Orientation.signs box30328_10_gram286_run0 0 0 0 5 (124078931581473) true = box30328_10_gram286_right := by decide +kernel

private def box30328_10_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram286_left.bind (run row30328Orientation.signs 32 0x768387536372876286b0865082305320321063b8b07380536072b352b052865031505310b2107210321053b7b3a571a5b0736572a372a17231726072b31053107210321053a771a5a17231727210321071a5b073b3a2a372a1723172b052b2713270721071a5a1b771a5712031202150))).map Grid.toRows)
private def box30328_10_gram287_run0 : Option (Grid 12) := box30328_10_gram287_run0Rows.map Grid.ofRows
private theorem box30328_10_gram287_run0_eq : (box30328_10_gram286_left.bind (run row30328Orientation.signs 32 0x768387536372876286b0865082305320321063b8b07380536072b352b052865031505310b2107210321053b7b3a571a5b0736572a372a17231726072b31053107210321053a771a5a17231727210321071a5b073b3a2a372a1723172b052b2713270721071a5a1b771a5712031202150)) = box30328_10_gram287_run0 := by decide +kernel

private def box30328_10_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram287_run0.bind (run row30328Orientation.signs 24 0x768387536372876286b0865082305320321063b8b07380536072b352b052865031505310b2107210321053b7b3a571a5))).map Grid.toRows)
private def box30328_10_gram287_run32 : Option (Grid 12) := box30328_10_gram287_run32Rows.map Grid.ofRows
private theorem box30328_10_gram287_run32_eq : (box30328_10_gram287_run0.bind (run row30328Orientation.signs 24 0x768387536372876286b0865082305320321063b8b07380536072b352b052865031505310b2107210321053b7b3a571a5)) = box30328_10_gram287_run32 := by decide +kernel

private theorem box30328_10_gram287_run : box30328_10_gram286_left.bind (run row30328Orientation.signs 56 0x768387536372876286b0865082305320321063b8b07380536072b352b052865031505310b2107210321053b7b3a571a5b0736572a372a17231726072b31053107210321053a771a5a17231727210321071a5b073b3a2a372a1723172b052b2713270721071a5a1b771a5712031202150) = box30328_10_gram287_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x768387536372876286b0865082305320321063b8b07380536072b352b052865031505310b2107210321053b7b3a571a5b0736572a372a17231726072b31053107210321053a771a5a17231727210321071a5b073b3a2a372a1723172b052b2713270721071a5a1b771a5712031202150 box30328_10_gram287_run0_eq (box30328_10_gram287_run32_eq)

def box30328_10_gram287 : Tree 12 := .close 56 0x768387536372876286b0865082305320321063b8b07380536072b352b052865031505310b2107210321053b7b3a571a5b0736572a372a17231726072b31053107210321053a771a5a17231727210321071a5b073b3a2a372a1723172b052b2713270721071a5a1b771a5712031202150
private theorem box30328_10_gram287_checked : box30328_10_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram286_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram287_run (by decide +kernel)

private def box30328_10_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram286_right.bind (run row30328Orientation.signs 12 0x71a5a17272a0a0b571a5b05271203120b210b0a5b0522150))).map Grid.toRows)
private def box30328_10_gram288_run0 : Option (Grid 12) := box30328_10_gram288_run0Rows.map Grid.ofRows
private theorem box30328_10_gram288_run0_eq : (box30328_10_gram286_right.bind (run row30328Orientation.signs 12 0x71a5a17272a0a0b571a5b05271203120b210b0a5b0522150)) = box30328_10_gram288_run0 := by decide +kernel

private theorem box30328_10_gram288_run : box30328_10_gram286_right.bind (run row30328Orientation.signs 12 0x71a5a17272a0a0b571a5b05271203120b210b0a5b0522150) = box30328_10_gram288_run0 :=
  box30328_10_gram288_run0_eq

private def box30328_10_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram288_run0 0 0 0 7 (124078931581473) false).map Grid.toRows)
private def box30328_10_gram288_left : Option (Grid 12) := box30328_10_gram288_leftRows.map Grid.ofRows
private theorem box30328_10_gram288_left_eq : splitChild? row30328Orientation.signs box30328_10_gram288_run0 0 0 0 7 (124078931581473) false = box30328_10_gram288_left := by decide +kernel

private def box30328_10_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram288_run0 0 0 0 7 (124078931581473) true).map Grid.toRows)
private def box30328_10_gram288_right : Option (Grid 12) := box30328_10_gram288_rightRows.map Grid.ofRows
private theorem box30328_10_gram288_right_eq : splitChild? row30328Orientation.signs box30328_10_gram288_run0 0 0 0 7 (124078931581473) true = box30328_10_gram288_right := by decide +kernel

private def box30328_10_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram288_left.bind (run row30328Orientation.signs 32 0x876363728762873272a08670321063b882b6867587b3a25382538053a372a07265b072a0b3703170823065105310321053b7b07361723172a0726072b052b271a051b3a03270721071a5b073b3a2a372a172a072b052b27172a0327071207210))).map Grid.toRows)
private def box30328_10_gram289_run0 : Option (Grid 12) := box30328_10_gram289_run0Rows.map Grid.ofRows
private theorem box30328_10_gram289_run0_eq : (box30328_10_gram288_left.bind (run row30328Orientation.signs 32 0x876363728762873272a08670321063b882b6867587b3a25382538053a372a07265b072a0b3703170823065105310321053b7b07361723172a0726072b052b271a051b3a03270721071a5b073b3a2a372a172a072b052b27172a0327071207210)) = box30328_10_gram289_run0 := by decide +kernel

private def box30328_10_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram289_run0.bind (run row30328Orientation.signs 16 0x876363728762873272a08670321063b882b6867587b3a25382538053a372a072))).map Grid.toRows)
private def box30328_10_gram289_run32 : Option (Grid 12) := box30328_10_gram289_run32Rows.map Grid.ofRows
private theorem box30328_10_gram289_run32_eq : (box30328_10_gram289_run0.bind (run row30328Orientation.signs 16 0x876363728762873272a08670321063b882b6867587b3a25382538053a372a072)) = box30328_10_gram289_run32 := by decide +kernel

private theorem box30328_10_gram289_run : box30328_10_gram288_left.bind (run row30328Orientation.signs 48 0x876363728762873272a08670321063b882b6867587b3a25382538053a372a07265b072a0b3703170823065105310321053b7b07361723172a0726072b052b271a051b3a03270721071a5b073b3a2a372a172a072b052b27172a0327071207210) = box30328_10_gram289_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x876363728762873272a08670321063b882b6867587b3a25382538053a372a07265b072a0b3703170823065105310321053b7b07361723172a0726072b052b271a051b3a03270721071a5b073b3a2a372a172a072b052b27172a0327071207210 box30328_10_gram289_run0_eq (box30328_10_gram289_run32_eq)

def box30328_10_gram289 : Tree 12 := .close 48 0x876363728762873272a08670321063b882b6867587b3a25382538053a372a07265b072a0b3703170823065105310321053b7b07361723172a0726072b052b271a051b3a03270721071a5b073b3a2a372a172a072b052b27172a0327071207210
private theorem box30328_10_gram289_checked : box30328_10_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram288_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram289_run (by decide +kernel)

private def box30328_10_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram288_right.bind (run row30328Orientation.signs 30 0x658385638653637265325310321063b853b7317086507130b31071a5b0736572a17231726072b052b271b3a072a032a0a0738073a372a07232707230))).map Grid.toRows)
private def box30328_10_gram290_run0 : Option (Grid 12) := box30328_10_gram290_run0Rows.map Grid.ofRows
private theorem box30328_10_gram290_run0_eq : (box30328_10_gram288_right.bind (run row30328Orientation.signs 30 0x658385638653637265325310321063b853b7317086507130b31071a5b0736572a17231726072b052b271b3a072a032a0a0738073a372a07232707230)) = box30328_10_gram290_run0 := by decide +kernel

private theorem box30328_10_gram290_run : box30328_10_gram288_right.bind (run row30328Orientation.signs 30 0x658385638653637265325310321063b853b7317086507130b31071a5b0736572a17231726072b052b271b3a072a032a0a0738073a372a07232707230) = box30328_10_gram290_run0 :=
  box30328_10_gram290_run0_eq

def box30328_10_gram290 : Tree 12 := .close 30 0x658385638653637265325310321063b853b7317086507130b31071a5b0736572a17231726072b052b271b3a072a032a0a0738073a372a07232707230
private theorem box30328_10_gram290_checked : box30328_10_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram288_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram290_run (by decide +kernel)

def box30328_10_gram288 : Tree 12 := .split 12 0x71a5a17272a0a0b571a5b05271203120b210b0a5b0522150 0 7 (124078931581473) box30328_10_gram289 box30328_10_gram290
private theorem box30328_10_gram288_checked : box30328_10_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram286_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram288_run box30328_10_gram288_left_eq box30328_10_gram288_right_eq box30328_10_gram289_checked box30328_10_gram290_checked

def box30328_10_gram286 : Tree 12 := .split 2 0xa1b5ba75 0 5 (124078931581473) box30328_10_gram287 box30328_10_gram288
private theorem box30328_10_gram286_checked : box30328_10_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram285_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram286_run box30328_10_gram286_left_eq box30328_10_gram286_right_eq box30328_10_gram287_checked box30328_10_gram288_checked

private def box30328_10_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram285_right.bind (run row30328Orientation.signs 32 0x63b853b731b772b5a0b5b1a571a5a175b07371b086a0b3a07130a120a3b7a0b7a2b571a5b0738053a6723152b052a051a8b0a1b0b3a05320b210a3b753b7a0b7b073b052b3a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372b052b3a032a0b210b073a372b3a032a0a37232a0b376a37232a06370a372607272a032a0a0b78073a372b05272a03270b210a8b7b3a7b0a787b5ba75a07272a0))).map Grid.toRows)
private def box30328_10_gram291_run0 : Option (Grid 12) := box30328_10_gram291_run0Rows.map Grid.ofRows
private theorem box30328_10_gram291_run0_eq : (box30328_10_gram285_right.bind (run row30328Orientation.signs 32 0x63b853b731b772b5a0b5b1a571a5a175b07371b086a0b3a07130a120a3b7a0b7a2b571a5b0738053a6723152b052a051a8b0a1b0b3a05320b210a3b753b7a0b7b073b052b3a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372b052b3a032a0b210b073a372b3a032a0a37232a0b376a37232a06370a372607272a032a0a0b78073a372b05272a03270b210a8b7b3a7b0a787b5ba75a07272a0)) = box30328_10_gram291_run0 := by decide +kernel

private def box30328_10_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram291_run0.bind (run row30328Orientation.signs 32 0x63b853b731b772b5a0b5b1a571a5a175b07371b086a0b3a07130a120a3b7a0b7a2b571a5b0738053a6723152b052a051a8b0a1b0b3a05320b210a3b753b7a0b7b073b052b3a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372))).map Grid.toRows)
private def box30328_10_gram291_run32 : Option (Grid 12) := box30328_10_gram291_run32Rows.map Grid.ofRows
private theorem box30328_10_gram291_run32_eq : (box30328_10_gram291_run0.bind (run row30328Orientation.signs 32 0x63b853b731b772b5a0b5b1a571a5a175b07371b086a0b3a07130a120a3b7a0b7a2b571a5b0738053a6723152b052a051a8b0a1b0b3a05320b210a3b753b7a0b7b073b052b3a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372)) = box30328_10_gram291_run32 := by decide +kernel

private def box30328_10_gram291_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram291_run32.bind (run row30328Orientation.signs 24 0x63b853b731b772b5a0b5b1a571a5a175b07371b086a0b3a07130a120a3b7a0b7a2b571a5b0738053a6723152b052a051))).map Grid.toRows)
private def box30328_10_gram291_run64 : Option (Grid 12) := box30328_10_gram291_run64Rows.map Grid.ofRows
private theorem box30328_10_gram291_run64_eq : (box30328_10_gram291_run32.bind (run row30328Orientation.signs 24 0x63b853b731b772b5a0b5b1a571a5a175b07371b086a0b3a07130a120a3b7a0b7a2b571a5b0738053a6723152b052a051)) = box30328_10_gram291_run64 := by decide +kernel

private theorem box30328_10_gram291_run : box30328_10_gram285_right.bind (run row30328Orientation.signs 88 0x63b853b731b772b5a0b5b1a571a5a175b07371b086a0b3a07130a120a3b7a0b7a2b571a5b0738053a6723152b052a051a8b0a1b0b3a05320b210a3b753b7a0b7b073b052b3a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372b052b3a032a0b210b073a372b3a032a0a37232a0b376a37232a06370a372607272a032a0a0b78073a372b05272a03270b210a8b7b3a7b0a787b5ba75a07272a0) = box30328_10_gram291_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x63b853b731b772b5a0b5b1a571a5a175b07371b086a0b3a07130a120a3b7a0b7a2b571a5b0738053a6723152b052a051a8b0a1b0b3a05320b210a3b753b7a0b7b073b052b3a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372b052b3a032a0b210b073a372b3a032a0a37232a0b376a37232a06370a372607272a032a0a0b78073a372b05272a03270b210a8b7b3a7b0a787b5ba75a07272a0 box30328_10_gram291_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x63b853b731b772b5a0b5b1a571a5a175b07371b086a0b3a07130a120a3b7a0b7a2b571a5b0738053a6723152b052a051a8b0a1b0b3a05320b210a3b753b7a0b7b073b052b3a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372 box30328_10_gram291_run32_eq (box30328_10_gram291_run64_eq))

private def box30328_10_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram291_run64 0 0 0 5 (124078931581473) false).map Grid.toRows)
private def box30328_10_gram291_left : Option (Grid 12) := box30328_10_gram291_leftRows.map Grid.ofRows
private theorem box30328_10_gram291_left_eq : splitChild? row30328Orientation.signs box30328_10_gram291_run64 0 0 0 5 (124078931581473) false = box30328_10_gram291_left := by decide +kernel

private def box30328_10_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram291_run64 0 0 0 5 (124078931581473) true).map Grid.toRows)
private def box30328_10_gram291_right : Option (Grid 12) := box30328_10_gram291_rightRows.map Grid.ofRows
private theorem box30328_10_gram291_right_eq : splitChild? row30328Orientation.signs box30328_10_gram291_run64 0 0 0 5 (124078931581473) true = box30328_10_gram291_right := by decide +kernel

private def box30328_10_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram291_left.bind (run row30328Orientation.signs 6 0x517071507530713053203210))).map Grid.toRows)
private def box30328_10_gram292_run0 : Option (Grid 12) := box30328_10_gram292_run0Rows.map Grid.ofRows
private theorem box30328_10_gram292_run0_eq : (box30328_10_gram291_left.bind (run row30328Orientation.signs 6 0x517071507530713053203210)) = box30328_10_gram292_run0 := by decide +kernel

private theorem box30328_10_gram292_run : box30328_10_gram291_left.bind (run row30328Orientation.signs 6 0x517071507530713053203210) = box30328_10_gram292_run0 :=
  box30328_10_gram292_run0_eq

def box30328_10_gram292 : Tree 12 := .close 6 0x517071507530713053203210
private theorem box30328_10_gram292_checked : box30328_10_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram291_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram292_run (by decide +kernel)

private def box30328_10_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram291_right.bind (run row30328Orientation.signs 7 0x658386536372653272a053103210))).map Grid.toRows)
private def box30328_10_gram293_run0 : Option (Grid 12) := box30328_10_gram293_run0Rows.map Grid.ofRows
private theorem box30328_10_gram293_run0_eq : (box30328_10_gram291_right.bind (run row30328Orientation.signs 7 0x658386536372653272a053103210)) = box30328_10_gram293_run0 := by decide +kernel

private theorem box30328_10_gram293_run : box30328_10_gram291_right.bind (run row30328Orientation.signs 7 0x658386536372653272a053103210) = box30328_10_gram293_run0 :=
  box30328_10_gram293_run0_eq

def box30328_10_gram293 : Tree 12 := .close 7 0x658386536372653272a053103210
private theorem box30328_10_gram293_checked : box30328_10_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram291_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram293_run (by decide +kernel)

def box30328_10_gram291 : Tree 12 := .split 88 0x63b853b731b772b5a0b5b1a571a5a175b07371b086a0b3a07130a120a3b7a0b7a2b571a5b0738053a6723152b052a051a8b0a1b0b3a05320b210a3b753b7a0b7b073b052b3a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372b052b3a072a032a0b210a0b7b073a372b052b3a032a0b210b073a372b3a032a0a37232a0b376a37232a06370a372607272a032a0a0b78073a372b05272a03270b210a8b7b3a7b0a787b5ba75a07272a0 0 5 (124078931581473) box30328_10_gram292 box30328_10_gram293
private theorem box30328_10_gram291_checked : box30328_10_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram285_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram291_run box30328_10_gram291_left_eq box30328_10_gram291_right_eq box30328_10_gram292_checked box30328_10_gram293_checked

def box30328_10_gram285 : Tree 12 := .split 26 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a03270a07272a0a07272a0a07272a0 5 7 (-139057128377980) box30328_10_gram286 box30328_10_gram291
private theorem box30328_10_gram285_checked : box30328_10_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram284_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram285_run box30328_10_gram285_left_eq box30328_10_gram285_right_eq box30328_10_gram286_checked box30328_10_gram291_checked

private def box30328_10_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram284_right.bind (run row30328Orientation.signs 25 0x53a7a072607272a032706572a372a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372327072507230))).map Grid.toRows)
private def box30328_10_gram294_run0 : Option (Grid 12) := box30328_10_gram294_run0Rows.map Grid.ofRows
private theorem box30328_10_gram294_run0_eq : (box30328_10_gram284_right.bind (run row30328Orientation.signs 25 0x53a7a072607272a032706572a372a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372327072507230)) = box30328_10_gram294_run0 := by decide +kernel

private theorem box30328_10_gram294_run : box30328_10_gram284_right.bind (run row30328Orientation.signs 25 0x53a7a072607272a032706572a372a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372327072507230) = box30328_10_gram294_run0 :=
  box30328_10_gram294_run0_eq

private def box30328_10_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram294_run0 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram294_left : Option (Grid 12) := box30328_10_gram294_leftRows.map Grid.ofRows
private theorem box30328_10_gram294_left_eq : splitChild? row30328Orientation.signs box30328_10_gram294_run0 0 0 5 7 (-139057128377980) false = box30328_10_gram294_left := by decide +kernel

private def box30328_10_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram294_run0 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram294_right : Option (Grid 12) := box30328_10_gram294_rightRows.map Grid.ofRows
private theorem box30328_10_gram294_right_eq : splitChild? row30328Orientation.signs box30328_10_gram294_run0 0 0 5 7 (-139057128377980) true = box30328_10_gram294_right := by decide +kernel

private def box30328_10_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram294_left.bind (run row30328Orientation.signs 32 0x65206587876560738730652063b880b6b0736073b052b3a086506520b21063b8b0736073b052b3a0b2a06370865063b8b073b3a2a372b05260528650b2a7b2a5ba756572))).map Grid.toRows)
private def box30328_10_gram295_run0 : Option (Grid 12) := box30328_10_gram295_run0Rows.map Grid.ofRows
private theorem box30328_10_gram295_run0_eq : (box30328_10_gram294_left.bind (run row30328Orientation.signs 32 0x65206587876560738730652063b880b6b0736073b052b3a086506520b21063b8b0736073b052b3a0b2a06370865063b8b073b3a2a372b05260528650b2a7b2a5ba756572)) = box30328_10_gram295_run0 := by decide +kernel

private def box30328_10_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram295_run0.bind (run row30328Orientation.signs 2 0x65206587))).map Grid.toRows)
private def box30328_10_gram295_run32 : Option (Grid 12) := box30328_10_gram295_run32Rows.map Grid.ofRows
private theorem box30328_10_gram295_run32_eq : (box30328_10_gram295_run0.bind (run row30328Orientation.signs 2 0x65206587)) = box30328_10_gram295_run32 := by decide +kernel

private theorem box30328_10_gram295_run : box30328_10_gram294_left.bind (run row30328Orientation.signs 34 0x65206587876560738730652063b880b6b0736073b052b3a086506520b21063b8b0736073b052b3a0b2a06370865063b8b073b3a2a372b05260528650b2a7b2a5ba756572) = box30328_10_gram295_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x65206587876560738730652063b880b6b0736073b052b3a086506520b21063b8b0736073b052b3a0b2a06370865063b8b073b3a2a372b05260528650b2a7b2a5ba756572 box30328_10_gram295_run0_eq (box30328_10_gram295_run32_eq)

def box30328_10_gram295 : Tree 12 := .close 34 0x65206587876560738730652063b880b6b0736073b052b3a086506520b21063b8b0736073b052b3a0b2a06370865063b8b073b3a2a372b05260528650b2a7b2a5ba756572
private theorem box30328_10_gram295_checked : box30328_10_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram294_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram295_run (by decide +kernel)

private def box30328_10_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram294_right.bind (run row30328Orientation.signs 32 0x763063b8b3a5607386b08650652063b8a3b7b3a5b0736073805365726072b05286505320b21063b8a3b753b765a7b3a7b2a7b0a7b3a5ba75a37272a06370327086505320))).map Grid.toRows)
private def box30328_10_gram296_run0 : Option (Grid 12) := box30328_10_gram296_run0Rows.map Grid.ofRows
private theorem box30328_10_gram296_run0_eq : (box30328_10_gram294_right.bind (run row30328Orientation.signs 32 0x763063b8b3a5607386b08650652063b8a3b7b3a5b0736073805365726072b05286505320b21063b8a3b753b765a7b3a7b2a7b0a7b3a5ba75a37272a06370327086505320)) = box30328_10_gram296_run0 := by decide +kernel

private def box30328_10_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram296_run0.bind (run row30328Orientation.signs 2 0x763063b8))).map Grid.toRows)
private def box30328_10_gram296_run32 : Option (Grid 12) := box30328_10_gram296_run32Rows.map Grid.ofRows
private theorem box30328_10_gram296_run32_eq : (box30328_10_gram296_run0.bind (run row30328Orientation.signs 2 0x763063b8)) = box30328_10_gram296_run32 := by decide +kernel

private theorem box30328_10_gram296_run : box30328_10_gram294_right.bind (run row30328Orientation.signs 34 0x763063b8b3a5607386b08650652063b8a3b7b3a5b0736073805365726072b05286505320b21063b8a3b753b765a7b3a7b2a7b0a7b3a5ba75a37272a06370327086505320) = box30328_10_gram296_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x763063b8b3a5607386b08650652063b8a3b7b3a5b0736073805365726072b05286505320b21063b8a3b753b765a7b3a7b2a7b0a7b3a5ba75a37272a06370327086505320 box30328_10_gram296_run0_eq (box30328_10_gram296_run32_eq)

def box30328_10_gram296 : Tree 12 := .close 34 0x763063b8b3a5607386b08650652063b8a3b7b3a5b0736073805365726072b05286505320b21063b8a3b753b765a7b3a7b2a7b0a7b3a5ba75a37272a06370327086505320
private theorem box30328_10_gram296_checked : box30328_10_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram294_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram296_run (by decide +kernel)

def box30328_10_gram294 : Tree 12 := .split 25 0x53a7a072607272a032706572a372a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372327072507230 5 7 (-139057128377980) box30328_10_gram295 box30328_10_gram296
private theorem box30328_10_gram294_checked : box30328_10_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram284_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram294_run box30328_10_gram294_left_eq box30328_10_gram294_right_eq box30328_10_gram295_checked box30328_10_gram296_checked

def box30328_10_gram284 : Tree 12 := .split 3 0x3120a0b52150 0 7 (135756195730783) box30328_10_gram285 box30328_10_gram294
theorem box30328_10_gram284_checked : box30328_10_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram283_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram284_run box30328_10_gram284_left_eq box30328_10_gram284_right_eq box30328_10_gram285_checked box30328_10_gram294_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
