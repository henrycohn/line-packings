module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram301_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
private def box30328_30_gram357_run0 : Option (Grid 12) := box30328_30_gram357_run0Rows.map Grid.ofRows
private theorem box30328_30_gram357_run0_eq : (box30328_30_gram301_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_30_gram357_run0 := by decide +kernel

private theorem box30328_30_gram357_run : box30328_30_gram301_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_30_gram357_run0 :=
  box30328_30_gram357_run0_eq

private def box30328_30_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram357_run0 0 0 5 7 (-189682446628139) false).map Grid.toRows)
private def box30328_30_gram357_left : Option (Grid 12) := box30328_30_gram357_leftRows.map Grid.ofRows
private theorem box30328_30_gram357_left_eq : splitChild? row30328Orientation.signs box30328_30_gram357_run0 0 0 5 7 (-189682446628139) false = box30328_30_gram357_left := by decide +kernel

private def box30328_30_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram357_run0 0 0 5 7 (-189682446628139) true).map Grid.toRows)
private def box30328_30_gram357_right : Option (Grid 12) := box30328_30_gram357_rightRows.map Grid.ofRows
private theorem box30328_30_gram357_right_eq : splitChild? row30328Orientation.signs box30328_30_gram357_run0 0 0 5 7 (-189682446628139) true = box30328_30_gram357_right := by decide +kernel

private def box30328_30_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram357_left.bind (run row30328Orientation.signs 9 0xa1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram358_run0 : Option (Grid 12) := box30328_30_gram358_run0Rows.map Grid.ofRows
private theorem box30328_30_gram358_run0_eq : (box30328_30_gram357_left.bind (run row30328Orientation.signs 9 0xa1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_30_gram358_run0 := by decide +kernel

private theorem box30328_30_gram358_run : box30328_30_gram357_left.bind (run row30328Orientation.signs 9 0xa1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_30_gram358_run0 :=
  box30328_30_gram358_run0_eq

private def box30328_30_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram358_run0 0 0 0 5 (153377337276481) false).map Grid.toRows)
private def box30328_30_gram358_left : Option (Grid 12) := box30328_30_gram358_leftRows.map Grid.ofRows
private theorem box30328_30_gram358_left_eq : splitChild? row30328Orientation.signs box30328_30_gram358_run0 0 0 0 5 (153377337276481) false = box30328_30_gram358_left := by decide +kernel

private def box30328_30_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram358_run0 0 0 0 5 (153377337276481) true).map Grid.toRows)
private def box30328_30_gram358_right : Option (Grid 12) := box30328_30_gram358_rightRows.map Grid.ofRows
private theorem box30328_30_gram358_right_eq : splitChild? row30328Orientation.signs box30328_30_gram358_run0 0 0 0 5 (153377337276481) true = box30328_30_gram358_right := by decide +kernel

private def box30328_30_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram358_left.bind (run row30328Orientation.signs 8 0x637272b532a0a370a0b5b052a0512150))).map Grid.toRows)
private def box30328_30_gram359_run0 : Option (Grid 12) := box30328_30_gram359_run0Rows.map Grid.ofRows
private theorem box30328_30_gram359_run0_eq : (box30328_30_gram358_left.bind (run row30328Orientation.signs 8 0x637272b532a0a370a0b5b052a0512150)) = box30328_30_gram359_run0 := by decide +kernel

private theorem box30328_30_gram359_run : box30328_30_gram358_left.bind (run row30328Orientation.signs 8 0x637272b532a0a370a0b5b052a0512150) = box30328_30_gram359_run0 :=
  box30328_30_gram359_run0_eq

private def box30328_30_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram359_run0 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram359_left : Option (Grid 12) := box30328_30_gram359_leftRows.map Grid.ofRows
private theorem box30328_30_gram359_left_eq : splitChild? row30328Orientation.signs box30328_30_gram359_run0 0 0 0 7 (86013174373092) false = box30328_30_gram359_left := by decide +kernel

private def box30328_30_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram359_run0 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram359_right : Option (Grid 12) := box30328_30_gram359_rightRows.map Grid.ofRows
private theorem box30328_30_gram359_right_eq : splitChild? row30328Orientation.signs box30328_30_gram359_run0 0 0 0 7 (86013174373092) true = box30328_30_gram359_right := by decide +kernel

private def box30328_30_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram359_left.bind (run row30328Orientation.signs 2 0xb3a0a370))).map Grid.toRows)
private def box30328_30_gram360_run0 : Option (Grid 12) := box30328_30_gram360_run0Rows.map Grid.ofRows
private theorem box30328_30_gram360_run0_eq : (box30328_30_gram359_left.bind (run row30328Orientation.signs 2 0xb3a0a370)) = box30328_30_gram360_run0 := by decide +kernel

private theorem box30328_30_gram360_run : box30328_30_gram359_left.bind (run row30328Orientation.signs 2 0xb3a0a370) = box30328_30_gram360_run0 :=
  box30328_30_gram360_run0_eq

private def box30328_30_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram360_run0 0 0 5 7 (-199598293162056) false).map Grid.toRows)
private def box30328_30_gram360_left : Option (Grid 12) := box30328_30_gram360_leftRows.map Grid.ofRows
private theorem box30328_30_gram360_left_eq : splitChild? row30328Orientation.signs box30328_30_gram360_run0 0 0 5 7 (-199598293162056) false = box30328_30_gram360_left := by decide +kernel

private def box30328_30_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram360_run0 0 0 5 7 (-199598293162056) true).map Grid.toRows)
private def box30328_30_gram360_right : Option (Grid 12) := box30328_30_gram360_rightRows.map Grid.ofRows
private theorem box30328_30_gram360_right_eq : splitChild? row30328Orientation.signs box30328_30_gram360_run0 0 0 5 7 (-199598293162056) true = box30328_30_gram360_right := by decide +kernel

private def box30328_30_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram360_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram361_run0 : Option (Grid 12) := box30328_30_gram361_run0Rows.map Grid.ofRows
private theorem box30328_30_gram361_run0_eq : (box30328_30_gram360_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram361_run0 := by decide +kernel

private theorem box30328_30_gram361_run : box30328_30_gram360_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram361_run0 :=
  box30328_30_gram361_run0_eq

def box30328_30_gram361 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram361_checked : box30328_30_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram360_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram361_run (by decide +kernel)

private def box30328_30_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram360_right.bind (run row30328Orientation.signs 32 0x619491849864867291726172815264717480813064a98276748397a272a0a480a870a8508730805282b692a68653a253a672a372653263b8807387538653a253825382a05310321086ba82b68073a85363a2a6b065b06370317043b853b731b76172607274b171b0b2a072a0b370a370a8b572b5a0b571a5b0a5ba7587535370))).map Grid.toRows)
private def box30328_30_gram362_run0 : Option (Grid 12) := box30328_30_gram362_run0Rows.map Grid.ofRows
private theorem box30328_30_gram362_run0_eq : (box30328_30_gram360_right.bind (run row30328Orientation.signs 32 0x619491849864867291726172815264717480813064a98276748397a272a0a480a870a8508730805282b692a68653a253a672a372653263b8807387538653a253825382a05310321086ba82b68073a85363a2a6b065b06370317043b853b731b76172607274b171b0b2a072a0b370a370a8b572b5a0b571a5b0a5ba7587535370)) = box30328_30_gram362_run0 := by decide +kernel

private def box30328_30_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram362_run0.bind (run row30328Orientation.signs 32 0x619491849864867291726172815264717480813064a98276748397a272a0a480a870a8508730805282b692a68653a253a672a372653263b8807387538653a253))).map Grid.toRows)
private def box30328_30_gram362_run32 : Option (Grid 12) := box30328_30_gram362_run32Rows.map Grid.ofRows
private theorem box30328_30_gram362_run32_eq : (box30328_30_gram362_run0.bind (run row30328Orientation.signs 32 0x619491849864867291726172815264717480813064a98276748397a272a0a480a870a8508730805282b692a68653a253a672a372653263b8807387538653a253)) = box30328_30_gram362_run32 := by decide +kernel

private theorem box30328_30_gram362_run : box30328_30_gram360_right.bind (run row30328Orientation.signs 64 0x619491849864867291726172815264717480813064a98276748397a272a0a480a870a8508730805282b692a68653a253a672a372653263b8807387538653a253825382a05310321086ba82b68073a85363a2a6b065b06370317043b853b731b76172607274b171b0b2a072a0b370a370a8b572b5a0b571a5b0a5ba7587535370) = box30328_30_gram362_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x619491849864867291726172815264717480813064a98276748397a272a0a480a870a8508730805282b692a68653a253a672a372653263b8807387538653a253825382a05310321086ba82b68073a85363a2a6b065b06370317043b853b731b76172607274b171b0b2a072a0b370a370a8b572b5a0b571a5b0a5ba7587535370 box30328_30_gram362_run0_eq (box30328_30_gram362_run32_eq)

def box30328_30_gram362 : Tree 12 := .close 64 0x619491849864867291726172815264717480813064a98276748397a272a0a480a870a8508730805282b692a68653a253a672a372653263b8807387538653a253825382a05310321086ba82b68073a85363a2a6b065b06370317043b853b731b76172607274b171b0b2a072a0b370a370a8b572b5a0b571a5b0a5ba7587535370
private theorem box30328_30_gram362_checked : box30328_30_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram360_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram362_run (by decide +kernel)

def box30328_30_gram360 : Tree 12 := .split 2 0xb3a0a370 5 7 (-199598293162056) box30328_30_gram361 box30328_30_gram362
private theorem box30328_30_gram360_checked : box30328_30_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram359_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram360_run box30328_30_gram360_left_eq box30328_30_gram360_right_eq box30328_30_gram361_checked box30328_30_gram362_checked

private def box30328_30_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram359_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram363_run0 : Option (Grid 12) := box30328_30_gram363_run0Rows.map Grid.ofRows
private theorem box30328_30_gram363_run0_eq : (box30328_30_gram359_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram363_run0 := by decide +kernel

private theorem box30328_30_gram363_run : box30328_30_gram359_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram363_run0 :=
  box30328_30_gram363_run0_eq

def box30328_30_gram363 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram363_checked : box30328_30_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram359_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram363_run (by decide +kernel)

def box30328_30_gram359 : Tree 12 := .split 8 0x637272b532a0a370a0b5b052a0512150 0 7 (86013174373092) box30328_30_gram360 box30328_30_gram363
private theorem box30328_30_gram359_checked : box30328_30_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram358_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram359_run box30328_30_gram359_left_eq box30328_30_gram359_right_eq box30328_30_gram360_checked box30328_30_gram363_checked

private def box30328_30_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram358_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram364_run0 : Option (Grid 12) := box30328_30_gram364_run0Rows.map Grid.ofRows
private theorem box30328_30_gram364_run0_eq : (box30328_30_gram358_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram364_run0 := by decide +kernel

private theorem box30328_30_gram364_run : box30328_30_gram358_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram364_run0 :=
  box30328_30_gram364_run0_eq

def box30328_30_gram364 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram364_checked : box30328_30_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram358_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram364_run (by decide +kernel)

def box30328_30_gram358 : Tree 12 := .split 9 0xa1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (153377337276481) box30328_30_gram359 box30328_30_gram364
private theorem box30328_30_gram358_checked : box30328_30_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram357_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram358_run box30328_30_gram358_left_eq box30328_30_gram358_right_eq box30328_30_gram359_checked box30328_30_gram364_checked

private def box30328_30_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram357_right.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0a0b5b0a5b05274b1a051a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram365_run0 : Option (Grid 12) := box30328_30_gram365_run0Rows.map Grid.ofRows
private theorem box30328_30_gram365_run0_eq : (box30328_30_gram357_right.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0a0b5b0a5b05274b1a051a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_30_gram365_run0 := by decide +kernel

private def box30328_30_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram365_run0.bind (run row30328Orientation.signs 15 0x72b571a5a1b0b2a0a0b5b0a5b05274b1a051a1b0b2a0a0b571a5b0a5b052))).map Grid.toRows)
private def box30328_30_gram365_run32 : Option (Grid 12) := box30328_30_gram365_run32Rows.map Grid.ofRows
private theorem box30328_30_gram365_run32_eq : (box30328_30_gram365_run0.bind (run row30328Orientation.signs 15 0x72b571a5a1b0b2a0a0b5b0a5b05274b1a051a1b0b2a0a0b571a5b0a5b052)) = box30328_30_gram365_run32 := by decide +kernel

private theorem box30328_30_gram365_run : box30328_30_gram357_right.bind (run row30328Orientation.signs 47 0x72b571a5a1b0b2a0a0b5b0a5b05274b1a051a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_30_gram365_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x72b571a5a1b0b2a0a0b5b0a5b05274b1a051a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_30_gram365_run0_eq (box30328_30_gram365_run32_eq)

private def box30328_30_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram365_run32 0 0 0 5 (153377337276481) false).map Grid.toRows)
private def box30328_30_gram365_left : Option (Grid 12) := box30328_30_gram365_leftRows.map Grid.ofRows
private theorem box30328_30_gram365_left_eq : splitChild? row30328Orientation.signs box30328_30_gram365_run32 0 0 0 5 (153377337276481) false = box30328_30_gram365_left := by decide +kernel

private def box30328_30_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram365_run32 0 0 0 5 (153377337276481) true).map Grid.toRows)
private def box30328_30_gram365_right : Option (Grid 12) := box30328_30_gram365_rightRows.map Grid.ofRows
private theorem box30328_30_gram365_right_eq : splitChild? row30328Orientation.signs box30328_30_gram365_run32 0 0 0 5 (153377337276481) true = box30328_30_gram365_right := by decide +kernel

private def box30328_30_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram365_left.bind (run row30328Orientation.signs 5 0xa0b5b052a05172a02150))).map Grid.toRows)
private def box30328_30_gram366_run0 : Option (Grid 12) := box30328_30_gram366_run0Rows.map Grid.ofRows
private theorem box30328_30_gram366_run0_eq : (box30328_30_gram365_left.bind (run row30328Orientation.signs 5 0xa0b5b052a05172a02150)) = box30328_30_gram366_run0 := by decide +kernel

private theorem box30328_30_gram366_run : box30328_30_gram365_left.bind (run row30328Orientation.signs 5 0xa0b5b052a05172a02150) = box30328_30_gram366_run0 :=
  box30328_30_gram366_run0_eq

private def box30328_30_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram366_run0 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram366_left : Option (Grid 12) := box30328_30_gram366_leftRows.map Grid.ofRows
private theorem box30328_30_gram366_left_eq : splitChild? row30328Orientation.signs box30328_30_gram366_run0 0 0 0 7 (86013174373092) false = box30328_30_gram366_left := by decide +kernel

private def box30328_30_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram366_run0 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram366_right : Option (Grid 12) := box30328_30_gram366_rightRows.map Grid.ofRows
private theorem box30328_30_gram366_right_eq : splitChild? row30328Orientation.signs box30328_30_gram366_run0 0 0 0 7 (86013174373092) true = box30328_30_gram366_right := by decide +kernel

private def box30328_30_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram366_left.bind (run row30328Orientation.signs 32 0xa640a6306430431064a940b66385607353828672a372a072605285326532b47140717461a6b064a072a0a48074804380a8706370a850873064a96587827663858765748380736073a253825353828672a3726172a0728052605285326532408187b0a6b072a0a480a870a8508730813063b881b7658782b6876580738653a25382535382a6726372a07260728052a83287328532653287b063b882b6a253825353828672a3728052873272a082b68653a2538253b07165b063b853b7867382738753a3726372a0726072b37063705310321071b03170a8b731b7b07171b065a0b3a0b2a072a0a370a0726072b07171b072a0ba70))).map Grid.toRows)
private def box30328_30_gram367_run0 : Option (Grid 12) := box30328_30_gram367_run0Rows.map Grid.ofRows
private theorem box30328_30_gram367_run0_eq : (box30328_30_gram366_left.bind (run row30328Orientation.signs 32 0xa640a6306430431064a940b66385607353828672a372a072605285326532b47140717461a6b064a072a0a48074804380a8706370a850873064a96587827663858765748380736073a253825353828672a3726172a0728052605285326532408187b0a6b072a0a480a870a8508730813063b881b7658782b6876580738653a25382535382a6726372a07260728052a83287328532653287b063b882b6a253825353828672a3728052873272a082b68653a2538253b07165b063b853b7867382738753a3726372a0726072b37063705310321071b03170a8b731b7b07171b065a0b3a0b2a072a0a370a0726072b07171b072a0ba70)) = box30328_30_gram367_run0 := by decide +kernel

private def box30328_30_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram367_run0.bind (run row30328Orientation.signs 32 0xa640a6306430431064a940b66385607353828672a372a072605285326532b47140717461a6b064a072a0a48074804380a8706370a850873064a96587827663858765748380736073a253825353828672a3726172a0728052605285326532408187b0a6b072a0a480a870a8508730813063b881b7658782b6876580738653a25382535382a6726372a07260728052a83287328532653287b063b882b6a253825353828672a3728052873272a082b68653a2538253))).map Grid.toRows)
private def box30328_30_gram367_run32 : Option (Grid 12) := box30328_30_gram367_run32Rows.map Grid.ofRows
private theorem box30328_30_gram367_run32_eq : (box30328_30_gram367_run0.bind (run row30328Orientation.signs 32 0xa640a6306430431064a940b66385607353828672a372a072605285326532b47140717461a6b064a072a0a48074804380a8706370a850873064a96587827663858765748380736073a253825353828672a3726172a0728052605285326532408187b0a6b072a0a480a870a8508730813063b881b7658782b6876580738653a25382535382a6726372a07260728052a83287328532653287b063b882b6a253825353828672a3728052873272a082b68653a2538253)) = box30328_30_gram367_run32 := by decide +kernel

private def box30328_30_gram367_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram367_run32.bind (run row30328Orientation.signs 32 0xa640a6306430431064a940b66385607353828672a372a072605285326532b47140717461a6b064a072a0a48074804380a8706370a850873064a96587827663858765748380736073a253825353828672a3726172a0728052605285326532408187b0a6b072a0a480a870a8508730813063b881b7))).map Grid.toRows)
private def box30328_30_gram367_run64 : Option (Grid 12) := box30328_30_gram367_run64Rows.map Grid.ofRows
private theorem box30328_30_gram367_run64_eq : (box30328_30_gram367_run32.bind (run row30328Orientation.signs 32 0xa640a6306430431064a940b66385607353828672a372a072605285326532b47140717461a6b064a072a0a48074804380a8706370a850873064a96587827663858765748380736073a253825353828672a3726172a0728052605285326532408187b0a6b072a0a480a870a8508730813063b881b7)) = box30328_30_gram367_run64 := by decide +kernel

private def box30328_30_gram367_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram367_run64.bind (run row30328Orientation.signs 26 0xa640a6306430431064a940b66385607353828672a372a072605285326532b47140717461a6b064a072a0a48074804380a8706370))).map Grid.toRows)
private def box30328_30_gram367_run96 : Option (Grid 12) := box30328_30_gram367_run96Rows.map Grid.ofRows
private theorem box30328_30_gram367_run96_eq : (box30328_30_gram367_run64.bind (run row30328Orientation.signs 26 0xa640a6306430431064a940b66385607353828672a372a072605285326532b47140717461a6b064a072a0a48074804380a8706370)) = box30328_30_gram367_run96 := by decide +kernel

private theorem box30328_30_gram367_run : box30328_30_gram366_left.bind (run row30328Orientation.signs 122 0xa640a6306430431064a940b66385607353828672a372a072605285326532b47140717461a6b064a072a0a48074804380a8706370a850873064a96587827663858765748380736073a253825353828672a3726172a0728052605285326532408187b0a6b072a0a480a870a8508730813063b881b7658782b6876580738653a25382535382a6726372a07260728052a83287328532653287b063b882b6a253825353828672a3728052873272a082b68653a2538253b07165b063b853b7867382738753a3726372a0726072b37063705310321071b03170a8b731b7b07171b065a0b3a0b2a072a0a370a0726072b07171b072a0ba70) = box30328_30_gram367_run96 :=
  run_from_eq row30328Orientation.signs 32 90 0xa640a6306430431064a940b66385607353828672a372a072605285326532b47140717461a6b064a072a0a48074804380a8706370a850873064a96587827663858765748380736073a253825353828672a3726172a0728052605285326532408187b0a6b072a0a480a870a8508730813063b881b7658782b6876580738653a25382535382a6726372a07260728052a83287328532653287b063b882b6a253825353828672a3728052873272a082b68653a2538253b07165b063b853b7867382738753a3726372a0726072b37063705310321071b03170a8b731b7b07171b065a0b3a0b2a072a0a370a0726072b07171b072a0ba70 box30328_30_gram367_run0_eq (run_from_eq row30328Orientation.signs 32 58 0xa640a6306430431064a940b66385607353828672a372a072605285326532b47140717461a6b064a072a0a48074804380a8706370a850873064a96587827663858765748380736073a253825353828672a3726172a0728052605285326532408187b0a6b072a0a480a870a8508730813063b881b7658782b6876580738653a25382535382a6726372a07260728052a83287328532653287b063b882b6a253825353828672a3728052873272a082b68653a2538253 box30328_30_gram367_run32_eq (run_from_eq row30328Orientation.signs 32 26 0xa640a6306430431064a940b66385607353828672a372a072605285326532b47140717461a6b064a072a0a48074804380a8706370a850873064a96587827663858765748380736073a253825353828672a3726172a0728052605285326532408187b0a6b072a0a480a870a8508730813063b881b7 box30328_30_gram367_run64_eq (box30328_30_gram367_run96_eq)))

def box30328_30_gram367 : Tree 12 := .close 122 0xa640a6306430431064a940b66385607353828672a372a072605285326532b47140717461a6b064a072a0a48074804380a8706370a850873064a96587827663858765748380736073a253825353828672a3726172a0728052605285326532408187b0a6b072a0a480a870a8508730813063b881b7658782b6876580738653a25382535382a6726372a07260728052a83287328532653287b063b882b6a253825353828672a3728052873272a082b68653a2538253b07165b063b853b7867382738753a3726372a0726072b37063705310321071b03170a8b731b7b07171b065a0b3a0b2a072a0a370a0726072b07171b072a0ba70
private theorem box30328_30_gram367_checked : box30328_30_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram366_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram367_run (by decide +kernel)

private def box30328_30_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram366_right.bind (run row30328Orientation.signs 2 0xb3a0a370))).map Grid.toRows)
private def box30328_30_gram368_run0 : Option (Grid 12) := box30328_30_gram368_run0Rows.map Grid.ofRows
private theorem box30328_30_gram368_run0_eq : (box30328_30_gram366_right.bind (run row30328Orientation.signs 2 0xb3a0a370)) = box30328_30_gram368_run0 := by decide +kernel

private theorem box30328_30_gram368_run : box30328_30_gram366_right.bind (run row30328Orientation.signs 2 0xb3a0a370) = box30328_30_gram368_run0 :=
  box30328_30_gram368_run0_eq

private def box30328_30_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram368_run0 0 0 5 7 (-179766600094222) false).map Grid.toRows)
private def box30328_30_gram368_left : Option (Grid 12) := box30328_30_gram368_leftRows.map Grid.ofRows
private theorem box30328_30_gram368_left_eq : splitChild? row30328Orientation.signs box30328_30_gram368_run0 0 0 5 7 (-179766600094222) false = box30328_30_gram368_left := by decide +kernel

private def box30328_30_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram368_run0 0 0 5 7 (-179766600094222) true).map Grid.toRows)
private def box30328_30_gram368_right : Option (Grid 12) := box30328_30_gram368_rightRows.map Grid.ofRows
private theorem box30328_30_gram368_right_eq : splitChild? row30328Orientation.signs box30328_30_gram368_run0 0 0 5 7 (-179766600094222) true = box30328_30_gram368_right := by decide +kernel

private def box30328_30_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram368_left.bind (run row30328Orientation.signs 32 0x85208276768572858675807380528532653287b0873063b86587827680738672805287b0873082b686728052873282b68653637265b086a072a08073a8538753a253825363a2823053103210a2b580738753a6b065a0b2a031703150a3b753b731b7607271b0b370a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_30_gram369_run0 : Option (Grid 12) := box30328_30_gram369_run0Rows.map Grid.ofRows
private theorem box30328_30_gram369_run0_eq : (box30328_30_gram368_left.bind (run row30328Orientation.signs 32 0x85208276768572858675807380528532653287b0873063b86587827680738672805287b0873082b686728052873282b68653637265b086a072a08073a8538753a253825363a2823053103210a2b580738753a6b065a0b2a031703150a3b753b731b7607271b0b370a8b572b5a0b571a5b0a5ba75)) = box30328_30_gram369_run0 := by decide +kernel

private def box30328_30_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram369_run0.bind (run row30328Orientation.signs 26 0x85208276768572858675807380528532653287b0873063b86587827680738672805287b0873082b686728052873282b686536372))).map Grid.toRows)
private def box30328_30_gram369_run32 : Option (Grid 12) := box30328_30_gram369_run32Rows.map Grid.ofRows
private theorem box30328_30_gram369_run32_eq : (box30328_30_gram369_run0.bind (run row30328Orientation.signs 26 0x85208276768572858675807380528532653287b0873063b86587827680738672805287b0873082b686728052873282b686536372)) = box30328_30_gram369_run32 := by decide +kernel

private theorem box30328_30_gram369_run : box30328_30_gram368_left.bind (run row30328Orientation.signs 58 0x85208276768572858675807380528532653287b0873063b86587827680738672805287b0873082b686728052873282b68653637265b086a072a08073a8538753a253825363a2823053103210a2b580738753a6b065a0b2a031703150a3b753b731b7607271b0b370a8b572b5a0b571a5b0a5ba75) = box30328_30_gram369_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x85208276768572858675807380528532653287b0873063b86587827680738672805287b0873082b686728052873282b68653637265b086a072a08073a8538753a253825363a2823053103210a2b580738753a6b065a0b2a031703150a3b753b731b7607271b0b370a8b572b5a0b571a5b0a5ba75 box30328_30_gram369_run0_eq (box30328_30_gram369_run32_eq)

def box30328_30_gram369 : Tree 12 := .close 58 0x85208276768572858675807380528532653287b0873063b86587827680738672805287b0873082b686728052873282b68653637265b086a072a08073a8538753a253825363a2823053103210a2b580738753a6b065a0b2a031703150a3b753b731b7607271b0b370a8b572b5a0b571a5b0a5ba75
private theorem box30328_30_gram369_checked : box30328_30_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram368_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram369_run (by decide +kernel)

private def box30328_30_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram368_right.bind (run row30328Orientation.signs 32 0x807387628052763272868276638586538253538287328532653272a063b882b68653a25382536572653263b886738273875363a2a3726372a6b05310321053b7a2b5b275b37031703172a0726072b07171b072a0327072b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_30_gram370_run0 : Option (Grid 12) := box30328_30_gram370_run0Rows.map Grid.ofRows
private theorem box30328_30_gram370_run0_eq : (box30328_30_gram368_right.bind (run row30328Orientation.signs 32 0x807387628052763272868276638586538253538287328532653272a063b882b68653a25382536572653263b886738273875363a2a3726372a6b05310321053b7a2b5b275b37031703172a0726072b07171b072a0327072b5a0b571a5b0a5ba75)) = box30328_30_gram370_run0 := by decide +kernel

private def box30328_30_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram370_run0.bind (run row30328Orientation.signs 16 0x807387628052763272868276638586538253538287328532653272a063b882b6))).map Grid.toRows)
private def box30328_30_gram370_run32 : Option (Grid 12) := box30328_30_gram370_run32Rows.map Grid.ofRows
private theorem box30328_30_gram370_run32_eq : (box30328_30_gram370_run0.bind (run row30328Orientation.signs 16 0x807387628052763272868276638586538253538287328532653272a063b882b6)) = box30328_30_gram370_run32 := by decide +kernel

private theorem box30328_30_gram370_run : box30328_30_gram368_right.bind (run row30328Orientation.signs 48 0x807387628052763272868276638586538253538287328532653272a063b882b68653a25382536572653263b886738273875363a2a3726372a6b05310321053b7a2b5b275b37031703172a0726072b07171b072a0327072b5a0b571a5b0a5ba75) = box30328_30_gram370_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x807387628052763272868276638586538253538287328532653272a063b882b68653a25382536572653263b886738273875363a2a3726372a6b05310321053b7a2b5b275b37031703172a0726072b07171b072a0327072b5a0b571a5b0a5ba75 box30328_30_gram370_run0_eq (box30328_30_gram370_run32_eq)

def box30328_30_gram370 : Tree 12 := .close 48 0x807387628052763272868276638586538253538287328532653272a063b882b68653a25382536572653263b886738273875363a2a3726372a6b05310321053b7a2b5b275b37031703172a0726072b07171b072a0327072b5a0b571a5b0a5ba75
private theorem box30328_30_gram370_checked : box30328_30_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram368_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram370_run (by decide +kernel)

def box30328_30_gram368 : Tree 12 := .split 2 0xb3a0a370 5 7 (-179766600094222) box30328_30_gram369 box30328_30_gram370
private theorem box30328_30_gram368_checked : box30328_30_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram366_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram368_run box30328_30_gram368_left_eq box30328_30_gram368_right_eq box30328_30_gram369_checked box30328_30_gram370_checked

def box30328_30_gram366 : Tree 12 := .split 5 0xa0b5b052a05172a02150 0 7 (86013174373092) box30328_30_gram367 box30328_30_gram368
private theorem box30328_30_gram366_checked : box30328_30_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram365_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram366_run box30328_30_gram366_left_eq box30328_30_gram366_right_eq box30328_30_gram367_checked box30328_30_gram368_checked

private def box30328_30_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram365_right.bind (run row30328Orientation.signs 12 0x6372b052a051a1b0b2a032a0a3704210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_30_gram371_run0 : Option (Grid 12) := box30328_30_gram371_run0Rows.map Grid.ofRows
private theorem box30328_30_gram371_run0_eq : (box30328_30_gram365_right.bind (run row30328Orientation.signs 12 0x6372b052a051a1b0b2a032a0a3704210a0b5b0a5b0522150)) = box30328_30_gram371_run0 := by decide +kernel

private theorem box30328_30_gram371_run : box30328_30_gram365_right.bind (run row30328Orientation.signs 12 0x6372b052a051a1b0b2a032a0a3704210a0b5b0a5b0522150) = box30328_30_gram371_run0 :=
  box30328_30_gram371_run0_eq

private def box30328_30_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram371_run0 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram371_left : Option (Grid 12) := box30328_30_gram371_leftRows.map Grid.ofRows
private theorem box30328_30_gram371_left_eq : splitChild? row30328Orientation.signs box30328_30_gram371_run0 0 0 0 7 (86013174373092) false = box30328_30_gram371_left := by decide +kernel

private def box30328_30_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram371_run0 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram371_right : Option (Grid 12) := box30328_30_gram371_rightRows.map Grid.ofRows
private theorem box30328_30_gram371_right_eq : splitChild? row30328Orientation.signs box30328_30_gram371_run0 0 0 0 7 (86013174373092) true = box30328_30_gram371_right := by decide +kernel

private def box30328_30_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram371_left.bind (run row30328Orientation.signs 14 0x31203270b3a072a0a3706370a051a172a0726072b052b27171b072a0))).map Grid.toRows)
private def box30328_30_gram372_run0 : Option (Grid 12) := box30328_30_gram372_run0Rows.map Grid.ofRows
private theorem box30328_30_gram372_run0_eq : (box30328_30_gram371_left.bind (run row30328Orientation.signs 14 0x31203270b3a072a0a3706370a051a172a0726072b052b27171b072a0)) = box30328_30_gram372_run0 := by decide +kernel

private theorem box30328_30_gram372_run : box30328_30_gram371_left.bind (run row30328Orientation.signs 14 0x31203270b3a072a0a3706370a051a172a0726072b052b27171b072a0) = box30328_30_gram372_run0 :=
  box30328_30_gram372_run0_eq

private def box30328_30_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram372_run0 0 0 5 7 (-179766600094222) false).map Grid.toRows)
private def box30328_30_gram372_left : Option (Grid 12) := box30328_30_gram372_leftRows.map Grid.ofRows
private theorem box30328_30_gram372_left_eq : splitChild? row30328Orientation.signs box30328_30_gram372_run0 0 0 5 7 (-179766600094222) false = box30328_30_gram372_left := by decide +kernel

private def box30328_30_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram372_run0 0 0 5 7 (-179766600094222) true).map Grid.toRows)
private def box30328_30_gram372_right : Option (Grid 12) := box30328_30_gram372_rightRows.map Grid.ofRows
private theorem box30328_30_gram372_right_eq : splitChild? row30328Orientation.signs box30328_30_gram372_run0 0 0 5 7 (-179766600094222) true = box30328_30_gram372_right := by decide +kernel

private def box30328_30_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram372_left.bind (run row30328Orientation.signs 32 0xa274726472634263a25374a2768253824382a37264714271a461746171b061b072a0a48074804380a8706370873064a982b6b1a56385748360738653a25382535382a3726172b05280528532653274b1a6b0a1b0b2a072a0a480a870873063b882b6b3a5b1a5b0a58073a85387538653a25382536572a372607280526532a0514051a1b072a063705310321063b853b782b6a2b5a0b5b1a586538253a6726072b05254b1a05165b0a1b0b2a072a032a0b370a3706370317063b8a2b5a0b5b1a5b0a586736072b052a051a1b071b065a0b3a0b2a082a072a0b370a37063b8a8b772b5a0b571a5b0a5ba75867382738073a85387535370))).map Grid.toRows)
private def box30328_30_gram373_run0 : Option (Grid 12) := box30328_30_gram373_run0Rows.map Grid.ofRows
private theorem box30328_30_gram373_run0_eq : (box30328_30_gram372_left.bind (run row30328Orientation.signs 32 0xa274726472634263a25374a2768253824382a37264714271a461746171b061b072a0a48074804380a8706370873064a982b6b1a56385748360738653a25382535382a3726172b05280528532653274b1a6b0a1b0b2a072a0a480a870873063b882b6b3a5b1a5b0a58073a85387538653a25382536572a372607280526532a0514051a1b072a063705310321063b853b782b6a2b5a0b5b1a586538253a6726072b05254b1a05165b0a1b0b2a072a032a0b370a3706370317063b8a2b5a0b5b1a5b0a586736072b052a051a1b071b065a0b3a0b2a082a072a0b370a37063b8a8b772b5a0b571a5b0a5ba75867382738073a85387535370)) = box30328_30_gram373_run0 := by decide +kernel

private def box30328_30_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram373_run0.bind (run row30328Orientation.signs 32 0xa274726472634263a25374a2768253824382a37264714271a461746171b061b072a0a48074804380a8706370873064a982b6b1a56385748360738653a25382535382a3726172b05280528532653274b1a6b0a1b0b2a072a0a480a870873063b882b6b3a5b1a5b0a58073a85387538653a25382536572a372607280526532a0514051a1b072a063705310321063b853b782b6a2b5a0b5b1a586538253a6726072b05254b1a05165b0a1b0b2a072a032a0b370a3706370))).map Grid.toRows)
private def box30328_30_gram373_run32 : Option (Grid 12) := box30328_30_gram373_run32Rows.map Grid.ofRows
private theorem box30328_30_gram373_run32_eq : (box30328_30_gram373_run0.bind (run row30328Orientation.signs 32 0xa274726472634263a25374a2768253824382a37264714271a461746171b061b072a0a48074804380a8706370873064a982b6b1a56385748360738653a25382535382a3726172b05280528532653274b1a6b0a1b0b2a072a0a480a870873063b882b6b3a5b1a5b0a58073a85387538653a25382536572a372607280526532a0514051a1b072a063705310321063b853b782b6a2b5a0b5b1a586538253a6726072b05254b1a05165b0a1b0b2a072a032a0b370a3706370)) = box30328_30_gram373_run32 := by decide +kernel

private def box30328_30_gram373_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram373_run32.bind (run row30328Orientation.signs 32 0xa274726472634263a25374a2768253824382a37264714271a461746171b061b072a0a48074804380a8706370873064a982b6b1a56385748360738653a25382535382a3726172b05280528532653274b1a6b0a1b0b2a072a0a480a870873063b882b6b3a5b1a5b0a58073a85387538653a25382536572))).map Grid.toRows)
private def box30328_30_gram373_run64 : Option (Grid 12) := box30328_30_gram373_run64Rows.map Grid.ofRows
private theorem box30328_30_gram373_run64_eq : (box30328_30_gram373_run32.bind (run row30328Orientation.signs 32 0xa274726472634263a25374a2768253824382a37264714271a461746171b061b072a0a48074804380a8706370873064a982b6b1a56385748360738653a25382535382a3726172b05280528532653274b1a6b0a1b0b2a072a0a480a870873063b882b6b3a5b1a5b0a58073a85387538653a25382536572)) = box30328_30_gram373_run64 := by decide +kernel

private def box30328_30_gram373_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram373_run64.bind (run row30328Orientation.signs 27 0xa274726472634263a25374a2768253824382a37264714271a461746171b061b072a0a48074804380a8706370873064a982b6b1a56385))).map Grid.toRows)
private def box30328_30_gram373_run96 : Option (Grid 12) := box30328_30_gram373_run96Rows.map Grid.ofRows
private theorem box30328_30_gram373_run96_eq : (box30328_30_gram373_run64.bind (run row30328Orientation.signs 27 0xa274726472634263a25374a2768253824382a37264714271a461746171b061b072a0a48074804380a8706370873064a982b6b1a56385)) = box30328_30_gram373_run96 := by decide +kernel

private theorem box30328_30_gram373_run : box30328_30_gram372_left.bind (run row30328Orientation.signs 123 0xa274726472634263a25374a2768253824382a37264714271a461746171b061b072a0a48074804380a8706370873064a982b6b1a56385748360738653a25382535382a3726172b05280528532653274b1a6b0a1b0b2a072a0a480a870873063b882b6b3a5b1a5b0a58073a85387538653a25382536572a372607280526532a0514051a1b072a063705310321063b853b782b6a2b5a0b5b1a586538253a6726072b05254b1a05165b0a1b0b2a072a032a0b370a3706370317063b8a2b5a0b5b1a5b0a586736072b052a051a1b071b065a0b3a0b2a082a072a0b370a37063b8a8b772b5a0b571a5b0a5ba75867382738073a85387535370) = box30328_30_gram373_run96 :=
  run_from_eq row30328Orientation.signs 32 91 0xa274726472634263a25374a2768253824382a37264714271a461746171b061b072a0a48074804380a8706370873064a982b6b1a56385748360738653a25382535382a3726172b05280528532653274b1a6b0a1b0b2a072a0a480a870873063b882b6b3a5b1a5b0a58073a85387538653a25382536572a372607280526532a0514051a1b072a063705310321063b853b782b6a2b5a0b5b1a586538253a6726072b05254b1a05165b0a1b0b2a072a032a0b370a3706370317063b8a2b5a0b5b1a5b0a586736072b052a051a1b071b065a0b3a0b2a082a072a0b370a37063b8a8b772b5a0b571a5b0a5ba75867382738073a85387535370 box30328_30_gram373_run0_eq (run_from_eq row30328Orientation.signs 32 59 0xa274726472634263a25374a2768253824382a37264714271a461746171b061b072a0a48074804380a8706370873064a982b6b1a56385748360738653a25382535382a3726172b05280528532653274b1a6b0a1b0b2a072a0a480a870873063b882b6b3a5b1a5b0a58073a85387538653a25382536572a372607280526532a0514051a1b072a063705310321063b853b782b6a2b5a0b5b1a586538253a6726072b05254b1a05165b0a1b0b2a072a032a0b370a3706370 box30328_30_gram373_run32_eq (run_from_eq row30328Orientation.signs 32 27 0xa274726472634263a25374a2768253824382a37264714271a461746171b061b072a0a48074804380a8706370873064a982b6b1a56385748360738653a25382535382a3726172b05280528532653274b1a6b0a1b0b2a072a0a480a870873063b882b6b3a5b1a5b0a58073a85387538653a25382536572 box30328_30_gram373_run64_eq (box30328_30_gram373_run96_eq)))

def box30328_30_gram373 : Tree 12 := .close 123 0xa274726472634263a25374a2768253824382a37264714271a461746171b061b072a0a48074804380a8706370873064a982b6b1a56385748360738653a25382535382a3726172b05280528532653274b1a6b0a1b0b2a072a0a480a870873063b882b6b3a5b1a5b0a58073a85387538653a25382536572a372607280526532a0514051a1b072a063705310321063b853b782b6a2b5a0b5b1a586538253a6726072b05254b1a05165b0a1b0b2a072a032a0b370a3706370317063b8a2b5a0b5b1a5b0a586736072b052a051a1b071b065a0b3a0b2a082a072a0b370a37063b8a8b772b5a0b571a5b0a5ba75867382738073a85387535370
private theorem box30328_30_gram373_checked : box30328_30_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram372_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram373_run (by decide +kernel)

private def box30328_30_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram372_right.bind (run row30328Orientation.signs 32 0x80738052853282b6876586538253657265326370321063b853b731b7b1a586738273875363a26072a6b0a1b071b072a0b3706370b3105310a2b5b1a5b275a175a0726072b052b271b071a05171b072a03170a2b572b5a0b5b1a571a5b0a5ba75b275a175))).map Grid.toRows)
private def box30328_30_gram374_run0 : Option (Grid 12) := box30328_30_gram374_run0Rows.map Grid.ofRows
private theorem box30328_30_gram374_run0_eq : (box30328_30_gram372_right.bind (run row30328Orientation.signs 32 0x80738052853282b6876586538253657265326370321063b853b731b7b1a586738273875363a26072a6b0a1b071b072a0b3706370b3105310a2b5b1a5b275a175a0726072b052b271b071a05171b072a03170a2b572b5a0b5b1a571a5b0a5ba75b275a175)) = box30328_30_gram374_run0 := by decide +kernel

private def box30328_30_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram374_run0.bind (run row30328Orientation.signs 18 0x80738052853282b6876586538253657265326370321063b853b731b7b1a5867382738753))).map Grid.toRows)
private def box30328_30_gram374_run32 : Option (Grid 12) := box30328_30_gram374_run32Rows.map Grid.ofRows
private theorem box30328_30_gram374_run32_eq : (box30328_30_gram374_run0.bind (run row30328Orientation.signs 18 0x80738052853282b6876586538253657265326370321063b853b731b7b1a5867382738753)) = box30328_30_gram374_run32 := by decide +kernel

private theorem box30328_30_gram374_run : box30328_30_gram372_right.bind (run row30328Orientation.signs 50 0x80738052853282b6876586538253657265326370321063b853b731b7b1a586738273875363a26072a6b0a1b071b072a0b3706370b3105310a2b5b1a5b275a175a0726072b052b271b071a05171b072a03170a2b572b5a0b5b1a571a5b0a5ba75b275a175) = box30328_30_gram374_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x80738052853282b6876586538253657265326370321063b853b731b7b1a586738273875363a26072a6b0a1b071b072a0b3706370b3105310a2b5b1a5b275a175a0726072b052b271b071a05171b072a03170a2b572b5a0b5b1a571a5b0a5ba75b275a175 box30328_30_gram374_run0_eq (box30328_30_gram374_run32_eq)

def box30328_30_gram374 : Tree 12 := .close 50 0x80738052853282b6876586538253657265326370321063b853b731b7b1a586738273875363a26072a6b0a1b071b072a0b3706370b3105310a2b5b1a5b275a175a0726072b052b271b071a05171b072a03170a2b572b5a0b5b1a571a5b0a5ba75b275a175
private theorem box30328_30_gram374_checked : box30328_30_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram372_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram374_run (by decide +kernel)

def box30328_30_gram372 : Tree 12 := .split 14 0x31203270b3a072a0a3706370a051a172a0726072b052b27171b072a0 5 7 (-179766600094222) box30328_30_gram373 box30328_30_gram374
private theorem box30328_30_gram372_checked : box30328_30_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram371_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram372_run box30328_30_gram372_left_eq box30328_30_gram372_right_eq box30328_30_gram373_checked box30328_30_gram374_checked

private def box30328_30_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram371_right.bind (run row30328Orientation.signs 2 0x82308073))).map Grid.toRows)
private def box30328_30_gram375_run0 : Option (Grid 12) := box30328_30_gram375_run0Rows.map Grid.ofRows
private theorem box30328_30_gram375_run0_eq : (box30328_30_gram371_right.bind (run row30328Orientation.signs 2 0x82308073)) = box30328_30_gram375_run0 := by decide +kernel

private theorem box30328_30_gram375_run : box30328_30_gram371_right.bind (run row30328Orientation.signs 2 0x82308073) = box30328_30_gram375_run0 :=
  box30328_30_gram375_run0_eq

private def box30328_30_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram375_run0 0 0 5 7 (-179766600094222) false).map Grid.toRows)
private def box30328_30_gram375_left : Option (Grid 12) := box30328_30_gram375_leftRows.map Grid.ofRows
private theorem box30328_30_gram375_left_eq : splitChild? row30328Orientation.signs box30328_30_gram375_run0 0 0 5 7 (-179766600094222) false = box30328_30_gram375_left := by decide +kernel

private def box30328_30_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram375_run0 0 0 5 7 (-179766600094222) true).map Grid.toRows)
private def box30328_30_gram375_right : Option (Grid 12) := box30328_30_gram375_rightRows.map Grid.ofRows
private theorem box30328_30_gram375_right_eq : splitChild? row30328Orientation.signs box30328_30_gram375_run0 0 0 5 7 (-179766600094222) true = box30328_30_gram375_right := by decide +kernel

private def box30328_30_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram375_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram376_run0 : Option (Grid 12) := box30328_30_gram376_run0Rows.map Grid.ofRows
private theorem box30328_30_gram376_run0_eq : (box30328_30_gram375_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram376_run0 := by decide +kernel

private theorem box30328_30_gram376_run : box30328_30_gram375_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram376_run0 :=
  box30328_30_gram376_run0_eq

def box30328_30_gram376 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram376_checked : box30328_30_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram375_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram376_run (by decide +kernel)

private def box30328_30_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram375_right.bind (run row30328Orientation.signs 32 0x852085768276768572856583807372638653825353828052853265326370873063b882b6876560738653805260526532321063b882b6b3a58673807387538253637031705310321063b853b771b086a082a0b3703170a2b5a0b5b1a5b0a5a853a672657231726072b052a051a1b071b0b3a0b2a072a032a0a370a8b772b5a0b571a5b0a5ba75807387535370))).map Grid.toRows)
private def box30328_30_gram377_run0 : Option (Grid 12) := box30328_30_gram377_run0Rows.map Grid.ofRows
private theorem box30328_30_gram377_run0_eq : (box30328_30_gram375_right.bind (run row30328Orientation.signs 32 0x852085768276768572856583807372638653825353828052853265326370873063b882b6876560738653805260526532321063b882b6b3a58673807387538253637031705310321063b853b771b086a082a0b3703170a2b5a0b5b1a5b0a5a853a672657231726072b052a051a1b071b0b3a0b2a072a032a0a370a8b772b5a0b571a5b0a5ba75807387535370)) = box30328_30_gram377_run0 := by decide +kernel

private def box30328_30_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram377_run0.bind (run row30328Orientation.signs 32 0x852085768276768572856583807372638653825353828052853265326370873063b882b6876560738653805260526532321063b882b6b3a58673807387538253637031705310321063b853b7))).map Grid.toRows)
private def box30328_30_gram377_run32 : Option (Grid 12) := box30328_30_gram377_run32Rows.map Grid.ofRows
private theorem box30328_30_gram377_run32_eq : (box30328_30_gram377_run0.bind (run row30328Orientation.signs 32 0x852085768276768572856583807372638653825353828052853265326370873063b882b6876560738653805260526532321063b882b6b3a58673807387538253637031705310321063b853b7)) = box30328_30_gram377_run32 := by decide +kernel

private def box30328_30_gram377_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram377_run32.bind (run row30328Orientation.signs 6 0x852085768276768572856583))).map Grid.toRows)
private def box30328_30_gram377_run64 : Option (Grid 12) := box30328_30_gram377_run64Rows.map Grid.ofRows
private theorem box30328_30_gram377_run64_eq : (box30328_30_gram377_run32.bind (run row30328Orientation.signs 6 0x852085768276768572856583)) = box30328_30_gram377_run64 := by decide +kernel

private theorem box30328_30_gram377_run : box30328_30_gram375_right.bind (run row30328Orientation.signs 70 0x852085768276768572856583807372638653825353828052853265326370873063b882b6876560738653805260526532321063b882b6b3a58673807387538253637031705310321063b853b771b086a082a0b3703170a2b5a0b5b1a5b0a5a853a672657231726072b052a051a1b071b0b3a0b2a072a032a0a370a8b772b5a0b571a5b0a5ba75807387535370) = box30328_30_gram377_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x852085768276768572856583807372638653825353828052853265326370873063b882b6876560738653805260526532321063b882b6b3a58673807387538253637031705310321063b853b771b086a082a0b3703170a2b5a0b5b1a5b0a5a853a672657231726072b052a051a1b071b0b3a0b2a072a032a0a370a8b772b5a0b571a5b0a5ba75807387535370 box30328_30_gram377_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x852085768276768572856583807372638653825353828052853265326370873063b882b6876560738653805260526532321063b882b6b3a58673807387538253637031705310321063b853b7 box30328_30_gram377_run32_eq (box30328_30_gram377_run64_eq))

def box30328_30_gram377 : Tree 12 := .close 70 0x852085768276768572856583807372638653825353828052853265326370873063b882b6876560738653805260526532321063b882b6b3a58673807387538253637031705310321063b853b771b086a082a0b3703170a2b5a0b5b1a5b0a5a853a672657231726072b052a051a1b071b0b3a0b2a072a032a0a370a8b772b5a0b571a5b0a5ba75807387535370
private theorem box30328_30_gram377_checked : box30328_30_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram375_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram377_run (by decide +kernel)

def box30328_30_gram375 : Tree 12 := .split 2 0x82308073 5 7 (-179766600094222) box30328_30_gram376 box30328_30_gram377
private theorem box30328_30_gram375_checked : box30328_30_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram371_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram375_run box30328_30_gram375_left_eq box30328_30_gram375_right_eq box30328_30_gram376_checked box30328_30_gram377_checked

def box30328_30_gram371 : Tree 12 := .split 12 0x6372b052a051a1b0b2a032a0a3704210a0b5b0a5b0522150 0 7 (86013174373092) box30328_30_gram372 box30328_30_gram375
private theorem box30328_30_gram371_checked : box30328_30_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram365_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram371_run box30328_30_gram371_left_eq box30328_30_gram371_right_eq box30328_30_gram372_checked box30328_30_gram375_checked

def box30328_30_gram365 : Tree 12 := .split 47 0x72b571a5a1b0b2a0a0b5b0a5b05274b1a051a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (153377337276481) box30328_30_gram366 box30328_30_gram371
private theorem box30328_30_gram365_checked : box30328_30_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram357_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram365_run box30328_30_gram365_left_eq box30328_30_gram365_right_eq box30328_30_gram366_checked box30328_30_gram371_checked

def box30328_30_gram357 : Tree 12 := .split 1 0x4051 5 7 (-189682446628139) box30328_30_gram358 box30328_30_gram365
theorem box30328_30_gram357_checked : box30328_30_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram301_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram357_run box30328_30_gram357_left_eq box30328_30_gram357_right_eq box30328_30_gram358_checked box30328_30_gram365_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
