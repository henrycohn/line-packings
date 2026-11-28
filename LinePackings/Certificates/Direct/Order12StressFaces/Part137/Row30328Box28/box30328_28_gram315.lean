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
private def box30328_28_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram299_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_28_gram315_run0 : Option (Grid 12) := box30328_28_gram315_run0Rows.map Grid.ofRows
private theorem box30328_28_gram315_run0_eq : (box30328_28_gram299_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_28_gram315_run0 := by decide +kernel

private theorem box30328_28_gram315_run : box30328_28_gram299_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_28_gram315_run0 :=
  box30328_28_gram315_run0_eq

private def box30328_28_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram315_run0 0 0 0 5 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram315_left : Option (Grid 12) := box30328_28_gram315_leftRows.map Grid.ofRows
private theorem box30328_28_gram315_left_eq : splitChild? row30328Orientation.signs box30328_28_gram315_run0 0 0 0 5 (130234429369519) false = box30328_28_gram315_left := by decide +kernel

private def box30328_28_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram315_run0 0 0 0 5 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram315_right : Option (Grid 12) := box30328_28_gram315_rightRows.map Grid.ofRows
private theorem box30328_28_gram315_right_eq : splitChild? row30328Orientation.signs box30328_28_gram315_run0 0 0 0 5 (130234429369519) true = box30328_28_gram315_right := by decide +kernel

private def box30328_28_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram315_left.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_28_gram316_run0 : Option (Grid 12) := box30328_28_gram316_run0Rows.map Grid.ofRows
private theorem box30328_28_gram316_run0_eq : (box30328_28_gram315_left.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_28_gram316_run0 := by decide +kernel

private theorem box30328_28_gram316_run : box30328_28_gram315_left.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_28_gram316_run0 :=
  box30328_28_gram316_run0_eq

private def box30328_28_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram316_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram316_left : Option (Grid 12) := box30328_28_gram316_leftRows.map Grid.ofRows
private theorem box30328_28_gram316_left_eq : splitChild? row30328Orientation.signs box30328_28_gram316_run0 0 0 0 7 (107688636678228) false = box30328_28_gram316_left := by decide +kernel

private def box30328_28_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram316_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram316_right : Option (Grid 12) := box30328_28_gram316_rightRows.map Grid.ofRows
private theorem box30328_28_gram316_right_eq : splitChild? row30328Orientation.signs box30328_28_gram316_run0 0 0 0 7 (107688636678228) true = box30328_28_gram316_right := by decide +kernel

private def box30328_28_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram316_left.bind (run row30328Orientation.signs 32 0xb210b073b3a0b073a372a172b052b271a051b3a03270721071a5a372a172a072b052b271a0513270721071a5a1723120721071a5a172721071a5b0a5a172721071a572a07120))).map Grid.toRows)
private def box30328_28_gram317_run0 : Option (Grid 12) := box30328_28_gram317_run0Rows.map Grid.ofRows
private theorem box30328_28_gram317_run0_eq : (box30328_28_gram316_left.bind (run row30328Orientation.signs 32 0xb210b073b3a0b073a372a172b052b271a051b3a03270721071a5a372a172a072b052b271a0513270721071a5a1723120721071a5a172721071a5b0a5a172721071a572a07120)) = box30328_28_gram317_run0 := by decide +kernel

private def box30328_28_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram317_run0.bind (run row30328Orientation.signs 3 0xb210b073b3a0))).map Grid.toRows)
private def box30328_28_gram317_run32 : Option (Grid 12) := box30328_28_gram317_run32Rows.map Grid.ofRows
private theorem box30328_28_gram317_run32_eq : (box30328_28_gram317_run0.bind (run row30328Orientation.signs 3 0xb210b073b3a0)) = box30328_28_gram317_run32 := by decide +kernel

private theorem box30328_28_gram317_run : box30328_28_gram316_left.bind (run row30328Orientation.signs 35 0xb210b073b3a0b073a372a172b052b271a051b3a03270721071a5a372a172a072b052b271a0513270721071a5a1723120721071a5a172721071a5b0a5a172721071a572a07120) = box30328_28_gram317_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0xb210b073b3a0b073a372a172b052b271a051b3a03270721071a5a372a172a072b052b271a0513270721071a5a1723120721071a5a172721071a5b0a5a172721071a572a07120 box30328_28_gram317_run0_eq (box30328_28_gram317_run32_eq)

private def box30328_28_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram317_run32 0 0 5 7 (-178982696418779) false).map Grid.toRows)
private def box30328_28_gram317_left : Option (Grid 12) := box30328_28_gram317_leftRows.map Grid.ofRows
private theorem box30328_28_gram317_left_eq : splitChild? row30328Orientation.signs box30328_28_gram317_run32 0 0 5 7 (-178982696418779) false = box30328_28_gram317_left := by decide +kernel

private def box30328_28_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram317_run32 0 0 5 7 (-178982696418779) true).map Grid.toRows)
private def box30328_28_gram317_right : Option (Grid 12) := box30328_28_gram317_rightRows.map Grid.ofRows
private theorem box30328_28_gram317_right_eq : splitChild? row30328Orientation.signs box30328_28_gram317_run32 0 0 5 7 (-178982696418779) true = box30328_28_gram317_right := by decide +kernel

private def box30328_28_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram317_left.bind (run row30328Orientation.signs 20 0x8073a8538753a3b753b7b37031b7b073b3a0a672a372a0726072327071207210a8b572b571a5ba75))).map Grid.toRows)
private def box30328_28_gram318_run0 : Option (Grid 12) := box30328_28_gram318_run0Rows.map Grid.ofRows
private theorem box30328_28_gram318_run0_eq : (box30328_28_gram317_left.bind (run row30328Orientation.signs 20 0x8073a8538753a3b753b7b37031b7b073b3a0a672a372a0726072327071207210a8b572b571a5ba75)) = box30328_28_gram318_run0 := by decide +kernel

private theorem box30328_28_gram318_run : box30328_28_gram317_left.bind (run row30328Orientation.signs 20 0x8073a8538753a3b753b7b37031b7b073b3a0a672a372a0726072327071207210a8b572b571a5ba75) = box30328_28_gram318_run0 :=
  box30328_28_gram318_run0_eq

private def box30328_28_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram318_run0 0 0 0 5 (124597981196696) false).map Grid.toRows)
private def box30328_28_gram318_left : Option (Grid 12) := box30328_28_gram318_leftRows.map Grid.ofRows
private theorem box30328_28_gram318_left_eq : splitChild? row30328Orientation.signs box30328_28_gram318_run0 0 0 0 5 (124597981196696) false = box30328_28_gram318_left := by decide +kernel

private def box30328_28_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram318_run0 0 0 0 5 (124597981196696) true).map Grid.toRows)
private def box30328_28_gram318_right : Option (Grid 12) := box30328_28_gram318_rightRows.map Grid.ofRows
private theorem box30328_28_gram318_right_eq : splitChild? row30328Orientation.signs box30328_28_gram318_run0 0 0 0 5 (124597981196696) true = box30328_28_gram318_right := by decide +kernel

private def box30328_28_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram318_left.bind (run row30328Orientation.signs 26 0x85608650652060b880b68073876286526052653263b882b6658386738253637282305320321063b886a0317071207210b0522150))).map Grid.toRows)
private def box30328_28_gram319_run0 : Option (Grid 12) := box30328_28_gram319_run0Rows.map Grid.ofRows
private theorem box30328_28_gram319_run0_eq : (box30328_28_gram318_left.bind (run row30328Orientation.signs 26 0x85608650652060b880b68073876286526052653263b882b6658386738253637282305320321063b886a0317071207210b0522150)) = box30328_28_gram319_run0 := by decide +kernel

private theorem box30328_28_gram319_run : box30328_28_gram318_left.bind (run row30328Orientation.signs 26 0x85608650652060b880b68073876286526052653263b882b6658386738253637282305320321063b886a0317071207210b0522150) = box30328_28_gram319_run0 :=
  box30328_28_gram319_run0_eq

def box30328_28_gram319 : Tree 12 := .close 26 0x85608650652060b880b68073876286526052653263b882b6658386738253637282305320321063b886a0317071207210b0522150
private theorem box30328_28_gram319_checked : box30328_28_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram318_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram319_run (by decide +kernel)

private def box30328_28_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram318_right.bind (run row30328Orientation.signs 11 0x63b886a0a853a3b753b7b3707210a0b5b052a0512150))).map Grid.toRows)
private def box30328_28_gram320_run0 : Option (Grid 12) := box30328_28_gram320_run0Rows.map Grid.ofRows
private theorem box30328_28_gram320_run0_eq : (box30328_28_gram318_right.bind (run row30328Orientation.signs 11 0x63b886a0a853a3b753b7b3707210a0b5b052a0512150)) = box30328_28_gram320_run0 := by decide +kernel

private theorem box30328_28_gram320_run : box30328_28_gram318_right.bind (run row30328Orientation.signs 11 0x63b886a0a853a3b753b7b3707210a0b5b052a0512150) = box30328_28_gram320_run0 :=
  box30328_28_gram320_run0_eq

private def box30328_28_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram320_run0 0 0 0 7 (102052188505405) false).map Grid.toRows)
private def box30328_28_gram320_left : Option (Grid 12) := box30328_28_gram320_leftRows.map Grid.ofRows
private theorem box30328_28_gram320_left_eq : splitChild? row30328Orientation.signs box30328_28_gram320_run0 0 0 0 7 (102052188505405) false = box30328_28_gram320_left := by decide +kernel

private def box30328_28_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram320_run0 0 0 0 7 (102052188505405) true).map Grid.toRows)
private def box30328_28_gram320_right : Option (Grid 12) := box30328_28_gram320_rightRows.map Grid.ofRows
private theorem box30328_28_gram320_right_eq : splitChild? row30328Orientation.signs box30328_28_gram320_run0 0 0 0 7 (102052188505405) true = box30328_28_gram320_right := by decide +kernel

private def box30328_28_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram320_left.bind (run row30328Orientation.signs 23 0x8065658380738762536260528532653263b882b6658386538253637265b08230532053103210b071317071207210))).map Grid.toRows)
private def box30328_28_gram321_run0 : Option (Grid 12) := box30328_28_gram321_run0Rows.map Grid.ofRows
private theorem box30328_28_gram321_run0_eq : (box30328_28_gram320_left.bind (run row30328Orientation.signs 23 0x8065658380738762536260528532653263b882b6658386538253637265b08230532053103210b071317071207210)) = box30328_28_gram321_run0 := by decide +kernel

private theorem box30328_28_gram321_run : box30328_28_gram320_left.bind (run row30328Orientation.signs 23 0x8065658380738762536260528532653263b882b6658386538253637265b08230532053103210b071317071207210) = box30328_28_gram321_run0 :=
  box30328_28_gram321_run0_eq

def box30328_28_gram321 : Tree 12 := .close 23 0x8065658380738762536260528532653263b882b6658386538253637265b08230532053103210b071317071207210
private theorem box30328_28_gram321_checked : box30328_28_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram320_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram321_run (by decide +kernel)

private def box30328_28_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram320_right.bind (run row30328Orientation.signs 30 0x806565838073856353826372876260527632653272a063b882b665838653a2538253a372637265b065a08230532053103210b073a072607231707230))).map Grid.toRows)
private def box30328_28_gram322_run0 : Option (Grid 12) := box30328_28_gram322_run0Rows.map Grid.ofRows
private theorem box30328_28_gram322_run0_eq : (box30328_28_gram320_right.bind (run row30328Orientation.signs 30 0x806565838073856353826372876260527632653272a063b882b665838653a2538253a372637265b065a08230532053103210b073a072607231707230)) = box30328_28_gram322_run0 := by decide +kernel

private theorem box30328_28_gram322_run : box30328_28_gram320_right.bind (run row30328Orientation.signs 30 0x806565838073856353826372876260527632653272a063b882b665838653a2538253a372637265b065a08230532053103210b073a072607231707230) = box30328_28_gram322_run0 :=
  box30328_28_gram322_run0_eq

def box30328_28_gram322 : Tree 12 := .close 30 0x806565838073856353826372876260527632653272a063b882b665838653a2538253a372637265b065a08230532053103210b073a072607231707230
private theorem box30328_28_gram322_checked : box30328_28_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram320_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram322_run (by decide +kernel)

def box30328_28_gram320 : Tree 12 := .split 11 0x63b886a0a853a3b753b7b3707210a0b5b052a0512150 0 7 (102052188505405) box30328_28_gram321 box30328_28_gram322
private theorem box30328_28_gram320_checked : box30328_28_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram318_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram320_run box30328_28_gram320_left_eq box30328_28_gram320_right_eq box30328_28_gram321_checked box30328_28_gram322_checked

def box30328_28_gram318 : Tree 12 := .split 20 0x8073a8538753a3b753b7b37031b7b073b3a0a672a372a0726072327071207210a8b572b571a5ba75 0 5 (124597981196696) box30328_28_gram319 box30328_28_gram320
private theorem box30328_28_gram318_checked : box30328_28_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram317_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram318_run box30328_28_gram318_left_eq box30328_28_gram318_right_eq box30328_28_gram319_checked box30328_28_gram320_checked

private def box30328_28_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram317_right.bind (run row30328Orientation.signs 32 0x86535382856263528532653263b882b6658386538253637286505320321053b782738073875363a265b0b3703170321053b731b7a2b5b2756072b071b3a0a37071205310721031b7a0b7b0a772b571a5ba75))).map Grid.toRows)
private def box30328_28_gram323_run0 : Option (Grid 12) := box30328_28_gram323_run0Rows.map Grid.ofRows
private theorem box30328_28_gram323_run0_eq : (box30328_28_gram317_right.bind (run row30328Orientation.signs 32 0x86535382856263528532653263b882b6658386538253637286505320321053b782738073875363a265b0b3703170321053b731b7a2b5b2756072b071b3a0a37071205310721031b7a0b7b0a772b571a5ba75)) = box30328_28_gram323_run0 := by decide +kernel

private def box30328_28_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram323_run0.bind (run row30328Orientation.signs 9 0x86535382856263528532653263b882b66583))).map Grid.toRows)
private def box30328_28_gram323_run32 : Option (Grid 12) := box30328_28_gram323_run32Rows.map Grid.ofRows
private theorem box30328_28_gram323_run32_eq : (box30328_28_gram323_run0.bind (run row30328Orientation.signs 9 0x86535382856263528532653263b882b66583)) = box30328_28_gram323_run32 := by decide +kernel

private theorem box30328_28_gram323_run : box30328_28_gram317_right.bind (run row30328Orientation.signs 41 0x86535382856263528532653263b882b6658386538253637286505320321053b782738073875363a265b0b3703170321053b731b7a2b5b2756072b071b3a0a37071205310721031b7a0b7b0a772b571a5ba75) = box30328_28_gram323_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x86535382856263528532653263b882b6658386538253637286505320321053b782738073875363a265b0b3703170321053b731b7a2b5b2756072b071b3a0a37071205310721031b7a0b7b0a772b571a5ba75 box30328_28_gram323_run0_eq (box30328_28_gram323_run32_eq)

def box30328_28_gram323 : Tree 12 := .close 41 0x86535382856263528532653263b882b6658386538253637286505320321053b782738073875363a265b0b3703170321053b731b7a2b5b2756072b071b3a0a37071205310721031b7a0b7b0a772b571a5ba75
private theorem box30328_28_gram323_checked : box30328_28_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram317_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram323_run (by decide +kernel)

def box30328_28_gram317 : Tree 12 := .split 35 0xb210b073b3a0b073a372a172b052b271a051b3a03270721071a5a372a172a072b052b271a0513270721071a5a1723120721071a5a172721071a5b0a5a172721071a572a07120 5 7 (-178982696418779) box30328_28_gram318 box30328_28_gram323
private theorem box30328_28_gram317_checked : box30328_28_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram316_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram317_run box30328_28_gram317_left_eq box30328_28_gram317_right_eq box30328_28_gram318_checked box30328_28_gram323_checked

private def box30328_28_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram316_right.bind (run row30328Orientation.signs 32 0xb370b250b073b370b073b3a0a072b052b210b073a372b3a072a032a0b073a372a051b3a072a032a0a372a172a072b052b27172a071a5b0a5a051a12071206372a072327072507230))).map Grid.toRows)
private def box30328_28_gram324_run0 : Option (Grid 12) := box30328_28_gram324_run0Rows.map Grid.ofRows
private theorem box30328_28_gram324_run0_eq : (box30328_28_gram316_right.bind (run row30328Orientation.signs 32 0xb370b250b073b370b073b3a0a072b052b210b073a372b3a072a032a0b073a372a051b3a072a032a0a372a172a072b052b27172a071a5b0a5a051a12071206372a072327072507230)) = box30328_28_gram324_run0 := by decide +kernel

private def box30328_28_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram324_run0.bind (run row30328Orientation.signs 4 0xb370b250b073b370))).map Grid.toRows)
private def box30328_28_gram324_run32 : Option (Grid 12) := box30328_28_gram324_run32Rows.map Grid.ofRows
private theorem box30328_28_gram324_run32_eq : (box30328_28_gram324_run0.bind (run row30328Orientation.signs 4 0xb370b250b073b370)) = box30328_28_gram324_run32 := by decide +kernel

private theorem box30328_28_gram324_run : box30328_28_gram316_right.bind (run row30328Orientation.signs 36 0xb370b250b073b370b073b3a0a072b052b210b073a372b3a072a032a0b073a372a051b3a072a032a0a372a172a072b052b27172a071a5b0a5a051a12071206372a072327072507230) = box30328_28_gram324_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0xb370b250b073b370b073b3a0a072b052b210b073a372b3a072a032a0b073a372a051b3a072a032a0a372a172a072b052b27172a071a5b0a5a051a12071206372a072327072507230 box30328_28_gram324_run0_eq (box30328_28_gram324_run32_eq)

private def box30328_28_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram324_run32 0 0 5 7 (-178982696418779) false).map Grid.toRows)
private def box30328_28_gram324_left : Option (Grid 12) := box30328_28_gram324_leftRows.map Grid.ofRows
private theorem box30328_28_gram324_left_eq : splitChild? row30328Orientation.signs box30328_28_gram324_run32 0 0 5 7 (-178982696418779) false = box30328_28_gram324_left := by decide +kernel

private def box30328_28_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram324_run32 0 0 5 7 (-178982696418779) true).map Grid.toRows)
private def box30328_28_gram324_right : Option (Grid 12) := box30328_28_gram324_rightRows.map Grid.ofRows
private theorem box30328_28_gram324_right_eq : splitChild? row30328Orientation.signs box30328_28_gram324_run32 0 0 5 7 (-178982696418779) true = box30328_28_gram324_right := by decide +kernel

private def box30328_28_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram324_left.bind (run row30328Orientation.signs 32 0x8520827672b576858675b2658073873065208765807360738052652063b882b68765607386536370652063b860738653825363b8865332a0637063b8605286a082308073a8538753a6726572a372a0726052327053b7a8b572b5ba756572))).map Grid.toRows)
private def box30328_28_gram325_run0 : Option (Grid 12) := box30328_28_gram325_run0Rows.map Grid.ofRows
private theorem box30328_28_gram325_run0_eq : (box30328_28_gram324_left.bind (run row30328Orientation.signs 32 0x8520827672b576858675b2658073873065208765807360738052652063b882b68765607386536370652063b860738653825363b8865332a0637063b8605286a082308073a8538753a6726572a372a0726052327053b7a8b572b5ba756572)) = box30328_28_gram325_run0 := by decide +kernel

private def box30328_28_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram325_run0.bind (run row30328Orientation.signs 15 0x8520827672b576858675b2658073873065208765807360738052652063b8))).map Grid.toRows)
private def box30328_28_gram325_run32 : Option (Grid 12) := box30328_28_gram325_run32Rows.map Grid.ofRows
private theorem box30328_28_gram325_run32_eq : (box30328_28_gram325_run0.bind (run row30328Orientation.signs 15 0x8520827672b576858675b2658073873065208765807360738052652063b8)) = box30328_28_gram325_run32 := by decide +kernel

private theorem box30328_28_gram325_run : box30328_28_gram324_left.bind (run row30328Orientation.signs 47 0x8520827672b576858675b2658073873065208765807360738052652063b882b68765607386536370652063b860738653825363b8865332a0637063b8605286a082308073a8538753a6726572a372a0726052327053b7a8b572b5ba756572) = box30328_28_gram325_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x8520827672b576858675b2658073873065208765807360738052652063b882b68765607386536370652063b860738653825363b8865332a0637063b8605286a082308073a8538753a6726572a372a0726052327053b7a8b572b5ba756572 box30328_28_gram325_run0_eq (box30328_28_gram325_run32_eq)

def box30328_28_gram325 : Tree 12 := .close 47 0x8520827672b576858675b2658073873065208765807360738052652063b882b68765607386536370652063b860738653825363b8865332a0637063b8605286a082308073a8538753a6726572a372a0726052327053b7a8b572b5ba756572
private theorem box30328_28_gram325_checked : box30328_28_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram324_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram325_run (by decide +kernel)

private def box30328_28_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram324_right.bind (run row30328Orientation.signs 32 0x5320321053b7b38732878276768586758765658382535382637031707260825087306520321082b6317680736073865380526520612063b882b68765607386536370652063b86073865363b8865363b8825386a0637082308073a8538753a67265726172a072607272103210a3b753b731b765a7a8b571a5ba75))).map Grid.toRows)
private def box30328_28_gram326_run0 : Option (Grid 12) := box30328_28_gram326_run0Rows.map Grid.ofRows
private theorem box30328_28_gram326_run0_eq : (box30328_28_gram324_right.bind (run row30328Orientation.signs 32 0x5320321053b7b38732878276768586758765658382535382637031707260825087306520321082b6317680736073865380526520612063b882b68765607386536370652063b86073865363b8865363b8825386a0637082308073a8538753a67265726172a072607272103210a3b753b731b765a7a8b571a5ba75)) = box30328_28_gram326_run0 := by decide +kernel

private def box30328_28_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram326_run0.bind (run row30328Orientation.signs 29 0x5320321053b7b38732878276768586758765658382535382637031707260825087306520321082b6317680736073865380526520612063b882b6))).map Grid.toRows)
private def box30328_28_gram326_run32 : Option (Grid 12) := box30328_28_gram326_run32Rows.map Grid.ofRows
private theorem box30328_28_gram326_run32_eq : (box30328_28_gram326_run0.bind (run row30328Orientation.signs 29 0x5320321053b7b38732878276768586758765658382535382637031707260825087306520321082b6317680736073865380526520612063b882b6)) = box30328_28_gram326_run32 := by decide +kernel

private theorem box30328_28_gram326_run : box30328_28_gram324_right.bind (run row30328Orientation.signs 61 0x5320321053b7b38732878276768586758765658382535382637031707260825087306520321082b6317680736073865380526520612063b882b68765607386536370652063b86073865363b8865363b8825386a0637082308073a8538753a67265726172a072607272103210a3b753b731b765a7a8b571a5ba75) = box30328_28_gram326_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x5320321053b7b38732878276768586758765658382535382637031707260825087306520321082b6317680736073865380526520612063b882b68765607386536370652063b86073865363b8865363b8825386a0637082308073a8538753a67265726172a072607272103210a3b753b731b765a7a8b571a5ba75 box30328_28_gram326_run0_eq (box30328_28_gram326_run32_eq)

def box30328_28_gram326 : Tree 12 := .close 61 0x5320321053b7b38732878276768586758765658382535382637031707260825087306520321082b6317680736073865380526520612063b882b68765607386536370652063b86073865363b8865363b8825386a0637082308073a8538753a67265726172a072607272103210a3b753b731b765a7a8b571a5ba75
private theorem box30328_28_gram326_checked : box30328_28_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram324_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram326_run (by decide +kernel)

def box30328_28_gram324 : Tree 12 := .split 36 0xb370b250b073b370b073b3a0a072b052b210b073a372b3a072a032a0b073a372a051b3a072a032a0a372a172a072b052b27172a071a5b0a5a051a12071206372a072327072507230 5 7 (-178982696418779) box30328_28_gram325 box30328_28_gram326
private theorem box30328_28_gram324_checked : box30328_28_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram316_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram324_run box30328_28_gram324_left_eq box30328_28_gram324_right_eq box30328_28_gram325_checked box30328_28_gram326_checked

def box30328_28_gram316 : Tree 12 := .split 2 0xa0512150 0 7 (107688636678228) box30328_28_gram317 box30328_28_gram324
private theorem box30328_28_gram316_checked : box30328_28_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram315_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram316_run box30328_28_gram316_left_eq box30328_28_gram316_right_eq box30328_28_gram317_checked box30328_28_gram324_checked

private def box30328_28_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram315_right.bind (run row30328Orientation.signs 32 0xa0b571a5b0a5b052a051a1b0b2a0b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5b052a0512150))).map Grid.toRows)
private def box30328_28_gram327_run0 : Option (Grid 12) := box30328_28_gram327_run0Rows.map Grid.ofRows
private theorem box30328_28_gram327_run0_eq : (box30328_28_gram315_right.bind (run row30328Orientation.signs 32 0xa0b571a5b0a5b052a051a1b0b2a0b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5b052a0512150)) = box30328_28_gram327_run0 := by decide +kernel

private def box30328_28_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram327_run0.bind (run row30328Orientation.signs 27 0xa0b571a5b0a5b052a051a1b0b2a0b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a0a0b5b0a5))).map Grid.toRows)
private def box30328_28_gram327_run32 : Option (Grid 12) := box30328_28_gram327_run32Rows.map Grid.ofRows
private theorem box30328_28_gram327_run32_eq : (box30328_28_gram327_run0.bind (run row30328Orientation.signs 27 0xa0b571a5b0a5b052a051a1b0b2a0b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a0a0b5b0a5)) = box30328_28_gram327_run32 := by decide +kernel

private theorem box30328_28_gram327_run : box30328_28_gram315_right.bind (run row30328Orientation.signs 59 0xa0b571a5b0a5b052a051a1b0b2a0b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5b052a0512150) = box30328_28_gram327_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0xa0b571a5b0a5b052a051a1b0b2a0b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5b052a0512150 box30328_28_gram327_run0_eq (box30328_28_gram327_run32_eq)

private def box30328_28_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram327_run32 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram327_left : Option (Grid 12) := box30328_28_gram327_leftRows.map Grid.ofRows
private theorem box30328_28_gram327_left_eq : splitChild? row30328Orientation.signs box30328_28_gram327_run32 0 0 0 7 (107688636678228) false = box30328_28_gram327_left := by decide +kernel

private def box30328_28_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram327_run32 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram327_right : Option (Grid 12) := box30328_28_gram327_rightRows.map Grid.ofRows
private theorem box30328_28_gram327_right_eq : splitChild? row30328Orientation.signs box30328_28_gram327_run32 0 0 0 7 (107688636678228) true = box30328_28_gram327_right := by decide +kernel

private def box30328_28_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram327_left.bind (run row30328Orientation.signs 7 0x3120a051a172b052b27171b072a0))).map Grid.toRows)
private def box30328_28_gram328_run0 : Option (Grid 12) := box30328_28_gram328_run0Rows.map Grid.ofRows
private theorem box30328_28_gram328_run0_eq : (box30328_28_gram327_left.bind (run row30328Orientation.signs 7 0x3120a051a172b052b27171b072a0)) = box30328_28_gram328_run0 := by decide +kernel

private theorem box30328_28_gram328_run : box30328_28_gram327_left.bind (run row30328Orientation.signs 7 0x3120a051a172b052b27171b072a0) = box30328_28_gram328_run0 :=
  box30328_28_gram328_run0_eq

private def box30328_28_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram328_run0 0 0 5 7 (-178982696418779) false).map Grid.toRows)
private def box30328_28_gram328_left : Option (Grid 12) := box30328_28_gram328_leftRows.map Grid.ofRows
private theorem box30328_28_gram328_left_eq : splitChild? row30328Orientation.signs box30328_28_gram328_run0 0 0 5 7 (-178982696418779) false = box30328_28_gram328_left := by decide +kernel

private def box30328_28_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram328_run0 0 0 5 7 (-178982696418779) true).map Grid.toRows)
private def box30328_28_gram328_right : Option (Grid 12) := box30328_28_gram328_rightRows.map Grid.ofRows
private theorem box30328_28_gram328_right_eq : splitChild? row30328Orientation.signs box30328_28_gram328_run0 0 0 5 7 (-178982696418779) true = box30328_28_gram328_right := by decide +kernel

private def box30328_28_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram328_left.bind (run row30328Orientation.signs 19 0x63b886a082308073a8538753a3b753b7b370a6726072b3a0a370a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_28_gram329_run0 : Option (Grid 12) := box30328_28_gram329_run0Rows.map Grid.ofRows
private theorem box30328_28_gram329_run0_eq : (box30328_28_gram328_left.bind (run row30328Orientation.signs 19 0x63b886a082308073a8538753a3b753b7b370a6726072b3a0a370a8b572b5a0b571a5b0a5ba75)) = box30328_28_gram329_run0 := by decide +kernel

private theorem box30328_28_gram329_run : box30328_28_gram328_left.bind (run row30328Orientation.signs 19 0x63b886a082308073a8538753a3b753b7b370a6726072b3a0a370a8b572b5a0b571a5b0a5ba75) = box30328_28_gram329_run0 :=
  box30328_28_gram329_run0_eq

private def box30328_28_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram329_run0 0 0 0 5 (135870877542342) false).map Grid.toRows)
private def box30328_28_gram329_left : Option (Grid 12) := box30328_28_gram329_leftRows.map Grid.ofRows
private theorem box30328_28_gram329_left_eq : splitChild? row30328Orientation.signs box30328_28_gram329_run0 0 0 0 5 (135870877542342) false = box30328_28_gram329_left := by decide +kernel

private def box30328_28_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram329_run0 0 0 0 5 (135870877542342) true).map Grid.toRows)
private def box30328_28_gram329_right : Option (Grid 12) := box30328_28_gram329_rightRows.map Grid.ofRows
private theorem box30328_28_gram329_right_eq : splitChild? row30328Orientation.signs box30328_28_gram329_run0 0 0 0 5 (135870877542342) true = box30328_28_gram329_right := by decide +kernel

private def box30328_28_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram329_left.bind (run row30328Orientation.signs 5 0x317272a032a031202150))).map Grid.toRows)
private def box30328_28_gram330_run0 : Option (Grid 12) := box30328_28_gram330_run0Rows.map Grid.ofRows
private theorem box30328_28_gram330_run0_eq : (box30328_28_gram329_left.bind (run row30328Orientation.signs 5 0x317272a032a031202150)) = box30328_28_gram330_run0 := by decide +kernel

private theorem box30328_28_gram330_run : box30328_28_gram329_left.bind (run row30328Orientation.signs 5 0x317272a032a031202150) = box30328_28_gram330_run0 :=
  box30328_28_gram330_run0_eq

private def box30328_28_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram330_run0 0 0 0 7 (102052188505405) false).map Grid.toRows)
private def box30328_28_gram330_left : Option (Grid 12) := box30328_28_gram330_leftRows.map Grid.ofRows
private theorem box30328_28_gram330_left_eq : splitChild? row30328Orientation.signs box30328_28_gram330_run0 0 0 0 7 (102052188505405) false = box30328_28_gram330_left := by decide +kernel

private def box30328_28_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram330_run0 0 0 0 7 (102052188505405) true).map Grid.toRows)
private def box30328_28_gram330_right : Option (Grid 12) := box30328_28_gram330_rightRows.map Grid.ofRows
private theorem box30328_28_gram330_right_eq : splitChild? row30328Orientation.signs box30328_28_gram330_run0 0 0 0 7 (102052188505405) true = box30328_28_gram330_right := by decide +kernel

private def box30328_28_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram330_left.bind (run row30328Orientation.signs 26 0x8076768560858765807386538762605287328532653263b882b6658386538253637265b065a08230531032106072317071207210))).map Grid.toRows)
private def box30328_28_gram331_run0 : Option (Grid 12) := box30328_28_gram331_run0Rows.map Grid.ofRows
private theorem box30328_28_gram331_run0_eq : (box30328_28_gram330_left.bind (run row30328Orientation.signs 26 0x8076768560858765807386538762605287328532653263b882b6658386538253637265b065a08230531032106072317071207210)) = box30328_28_gram331_run0 := by decide +kernel

private theorem box30328_28_gram331_run : box30328_28_gram330_left.bind (run row30328Orientation.signs 26 0x8076768560858765807386538762605287328532653263b882b6658386538253637265b065a08230531032106072317071207210) = box30328_28_gram331_run0 :=
  box30328_28_gram331_run0_eq

def box30328_28_gram331 : Tree 12 := .close 26 0x8076768560858765807386538762605287328532653263b882b6658386538253637265b065a08230531032106072317071207210
private theorem box30328_28_gram331_checked : box30328_28_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram330_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram331_run (by decide +kernel)

private def box30328_28_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram330_right.bind (run row30328Orientation.signs 28 0x80767685608587658073865387626052873276328532653263b882b6658386538253637265b065a082305310321060723170725071507230))).map Grid.toRows)
private def box30328_28_gram332_run0 : Option (Grid 12) := box30328_28_gram332_run0Rows.map Grid.ofRows
private theorem box30328_28_gram332_run0_eq : (box30328_28_gram330_right.bind (run row30328Orientation.signs 28 0x80767685608587658073865387626052873276328532653263b882b6658386538253637265b065a082305310321060723170725071507230)) = box30328_28_gram332_run0 := by decide +kernel

private theorem box30328_28_gram332_run : box30328_28_gram330_right.bind (run row30328Orientation.signs 28 0x80767685608587658073865387626052873276328532653263b882b6658386538253637265b065a082305310321060723170725071507230) = box30328_28_gram332_run0 :=
  box30328_28_gram332_run0_eq

def box30328_28_gram332 : Tree 12 := .close 28 0x80767685608587658073865387626052873276328532653263b882b6658386538253637265b065a082305310321060723170725071507230
private theorem box30328_28_gram332_checked : box30328_28_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram330_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram332_run (by decide +kernel)

def box30328_28_gram330 : Tree 12 := .split 5 0x317272a032a031202150 0 7 (102052188505405) box30328_28_gram331 box30328_28_gram332
private theorem box30328_28_gram330_checked : box30328_28_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram329_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram330_run box30328_28_gram330_left_eq box30328_28_gram330_right_eq box30328_28_gram331_checked box30328_28_gram332_checked

private def box30328_28_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram329_right.bind (run row30328Orientation.signs 32 0x832080b6b086827632767685638572856583807360737263865382535382637280526052873276328532653263b86587827687656583726386538253538263728732653265b05310321063b882b660738653825332a0317063b8a3b753b772b58653317265b086a065a082a032a0b3706370b250a0b5b0a5a6726072b052a051725071502150))).map Grid.toRows)
private def box30328_28_gram333_run0 : Option (Grid 12) := box30328_28_gram333_run0Rows.map Grid.ofRows
private theorem box30328_28_gram333_run0_eq : (box30328_28_gram329_right.bind (run row30328Orientation.signs 32 0x832080b6b086827632767685638572856583807360737263865382535382637280526052873276328532653263b86587827687656583726386538253538263728732653265b05310321063b882b660738653825332a0317063b8a3b753b772b58653317265b086a065a082a032a0b3706370b250a0b5b0a5a6726072b052a051725071502150)) = box30328_28_gram333_run0 := by decide +kernel

private def box30328_28_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram333_run0.bind (run row30328Orientation.signs 32 0x832080b6b086827632767685638572856583807360737263865382535382637280526052873276328532653263b86587827687656583726386538253538263728732653265b0))).map Grid.toRows)
private def box30328_28_gram333_run32 : Option (Grid 12) := box30328_28_gram333_run32Rows.map Grid.ofRows
private theorem box30328_28_gram333_run32_eq : (box30328_28_gram333_run0.bind (run row30328Orientation.signs 32 0x832080b6b086827632767685638572856583807360737263865382535382637280526052873276328532653263b86587827687656583726386538253538263728732653265b0)) = box30328_28_gram333_run32 := by decide +kernel

private def box30328_28_gram333_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram333_run32.bind (run row30328Orientation.signs 3 0x832080b6b086))).map Grid.toRows)
private def box30328_28_gram333_run64 : Option (Grid 12) := box30328_28_gram333_run64Rows.map Grid.ofRows
private theorem box30328_28_gram333_run64_eq : (box30328_28_gram333_run32.bind (run row30328Orientation.signs 3 0x832080b6b086)) = box30328_28_gram333_run64 := by decide +kernel

private theorem box30328_28_gram333_run : box30328_28_gram329_right.bind (run row30328Orientation.signs 67 0x832080b6b086827632767685638572856583807360737263865382535382637280526052873276328532653263b86587827687656583726386538253538263728732653265b05310321063b882b660738653825332a0317063b8a3b753b772b58653317265b086a065a082a032a0b3706370b250a0b5b0a5a6726072b052a051725071502150) = box30328_28_gram333_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x832080b6b086827632767685638572856583807360737263865382535382637280526052873276328532653263b86587827687656583726386538253538263728732653265b05310321063b882b660738653825332a0317063b8a3b753b772b58653317265b086a065a082a032a0b3706370b250a0b5b0a5a6726072b052a051725071502150 box30328_28_gram333_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x832080b6b086827632767685638572856583807360737263865382535382637280526052873276328532653263b86587827687656583726386538253538263728732653265b0 box30328_28_gram333_run32_eq (box30328_28_gram333_run64_eq))

def box30328_28_gram333 : Tree 12 := .close 67 0x832080b6b086827632767685638572856583807360737263865382535382637280526052873276328532653263b86587827687656583726386538253538263728732653265b05310321063b882b660738653825332a0317063b8a3b753b772b58653317265b086a065a082a032a0b3706370b250a0b5b0a5a6726072b052a051725071502150
private theorem box30328_28_gram333_checked : box30328_28_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram329_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram333_run (by decide +kernel)

def box30328_28_gram329 : Tree 12 := .split 19 0x63b886a082308073a8538753a3b753b7b370a6726072b3a0a370a8b572b5a0b571a5b0a5ba75 0 5 (135870877542342) box30328_28_gram330 box30328_28_gram333
private theorem box30328_28_gram329_checked : box30328_28_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram328_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram329_run box30328_28_gram329_left_eq box30328_28_gram329_right_eq box30328_28_gram330_checked box30328_28_gram333_checked

private def box30328_28_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram328_right.bind (run row30328Orientation.signs 32 0x652065876087708680767685867587656583807360735382637287626052873276328532653272a063b882b665838653a253a3726372a072653272a063b8a25382536572a37286a08230531032108073a85387533170a3b753b7a6723172a072607272a032a0b370a372a072b07171b0b3a0a3703270a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_28_gram334_run0 : Option (Grid 12) := box30328_28_gram334_run0Rows.map Grid.ofRows
private theorem box30328_28_gram334_run0_eq : (box30328_28_gram328_right.bind (run row30328Orientation.signs 32 0x652065876087708680767685867587656583807360735382637287626052873276328532653272a063b882b665838653a253a3726372a072653272a063b8a25382536572a37286a08230531032108073a85387533170a3b753b7a6723172a072607272a032a0b370a372a072b07171b0b3a0a3703270a8b572b5a0b571a5b0a5ba75)) = box30328_28_gram334_run0 := by decide +kernel

private def box30328_28_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram334_run0.bind (run row30328Orientation.signs 32 0x652065876087708680767685867587656583807360735382637287626052873276328532653272a063b882b665838653a253a3726372a072653272a063b8a2538253))).map Grid.toRows)
private def box30328_28_gram334_run32 : Option (Grid 12) := box30328_28_gram334_run32Rows.map Grid.ofRows
private theorem box30328_28_gram334_run32_eq : (box30328_28_gram334_run0.bind (run row30328Orientation.signs 32 0x652065876087708680767685867587656583807360735382637287626052873276328532653272a063b882b665838653a253a3726372a072653272a063b8a2538253)) = box30328_28_gram334_run32 := by decide +kernel

private def box30328_28_gram334_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram334_run32.bind (run row30328Orientation.signs 1 0x6520))).map Grid.toRows)
private def box30328_28_gram334_run64 : Option (Grid 12) := box30328_28_gram334_run64Rows.map Grid.ofRows
private theorem box30328_28_gram334_run64_eq : (box30328_28_gram334_run32.bind (run row30328Orientation.signs 1 0x6520)) = box30328_28_gram334_run64 := by decide +kernel

private theorem box30328_28_gram334_run : box30328_28_gram328_right.bind (run row30328Orientation.signs 65 0x652065876087708680767685867587656583807360735382637287626052873276328532653272a063b882b665838653a253a3726372a072653272a063b8a25382536572a37286a08230531032108073a85387533170a3b753b7a6723172a072607272a032a0b370a372a072b07171b0b3a0a3703270a8b572b5a0b571a5b0a5ba75) = box30328_28_gram334_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x652065876087708680767685867587656583807360735382637287626052873276328532653272a063b882b665838653a253a3726372a072653272a063b8a25382536572a37286a08230531032108073a85387533170a3b753b7a6723172a072607272a032a0b370a372a072b07171b0b3a0a3703270a8b572b5a0b571a5b0a5ba75 box30328_28_gram334_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x652065876087708680767685867587656583807360735382637287626052873276328532653272a063b882b665838653a253a3726372a072653272a063b8a2538253 box30328_28_gram334_run32_eq (box30328_28_gram334_run64_eq))

def box30328_28_gram334 : Tree 12 := .close 65 0x652065876087708680767685867587656583807360735382637287626052873276328532653272a063b882b665838653a253a3726372a072653272a063b8a25382536572a37286a08230531032108073a85387533170a3b753b7a6723172a072607272a032a0b370a372a072b07171b0b3a0a3703270a8b572b5a0b571a5b0a5ba75
private theorem box30328_28_gram334_checked : box30328_28_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram328_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram334_run (by decide +kernel)

def box30328_28_gram328 : Tree 12 := .split 7 0x3120a051a172b052b27171b072a0 5 7 (-178982696418779) box30328_28_gram329 box30328_28_gram334
private theorem box30328_28_gram328_checked : box30328_28_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram327_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram328_run box30328_28_gram328_left_eq box30328_28_gram328_right_eq box30328_28_gram329_checked box30328_28_gram334_checked

private def box30328_28_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram327_right.bind (run row30328Orientation.signs 32 0xb073a372b3a032a0a37232a0a37232a0a37272a032a0a051a1b0a0b5b073b052b3a0b2a0a0b5b073b052a051a1b0b3a0b2a0a0b5b0a5a372b052a051a1b0b2a072a0537032707230))).map Grid.toRows)
private def box30328_28_gram335_run0 : Option (Grid 12) := box30328_28_gram335_run0Rows.map Grid.ofRows
private theorem box30328_28_gram335_run0_eq : (box30328_28_gram327_right.bind (run row30328Orientation.signs 32 0xb073a372b3a032a0a37232a0a37232a0a37272a032a0a051a1b0a0b5b073b052b3a0b2a0a0b5b073b052a051a1b0b3a0b2a0a0b5b0a5a372b052a051a1b0b2a072a0537032707230)) = box30328_28_gram335_run0 := by decide +kernel

private def box30328_28_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram335_run0.bind (run row30328Orientation.signs 4 0xb073a372b3a032a0))).map Grid.toRows)
private def box30328_28_gram335_run32 : Option (Grid 12) := box30328_28_gram335_run32Rows.map Grid.ofRows
private theorem box30328_28_gram335_run32_eq : (box30328_28_gram335_run0.bind (run row30328Orientation.signs 4 0xb073a372b3a032a0)) = box30328_28_gram335_run32 := by decide +kernel

private theorem box30328_28_gram335_run : box30328_28_gram327_right.bind (run row30328Orientation.signs 36 0xb073a372b3a032a0a37232a0a37232a0a37272a032a0a051a1b0a0b5b073b052b3a0b2a0a0b5b073b052a051a1b0b3a0b2a0a0b5b0a5a372b052a051a1b0b2a072a0537032707230) = box30328_28_gram335_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0xb073a372b3a032a0a37232a0a37232a0a37272a032a0a051a1b0a0b5b073b052b3a0b2a0a0b5b073b052a051a1b0b3a0b2a0a0b5b0a5a372b052a051a1b0b2a072a0537032707230 box30328_28_gram335_run0_eq (box30328_28_gram335_run32_eq)

private def box30328_28_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram335_run32 0 0 5 7 (-178982696418779) false).map Grid.toRows)
private def box30328_28_gram335_left : Option (Grid 12) := box30328_28_gram335_leftRows.map Grid.ofRows
private theorem box30328_28_gram335_left_eq : splitChild? row30328Orientation.signs box30328_28_gram335_run32 0 0 5 7 (-178982696418779) false = box30328_28_gram335_left := by decide +kernel

private def box30328_28_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram335_run32 0 0 5 7 (-178982696418779) true).map Grid.toRows)
private def box30328_28_gram335_right : Option (Grid 12) := box30328_28_gram335_rightRows.map Grid.ofRows
private theorem box30328_28_gram335_right_eq : splitChild? row30328Orientation.signs box30328_28_gram335_run32 0 0 5 7 (-178982696418779) true = box30328_28_gram335_right := by decide +kernel

private def box30328_28_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram335_left.bind (run row30328Orientation.signs 23 0x6073605263b8658386b086a063706052a8b0a8b7b3a7a0b5b0a5ba758073a8538753a6726572a372537032707250))).map Grid.toRows)
private def box30328_28_gram336_run0 : Option (Grid 12) := box30328_28_gram336_run0Rows.map Grid.ofRows
private theorem box30328_28_gram336_run0_eq : (box30328_28_gram335_left.bind (run row30328Orientation.signs 23 0x6073605263b8658386b086a063706052a8b0a8b7b3a7a0b5b0a5ba758073a8538753a6726572a372537032707250)) = box30328_28_gram336_run0 := by decide +kernel

private theorem box30328_28_gram336_run : box30328_28_gram335_left.bind (run row30328Orientation.signs 23 0x6073605263b8658386b086a063706052a8b0a8b7b3a7a0b5b0a5ba758073a8538753a6726572a372537032707250) = box30328_28_gram336_run0 :=
  box30328_28_gram336_run0_eq

def box30328_28_gram336 : Tree 12 := .close 23 0x6073605263b8658386b086a063706052a8b0a8b7b3a7a0b5b0a5ba758073a8538753a6726572a372537032707250
private theorem box30328_28_gram336_checked : box30328_28_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram335_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram336_run (by decide +kernel)

private def box30328_28_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram335_right.bind (run row30328Orientation.signs 32 0x706360526370762063b865878675876560738730652063b86587876560738653805263708730652063b882b660738653805263b882b68653825386a0823063b88073a853875386a032a06370a3b753b78073a8538753a3726052a8b032a0b370a8b753b780738753a6726572a372b3a0b2a072a053b765a7a0b5b0a5ba75a372b3a032a0))).map Grid.toRows)
private def box30328_28_gram337_run0 : Option (Grid 12) := box30328_28_gram337_run0Rows.map Grid.ofRows
private theorem box30328_28_gram337_run0_eq : (box30328_28_gram335_right.bind (run row30328Orientation.signs 32 0x706360526370762063b865878675876560738730652063b86587876560738653805263708730652063b882b660738653805263b882b68653825386a0823063b88073a853875386a032a06370a3b753b78073a8538753a3726052a8b032a0b370a8b753b780738753a6726572a372b3a0b2a072a053b765a7a0b5b0a5ba75a372b3a032a0)) = box30328_28_gram337_run0 := by decide +kernel

private def box30328_28_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram337_run0.bind (run row30328Orientation.signs 32 0x706360526370762063b865878675876560738730652063b86587876560738653805263708730652063b882b660738653805263b882b68653825386a0823063b88073a853))).map Grid.toRows)
private def box30328_28_gram337_run32 : Option (Grid 12) := box30328_28_gram337_run32Rows.map Grid.ofRows
private theorem box30328_28_gram337_run32_eq : (box30328_28_gram337_run0.bind (run row30328Orientation.signs 32 0x706360526370762063b865878675876560738730652063b86587876560738653805263708730652063b882b660738653805263b882b68653825386a0823063b88073a853)) = box30328_28_gram337_run32 := by decide +kernel

private def box30328_28_gram337_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram337_run32.bind (run row30328Orientation.signs 2 0x70636052))).map Grid.toRows)
private def box30328_28_gram337_run64 : Option (Grid 12) := box30328_28_gram337_run64Rows.map Grid.ofRows
private theorem box30328_28_gram337_run64_eq : (box30328_28_gram337_run32.bind (run row30328Orientation.signs 2 0x70636052)) = box30328_28_gram337_run64 := by decide +kernel

private theorem box30328_28_gram337_run : box30328_28_gram335_right.bind (run row30328Orientation.signs 66 0x706360526370762063b865878675876560738730652063b86587876560738653805263708730652063b882b660738653805263b882b68653825386a0823063b88073a853875386a032a06370a3b753b78073a8538753a3726052a8b032a0b370a8b753b780738753a6726572a372b3a0b2a072a053b765a7a0b5b0a5ba75a372b3a032a0) = box30328_28_gram337_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x706360526370762063b865878675876560738730652063b86587876560738653805263708730652063b882b660738653805263b882b68653825386a0823063b88073a853875386a032a06370a3b753b78073a8538753a3726052a8b032a0b370a8b753b780738753a6726572a372b3a0b2a072a053b765a7a0b5b0a5ba75a372b3a032a0 box30328_28_gram337_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x706360526370762063b865878675876560738730652063b86587876560738653805263708730652063b882b660738653805263b882b68653825386a0823063b88073a853 box30328_28_gram337_run32_eq (box30328_28_gram337_run64_eq))

def box30328_28_gram337 : Tree 12 := .close 66 0x706360526370762063b865878675876560738730652063b86587876560738653805263708730652063b882b660738653805263b882b68653825386a0823063b88073a853875386a032a06370a3b753b78073a8538753a3726052a8b032a0b370a8b753b780738753a6726572a372b3a0b2a072a053b765a7a0b5b0a5ba75a372b3a032a0
private theorem box30328_28_gram337_checked : box30328_28_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram335_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram337_run (by decide +kernel)

def box30328_28_gram335 : Tree 12 := .split 36 0xb073a372b3a032a0a37232a0a37232a0a37272a032a0a051a1b0a0b5b073b052b3a0b2a0a0b5b073b052a051a1b0b3a0b2a0a0b5b0a5a372b052a051a1b0b2a072a0537032707230 5 7 (-178982696418779) box30328_28_gram336 box30328_28_gram337
private theorem box30328_28_gram335_checked : box30328_28_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram327_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram335_run box30328_28_gram335_left_eq box30328_28_gram335_right_eq box30328_28_gram336_checked box30328_28_gram337_checked

def box30328_28_gram327 : Tree 12 := .split 59 0xa0b571a5b0a5b052a051a1b0b2a0b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5b052a0512150 0 7 (107688636678228) box30328_28_gram328 box30328_28_gram335
private theorem box30328_28_gram327_checked : box30328_28_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram315_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram327_run box30328_28_gram327_left_eq box30328_28_gram327_right_eq box30328_28_gram328_checked box30328_28_gram335_checked

def box30328_28_gram315 : Tree 12 := .split 2 0xa1b5ba75 0 5 (130234429369519) box30328_28_gram316 box30328_28_gram327
theorem box30328_28_gram315_checked : box30328_28_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram299_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram315_run box30328_28_gram315_left_eq box30328_28_gram315_right_eq box30328_28_gram316_checked box30328_28_gram327_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
