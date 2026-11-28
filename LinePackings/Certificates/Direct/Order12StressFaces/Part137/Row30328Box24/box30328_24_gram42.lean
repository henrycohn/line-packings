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
private def box30328_24_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram30_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_24_gram42_run0 : Option (Grid 12) := box30328_24_gram42_run0Rows.map Grid.ofRows
private theorem box30328_24_gram42_run0_eq : (box30328_24_gram30_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_24_gram42_run0 := by decide +kernel

private theorem box30328_24_gram42_run : box30328_24_gram30_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_24_gram42_run0 :=
  box30328_24_gram42_run0_eq

private def box30328_24_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram42_run0 0 0 5 7 (-187768606334403) false).map Grid.toRows)
private def box30328_24_gram42_left : Option (Grid 12) := box30328_24_gram42_leftRows.map Grid.ofRows
private theorem box30328_24_gram42_left_eq : splitChild? row30328Orientation.signs box30328_24_gram42_run0 0 0 5 7 (-187768606334403) false = box30328_24_gram42_left := by decide +kernel

private def box30328_24_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram42_run0 0 0 5 7 (-187768606334403) true).map Grid.toRows)
private def box30328_24_gram42_right : Option (Grid 12) := box30328_24_gram42_rightRows.map Grid.ofRows
private theorem box30328_24_gram42_right_eq : splitChild? row30328Orientation.signs box30328_24_gram42_run0 0 0 5 7 (-187768606334403) true = box30328_24_gram42_right := by decide +kernel

private def box30328_24_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram42_left.bind (run row30328Orientation.signs 7 0x71a56372327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram43_run0 : Option (Grid 12) := box30328_24_gram43_run0Rows.map Grid.ofRows
private theorem box30328_24_gram43_run0_eq : (box30328_24_gram42_left.bind (run row30328Orientation.signs 7 0x71a56372327072b5a1b5b2a5ba75)) = box30328_24_gram43_run0 := by decide +kernel

private theorem box30328_24_gram43_run : box30328_24_gram42_left.bind (run row30328Orientation.signs 7 0x71a56372327072b5a1b5b2a5ba75) = box30328_24_gram43_run0 :=
  box30328_24_gram43_run0_eq

private def box30328_24_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram43_run0 0 0 0 5 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram43_left : Option (Grid 12) := box30328_24_gram43_leftRows.map Grid.ofRows
private theorem box30328_24_gram43_left_eq : splitChild? row30328Orientation.signs box30328_24_gram43_run0 0 0 0 5 (106133392324145) false = box30328_24_gram43_left := by decide +kernel

private def box30328_24_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram43_run0 0 0 0 5 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram43_right : Option (Grid 12) := box30328_24_gram43_rightRows.map Grid.ofRows
private theorem box30328_24_gram43_right_eq : splitChild? row30328Orientation.signs box30328_24_gram43_run0 0 0 0 5 (106133392324145) true = box30328_24_gram43_right := by decide +kernel

private def box30328_24_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram43_left.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150))).map Grid.toRows)
private def box30328_24_gram44_run0 : Option (Grid 12) := box30328_24_gram44_run0Rows.map Grid.ofRows
private theorem box30328_24_gram44_run0_eq : (box30328_24_gram43_left.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150)) = box30328_24_gram44_run0 := by decide +kernel

private theorem box30328_24_gram44_run : box30328_24_gram43_left.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150) = box30328_24_gram44_run0 :=
  box30328_24_gram44_run0_eq

private def box30328_24_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram44_run0 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram44_left : Option (Grid 12) := box30328_24_gram44_leftRows.map Grid.ofRows
private theorem box30328_24_gram44_left_eq : splitChild? row30328Orientation.signs box30328_24_gram44_run0 0 0 0 7 (106133392324145) false = box30328_24_gram44_left := by decide +kernel

private def box30328_24_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram44_run0 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram44_right : Option (Grid 12) := box30328_24_gram44_rightRows.map Grid.ofRows
private theorem box30328_24_gram44_right_eq : splitChild? row30328Orientation.signs box30328_24_gram44_run0 0 0 0 7 (106133392324145) true = box30328_24_gram44_right := by decide +kernel

private def box30328_24_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram44_left.bind (run row30328Orientation.signs 32 0x65b0b250632053207120321053b731b7b073605265b0b370b073b052b3a063703120b210b073a372a0726072b052b271a051b3a03270a120721071a5b073b3a2a372a172a072327071207210))).map Grid.toRows)
private def box30328_24_gram45_run0 : Option (Grid 12) := box30328_24_gram45_run0Rows.map Grid.ofRows
private theorem box30328_24_gram45_run0_eq : (box30328_24_gram44_left.bind (run row30328Orientation.signs 32 0x65b0b250632053207120321053b731b7b073605265b0b370b073b052b3a063703120b210b073a372a0726072b052b271a051b3a03270a120721071a5b073b3a2a372a172a072327071207210)) = box30328_24_gram45_run0 := by decide +kernel

private def box30328_24_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram45_run0.bind (run row30328Orientation.signs 6 0x65b0b2506320532071203210))).map Grid.toRows)
private def box30328_24_gram45_run32 : Option (Grid 12) := box30328_24_gram45_run32Rows.map Grid.ofRows
private theorem box30328_24_gram45_run32_eq : (box30328_24_gram45_run0.bind (run row30328Orientation.signs 6 0x65b0b2506320532071203210)) = box30328_24_gram45_run32 := by decide +kernel

private theorem box30328_24_gram45_run : box30328_24_gram44_left.bind (run row30328Orientation.signs 38 0x65b0b250632053207120321053b731b7b073605265b0b370b073b052b3a063703120b210b073a372a0726072b052b271a051b3a03270a120721071a5b073b3a2a372a172a072327071207210) = box30328_24_gram45_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x65b0b250632053207120321053b731b7b073605265b0b370b073b052b3a063703120b210b073a372a0726072b052b271a051b3a03270a120721071a5b073b3a2a372a172a072327071207210 box30328_24_gram45_run0_eq (box30328_24_gram45_run32_eq)

private def box30328_24_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram45_run32 0 0 5 7 (-198087219154788) false).map Grid.toRows)
private def box30328_24_gram45_left : Option (Grid 12) := box30328_24_gram45_leftRows.map Grid.ofRows
private theorem box30328_24_gram45_left_eq : splitChild? row30328Orientation.signs box30328_24_gram45_run32 0 0 5 7 (-198087219154788) false = box30328_24_gram45_left := by decide +kernel

private def box30328_24_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram45_run32 0 0 5 7 (-198087219154788) true).map Grid.toRows)
private def box30328_24_gram45_right : Option (Grid 12) := box30328_24_gram45_rightRows.map Grid.ofRows
private theorem box30328_24_gram45_right_eq : splitChild? row30328Orientation.signs box30328_24_gram45_run32 0 0 5 7 (-198087219154788) true = box30328_24_gram45_right := by decide +kernel

private def box30328_24_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram45_left.bind (run row30328Orientation.signs 32 0xa432427174614361423174806120321064a963b887657483607372638653a2538053a48253824382a3726372617260728052a832a632763285326532a432427142314031713063b843b8827665837483a8538653a2538253a37263728732653253203120321063b882b686536370315053203120321063b831b786536572865053207120321053b731b7a8b572b571a5807387536572))).map Grid.toRows)
private def box30328_24_gram46_run0 : Option (Grid 12) := box30328_24_gram46_run0Rows.map Grid.ofRows
private theorem box30328_24_gram46_run0_eq : (box30328_24_gram45_left.bind (run row30328Orientation.signs 32 0xa432427174614361423174806120321064a963b887657483607372638653a2538053a48253824382a3726372617260728052a832a632763285326532a432427142314031713063b843b8827665837483a8538653a2538253a37263728732653253203120321063b882b686536370315053203120321063b831b786536572865053207120321053b731b7a8b572b571a5807387536572)) = box30328_24_gram46_run0 := by decide +kernel

private def box30328_24_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram46_run0.bind (run row30328Orientation.signs 32 0xa432427174614361423174806120321064a963b887657483607372638653a2538053a48253824382a3726372617260728052a832a632763285326532a432427142314031713063b843b8827665837483a8538653a253))).map Grid.toRows)
private def box30328_24_gram46_run32 : Option (Grid 12) := box30328_24_gram46_run32Rows.map Grid.ofRows
private theorem box30328_24_gram46_run32_eq : (box30328_24_gram46_run0.bind (run row30328Orientation.signs 32 0xa432427174614361423174806120321064a963b887657483607372638653a2538053a48253824382a3726372617260728052a832a632763285326532a432427142314031713063b843b8827665837483a8538653a253)) = box30328_24_gram46_run32 := by decide +kernel

private def box30328_24_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram46_run32.bind (run row30328Orientation.signs 11 0xa432427174614361423174806120321064a963b88765))).map Grid.toRows)
private def box30328_24_gram46_run64 : Option (Grid 12) := box30328_24_gram46_run64Rows.map Grid.ofRows
private theorem box30328_24_gram46_run64_eq : (box30328_24_gram46_run32.bind (run row30328Orientation.signs 11 0xa432427174614361423174806120321064a963b88765)) = box30328_24_gram46_run64 := by decide +kernel

private theorem box30328_24_gram46_run : box30328_24_gram45_left.bind (run row30328Orientation.signs 75 0xa432427174614361423174806120321064a963b887657483607372638653a2538053a48253824382a3726372617260728052a832a632763285326532a432427142314031713063b843b8827665837483a8538653a2538253a37263728732653253203120321063b882b686536370315053203120321063b831b786536572865053207120321053b731b7a8b572b571a5807387536572) = box30328_24_gram46_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0xa432427174614361423174806120321064a963b887657483607372638653a2538053a48253824382a3726372617260728052a832a632763285326532a432427142314031713063b843b8827665837483a8538653a2538253a37263728732653253203120321063b882b686536370315053203120321063b831b786536572865053207120321053b731b7a8b572b571a5807387536572 box30328_24_gram46_run0_eq (run_from_eq row30328Orientation.signs 32 11 0xa432427174614361423174806120321064a963b887657483607372638653a2538053a48253824382a3726372617260728052a832a632763285326532a432427142314031713063b843b8827665837483a8538653a253 box30328_24_gram46_run32_eq (box30328_24_gram46_run64_eq))

def box30328_24_gram46 : Tree 12 := .close 75 0xa432427174614361423174806120321064a963b887657483607372638653a2538053a48253824382a3726372617260728052a832a632763285326532a432427142314031713063b843b8827665837483a8538653a2538253a37263728732653253203120321063b882b686536370315053203120321063b831b786536572865053207120321053b731b7a8b572b571a5807387536572
private theorem box30328_24_gram46_checked : box30328_24_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram45_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram46_run (by decide +kernel)

private def box30328_24_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram45_right.bind (run row30328Orientation.signs 32 0x85608650852082768073867287628052605287326532721063b882b6658386538253637265b08650823071305320321060723150721053b731b772b571a56572))).map Grid.toRows)
private def box30328_24_gram47_run0 : Option (Grid 12) := box30328_24_gram47_run0Rows.map Grid.ofRows
private theorem box30328_24_gram47_run0_eq : (box30328_24_gram45_right.bind (run row30328Orientation.signs 32 0x85608650852082768073867287628052605287326532721063b882b6658386538253637265b08650823071305320321060723150721053b731b772b571a56572)) = box30328_24_gram47_run0 := by decide +kernel

private theorem box30328_24_gram47_run : box30328_24_gram45_right.bind (run row30328Orientation.signs 32 0x85608650852082768073867287628052605287326532721063b882b6658386538253637265b08650823071305320321060723150721053b731b772b571a56572) = box30328_24_gram47_run0 :=
  box30328_24_gram47_run0_eq

def box30328_24_gram47 : Tree 12 := .close 32 0x85608650852082768073867287628052605287326532721063b882b6658386538253637265b08650823071305320321060723150721053b731b772b571a56572
private theorem box30328_24_gram47_checked : box30328_24_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram45_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram47_run (by decide +kernel)

def box30328_24_gram45 : Tree 12 := .split 38 0x65b0b250632053207120321053b731b7b073605265b0b370b073b052b3a063703120b210b073a372a0726072b052b271a051b3a03270a120721071a5b073b3a2a372a172a072327071207210 5 7 (-198087219154788) box30328_24_gram46 box30328_24_gram47
private theorem box30328_24_gram45_checked : box30328_24_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram44_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram45_run box30328_24_gram45_left_eq box30328_24_gram45_right_eq box30328_24_gram46_checked box30328_24_gram47_checked

private def box30328_24_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram44_right.bind (run row30328Orientation.signs 32 0x8073805285328276876565838653873263707260762065203210827631a5607386538253a37287325320321063b8827631a586536572a3726072873265b08730321063b882b680b672b5865363708650b250632053203120321053b731b7b0736072605265b0b37072b571a5b073b052b3a0a12071203120b210b0738073b3a2a372a0726072327072507230))).map Grid.toRows)
private def box30328_24_gram48_run0 : Option (Grid 12) := box30328_24_gram48_run0Rows.map Grid.ofRows
private theorem box30328_24_gram48_run0_eq : (box30328_24_gram44_right.bind (run row30328Orientation.signs 32 0x8073805285328276876565838653873263707260762065203210827631a5607386538253a37287325320321063b8827631a586536572a3726072873265b08730321063b882b680b672b5865363708650b250632053203120321053b731b7b0736072605265b0b37072b571a5b073b052b3a0a12071203120b210b0738073b3a2a372a0726072327072507230)) = box30328_24_gram48_run0 := by decide +kernel

private def box30328_24_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram48_run0.bind (run row30328Orientation.signs 32 0x8073805285328276876565838653873263707260762065203210827631a5607386538253a37287325320321063b8827631a586536572a3726072873265b08730321063b882b680b672b58653))).map Grid.toRows)
private def box30328_24_gram48_run32 : Option (Grid 12) := box30328_24_gram48_run32Rows.map Grid.ofRows
private theorem box30328_24_gram48_run32_eq : (box30328_24_gram48_run0.bind (run row30328Orientation.signs 32 0x8073805285328276876565838653873263707260762065203210827631a5607386538253a37287325320321063b8827631a586536572a3726072873265b08730321063b882b680b672b58653)) = box30328_24_gram48_run32 := by decide +kernel

private def box30328_24_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram48_run32.bind (run row30328Orientation.signs 6 0x807380528532827687656583))).map Grid.toRows)
private def box30328_24_gram48_run64 : Option (Grid 12) := box30328_24_gram48_run64Rows.map Grid.ofRows
private theorem box30328_24_gram48_run64_eq : (box30328_24_gram48_run32.bind (run row30328Orientation.signs 6 0x807380528532827687656583)) = box30328_24_gram48_run64 := by decide +kernel

private theorem box30328_24_gram48_run : box30328_24_gram44_right.bind (run row30328Orientation.signs 70 0x8073805285328276876565838653873263707260762065203210827631a5607386538253a37287325320321063b8827631a586536572a3726072873265b08730321063b882b680b672b5865363708650b250632053203120321053b731b7b0736072605265b0b37072b571a5b073b052b3a0a12071203120b210b0738073b3a2a372a0726072327072507230) = box30328_24_gram48_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x8073805285328276876565838653873263707260762065203210827631a5607386538253a37287325320321063b8827631a586536572a3726072873265b08730321063b882b680b672b5865363708650b250632053203120321053b731b7b0736072605265b0b37072b571a5b073b052b3a0a12071203120b210b0738073b3a2a372a0726072327072507230 box30328_24_gram48_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x8073805285328276876565838653873263707260762065203210827631a5607386538253a37287325320321063b8827631a586536572a3726072873265b08730321063b882b680b672b58653 box30328_24_gram48_run32_eq (box30328_24_gram48_run64_eq))

def box30328_24_gram48 : Tree 12 := .close 70 0x8073805285328276876565838653873263707260762065203210827631a5607386538253a37287325320321063b8827631a586536572a3726072873265b08730321063b882b680b672b5865363708650b250632053203120321053b731b7b0736072605265b0b37072b571a5b073b052b3a0a12071203120b210b0738073b3a2a372a0726072327072507230
private theorem box30328_24_gram48_checked : box30328_24_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram44_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram48_run (by decide +kernel)

def box30328_24_gram44 : Tree 12 := .split 5 0x7120b0524251a0512150 0 7 (106133392324145) box30328_24_gram45 box30328_24_gram48
private theorem box30328_24_gram44_checked : box30328_24_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram43_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram44_run box30328_24_gram44_left_eq box30328_24_gram44_right_eq box30328_24_gram45_checked box30328_24_gram48_checked

private def box30328_24_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram43_right.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_24_gram49_run0 : Option (Grid 12) := box30328_24_gram49_run0Rows.map Grid.ofRows
private theorem box30328_24_gram49_run0_eq : (box30328_24_gram43_right.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_24_gram49_run0 := by decide +kernel

private theorem box30328_24_gram49_run : box30328_24_gram43_right.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_24_gram49_run0 :=
  box30328_24_gram49_run0_eq

private def box30328_24_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram49_run0 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram49_left : Option (Grid 12) := box30328_24_gram49_leftRows.map Grid.ofRows
private theorem box30328_24_gram49_left_eq : splitChild? row30328Orientation.signs box30328_24_gram49_run0 0 0 0 7 (106133392324145) false = box30328_24_gram49_left := by decide +kernel

private def box30328_24_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram49_run0 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram49_right : Option (Grid 12) := box30328_24_gram49_rightRows.map Grid.ofRows
private theorem box30328_24_gram49_right_eq : splitChild? row30328Orientation.signs box30328_24_gram49_run0 0 0 0 7 (106133392324145) true = box30328_24_gram49_right := by decide +kernel

private def box30328_24_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram49_left.bind (run row30328Orientation.signs 22 0xb370b25043b8b073b370b073b3a0a370a072b052b210b073a051b3a072a0a370a1203120b3a7a372a0727120))).map Grid.toRows)
private def box30328_24_gram50_run0 : Option (Grid 12) := box30328_24_gram50_run0Rows.map Grid.ofRows
private theorem box30328_24_gram50_run0_eq : (box30328_24_gram49_left.bind (run row30328Orientation.signs 22 0xb370b25043b8b073b370b073b3a0a370a072b052b210b073a051b3a072a0a370a1203120b3a7a372a0727120)) = box30328_24_gram50_run0 := by decide +kernel

private theorem box30328_24_gram50_run : box30328_24_gram49_left.bind (run row30328Orientation.signs 22 0xb370b25043b8b073b370b073b3a0a370a072b052b210b073a051b3a072a0a370a1203120b3a7a372a0727120) = box30328_24_gram50_run0 :=
  box30328_24_gram50_run0_eq

private def box30328_24_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram50_run0 0 0 5 7 (-198087219154788) false).map Grid.toRows)
private def box30328_24_gram50_left : Option (Grid 12) := box30328_24_gram50_leftRows.map Grid.ofRows
private theorem box30328_24_gram50_left_eq : splitChild? row30328Orientation.signs box30328_24_gram50_run0 0 0 5 7 (-198087219154788) false = box30328_24_gram50_left := by decide +kernel

private def box30328_24_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram50_run0 0 0 5 7 (-198087219154788) true).map Grid.toRows)
private def box30328_24_gram50_right : Option (Grid 12) := box30328_24_gram50_rightRows.map Grid.ofRows
private theorem box30328_24_gram50_right_eq : splitChild? row30328Orientation.signs box30328_24_gram50_run0 0 0 5 7 (-198087219154788) true = box30328_24_gram50_right := by decide +kernel

private def box30328_24_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram50_left.bind (run row30328Orientation.signs 32 0x63b882b631768765607386538253652063b882b6607386536370652063b860738653652063b8607386536370652063b8607386536370652063b860738653637065206073637063b86073865363b8865361726370865063b871a565b0a15086ba8073a85387536572a372a072607274b1321053b731b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_24_gram51_run0 : Option (Grid 12) := box30328_24_gram51_run0Rows.map Grid.ofRows
private theorem box30328_24_gram51_run0_eq : (box30328_24_gram50_left.bind (run row30328Orientation.signs 32 0x63b882b631768765607386538253652063b882b6607386536370652063b860738653652063b8607386536370652063b8607386536370652063b860738653637065206073637063b86073865363b8865361726370865063b871a565b0a15086ba8073a85387536572a372a072607274b1321053b731b7a8b572b571a5ba75)) = box30328_24_gram51_run0 := by decide +kernel

private def box30328_24_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram51_run0.bind (run row30328Orientation.signs 31 0x63b882b631768765607386538253652063b882b6607386536370652063b860738653652063b8607386536370652063b8607386536370652063b860738653))).map Grid.toRows)
private def box30328_24_gram51_run32 : Option (Grid 12) := box30328_24_gram51_run32Rows.map Grid.ofRows
private theorem box30328_24_gram51_run32_eq : (box30328_24_gram51_run0.bind (run row30328Orientation.signs 31 0x63b882b631768765607386538253652063b882b6607386536370652063b860738653652063b8607386536370652063b8607386536370652063b860738653)) = box30328_24_gram51_run32 := by decide +kernel

private theorem box30328_24_gram51_run : box30328_24_gram50_left.bind (run row30328Orientation.signs 63 0x63b882b631768765607386538253652063b882b6607386536370652063b860738653652063b8607386536370652063b8607386536370652063b860738653637065206073637063b86073865363b8865361726370865063b871a565b0a15086ba8073a85387536572a372a072607274b1321053b731b7a8b572b571a5ba75) = box30328_24_gram51_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x63b882b631768765607386538253652063b882b6607386536370652063b860738653652063b8607386536370652063b8607386536370652063b860738653637065206073637063b86073865363b8865361726370865063b871a565b0a15086ba8073a85387536572a372a072607274b1321053b731b7a8b572b571a5ba75 box30328_24_gram51_run0_eq (box30328_24_gram51_run32_eq)

private def box30328_24_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram51_run32 0 0 0 5 (111815194526980) false).map Grid.toRows)
private def box30328_24_gram51_left : Option (Grid 12) := box30328_24_gram51_leftRows.map Grid.ofRows
private theorem box30328_24_gram51_left_eq : splitChild? row30328Orientation.signs box30328_24_gram51_run32 0 0 0 5 (111815194526980) false = box30328_24_gram51_left := by decide +kernel

private def box30328_24_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram51_run32 0 0 0 5 (111815194526980) true).map Grid.toRows)
private def box30328_24_gram51_right : Option (Grid 12) := box30328_24_gram51_rightRows.map Grid.ofRows
private theorem box30328_24_gram51_right_eq : splitChild? row30328Orientation.signs box30328_24_gram51_run32 0 0 0 5 (111815194526980) true = box30328_24_gram51_right := by decide +kernel

private def box30328_24_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram51_left.bind (run row30328Orientation.signs 32 0x42a34283a25343a253824382a3724271423174808276748372638653a25382534382a3726372805287327632423140318250713053203120321063b882b686538053805242513170315021506520))).map Grid.toRows)
private def box30328_24_gram52_run0 : Option (Grid 12) := box30328_24_gram52_run0Rows.map Grid.ofRows
private theorem box30328_24_gram52_run0_eq : (box30328_24_gram51_left.bind (run row30328Orientation.signs 32 0x42a34283a25343a253824382a3724271423174808276748372638653a25382534382a3726372805287327632423140318250713053203120321063b882b686538053805242513170315021506520)) = box30328_24_gram52_run0 := by decide +kernel

private def box30328_24_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram52_run0.bind (run row30328Orientation.signs 7 0x42a34283a25343a253824382a372))).map Grid.toRows)
private def box30328_24_gram52_run32 : Option (Grid 12) := box30328_24_gram52_run32Rows.map Grid.ofRows
private theorem box30328_24_gram52_run32_eq : (box30328_24_gram52_run0.bind (run row30328Orientation.signs 7 0x42a34283a25343a253824382a372)) = box30328_24_gram52_run32 := by decide +kernel

private theorem box30328_24_gram52_run : box30328_24_gram51_left.bind (run row30328Orientation.signs 39 0x42a34283a25343a253824382a3724271423174808276748372638653a25382534382a3726372805287327632423140318250713053203120321063b882b686538053805242513170315021506520) = box30328_24_gram52_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x42a34283a25343a253824382a3724271423174808276748372638653a25382534382a3726372805287327632423140318250713053203120321063b882b686538053805242513170315021506520 box30328_24_gram52_run0_eq (box30328_24_gram52_run32_eq)

def box30328_24_gram52 : Tree 12 := .close 39 0x42a34283a25343a253824382a3724271423174808276748372638653a25382534382a3726372805287327632423140318250713053203120321063b882b686538053805242513170315021506520
private theorem box30328_24_gram52_checked : box30328_24_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram51_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram52_run (by decide +kernel)

private def box30328_24_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram51_right.bind (run row30328Orientation.signs 32 0x43a2a3724362427174614361643164a963b842a37263a6538653a253a48253824382a37263726172a83276328532a43242717480a8508250873071306520321063b86587827672b587657483807360738653a372607280524231403163703170b2508250873065203120321063b882b6317672b571a587658073607386536172b05280524251a0516370b250a150715021506520))).map Grid.toRows)
private def box30328_24_gram53_run0 : Option (Grid 12) := box30328_24_gram53_run0Rows.map Grid.ofRows
private theorem box30328_24_gram53_run0_eq : (box30328_24_gram51_right.bind (run row30328Orientation.signs 32 0x43a2a3724362427174614361643164a963b842a37263a6538653a253a48253824382a37263726172a83276328532a43242717480a8508250873071306520321063b86587827672b587657483807360738653a372607280524231403163703170b2508250873065203120321063b882b6317672b571a587658073607386536172b05280524251a0516370b250a150715021506520)) = box30328_24_gram53_run0 := by decide +kernel

private def box30328_24_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram53_run0.bind (run row30328Orientation.signs 32 0x43a2a3724362427174614361643164a963b842a37263a6538653a253a48253824382a37263726172a83276328532a43242717480a8508250873071306520321063b86587827672b587657483807360738653a372))).map Grid.toRows)
private def box30328_24_gram53_run32 : Option (Grid 12) := box30328_24_gram53_run32Rows.map Grid.ofRows
private theorem box30328_24_gram53_run32_eq : (box30328_24_gram53_run0.bind (run row30328Orientation.signs 32 0x43a2a3724362427174614361643164a963b842a37263a6538653a253a48253824382a37263726172a83276328532a43242717480a8508250873071306520321063b86587827672b587657483807360738653a372)) = box30328_24_gram53_run32 := by decide +kernel

private def box30328_24_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram53_run32.bind (run row30328Orientation.signs 10 0x43a2a3724362427174614361643164a963b842a3))).map Grid.toRows)
private def box30328_24_gram53_run64 : Option (Grid 12) := box30328_24_gram53_run64Rows.map Grid.ofRows
private theorem box30328_24_gram53_run64_eq : (box30328_24_gram53_run32.bind (run row30328Orientation.signs 10 0x43a2a3724362427174614361643164a963b842a3)) = box30328_24_gram53_run64 := by decide +kernel

private theorem box30328_24_gram53_run : box30328_24_gram51_right.bind (run row30328Orientation.signs 74 0x43a2a3724362427174614361643164a963b842a37263a6538653a253a48253824382a37263726172a83276328532a43242717480a8508250873071306520321063b86587827672b587657483807360738653a372607280524231403163703170b2508250873065203120321063b882b6317672b571a587658073607386536172b05280524251a0516370b250a150715021506520) = box30328_24_gram53_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x43a2a3724362427174614361643164a963b842a37263a6538653a253a48253824382a37263726172a83276328532a43242717480a8508250873071306520321063b86587827672b587657483807360738653a372607280524231403163703170b2508250873065203120321063b882b6317672b571a587658073607386536172b05280524251a0516370b250a150715021506520 box30328_24_gram53_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x43a2a3724362427174614361643164a963b842a37263a6538653a253a48253824382a37263726172a83276328532a43242717480a8508250873071306520321063b86587827672b587657483807360738653a372 box30328_24_gram53_run32_eq (box30328_24_gram53_run64_eq))

def box30328_24_gram53 : Tree 12 := .close 74 0x43a2a3724362427174614361643164a963b842a37263a6538653a253a48253824382a37263726172a83276328532a43242717480a8508250873071306520321063b86587827672b587657483807360738653a372607280524231403163703170b2508250873065203120321063b882b6317672b571a587658073607386536172b05280524251a0516370b250a150715021506520
private theorem box30328_24_gram53_checked : box30328_24_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram51_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram53_run (by decide +kernel)

def box30328_24_gram51 : Tree 12 := .split 63 0x63b882b631768765607386538253652063b882b6607386536370652063b860738653652063b8607386536370652063b8607386536370652063b860738653637065206073637063b86073865363b8865361726370865063b871a565b0a15086ba8073a85387536572a372a072607274b1321053b731b7a8b572b571a5ba75 0 5 (111815194526980) box30328_24_gram52 box30328_24_gram53
private theorem box30328_24_gram51_checked : box30328_24_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram50_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram51_run box30328_24_gram51_left_eq box30328_24_gram51_right_eq box30328_24_gram52_checked box30328_24_gram53_checked

private def box30328_24_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram50_right.bind (run row30328Orientation.signs 32 0x8073876280527632852063b87286827686538732653263b882b6658380738672876287b0867087a3a85382538053a37263728230532032108073875360723170721053b731b7a8b572b571a5))).map Grid.toRows)
private def box30328_24_gram54_run0 : Option (Grid 12) := box30328_24_gram54_run0Rows.map Grid.ofRows
private theorem box30328_24_gram54_run0_eq : (box30328_24_gram50_right.bind (run row30328Orientation.signs 32 0x8073876280527632852063b87286827686538732653263b882b6658380738672876287b0867087a3a85382538053a37263728230532032108073875360723170721053b731b7a8b572b571a5)) = box30328_24_gram54_run0 := by decide +kernel

private def box30328_24_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram54_run0.bind (run row30328Orientation.signs 6 0x8073876280527632852063b8))).map Grid.toRows)
private def box30328_24_gram54_run32 : Option (Grid 12) := box30328_24_gram54_run32Rows.map Grid.ofRows
private theorem box30328_24_gram54_run32_eq : (box30328_24_gram54_run0.bind (run row30328Orientation.signs 6 0x8073876280527632852063b8)) = box30328_24_gram54_run32 := by decide +kernel

private theorem box30328_24_gram54_run : box30328_24_gram50_right.bind (run row30328Orientation.signs 38 0x8073876280527632852063b87286827686538732653263b882b6658380738672876287b0867087a3a85382538053a37263728230532032108073875360723170721053b731b7a8b572b571a5) = box30328_24_gram54_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x8073876280527632852063b87286827686538732653263b882b6658380738672876287b0867087a3a85382538053a37263728230532032108073875360723170721053b731b7a8b572b571a5 box30328_24_gram54_run0_eq (box30328_24_gram54_run32_eq)

def box30328_24_gram54 : Tree 12 := .close 38 0x8073876280527632852063b87286827686538732653263b882b6658380738672876287b0867087a3a85382538053a37263728230532032108073875360723170721053b731b7a8b572b571a5
private theorem box30328_24_gram54_checked : box30328_24_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram50_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram54_run (by decide +kernel)

def box30328_24_gram50 : Tree 12 := .split 22 0xb370b25043b8b073b370b073b3a0a370a072b052b210b073a051b3a072a0a370a1203120b3a7a372a0727120 5 7 (-198087219154788) box30328_24_gram51 box30328_24_gram54
private theorem box30328_24_gram50_checked : box30328_24_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram49_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram50_run box30328_24_gram50_left_eq box30328_24_gram50_right_eq box30328_24_gram51_checked box30328_24_gram54_checked

private def box30328_24_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram49_right.bind (run row30328Orientation.signs 32 0x80738052827687658653825387327620652082b6827660738653873232a06370652063b882b660738653a372873063b880b6865365b032a06370865063b8a372a072607260523270865053b772b565b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a372a0726072327072507230))).map Grid.toRows)
private def box30328_24_gram55_run0 : Option (Grid 12) := box30328_24_gram55_run0Rows.map Grid.ofRows
private theorem box30328_24_gram55_run0_eq : (box30328_24_gram49_right.bind (run row30328Orientation.signs 32 0x80738052827687658653825387327620652082b6827660738653873232a06370652063b882b660738653a372873063b880b6865365b032a06370865063b8a372a072607260523270865053b772b565b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a372a0726072327072507230)) = box30328_24_gram55_run0 := by decide +kernel

private def box30328_24_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram55_run0.bind (run row30328Orientation.signs 26 0x80738052827687658653825387327620652082b6827660738653873232a06370652063b882b660738653a372873063b880b68653))).map Grid.toRows)
private def box30328_24_gram55_run32 : Option (Grid 12) := box30328_24_gram55_run32Rows.map Grid.ofRows
private theorem box30328_24_gram55_run32_eq : (box30328_24_gram55_run0.bind (run row30328Orientation.signs 26 0x80738052827687658653825387327620652082b6827660738653873232a06370652063b882b660738653a372873063b880b68653)) = box30328_24_gram55_run32 := by decide +kernel

private theorem box30328_24_gram55_run : box30328_24_gram49_right.bind (run row30328Orientation.signs 58 0x80738052827687658653825387327620652082b6827660738653873232a06370652063b882b660738653a372873063b880b6865365b032a06370865063b8a372a072607260523270865053b772b565b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a372a0726072327072507230) = box30328_24_gram55_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x80738052827687658653825387327620652082b6827660738653873232a06370652063b882b660738653a372873063b880b6865365b032a06370865063b8a372a072607260523270865053b772b565b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a372a0726072327072507230 box30328_24_gram55_run0_eq (box30328_24_gram55_run32_eq)

def box30328_24_gram55 : Tree 12 := .close 58 0x80738052827687658653825387327620652082b6827660738653873232a06370652063b882b660738653a372873063b880b6865365b032a06370865063b8a372a072607260523270865053b772b565b0b370b250b073b052a051b3a0a120b210b0738073b3a26572a372a0726072327072507230
private theorem box30328_24_gram55_checked : box30328_24_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram55_run (by decide +kernel)

def box30328_24_gram49 : Tree 12 := .split 3 0xb052a0512150 0 7 (106133392324145) box30328_24_gram50 box30328_24_gram55
private theorem box30328_24_gram49_checked : box30328_24_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram43_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram49_run box30328_24_gram49_left_eq box30328_24_gram49_right_eq box30328_24_gram50_checked box30328_24_gram55_checked

def box30328_24_gram43 : Tree 12 := .split 7 0x71a56372327072b5a1b5b2a5ba75 0 5 (106133392324145) box30328_24_gram44 box30328_24_gram49
private theorem box30328_24_gram43_checked : box30328_24_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram42_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram43_run box30328_24_gram43_left_eq box30328_24_gram43_right_eq box30328_24_gram44_checked box30328_24_gram49_checked

private def box30328_24_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram42_right.bind (run row30328Orientation.signs 7 0x71a53270a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram56_run0 : Option (Grid 12) := box30328_24_gram56_run0Rows.map Grid.ofRows
private theorem box30328_24_gram56_run0_eq : (box30328_24_gram42_right.bind (run row30328Orientation.signs 7 0x71a53270a8b572b5a1b5b2a5ba75)) = box30328_24_gram56_run0 := by decide +kernel

private theorem box30328_24_gram56_run : box30328_24_gram42_right.bind (run row30328Orientation.signs 7 0x71a53270a8b572b5a1b5b2a5ba75) = box30328_24_gram56_run0 :=
  box30328_24_gram56_run0_eq

private def box30328_24_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram56_run0 0 0 0 5 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram56_left : Option (Grid 12) := box30328_24_gram56_leftRows.map Grid.ofRows
private theorem box30328_24_gram56_left_eq : splitChild? row30328Orientation.signs box30328_24_gram56_run0 0 0 0 5 (106133392324145) false = box30328_24_gram56_left := by decide +kernel

private def box30328_24_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram56_run0 0 0 0 5 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram56_right : Option (Grid 12) := box30328_24_gram56_rightRows.map Grid.ofRows
private theorem box30328_24_gram56_right_eq : splitChild? row30328Orientation.signs box30328_24_gram56_run0 0 0 0 5 (106133392324145) true = box30328_24_gram56_right := by decide +kernel

private def box30328_24_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram56_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_24_gram57_run0 : Option (Grid 12) := box30328_24_gram57_run0Rows.map Grid.ofRows
private theorem box30328_24_gram57_run0_eq : (box30328_24_gram56_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_24_gram57_run0 := by decide +kernel

private theorem box30328_24_gram57_run : box30328_24_gram56_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_24_gram57_run0 :=
  box30328_24_gram57_run0_eq

private def box30328_24_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram57_run0 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram57_left : Option (Grid 12) := box30328_24_gram57_leftRows.map Grid.ofRows
private theorem box30328_24_gram57_left_eq : splitChild? row30328Orientation.signs box30328_24_gram57_run0 0 0 0 7 (106133392324145) false = box30328_24_gram57_left := by decide +kernel

private def box30328_24_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram57_run0 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram57_right : Option (Grid 12) := box30328_24_gram57_rightRows.map Grid.ofRows
private theorem box30328_24_gram57_right_eq : splitChild? row30328Orientation.signs box30328_24_gram57_run0 0 0 0 7 (106133392324145) true = box30328_24_gram57_right := by decide +kernel

private def box30328_24_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram57_left.bind (run row30328Orientation.signs 16 0x5071715071303120317031b7b3a071a5b073b3a2a372a172a072327071207210))).map Grid.toRows)
private def box30328_24_gram58_run0 : Option (Grid 12) := box30328_24_gram58_run0Rows.map Grid.ofRows
private theorem box30328_24_gram58_run0_eq : (box30328_24_gram57_left.bind (run row30328Orientation.signs 16 0x5071715071303120317031b7b3a071a5b073b3a2a372a172a072327071207210)) = box30328_24_gram58_run0 := by decide +kernel

private theorem box30328_24_gram58_run : box30328_24_gram57_left.bind (run row30328Orientation.signs 16 0x5071715071303120317031b7b3a071a5b073b3a2a372a172a072327071207210) = box30328_24_gram58_run0 :=
  box30328_24_gram58_run0_eq

def box30328_24_gram58 : Tree 12 := .close 16 0x5071715071303120317031b7b3a071a5b073b3a2a372a172a072327071207210
private theorem box30328_24_gram58_checked : box30328_24_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram57_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram58_run (by decide +kernel)

private def box30328_24_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram57_right.bind (run row30328Orientation.signs 32 0x6532321063b86583637286b053708650315053207210321053b7b073805365b0b37031505320b310321053b731b7b073b052b3a071203120b21071a5b073a372a0726072a051b3a072a0a120b0738073b3a2a372a072327072307210))).map Grid.toRows)
private def box30328_24_gram59_run0 : Option (Grid 12) := box30328_24_gram59_run0Rows.map Grid.ofRows
private theorem box30328_24_gram59_run0_eq : (box30328_24_gram57_right.bind (run row30328Orientation.signs 32 0x6532321063b86583637286b053708650315053207210321053b7b073805365b0b37031505320b310321053b731b7b073b052b3a071203120b21071a5b073a372a0726072a051b3a072a0a120b0738073b3a2a372a072327072307210)) = box30328_24_gram59_run0 := by decide +kernel

private def box30328_24_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram59_run0.bind (run row30328Orientation.signs 14 0x6532321063b86583637286b053708650315053207210321053b7b073))).map Grid.toRows)
private def box30328_24_gram59_run32 : Option (Grid 12) := box30328_24_gram59_run32Rows.map Grid.ofRows
private theorem box30328_24_gram59_run32_eq : (box30328_24_gram59_run0.bind (run row30328Orientation.signs 14 0x6532321063b86583637286b053708650315053207210321053b7b073)) = box30328_24_gram59_run32 := by decide +kernel

private theorem box30328_24_gram59_run : box30328_24_gram57_right.bind (run row30328Orientation.signs 46 0x6532321063b86583637286b053708650315053207210321053b7b073805365b0b37031505320b310321053b731b7b073b052b3a071203120b21071a5b073a372a0726072a051b3a072a0a120b0738073b3a2a372a072327072307210) = box30328_24_gram59_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x6532321063b86583637286b053708650315053207210321053b7b073805365b0b37031505320b310321053b731b7b073b052b3a071203120b21071a5b073a372a0726072a051b3a072a0a120b0738073b3a2a372a072327072307210 box30328_24_gram59_run0_eq (box30328_24_gram59_run32_eq)

def box30328_24_gram59 : Tree 12 := .close 46 0x6532321063b86583637286b053708650315053207210321053b7b073805365b0b37031505320b310321053b731b7b073b052b3a071203120b21071a5b073a372a0726072a051b3a072a0a120b0738073b3a2a372a072327072307210
private theorem box30328_24_gram59_checked : box30328_24_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram57_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram59_run (by decide +kernel)

def box30328_24_gram57 : Tree 12 := .split 3 0xb052a0512150 0 7 (106133392324145) box30328_24_gram58 box30328_24_gram59
private theorem box30328_24_gram57_checked : box30328_24_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram56_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram57_run box30328_24_gram57_left_eq box30328_24_gram57_right_eq box30328_24_gram58_checked box30328_24_gram59_checked

private def box30328_24_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram56_right.bind (run row30328Orientation.signs 3 0x3120a0512150))).map Grid.toRows)
private def box30328_24_gram60_run0 : Option (Grid 12) := box30328_24_gram60_run0Rows.map Grid.ofRows
private theorem box30328_24_gram60_run0_eq : (box30328_24_gram56_right.bind (run row30328Orientation.signs 3 0x3120a0512150)) = box30328_24_gram60_run0 := by decide +kernel

private theorem box30328_24_gram60_run : box30328_24_gram56_right.bind (run row30328Orientation.signs 3 0x3120a0512150) = box30328_24_gram60_run0 :=
  box30328_24_gram60_run0_eq

private def box30328_24_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram60_run0 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram60_left : Option (Grid 12) := box30328_24_gram60_leftRows.map Grid.ofRows
private theorem box30328_24_gram60_left_eq : splitChild? row30328Orientation.signs box30328_24_gram60_run0 0 0 0 7 (106133392324145) false = box30328_24_gram60_left := by decide +kernel

private def box30328_24_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram60_run0 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram60_right : Option (Grid 12) := box30328_24_gram60_rightRows.map Grid.ofRows
private theorem box30328_24_gram60_right_eq : splitChild? row30328Orientation.signs box30328_24_gram60_run0 0 0 0 7 (106133392324145) true = box30328_24_gram60_right := by decide +kernel

private def box30328_24_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram60_left.bind (run row30328Orientation.signs 32 0x865363825382856286526352653263b88276658387538653873263b887a38673a85387538253a372637265b082305320321053b76072b3703170b31072b53172b052b271b0713270721072b571a5b073b3a2a372a172b271327071207210))).map Grid.toRows)
private def box30328_24_gram61_run0 : Option (Grid 12) := box30328_24_gram61_run0Rows.map Grid.ofRows
private theorem box30328_24_gram61_run0_eq : (box30328_24_gram60_left.bind (run row30328Orientation.signs 32 0x865363825382856286526352653263b88276658387538653873263b887a38673a85387538253a372637265b082305320321053b76072b3703170b31072b53172b052b271b0713270721072b571a5b073b3a2a372a172b271327071207210)) = box30328_24_gram61_run0 := by decide +kernel

private def box30328_24_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram61_run0.bind (run row30328Orientation.signs 15 0x865363825382856286526352653263b88276658387538653873263b887a3))).map Grid.toRows)
private def box30328_24_gram61_run32 : Option (Grid 12) := box30328_24_gram61_run32Rows.map Grid.ofRows
private theorem box30328_24_gram61_run32_eq : (box30328_24_gram61_run0.bind (run row30328Orientation.signs 15 0x865363825382856286526352653263b88276658387538653873263b887a3)) = box30328_24_gram61_run32 := by decide +kernel

private theorem box30328_24_gram61_run : box30328_24_gram60_left.bind (run row30328Orientation.signs 47 0x865363825382856286526352653263b88276658387538653873263b887a38673a85387538253a372637265b082305320321053b76072b3703170b31072b53172b052b271b0713270721072b571a5b073b3a2a372a172b271327071207210) = box30328_24_gram61_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x865363825382856286526352653263b88276658387538653873263b887a38673a85387538253a372637265b082305320321053b76072b3703170b31072b53172b052b271b0713270721072b571a5b073b3a2a372a172b271327071207210 box30328_24_gram61_run0_eq (box30328_24_gram61_run32_eq)

def box30328_24_gram61 : Tree 12 := .close 47 0x865363825382856286526352653263b88276658387538653873263b887a38673a85387538253a372637265b082305320321053b76072b3703170b31072b53172b052b271b0713270721072b571a5b073b3a2a372a172b271327071207210
private theorem box30328_24_gram61_checked : box30328_24_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram60_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram61_run (by decide +kernel)

private def box30328_24_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram60_right.bind (run row30328Orientation.signs 32 0x806386538053856253626352805260528532653263b882b665838653825363728650823063205320321080738753605265b03150531053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051a1207120b3a7a372a07232707230))).map Grid.toRows)
private def box30328_24_gram62_run0 : Option (Grid 12) := box30328_24_gram62_run0Rows.map Grid.ofRows
private theorem box30328_24_gram62_run0_eq : (box30328_24_gram60_right.bind (run row30328Orientation.signs 32 0x806386538053856253626352805260528532653263b882b665838653825363728650823063205320321080738753605265b03150531053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051a1207120b3a7a372a07232707230)) = box30328_24_gram62_run0 := by decide +kernel

private def box30328_24_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram62_run0.bind (run row30328Orientation.signs 16 0x806386538053856253626352805260528532653263b882b66583865382536372))).map Grid.toRows)
private def box30328_24_gram62_run32 : Option (Grid 12) := box30328_24_gram62_run32Rows.map Grid.ofRows
private theorem box30328_24_gram62_run32_eq : (box30328_24_gram62_run0.bind (run row30328Orientation.signs 16 0x806386538053856253626352805260528532653263b882b66583865382536372)) = box30328_24_gram62_run32 := by decide +kernel

private theorem box30328_24_gram62_run : box30328_24_gram60_right.bind (run row30328Orientation.signs 48 0x806386538053856253626352805260528532653263b882b665838653825363728650823063205320321080738753605265b03150531053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051a1207120b3a7a372a07232707230) = box30328_24_gram62_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x806386538053856253626352805260528532653263b882b665838653825363728650823063205320321080738753605265b03150531053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051a1207120b3a7a372a07232707230 box30328_24_gram62_run0_eq (box30328_24_gram62_run32_eq)

def box30328_24_gram62 : Tree 12 := .close 48 0x806386538053856253626352805260528532653263b882b665838653825363728650823063205320321080738753605265b03150531053b731b7b073b3a0a372a0726072b052b2713270721071a5b073a051a1207120b3a7a372a07232707230
private theorem box30328_24_gram62_checked : box30328_24_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram60_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram62_run (by decide +kernel)

def box30328_24_gram60 : Tree 12 := .split 3 0x3120a0512150 0 7 (106133392324145) box30328_24_gram61 box30328_24_gram62
private theorem box30328_24_gram60_checked : box30328_24_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram56_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram60_run box30328_24_gram60_left_eq box30328_24_gram60_right_eq box30328_24_gram61_checked box30328_24_gram62_checked

def box30328_24_gram56 : Tree 12 := .split 7 0x71a53270a8b572b5a1b5b2a5ba75 0 5 (106133392324145) box30328_24_gram57 box30328_24_gram60
private theorem box30328_24_gram56_checked : box30328_24_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram42_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram56_run box30328_24_gram56_left_eq box30328_24_gram56_right_eq box30328_24_gram57_checked box30328_24_gram60_checked

def box30328_24_gram42 : Tree 12 := .split 2 0x80737230 5 7 (-187768606334403) box30328_24_gram43 box30328_24_gram56
theorem box30328_24_gram42_checked : box30328_24_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram30_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram42_run box30328_24_gram42_left_eq box30328_24_gram42_right_eq box30328_24_gram43_checked box30328_24_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
