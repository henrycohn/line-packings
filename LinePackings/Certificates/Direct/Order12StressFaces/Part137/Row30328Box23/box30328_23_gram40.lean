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
private def box30328_23_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram28_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_23_gram40_run0 : Option (Grid 12) := box30328_23_gram40_run0Rows.map Grid.ofRows
private theorem box30328_23_gram40_run0_eq : (box30328_23_gram28_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_23_gram40_run0 := by decide +kernel

private theorem box30328_23_gram40_run : box30328_23_gram28_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_23_gram40_run0 :=
  box30328_23_gram40_run0_eq

private def box30328_23_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram40_run0 0 0 5 7 (-187456383755066) false).map Grid.toRows)
private def box30328_23_gram40_left : Option (Grid 12) := box30328_23_gram40_leftRows.map Grid.ofRows
private theorem box30328_23_gram40_left_eq : splitChild? row30328Orientation.signs box30328_23_gram40_run0 0 0 5 7 (-187456383755066) false = box30328_23_gram40_left := by decide +kernel

private def box30328_23_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram40_run0 0 0 5 7 (-187456383755066) true).map Grid.toRows)
private def box30328_23_gram40_right : Option (Grid 12) := box30328_23_gram40_rightRows.map Grid.ofRows
private theorem box30328_23_gram40_right_eq : splitChild? row30328Orientation.signs box30328_23_gram40_run0 0 0 5 7 (-187456383755066) true = box30328_23_gram40_right := by decide +kernel

private def box30328_23_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram40_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram41_run0 : Option (Grid 12) := box30328_23_gram41_run0Rows.map Grid.ofRows
private theorem box30328_23_gram41_run0_eq : (box30328_23_gram40_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75)) = box30328_23_gram41_run0 := by decide +kernel

private theorem box30328_23_gram41_run : box30328_23_gram40_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75) = box30328_23_gram41_run0 :=
  box30328_23_gram41_run0_eq

private def box30328_23_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram41_run0 0 0 0 5 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram41_left : Option (Grid 12) := box30328_23_gram41_leftRows.map Grid.ofRows
private theorem box30328_23_gram41_left_eq : splitChild? row30328Orientation.signs box30328_23_gram41_run0 0 0 0 5 (105745263104631) false = box30328_23_gram41_left := by decide +kernel

private def box30328_23_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram41_run0 0 0 0 5 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram41_right : Option (Grid 12) := box30328_23_gram41_rightRows.map Grid.ofRows
private theorem box30328_23_gram41_right_eq : splitChild? row30328Orientation.signs box30328_23_gram41_run0 0 0 0 5 (105745263104631) true = box30328_23_gram41_right := by decide +kernel

private def box30328_23_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram41_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150))).map Grid.toRows)
private def box30328_23_gram42_run0 : Option (Grid 12) := box30328_23_gram42_run0Rows.map Grid.ofRows
private theorem box30328_23_gram42_run0_eq : (box30328_23_gram41_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150)) = box30328_23_gram42_run0 := by decide +kernel

private theorem box30328_23_gram42_run : box30328_23_gram41_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150) = box30328_23_gram42_run0 :=
  box30328_23_gram42_run0_eq

private def box30328_23_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram42_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram42_left : Option (Grid 12) := box30328_23_gram42_leftRows.map Grid.ofRows
private theorem box30328_23_gram42_left_eq : splitChild? row30328Orientation.signs box30328_23_gram42_run0 0 0 0 7 (105745263104631) false = box30328_23_gram42_left := by decide +kernel

private def box30328_23_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram42_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram42_right : Option (Grid 12) := box30328_23_gram42_rightRows.map Grid.ofRows
private theorem box30328_23_gram42_right_eq : splitChild? row30328Orientation.signs box30328_23_gram42_run0 0 0 0 7 (105745263104631) true = box30328_23_gram42_right := by decide +kernel

private def box30328_23_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram42_left.bind (run row30328Orientation.signs 32 0x632043b8a853a372605265b0b370b2505320321053b731b7b073b3a0b073a372a0726072b052b271a051b3a032703120721071a5b073b3a2a372a172a072327071207210))).map Grid.toRows)
private def box30328_23_gram43_run0 : Option (Grid 12) := box30328_23_gram43_run0Rows.map Grid.ofRows
private theorem box30328_23_gram43_run0_eq : (box30328_23_gram42_left.bind (run row30328Orientation.signs 32 0x632043b8a853a372605265b0b370b2505320321053b731b7b073b3a0b073a372a0726072b052b271a051b3a032703120721071a5b073b3a2a372a172a072327071207210)) = box30328_23_gram43_run0 := by decide +kernel

private def box30328_23_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram43_run0.bind (run row30328Orientation.signs 2 0x632043b8))).map Grid.toRows)
private def box30328_23_gram43_run32 : Option (Grid 12) := box30328_23_gram43_run32Rows.map Grid.ofRows
private theorem box30328_23_gram43_run32_eq : (box30328_23_gram43_run0.bind (run row30328Orientation.signs 2 0x632043b8)) = box30328_23_gram43_run32 := by decide +kernel

private theorem box30328_23_gram43_run : box30328_23_gram42_left.bind (run row30328Orientation.signs 34 0x632043b8a853a372605265b0b370b2505320321053b731b7b073b3a0b073a372a0726072b052b271a051b3a032703120721071a5b073b3a2a372a172a072327071207210) = box30328_23_gram43_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x632043b8a853a372605265b0b370b2505320321053b731b7b073b3a0b073a372a0726072b052b271a051b3a032703120721071a5b073b3a2a372a172a072327071207210 box30328_23_gram43_run0_eq (box30328_23_gram43_run32_eq)

private def box30328_23_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram43_run32 0 0 5 7 (-197838748888387) false).map Grid.toRows)
private def box30328_23_gram43_left : Option (Grid 12) := box30328_23_gram43_leftRows.map Grid.ofRows
private theorem box30328_23_gram43_left_eq : splitChild? row30328Orientation.signs box30328_23_gram43_run32 0 0 5 7 (-197838748888387) false = box30328_23_gram43_left := by decide +kernel

private def box30328_23_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram43_run32 0 0 5 7 (-197838748888387) true).map Grid.toRows)
private def box30328_23_gram43_right : Option (Grid 12) := box30328_23_gram43_rightRows.map Grid.ofRows
private theorem box30328_23_gram43_right_eq : splitChild? row30328Orientation.signs box30328_23_gram43_run32 0 0 5 7 (-197838748888387) true = box30328_23_gram43_right := by decide +kernel

private def box30328_23_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram43_left.bind (run row30328Orientation.signs 32 0x6341612064a963b86073865343a2a4824382a37263726072a832a632763285326532a43242714231321063b8827665837483a85387538653a253825343a2a3726372873265324271423182307130532031207410321063b882b6865365726372403186503150532071203120321053b731b772b571a580738753))).map Grid.toRows)
private def box30328_23_gram44_run0 : Option (Grid 12) := box30328_23_gram44_run0Rows.map Grid.ofRows
private theorem box30328_23_gram44_run0_eq : (box30328_23_gram43_left.bind (run row30328Orientation.signs 32 0x6341612064a963b86073865343a2a4824382a37263726072a832a632763285326532a43242714231321063b8827665837483a85387538653a253825343a2a3726372873265324271423182307130532031207410321063b882b6865365726372403186503150532071203120321053b731b772b571a580738753)) = box30328_23_gram44_run0 := by decide +kernel

private def box30328_23_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram44_run0.bind (run row30328Orientation.signs 29 0x6341612064a963b86073865343a2a4824382a37263726072a832a632763285326532a43242714231321063b8827665837483a85387538653a253))).map Grid.toRows)
private def box30328_23_gram44_run32 : Option (Grid 12) := box30328_23_gram44_run32Rows.map Grid.ofRows
private theorem box30328_23_gram44_run32_eq : (box30328_23_gram44_run0.bind (run row30328Orientation.signs 29 0x6341612064a963b86073865343a2a4824382a37263726072a832a632763285326532a43242714231321063b8827665837483a85387538653a253)) = box30328_23_gram44_run32 := by decide +kernel

private theorem box30328_23_gram44_run : box30328_23_gram43_left.bind (run row30328Orientation.signs 61 0x6341612064a963b86073865343a2a4824382a37263726072a832a632763285326532a43242714231321063b8827665837483a85387538653a253825343a2a3726372873265324271423182307130532031207410321063b882b6865365726372403186503150532071203120321053b731b772b571a580738753) = box30328_23_gram44_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x6341612064a963b86073865343a2a4824382a37263726072a832a632763285326532a43242714231321063b8827665837483a85387538653a253825343a2a3726372873265324271423182307130532031207410321063b882b6865365726372403186503150532071203120321053b731b772b571a580738753 box30328_23_gram44_run0_eq (box30328_23_gram44_run32_eq)

def box30328_23_gram44 : Tree 12 := .close 61 0x6341612064a963b86073865343a2a4824382a37263726072a832a632763285326532a43242714231321063b8827665837483a85387538653a253825343a2a3726372873265324271423182307130532031207410321063b882b6865365726372403186503150532071203120321053b731b772b571a580738753
private theorem box30328_23_gram44_checked : box30328_23_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram43_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram44_run (by decide +kernel)

private def box30328_23_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram43_right.bind (run row30328Orientation.signs 32 0xa432436164a943b8b4866385b37565834283a6538653a253825343a2a37263726172763285326532a4324271643171305320312074107210321063b882b68653a253a372637261724231403131507130532031207210321086ba53b731b772b571a5ba75))).map Grid.toRows)
private def box30328_23_gram45_run0 : Option (Grid 12) := box30328_23_gram45_run0Rows.map Grid.ofRows
private theorem box30328_23_gram45_run0_eq : (box30328_23_gram43_right.bind (run row30328Orientation.signs 32 0xa432436164a943b8b4866385b37565834283a6538653a253825343a2a37263726172763285326532a4324271643171305320312074107210321063b882b68653a253a372637261724231403131507130532031207210321086ba53b731b772b571a5ba75)) = box30328_23_gram45_run0 := by decide +kernel

private def box30328_23_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram45_run0.bind (run row30328Orientation.signs 18 0xa432436164a943b8b4866385b37565834283a6538653a253825343a2a372637261727632))).map Grid.toRows)
private def box30328_23_gram45_run32 : Option (Grid 12) := box30328_23_gram45_run32Rows.map Grid.ofRows
private theorem box30328_23_gram45_run32_eq : (box30328_23_gram45_run0.bind (run row30328Orientation.signs 18 0xa432436164a943b8b4866385b37565834283a6538653a253825343a2a372637261727632)) = box30328_23_gram45_run32 := by decide +kernel

private theorem box30328_23_gram45_run : box30328_23_gram43_right.bind (run row30328Orientation.signs 50 0xa432436164a943b8b4866385b37565834283a6538653a253825343a2a37263726172763285326532a4324271643171305320312074107210321063b882b68653a253a372637261724231403131507130532031207210321086ba53b731b772b571a5ba75) = box30328_23_gram45_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0xa432436164a943b8b4866385b37565834283a6538653a253825343a2a37263726172763285326532a4324271643171305320312074107210321063b882b68653a253a372637261724231403131507130532031207210321086ba53b731b772b571a5ba75 box30328_23_gram45_run0_eq (box30328_23_gram45_run32_eq)

def box30328_23_gram45 : Tree 12 := .close 50 0xa432436164a943b8b4866385b37565834283a6538653a253825343a2a37263726172763285326532a4324271643171305320312074107210321063b882b68653a253a372637261724231403131507130532031207210321086ba53b731b772b571a5ba75
private theorem box30328_23_gram45_checked : box30328_23_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram43_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram45_run (by decide +kernel)

def box30328_23_gram43 : Tree 12 := .split 34 0x632043b8a853a372605265b0b370b2505320321053b731b7b073b3a0b073a372a0726072b052b271a051b3a032703120721071a5b073b3a2a372a172a072327071207210 5 7 (-197838748888387) box30328_23_gram44 box30328_23_gram45
private theorem box30328_23_gram43_checked : box30328_23_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram42_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram43_run box30328_23_gram43_left_eq box30328_23_gram43_right_eq box30328_23_gram44_checked box30328_23_gram45_checked

private def box30328_23_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram42_right.bind (run row30328Orientation.signs 32 0x80535382506280528532827665836073856386538253538263728732763285326532321063b88276865382536372873265b03150873053203120321063b882b680b631a586536572a372607265b063708650632053203120321053b772b531a5a3726072605265b0b370b2505320321053b731b772b571a5b073b052b3a0a12071203120b210b073b3a2a372a0726072327072507230))).map Grid.toRows)
private def box30328_23_gram46_run0 : Option (Grid 12) := box30328_23_gram46_run0Rows.map Grid.ofRows
private theorem box30328_23_gram46_run0_eq : (box30328_23_gram42_right.bind (run row30328Orientation.signs 32 0x80535382506280528532827665836073856386538253538263728732763285326532321063b88276865382536372873265b03150873053203120321063b882b680b631a586536572a372607265b063708650632053203120321053b772b531a5a3726072605265b0b370b2505320321053b731b772b571a5b073b052b3a0a12071203120b210b073b3a2a372a0726072327072507230)) = box30328_23_gram46_run0 := by decide +kernel

private def box30328_23_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram46_run0.bind (run row30328Orientation.signs 32 0x80535382506280528532827665836073856386538253538263728732763285326532321063b88276865382536372873265b03150873053203120321063b882b680b631a586536572a372607265b06370865063205320))).map Grid.toRows)
private def box30328_23_gram46_run32 : Option (Grid 12) := box30328_23_gram46_run32Rows.map Grid.ofRows
private theorem box30328_23_gram46_run32_eq : (box30328_23_gram46_run0.bind (run row30328Orientation.signs 32 0x80535382506280528532827665836073856386538253538263728732763285326532321063b88276865382536372873265b03150873053203120321063b882b680b631a586536572a372607265b06370865063205320)) = box30328_23_gram46_run32 := by decide +kernel

private def box30328_23_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram46_run32.bind (run row30328Orientation.signs 11 0x80535382506280528532827665836073856386538253))).map Grid.toRows)
private def box30328_23_gram46_run64 : Option (Grid 12) := box30328_23_gram46_run64Rows.map Grid.ofRows
private theorem box30328_23_gram46_run64_eq : (box30328_23_gram46_run32.bind (run row30328Orientation.signs 11 0x80535382506280528532827665836073856386538253)) = box30328_23_gram46_run64 := by decide +kernel

private theorem box30328_23_gram46_run : box30328_23_gram42_right.bind (run row30328Orientation.signs 75 0x80535382506280528532827665836073856386538253538263728732763285326532321063b88276865382536372873265b03150873053203120321063b882b680b631a586536572a372607265b063708650632053203120321053b772b531a5a3726072605265b0b370b2505320321053b731b772b571a5b073b052b3a0a12071203120b210b073b3a2a372a0726072327072507230) = box30328_23_gram46_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x80535382506280528532827665836073856386538253538263728732763285326532321063b88276865382536372873265b03150873053203120321063b882b680b631a586536572a372607265b063708650632053203120321053b772b531a5a3726072605265b0b370b2505320321053b731b772b571a5b073b052b3a0a12071203120b210b073b3a2a372a0726072327072507230 box30328_23_gram46_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x80535382506280528532827665836073856386538253538263728732763285326532321063b88276865382536372873265b03150873053203120321063b882b680b631a586536572a372607265b06370865063205320 box30328_23_gram46_run32_eq (box30328_23_gram46_run64_eq))

def box30328_23_gram46 : Tree 12 := .close 75 0x80535382506280528532827665836073856386538253538263728732763285326532321063b88276865382536372873265b03150873053203120321063b882b680b631a586536572a372607265b063708650632053203120321053b772b531a5a3726072605265b0b370b2505320321053b731b772b571a5b073b052b3a0a12071203120b210b073b3a2a372a0726072327072507230
private theorem box30328_23_gram46_checked : box30328_23_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram42_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram46_run (by decide +kernel)

def box30328_23_gram42 : Tree 12 := .split 4 0xb0524251a0512150 0 7 (105745263104631) box30328_23_gram43 box30328_23_gram46
private theorem box30328_23_gram42_checked : box30328_23_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram41_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram42_run box30328_23_gram42_left_eq box30328_23_gram42_right_eq box30328_23_gram43_checked box30328_23_gram46_checked

private def box30328_23_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram41_right.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_23_gram47_run0 : Option (Grid 12) := box30328_23_gram47_run0Rows.map Grid.ofRows
private theorem box30328_23_gram47_run0_eq : (box30328_23_gram41_right.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_23_gram47_run0 := by decide +kernel

private theorem box30328_23_gram47_run : box30328_23_gram41_right.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_23_gram47_run0 :=
  box30328_23_gram47_run0_eq

private def box30328_23_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram47_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram47_left : Option (Grid 12) := box30328_23_gram47_leftRows.map Grid.ofRows
private theorem box30328_23_gram47_left_eq : splitChild? row30328Orientation.signs box30328_23_gram47_run0 0 0 0 7 (105745263104631) false = box30328_23_gram47_left := by decide +kernel

private def box30328_23_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram47_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram47_right : Option (Grid 12) := box30328_23_gram47_rightRows.map Grid.ofRows
private theorem box30328_23_gram47_right_eq : splitChild? row30328Orientation.signs box30328_23_gram47_run0 0 0 0 7 (105745263104631) true = box30328_23_gram47_right := by decide +kernel

private def box30328_23_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram47_left.bind (run row30328Orientation.signs 27 0xb370b25043b8b073b370b073b052b3a0a370b210b073a072b052b271a051b3a072a0a370a1203120b3a771a5a372a172a07232707120))).map Grid.toRows)
private def box30328_23_gram48_run0 : Option (Grid 12) := box30328_23_gram48_run0Rows.map Grid.ofRows
private theorem box30328_23_gram48_run0_eq : (box30328_23_gram47_left.bind (run row30328Orientation.signs 27 0xb370b25043b8b073b370b073b052b3a0a370b210b073a072b052b271a051b3a072a0a370a1203120b3a771a5a372a172a07232707120)) = box30328_23_gram48_run0 := by decide +kernel

private theorem box30328_23_gram48_run : box30328_23_gram47_left.bind (run row30328Orientation.signs 27 0xb370b25043b8b073b370b073b052b3a0a370b210b073a072b052b271a051b3a072a0a370a1203120b3a771a5a372a172a07232707120) = box30328_23_gram48_run0 :=
  box30328_23_gram48_run0_eq

private def box30328_23_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram48_run0 0 0 5 7 (-197838748888387) false).map Grid.toRows)
private def box30328_23_gram48_left : Option (Grid 12) := box30328_23_gram48_leftRows.map Grid.ofRows
private theorem box30328_23_gram48_left_eq : splitChild? row30328Orientation.signs box30328_23_gram48_run0 0 0 5 7 (-197838748888387) false = box30328_23_gram48_left := by decide +kernel

private def box30328_23_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram48_run0 0 0 5 7 (-197838748888387) true).map Grid.toRows)
private def box30328_23_gram48_right : Option (Grid 12) := box30328_23_gram48_rightRows.map Grid.ofRows
private theorem box30328_23_gram48_right_eq : splitChild? row30328Orientation.signs box30328_23_gram48_run0 0 0 5 7 (-197838748888387) true = box30328_23_gram48_right := by decide +kernel

private def box30328_23_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram48_left.bind (run row30328Orientation.signs 32 0x8276876580736073865380528730652063b88276876580736073865382538052637087306520321063b882b6317687658073607386538052652063b882b68765607386536370652063b8607386536370652063b8607386536370652063b8607386536532637063b86073865363b886538253617263708650321063b831b771a5605265b0a150823086ba8073a85387536572a3726372a0726072321053b731b772b571a5ba75))).map Grid.toRows)
private def box30328_23_gram49_run0 : Option (Grid 12) := box30328_23_gram49_run0Rows.map Grid.ofRows
private theorem box30328_23_gram49_run0_eq : (box30328_23_gram48_left.bind (run row30328Orientation.signs 32 0x8276876580736073865380528730652063b88276876580736073865382538052637087306520321063b882b6317687658073607386538052652063b882b68765607386536370652063b8607386536370652063b8607386536370652063b8607386536532637063b86073865363b886538253617263708650321063b831b771a5605265b0a150823086ba8073a85387536572a3726372a0726072321053b731b772b571a5ba75)) = box30328_23_gram49_run0 := by decide +kernel

private def box30328_23_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram49_run0.bind (run row30328Orientation.signs 32 0x8276876580736073865380528730652063b88276876580736073865382538052637087306520321063b882b6317687658073607386538052652063b882b68765607386536370652063b8607386536370652063b8607386536370652063b86073865365326370))).map Grid.toRows)
private def box30328_23_gram49_run32 : Option (Grid 12) := box30328_23_gram49_run32Rows.map Grid.ofRows
private theorem box30328_23_gram49_run32_eq : (box30328_23_gram49_run0.bind (run row30328Orientation.signs 32 0x8276876580736073865380528730652063b88276876580736073865382538052637087306520321063b882b6317687658073607386538052652063b882b68765607386536370652063b8607386536370652063b8607386536370652063b86073865365326370)) = box30328_23_gram49_run32 := by decide +kernel

private def box30328_23_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram49_run32.bind (run row30328Orientation.signs 19 0x8276876580736073865380528730652063b88276876580736073865382538052637087306520))).map Grid.toRows)
private def box30328_23_gram49_run64 : Option (Grid 12) := box30328_23_gram49_run64Rows.map Grid.ofRows
private theorem box30328_23_gram49_run64_eq : (box30328_23_gram49_run32.bind (run row30328Orientation.signs 19 0x8276876580736073865380528730652063b88276876580736073865382538052637087306520)) = box30328_23_gram49_run64 := by decide +kernel

private theorem box30328_23_gram49_run : box30328_23_gram48_left.bind (run row30328Orientation.signs 83 0x8276876580736073865380528730652063b88276876580736073865382538052637087306520321063b882b6317687658073607386538052652063b882b68765607386536370652063b8607386536370652063b8607386536370652063b8607386536532637063b86073865363b886538253617263708650321063b831b771a5605265b0a150823086ba8073a85387536572a3726372a0726072321053b731b772b571a5ba75) = box30328_23_gram49_run64 :=
  run_from_eq row30328Orientation.signs 32 51 0x8276876580736073865380528730652063b88276876580736073865382538052637087306520321063b882b6317687658073607386538052652063b882b68765607386536370652063b8607386536370652063b8607386536370652063b8607386536532637063b86073865363b886538253617263708650321063b831b771a5605265b0a150823086ba8073a85387536572a3726372a0726072321053b731b772b571a5ba75 box30328_23_gram49_run0_eq (run_from_eq row30328Orientation.signs 32 19 0x8276876580736073865380528730652063b88276876580736073865382538052637087306520321063b882b6317687658073607386538052652063b882b68765607386536370652063b8607386536370652063b8607386536370652063b86073865365326370 box30328_23_gram49_run32_eq (box30328_23_gram49_run64_eq))

private def box30328_23_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram49_run64 0 0 0 5 (111438365933357) false).map Grid.toRows)
private def box30328_23_gram49_left : Option (Grid 12) := box30328_23_gram49_leftRows.map Grid.ofRows
private theorem box30328_23_gram49_left_eq : splitChild? row30328Orientation.signs box30328_23_gram49_run64 0 0 0 5 (111438365933357) false = box30328_23_gram49_left := by decide +kernel

private def box30328_23_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram49_run64 0 0 0 5 (111438365933357) true).map Grid.toRows)
private def box30328_23_gram49_right : Option (Grid 12) := box30328_23_gram49_rightRows.map Grid.ofRows
private theorem box30328_23_gram49_right_eq : splitChild? row30328Orientation.signs box30328_23_gram49_run64 0 0 0 5 (111438365933357) true = box30328_23_gram49_right := by decide +kernel

private def box30328_23_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram49_left.bind (run row30328Orientation.signs 32 0x634164a963b8a653865343a2a48253824382a872a372637261728732763285326532a4324271423174808250873071303120321063b8827672b587657483807386538052425140313170b25082503150215087306520))).map Grid.toRows)
private def box30328_23_gram50_run0 : Option (Grid 12) := box30328_23_gram50_run0Rows.map Grid.ofRows
private theorem box30328_23_gram50_run0_eq : (box30328_23_gram49_left.bind (run row30328Orientation.signs 32 0x634164a963b8a653865343a2a48253824382a872a372637261728732763285326532a4324271423174808250873071303120321063b8827672b587657483807386538052425140313170b25082503150215087306520)) = box30328_23_gram50_run0 := by decide +kernel

private def box30328_23_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram50_run0.bind (run row30328Orientation.signs 11 0x634164a963b8a653865343a2a48253824382a872a372))).map Grid.toRows)
private def box30328_23_gram50_run32 : Option (Grid 12) := box30328_23_gram50_run32Rows.map Grid.ofRows
private theorem box30328_23_gram50_run32_eq : (box30328_23_gram50_run0.bind (run row30328Orientation.signs 11 0x634164a963b8a653865343a2a48253824382a872a372)) = box30328_23_gram50_run32 := by decide +kernel

private theorem box30328_23_gram50_run : box30328_23_gram49_left.bind (run row30328Orientation.signs 43 0x634164a963b8a653865343a2a48253824382a872a372637261728732763285326532a4324271423174808250873071303120321063b8827672b587657483807386538052425140313170b25082503150215087306520) = box30328_23_gram50_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x634164a963b8a653865343a2a48253824382a872a372637261728732763285326532a4324271423174808250873071303120321063b8827672b587657483807386538052425140313170b25082503150215087306520 box30328_23_gram50_run0_eq (box30328_23_gram50_run32_eq)

def box30328_23_gram50 : Tree 12 := .close 43 0x634164a963b8a653865343a2a48253824382a872a372637261728732763285326532a4324271423174808250873071303120321063b8827672b587657483807386538052425140313170b25082503150215087306520
private theorem box30328_23_gram50_checked : box30328_23_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram49_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram50_run (by decide +kernel)

private def box30328_23_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram49_right.bind (run row30328Orientation.signs 32 0x706376826382637260528250852032106587827676858765807386728052317082508730652065878276317672b587658073607386536172805265b06370b2508250215087306520))).map Grid.toRows)
private def box30328_23_gram51_run0 : Option (Grid 12) := box30328_23_gram51_run0Rows.map Grid.ofRows
private theorem box30328_23_gram51_run0_eq : (box30328_23_gram49_right.bind (run row30328Orientation.signs 32 0x706376826382637260528250852032106587827676858765807386728052317082508730652065878276317672b587658073607386536172805265b06370b2508250215087306520)) = box30328_23_gram51_run0 := by decide +kernel

private def box30328_23_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram51_run0.bind (run row30328Orientation.signs 4 0x7063768263826372))).map Grid.toRows)
private def box30328_23_gram51_run32 : Option (Grid 12) := box30328_23_gram51_run32Rows.map Grid.ofRows
private theorem box30328_23_gram51_run32_eq : (box30328_23_gram51_run0.bind (run row30328Orientation.signs 4 0x7063768263826372)) = box30328_23_gram51_run32 := by decide +kernel

private theorem box30328_23_gram51_run : box30328_23_gram49_right.bind (run row30328Orientation.signs 36 0x706376826382637260528250852032106587827676858765807386728052317082508730652065878276317672b587658073607386536172805265b06370b2508250215087306520) = box30328_23_gram51_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x706376826382637260528250852032106587827676858765807386728052317082508730652065878276317672b587658073607386536172805265b06370b2508250215087306520 box30328_23_gram51_run0_eq (box30328_23_gram51_run32_eq)

def box30328_23_gram51 : Tree 12 := .close 36 0x706376826382637260528250852032106587827676858765807386728052317082508730652065878276317672b587658073607386536172805265b06370b2508250215087306520
private theorem box30328_23_gram51_checked : box30328_23_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram51_run (by decide +kernel)

def box30328_23_gram49 : Tree 12 := .split 83 0x8276876580736073865380528730652063b88276876580736073865382538052637087306520321063b882b6317687658073607386538052652063b882b68765607386536370652063b8607386536370652063b8607386536370652063b8607386536532637063b86073865363b886538253617263708650321063b831b771a5605265b0a150823086ba8073a85387536572a3726372a0726072321053b731b772b571a5ba75 0 5 (111438365933357) box30328_23_gram50 box30328_23_gram51
private theorem box30328_23_gram49_checked : box30328_23_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram48_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram49_run box30328_23_gram49_left_eq box30328_23_gram49_right_eq box30328_23_gram50_checked box30328_23_gram51_checked

private def box30328_23_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram48_right.bind (run row30328Orientation.signs 32 0x852080b68276807360738672876260528732763263b882b6658386538253637265b086a08230532032108073a8538753a672a372a072607231707210321053b731b772b571a5))).map Grid.toRows)
private def box30328_23_gram52_run0 : Option (Grid 12) := box30328_23_gram52_run0Rows.map Grid.ofRows
private theorem box30328_23_gram52_run0_eq : (box30328_23_gram48_right.bind (run row30328Orientation.signs 32 0x852080b68276807360738672876260528732763263b882b6658386538253637265b086a08230532032108073a8538753a672a372a072607231707210321053b731b772b571a5)) = box30328_23_gram52_run0 := by decide +kernel

private def box30328_23_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram52_run0.bind (run row30328Orientation.signs 3 0x852080b68276))).map Grid.toRows)
private def box30328_23_gram52_run32 : Option (Grid 12) := box30328_23_gram52_run32Rows.map Grid.ofRows
private theorem box30328_23_gram52_run32_eq : (box30328_23_gram52_run0.bind (run row30328Orientation.signs 3 0x852080b68276)) = box30328_23_gram52_run32 := by decide +kernel

private theorem box30328_23_gram52_run : box30328_23_gram48_right.bind (run row30328Orientation.signs 35 0x852080b68276807360738672876260528732763263b882b6658386538253637265b086a08230532032108073a8538753a672a372a072607231707210321053b731b772b571a5) = box30328_23_gram52_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x852080b68276807360738672876260528732763263b882b6658386538253637265b086a08230532032108073a8538753a672a372a072607231707210321053b731b772b571a5 box30328_23_gram52_run0_eq (box30328_23_gram52_run32_eq)

def box30328_23_gram52 : Tree 12 := .close 35 0x852080b68276807360738672876260528732763263b882b6658386538253637265b086a08230532032108073a8538753a672a372a072607231707210321053b731b772b571a5
private theorem box30328_23_gram52_checked : box30328_23_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram48_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram52_run (by decide +kernel)

def box30328_23_gram48 : Tree 12 := .split 27 0xb370b25043b8b073b370b073b052b3a0a370b210b073a072b052b271a051b3a072a0a370a1203120b3a771a5a372a172a07232707120 5 7 (-197838748888387) box30328_23_gram49 box30328_23_gram52
private theorem box30328_23_gram48_checked : box30328_23_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram47_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram48_run box30328_23_gram48_left_eq box30328_23_gram48_right_eq box30328_23_gram49_checked box30328_23_gram52_checked

private def box30328_23_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram47_right.bind (run row30328Orientation.signs 32 0x8762726082508730762085208276807360738653538260728052873232a063707260825082307620652063b880b682768765807360738653a372873287b032a06370652063b880b6827660738653a372873232a06370873063b882b680b68653a372605265b032a0637063b8a0726072865053b772b56072605265b0b370b25072b5b073a372b052a051b3a032a0a120b210b0738073b3a26572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_23_gram53_run0 : Option (Grid 12) := box30328_23_gram53_run0Rows.map Grid.ofRows
private theorem box30328_23_gram53_run0_eq : (box30328_23_gram47_right.bind (run row30328Orientation.signs 32 0x8762726082508730762085208276807360738653538260728052873232a063707260825082307620652063b880b682768765807360738653a372873287b032a06370652063b880b6827660738653a372873232a06370873063b882b680b68653a372605265b032a0637063b8a0726072865053b772b56072605265b0b370b25072b5b073a372b052a051b3a032a0a120b210b0738073b3a26572a3726372a0726072327072507230)) = box30328_23_gram53_run0 := by decide +kernel

private def box30328_23_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram53_run0.bind (run row30328Orientation.signs 32 0x8762726082508730762085208276807360738653538260728052873232a063707260825082307620652063b880b682768765807360738653a372873287b032a06370652063b880b6827660738653a372873232a06370873063b882b680b68653a372605265b032a0))).map Grid.toRows)
private def box30328_23_gram53_run32 : Option (Grid 12) := box30328_23_gram53_run32Rows.map Grid.ofRows
private theorem box30328_23_gram53_run32_eq : (box30328_23_gram53_run0.bind (run row30328Orientation.signs 32 0x8762726082508730762085208276807360738653538260728052873232a063707260825082307620652063b880b682768765807360738653a372873287b032a06370652063b880b6827660738653a372873232a06370873063b882b680b68653a372605265b032a0)) = box30328_23_gram53_run32 := by decide +kernel

private def box30328_23_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram53_run32.bind (run row30328Orientation.signs 20 0x8762726082508730762085208276807360738653538260728052873232a063707260825082307620))).map Grid.toRows)
private def box30328_23_gram53_run64 : Option (Grid 12) := box30328_23_gram53_run64Rows.map Grid.ofRows
private theorem box30328_23_gram53_run64_eq : (box30328_23_gram53_run32.bind (run row30328Orientation.signs 20 0x8762726082508730762085208276807360738653538260728052873232a063707260825082307620)) = box30328_23_gram53_run64 := by decide +kernel

private theorem box30328_23_gram53_run : box30328_23_gram47_right.bind (run row30328Orientation.signs 84 0x8762726082508730762085208276807360738653538260728052873232a063707260825082307620652063b880b682768765807360738653a372873287b032a06370652063b880b6827660738653a372873232a06370873063b882b680b68653a372605265b032a0637063b8a0726072865053b772b56072605265b0b370b25072b5b073a372b052a051b3a032a0a120b210b0738073b3a26572a3726372a0726072327072507230) = box30328_23_gram53_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x8762726082508730762085208276807360738653538260728052873232a063707260825082307620652063b880b682768765807360738653a372873287b032a06370652063b880b6827660738653a372873232a06370873063b882b680b68653a372605265b032a0637063b8a0726072865053b772b56072605265b0b370b25072b5b073a372b052a051b3a032a0a120b210b0738073b3a26572a3726372a0726072327072507230 box30328_23_gram53_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x8762726082508730762085208276807360738653538260728052873232a063707260825082307620652063b880b682768765807360738653a372873287b032a06370652063b880b6827660738653a372873232a06370873063b882b680b68653a372605265b032a0 box30328_23_gram53_run32_eq (box30328_23_gram53_run64_eq))

def box30328_23_gram53 : Tree 12 := .close 84 0x8762726082508730762085208276807360738653538260728052873232a063707260825082307620652063b880b682768765807360738653a372873287b032a06370652063b880b6827660738653a372873232a06370873063b882b680b68653a372605265b032a0637063b8a0726072865053b772b56072605265b0b370b25072b5b073a372b052a051b3a032a0a120b210b0738073b3a26572a3726372a0726072327072507230
private theorem box30328_23_gram53_checked : box30328_23_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram47_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram53_run (by decide +kernel)

def box30328_23_gram47 : Tree 12 := .split 3 0xb052a0512150 0 7 (105745263104631) box30328_23_gram48 box30328_23_gram53
private theorem box30328_23_gram47_checked : box30328_23_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram41_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram47_run box30328_23_gram47_left_eq box30328_23_gram47_right_eq box30328_23_gram48_checked box30328_23_gram53_checked

def box30328_23_gram41 : Tree 12 := .split 6 0x71a5a8b572b5a1b5b2a5ba75 0 5 (105745263104631) box30328_23_gram42 box30328_23_gram47
private theorem box30328_23_gram41_checked : box30328_23_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram40_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram41_run box30328_23_gram41_left_eq box30328_23_gram41_right_eq box30328_23_gram42_checked box30328_23_gram47_checked

private def box30328_23_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram40_right.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram54_run0 : Option (Grid 12) := box30328_23_gram54_run0Rows.map Grid.ofRows
private theorem box30328_23_gram54_run0_eq : (box30328_23_gram40_right.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75)) = box30328_23_gram54_run0 := by decide +kernel

private theorem box30328_23_gram54_run : box30328_23_gram40_right.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75) = box30328_23_gram54_run0 :=
  box30328_23_gram54_run0_eq

private def box30328_23_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram54_run0 0 0 0 5 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram54_left : Option (Grid 12) := box30328_23_gram54_leftRows.map Grid.ofRows
private theorem box30328_23_gram54_left_eq : splitChild? row30328Orientation.signs box30328_23_gram54_run0 0 0 0 5 (105745263104631) false = box30328_23_gram54_left := by decide +kernel

private def box30328_23_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram54_run0 0 0 0 5 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram54_right : Option (Grid 12) := box30328_23_gram54_rightRows.map Grid.ofRows
private theorem box30328_23_gram54_right_eq : splitChild? row30328Orientation.signs box30328_23_gram54_run0 0 0 0 5 (105745263104631) true = box30328_23_gram54_right := by decide +kernel

private def box30328_23_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram54_left.bind (run row30328Orientation.signs 4 0x7120b052a0512150))).map Grid.toRows)
private def box30328_23_gram55_run0 : Option (Grid 12) := box30328_23_gram55_run0Rows.map Grid.ofRows
private theorem box30328_23_gram55_run0_eq : (box30328_23_gram54_left.bind (run row30328Orientation.signs 4 0x7120b052a0512150)) = box30328_23_gram55_run0 := by decide +kernel

private theorem box30328_23_gram55_run : box30328_23_gram54_left.bind (run row30328Orientation.signs 4 0x7120b052a0512150) = box30328_23_gram55_run0 :=
  box30328_23_gram55_run0_eq

private def box30328_23_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram55_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram55_left : Option (Grid 12) := box30328_23_gram55_leftRows.map Grid.ofRows
private theorem box30328_23_gram55_left_eq : splitChild? row30328Orientation.signs box30328_23_gram55_run0 0 0 0 7 (105745263104631) false = box30328_23_gram55_left := by decide +kernel

private def box30328_23_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram55_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram55_right : Option (Grid 12) := box30328_23_gram55_rightRows.map Grid.ofRows
private theorem box30328_23_gram55_right_eq : splitChild? row30328Orientation.signs box30328_23_gram55_run0 0 0 0 7 (105745263104631) true = box30328_23_gram55_right := by decide +kernel

private def box30328_23_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram55_left.bind (run row30328Orientation.signs 13 0x715050b771a5b075b073b3a2a372a172b052b271327071207210))).map Grid.toRows)
private def box30328_23_gram56_run0 : Option (Grid 12) := box30328_23_gram56_run0Rows.map Grid.ofRows
private theorem box30328_23_gram56_run0_eq : (box30328_23_gram55_left.bind (run row30328Orientation.signs 13 0x715050b771a5b075b073b3a2a372a172b052b271327071207210)) = box30328_23_gram56_run0 := by decide +kernel

private theorem box30328_23_gram56_run : box30328_23_gram55_left.bind (run row30328Orientation.signs 13 0x715050b771a5b075b073b3a2a372a172b052b271327071207210) = box30328_23_gram56_run0 :=
  box30328_23_gram56_run0_eq

def box30328_23_gram56 : Tree 12 := .close 13 0x715050b771a5b075b073b3a2a372a172b052b271327071207210
private theorem box30328_23_gram56_checked : box30328_23_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram55_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram56_run (by decide +kernel)

private def box30328_23_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram55_right.bind (run row30328Orientation.signs 32 0x827676b565838753865382537253637265b0537082305320321053b7b0736072b3a0317071203120721031b771a5b073a372b052a051b3a0a1207120b210721071a5b073b3a2a372a172a0723270723071207210))).map Grid.toRows)
private def box30328_23_gram57_run0 : Option (Grid 12) := box30328_23_gram57_run0Rows.map Grid.ofRows
private theorem box30328_23_gram57_run0_eq : (box30328_23_gram55_right.bind (run row30328Orientation.signs 32 0x827676b565838753865382537253637265b0537082305320321053b7b0736072b3a0317071203120721031b771a5b073a372b052a051b3a0a1207120b210721071a5b073b3a2a372a172a0723270723071207210)) = box30328_23_gram57_run0 := by decide +kernel

private def box30328_23_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram57_run0.bind (run row30328Orientation.signs 10 0x827676b565838753865382537253637265b05370))).map Grid.toRows)
private def box30328_23_gram57_run32 : Option (Grid 12) := box30328_23_gram57_run32Rows.map Grid.ofRows
private theorem box30328_23_gram57_run32_eq : (box30328_23_gram57_run0.bind (run row30328Orientation.signs 10 0x827676b565838753865382537253637265b05370)) = box30328_23_gram57_run32 := by decide +kernel

private theorem box30328_23_gram57_run : box30328_23_gram55_right.bind (run row30328Orientation.signs 42 0x827676b565838753865382537253637265b0537082305320321053b7b0736072b3a0317071203120721031b771a5b073a372b052a051b3a0a1207120b210721071a5b073b3a2a372a172a0723270723071207210) = box30328_23_gram57_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x827676b565838753865382537253637265b0537082305320321053b7b0736072b3a0317071203120721031b771a5b073a372b052a051b3a0a1207120b210721071a5b073b3a2a372a172a0723270723071207210 box30328_23_gram57_run0_eq (box30328_23_gram57_run32_eq)

def box30328_23_gram57 : Tree 12 := .close 42 0x827676b565838753865382537253637265b0537082305320321053b7b0736072b3a0317071203120721031b771a5b073a372b052a051b3a0a1207120b210721071a5b073b3a2a372a172a0723270723071207210
private theorem box30328_23_gram57_checked : box30328_23_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram55_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram57_run (by decide +kernel)

def box30328_23_gram55 : Tree 12 := .split 4 0x7120b052a0512150 0 7 (105745263104631) box30328_23_gram56 box30328_23_gram57
private theorem box30328_23_gram55_checked : box30328_23_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram54_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram55_run box30328_23_gram55_left_eq box30328_23_gram55_right_eq box30328_23_gram56_checked box30328_23_gram57_checked

private def box30328_23_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram54_right.bind (run row30328Orientation.signs 3 0x3120a0512150))).map Grid.toRows)
private def box30328_23_gram58_run0 : Option (Grid 12) := box30328_23_gram58_run0Rows.map Grid.ofRows
private theorem box30328_23_gram58_run0_eq : (box30328_23_gram54_right.bind (run row30328Orientation.signs 3 0x3120a0512150)) = box30328_23_gram58_run0 := by decide +kernel

private theorem box30328_23_gram58_run : box30328_23_gram54_right.bind (run row30328Orientation.signs 3 0x3120a0512150) = box30328_23_gram58_run0 :=
  box30328_23_gram58_run0_eq

private def box30328_23_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram58_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram58_left : Option (Grid 12) := box30328_23_gram58_leftRows.map Grid.ofRows
private theorem box30328_23_gram58_left_eq : splitChild? row30328Orientation.signs box30328_23_gram58_run0 0 0 0 7 (105745263104631) false = box30328_23_gram58_left := by decide +kernel

private def box30328_23_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram58_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram58_right : Option (Grid 12) := box30328_23_gram58_rightRows.map Grid.ofRows
private theorem box30328_23_gram58_right_eq : splitChild? row30328Orientation.signs box30328_23_gram58_run0 0 0 0 7 (105745263104631) true = box30328_23_gram58_right := by decide +kernel

private def box30328_23_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram58_left.bind (run row30328Orientation.signs 32 0x652060b8b08780b660856583867380738753876265b086a087a380a3a8538253a372637282305320321053b7a672a0726072b3703170b31072b53172b052b271b071a0513270721071a5b073b3a2a372a172327071207210))).map Grid.toRows)
private def box30328_23_gram59_run0 : Option (Grid 12) := box30328_23_gram59_run0Rows.map Grid.ofRows
private theorem box30328_23_gram59_run0_eq : (box30328_23_gram58_left.bind (run row30328Orientation.signs 32 0x652060b8b08780b660856583867380738753876265b086a087a380a3a8538253a372637282305320321053b7a672a0726072b3703170b31072b53172b052b271b071a0513270721071a5b073b3a2a372a172327071207210)) = box30328_23_gram59_run0 := by decide +kernel

private def box30328_23_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram59_run0.bind (run row30328Orientation.signs 12 0x652060b8b08780b660856583867380738753876265b086a0))).map Grid.toRows)
private def box30328_23_gram59_run32 : Option (Grid 12) := box30328_23_gram59_run32Rows.map Grid.ofRows
private theorem box30328_23_gram59_run32_eq : (box30328_23_gram59_run0.bind (run row30328Orientation.signs 12 0x652060b8b08780b660856583867380738753876265b086a0)) = box30328_23_gram59_run32 := by decide +kernel

private theorem box30328_23_gram59_run : box30328_23_gram58_left.bind (run row30328Orientation.signs 44 0x652060b8b08780b660856583867380738753876265b086a087a380a3a8538253a372637282305320321053b7a672a0726072b3703170b31072b53172b052b271b071a0513270721071a5b073b3a2a372a172327071207210) = box30328_23_gram59_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x652060b8b08780b660856583867380738753876265b086a087a380a3a8538253a372637282305320321053b7a672a0726072b3703170b31072b53172b052b271b071a0513270721071a5b073b3a2a372a172327071207210 box30328_23_gram59_run0_eq (box30328_23_gram59_run32_eq)

def box30328_23_gram59 : Tree 12 := .close 44 0x652060b8b08780b660856583867380738753876265b086a087a380a3a8538253a372637282305320321053b7a672a0726072b3703170b31072b53172b052b271b071a0513270721071a5b073b3a2a372a172327071207210
private theorem box30328_23_gram59_checked : box30328_23_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram58_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram59_run (by decide +kernel)

private def box30328_23_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram58_right.bind (run row30328Orientation.signs 32 0x76536382536286526352653263b882b6b265658386538253637286508230532032108073875365b03150532053b731b7b073b3a0a372a0726072b052b2713270721071a5a051a1207120a0727230))).map Grid.toRows)
private def box30328_23_gram60_run0 : Option (Grid 12) := box30328_23_gram60_run0Rows.map Grid.ofRows
private theorem box30328_23_gram60_run0_eq : (box30328_23_gram58_right.bind (run row30328Orientation.signs 32 0x76536382536286526352653263b882b6b265658386538253637286508230532032108073875365b03150532053b731b7b073b3a0a372a0726072b052b2713270721071a5a051a1207120a0727230)) = box30328_23_gram60_run0 := by decide +kernel

private def box30328_23_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram60_run0.bind (run row30328Orientation.signs 7 0x76536382536286526352653263b8))).map Grid.toRows)
private def box30328_23_gram60_run32 : Option (Grid 12) := box30328_23_gram60_run32Rows.map Grid.ofRows
private theorem box30328_23_gram60_run32_eq : (box30328_23_gram60_run0.bind (run row30328Orientation.signs 7 0x76536382536286526352653263b8)) = box30328_23_gram60_run32 := by decide +kernel

private theorem box30328_23_gram60_run : box30328_23_gram58_right.bind (run row30328Orientation.signs 39 0x76536382536286526352653263b882b6b265658386538253637286508230532032108073875365b03150532053b731b7b073b3a0a372a0726072b052b2713270721071a5a051a1207120a0727230) = box30328_23_gram60_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x76536382536286526352653263b882b6b265658386538253637286508230532032108073875365b03150532053b731b7b073b3a0a372a0726072b052b2713270721071a5a051a1207120a0727230 box30328_23_gram60_run0_eq (box30328_23_gram60_run32_eq)

def box30328_23_gram60 : Tree 12 := .close 39 0x76536382536286526352653263b882b6b265658386538253637286508230532032108073875365b03150532053b731b7b073b3a0a372a0726072b052b2713270721071a5a051a1207120a0727230
private theorem box30328_23_gram60_checked : box30328_23_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram58_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram60_run (by decide +kernel)

def box30328_23_gram58 : Tree 12 := .split 3 0x3120a0512150 0 7 (105745263104631) box30328_23_gram59 box30328_23_gram60
private theorem box30328_23_gram58_checked : box30328_23_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram54_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram58_run box30328_23_gram58_left_eq box30328_23_gram58_right_eq box30328_23_gram59_checked box30328_23_gram60_checked

def box30328_23_gram54 : Tree 12 := .split 6 0x71a5a8b572b5a1b5b2a5ba75 0 5 (105745263104631) box30328_23_gram55 box30328_23_gram58
private theorem box30328_23_gram54_checked : box30328_23_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram40_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram54_run box30328_23_gram54_left_eq box30328_23_gram54_right_eq box30328_23_gram55_checked box30328_23_gram58_checked

def box30328_23_gram40 : Tree 12 := .split 2 0x80737230 5 7 (-187456383755066) box30328_23_gram41 box30328_23_gram54
theorem box30328_23_gram40_checked : box30328_23_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram28_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram40_run box30328_23_gram40_left_eq box30328_23_gram40_right_eq box30328_23_gram41_checked box30328_23_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
