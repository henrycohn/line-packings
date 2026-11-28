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
private theorem box30328_28_gram24_run : box30328_28_gram23_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram23_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram23_left

private def box30328_28_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram23_left 0 0 5 7 (-189036698875532) false).map Grid.toRows)
private def box30328_28_gram24_left : Option (Grid 12) := box30328_28_gram24_leftRows.map Grid.ofRows
private theorem box30328_28_gram24_left_eq : splitChild? row30328Orientation.signs box30328_28_gram23_left 0 0 5 7 (-189036698875532) false = box30328_28_gram24_left := by decide +kernel

private def box30328_28_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram23_left 0 0 5 7 (-189036698875532) true).map Grid.toRows)
private def box30328_28_gram24_right : Option (Grid 12) := box30328_28_gram24_rightRows.map Grid.ofRows
private theorem box30328_28_gram24_right_eq : splitChild? row30328Orientation.signs box30328_28_gram23_left 0 0 5 7 (-189036698875532) true = box30328_28_gram24_right := by decide +kernel

private def box30328_28_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram24_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram25_run0 : Option (Grid 12) := box30328_28_gram25_run0Rows.map Grid.ofRows
private theorem box30328_28_gram25_run0_eq : (box30328_28_gram24_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_28_gram25_run0 := by decide +kernel

private theorem box30328_28_gram25_run : box30328_28_gram24_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_28_gram25_run0 :=
  box30328_28_gram25_run0_eq

private def box30328_28_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram25_run0 0 0 0 5 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram25_left : Option (Grid 12) := box30328_28_gram25_leftRows.map Grid.ofRows
private theorem box30328_28_gram25_left_eq : splitChild? row30328Orientation.signs box30328_28_gram25_run0 0 0 0 5 (85142843986937) false = box30328_28_gram25_left := by decide +kernel

private def box30328_28_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram25_run0 0 0 0 5 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram25_right : Option (Grid 12) := box30328_28_gram25_rightRows.map Grid.ofRows
private theorem box30328_28_gram25_right_eq : splitChild? row30328Orientation.signs box30328_28_gram25_run0 0 0 0 5 (85142843986937) true = box30328_28_gram25_right := by decide +kernel

private def box30328_28_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram25_left.bind (run row30328Orientation.signs 4 0x71207210a0512150))).map Grid.toRows)
private def box30328_28_gram26_run0 : Option (Grid 12) := box30328_28_gram26_run0Rows.map Grid.ofRows
private theorem box30328_28_gram26_run0_eq : (box30328_28_gram25_left.bind (run row30328Orientation.signs 4 0x71207210a0512150)) = box30328_28_gram26_run0 := by decide +kernel

private theorem box30328_28_gram26_run : box30328_28_gram25_left.bind (run row30328Orientation.signs 4 0x71207210a0512150) = box30328_28_gram26_run0 :=
  box30328_28_gram26_run0_eq

private def box30328_28_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram26_run0 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram26_left : Option (Grid 12) := box30328_28_gram26_leftRows.map Grid.ofRows
private theorem box30328_28_gram26_left_eq : splitChild? row30328Orientation.signs box30328_28_gram26_run0 0 0 0 7 (85142843986937) false = box30328_28_gram26_left := by decide +kernel

private def box30328_28_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram26_run0 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram26_right : Option (Grid 12) := box30328_28_gram26_rightRows.map Grid.ofRows
private theorem box30328_28_gram26_right_eq : splitChild? row30328Orientation.signs box30328_28_gram26_run0 0 0 0 7 (85142843986937) true = box30328_28_gram26_right := by decide +kernel

private def box30328_28_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram26_left.bind (run row30328Orientation.signs 5 0x20717251715071207210))).map Grid.toRows)
private def box30328_28_gram27_run0 : Option (Grid 12) := box30328_28_gram27_run0Rows.map Grid.ofRows
private theorem box30328_28_gram27_run0_eq : (box30328_28_gram26_left.bind (run row30328Orientation.signs 5 0x20717251715071207210)) = box30328_28_gram27_run0 := by decide +kernel

private theorem box30328_28_gram27_run : box30328_28_gram26_left.bind (run row30328Orientation.signs 5 0x20717251715071207210) = box30328_28_gram27_run0 :=
  box30328_28_gram27_run0_eq

def box30328_28_gram27 : Tree 12 := .close 5 0x20717251715071207210
private theorem box30328_28_gram27_checked : box30328_28_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram26_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram27_run (by decide +kernel)

private def box30328_28_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram26_right.bind (run row30328Orientation.signs 32 0x70a5a075a053a37253207210321053b731b7b3a03120b073a05353b7b3a0a372a072b071a051327053207120721072b571a5a172b052b27132707120721071a5a1727120721071a5b073a1207120b3a2a372a072327072307210))).map Grid.toRows)
private def box30328_28_gram28_run0 : Option (Grid 12) := box30328_28_gram28_run0Rows.map Grid.ofRows
private theorem box30328_28_gram28_run0_eq : (box30328_28_gram26_right.bind (run row30328Orientation.signs 32 0x70a5a075a053a37253207210321053b731b7b3a03120b073a05353b7b3a0a372a072b071a051327053207120721072b571a5a172b052b27132707120721071a5a1727120721071a5b073a1207120b3a2a372a072327072307210)) = box30328_28_gram28_run0 := by decide +kernel

private def box30328_28_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram28_run0.bind (run row30328Orientation.signs 13 0x70a5a075a053a37253207210321053b731b7b3a03120b073a053))).map Grid.toRows)
private def box30328_28_gram28_run32 : Option (Grid 12) := box30328_28_gram28_run32Rows.map Grid.ofRows
private theorem box30328_28_gram28_run32_eq : (box30328_28_gram28_run0.bind (run row30328Orientation.signs 13 0x70a5a075a053a37253207210321053b731b7b3a03120b073a053)) = box30328_28_gram28_run32 := by decide +kernel

private theorem box30328_28_gram28_run : box30328_28_gram26_right.bind (run row30328Orientation.signs 45 0x70a5a075a053a37253207210321053b731b7b3a03120b073a05353b7b3a0a372a072b071a051327053207120721072b571a5a172b052b27132707120721071a5a1727120721071a5b073a1207120b3a2a372a072327072307210) = box30328_28_gram28_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x70a5a075a053a37253207210321053b731b7b3a03120b073a05353b7b3a0a372a072b071a051327053207120721072b571a5a172b052b27132707120721071a5a1727120721071a5b073a1207120b3a2a372a072327072307210 box30328_28_gram28_run0_eq (box30328_28_gram28_run32_eq)

def box30328_28_gram28 : Tree 12 := .close 45 0x70a5a075a053a37253207210321053b731b7b3a03120b073a05353b7b3a0a372a072b071a051327053207120721072b571a5a172b052b27132707120721071a5a1727120721071a5b073a1207120b3a2a372a072327072307210
private theorem box30328_28_gram28_checked : box30328_28_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram26_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram28_run (by decide +kernel)

def box30328_28_gram26 : Tree 12 := .split 4 0x71207210a0512150 0 7 (85142843986937) box30328_28_gram27 box30328_28_gram28
private theorem box30328_28_gram26_checked : box30328_28_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram25_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram26_run box30328_28_gram26_left_eq box30328_28_gram26_right_eq box30328_28_gram27_checked box30328_28_gram28_checked

private def box30328_28_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram25_right.bind (run row30328Orientation.signs 4 0xb0524251a0512150))).map Grid.toRows)
private def box30328_28_gram29_run0 : Option (Grid 12) := box30328_28_gram29_run0Rows.map Grid.ofRows
private theorem box30328_28_gram29_run0_eq : (box30328_28_gram25_right.bind (run row30328Orientation.signs 4 0xb0524251a0512150)) = box30328_28_gram29_run0 := by decide +kernel

private theorem box30328_28_gram29_run : box30328_28_gram25_right.bind (run row30328Orientation.signs 4 0xb0524251a0512150) = box30328_28_gram29_run0 :=
  box30328_28_gram29_run0_eq

private def box30328_28_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram29_run0 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram29_left : Option (Grid 12) := box30328_28_gram29_leftRows.map Grid.ofRows
private theorem box30328_28_gram29_left_eq : splitChild? row30328Orientation.signs box30328_28_gram29_run0 0 0 0 7 (85142843986937) false = box30328_28_gram29_left := by decide +kernel

private def box30328_28_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram29_run0 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram29_right : Option (Grid 12) := box30328_28_gram29_rightRows.map Grid.ofRows
private theorem box30328_28_gram29_right_eq : splitChild? row30328Orientation.signs box30328_28_gram29_run0 0 0 0 7 (85142843986937) true = box30328_28_gram29_right := by decide +kernel

private def box30328_28_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram29_left.bind (run row30328Orientation.signs 3 0x70a5a075a072))).map Grid.toRows)
private def box30328_28_gram30_run0 : Option (Grid 12) := box30328_28_gram30_run0Rows.map Grid.ofRows
private theorem box30328_28_gram30_run0_eq : (box30328_28_gram29_left.bind (run row30328Orientation.signs 3 0x70a5a075a072)) = box30328_28_gram30_run0 := by decide +kernel

private theorem box30328_28_gram30_run : box30328_28_gram29_left.bind (run row30328Orientation.signs 3 0x70a5a075a072) = box30328_28_gram30_run0 :=
  box30328_28_gram30_run0_eq

def box30328_28_gram30 : Tree 12 := .close 3 0x70a5a075a072
private theorem box30328_28_gram30_checked : box30328_28_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram29_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram30_run (by decide +kernel)

private def box30328_28_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram29_right.bind (run row30328Orientation.signs 32 0xa051a120b210a072b052b071b210721071a5b071a051a1207120721071a5a072a120721071a5b073a072a051b3a0a370a12071207210b073b3a2a372a0723270723071207210))).map Grid.toRows)
private def box30328_28_gram31_run0 : Option (Grid 12) := box30328_28_gram31_run0Rows.map Grid.ofRows
private theorem box30328_28_gram31_run0_eq : (box30328_28_gram29_right.bind (run row30328Orientation.signs 32 0xa051a120b210a072b052b071b210721071a5b071a051a1207120721071a5a072a120721071a5b073a072a051b3a0a370a12071207210b073b3a2a372a0723270723071207210)) = box30328_28_gram31_run0 := by decide +kernel

private def box30328_28_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram31_run0.bind (run row30328Orientation.signs 3 0xa051a120b210))).map Grid.toRows)
private def box30328_28_gram31_run32 : Option (Grid 12) := box30328_28_gram31_run32Rows.map Grid.ofRows
private theorem box30328_28_gram31_run32_eq : (box30328_28_gram31_run0.bind (run row30328Orientation.signs 3 0xa051a120b210)) = box30328_28_gram31_run32 := by decide +kernel

private theorem box30328_28_gram31_run : box30328_28_gram29_right.bind (run row30328Orientation.signs 35 0xa051a120b210a072b052b071b210721071a5b071a051a1207120721071a5a072a120721071a5b073a072a051b3a0a370a12071207210b073b3a2a372a0723270723071207210) = box30328_28_gram31_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0xa051a120b210a072b052b071b210721071a5b071a051a1207120721071a5a072a120721071a5b073a072a051b3a0a370a12071207210b073b3a2a372a0723270723071207210 box30328_28_gram31_run0_eq (box30328_28_gram31_run32_eq)

private def box30328_28_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram31_run32 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram31_left : Option (Grid 12) := box30328_28_gram31_leftRows.map Grid.ofRows
private theorem box30328_28_gram31_left_eq : splitChild? row30328Orientation.signs box30328_28_gram31_run32 0 0 5 7 (-199090701332286) false = box30328_28_gram31_left := by decide +kernel

private def box30328_28_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram31_run32 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram31_right : Option (Grid 12) := box30328_28_gram31_rightRows.map Grid.ofRows
private theorem box30328_28_gram31_right_eq : splitChild? row30328Orientation.signs box30328_28_gram31_run32 0 0 5 7 (-199090701332286) true = box30328_28_gram31_right := by decide +kernel

private def box30328_28_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram31_left.bind (run row30328Orientation.signs 32 0x716474a26172746276b16471427164a94276617474a274828732a632a4324271748064a963b882b642768073865374a2438261728732a6326532a4327432427142314031748064a963b843b882b6b48380738653a25343a24382a37263728732a6326532a43242714231403174807130321063b843b882b6b375748380738653a2538253805343a2a37263728732653242714231403153203120b41074107210321063b882b68653a2538253a3726372653240318230713053203120321063b843b880738753865365b0b37063703150632053203120321086ba53b731b7b073a853a6726572a372605265b0b3a03270532031207210a3726372a0726072b07132707120721053b7a8b572b571a5ba75b3a0))).map Grid.toRows)
private def box30328_28_gram32_run0 : Option (Grid 12) := box30328_28_gram32_run0Rows.map Grid.ofRows
private theorem box30328_28_gram32_run0_eq : (box30328_28_gram31_left.bind (run row30328Orientation.signs 32 0x716474a26172746276b16471427164a94276617474a274828732a632a4324271748064a963b882b642768073865374a2438261728732a6326532a4327432427142314031748064a963b843b882b6b48380738653a25343a24382a37263728732a6326532a43242714231403174807130321063b843b882b6b375748380738653a2538253805343a2a37263728732653242714231403153203120b41074107210321063b882b68653a2538253a3726372653240318230713053203120321063b843b880738753865365b0b37063703150632053203120321086ba53b731b7b073a853a6726572a372605265b0b3a03270532031207210a3726372a0726072b07132707120721053b7a8b572b571a5ba75b3a0)) = box30328_28_gram32_run0 := by decide +kernel

private def box30328_28_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram32_run0.bind (run row30328Orientation.signs 32 0x716474a26172746276b16471427164a94276617474a274828732a632a4324271748064a963b882b642768073865374a2438261728732a6326532a4327432427142314031748064a963b843b882b6b48380738653a25343a24382a37263728732a6326532a43242714231403174807130321063b843b882b6b375748380738653a2538253805343a2a37263728732653242714231403153203120b41074107210321063b882b68653a2538253a3726372653240318230713053203120321063b843b880738753865365b0b370637031506320))).map Grid.toRows)
private def box30328_28_gram32_run32 : Option (Grid 12) := box30328_28_gram32_run32Rows.map Grid.ofRows
private theorem box30328_28_gram32_run32_eq : (box30328_28_gram32_run0.bind (run row30328Orientation.signs 32 0x716474a26172746276b16471427164a94276617474a274828732a632a4324271748064a963b882b642768073865374a2438261728732a6326532a4327432427142314031748064a963b843b882b6b48380738653a25343a24382a37263728732a6326532a43242714231403174807130321063b843b882b6b375748380738653a2538253805343a2a37263728732653242714231403153203120b41074107210321063b882b68653a2538253a3726372653240318230713053203120321063b843b880738753865365b0b370637031506320)) = box30328_28_gram32_run32 := by decide +kernel

private def box30328_28_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram32_run32.bind (run row30328Orientation.signs 32 0x716474a26172746276b16471427164a94276617474a274828732a632a4324271748064a963b882b642768073865374a2438261728732a6326532a4327432427142314031748064a963b843b882b6b48380738653a25343a24382a37263728732a6326532a43242714231403174807130321063b843b882b6b375748380738653a2538253805343a2a3726372873265324271))).map Grid.toRows)
private def box30328_28_gram32_run64 : Option (Grid 12) := box30328_28_gram32_run64Rows.map Grid.ofRows
private theorem box30328_28_gram32_run64_eq : (box30328_28_gram32_run32.bind (run row30328Orientation.signs 32 0x716474a26172746276b16471427164a94276617474a274828732a632a4324271748064a963b882b642768073865374a2438261728732a6326532a4327432427142314031748064a963b843b882b6b48380738653a25343a24382a37263728732a6326532a43242714231403174807130321063b843b882b6b375748380738653a2538253805343a2a3726372873265324271)) = box30328_28_gram32_run64 := by decide +kernel

private def box30328_28_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram32_run64.bind (run row30328Orientation.signs 32 0x716474a26172746276b16471427164a94276617474a274828732a632a4324271748064a963b882b642768073865374a2438261728732a6326532a4327432427142314031748064a963b843b882b6b4838073))).map Grid.toRows)
private def box30328_28_gram32_run96 : Option (Grid 12) := box30328_28_gram32_run96Rows.map Grid.ofRows
private theorem box30328_28_gram32_run96_eq : (box30328_28_gram32_run64.bind (run row30328Orientation.signs 32 0x716474a26172746276b16471427164a94276617474a274828732a632a4324271748064a963b882b642768073865374a2438261728732a6326532a4327432427142314031748064a963b843b882b6b4838073)) = box30328_28_gram32_run96 := by decide +kernel

private def box30328_28_gram32_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram32_run96.bind (run row30328Orientation.signs 9 0x716474a26172746276b16471427164a94276))).map Grid.toRows)
private def box30328_28_gram32_run128 : Option (Grid 12) := box30328_28_gram32_run128Rows.map Grid.ofRows
private theorem box30328_28_gram32_run128_eq : (box30328_28_gram32_run96.bind (run row30328Orientation.signs 9 0x716474a26172746276b16471427164a94276)) = box30328_28_gram32_run128 := by decide +kernel

private theorem box30328_28_gram32_run : box30328_28_gram31_left.bind (run row30328Orientation.signs 137 0x716474a26172746276b16471427164a94276617474a274828732a632a4324271748064a963b882b642768073865374a2438261728732a6326532a4327432427142314031748064a963b843b882b6b48380738653a25343a24382a37263728732a6326532a43242714231403174807130321063b843b882b6b375748380738653a2538253805343a2a37263728732653242714231403153203120b41074107210321063b882b68653a2538253a3726372653240318230713053203120321063b843b880738753865365b0b37063703150632053203120321086ba53b731b7b073a853a6726572a372605265b0b3a03270532031207210a3726372a0726072b07132707120721053b7a8b572b571a5ba75b3a0) = box30328_28_gram32_run128 :=
  run_from_eq row30328Orientation.signs 32 105 0x716474a26172746276b16471427164a94276617474a274828732a632a4324271748064a963b882b642768073865374a2438261728732a6326532a4327432427142314031748064a963b843b882b6b48380738653a25343a24382a37263728732a6326532a43242714231403174807130321063b843b882b6b375748380738653a2538253805343a2a37263728732653242714231403153203120b41074107210321063b882b68653a2538253a3726372653240318230713053203120321063b843b880738753865365b0b37063703150632053203120321086ba53b731b7b073a853a6726572a372605265b0b3a03270532031207210a3726372a0726072b07132707120721053b7a8b572b571a5ba75b3a0 box30328_28_gram32_run0_eq (run_from_eq row30328Orientation.signs 32 73 0x716474a26172746276b16471427164a94276617474a274828732a632a4324271748064a963b882b642768073865374a2438261728732a6326532a4327432427142314031748064a963b843b882b6b48380738653a25343a24382a37263728732a6326532a43242714231403174807130321063b843b882b6b375748380738653a2538253805343a2a37263728732653242714231403153203120b41074107210321063b882b68653a2538253a3726372653240318230713053203120321063b843b880738753865365b0b370637031506320 box30328_28_gram32_run32_eq (run_from_eq row30328Orientation.signs 32 41 0x716474a26172746276b16471427164a94276617474a274828732a632a4324271748064a963b882b642768073865374a2438261728732a6326532a4327432427142314031748064a963b843b882b6b48380738653a25343a24382a37263728732a6326532a43242714231403174807130321063b843b882b6b375748380738653a2538253805343a2a3726372873265324271 box30328_28_gram32_run64_eq (run_from_eq row30328Orientation.signs 32 9 0x716474a26172746276b16471427164a94276617474a274828732a632a4324271748064a963b882b642768073865374a2438261728732a6326532a4327432427142314031748064a963b843b882b6b4838073 box30328_28_gram32_run96_eq (box30328_28_gram32_run128_eq))))

def box30328_28_gram32 : Tree 12 := .close 137 0x716474a26172746276b16471427164a94276617474a274828732a632a4324271748064a963b882b642768073865374a2438261728732a6326532a4327432427142314031748064a963b843b882b6b48380738653a25343a24382a37263728732a6326532a43242714231403174807130321063b843b882b6b375748380738653a2538253805343a2a37263728732653242714231403153203120b41074107210321063b882b68653a2538253a3726372653240318230713053203120321063b843b880738753865365b0b37063703150632053203120321086ba53b731b7b073a853a6726572a372605265b0b3a03270532031207210a3726372a0726072b07132707120721053b7a8b572b571a5ba75b3a0
private theorem box30328_28_gram32_checked : box30328_28_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram31_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram32_run (by decide +kernel)

private def box30328_28_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram31_right.bind (run row30328Orientation.signs 1 0xa075))).map Grid.toRows)
private def box30328_28_gram33_run0 : Option (Grid 12) := box30328_28_gram33_run0Rows.map Grid.ofRows
private theorem box30328_28_gram33_run0_eq : (box30328_28_gram31_right.bind (run row30328Orientation.signs 1 0xa075)) = box30328_28_gram33_run0 := by decide +kernel

private theorem box30328_28_gram33_run : box30328_28_gram31_right.bind (run row30328Orientation.signs 1 0xa075) = box30328_28_gram33_run0 :=
  box30328_28_gram33_run0_eq

def box30328_28_gram33 : Tree 12 := .close 1 0xa075
private theorem box30328_28_gram33_checked : box30328_28_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram31_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram33_run (by decide +kernel)

def box30328_28_gram31 : Tree 12 := .split 35 0xa051a120b210a072b052b071b210721071a5b071a051a1207120721071a5a072a120721071a5b073a072a051b3a0a370a12071207210b073b3a2a372a0723270723071207210 5 7 (-199090701332286) box30328_28_gram32 box30328_28_gram33
private theorem box30328_28_gram31_checked : box30328_28_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram29_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram31_run box30328_28_gram31_left_eq box30328_28_gram31_right_eq box30328_28_gram32_checked box30328_28_gram33_checked

def box30328_28_gram29 : Tree 12 := .split 4 0xb0524251a0512150 0 7 (85142843986937) box30328_28_gram30 box30328_28_gram31
private theorem box30328_28_gram29_checked : box30328_28_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram25_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram29_run box30328_28_gram29_left_eq box30328_28_gram29_right_eq box30328_28_gram30_checked box30328_28_gram31_checked

def box30328_28_gram25 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (85142843986937) box30328_28_gram26 box30328_28_gram29
private theorem box30328_28_gram25_checked : box30328_28_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram24_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram25_run box30328_28_gram25_left_eq box30328_28_gram25_right_eq box30328_28_gram26_checked box30328_28_gram29_checked

private def box30328_28_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram24_right.bind (run row30328Orientation.signs 13 0xa075a072a051a1b772b5b2717120721071a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram34_run0 : Option (Grid 12) := box30328_28_gram34_run0Rows.map Grid.ofRows
private theorem box30328_28_gram34_run0_eq : (box30328_28_gram24_right.bind (run row30328Orientation.signs 13 0xa075a072a051a1b772b5b2717120721071a572b5a1b5b2a5ba75)) = box30328_28_gram34_run0 := by decide +kernel

private theorem box30328_28_gram34_run : box30328_28_gram24_right.bind (run row30328Orientation.signs 13 0xa075a072a051a1b772b5b2717120721071a572b5a1b5b2a5ba75) = box30328_28_gram34_run0 :=
  box30328_28_gram34_run0_eq

def box30328_28_gram34 : Tree 12 := .close 13 0xa075a072a051a1b772b5b2717120721071a572b5a1b5b2a5ba75
private theorem box30328_28_gram34_checked : box30328_28_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram24_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram34_run (by decide +kernel)

def box30328_28_gram24 : Tree 12 := .split 0 0x0 5 7 (-189036698875532) box30328_28_gram25 box30328_28_gram34
theorem box30328_28_gram24_checked : box30328_28_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram23_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram24_run box30328_28_gram24_left_eq box30328_28_gram24_right_eq box30328_28_gram25_checked box30328_28_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
