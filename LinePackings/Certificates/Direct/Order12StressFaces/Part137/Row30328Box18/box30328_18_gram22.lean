module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram10_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
private def box30328_18_gram22_run0 : Option (Grid 12) := box30328_18_gram22_run0Rows.map Grid.ofRows
private theorem box30328_18_gram22_run0_eq : (box30328_18_gram10_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_18_gram22_run0 := by decide +kernel

private theorem box30328_18_gram22_run : box30328_18_gram10_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_18_gram22_run0 :=
  box30328_18_gram22_run0_eq

private def box30328_18_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram22_run0 0 0 0 7 (92309950884086) false).map Grid.toRows)
private def box30328_18_gram22_left : Option (Grid 12) := box30328_18_gram22_leftRows.map Grid.ofRows
private theorem box30328_18_gram22_left_eq : splitChild? row30328Orientation.signs box30328_18_gram22_run0 0 0 0 7 (92309950884086) false = box30328_18_gram22_left := by decide +kernel

private def box30328_18_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram22_run0 0 0 0 7 (92309950884086) true).map Grid.toRows)
private def box30328_18_gram22_right : Option (Grid 12) := box30328_18_gram22_rightRows.map Grid.ofRows
private theorem box30328_18_gram22_right_eq : splitChild? row30328Orientation.signs box30328_18_gram22_run0 0 0 0 7 (92309950884086) true = box30328_18_gram22_right := by decide +kernel

private theorem box30328_18_gram23_run : box30328_18_gram22_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram22_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram22_left

private def box30328_18_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram22_left 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram23_left : Option (Grid 12) := box30328_18_gram23_leftRows.map Grid.ofRows
private theorem box30328_18_gram23_left_eq : splitChild? row30328Orientation.signs box30328_18_gram22_left 0 0 5 7 (-185923450892641) false = box30328_18_gram23_left := by decide +kernel

private def box30328_18_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram22_left 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram23_right : Option (Grid 12) := box30328_18_gram23_rightRows.map Grid.ofRows
private theorem box30328_18_gram23_right_eq : splitChild? row30328Orientation.signs box30328_18_gram22_left 0 0 5 7 (-185923450892641) true = box30328_18_gram23_right := by decide +kernel

private def box30328_18_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram23_left.bind (run row30328Orientation.signs 32 0x43b8b370321053b731b7b3a0a372a0726072b07132a0712072b5b073a372a072b052b271b3a0a3703270721072b571a5b073b3a2b271a051a3703270a120721071a5a0727120a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram24_run0 : Option (Grid 12) := box30328_18_gram24_run0Rows.map Grid.ofRows
private theorem box30328_18_gram24_run0_eq : (box30328_18_gram23_left.bind (run row30328Orientation.signs 32 0x43b8b370321053b731b7b3a0a372a0726072b07132a0712072b5b073a372a072b052b271b3a0a3703270721072b571a5b073b3a2b271a051a3703270a120721071a5a0727120a8b572b5a1b5b2a5ba75)) = box30328_18_gram24_run0 := by decide +kernel

private def box30328_18_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram24_run0.bind (run row30328Orientation.signs 8 0x43b8b370321053b731b7b3a0a372a072))).map Grid.toRows)
private def box30328_18_gram24_run32 : Option (Grid 12) := box30328_18_gram24_run32Rows.map Grid.ofRows
private theorem box30328_18_gram24_run32_eq : (box30328_18_gram24_run0.bind (run row30328Orientation.signs 8 0x43b8b370321053b731b7b3a0a372a072)) = box30328_18_gram24_run32 := by decide +kernel

private theorem box30328_18_gram24_run : box30328_18_gram23_left.bind (run row30328Orientation.signs 40 0x43b8b370321053b731b7b3a0a372a0726072b07132a0712072b5b073a372a072b052b271b3a0a3703270721072b571a5b073b3a2b271a051a3703270a120721071a5a0727120a8b572b5a1b5b2a5ba75) = box30328_18_gram24_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x43b8b370321053b731b7b3a0a372a0726072b07132a0712072b5b073a372a072b052b271b3a0a3703270721072b571a5b073b3a2b271a051a3703270a120721071a5a0727120a8b572b5a1b5b2a5ba75 box30328_18_gram24_run0_eq (box30328_18_gram24_run32_eq)

private def box30328_18_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram24_run32 0 0 0 5 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram24_left : Option (Grid 12) := box30328_18_gram24_leftRows.map Grid.ofRows
private theorem box30328_18_gram24_left_eq : splitChild? row30328Orientation.signs box30328_18_gram24_run32 0 0 0 5 (103808708221115) false = box30328_18_gram24_left := by decide +kernel

private def box30328_18_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram24_run32 0 0 0 5 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram24_right : Option (Grid 12) := box30328_18_gram24_rightRows.map Grid.ofRows
private theorem box30328_18_gram24_right_eq : splitChild? row30328Orientation.signs box30328_18_gram24_run32 0 0 0 5 (103808708221115) true = box30328_18_gram24_right := by decide +kernel

private def box30328_18_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram24_left.bind (run row30328Orientation.signs 32 0x634164a963b843b8b486865343a2a37263726172b352a6326532a43242716431532074107210321063b843b88653a253a37263726172b3524231403165b0532071203120721032104251315021505320))).map Grid.toRows)
private def box30328_18_gram25_run0 : Option (Grid 12) := box30328_18_gram25_run0Rows.map Grid.ofRows
private theorem box30328_18_gram25_run0_eq : (box30328_18_gram24_left.bind (run row30328Orientation.signs 32 0x634164a963b843b8b486865343a2a37263726172b352a6326532a43242716431532074107210321063b843b88653a253a37263726172b3524231403165b0532071203120721032104251315021505320)) = box30328_18_gram25_run0 := by decide +kernel

private def box30328_18_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram25_run0.bind (run row30328Orientation.signs 8 0x634164a963b843b8b486865343a2a372))).map Grid.toRows)
private def box30328_18_gram25_run32 : Option (Grid 12) := box30328_18_gram25_run32Rows.map Grid.ofRows
private theorem box30328_18_gram25_run32_eq : (box30328_18_gram25_run0.bind (run row30328Orientation.signs 8 0x634164a963b843b8b486865343a2a372)) = box30328_18_gram25_run32 := by decide +kernel

private theorem box30328_18_gram25_run : box30328_18_gram24_left.bind (run row30328Orientation.signs 40 0x634164a963b843b8b486865343a2a37263726172b352a6326532a43242716431532074107210321063b843b88653a253a37263726172b3524231403165b0532071203120721032104251315021505320) = box30328_18_gram25_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x634164a963b843b8b486865343a2a37263726172b352a6326532a43242716431532074107210321063b843b88653a253a37263726172b3524231403165b0532071203120721032104251315021505320 box30328_18_gram25_run0_eq (box30328_18_gram25_run32_eq)

def box30328_18_gram25 : Tree 12 := .close 40 0x634164a963b843b8b486865343a2a37263726172b352a6326532a43242716431532074107210321063b843b88653a253a37263726172b3524231403165b0532071203120721032104251315021505320
private theorem box30328_18_gram25_checked : box30328_18_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram24_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram25_run (by decide +kernel)

private def box30328_18_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram24_right.bind (run row30328Orientation.signs 32 0x643243616341423164a963b842b6b4868653a4825382438263726172a832a63276328532653242716431423164a963b843b86587b486827674838653a2538253a3728732a6326532a432643164a963b882b6a8538653a253a3726372a4324231a6b065b0ba70b25053204210321086ba43b8a853a37261726072b0714031a6b0b370317053207120312072103210b052a0512150))).map Grid.toRows)
private def box30328_18_gram26_run0 : Option (Grid 12) := box30328_18_gram26_run0Rows.map Grid.ofRows
private theorem box30328_18_gram26_run0_eq : (box30328_18_gram24_right.bind (run row30328Orientation.signs 32 0x643243616341423164a963b842b6b4868653a4825382438263726172a832a63276328532653242716431423164a963b843b86587b486827674838653a2538253a3728732a6326532a432643164a963b882b6a8538653a253a3726372a4324231a6b065b0ba70b25053204210321086ba43b8a853a37261726072b0714031a6b0b370317053207120312072103210b052a0512150)) = box30328_18_gram26_run0 := by decide +kernel

private def box30328_18_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram26_run0.bind (run row30328Orientation.signs 32 0x643243616341423164a963b842b6b4868653a4825382438263726172a832a63276328532653242716431423164a963b843b86587b486827674838653a2538253a3728732a6326532a432643164a963b882b6a853))).map Grid.toRows)
private def box30328_18_gram26_run32 : Option (Grid 12) := box30328_18_gram26_run32Rows.map Grid.ofRows
private theorem box30328_18_gram26_run32_eq : (box30328_18_gram26_run0.bind (run row30328Orientation.signs 32 0x643243616341423164a963b842b6b4868653a4825382438263726172a832a63276328532653242716431423164a963b843b86587b486827674838653a2538253a3728732a6326532a432643164a963b882b6a853)) = box30328_18_gram26_run32 := by decide +kernel

private def box30328_18_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram26_run32.bind (run row30328Orientation.signs 10 0x643243616341423164a963b842b6b4868653a482))).map Grid.toRows)
private def box30328_18_gram26_run64 : Option (Grid 12) := box30328_18_gram26_run64Rows.map Grid.ofRows
private theorem box30328_18_gram26_run64_eq : (box30328_18_gram26_run32.bind (run row30328Orientation.signs 10 0x643243616341423164a963b842b6b4868653a482)) = box30328_18_gram26_run64 := by decide +kernel

private theorem box30328_18_gram26_run : box30328_18_gram24_right.bind (run row30328Orientation.signs 74 0x643243616341423164a963b842b6b4868653a4825382438263726172a832a63276328532653242716431423164a963b843b86587b486827674838653a2538253a3728732a6326532a432643164a963b882b6a8538653a253a3726372a4324231a6b065b0ba70b25053204210321086ba43b8a853a37261726072b0714031a6b0b370317053207120312072103210b052a0512150) = box30328_18_gram26_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x643243616341423164a963b842b6b4868653a4825382438263726172a832a63276328532653242716431423164a963b843b86587b486827674838653a2538253a3728732a6326532a432643164a963b882b6a8538653a253a3726372a4324231a6b065b0ba70b25053204210321086ba43b8a853a37261726072b0714031a6b0b370317053207120312072103210b052a0512150 box30328_18_gram26_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x643243616341423164a963b842b6b4868653a4825382438263726172a832a63276328532653242716431423164a963b843b86587b486827674838653a2538253a3728732a6326532a432643164a963b882b6a853 box30328_18_gram26_run32_eq (box30328_18_gram26_run64_eq))

def box30328_18_gram26 : Tree 12 := .close 74 0x643243616341423164a963b842b6b4868653a4825382438263726172a832a63276328532653242716431423164a963b843b86587b486827674838653a2538253a3728732a6326532a432643164a963b882b6a8538653a253a3726372a4324231a6b065b0ba70b25053204210321086ba43b8a853a37261726072b0714031a6b0b370317053207120312072103210b052a0512150
private theorem box30328_18_gram26_checked : box30328_18_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram24_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram26_run (by decide +kernel)

def box30328_18_gram24 : Tree 12 := .split 40 0x43b8b370321053b731b7b3a0a372a0726072b07132a0712072b5b073a372a072b052b271b3a0a3703270721072b571a5b073b3a2b271a051a3703270a120721071a5a0727120a8b572b5a1b5b2a5ba75 0 5 (103808708221115) box30328_18_gram25 box30328_18_gram26
private theorem box30328_18_gram24_checked : box30328_18_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram23_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram24_run box30328_18_gram24_left_eq box30328_18_gram24_right_eq box30328_18_gram25_checked box30328_18_gram26_checked

private def box30328_18_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram23_right.bind (run row30328Orientation.signs 13 0x70a5a075a072a051a1207210a0b7b0a772b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_18_gram27_run0 : Option (Grid 12) := box30328_18_gram27_run0Rows.map Grid.ofRows
private theorem box30328_18_gram27_run0_eq : (box30328_18_gram23_right.bind (run row30328Orientation.signs 13 0x70a5a075a072a051a1207210a0b7b0a772b5a0b5b2a571a5ba75)) = box30328_18_gram27_run0 := by decide +kernel

private theorem box30328_18_gram27_run : box30328_18_gram23_right.bind (run row30328Orientation.signs 13 0x70a5a075a072a051a1207210a0b7b0a772b5a0b5b2a571a5ba75) = box30328_18_gram27_run0 :=
  box30328_18_gram27_run0_eq

def box30328_18_gram27 : Tree 12 := .close 13 0x70a5a075a072a051a1207210a0b7b0a772b5a0b5b2a571a5ba75
private theorem box30328_18_gram27_checked : box30328_18_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram23_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram27_run (by decide +kernel)

def box30328_18_gram23 : Tree 12 := .split 0 0x0 5 7 (-185923450892641) box30328_18_gram24 box30328_18_gram27
private theorem box30328_18_gram23_checked : box30328_18_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram22_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram23_run box30328_18_gram23_left_eq box30328_18_gram23_right_eq box30328_18_gram24_checked box30328_18_gram27_checked

private def box30328_18_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram22_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_18_gram28_run0 : Option (Grid 12) := box30328_18_gram28_run0Rows.map Grid.ofRows
private theorem box30328_18_gram28_run0_eq : (box30328_18_gram22_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_18_gram28_run0 := by decide +kernel

private theorem box30328_18_gram28_run : box30328_18_gram22_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_18_gram28_run0 :=
  box30328_18_gram28_run0_eq

private def box30328_18_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram28_run0 0 0 5 7 (-185923450892641) false).map Grid.toRows)
private def box30328_18_gram28_left : Option (Grid 12) := box30328_18_gram28_leftRows.map Grid.ofRows
private theorem box30328_18_gram28_left_eq : splitChild? row30328Orientation.signs box30328_18_gram28_run0 0 0 5 7 (-185923450892641) false = box30328_18_gram28_left := by decide +kernel

private def box30328_18_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram28_run0 0 0 5 7 (-185923450892641) true).map Grid.toRows)
private def box30328_18_gram28_right : Option (Grid 12) := box30328_18_gram28_rightRows.map Grid.ofRows
private theorem box30328_18_gram28_right_eq : splitChild? row30328Orientation.signs box30328_18_gram28_run0 0 0 5 7 (-185923450892641) true = box30328_18_gram28_right := by decide +kernel

private def box30328_18_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram28_left.bind (run row30328Orientation.signs 5 0x71a5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_18_gram29_run0 : Option (Grid 12) := box30328_18_gram29_run0Rows.map Grid.ofRows
private theorem box30328_18_gram29_run0_eq : (box30328_18_gram28_left.bind (run row30328Orientation.signs 5 0x71a5a1b5b2a572a5ba75)) = box30328_18_gram29_run0 := by decide +kernel

private theorem box30328_18_gram29_run : box30328_18_gram28_left.bind (run row30328Orientation.signs 5 0x71a5a1b5b2a572a5ba75) = box30328_18_gram29_run0 :=
  box30328_18_gram29_run0_eq

private def box30328_18_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram29_run0 0 0 0 5 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram29_left : Option (Grid 12) := box30328_18_gram29_leftRows.map Grid.ofRows
private theorem box30328_18_gram29_left_eq : splitChild? row30328Orientation.signs box30328_18_gram29_run0 0 0 0 5 (103808708221115) false = box30328_18_gram29_left := by decide +kernel

private def box30328_18_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram29_run0 0 0 0 5 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram29_right : Option (Grid 12) := box30328_18_gram29_rightRows.map Grid.ofRows
private theorem box30328_18_gram29_right_eq : splitChild? row30328Orientation.signs box30328_18_gram29_run0 0 0 0 5 (103808708221115) true = box30328_18_gram29_right := by decide +kernel

private def box30328_18_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram29_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150))).map Grid.toRows)
private def box30328_18_gram30_run0 : Option (Grid 12) := box30328_18_gram30_run0Rows.map Grid.ofRows
private theorem box30328_18_gram30_run0_eq : (box30328_18_gram29_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150)) = box30328_18_gram30_run0 := by decide +kernel

private theorem box30328_18_gram30_run : box30328_18_gram29_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150) = box30328_18_gram30_run0 :=
  box30328_18_gram30_run0_eq

private def box30328_18_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram30_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram30_left : Option (Grid 12) := box30328_18_gram30_leftRows.map Grid.ofRows
private theorem box30328_18_gram30_left_eq : splitChild? row30328Orientation.signs box30328_18_gram30_run0 0 0 0 7 (103808708221115) false = box30328_18_gram30_left := by decide +kernel

private def box30328_18_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram30_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram30_right : Option (Grid 12) := box30328_18_gram30_rightRows.map Grid.ofRows
private theorem box30328_18_gram30_right_eq : splitChild? row30328Orientation.signs box30328_18_gram30_run0 0 0 0 7 (103808708221115) true = box30328_18_gram30_right := by decide +kernel

private def box30328_18_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram30_left.bind (run row30328Orientation.signs 32 0x634164a963b8865343a24382a3726152a6326532a4324271423171303120741063b882b665838653a2538253a372637240317130632053207210321043b8605265b0b370b250315082305320321053b731b7b073b3a03120b073b3a2a372a0726072b052b271327071207210))).map Grid.toRows)
private def box30328_18_gram31_run0 : Option (Grid 12) := box30328_18_gram31_run0Rows.map Grid.ofRows
private theorem box30328_18_gram31_run0_eq : (box30328_18_gram30_left.bind (run row30328Orientation.signs 32 0x634164a963b8865343a24382a3726152a6326532a4324271423171303120741063b882b665838653a2538253a372637240317130632053207210321043b8605265b0b370b250315082305320321053b731b7b073b3a03120b073b3a2a372a0726072b052b271327071207210)) = box30328_18_gram31_run0 := by decide +kernel

private def box30328_18_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram31_run0.bind (run row30328Orientation.signs 22 0x634164a963b8865343a24382a3726152a6326532a4324271423171303120741063b882b665838653a2538253))).map Grid.toRows)
private def box30328_18_gram31_run32 : Option (Grid 12) := box30328_18_gram31_run32Rows.map Grid.ofRows
private theorem box30328_18_gram31_run32_eq : (box30328_18_gram31_run0.bind (run row30328Orientation.signs 22 0x634164a963b8865343a24382a3726152a6326532a4324271423171303120741063b882b665838653a2538253)) = box30328_18_gram31_run32 := by decide +kernel

private theorem box30328_18_gram31_run : box30328_18_gram30_left.bind (run row30328Orientation.signs 54 0x634164a963b8865343a24382a3726152a6326532a4324271423171303120741063b882b665838653a2538253a372637240317130632053207210321043b8605265b0b370b250315082305320321053b731b7b073b3a03120b073b3a2a372a0726072b052b271327071207210) = box30328_18_gram31_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x634164a963b8865343a24382a3726152a6326532a4324271423171303120741063b882b665838653a2538253a372637240317130632053207210321043b8605265b0b370b250315082305320321053b731b7b073b3a03120b073b3a2a372a0726072b052b271327071207210 box30328_18_gram31_run0_eq (box30328_18_gram31_run32_eq)

def box30328_18_gram31 : Tree 12 := .close 54 0x634164a963b8865343a24382a3726152a6326532a4324271423171303120741063b882b665838653a2538253a372637240317130632053207210321043b8605265b0b370b250315082305320321053b731b7b073b3a03120b073b3a2a372a0726072b052b271327071207210
private theorem box30328_18_gram31_checked : box30328_18_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram30_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram31_run (by decide +kernel)

private def box30328_18_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram30_right.bind (run row30328Orientation.signs 32 0x327672b56385b26565838563867263728732763265325320321063b882b672b5865382536372635265b08650b250315082305320321053b731b772b571a5b0736072b3a0a12071203120b210b0738073b3a26572a372a07232707230))).map Grid.toRows)
private def box30328_18_gram32_run0 : Option (Grid 12) := box30328_18_gram32_run0Rows.map Grid.ofRows
private theorem box30328_18_gram32_run0_eq : (box30328_18_gram30_right.bind (run row30328Orientation.signs 32 0x327672b56385b26565838563867263728732763265325320321063b882b672b5865382536372635265b08650b250315082305320321053b731b772b571a5b0736072b3a0a12071203120b210b0738073b3a26572a372a07232707230)) = box30328_18_gram32_run0 := by decide +kernel

private def box30328_18_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram32_run0.bind (run row30328Orientation.signs 14 0x327672b56385b26565838563867263728732763265325320321063b8))).map Grid.toRows)
private def box30328_18_gram32_run32 : Option (Grid 12) := box30328_18_gram32_run32Rows.map Grid.ofRows
private theorem box30328_18_gram32_run32_eq : (box30328_18_gram32_run0.bind (run row30328Orientation.signs 14 0x327672b56385b26565838563867263728732763265325320321063b8)) = box30328_18_gram32_run32 := by decide +kernel

private theorem box30328_18_gram32_run : box30328_18_gram30_right.bind (run row30328Orientation.signs 46 0x327672b56385b26565838563867263728732763265325320321063b882b672b5865382536372635265b08650b250315082305320321053b731b772b571a5b0736072b3a0a12071203120b210b0738073b3a26572a372a07232707230) = box30328_18_gram32_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x327672b56385b26565838563867263728732763265325320321063b882b672b5865382536372635265b08650b250315082305320321053b731b772b571a5b0736072b3a0a12071203120b210b0738073b3a26572a372a07232707230 box30328_18_gram32_run0_eq (box30328_18_gram32_run32_eq)

def box30328_18_gram32 : Tree 12 := .close 46 0x327672b56385b26565838563867263728732763265325320321063b882b672b5865382536372635265b08650b250315082305320321053b731b772b571a5b0736072b3a0a12071203120b210b0738073b3a26572a372a07232707230
private theorem box30328_18_gram32_checked : box30328_18_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram30_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram32_run (by decide +kernel)

def box30328_18_gram30 : Tree 12 := .split 4 0xb0524251a0512150 0 7 (103808708221115) box30328_18_gram31 box30328_18_gram32
private theorem box30328_18_gram30_checked : box30328_18_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram29_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram30_run box30328_18_gram30_left_eq box30328_18_gram30_right_eq box30328_18_gram31_checked box30328_18_gram32_checked

private def box30328_18_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram29_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
private def box30328_18_gram33_run0 : Option (Grid 12) := box30328_18_gram33_run0Rows.map Grid.ofRows
private theorem box30328_18_gram33_run0_eq : (box30328_18_gram29_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_18_gram33_run0 := by decide +kernel

private theorem box30328_18_gram33_run : box30328_18_gram29_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_18_gram33_run0 :=
  box30328_18_gram33_run0_eq

private def box30328_18_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram33_run0 0 0 0 7 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram33_left : Option (Grid 12) := box30328_18_gram33_leftRows.map Grid.ofRows
private theorem box30328_18_gram33_left_eq : splitChild? row30328Orientation.signs box30328_18_gram33_run0 0 0 0 7 (103808708221115) false = box30328_18_gram33_left := by decide +kernel

private def box30328_18_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram33_run0 0 0 0 7 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram33_right : Option (Grid 12) := box30328_18_gram33_rightRows.map Grid.ofRows
private theorem box30328_18_gram33_right_eq : splitChild? row30328Orientation.signs box30328_18_gram33_run0 0 0 0 7 (103808708221115) true = box30328_18_gram33_right := by decide +kernel

private def box30328_18_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram33_left.bind (run row30328Orientation.signs 32 0x42a3426343824271643164a963b88276748386538732a6326532a43263b843b882b68653a253a3726372617272a08650b41063b886738073a253a372637287328253423165b08230713053204210321087b34031317043b853b731b7b073b370b073a0726072b052a051b3a0b210721071a5b073b3a2a372a172a072327071207210))).map Grid.toRows)
private def box30328_18_gram34_run0 : Option (Grid 12) := box30328_18_gram34_run0Rows.map Grid.ofRows
private theorem box30328_18_gram34_run0_eq : (box30328_18_gram33_left.bind (run row30328Orientation.signs 32 0x42a3426343824271643164a963b88276748386538732a6326532a43263b843b882b68653a253a3726372617272a08650b41063b886738073a253a372637287328253423165b08230713053204210321087b34031317043b853b731b7b073b370b073a0726072b052a051b3a0b210721071a5b073b3a2a372a172a072327071207210)) = box30328_18_gram34_run0 := by decide +kernel

private def box30328_18_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram34_run0.bind (run row30328Orientation.signs 32 0x42a3426343824271643164a963b88276748386538732a6326532a43263b843b882b68653a253a3726372617272a08650b41063b886738073a253a372637287328253))).map Grid.toRows)
private def box30328_18_gram34_run32 : Option (Grid 12) := box30328_18_gram34_run32Rows.map Grid.ofRows
private theorem box30328_18_gram34_run32_eq : (box30328_18_gram34_run0.bind (run row30328Orientation.signs 32 0x42a3426343824271643164a963b88276748386538732a6326532a43263b843b882b68653a253a3726372617272a08650b41063b886738073a253a372637287328253)) = box30328_18_gram34_run32 := by decide +kernel

private def box30328_18_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram34_run32.bind (run row30328Orientation.signs 1 0x42a3))).map Grid.toRows)
private def box30328_18_gram34_run64 : Option (Grid 12) := box30328_18_gram34_run64Rows.map Grid.ofRows
private theorem box30328_18_gram34_run64_eq : (box30328_18_gram34_run32.bind (run row30328Orientation.signs 1 0x42a3)) = box30328_18_gram34_run64 := by decide +kernel

private theorem box30328_18_gram34_run : box30328_18_gram33_left.bind (run row30328Orientation.signs 65 0x42a3426343824271643164a963b88276748386538732a6326532a43263b843b882b68653a253a3726372617272a08650b41063b886738073a253a372637287328253423165b08230713053204210321087b34031317043b853b731b7b073b370b073a0726072b052a051b3a0b210721071a5b073b3a2a372a172a072327071207210) = box30328_18_gram34_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x42a3426343824271643164a963b88276748386538732a6326532a43263b843b882b68653a253a3726372617272a08650b41063b886738073a253a372637287328253423165b08230713053204210321087b34031317043b853b731b7b073b370b073a0726072b052a051b3a0b210721071a5b073b3a2a372a172a072327071207210 box30328_18_gram34_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x42a3426343824271643164a963b88276748386538732a6326532a43263b843b882b68653a253a3726372617272a08650b41063b886738073a253a372637287328253 box30328_18_gram34_run32_eq (box30328_18_gram34_run64_eq))

def box30328_18_gram34 : Tree 12 := .close 65 0x42a3426343824271643164a963b88276748386538732a6326532a43263b843b882b68653a253a3726372617272a08650b41063b886738073a253a372637287328253423165b08230713053204210321087b34031317043b853b731b7b073b370b073a0726072b052a051b3a0b210721071a5b073b3a2a372a172a072327071207210
private theorem box30328_18_gram34_checked : box30328_18_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram33_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram34_run (by decide +kernel)

private def box30328_18_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram33_right.bind (run row30328Orientation.signs 32 0x6052658787656583607387326520321063b8827631a560738653a3726372873265b087305320321063b882b680b631a586536572a3726372607265b0865063205320321072b531a5a3726072605265b05320b210321053b731b772b571a5b073b052b3a0a1207120b210b0738073b3a2a372a0726072327072507230))).map Grid.toRows)
private def box30328_18_gram35_run0 : Option (Grid 12) := box30328_18_gram35_run0Rows.map Grid.ofRows
private theorem box30328_18_gram35_run0_eq : (box30328_18_gram33_right.bind (run row30328Orientation.signs 32 0x6052658787656583607387326520321063b8827631a560738653a3726372873265b087305320321063b882b680b631a586536572a3726372607265b0865063205320321072b531a5a3726072605265b05320b210321053b731b772b571a5b073b052b3a0a1207120b210b0738073b3a2a372a0726072327072507230)) = box30328_18_gram35_run0 := by decide +kernel

private def box30328_18_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram35_run0.bind (run row30328Orientation.signs 30 0x6052658787656583607387326520321063b8827631a560738653a3726372873265b087305320321063b882b680b631a586536572a3726372607265b0))).map Grid.toRows)
private def box30328_18_gram35_run32 : Option (Grid 12) := box30328_18_gram35_run32Rows.map Grid.ofRows
private theorem box30328_18_gram35_run32_eq : (box30328_18_gram35_run0.bind (run row30328Orientation.signs 30 0x6052658787656583607387326520321063b8827631a560738653a3726372873265b087305320321063b882b680b631a586536572a3726372607265b0)) = box30328_18_gram35_run32 := by decide +kernel

private theorem box30328_18_gram35_run : box30328_18_gram33_right.bind (run row30328Orientation.signs 62 0x6052658787656583607387326520321063b8827631a560738653a3726372873265b087305320321063b882b680b631a586536572a3726372607265b0865063205320321072b531a5a3726072605265b05320b210321053b731b772b571a5b073b052b3a0a1207120b210b0738073b3a2a372a0726072327072507230) = box30328_18_gram35_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x6052658787656583607387326520321063b8827631a560738653a3726372873265b087305320321063b882b680b631a586536572a3726372607265b0865063205320321072b531a5a3726072605265b05320b210321053b731b772b571a5b073b052b3a0a1207120b210b0738073b3a2a372a0726072327072507230 box30328_18_gram35_run0_eq (box30328_18_gram35_run32_eq)

def box30328_18_gram35 : Tree 12 := .close 62 0x6052658787656583607387326520321063b8827631a560738653a3726372873265b087305320321063b882b680b631a586536572a3726372607265b0865063205320321072b531a5a3726072605265b05320b210321053b731b772b571a5b073b052b3a0a1207120b210b0738073b3a2a372a0726072327072507230
private theorem box30328_18_gram35_checked : box30328_18_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram33_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram35_run (by decide +kernel)

def box30328_18_gram33 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (103808708221115) box30328_18_gram34 box30328_18_gram35
private theorem box30328_18_gram33_checked : box30328_18_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram29_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram33_run box30328_18_gram33_left_eq box30328_18_gram33_right_eq box30328_18_gram34_checked box30328_18_gram35_checked

def box30328_18_gram29 : Tree 12 := .split 5 0x71a5a1b5b2a572a5ba75 0 5 (103808708221115) box30328_18_gram30 box30328_18_gram33
private theorem box30328_18_gram29_checked : box30328_18_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram28_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram29_run box30328_18_gram29_left_eq box30328_18_gram29_right_eq box30328_18_gram30_checked box30328_18_gram33_checked

private def box30328_18_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram28_right.bind (run row30328Orientation.signs 5 0x71a5a8b572b5a1b5ba75))).map Grid.toRows)
private def box30328_18_gram36_run0 : Option (Grid 12) := box30328_18_gram36_run0Rows.map Grid.ofRows
private theorem box30328_18_gram36_run0_eq : (box30328_18_gram28_right.bind (run row30328Orientation.signs 5 0x71a5a8b572b5a1b5ba75)) = box30328_18_gram36_run0 := by decide +kernel

private theorem box30328_18_gram36_run : box30328_18_gram28_right.bind (run row30328Orientation.signs 5 0x71a5a8b572b5a1b5ba75) = box30328_18_gram36_run0 :=
  box30328_18_gram36_run0_eq

private def box30328_18_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram36_run0 0 0 0 5 (103808708221115) false).map Grid.toRows)
private def box30328_18_gram36_left : Option (Grid 12) := box30328_18_gram36_leftRows.map Grid.ofRows
private theorem box30328_18_gram36_left_eq : splitChild? row30328Orientation.signs box30328_18_gram36_run0 0 0 0 5 (103808708221115) false = box30328_18_gram36_left := by decide +kernel

private def box30328_18_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram36_run0 0 0 0 5 (103808708221115) true).map Grid.toRows)
private def box30328_18_gram36_right : Option (Grid 12) := box30328_18_gram36_rightRows.map Grid.ofRows
private theorem box30328_18_gram36_right_eq : splitChild? row30328Orientation.signs box30328_18_gram36_run0 0 0 0 5 (103808708221115) true = box30328_18_gram36_right := by decide +kernel

private def box30328_18_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram36_left.bind (run row30328Orientation.signs 32 0xb075b0656583b0735073705363726072635265b086a05370a85053207210321053b7b073a8538053a672a072607231505320b310321053b731b772b571a5a175b271b071b3a07120721072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5b073b3a2a372a172a072b052b271a0513270721071a5a172712072102150))).map Grid.toRows)
private def box30328_18_gram37_run0 : Option (Grid 12) := box30328_18_gram37_run0Rows.map Grid.ofRows
private theorem box30328_18_gram37_run0_eq : (box30328_18_gram36_left.bind (run row30328Orientation.signs 32 0xb075b0656583b0735073705363726072635265b086a05370a85053207210321053b7b073a8538053a672a072607231505320b310321053b731b772b571a5a175b271b071b3a07120721072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5b073b3a2a372a172a072b052b271a0513270721071a5a172712072102150)) = box30328_18_gram37_run0 := by decide +kernel

private def box30328_18_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram37_run0.bind (run row30328Orientation.signs 32 0xb075b0656583b0735073705363726072635265b086a05370a85053207210321053b7b073a8538053a672a072607231505320b310321053b731b772b571a5a175b271b071b3a07120))).map Grid.toRows)
private def box30328_18_gram37_run32 : Option (Grid 12) := box30328_18_gram37_run32Rows.map Grid.ofRows
private theorem box30328_18_gram37_run32_eq : (box30328_18_gram37_run0.bind (run row30328Orientation.signs 32 0xb075b0656583b0735073705363726072635265b086a05370a85053207210321053b7b073a8538053a672a072607231505320b310321053b731b772b571a5a175b271b071b3a07120)) = box30328_18_gram37_run32 := by decide +kernel

private def box30328_18_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram37_run32.bind (run row30328Orientation.signs 4 0xb075b0656583b073))).map Grid.toRows)
private def box30328_18_gram37_run64 : Option (Grid 12) := box30328_18_gram37_run64Rows.map Grid.ofRows
private theorem box30328_18_gram37_run64_eq : (box30328_18_gram37_run32.bind (run row30328Orientation.signs 4 0xb075b0656583b073)) = box30328_18_gram37_run64 := by decide +kernel

private theorem box30328_18_gram37_run : box30328_18_gram36_left.bind (run row30328Orientation.signs 68 0xb075b0656583b0735073705363726072635265b086a05370a85053207210321053b7b073a8538053a672a072607231505320b310321053b731b772b571a5a175b271b071b3a07120721072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5b073b3a2a372a172a072b052b271a0513270721071a5a172712072102150) = box30328_18_gram37_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0xb075b0656583b0735073705363726072635265b086a05370a85053207210321053b7b073a8538053a672a072607231505320b310321053b731b772b571a5a175b271b071b3a07120721072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5b073b3a2a372a172a072b052b271a0513270721071a5a172712072102150 box30328_18_gram37_run0_eq (run_from_eq row30328Orientation.signs 32 4 0xb075b0656583b0735073705363726072635265b086a05370a85053207210321053b7b073a8538053a672a072607231505320b310321053b731b772b571a5a175b271b071b3a07120 box30328_18_gram37_run32_eq (box30328_18_gram37_run64_eq))

def box30328_18_gram37 : Tree 12 := .close 68 0xb075b0656583b0735073705363726072635265b086a05370a85053207210321053b7b073a8538053a672a072607231505320b310321053b731b772b571a5a175b271b071b3a07120721072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5b073b3a2a372a172a072b052b271a0513270721071a5a172712072102150
private theorem box30328_18_gram37_checked : box30328_18_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram36_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram37_run (by decide +kernel)

private def box30328_18_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram36_right.bind (run row30328Orientation.signs 32 0x768387536372876286b086a0321063b887a38673a853875382537253805363a2a6726372315082305320321053b7b073a253a37231505320b310321053b731b76072b3a07120721072b571a5b073a372a172a072b052b271a051b3a03270721072b571a5b073a372a172a072b052b271a051b3a0327071207210b0a772b571a5b3a2a372a172a072b052b271a05132707120721072b571a5a172b271721071a5a172721071a5a1727120312072102150))).map Grid.toRows)
private def box30328_18_gram38_run0 : Option (Grid 12) := box30328_18_gram38_run0Rows.map Grid.ofRows
private theorem box30328_18_gram38_run0_eq : (box30328_18_gram36_right.bind (run row30328Orientation.signs 32 0x768387536372876286b086a0321063b887a38673a853875382537253805363a2a6726372315082305320321053b7b073a253a37231505320b310321053b731b76072b3a07120721072b571a5b073a372a172a072b052b271a051b3a03270721072b571a5b073a372a172a072b052b271a051b3a0327071207210b0a772b571a5b3a2a372a172a072b052b271a05132707120721072b571a5a172b271721071a5a172721071a5a1727120312072102150)) = box30328_18_gram38_run0 := by decide +kernel

private def box30328_18_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram38_run0.bind (run row30328Orientation.signs 32 0x768387536372876286b086a0321063b887a38673a853875382537253805363a2a6726372315082305320321053b7b073a253a37231505320b310321053b731b76072b3a07120721072b571a5b073a372a172a072b052b271a051b3a03270721072b571a5b073a372a172a072b052b271))).map Grid.toRows)
private def box30328_18_gram38_run32 : Option (Grid 12) := box30328_18_gram38_run32Rows.map Grid.ofRows
private theorem box30328_18_gram38_run32_eq : (box30328_18_gram38_run0.bind (run row30328Orientation.signs 32 0x768387536372876286b086a0321063b887a38673a853875382537253805363a2a6726372315082305320321053b7b073a253a37231505320b310321053b731b76072b3a07120721072b571a5b073a372a172a072b052b271a051b3a03270721072b571a5b073a372a172a072b052b271)) = box30328_18_gram38_run32 := by decide +kernel

private def box30328_18_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram38_run32.bind (run row30328Orientation.signs 24 0x768387536372876286b086a0321063b887a38673a853875382537253805363a2a6726372315082305320321053b7b073))).map Grid.toRows)
private def box30328_18_gram38_run64 : Option (Grid 12) := box30328_18_gram38_run64Rows.map Grid.ofRows
private theorem box30328_18_gram38_run64_eq : (box30328_18_gram38_run32.bind (run row30328Orientation.signs 24 0x768387536372876286b086a0321063b887a38673a853875382537253805363a2a6726372315082305320321053b7b073)) = box30328_18_gram38_run64 := by decide +kernel

private theorem box30328_18_gram38_run : box30328_18_gram36_right.bind (run row30328Orientation.signs 88 0x768387536372876286b086a0321063b887a38673a853875382537253805363a2a6726372315082305320321053b7b073a253a37231505320b310321053b731b76072b3a07120721072b571a5b073a372a172a072b052b271a051b3a03270721072b571a5b073a372a172a072b052b271a051b3a0327071207210b0a772b571a5b3a2a372a172a072b052b271a05132707120721072b571a5a172b271721071a5a172721071a5a1727120312072102150) = box30328_18_gram38_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x768387536372876286b086a0321063b887a38673a853875382537253805363a2a6726372315082305320321053b7b073a253a37231505320b310321053b731b76072b3a07120721072b571a5b073a372a172a072b052b271a051b3a03270721072b571a5b073a372a172a072b052b271a051b3a0327071207210b0a772b571a5b3a2a372a172a072b052b271a05132707120721072b571a5a172b271721071a5a172721071a5a1727120312072102150 box30328_18_gram38_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x768387536372876286b086a0321063b887a38673a853875382537253805363a2a6726372315082305320321053b7b073a253a37231505320b310321053b731b76072b3a07120721072b571a5b073a372a172a072b052b271a051b3a03270721072b571a5b073a372a172a072b052b271 box30328_18_gram38_run32_eq (box30328_18_gram38_run64_eq))

def box30328_18_gram38 : Tree 12 := .close 88 0x768387536372876286b086a0321063b887a38673a853875382537253805363a2a6726372315082305320321053b7b073a253a37231505320b310321053b731b76072b3a07120721072b571a5b073a372a172a072b052b271a051b3a03270721072b571a5b073a372a172a072b052b271a051b3a0327071207210b0a772b571a5b3a2a372a172a072b052b271a05132707120721072b571a5a172b271721071a5a172721071a5a1727120312072102150
private theorem box30328_18_gram38_checked : box30328_18_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram36_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram38_run (by decide +kernel)

def box30328_18_gram36 : Tree 12 := .split 5 0x71a5a8b572b5a1b5ba75 0 5 (103808708221115) box30328_18_gram37 box30328_18_gram38
private theorem box30328_18_gram36_checked : box30328_18_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram28_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram36_run box30328_18_gram36_left_eq box30328_18_gram36_right_eq box30328_18_gram37_checked box30328_18_gram38_checked

def box30328_18_gram28 : Tree 12 := .split 2 0x80737230 5 7 (-185923450892641) box30328_18_gram29 box30328_18_gram36
private theorem box30328_18_gram28_checked : box30328_18_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram22_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram28_run box30328_18_gram28_left_eq box30328_18_gram28_right_eq box30328_18_gram29_checked box30328_18_gram36_checked

def box30328_18_gram22 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (92309950884086) box30328_18_gram23 box30328_18_gram28
theorem box30328_18_gram22_checked : box30328_18_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram10_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram22_run box30328_18_gram22_left_eq box30328_18_gram22_right_eq box30328_18_gram23_checked box30328_18_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
