module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram10_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_20_gram30_run0 : Option (Grid 12) := box30328_20_gram30_run0Rows.map Grid.ofRows
private theorem box30328_20_gram30_run0_eq : (box30328_20_gram10_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_20_gram30_run0 := by decide +kernel

private theorem box30328_20_gram30_run : box30328_20_gram10_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_20_gram30_run0 :=
  box30328_20_gram30_run0_eq

private def box30328_20_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram30_run0 0 0 0 7 (93128684350646) false).map Grid.toRows)
private def box30328_20_gram30_left : Option (Grid 12) := box30328_20_gram30_leftRows.map Grid.ofRows
private theorem box30328_20_gram30_left_eq : splitChild? row30328Orientation.signs box30328_20_gram30_run0 0 0 0 7 (93128684350646) false = box30328_20_gram30_left := by decide +kernel

private def box30328_20_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram30_run0 0 0 0 7 (93128684350646) true).map Grid.toRows)
private def box30328_20_gram30_right : Option (Grid 12) := box30328_20_gram30_rightRows.map Grid.ofRows
private theorem box30328_20_gram30_right_eq : splitChild? row30328Orientation.signs box30328_20_gram30_run0 0 0 0 7 (93128684350646) true = box30328_20_gram30_right := by decide +kernel

private theorem box30328_20_gram31_run : box30328_20_gram30_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram30_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram30_left

private def box30328_20_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram30_left 0 0 5 7 (-186531036850064) false).map Grid.toRows)
private def box30328_20_gram31_left : Option (Grid 12) := box30328_20_gram31_leftRows.map Grid.ofRows
private theorem box30328_20_gram31_left_eq : splitChild? row30328Orientation.signs box30328_20_gram30_left 0 0 5 7 (-186531036850064) false = box30328_20_gram31_left := by decide +kernel

private def box30328_20_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram30_left 0 0 5 7 (-186531036850064) true).map Grid.toRows)
private def box30328_20_gram31_right : Option (Grid 12) := box30328_20_gram31_rightRows.map Grid.ofRows
private theorem box30328_20_gram31_right_eq : splitChild? row30328Orientation.signs box30328_20_gram30_left 0 0 5 7 (-186531036850064) true = box30328_20_gram31_right := by decide +kernel

private def box30328_20_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram31_left.bind (run row30328Orientation.signs 32 0xb3a0a372321053b731b7b3a0a372321031b772b5a072b052b3a07120b21072b5a372b271b07132707120721072b571a5b073a072b052b271a051b3a0a370a120721071a5b073b3a2a072a051a3703270a120721071a5a072b052a0517120a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram32_run0 : Option (Grid 12) := box30328_20_gram32_run0Rows.map Grid.ofRows
private theorem box30328_20_gram32_run0_eq : (box30328_20_gram31_left.bind (run row30328Orientation.signs 32 0xb3a0a372321053b731b7b3a0a372321031b772b5a072b052b3a07120b21072b5a372b271b07132707120721072b571a5b073a072b052b271a051b3a0a370a120721071a5b073b3a2a072a051a3703270a120721071a5a072b052a0517120a8b572b5a1b5b2a5ba75)) = box30328_20_gram32_run0 := by decide +kernel

private def box30328_20_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram32_run0.bind (run row30328Orientation.signs 20 0xb3a0a372321053b731b7b3a0a372321031b772b5a072b052b3a07120b21072b5a372b271b0713270))).map Grid.toRows)
private def box30328_20_gram32_run32 : Option (Grid 12) := box30328_20_gram32_run32Rows.map Grid.ofRows
private theorem box30328_20_gram32_run32_eq : (box30328_20_gram32_run0.bind (run row30328Orientation.signs 20 0xb3a0a372321053b731b7b3a0a372321031b772b5a072b052b3a07120b21072b5a372b271b0713270)) = box30328_20_gram32_run32 := by decide +kernel

private theorem box30328_20_gram32_run : box30328_20_gram31_left.bind (run row30328Orientation.signs 52 0xb3a0a372321053b731b7b3a0a372321031b772b5a072b052b3a07120b21072b5a372b271b07132707120721072b571a5b073a072b052b271a051b3a0a370a120721071a5b073b3a2a072a051a3703270a120721071a5a072b052a0517120a8b572b5a1b5b2a5ba75) = box30328_20_gram32_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0xb3a0a372321053b731b7b3a0a372321031b772b5a072b052b3a07120b21072b5a372b271b07132707120721072b571a5b073a072b052b271a051b3a0a370a120721071a5b073b3a2a072a051a3703270a120721071a5a072b052a0517120a8b572b5a1b5b2a5ba75 box30328_20_gram32_run0_eq (box30328_20_gram32_run32_eq)

private def box30328_20_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram32_run32 0 0 0 5 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram32_left : Option (Grid 12) := box30328_20_gram32_leftRows.map Grid.ofRows
private theorem box30328_20_gram32_left_eq : splitChild? row30328Orientation.signs box30328_20_gram32_run32 0 0 0 5 (104582511931712) false = box30328_20_gram32_left := by decide +kernel

private def box30328_20_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram32_run32 0 0 0 5 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram32_right : Option (Grid 12) := box30328_20_gram32_rightRows.map Grid.ofRows
private theorem box30328_20_gram32_right_eq : splitChild? row30328Orientation.signs box30328_20_gram32_run32 0 0 0 5 (104582511931712) true = box30328_20_gram32_right := by decide +kernel

private def box30328_20_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram32_left.bind (run row30328Orientation.signs 32 0x4321431042a840a840b6a496b4868276a8949864a46342638053438286728052a8328732a63276326431423164a963b843b882768653a253825343a2a672a3726172a0728732a6326532a43242714231b4107410321063b882b68653a253a3726372403165b0532031207210321043b86072b071b370315053207120312072103210b05242512150))).map Grid.toRows)
private def box30328_20_gram33_run0 : Option (Grid 12) := box30328_20_gram33_run0Rows.map Grid.ofRows
private theorem box30328_20_gram33_run0_eq : (box30328_20_gram32_left.bind (run row30328Orientation.signs 32 0x4321431042a840a840b6a496b4868276a8949864a46342638053438286728052a8328732a63276326431423164a963b843b882768653a253825343a2a672a3726172a0728732a6326532a43242714231b4107410321063b882b68653a253a3726372403165b0532031207210321043b86072b071b370315053207120312072103210b05242512150)) = box30328_20_gram33_run0 := by decide +kernel

private def box30328_20_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram33_run0.bind (run row30328Orientation.signs 32 0x4321431042a840a840b6a496b4868276a8949864a46342638053438286728052a8328732a63276326431423164a963b843b882768653a253825343a2a672a3726172a0728732a632))).map Grid.toRows)
private def box30328_20_gram33_run32 : Option (Grid 12) := box30328_20_gram33_run32Rows.map Grid.ofRows
private theorem box30328_20_gram33_run32_eq : (box30328_20_gram33_run0.bind (run row30328Orientation.signs 32 0x4321431042a840a840b6a496b4868276a8949864a46342638053438286728052a8328732a63276326431423164a963b843b882768653a253825343a2a672a3726172a0728732a632)) = box30328_20_gram33_run32 := by decide +kernel

private def box30328_20_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram33_run32.bind (run row30328Orientation.signs 4 0x4321431042a840a8))).map Grid.toRows)
private def box30328_20_gram33_run64 : Option (Grid 12) := box30328_20_gram33_run64Rows.map Grid.ofRows
private theorem box30328_20_gram33_run64_eq : (box30328_20_gram33_run32.bind (run row30328Orientation.signs 4 0x4321431042a840a8)) = box30328_20_gram33_run64 := by decide +kernel

private theorem box30328_20_gram33_run : box30328_20_gram32_left.bind (run row30328Orientation.signs 68 0x4321431042a840a840b6a496b4868276a8949864a46342638053438286728052a8328732a63276326431423164a963b843b882768653a253825343a2a672a3726172a0728732a6326532a43242714231b4107410321063b882b68653a253a3726372403165b0532031207210321043b86072b071b370315053207120312072103210b05242512150) = box30328_20_gram33_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x4321431042a840a840b6a496b4868276a8949864a46342638053438286728052a8328732a63276326431423164a963b843b882768653a253825343a2a672a3726172a0728732a6326532a43242714231b4107410321063b882b68653a253a3726372403165b0532031207210321043b86072b071b370315053207120312072103210b05242512150 box30328_20_gram33_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x4321431042a840a840b6a496b4868276a8949864a46342638053438286728052a8328732a63276326431423164a963b843b882768653a253825343a2a672a3726172a0728732a632 box30328_20_gram33_run32_eq (box30328_20_gram33_run64_eq))

def box30328_20_gram33 : Tree 12 := .close 68 0x4321431042a840a840b6a496b4868276a8949864a46342638053438286728052a8328732a63276326431423164a963b843b882768653a253825343a2a672a3726172a0728732a6326532a43242714231b4107410321063b882b68653a253a3726372403165b0532031207210321043b86072b071b370315053207120312072103210b05242512150
private theorem box30328_20_gram33_checked : box30328_20_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram32_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram33_run (by decide +kernel)

private def box30328_20_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram32_right.bind (run row30328Orientation.signs 13 0x321043b831b761726072b370712031207210b0524251a0512150))).map Grid.toRows)
private def box30328_20_gram34_run0 : Option (Grid 12) := box30328_20_gram34_run0Rows.map Grid.ofRows
private theorem box30328_20_gram34_run0_eq : (box30328_20_gram32_right.bind (run row30328Orientation.signs 13 0x321043b831b761726072b370712031207210b0524251a0512150)) = box30328_20_gram34_run0 := by decide +kernel

private theorem box30328_20_gram34_run : box30328_20_gram32_right.bind (run row30328Orientation.signs 13 0x321043b831b761726072b370712031207210b0524251a0512150) = box30328_20_gram34_run0 :=
  box30328_20_gram34_run0_eq

private def box30328_20_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram34_run0 0 0 0 7 (81674856769580) false).map Grid.toRows)
private def box30328_20_gram34_left : Option (Grid 12) := box30328_20_gram34_leftRows.map Grid.ofRows
private theorem box30328_20_gram34_left_eq : splitChild? row30328Orientation.signs box30328_20_gram34_run0 0 0 0 7 (81674856769580) false = box30328_20_gram34_left := by decide +kernel

private def box30328_20_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram34_run0 0 0 0 7 (81674856769580) true).map Grid.toRows)
private def box30328_20_gram34_right : Option (Grid 12) := box30328_20_gram34_rightRows.map Grid.ofRows
private theorem box30328_20_gram34_right_eq : splitChild? row30328Orientation.signs box30328_20_gram34_run0 0 0 0 7 (81674856769580) true = box30328_20_gram34_right := by decide +kernel

private def box30328_20_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram34_left.bind (run row30328Orientation.signs 31 0x634164a963b843b8865343a2a37263726172a4324271a6b076b065b0ba705320b41074103210a372a0726072b07142314031b370a270b170317071207210))).map Grid.toRows)
private def box30328_20_gram35_run0 : Option (Grid 12) := box30328_20_gram35_run0Rows.map Grid.ofRows
private theorem box30328_20_gram35_run0_eq : (box30328_20_gram34_left.bind (run row30328Orientation.signs 31 0x634164a963b843b8865343a2a37263726172a4324271a6b076b065b0ba705320b41074103210a372a0726072b07142314031b370a270b170317071207210)) = box30328_20_gram35_run0 := by decide +kernel

private theorem box30328_20_gram35_run : box30328_20_gram34_left.bind (run row30328Orientation.signs 31 0x634164a963b843b8865343a2a37263726172a4324271a6b076b065b0ba705320b41074103210a372a0726072b07142314031b370a270b170317071207210) = box30328_20_gram35_run0 :=
  box30328_20_gram35_run0_eq

def box30328_20_gram35 : Tree 12 := .close 31 0x634164a963b843b8865343a2a37263726172a4324271a6b076b065b0ba705320b41074103210a372a0726072b07142314031b370a270b170317071207210
private theorem box30328_20_gram35_checked : box30328_20_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram34_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram35_run (by decide +kernel)

private def box30328_20_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram34_right.bind (run row30328Orientation.signs 32 0x643243616341423164a963b842b6b4868653a482538243826172a832a63276328532653242716431423164a963b8827674838653a25382538732a6326532a43263b882b6865386baa6b0ba70a853a372a072a253a372637265b0b250532042103210b07340313170))).map Grid.toRows)
private def box30328_20_gram36_run0 : Option (Grid 12) := box30328_20_gram36_run0Rows.map Grid.ofRows
private theorem box30328_20_gram36_run0_eq : (box30328_20_gram34_right.bind (run row30328Orientation.signs 32 0x643243616341423164a963b842b6b4868653a482538243826172a832a63276328532653242716431423164a963b8827674838653a25382538732a6326532a43263b882b6865386baa6b0ba70a853a372a072a253a372637265b0b250532042103210b07340313170)) = box30328_20_gram36_run0 := by decide +kernel

private def box30328_20_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram36_run0.bind (run row30328Orientation.signs 20 0x643243616341423164a963b842b6b4868653a482538243826172a832a63276328532653242716431))).map Grid.toRows)
private def box30328_20_gram36_run32 : Option (Grid 12) := box30328_20_gram36_run32Rows.map Grid.ofRows
private theorem box30328_20_gram36_run32_eq : (box30328_20_gram36_run0.bind (run row30328Orientation.signs 20 0x643243616341423164a963b842b6b4868653a482538243826172a832a63276328532653242716431)) = box30328_20_gram36_run32 := by decide +kernel

private theorem box30328_20_gram36_run : box30328_20_gram34_right.bind (run row30328Orientation.signs 52 0x643243616341423164a963b842b6b4868653a482538243826172a832a63276328532653242716431423164a963b8827674838653a25382538732a6326532a43263b882b6865386baa6b0ba70a853a372a072a253a372637265b0b250532042103210b07340313170) = box30328_20_gram36_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x643243616341423164a963b842b6b4868653a482538243826172a832a63276328532653242716431423164a963b8827674838653a25382538732a6326532a43263b882b6865386baa6b0ba70a853a372a072a253a372637265b0b250532042103210b07340313170 box30328_20_gram36_run0_eq (box30328_20_gram36_run32_eq)

def box30328_20_gram36 : Tree 12 := .close 52 0x643243616341423164a963b842b6b4868653a482538243826172a832a63276328532653242716431423164a963b8827674838653a25382538732a6326532a43263b882b6865386baa6b0ba70a853a372a072a253a372637265b0b250532042103210b07340313170
private theorem box30328_20_gram36_checked : box30328_20_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram34_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram36_run (by decide +kernel)

def box30328_20_gram34 : Tree 12 := .split 13 0x321043b831b761726072b370712031207210b0524251a0512150 0 7 (81674856769580) box30328_20_gram35 box30328_20_gram36
private theorem box30328_20_gram34_checked : box30328_20_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram32_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram34_run box30328_20_gram34_left_eq box30328_20_gram34_right_eq box30328_20_gram35_checked box30328_20_gram36_checked

def box30328_20_gram32 : Tree 12 := .split 52 0xb3a0a372321053b731b7b3a0a372321031b772b5a072b052b3a07120b21072b5a372b271b07132707120721072b571a5b073a072b052b271a051b3a0a370a120721071a5b073b3a2a072a051a3703270a120721071a5a072b052a0517120a8b572b5a1b5b2a5ba75 0 5 (104582511931712) box30328_20_gram33 box30328_20_gram34
private theorem box30328_20_gram32_checked : box30328_20_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram31_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram32_run box30328_20_gram32_left_eq box30328_20_gram32_right_eq box30328_20_gram33_checked box30328_20_gram34_checked

private def box30328_20_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram31_right.bind (run row30328Orientation.signs 14 0xb075b052b271b071b0a771a5a172a0517120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_20_gram37_run0 : Option (Grid 12) := box30328_20_gram37_run0Rows.map Grid.ofRows
private theorem box30328_20_gram37_run0_eq : (box30328_20_gram31_right.bind (run row30328Orientation.signs 14 0xb075b052b271b071b0a771a5a172a0517120721072b5b2a571a5ba75)) = box30328_20_gram37_run0 := by decide +kernel

private theorem box30328_20_gram37_run : box30328_20_gram31_right.bind (run row30328Orientation.signs 14 0xb075b052b271b071b0a771a5a172a0517120721072b5b2a571a5ba75) = box30328_20_gram37_run0 :=
  box30328_20_gram37_run0_eq

def box30328_20_gram37 : Tree 12 := .close 14 0xb075b052b271b071b0a771a5a172a0517120721072b5b2a571a5ba75
private theorem box30328_20_gram37_checked : box30328_20_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram31_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram37_run (by decide +kernel)

def box30328_20_gram31 : Tree 12 := .split 0 0x0 5 7 (-186531036850064) box30328_20_gram32 box30328_20_gram37
private theorem box30328_20_gram31_checked : box30328_20_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram30_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram31_run box30328_20_gram31_left_eq box30328_20_gram31_right_eq box30328_20_gram32_checked box30328_20_gram37_checked

private def box30328_20_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram30_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_20_gram38_run0 : Option (Grid 12) := box30328_20_gram38_run0Rows.map Grid.ofRows
private theorem box30328_20_gram38_run0_eq : (box30328_20_gram30_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_20_gram38_run0 := by decide +kernel

private theorem box30328_20_gram38_run : box30328_20_gram30_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_20_gram38_run0 :=
  box30328_20_gram38_run0_eq

private def box30328_20_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram38_run0 0 0 5 7 (-186531036850064) false).map Grid.toRows)
private def box30328_20_gram38_left : Option (Grid 12) := box30328_20_gram38_leftRows.map Grid.ofRows
private theorem box30328_20_gram38_left_eq : splitChild? row30328Orientation.signs box30328_20_gram38_run0 0 0 5 7 (-186531036850064) false = box30328_20_gram38_left := by decide +kernel

private def box30328_20_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram38_run0 0 0 5 7 (-186531036850064) true).map Grid.toRows)
private def box30328_20_gram38_right : Option (Grid 12) := box30328_20_gram38_rightRows.map Grid.ofRows
private theorem box30328_20_gram38_right_eq : splitChild? row30328Orientation.signs box30328_20_gram38_run0 0 0 5 7 (-186531036850064) true = box30328_20_gram38_right := by decide +kernel

private def box30328_20_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram38_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram39_run0 : Option (Grid 12) := box30328_20_gram39_run0Rows.map Grid.ofRows
private theorem box30328_20_gram39_run0_eq : (box30328_20_gram38_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75)) = box30328_20_gram39_run0 := by decide +kernel

private theorem box30328_20_gram39_run : box30328_20_gram38_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75) = box30328_20_gram39_run0 :=
  box30328_20_gram39_run0_eq

private def box30328_20_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram39_run0 0 0 0 5 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram39_left : Option (Grid 12) := box30328_20_gram39_leftRows.map Grid.ofRows
private theorem box30328_20_gram39_left_eq : splitChild? row30328Orientation.signs box30328_20_gram39_run0 0 0 0 5 (104582511931712) false = box30328_20_gram39_left := by decide +kernel

private def box30328_20_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram39_run0 0 0 0 5 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram39_right : Option (Grid 12) := box30328_20_gram39_rightRows.map Grid.ofRows
private theorem box30328_20_gram39_right_eq : splitChild? row30328Orientation.signs box30328_20_gram39_run0 0 0 0 5 (104582511931712) true = box30328_20_gram39_right := by decide +kernel

private def box30328_20_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram39_left.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150))).map Grid.toRows)
private def box30328_20_gram40_run0 : Option (Grid 12) := box30328_20_gram40_run0Rows.map Grid.ofRows
private theorem box30328_20_gram40_run0_eq : (box30328_20_gram39_left.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150)) = box30328_20_gram40_run0 := by decide +kernel

private theorem box30328_20_gram40_run : box30328_20_gram39_left.bind (run row30328Orientation.signs 5 0x7120b0524251a0512150) = box30328_20_gram40_run0 :=
  box30328_20_gram40_run0_eq

private def box30328_20_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram40_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram40_left : Option (Grid 12) := box30328_20_gram40_leftRows.map Grid.ofRows
private theorem box30328_20_gram40_left_eq : splitChild? row30328Orientation.signs box30328_20_gram40_run0 0 0 0 7 (104582511931712) false = box30328_20_gram40_left := by decide +kernel

private def box30328_20_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram40_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram40_right : Option (Grid 12) := box30328_20_gram40_rightRows.map Grid.ofRows
private theorem box30328_20_gram40_right_eq : splitChild? row30328Orientation.signs box30328_20_gram40_run0 0 0 0 7 (104582511931712) true = box30328_20_gram40_right := by decide +kernel

private def box30328_20_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram40_left.bind (run row30328Orientation.signs 32 0x6431612064a963b8607343a2a48243828672a8328732a6324271423163b843b88276748387538653a253825343a2a372637287326532a4324271713053203120b4107410321063b882b6a85386534231403165b06370b25031506320532071203120321086ba43b853b731b7b073a853a3726072605265b0b37053207210321053b731b7b073b052b3a03120b21071a5b073b3a2a3726372a172a0726072b052b271327071207210))).map Grid.toRows)
private def box30328_20_gram41_run0 : Option (Grid 12) := box30328_20_gram41_run0Rows.map Grid.ofRows
private theorem box30328_20_gram41_run0_eq : (box30328_20_gram40_left.bind (run row30328Orientation.signs 32 0x6431612064a963b8607343a2a48243828672a8328732a6324271423163b843b88276748387538653a253825343a2a372637287326532a4324271713053203120b4107410321063b882b6a85386534231403165b06370b25031506320532071203120321086ba43b853b731b7b073a853a3726072605265b0b37053207210321053b731b7b073b052b3a03120b21071a5b073b3a2a3726372a172a0726072b052b271327071207210)) = box30328_20_gram41_run0 := by decide +kernel

private def box30328_20_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram41_run0.bind (run row30328Orientation.signs 32 0x6431612064a963b8607343a2a48243828672a8328732a6324271423163b843b88276748387538653a253825343a2a372637287326532a4324271713053203120b4107410321063b882b6a85386534231403165b06370b25031506320532071203120321086ba43b8))).map Grid.toRows)
private def box30328_20_gram41_run32 : Option (Grid 12) := box30328_20_gram41_run32Rows.map Grid.ofRows
private theorem box30328_20_gram41_run32_eq : (box30328_20_gram41_run0.bind (run row30328Orientation.signs 32 0x6431612064a963b8607343a2a48243828672a8328732a6324271423163b843b88276748387538653a253825343a2a372637287326532a4324271713053203120b4107410321063b882b6a85386534231403165b06370b25031506320532071203120321086ba43b8)) = box30328_20_gram41_run32 := by decide +kernel

private def box30328_20_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram41_run32.bind (run row30328Orientation.signs 20 0x6431612064a963b8607343a2a48243828672a8328732a6324271423163b843b88276748387538653))).map Grid.toRows)
private def box30328_20_gram41_run64 : Option (Grid 12) := box30328_20_gram41_run64Rows.map Grid.ofRows
private theorem box30328_20_gram41_run64_eq : (box30328_20_gram41_run32.bind (run row30328Orientation.signs 20 0x6431612064a963b8607343a2a48243828672a8328732a6324271423163b843b88276748387538653)) = box30328_20_gram41_run64 := by decide +kernel

private theorem box30328_20_gram41_run : box30328_20_gram40_left.bind (run row30328Orientation.signs 84 0x6431612064a963b8607343a2a48243828672a8328732a6324271423163b843b88276748387538653a253825343a2a372637287326532a4324271713053203120b4107410321063b882b6a85386534231403165b06370b25031506320532071203120321086ba43b853b731b7b073a853a3726072605265b0b37053207210321053b731b7b073b052b3a03120b21071a5b073b3a2a3726372a172a0726072b052b271327071207210) = box30328_20_gram41_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x6431612064a963b8607343a2a48243828672a8328732a6324271423163b843b88276748387538653a253825343a2a372637287326532a4324271713053203120b4107410321063b882b6a85386534231403165b06370b25031506320532071203120321086ba43b853b731b7b073a853a3726072605265b0b37053207210321053b731b7b073b052b3a03120b21071a5b073b3a2a3726372a172a0726072b052b271327071207210 box30328_20_gram41_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x6431612064a963b8607343a2a48243828672a8328732a6324271423163b843b88276748387538653a253825343a2a372637287326532a4324271713053203120b4107410321063b882b6a85386534231403165b06370b25031506320532071203120321086ba43b8 box30328_20_gram41_run32_eq (box30328_20_gram41_run64_eq))

def box30328_20_gram41 : Tree 12 := .close 84 0x6431612064a963b8607343a2a48243828672a8328732a6324271423163b843b88276748387538653a253825343a2a372637287326532a4324271713053203120b4107410321063b882b6a85386534231403165b06370b25031506320532071203120321086ba43b853b731b7b073a853a3726072605265b0b37053207210321053b731b7b073b052b3a03120b21071a5b073b3a2a3726372a172a0726072b052b271327071207210
private theorem box30328_20_gram41_checked : box30328_20_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram40_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram41_run (by decide +kernel)

private def box30328_20_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram40_right.bind (run row30328Orientation.signs 32 0xa842a832a43242318276428387638263a8538653a253825343a2a3726372873276326532427142317130532031207410321063b843b882b672b586536372635265b0b3708650b25031505320321053b731b772b571a5b0736072b052b3a0a12071203120b210b0738073b3a26572a372a07232707230))).map Grid.toRows)
private def box30328_20_gram42_run0 : Option (Grid 12) := box30328_20_gram42_run0Rows.map Grid.ofRows
private theorem box30328_20_gram42_run0_eq : (box30328_20_gram40_right.bind (run row30328Orientation.signs 32 0xa842a832a43242318276428387638263a8538653a253825343a2a3726372873276326532427142317130532031207410321063b843b882b672b586536372635265b0b3708650b25031505320321053b731b772b571a5b0736072b052b3a0a12071203120b210b0738073b3a26572a372a07232707230)) = box30328_20_gram42_run0 := by decide +kernel

private def box30328_20_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram42_run0.bind (run row30328Orientation.signs 27 0xa842a832a43242318276428387638263a8538653a253825343a2a3726372873276326532427142317130532031207410321063b843b8))).map Grid.toRows)
private def box30328_20_gram42_run32 : Option (Grid 12) := box30328_20_gram42_run32Rows.map Grid.ofRows
private theorem box30328_20_gram42_run32_eq : (box30328_20_gram42_run0.bind (run row30328Orientation.signs 27 0xa842a832a43242318276428387638263a8538653a253825343a2a3726372873276326532427142317130532031207410321063b843b8)) = box30328_20_gram42_run32 := by decide +kernel

private theorem box30328_20_gram42_run : box30328_20_gram40_right.bind (run row30328Orientation.signs 59 0xa842a832a43242318276428387638263a8538653a253825343a2a3726372873276326532427142317130532031207410321063b843b882b672b586536372635265b0b3708650b25031505320321053b731b772b571a5b0736072b052b3a0a12071203120b210b0738073b3a26572a372a07232707230) = box30328_20_gram42_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0xa842a832a43242318276428387638263a8538653a253825343a2a3726372873276326532427142317130532031207410321063b843b882b672b586536372635265b0b3708650b25031505320321053b731b772b571a5b0736072b052b3a0a12071203120b210b0738073b3a26572a372a07232707230 box30328_20_gram42_run0_eq (box30328_20_gram42_run32_eq)

def box30328_20_gram42 : Tree 12 := .close 59 0xa842a832a43242318276428387638263a8538653a253825343a2a3726372873276326532427142317130532031207410321063b843b882b672b586536372635265b0b3708650b25031505320321053b731b772b571a5b0736072b052b3a0a12071203120b210b0738073b3a26572a372a07232707230
private theorem box30328_20_gram42_checked : box30328_20_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram40_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram42_run (by decide +kernel)

def box30328_20_gram40 : Tree 12 := .split 5 0x7120b0524251a0512150 0 7 (104582511931712) box30328_20_gram41 box30328_20_gram42
private theorem box30328_20_gram40_checked : box30328_20_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram39_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram40_run box30328_20_gram40_left_eq box30328_20_gram40_right_eq box30328_20_gram41_checked box30328_20_gram42_checked

private def box30328_20_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram39_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
private def box30328_20_gram43_run0 : Option (Grid 12) := box30328_20_gram43_run0Rows.map Grid.ofRows
private theorem box30328_20_gram43_run0_eq : (box30328_20_gram39_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_20_gram43_run0 := by decide +kernel

private theorem box30328_20_gram43_run : box30328_20_gram39_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_20_gram43_run0 :=
  box30328_20_gram43_run0_eq

private def box30328_20_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram43_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram43_left : Option (Grid 12) := box30328_20_gram43_leftRows.map Grid.ofRows
private theorem box30328_20_gram43_left_eq : splitChild? row30328Orientation.signs box30328_20_gram43_run0 0 0 0 7 (104582511931712) false = box30328_20_gram43_left := by decide +kernel

private def box30328_20_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram43_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram43_right : Option (Grid 12) := box30328_20_gram43_rightRows.map Grid.ofRows
private theorem box30328_20_gram43_right_eq : splitChild? row30328Orientation.signs box30328_20_gram43_run0 0 0 0 7 (104582511931712) true = box30328_20_gram43_right := by decide +kernel

private def box30328_20_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram43_left.bind (run row30328Orientation.signs 23 0x65b043b887b3b370b250b0736072b3a0a372a072b052b271b071a051721071a5b073b3a2a372a172327071207210))).map Grid.toRows)
private def box30328_20_gram44_run0 : Option (Grid 12) := box30328_20_gram44_run0Rows.map Grid.ofRows
private theorem box30328_20_gram44_run0_eq : (box30328_20_gram43_left.bind (run row30328Orientation.signs 23 0x65b043b887b3b370b250b0736072b3a0a372a072b052b271b071a051721071a5b073b3a2a372a172327071207210)) = box30328_20_gram44_run0 := by decide +kernel

private theorem box30328_20_gram44_run : box30328_20_gram43_left.bind (run row30328Orientation.signs 23 0x65b043b887b3b370b250b0736072b3a0a372a072b052b271b071a051721071a5b073b3a2a372a172327071207210) = box30328_20_gram44_run0 :=
  box30328_20_gram44_run0_eq

private def box30328_20_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram44_run0 0 0 5 7 (-197098998505686) false).map Grid.toRows)
private def box30328_20_gram44_left : Option (Grid 12) := box30328_20_gram44_leftRows.map Grid.ofRows
private theorem box30328_20_gram44_left_eq : splitChild? row30328Orientation.signs box30328_20_gram44_run0 0 0 5 7 (-197098998505686) false = box30328_20_gram44_left := by decide +kernel

private def box30328_20_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram44_run0 0 0 5 7 (-197098998505686) true).map Grid.toRows)
private def box30328_20_gram44_right : Option (Grid 12) := box30328_20_gram44_rightRows.map Grid.ofRows
private theorem box30328_20_gram44_right_eq : splitChild? row30328Orientation.signs box30328_20_gram44_run0 0 0 5 7 (-197098998505686) true = box30328_20_gram44_right := by decide +kernel

private def box30328_20_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram44_left.bind (run row30328Orientation.signs 32 0x42a342634382a3724271643164a963b872868276748386538732a6326532a43242714231741063b843b882b68653a2538253a372637261728650823071305320b410421032108073875365724031317053b731b772b571a5))).map Grid.toRows)
private def box30328_20_gram45_run0 : Option (Grid 12) := box30328_20_gram45_run0Rows.map Grid.ofRows
private theorem box30328_20_gram45_run0_eq : (box30328_20_gram44_left.bind (run row30328Orientation.signs 32 0x42a342634382a3724271643164a963b872868276748386538732a6326532a43242714231741063b843b882b68653a2538253a372637261728650823071305320b410421032108073875365724031317053b731b772b571a5)) = box30328_20_gram45_run0 := by decide +kernel

private def box30328_20_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram45_run0.bind (run row30328Orientation.signs 12 0x42a342634382a3724271643164a963b87286827674838653))).map Grid.toRows)
private def box30328_20_gram45_run32 : Option (Grid 12) := box30328_20_gram45_run32Rows.map Grid.ofRows
private theorem box30328_20_gram45_run32_eq : (box30328_20_gram45_run0.bind (run row30328Orientation.signs 12 0x42a342634382a3724271643164a963b87286827674838653)) = box30328_20_gram45_run32 := by decide +kernel

private theorem box30328_20_gram45_run : box30328_20_gram44_left.bind (run row30328Orientation.signs 44 0x42a342634382a3724271643164a963b872868276748386538732a6326532a43242714231741063b843b882b68653a2538253a372637261728650823071305320b410421032108073875365724031317053b731b772b571a5) = box30328_20_gram45_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x42a342634382a3724271643164a963b872868276748386538732a6326532a43242714231741063b843b882b68653a2538253a372637261728650823071305320b410421032108073875365724031317053b731b772b571a5 box30328_20_gram45_run0_eq (box30328_20_gram45_run32_eq)

def box30328_20_gram45 : Tree 12 := .close 44 0x42a342634382a3724271643164a963b872868276748386538732a6326532a43242714231741063b843b882b68653a2538253a372637261728650823071305320b410421032108073875365724031317053b731b772b571a5
private theorem box30328_20_gram45_checked : box30328_20_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram44_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram45_run (by decide +kernel)

private def box30328_20_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram44_right.bind (run row30328Orientation.signs 25 0x63828652635282b66385658386538253637265b05320321063b88673827387536372607231707210321053b731b772b571a5))).map Grid.toRows)
private def box30328_20_gram46_run0 : Option (Grid 12) := box30328_20_gram46_run0Rows.map Grid.ofRows
private theorem box30328_20_gram46_run0_eq : (box30328_20_gram44_right.bind (run row30328Orientation.signs 25 0x63828652635282b66385658386538253637265b05320321063b88673827387536372607231707210321053b731b772b571a5)) = box30328_20_gram46_run0 := by decide +kernel

private theorem box30328_20_gram46_run : box30328_20_gram44_right.bind (run row30328Orientation.signs 25 0x63828652635282b66385658386538253637265b05320321063b88673827387536372607231707210321053b731b772b571a5) = box30328_20_gram46_run0 :=
  box30328_20_gram46_run0_eq

def box30328_20_gram46 : Tree 12 := .close 25 0x63828652635282b66385658386538253637265b05320321063b88673827387536372607231707210321053b731b772b571a5
private theorem box30328_20_gram46_checked : box30328_20_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram44_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram46_run (by decide +kernel)

def box30328_20_gram44 : Tree 12 := .split 23 0x65b043b887b3b370b250b0736072b3a0a372a072b052b271b071a051721071a5b073b3a2a372a172327071207210 5 7 (-197098998505686) box30328_20_gram45 box30328_20_gram46
private theorem box30328_20_gram44_checked : box30328_20_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram43_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram44_run box30328_20_gram44_left_eq box30328_20_gram44_right_eq box30328_20_gram45_checked box30328_20_gram46_checked

private def box30328_20_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram43_right.bind (run row30328Orientation.signs 32 0x3210327631767685638565838563865353826172873263707260762065206120321063b8658782763176607386538253873263706520612063b882b6827660738653873265b063708730321063b882b680b631a58653a3726172607263708650632053b772b5605265b0b370b250321031b771a5b073b052b3a0a1207120b210b0738073b3a26572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_20_gram47_run0 : Option (Grid 12) := box30328_20_gram47_run0Rows.map Grid.ofRows
private theorem box30328_20_gram47_run0_eq : (box30328_20_gram43_right.bind (run row30328Orientation.signs 32 0x3210327631767685638565838563865353826172873263707260762065206120321063b8658782763176607386538253873263706520612063b882b6827660738653873265b063708730321063b882b680b631a58653a3726172607263708650632053b772b5605265b0b370b250321031b771a5b073b052b3a0a1207120b210b0738073b3a26572a3726372a0726072327072507230)) = box30328_20_gram47_run0 := by decide +kernel

private def box30328_20_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram47_run0.bind (run row30328Orientation.signs 32 0x3210327631767685638565838563865353826172873263707260762065206120321063b8658782763176607386538253873263706520612063b882b6827660738653873265b063708730321063b882b680b631a58653))).map Grid.toRows)
private def box30328_20_gram47_run32 : Option (Grid 12) := box30328_20_gram47_run32Rows.map Grid.ofRows
private theorem box30328_20_gram47_run32_eq : (box30328_20_gram47_run0.bind (run row30328Orientation.signs 32 0x3210327631767685638565838563865353826172873263707260762065206120321063b8658782763176607386538253873263706520612063b882b6827660738653873265b063708730321063b882b680b631a58653)) = box30328_20_gram47_run32 := by decide +kernel

private def box30328_20_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram47_run32.bind (run row30328Orientation.signs 11 0x32103276317676856385658385638653538261728732))).map Grid.toRows)
private def box30328_20_gram47_run64 : Option (Grid 12) := box30328_20_gram47_run64Rows.map Grid.ofRows
private theorem box30328_20_gram47_run64_eq : (box30328_20_gram47_run32.bind (run row30328Orientation.signs 11 0x32103276317676856385658385638653538261728732)) = box30328_20_gram47_run64 := by decide +kernel

private theorem box30328_20_gram47_run : box30328_20_gram43_right.bind (run row30328Orientation.signs 75 0x3210327631767685638565838563865353826172873263707260762065206120321063b8658782763176607386538253873263706520612063b882b6827660738653873265b063708730321063b882b680b631a58653a3726172607263708650632053b772b5605265b0b370b250321031b771a5b073b052b3a0a1207120b210b0738073b3a26572a3726372a0726072327072507230) = box30328_20_gram47_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x3210327631767685638565838563865353826172873263707260762065206120321063b8658782763176607386538253873263706520612063b882b6827660738653873265b063708730321063b882b680b631a58653a3726172607263708650632053b772b5605265b0b370b250321031b771a5b073b052b3a0a1207120b210b0738073b3a26572a3726372a0726072327072507230 box30328_20_gram47_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x3210327631767685638565838563865353826172873263707260762065206120321063b8658782763176607386538253873263706520612063b882b6827660738653873265b063708730321063b882b680b631a58653 box30328_20_gram47_run32_eq (box30328_20_gram47_run64_eq))

def box30328_20_gram47 : Tree 12 := .close 75 0x3210327631767685638565838563865353826172873263707260762065206120321063b8658782763176607386538253873263706520612063b882b6827660738653873265b063708730321063b882b680b631a58653a3726172607263708650632053b772b5605265b0b370b250321031b771a5b073b052b3a0a1207120b210b0738073b3a26572a3726372a0726072327072507230
private theorem box30328_20_gram47_checked : box30328_20_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram43_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram47_run (by decide +kernel)

def box30328_20_gram43 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (104582511931712) box30328_20_gram44 box30328_20_gram47
private theorem box30328_20_gram43_checked : box30328_20_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram39_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram43_run box30328_20_gram43_left_eq box30328_20_gram43_right_eq box30328_20_gram44_checked box30328_20_gram47_checked

def box30328_20_gram39 : Tree 12 := .split 6 0x71a5a8b572b5a1b5b2a5ba75 0 5 (104582511931712) box30328_20_gram40 box30328_20_gram43
private theorem box30328_20_gram39_checked : box30328_20_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram38_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram39_run box30328_20_gram39_left_eq box30328_20_gram39_right_eq box30328_20_gram40_checked box30328_20_gram43_checked

private def box30328_20_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram38_right.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram48_run0 : Option (Grid 12) := box30328_20_gram48_run0Rows.map Grid.ofRows
private theorem box30328_20_gram48_run0_eq : (box30328_20_gram38_right.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75)) = box30328_20_gram48_run0 := by decide +kernel

private theorem box30328_20_gram48_run : box30328_20_gram38_right.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75) = box30328_20_gram48_run0 :=
  box30328_20_gram48_run0_eq

private def box30328_20_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram48_run0 0 0 0 5 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram48_left : Option (Grid 12) := box30328_20_gram48_leftRows.map Grid.ofRows
private theorem box30328_20_gram48_left_eq : splitChild? row30328Orientation.signs box30328_20_gram48_run0 0 0 0 5 (104582511931712) false = box30328_20_gram48_left := by decide +kernel

private def box30328_20_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram48_run0 0 0 0 5 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram48_right : Option (Grid 12) := box30328_20_gram48_rightRows.map Grid.ofRows
private theorem box30328_20_gram48_right_eq : splitChild? row30328Orientation.signs box30328_20_gram48_run0 0 0 0 5 (104582511931712) true = box30328_20_gram48_right := by decide +kernel

private def box30328_20_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram48_left.bind (run row30328Orientation.signs 12 0xa172721071a5a1727120721071a5a1727120721071202150))).map Grid.toRows)
private def box30328_20_gram49_run0 : Option (Grid 12) := box30328_20_gram49_run0Rows.map Grid.ofRows
private theorem box30328_20_gram49_run0_eq : (box30328_20_gram48_left.bind (run row30328Orientation.signs 12 0xa172721071a5a1727120721071a5a1727120721071202150)) = box30328_20_gram49_run0 := by decide +kernel

private theorem box30328_20_gram49_run : box30328_20_gram48_left.bind (run row30328Orientation.signs 12 0xa172721071a5a1727120721071a5a1727120721071202150) = box30328_20_gram49_run0 :=
  box30328_20_gram49_run0_eq

private def box30328_20_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram49_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram49_left : Option (Grid 12) := box30328_20_gram49_leftRows.map Grid.ofRows
private theorem box30328_20_gram49_left_eq : splitChild? row30328Orientation.signs box30328_20_gram49_run0 0 0 0 7 (104582511931712) false = box30328_20_gram49_left := by decide +kernel

private def box30328_20_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram49_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram49_right : Option (Grid 12) := box30328_20_gram49_rightRows.map Grid.ofRows
private theorem box30328_20_gram49_right_eq : splitChild? row30328Orientation.signs box30328_20_gram49_run0 0 0 0 7 (104582511931712) true = box30328_20_gram49_right := by decide +kernel

private def box30328_20_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram49_left.bind (run row30328Orientation.signs 9 0x70b5b075b073b3a2a372b052b27132707210))).map Grid.toRows)
private def box30328_20_gram50_run0 : Option (Grid 12) := box30328_20_gram50_run0Rows.map Grid.ofRows
private theorem box30328_20_gram50_run0_eq : (box30328_20_gram49_left.bind (run row30328Orientation.signs 9 0x70b5b075b073b3a2a372b052b27132707210)) = box30328_20_gram50_run0 := by decide +kernel

private theorem box30328_20_gram50_run : box30328_20_gram49_left.bind (run row30328Orientation.signs 9 0x70b5b075b073b3a2a372b052b27132707210) = box30328_20_gram50_run0 :=
  box30328_20_gram50_run0_eq

def box30328_20_gram50 : Tree 12 := .close 9 0x70b5b075b073b3a2a372b052b27132707210
private theorem box30328_20_gram50_checked : box30328_20_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram49_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram50_run (by decide +kernel)

private def box30328_20_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram49_right.bind (run row30328Orientation.signs 32 0x82767685658387538653825372536372635265b05370823053207210321053b731b771a5a175b0736072b052b3a071203120b210721071a5b0738073b3a2a372a172a072b052a0513270723071207210))).map Grid.toRows)
private def box30328_20_gram51_run0 : Option (Grid 12) := box30328_20_gram51_run0Rows.map Grid.ofRows
private theorem box30328_20_gram51_run0_eq : (box30328_20_gram49_right.bind (run row30328Orientation.signs 32 0x82767685658387538653825372536372635265b05370823053207210321053b731b771a5a175b0736072b052b3a071203120b210721071a5b0738073b3a2a372a172a072b052a0513270723071207210)) = box30328_20_gram51_run0 := by decide +kernel

private def box30328_20_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram51_run0.bind (run row30328Orientation.signs 8 0x82767685658387538653825372536372))).map Grid.toRows)
private def box30328_20_gram51_run32 : Option (Grid 12) := box30328_20_gram51_run32Rows.map Grid.ofRows
private theorem box30328_20_gram51_run32_eq : (box30328_20_gram51_run0.bind (run row30328Orientation.signs 8 0x82767685658387538653825372536372)) = box30328_20_gram51_run32 := by decide +kernel

private theorem box30328_20_gram51_run : box30328_20_gram49_right.bind (run row30328Orientation.signs 40 0x82767685658387538653825372536372635265b05370823053207210321053b731b771a5a175b0736072b052b3a071203120b210721071a5b0738073b3a2a372a172a072b052a0513270723071207210) = box30328_20_gram51_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x82767685658387538653825372536372635265b05370823053207210321053b731b771a5a175b0736072b052b3a071203120b210721071a5b0738073b3a2a372a172a072b052a0513270723071207210 box30328_20_gram51_run0_eq (box30328_20_gram51_run32_eq)

def box30328_20_gram51 : Tree 12 := .close 40 0x82767685658387538653825372536372635265b05370823053207210321053b731b771a5a175b0736072b052b3a071203120b210721071a5b0738073b3a2a372a172a072b052a0513270723071207210
private theorem box30328_20_gram51_checked : box30328_20_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram51_run (by decide +kernel)

def box30328_20_gram49 : Tree 12 := .split 12 0xa172721071a5a1727120721071a5a1727120721071202150 0 7 (104582511931712) box30328_20_gram50 box30328_20_gram51
private theorem box30328_20_gram49_checked : box30328_20_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram48_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram49_run box30328_20_gram49_left_eq box30328_20_gram49_right_eq box30328_20_gram50_checked box30328_20_gram51_checked

private def box30328_20_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram48_right.bind (run row30328Orientation.signs 5 0x31207210b052a0512150))).map Grid.toRows)
private def box30328_20_gram52_run0 : Option (Grid 12) := box30328_20_gram52_run0Rows.map Grid.ofRows
private theorem box30328_20_gram52_run0_eq : (box30328_20_gram48_right.bind (run row30328Orientation.signs 5 0x31207210b052a0512150)) = box30328_20_gram52_run0 := by decide +kernel

private theorem box30328_20_gram52_run : box30328_20_gram48_right.bind (run row30328Orientation.signs 5 0x31207210b052a0512150) = box30328_20_gram52_run0 :=
  box30328_20_gram52_run0_eq

private def box30328_20_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram52_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram52_left : Option (Grid 12) := box30328_20_gram52_leftRows.map Grid.ofRows
private theorem box30328_20_gram52_left_eq : splitChild? row30328Orientation.signs box30328_20_gram52_run0 0 0 0 7 (104582511931712) false = box30328_20_gram52_left := by decide +kernel

private def box30328_20_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram52_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram52_right : Option (Grid 12) := box30328_20_gram52_rightRows.map Grid.ofRows
private theorem box30328_20_gram52_right_eq : splitChild? row30328Orientation.signs box30328_20_gram52_run0 0 0 0 7 (104582511931712) true = box30328_20_gram52_right := by decide +kernel

private def box30328_20_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram52_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b053705320321053b76072b071b3a031707120721031b772b571a5b073b3a2a372a172a072b052b271327071207210))).map Grid.toRows)
private def box30328_20_gram53_run0 : Option (Grid 12) := box30328_20_gram53_run0Rows.map Grid.ofRows
private theorem box30328_20_gram53_run0_eq : (box30328_20_gram52_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b053705320321053b76072b071b3a031707120721031b772b571a5b073b3a2a372a172a072b052b271327071207210)) = box30328_20_gram53_run0 := by decide +kernel

private theorem box30328_20_gram53_run : box30328_20_gram52_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b053705320321053b76072b071b3a031707120721031b772b571a5b073b3a2a372a172a072b052b271327071207210) = box30328_20_gram53_run0 :=
  box30328_20_gram53_run0_eq

def box30328_20_gram53 : Tree 12 := .close 32 0x327676b572b56385b26565838653637265b053705320321053b76072b071b3a031707120721031b772b571a5b073b3a2a372a172a072b052b271327071207210
private theorem box30328_20_gram53_checked : box30328_20_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram52_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram53_run (by decide +kernel)

private def box30328_20_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram52_right.bind (run row30328Orientation.signs 32 0x76838753876286b0865063b887a38673a853875382538053a3726372635265b082305320321053b7b0733170b310721031b771a5b073b052b3a0a1207120b210b0738073b3a2a372a072607232707230))).map Grid.toRows)
private def box30328_20_gram54_run0 : Option (Grid 12) := box30328_20_gram54_run0Rows.map Grid.ofRows
private theorem box30328_20_gram54_run0_eq : (box30328_20_gram52_right.bind (run row30328Orientation.signs 32 0x76838753876286b0865063b887a38673a853875382538053a3726372635265b082305320321053b7b0733170b310721031b771a5b073b052b3a0a1207120b210b0738073b3a2a372a072607232707230)) = box30328_20_gram54_run0 := by decide +kernel

private def box30328_20_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram54_run0.bind (run row30328Orientation.signs 8 0x76838753876286b0865063b887a38673))).map Grid.toRows)
private def box30328_20_gram54_run32 : Option (Grid 12) := box30328_20_gram54_run32Rows.map Grid.ofRows
private theorem box30328_20_gram54_run32_eq : (box30328_20_gram54_run0.bind (run row30328Orientation.signs 8 0x76838753876286b0865063b887a38673)) = box30328_20_gram54_run32 := by decide +kernel

private theorem box30328_20_gram54_run : box30328_20_gram52_right.bind (run row30328Orientation.signs 40 0x76838753876286b0865063b887a38673a853875382538053a3726372635265b082305320321053b7b0733170b310721031b771a5b073b052b3a0a1207120b210b0738073b3a2a372a072607232707230) = box30328_20_gram54_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x76838753876286b0865063b887a38673a853875382538053a3726372635265b082305320321053b7b0733170b310721031b771a5b073b052b3a0a1207120b210b0738073b3a2a372a072607232707230 box30328_20_gram54_run0_eq (box30328_20_gram54_run32_eq)

def box30328_20_gram54 : Tree 12 := .close 40 0x76838753876286b0865063b887a38673a853875382538053a3726372635265b082305320321053b7b0733170b310721031b771a5b073b052b3a0a1207120b210b0738073b3a2a372a072607232707230
private theorem box30328_20_gram54_checked : box30328_20_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram52_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram54_run (by decide +kernel)

def box30328_20_gram52 : Tree 12 := .split 5 0x31207210b052a0512150 0 7 (104582511931712) box30328_20_gram53 box30328_20_gram54
private theorem box30328_20_gram52_checked : box30328_20_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram48_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram52_run box30328_20_gram52_left_eq box30328_20_gram52_right_eq box30328_20_gram53_checked box30328_20_gram54_checked

def box30328_20_gram48 : Tree 12 := .split 6 0x71a5a8b572b5a1b5b2a5ba75 0 5 (104582511931712) box30328_20_gram49 box30328_20_gram52
private theorem box30328_20_gram48_checked : box30328_20_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram38_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram48_run box30328_20_gram48_left_eq box30328_20_gram48_right_eq box30328_20_gram49_checked box30328_20_gram52_checked

def box30328_20_gram38 : Tree 12 := .split 1 0x7230 5 7 (-186531036850064) box30328_20_gram39 box30328_20_gram48
private theorem box30328_20_gram38_checked : box30328_20_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram30_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram38_run box30328_20_gram38_left_eq box30328_20_gram38_right_eq box30328_20_gram39_checked box30328_20_gram48_checked

def box30328_20_gram30 : Tree 12 := .split 2 0x31202150 0 7 (93128684350646) box30328_20_gram31 box30328_20_gram38
theorem box30328_20_gram30_checked : box30328_20_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram10_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram30_run box30328_20_gram30_left_eq box30328_20_gram30_right_eq box30328_20_gram31_checked box30328_20_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
