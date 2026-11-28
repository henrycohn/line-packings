module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_3_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram150_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150))).map Grid.toRows)
private def box30328_3_gram151_run0 : Option (Grid 12) := box30328_3_gram151_run0Rows.map Grid.ofRows
private theorem box30328_3_gram151_run0_eq : (box30328_3_gram150_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150)) = box30328_3_gram151_run0 := by decide +kernel

private theorem box30328_3_gram151_run : box30328_3_gram150_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150) = box30328_3_gram151_run0 :=
  box30328_3_gram151_run0_eq

private def box30328_3_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram151_run0 0 0 0 7 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram151_left : Option (Grid 12) := box30328_3_gram151_leftRows.map Grid.ofRows
private theorem box30328_3_gram151_left_eq : splitChild? row30328Orientation.signs box30328_3_gram151_run0 0 0 0 7 (86208089128671) false = box30328_3_gram151_left := by decide +kernel

private def box30328_3_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram151_run0 0 0 0 7 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram151_right : Option (Grid 12) := box30328_3_gram151_rightRows.map Grid.ofRows
private theorem box30328_3_gram151_right_eq : splitChild? row30328Orientation.signs box30328_3_gram151_run0 0 0 0 7 (86208089128671) true = box30328_3_gram151_right := by decide +kernel

private def box30328_3_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram151_left.bind (run row30328Orientation.signs 2 0x72a07120))).map Grid.toRows)
private def box30328_3_gram152_run0 : Option (Grid 12) := box30328_3_gram152_run0Rows.map Grid.ofRows
private theorem box30328_3_gram152_run0_eq : (box30328_3_gram151_left.bind (run row30328Orientation.signs 2 0x72a07120)) = box30328_3_gram152_run0 := by decide +kernel

private theorem box30328_3_gram152_run : box30328_3_gram151_left.bind (run row30328Orientation.signs 2 0x72a07120) = box30328_3_gram152_run0 :=
  box30328_3_gram152_run0_eq

private def box30328_3_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram152_run0 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram152_left : Option (Grid 12) := box30328_3_gram152_leftRows.map Grid.ofRows
private theorem box30328_3_gram152_left_eq : splitChild? row30328Orientation.signs box30328_3_gram152_run0 0 0 5 7 (-135729048382044) false = box30328_3_gram152_left := by decide +kernel

private def box30328_3_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram152_run0 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram152_right : Option (Grid 12) := box30328_3_gram152_rightRows.map Grid.ofRows
private theorem box30328_3_gram152_right_eq : splitChild? row30328Orientation.signs box30328_3_gram152_run0 0 0 5 7 (-135729048382044) true = box30328_3_gram152_right := by decide +kernel

private def box30328_3_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram152_left.bind (run row30328Orientation.signs 32 0x61a991726172a6b0a1b071b097a072a0ba70a0726072b052b271b071a051a1b071b072a0b170217092a672b571a590a2a672a172a072b052b271b071a051a1b07120721092a672b571a5b0a5a672a172a072b052b271a0517120721072b571a5a1b2b2a1a1b5ba75))).map Grid.toRows)
private def box30328_3_gram153_run0 : Option (Grid 12) := box30328_3_gram153_run0Rows.map Grid.ofRows
private theorem box30328_3_gram153_run0_eq : (box30328_3_gram152_left.bind (run row30328Orientation.signs 32 0x61a991726172a6b0a1b071b097a072a0ba70a0726072b052b271b071a051a1b071b072a0b170217092a672b571a590a2a672a172a072b052b271b071a051a1b07120721092a672b571a5b0a5a672a172a072b052b271a0517120721072b571a5a1b2b2a1a1b5ba75)) = box30328_3_gram153_run0 := by decide +kernel

private def box30328_3_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram153_run0.bind (run row30328Orientation.signs 20 0x61a991726172a6b0a1b071b097a072a0ba70a0726072b052b271b071a051a1b071b072a0b1702170))).map Grid.toRows)
private def box30328_3_gram153_run32 : Option (Grid 12) := box30328_3_gram153_run32Rows.map Grid.ofRows
private theorem box30328_3_gram153_run32_eq : (box30328_3_gram153_run0.bind (run row30328Orientation.signs 20 0x61a991726172a6b0a1b071b097a072a0ba70a0726072b052b271b071a051a1b071b072a0b1702170)) = box30328_3_gram153_run32 := by decide +kernel

private theorem box30328_3_gram153_run : box30328_3_gram152_left.bind (run row30328Orientation.signs 52 0x61a991726172a6b0a1b071b097a072a0ba70a0726072b052b271b071a051a1b071b072a0b170217092a672b571a590a2a672a172a072b052b271b071a051a1b07120721092a672b571a5b0a5a672a172a072b052b271a0517120721072b571a5a1b2b2a1a1b5ba75) = box30328_3_gram153_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x61a991726172a6b0a1b071b097a072a0ba70a0726072b052b271b071a051a1b071b072a0b170217092a672b571a590a2a672a172a072b052b271b071a051a1b07120721092a672b571a5b0a5a672a172a072b052b271a0517120721072b571a5a1b2b2a1a1b5ba75 box30328_3_gram153_run0_eq (box30328_3_gram153_run32_eq)

def box30328_3_gram153 : Tree 12 := .close 52 0x61a991726172a6b0a1b071b097a072a0ba70a0726072b052b271b071a051a1b071b072a0b170217092a672b571a590a2a672a172a072b052b271b071a051a1b07120721092a672b571a5b0a5a672a172a072b052b271a0517120721072b571a5a1b2b2a1a1b5ba75
private theorem box30328_3_gram153_checked : box30328_3_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram152_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram153_run (by decide +kernel)

private def box30328_3_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram152_right.bind (run row30328Orientation.signs 22 0x50212170725072b571a5a172b2717120721072b571a5a172b271712072b571a5a172b2717120721072b571a5))).map Grid.toRows)
private def box30328_3_gram154_run0 : Option (Grid 12) := box30328_3_gram154_run0Rows.map Grid.ofRows
private theorem box30328_3_gram154_run0_eq : (box30328_3_gram152_right.bind (run row30328Orientation.signs 22 0x50212170725072b571a5a172b2717120721072b571a5a172b271712072b571a5a172b2717120721072b571a5)) = box30328_3_gram154_run0 := by decide +kernel

private theorem box30328_3_gram154_run : box30328_3_gram152_right.bind (run row30328Orientation.signs 22 0x50212170725072b571a5a172b2717120721072b571a5a172b271712072b571a5a172b2717120721072b571a5) = box30328_3_gram154_run0 :=
  box30328_3_gram154_run0_eq

def box30328_3_gram154 : Tree 12 := .close 22 0x50212170725072b571a5a172b2717120721072b571a5a172b271712072b571a5a172b2717120721072b571a5
private theorem box30328_3_gram154_checked : box30328_3_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram152_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram154_run (by decide +kernel)

def box30328_3_gram152 : Tree 12 := .split 2 0x72a07120 5 7 (-135729048382044) box30328_3_gram153 box30328_3_gram154
private theorem box30328_3_gram152_checked : box30328_3_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram151_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram152_run box30328_3_gram152_left_eq box30328_3_gram152_right_eq box30328_3_gram153_checked box30328_3_gram154_checked

private def box30328_3_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram151_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_3_gram155_run0 : Option (Grid 12) := box30328_3_gram155_run0Rows.map Grid.ofRows
private theorem box30328_3_gram155_run0_eq : (box30328_3_gram151_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_3_gram155_run0 := by decide +kernel

private theorem box30328_3_gram155_run : box30328_3_gram151_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_3_gram155_run0 :=
  box30328_3_gram155_run0_eq

private def box30328_3_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram155_run0 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram155_left : Option (Grid 12) := box30328_3_gram155_leftRows.map Grid.ofRows
private theorem box30328_3_gram155_left_eq : splitChild? row30328Orientation.signs box30328_3_gram155_run0 0 0 5 7 (-135729048382044) false = box30328_3_gram155_left := by decide +kernel

private def box30328_3_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram155_run0 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram155_right : Option (Grid 12) := box30328_3_gram155_rightRows.map Grid.ofRows
private theorem box30328_3_gram155_right_eq : splitChild? row30328Orientation.signs box30328_3_gram155_run0 0 0 5 7 (-135729048382044) true = box30328_3_gram155_right := by decide +kernel

private def box30328_3_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram155_left.bind (run row30328Orientation.signs 32 0x72b5a0b571a5b052b071a051a1b0b2a07130a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a032707130a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03270713072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b052b2a0a0b56372b052b2a03120a0b5b052b2a0327072b5a0b5b05272a0b2a5b0a5ba75))).map Grid.toRows)
private def box30328_3_gram156_run0 : Option (Grid 12) := box30328_3_gram156_run0Rows.map Grid.ofRows
private theorem box30328_3_gram156_run0_eq : (box30328_3_gram155_left.bind (run row30328Orientation.signs 32 0x72b5a0b571a5b052b071a051a1b0b2a07130a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a032707130a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03270713072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b052b2a0a0b56372b052b2a03120a0b5b052b2a0327072b5a0b5b05272a0b2a5b0a5ba75)) = box30328_3_gram156_run0 := by decide +kernel

private def box30328_3_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram156_run0.bind (run row30328Orientation.signs 32 0x72b5a0b571a5b052b071a051a1b0b2a07130a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a032707130a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052))).map Grid.toRows)
private def box30328_3_gram156_run32 : Option (Grid 12) := box30328_3_gram156_run32Rows.map Grid.ofRows
private theorem box30328_3_gram156_run32_eq : (box30328_3_gram156_run0.bind (run row30328Orientation.signs 32 0x72b5a0b571a5b052b071a051a1b0b2a07130a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a032707130a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052)) = box30328_3_gram156_run32 := by decide +kernel

private def box30328_3_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram156_run32.bind (run row30328Orientation.signs 20 0x72b5a0b571a5b052b071a051a1b0b2a07130a0b571a5b0a53172b052a051a1b0b2a072a032707130))).map Grid.toRows)
private def box30328_3_gram156_run64 : Option (Grid 12) := box30328_3_gram156_run64Rows.map Grid.ofRows
private theorem box30328_3_gram156_run64_eq : (box30328_3_gram156_run32.bind (run row30328Orientation.signs 20 0x72b5a0b571a5b052b071a051a1b0b2a07130a0b571a5b0a53172b052a051a1b0b2a072a032707130)) = box30328_3_gram156_run64 := by decide +kernel

private theorem box30328_3_gram156_run : box30328_3_gram155_left.bind (run row30328Orientation.signs 84 0x72b5a0b571a5b052b071a051a1b0b2a07130a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a032707130a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03270713072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b052b2a0a0b56372b052b2a03120a0b5b052b2a0327072b5a0b5b05272a0b2a5b0a5ba75) = box30328_3_gram156_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x72b5a0b571a5b052b071a051a1b0b2a07130a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a032707130a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03270713072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b052b2a0a0b56372b052b2a03120a0b5b052b2a0327072b5a0b5b05272a0b2a5b0a5ba75 box30328_3_gram156_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x72b5a0b571a5b052b071a051a1b0b2a07130a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a032707130a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052 box30328_3_gram156_run32_eq (box30328_3_gram156_run64_eq))

private def box30328_3_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram156_run64 0 0 0 7 (98039955711042) false).map Grid.toRows)
private def box30328_3_gram156_left : Option (Grid 12) := box30328_3_gram156_leftRows.map Grid.ofRows
private theorem box30328_3_gram156_left_eq : splitChild? row30328Orientation.signs box30328_3_gram156_run64 0 0 0 7 (98039955711042) false = box30328_3_gram156_left := by decide +kernel

private def box30328_3_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram156_run64 0 0 0 7 (98039955711042) true).map Grid.toRows)
private def box30328_3_gram156_right : Option (Grid 12) := box30328_3_gram156_rightRows.map Grid.ofRows
private theorem box30328_3_gram156_right_eq : splitChild? row30328Orientation.signs box30328_3_gram156_run64 0 0 0 7 (98039955711042) true = box30328_3_gram156_right := by decide +kernel

private def box30328_3_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram156_left.bind (run row30328Orientation.signs 32 0x658386738732653232a0637087608730863063b882b680b6a2b587658673807387536572a372a0726072b052a051a1b0b2a072a063706520b3105310321063b8a2b5b1a5a1758673a0726072b052b271b071a05187b0a1b071b072a0637031702170b31072b571a5a1723172a0726072b052b271b071a051a1b071b072a0327071307210))).map Grid.toRows)
private def box30328_3_gram157_run0 : Option (Grid 12) := box30328_3_gram157_run0Rows.map Grid.ofRows
private theorem box30328_3_gram157_run0_eq : (box30328_3_gram156_left.bind (run row30328Orientation.signs 32 0x658386738732653232a0637087608730863063b882b680b6a2b587658673807387536572a372a0726072b052a051a1b0b2a072a063706520b3105310321063b8a2b5b1a5a1758673a0726072b052b271b071a05187b0a1b071b072a0637031702170b31072b571a5a1723172a0726072b052b271b071a051a1b071b072a0327071307210)) = box30328_3_gram157_run0 := by decide +kernel

private def box30328_3_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram157_run0.bind (run row30328Orientation.signs 32 0x658386738732653232a0637087608730863063b882b680b6a2b587658673807387536572a372a0726072b052a051a1b0b2a072a063706520b3105310321063b8a2b5b1a5))).map Grid.toRows)
private def box30328_3_gram157_run32 : Option (Grid 12) := box30328_3_gram157_run32Rows.map Grid.ofRows
private theorem box30328_3_gram157_run32_eq : (box30328_3_gram157_run0.bind (run row30328Orientation.signs 32 0x658386738732653232a0637087608730863063b882b680b6a2b587658673807387536572a372a0726072b052a051a1b0b2a072a063706520b3105310321063b8a2b5b1a5)) = box30328_3_gram157_run32 := by decide +kernel

private def box30328_3_gram157_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram157_run32.bind (run row30328Orientation.signs 2 0x65838673))).map Grid.toRows)
private def box30328_3_gram157_run64 : Option (Grid 12) := box30328_3_gram157_run64Rows.map Grid.ofRows
private theorem box30328_3_gram157_run64_eq : (box30328_3_gram157_run32.bind (run row30328Orientation.signs 2 0x65838673)) = box30328_3_gram157_run64 := by decide +kernel

private theorem box30328_3_gram157_run : box30328_3_gram156_left.bind (run row30328Orientation.signs 66 0x658386738732653232a0637087608730863063b882b680b6a2b587658673807387536572a372a0726072b052a051a1b0b2a072a063706520b3105310321063b8a2b5b1a5a1758673a0726072b052b271b071a05187b0a1b071b072a0637031702170b31072b571a5a1723172a0726072b052b271b071a051a1b071b072a0327071307210) = box30328_3_gram157_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x658386738732653232a0637087608730863063b882b680b6a2b587658673807387536572a372a0726072b052a051a1b0b2a072a063706520b3105310321063b8a2b5b1a5a1758673a0726072b052b271b071a05187b0a1b071b072a0637031702170b31072b571a5a1723172a0726072b052b271b071a051a1b071b072a0327071307210 box30328_3_gram157_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x658386738732653232a0637087608730863063b882b680b6a2b587658673807387536572a372a0726072b052a051a1b0b2a072a063706520b3105310321063b8a2b5b1a5 box30328_3_gram157_run32_eq (box30328_3_gram157_run64_eq))

def box30328_3_gram157 : Tree 12 := .close 66 0x658386738732653232a0637087608730863063b882b680b6a2b587658673807387536572a372a0726072b052a051a1b0b2a072a063706520b3105310321063b8a2b5b1a5a1758673a0726072b052b271b071a05187b0a1b071b072a0637031702170b31072b571a5a1723172a0726072b052b271b071a051a1b071b072a0327071307210
private theorem box30328_3_gram157_checked : box30328_3_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram156_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram157_run (by decide +kernel)

private def box30328_3_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram156_right.bind (run row30328Orientation.signs 32 0x856285326532652063b882b665838253867063b886738273807387536370b310531032106072b052b271b07172a03170713072b571a5a1723172a072b27172a032707130a073))).map Grid.toRows)
private def box30328_3_gram158_run0 : Option (Grid 12) := box30328_3_gram158_run0Rows.map Grid.ofRows
private theorem box30328_3_gram158_run0_eq : (box30328_3_gram156_right.bind (run row30328Orientation.signs 32 0x856285326532652063b882b665838253867063b886738273807387536370b310531032106072b052b271b07172a03170713072b571a5a1723172a072b27172a032707130a073)) = box30328_3_gram158_run0 := by decide +kernel

private def box30328_3_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram158_run0.bind (run row30328Orientation.signs 3 0x856285326532))).map Grid.toRows)
private def box30328_3_gram158_run32 : Option (Grid 12) := box30328_3_gram158_run32Rows.map Grid.ofRows
private theorem box30328_3_gram158_run32_eq : (box30328_3_gram158_run0.bind (run row30328Orientation.signs 3 0x856285326532)) = box30328_3_gram158_run32 := by decide +kernel

private theorem box30328_3_gram158_run : box30328_3_gram156_right.bind (run row30328Orientation.signs 35 0x856285326532652063b882b665838253867063b886738273807387536370b310531032106072b052b271b07172a03170713072b571a5a1723172a072b27172a032707130a073) = box30328_3_gram158_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x856285326532652063b882b665838253867063b886738273807387536370b310531032106072b052b271b07172a03170713072b571a5a1723172a072b27172a032707130a073 box30328_3_gram158_run0_eq (box30328_3_gram158_run32_eq)

def box30328_3_gram158 : Tree 12 := .close 35 0x856285326532652063b882b665838253867063b886738273807387536370b310531032106072b052b271b07172a03170713072b571a5a1723172a072b27172a032707130a073
private theorem box30328_3_gram158_checked : box30328_3_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram156_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram158_run (by decide +kernel)

def box30328_3_gram156 : Tree 12 := .split 84 0x72b5a0b571a5b052b071a051a1b0b2a07130a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a032707130a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a03270713072b5a0b5b0a5b052a051a1b0b2a072a0a0b5b052b2a0a0b56372b052b2a03120a0b5b052b2a0327072b5a0b5b05272a0b2a5b0a5ba75 0 7 (98039955711042) box30328_3_gram157 box30328_3_gram158
private theorem box30328_3_gram156_checked : box30328_3_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram155_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram156_run box30328_3_gram156_left_eq box30328_3_gram156_right_eq box30328_3_gram157_checked box30328_3_gram158_checked

private def box30328_3_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram155_right.bind (run row30328Orientation.signs 14 0x31206372327072b5b052b2a772a0a0b5b0528073b3a787b571a5ba75))).map Grid.toRows)
private def box30328_3_gram159_run0 : Option (Grid 12) := box30328_3_gram159_run0Rows.map Grid.ofRows
private theorem box30328_3_gram159_run0_eq : (box30328_3_gram155_right.bind (run row30328Orientation.signs 14 0x31206372327072b5b052b2a772a0a0b5b0528073b3a787b571a5ba75)) = box30328_3_gram159_run0 := by decide +kernel

private theorem box30328_3_gram159_run : box30328_3_gram155_right.bind (run row30328Orientation.signs 14 0x31206372327072b5b052b2a772a0a0b5b0528073b3a787b571a5ba75) = box30328_3_gram159_run0 :=
  box30328_3_gram159_run0_eq

private def box30328_3_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram159_run0 0 0 0 7 (98039955711042) false).map Grid.toRows)
private def box30328_3_gram159_left : Option (Grid 12) := box30328_3_gram159_leftRows.map Grid.ofRows
private theorem box30328_3_gram159_left_eq : splitChild? row30328Orientation.signs box30328_3_gram159_run0 0 0 0 7 (98039955711042) false = box30328_3_gram159_left := by decide +kernel

private def box30328_3_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram159_run0 0 0 0 7 (98039955711042) true).map Grid.toRows)
private def box30328_3_gram159_right : Option (Grid 12) := box30328_3_gram159_rightRows.map Grid.ofRows
private theorem box30328_3_gram159_right_eq : splitChild? row30328Orientation.signs box30328_3_gram159_run0 0 0 0 7 (98039955711042) true = box30328_3_gram159_right := by decide +kernel

private def box30328_3_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram159_left.bind (run row30328Orientation.signs 32 0x87657683658386738763657253728752873282a072a032a063708730531063b8a8b782b680b6b376a2b572b5a8758675b2756572a3723172a0726072b052b271b071a051a1b071b072a063703270823065207120a0b7a2b572b571a5a1726072b05272a071303120b2a7b0a772b5a072b27172a032707130))).map Grid.toRows)
private def box30328_3_gram160_run0 : Option (Grid 12) := box30328_3_gram160_run0Rows.map Grid.ofRows
private theorem box30328_3_gram160_run0_eq : (box30328_3_gram159_left.bind (run row30328Orientation.signs 32 0x87657683658386738763657253728752873282a072a032a063708730531063b8a8b782b680b6b376a2b572b5a8758675b2756572a3723172a0726072b052b271b071a051a1b071b072a063703270823065207120a0b7a2b572b571a5a1726072b05272a071303120b2a7b0a772b5a072b27172a032707130)) = box30328_3_gram160_run0 := by decide +kernel

private def box30328_3_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram160_run0.bind (run row30328Orientation.signs 28 0x87657683658386738763657253728752873282a072a032a063708730531063b8a8b782b680b6b376a2b572b5a8758675b2756572a3723172))).map Grid.toRows)
private def box30328_3_gram160_run32 : Option (Grid 12) := box30328_3_gram160_run32Rows.map Grid.ofRows
private theorem box30328_3_gram160_run32_eq : (box30328_3_gram160_run0.bind (run row30328Orientation.signs 28 0x87657683658386738763657253728752873282a072a032a063708730531063b8a8b782b680b6b376a2b572b5a8758675b2756572a3723172)) = box30328_3_gram160_run32 := by decide +kernel

private theorem box30328_3_gram160_run : box30328_3_gram159_left.bind (run row30328Orientation.signs 60 0x87657683658386738763657253728752873282a072a032a063708730531063b8a8b782b680b6b376a2b572b5a8758675b2756572a3723172a0726072b052b271b071a051a1b071b072a063703270823065207120a0b7a2b572b571a5a1726072b05272a071303120b2a7b0a772b5a072b27172a032707130) = box30328_3_gram160_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x87657683658386738763657253728752873282a072a032a063708730531063b8a8b782b680b6b376a2b572b5a8758675b2756572a3723172a0726072b052b271b071a051a1b071b072a063703270823065207120a0b7a2b572b571a5a1726072b05272a071303120b2a7b0a772b5a072b27172a032707130 box30328_3_gram160_run0_eq (box30328_3_gram160_run32_eq)

def box30328_3_gram160 : Tree 12 := .close 60 0x87657683658386738763657253728752873282a072a032a063708730531063b8a8b782b680b6b376a2b572b5a8758675b2756572a3723172a0726072b052b271b071a051a1b071b072a063703270823065207120a0b7a2b572b571a5a1726072b05272a071303120b2a7b0a772b5a072b27172a032707130
private theorem box30328_3_gram160_checked : box30328_3_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram159_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram160_run (by decide +kernel)

private def box30328_3_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram159_right.bind (run row30328Orientation.signs 32 0x7063607272a06370763063b8b3a586756572a372a072607272a0327065205310a2b572b5b2753172a072607272a03270b2a772b571a5a172a072b2a072a071303120b0a7a0b5b0a5a07332707230))).map Grid.toRows)
private def box30328_3_gram161_run0 : Option (Grid 12) := box30328_3_gram161_run0Rows.map Grid.ofRows
private theorem box30328_3_gram161_run0_eq : (box30328_3_gram159_right.bind (run row30328Orientation.signs 32 0x7063607272a06370763063b8b3a586756572a372a072607272a0327065205310a2b572b5b2753172a072607272a03270b2a772b571a5a172a072b2a072a071303120b0a7a0b5b0a5a07332707230)) = box30328_3_gram161_run0 := by decide +kernel

private def box30328_3_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram161_run0.bind (run row30328Orientation.signs 7 0x7063607272a06370763063b8b3a5))).map Grid.toRows)
private def box30328_3_gram161_run32 : Option (Grid 12) := box30328_3_gram161_run32Rows.map Grid.ofRows
private theorem box30328_3_gram161_run32_eq : (box30328_3_gram161_run0.bind (run row30328Orientation.signs 7 0x7063607272a06370763063b8b3a5)) = box30328_3_gram161_run32 := by decide +kernel

private theorem box30328_3_gram161_run : box30328_3_gram159_right.bind (run row30328Orientation.signs 39 0x7063607272a06370763063b8b3a586756572a372a072607272a0327065205310a2b572b5b2753172a072607272a03270b2a772b571a5a172a072b2a072a071303120b0a7a0b5b0a5a07332707230) = box30328_3_gram161_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x7063607272a06370763063b8b3a586756572a372a072607272a0327065205310a2b572b5b2753172a072607272a03270b2a772b571a5a172a072b2a072a071303120b0a7a0b5b0a5a07332707230 box30328_3_gram161_run0_eq (box30328_3_gram161_run32_eq)

def box30328_3_gram161 : Tree 12 := .close 39 0x7063607272a06370763063b8b3a586756572a372a072607272a0327065205310a2b572b5b2753172a072607272a03270b2a772b571a5a172a072b2a072a071303120b0a7a0b5b0a5a07332707230
private theorem box30328_3_gram161_checked : box30328_3_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram159_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram161_run (by decide +kernel)

def box30328_3_gram159 : Tree 12 := .split 14 0x31206372327072b5b052b2a772a0a0b5b0528073b3a787b571a5ba75 0 7 (98039955711042) box30328_3_gram160 box30328_3_gram161
private theorem box30328_3_gram159_checked : box30328_3_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram155_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram159_run box30328_3_gram159_left_eq box30328_3_gram159_right_eq box30328_3_gram160_checked box30328_3_gram161_checked

def box30328_3_gram155 : Tree 12 := .split 1 0xa073 5 7 (-135729048382044) box30328_3_gram156 box30328_3_gram159
private theorem box30328_3_gram155_checked : box30328_3_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram151_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram155_run box30328_3_gram155_left_eq box30328_3_gram155_right_eq box30328_3_gram156_checked box30328_3_gram159_checked

def box30328_3_gram151 : Tree 12 := .split 5 0xa05172b5a152b2512150 0 7 (86208089128671) box30328_3_gram152 box30328_3_gram155
theorem box30328_3_gram151_checked : box30328_3_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram150_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram151_run box30328_3_gram151_left_eq box30328_3_gram151_right_eq box30328_3_gram152_checked box30328_3_gram155_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
