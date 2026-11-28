module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram9_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_17_gram39_run0 : Option (Grid 12) := box30328_17_gram39_run0Rows.map Grid.ofRows
private theorem box30328_17_gram39_run0_eq : (box30328_17_gram9_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_17_gram39_run0 := by decide +kernel

private theorem box30328_17_gram39_run : box30328_17_gram9_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_17_gram39_run0 :=
  box30328_17_gram39_run0_eq

private def box30328_17_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram39_run0 0 0 0 5 (91901038730146) false).map Grid.toRows)
private def box30328_17_gram39_left : Option (Grid 12) := box30328_17_gram39_leftRows.map Grid.ofRows
private theorem box30328_17_gram39_left_eq : splitChild? row30328Orientation.signs box30328_17_gram39_run0 0 0 0 5 (91901038730146) false = box30328_17_gram39_left := by decide +kernel

private def box30328_17_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram39_run0 0 0 0 5 (91901038730146) true).map Grid.toRows)
private def box30328_17_gram39_right : Option (Grid 12) := box30328_17_gram39_rightRows.map Grid.ofRows
private theorem box30328_17_gram39_right_eq : splitChild? row30328Orientation.signs box30328_17_gram39_run0 0 0 0 5 (91901038730146) true = box30328_17_gram39_right := by decide +kernel

private def box30328_17_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram39_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150))).map Grid.toRows)
private def box30328_17_gram40_run0 : Option (Grid 12) := box30328_17_gram40_run0Rows.map Grid.ofRows
private theorem box30328_17_gram40_run0_eq : (box30328_17_gram39_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150)) = box30328_17_gram40_run0 := by decide +kernel

private theorem box30328_17_gram40_run : box30328_17_gram39_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150) = box30328_17_gram40_run0 :=
  box30328_17_gram40_run0_eq

private def box30328_17_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram40_run0 0 0 0 7 (91901038730146) false).map Grid.toRows)
private def box30328_17_gram40_left : Option (Grid 12) := box30328_17_gram40_leftRows.map Grid.ofRows
private theorem box30328_17_gram40_left_eq : splitChild? row30328Orientation.signs box30328_17_gram40_run0 0 0 0 7 (91901038730146) false = box30328_17_gram40_left := by decide +kernel

private def box30328_17_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram40_run0 0 0 0 7 (91901038730146) true).map Grid.toRows)
private def box30328_17_gram40_right : Option (Grid 12) := box30328_17_gram40_rightRows.map Grid.ofRows
private theorem box30328_17_gram40_right_eq : splitChild? row30328Orientation.signs box30328_17_gram40_run0 0 0 0 7 (91901038730146) true = box30328_17_gram40_right := by decide +kernel

private def box30328_17_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram40_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7))).map Grid.toRows)
private def box30328_17_gram41_run0 : Option (Grid 12) := box30328_17_gram41_run0Rows.map Grid.ofRows
private theorem box30328_17_gram41_run0_eq : (box30328_17_gram40_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7)) = box30328_17_gram41_run0 := by decide +kernel

private theorem box30328_17_gram41_run : box30328_17_gram40_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7) = box30328_17_gram41_run0 :=
  box30328_17_gram41_run0_eq

def box30328_17_gram41 : Tree 12 := .close 3 0xb07575b0b0a7
private theorem box30328_17_gram41_checked : box30328_17_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram40_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram41_run (by decide +kernel)

private def box30328_17_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram40_right.bind (run row30328Orientation.signs 32 0x53a772b571a5a372a1b7b2a732707120721071a572a0a1b771a5a072a0517120a1b772a0a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272507230))).map Grid.toRows)
private def box30328_17_gram42_run0 : Option (Grid 12) := box30328_17_gram42_run0Rows.map Grid.ofRows
private theorem box30328_17_gram42_run0_eq : (box30328_17_gram40_right.bind (run row30328Orientation.signs 32 0x53a772b571a5a372a1b7b2a732707120721071a572a0a1b771a5a072a0517120a1b772a0a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272507230)) = box30328_17_gram42_run0 := by decide +kernel

private def box30328_17_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram42_run0.bind (run row30328Orientation.signs 14 0x53a772b571a5a372a1b7b2a732707120721071a572a0a1b771a5a072))).map Grid.toRows)
private def box30328_17_gram42_run32 : Option (Grid 12) := box30328_17_gram42_run32Rows.map Grid.ofRows
private theorem box30328_17_gram42_run32_eq : (box30328_17_gram42_run0.bind (run row30328Orientation.signs 14 0x53a772b571a5a372a1b7b2a732707120721071a572a0a1b771a5a072)) = box30328_17_gram42_run32 := by decide +kernel

private theorem box30328_17_gram42_run : box30328_17_gram40_right.bind (run row30328Orientation.signs 46 0x53a772b571a5a372a1b7b2a732707120721071a572a0a1b771a5a072a0517120a1b772a0a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272507230) = box30328_17_gram42_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x53a772b571a5a372a1b7b2a732707120721071a572a0a1b771a5a072a0517120a1b772a0a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272507230 box30328_17_gram42_run0_eq (box30328_17_gram42_run32_eq)

private def box30328_17_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram42_run32 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram42_left : Option (Grid 12) := box30328_17_gram42_leftRows.map Grid.ofRows
private theorem box30328_17_gram42_left_eq : splitChild? row30328Orientation.signs box30328_17_gram42_run32 0 0 5 7 (-142641634079700) false = box30328_17_gram42_left := by decide +kernel

private def box30328_17_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram42_run32 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram42_right : Option (Grid 12) := box30328_17_gram42_rightRows.map Grid.ofRows
private theorem box30328_17_gram42_right_eq : splitChild? row30328Orientation.signs box30328_17_gram42_run32 0 0 5 7 (-142641634079700) true = box30328_17_gram42_right := by decide +kernel

private def box30328_17_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram42_left.bind (run row30328Orientation.signs 22 0x7150753053207120321053b731b750b7b0a772b5b3a571a5b0a5ba75a372a072a05132705320712031207210))).map Grid.toRows)
private def box30328_17_gram43_run0 : Option (Grid 12) := box30328_17_gram43_run0Rows.map Grid.ofRows
private theorem box30328_17_gram43_run0_eq : (box30328_17_gram42_left.bind (run row30328Orientation.signs 22 0x7150753053207120321053b731b750b7b0a772b5b3a571a5b0a5ba75a372a072a05132705320712031207210)) = box30328_17_gram43_run0 := by decide +kernel

private theorem box30328_17_gram43_run : box30328_17_gram42_left.bind (run row30328Orientation.signs 22 0x7150753053207120321053b731b750b7b0a772b5b3a571a5b0a5ba75a372a072a05132705320712031207210) = box30328_17_gram43_run0 :=
  box30328_17_gram43_run0_eq

def box30328_17_gram43 : Tree 12 := .close 22 0x7150753053207120321053b731b750b7b0a772b5b3a571a5b0a5ba75a372a072a05132705320712031207210
private theorem box30328_17_gram43_checked : box30328_17_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram42_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram43_run (by decide +kernel)

private def box30328_17_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram42_right.bind (run row30328Orientation.signs 2 0x72517150))).map Grid.toRows)
private def box30328_17_gram44_run0 : Option (Grid 12) := box30328_17_gram44_run0Rows.map Grid.ofRows
private theorem box30328_17_gram44_run0_eq : (box30328_17_gram42_right.bind (run row30328Orientation.signs 2 0x72517150)) = box30328_17_gram44_run0 := by decide +kernel

private theorem box30328_17_gram44_run : box30328_17_gram42_right.bind (run row30328Orientation.signs 2 0x72517150) = box30328_17_gram44_run0 :=
  box30328_17_gram44_run0_eq

def box30328_17_gram44 : Tree 12 := .close 2 0x72517150
private theorem box30328_17_gram44_checked : box30328_17_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram42_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram44_run (by decide +kernel)

def box30328_17_gram42 : Tree 12 := .split 46 0x53a772b571a5a372a1b7b2a732707120721071a572a0a1b771a5a072a0517120a1b772a0a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272507230 5 7 (-142641634079700) box30328_17_gram43 box30328_17_gram44
private theorem box30328_17_gram42_checked : box30328_17_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram40_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram42_run box30328_17_gram42_left_eq box30328_17_gram42_right_eq box30328_17_gram43_checked box30328_17_gram44_checked

def box30328_17_gram40 : Tree 12 := .split 4 0xa0b5a052b0512150 0 7 (91901038730146) box30328_17_gram41 box30328_17_gram42
private theorem box30328_17_gram40_checked : box30328_17_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram39_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram40_run box30328_17_gram40_left_eq box30328_17_gram40_right_eq box30328_17_gram41_checked box30328_17_gram42_checked

private def box30328_17_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram39_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_17_gram45_run0 : Option (Grid 12) := box30328_17_gram45_run0Rows.map Grid.ofRows
private theorem box30328_17_gram45_run0_eq : (box30328_17_gram39_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_17_gram45_run0 := by decide +kernel

private theorem box30328_17_gram45_run : box30328_17_gram39_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_17_gram45_run0 :=
  box30328_17_gram45_run0_eq

private def box30328_17_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram45_run0 0 0 0 7 (91901038730146) false).map Grid.toRows)
private def box30328_17_gram45_left : Option (Grid 12) := box30328_17_gram45_leftRows.map Grid.ofRows
private theorem box30328_17_gram45_left_eq : splitChild? row30328Orientation.signs box30328_17_gram45_run0 0 0 0 7 (91901038730146) false = box30328_17_gram45_left := by decide +kernel

private def box30328_17_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram45_run0 0 0 0 7 (91901038730146) true).map Grid.toRows)
private def box30328_17_gram45_right : Option (Grid 12) := box30328_17_gram45_rightRows.map Grid.ofRows
private theorem box30328_17_gram45_right_eq : splitChild? row30328Orientation.signs box30328_17_gram45_run0 0 0 0 7 (91901038730146) true = box30328_17_gram45_right := by decide +kernel

private theorem box30328_17_gram46_run : box30328_17_gram45_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram45_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram45_left

private def box30328_17_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram45_left 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram46_left : Option (Grid 12) := box30328_17_gram46_leftRows.map Grid.ofRows
private theorem box30328_17_gram46_left_eq : splitChild? row30328Orientation.signs box30328_17_gram45_left 0 0 5 7 (-142641634079700) false = box30328_17_gram46_left := by decide +kernel

private def box30328_17_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram45_left 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram46_right : Option (Grid 12) := box30328_17_gram46_rightRows.map Grid.ofRows
private theorem box30328_17_gram46_right_eq : splitChild? row30328Orientation.signs box30328_17_gram45_left 0 0 5 7 (-142641634079700) true = box30328_17_gram46_right := by decide +kernel

private def box30328_17_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram46_left.bind (run row30328Orientation.signs 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram47_run0 : Option (Grid 12) := box30328_17_gram47_run0Rows.map Grid.ofRows
private theorem box30328_17_gram47_run0_eq : (box30328_17_gram46_left.bind (run row30328Orientation.signs 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75)) = box30328_17_gram47_run0 := by decide +kernel

private theorem box30328_17_gram47_run : box30328_17_gram46_left.bind (run row30328Orientation.signs 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75) = box30328_17_gram47_run0 :=
  box30328_17_gram47_run0_eq

def box30328_17_gram47 : Tree 12 := .close 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75
private theorem box30328_17_gram47_checked : box30328_17_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram46_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram47_run (by decide +kernel)

private def box30328_17_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram46_right.bind (run row30328Orientation.signs 12 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram48_run0 : Option (Grid 12) := box30328_17_gram48_run0Rows.map Grid.ofRows
private theorem box30328_17_gram48_run0_eq : (box30328_17_gram46_right.bind (run row30328Orientation.signs 12 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a5ba75)) = box30328_17_gram48_run0 := by decide +kernel

private theorem box30328_17_gram48_run : box30328_17_gram46_right.bind (run row30328Orientation.signs 12 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a5ba75) = box30328_17_gram48_run0 :=
  box30328_17_gram48_run0_eq

def box30328_17_gram48 : Tree 12 := .close 12 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a5ba75
private theorem box30328_17_gram48_checked : box30328_17_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram46_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram48_run (by decide +kernel)

def box30328_17_gram46 : Tree 12 := .split 0 0x0 5 7 (-142641634079700) box30328_17_gram47 box30328_17_gram48
private theorem box30328_17_gram46_checked : box30328_17_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram45_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram46_run box30328_17_gram46_left_eq box30328_17_gram46_right_eq box30328_17_gram47_checked box30328_17_gram48_checked

private def box30328_17_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram45_right.bind (run row30328Orientation.signs 9 0xa051a1b771a5a1b771a5a1b7712072507230))).map Grid.toRows)
private def box30328_17_gram49_run0 : Option (Grid 12) := box30328_17_gram49_run0Rows.map Grid.ofRows
private theorem box30328_17_gram49_run0_eq : (box30328_17_gram45_right.bind (run row30328Orientation.signs 9 0xa051a1b771a5a1b771a5a1b7712072507230)) = box30328_17_gram49_run0 := by decide +kernel

private theorem box30328_17_gram49_run : box30328_17_gram45_right.bind (run row30328Orientation.signs 9 0xa051a1b771a5a1b771a5a1b7712072507230) = box30328_17_gram49_run0 :=
  box30328_17_gram49_run0_eq

private def box30328_17_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram49_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram49_left : Option (Grid 12) := box30328_17_gram49_leftRows.map Grid.ofRows
private theorem box30328_17_gram49_left_eq : splitChild? row30328Orientation.signs box30328_17_gram49_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram49_left := by decide +kernel

private def box30328_17_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram49_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram49_right : Option (Grid 12) := box30328_17_gram49_rightRows.map Grid.ofRows
private theorem box30328_17_gram49_right_eq : splitChild? row30328Orientation.signs box30328_17_gram49_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram49_right := by decide +kernel

private def box30328_17_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram49_left.bind (run row30328Orientation.signs 19 0xa075a0725071a051a1207120a0b772b5b275b052b2107210b0a771a5a051a1b771a5ba7572a0))).map Grid.toRows)
private def box30328_17_gram50_run0 : Option (Grid 12) := box30328_17_gram50_run0Rows.map Grid.ofRows
private theorem box30328_17_gram50_run0_eq : (box30328_17_gram49_left.bind (run row30328Orientation.signs 19 0xa075a0725071a051a1207120a0b772b5b275b052b2107210b0a771a5a051a1b771a5ba7572a0)) = box30328_17_gram50_run0 := by decide +kernel

private theorem box30328_17_gram50_run : box30328_17_gram49_left.bind (run row30328Orientation.signs 19 0xa075a0725071a051a1207120a0b772b5b275b052b2107210b0a771a5a051a1b771a5ba7572a0) = box30328_17_gram50_run0 :=
  box30328_17_gram50_run0_eq

def box30328_17_gram50 : Tree 12 := .close 19 0xa075a0725071a051a1207120a0b772b5b275b052b2107210b0a771a5a051a1b771a5ba7572a0
private theorem box30328_17_gram50_checked : box30328_17_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram49_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram50_run (by decide +kernel)

private def box30328_17_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram49_right.bind (run row30328Orientation.signs 6 0x70b5b075b052b210b0a7ba75))).map Grid.toRows)
private def box30328_17_gram51_run0 : Option (Grid 12) := box30328_17_gram51_run0Rows.map Grid.ofRows
private theorem box30328_17_gram51_run0_eq : (box30328_17_gram49_right.bind (run row30328Orientation.signs 6 0x70b5b075b052b210b0a7ba75)) = box30328_17_gram51_run0 := by decide +kernel

private theorem box30328_17_gram51_run : box30328_17_gram49_right.bind (run row30328Orientation.signs 6 0x70b5b075b052b210b0a7ba75) = box30328_17_gram51_run0 :=
  box30328_17_gram51_run0_eq

def box30328_17_gram51 : Tree 12 := .close 6 0x70b5b075b052b210b0a7ba75
private theorem box30328_17_gram51_checked : box30328_17_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram51_run (by decide +kernel)

def box30328_17_gram49 : Tree 12 := .split 9 0xa051a1b771a5a1b771a5a1b7712072507230 5 7 (-142641634079700) box30328_17_gram50 box30328_17_gram51
private theorem box30328_17_gram49_checked : box30328_17_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram45_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram49_run box30328_17_gram49_left_eq box30328_17_gram49_right_eq box30328_17_gram50_checked box30328_17_gram51_checked

def box30328_17_gram45 : Tree 12 := .split 1 0x2150 0 7 (91901038730146) box30328_17_gram46 box30328_17_gram49
private theorem box30328_17_gram45_checked : box30328_17_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram39_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram45_run box30328_17_gram45_left_eq box30328_17_gram45_right_eq box30328_17_gram46_checked box30328_17_gram49_checked

def box30328_17_gram39 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (91901038730146) box30328_17_gram40 box30328_17_gram45
theorem box30328_17_gram39_checked : box30328_17_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram9_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram39_run box30328_17_gram39_left_eq box30328_17_gram39_right_eq box30328_17_gram40_checked box30328_17_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
