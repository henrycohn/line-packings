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
private def box30328_18_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram9_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75))).map Grid.toRows)
private def box30328_18_gram39_run0 : Option (Grid 12) := box30328_18_gram39_run0Rows.map Grid.ofRows
private theorem box30328_18_gram39_run0_eq : (box30328_18_gram9_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75)) = box30328_18_gram39_run0 := by decide +kernel

private theorem box30328_18_gram39_run : box30328_18_gram9_right.bind (run row30328Orientation.signs 3 0x65a7a1b5ba75) = box30328_18_gram39_run0 :=
  box30328_18_gram39_run0_eq

private def box30328_18_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram39_run0 0 0 0 5 (92309950884086) false).map Grid.toRows)
private def box30328_18_gram39_left : Option (Grid 12) := box30328_18_gram39_leftRows.map Grid.ofRows
private theorem box30328_18_gram39_left_eq : splitChild? row30328Orientation.signs box30328_18_gram39_run0 0 0 0 5 (92309950884086) false = box30328_18_gram39_left := by decide +kernel

private def box30328_18_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram39_run0 0 0 0 5 (92309950884086) true).map Grid.toRows)
private def box30328_18_gram39_right : Option (Grid 12) := box30328_18_gram39_rightRows.map Grid.ofRows
private theorem box30328_18_gram39_right_eq : splitChild? row30328Orientation.signs box30328_18_gram39_run0 0 0 0 5 (92309950884086) true = box30328_18_gram39_right := by decide +kernel

private def box30328_18_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram39_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
private def box30328_18_gram40_run0 : Option (Grid 12) := box30328_18_gram40_run0Rows.map Grid.ofRows
private theorem box30328_18_gram40_run0_eq : (box30328_18_gram39_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_18_gram40_run0 := by decide +kernel

private theorem box30328_18_gram40_run : box30328_18_gram39_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_18_gram40_run0 :=
  box30328_18_gram40_run0_eq

private def box30328_18_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram40_run0 0 0 0 7 (92309950884086) false).map Grid.toRows)
private def box30328_18_gram40_left : Option (Grid 12) := box30328_18_gram40_leftRows.map Grid.ofRows
private theorem box30328_18_gram40_left_eq : splitChild? row30328Orientation.signs box30328_18_gram40_run0 0 0 0 7 (92309950884086) false = box30328_18_gram40_left := by decide +kernel

private def box30328_18_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram40_run0 0 0 0 7 (92309950884086) true).map Grid.toRows)
private def box30328_18_gram40_right : Option (Grid 12) := box30328_18_gram40_rightRows.map Grid.ofRows
private theorem box30328_18_gram40_right_eq : splitChild? row30328Orientation.signs box30328_18_gram40_run0 0 0 0 7 (92309950884086) true = box30328_18_gram40_right := by decide +kernel

private def box30328_18_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram40_left.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b052b210b0a7a0727250))).map Grid.toRows)
private def box30328_18_gram41_run0 : Option (Grid 12) := box30328_18_gram41_run0Rows.map Grid.ofRows
private theorem box30328_18_gram41_run0_eq : (box30328_18_gram40_left.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b052b210b0a7a0727250)) = box30328_18_gram41_run0 := by decide +kernel

private theorem box30328_18_gram41_run : box30328_18_gram40_left.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b5b052b210b0a7a0727250) = box30328_18_gram41_run0 :=
  box30328_18_gram41_run0_eq

def box30328_18_gram41 : Tree 12 := .close 8 0x50b7b0a7a0b5b052b210b0a7a0727250
private theorem box30328_18_gram41_checked : box30328_18_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram40_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram41_run (by decide +kernel)

private def box30328_18_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram40_right.bind (run row30328Orientation.signs 32 0xa1b771a5a072607272a07120a072a05172a0a1b771a5a072a0517120a1b771a572a07120a1b771a5a07272a07120a1b771a5a07272a07120a07272a0a07272a0a07272a0a07272507230))).map Grid.toRows)
private def box30328_18_gram42_run0 : Option (Grid 12) := box30328_18_gram42_run0Rows.map Grid.ofRows
private theorem box30328_18_gram42_run0_eq : (box30328_18_gram40_right.bind (run row30328Orientation.signs 32 0xa1b771a5a072607272a07120a072a05172a0a1b771a5a072a0517120a1b771a572a07120a1b771a5a07272a07120a1b771a5a07272a07120a07272a0a07272a0a07272a0a07272507230)) = box30328_18_gram42_run0 := by decide +kernel

private def box30328_18_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram42_run0.bind (run row30328Orientation.signs 5 0xa1b771a5a072607272a0))).map Grid.toRows)
private def box30328_18_gram42_run32 : Option (Grid 12) := box30328_18_gram42_run32Rows.map Grid.ofRows
private theorem box30328_18_gram42_run32_eq : (box30328_18_gram42_run0.bind (run row30328Orientation.signs 5 0xa1b771a5a072607272a0)) = box30328_18_gram42_run32 := by decide +kernel

private theorem box30328_18_gram42_run : box30328_18_gram40_right.bind (run row30328Orientation.signs 37 0xa1b771a5a072607272a07120a072a05172a0a1b771a5a072a0517120a1b771a572a07120a1b771a5a07272a07120a1b771a5a07272a07120a07272a0a07272a0a07272a0a07272507230) = box30328_18_gram42_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xa1b771a5a072607272a07120a072a05172a0a1b771a5a072a0517120a1b771a572a07120a1b771a5a07272a07120a1b771a5a07272a07120a07272a0a07272a0a07272a0a07272507230 box30328_18_gram42_run0_eq (box30328_18_gram42_run32_eq)

private def box30328_18_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram42_run32 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram42_left : Option (Grid 12) := box30328_18_gram42_leftRows.map Grid.ofRows
private theorem box30328_18_gram42_left_eq : splitChild? row30328Orientation.signs box30328_18_gram42_run32 0 0 5 7 (-143175304169175) false = box30328_18_gram42_left := by decide +kernel

private def box30328_18_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram42_run32 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram42_right : Option (Grid 12) := box30328_18_gram42_rightRows.map Grid.ofRows
private theorem box30328_18_gram42_right_eq : splitChild? row30328Orientation.signs box30328_18_gram42_run32 0 0 5 7 (-143175304169175) true = box30328_18_gram42_right := by decide +kernel

private def box30328_18_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram42_left.bind (run row30328Orientation.signs 10 0x70a5a075a072a0517210a1b771a5ba7572a07120))).map Grid.toRows)
private def box30328_18_gram43_run0 : Option (Grid 12) := box30328_18_gram43_run0Rows.map Grid.ofRows
private theorem box30328_18_gram43_run0_eq : (box30328_18_gram42_left.bind (run row30328Orientation.signs 10 0x70a5a075a072a0517210a1b771a5ba7572a07120)) = box30328_18_gram43_run0 := by decide +kernel

private theorem box30328_18_gram43_run : box30328_18_gram42_left.bind (run row30328Orientation.signs 10 0x70a5a075a072a0517210a1b771a5ba7572a07120) = box30328_18_gram43_run0 :=
  box30328_18_gram43_run0_eq

def box30328_18_gram43 : Tree 12 := .close 10 0x70a5a075a072a0517210a1b771a5ba7572a07120
private theorem box30328_18_gram43_checked : box30328_18_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram42_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram43_run (by decide +kernel)

private def box30328_18_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram42_right.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_18_gram44_run0 : Option (Grid 12) := box30328_18_gram44_run0Rows.map Grid.ofRows
private theorem box30328_18_gram44_run0_eq : (box30328_18_gram42_right.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_18_gram44_run0 := by decide +kernel

private theorem box30328_18_gram44_run : box30328_18_gram42_right.bind (run row30328Orientation.signs 2 0x60756570) = box30328_18_gram44_run0 :=
  box30328_18_gram44_run0_eq

def box30328_18_gram44 : Tree 12 := .close 2 0x60756570
private theorem box30328_18_gram44_checked : box30328_18_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram42_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram44_run (by decide +kernel)

def box30328_18_gram42 : Tree 12 := .split 37 0xa1b771a5a072607272a07120a072a05172a0a1b771a5a072a0517120a1b771a572a07120a1b771a5a07272a07120a1b771a5a07272a07120a07272a0a07272a0a07272a0a07272507230 5 7 (-143175304169175) box30328_18_gram43 box30328_18_gram44
private theorem box30328_18_gram42_checked : box30328_18_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram40_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram42_run box30328_18_gram42_left_eq box30328_18_gram42_right_eq box30328_18_gram43_checked box30328_18_gram44_checked

def box30328_18_gram40 : Tree 12 := .split 3 0xa052b0512150 0 7 (92309950884086) box30328_18_gram41 box30328_18_gram42
private theorem box30328_18_gram40_checked : box30328_18_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram39_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram40_run box30328_18_gram40_left_eq box30328_18_gram40_right_eq box30328_18_gram41_checked box30328_18_gram42_checked

private def box30328_18_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram39_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_18_gram45_run0 : Option (Grid 12) := box30328_18_gram45_run0Rows.map Grid.ofRows
private theorem box30328_18_gram45_run0_eq : (box30328_18_gram39_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_18_gram45_run0 := by decide +kernel

private theorem box30328_18_gram45_run : box30328_18_gram39_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_18_gram45_run0 :=
  box30328_18_gram45_run0_eq

private def box30328_18_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram45_run0 0 0 0 7 (92309950884086) false).map Grid.toRows)
private def box30328_18_gram45_left : Option (Grid 12) := box30328_18_gram45_leftRows.map Grid.ofRows
private theorem box30328_18_gram45_left_eq : splitChild? row30328Orientation.signs box30328_18_gram45_run0 0 0 0 7 (92309950884086) false = box30328_18_gram45_left := by decide +kernel

private def box30328_18_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram45_run0 0 0 0 7 (92309950884086) true).map Grid.toRows)
private def box30328_18_gram45_right : Option (Grid 12) := box30328_18_gram45_rightRows.map Grid.ofRows
private theorem box30328_18_gram45_right_eq : splitChild? row30328Orientation.signs box30328_18_gram45_run0 0 0 0 7 (92309950884086) true = box30328_18_gram45_right := by decide +kernel

private theorem box30328_18_gram46_run : box30328_18_gram45_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram45_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram45_left

private def box30328_18_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram45_left 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram46_left : Option (Grid 12) := box30328_18_gram46_leftRows.map Grid.ofRows
private theorem box30328_18_gram46_left_eq : splitChild? row30328Orientation.signs box30328_18_gram45_left 0 0 5 7 (-143175304169175) false = box30328_18_gram46_left := by decide +kernel

private def box30328_18_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram45_left 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram46_right : Option (Grid 12) := box30328_18_gram46_rightRows.map Grid.ofRows
private theorem box30328_18_gram46_right_eq : splitChild? row30328Orientation.signs box30328_18_gram45_left 0 0 5 7 (-143175304169175) true = box30328_18_gram46_right := by decide +kernel

private def box30328_18_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram46_left.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_18_gram47_run0 : Option (Grid 12) := box30328_18_gram47_run0Rows.map Grid.ofRows
private theorem box30328_18_gram47_run0_eq : (box30328_18_gram46_left.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75)) = box30328_18_gram47_run0 := by decide +kernel

private theorem box30328_18_gram47_run : box30328_18_gram46_left.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75) = box30328_18_gram47_run0 :=
  box30328_18_gram47_run0_eq

def box30328_18_gram47 : Tree 12 := .close 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75
private theorem box30328_18_gram47_checked : box30328_18_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram46_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram47_run (by decide +kernel)

private def box30328_18_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram46_right.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_18_gram48_run0 : Option (Grid 12) := box30328_18_gram48_run0Rows.map Grid.ofRows
private theorem box30328_18_gram48_run0_eq : (box30328_18_gram46_right.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75)) = box30328_18_gram48_run0 := by decide +kernel

private theorem box30328_18_gram48_run : box30328_18_gram46_right.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75) = box30328_18_gram48_run0 :=
  box30328_18_gram48_run0_eq

def box30328_18_gram48 : Tree 12 := .close 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75
private theorem box30328_18_gram48_checked : box30328_18_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram46_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram48_run (by decide +kernel)

def box30328_18_gram46 : Tree 12 := .split 0 0x0 5 7 (-143175304169175) box30328_18_gram47 box30328_18_gram48
private theorem box30328_18_gram46_checked : box30328_18_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram45_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram46_run box30328_18_gram46_left_eq box30328_18_gram46_right_eq box30328_18_gram47_checked box30328_18_gram48_checked

private def box30328_18_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram45_right.bind (run row30328Orientation.signs 13 0x712072a0a072a051a1b771a5a1b771a5a1b771a5712072507230))).map Grid.toRows)
private def box30328_18_gram49_run0 : Option (Grid 12) := box30328_18_gram49_run0Rows.map Grid.ofRows
private theorem box30328_18_gram49_run0_eq : (box30328_18_gram45_right.bind (run row30328Orientation.signs 13 0x712072a0a072a051a1b771a5a1b771a5a1b771a5712072507230)) = box30328_18_gram49_run0 := by decide +kernel

private theorem box30328_18_gram49_run : box30328_18_gram45_right.bind (run row30328Orientation.signs 13 0x712072a0a072a051a1b771a5a1b771a5a1b771a5712072507230) = box30328_18_gram49_run0 :=
  box30328_18_gram49_run0_eq

private def box30328_18_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram49_run0 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram49_left : Option (Grid 12) := box30328_18_gram49_leftRows.map Grid.ofRows
private theorem box30328_18_gram49_left_eq : splitChild? row30328Orientation.signs box30328_18_gram49_run0 0 0 5 7 (-143175304169175) false = box30328_18_gram49_left := by decide +kernel

private def box30328_18_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram49_run0 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram49_right : Option (Grid 12) := box30328_18_gram49_rightRows.map Grid.ofRows
private theorem box30328_18_gram49_right_eq : splitChild? row30328Orientation.signs box30328_18_gram49_run0 0 0 5 7 (-143175304169175) true = box30328_18_gram49_right := by decide +kernel

private def box30328_18_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram49_left.bind (run row30328Orientation.signs 22 0x70a5a075a072a051a120a0b7a2b572b5b275b052b2107210b0a771a5b052a05172a0a1b7b2a571a5ba75a072))).map Grid.toRows)
private def box30328_18_gram50_run0 : Option (Grid 12) := box30328_18_gram50_run0Rows.map Grid.ofRows
private theorem box30328_18_gram50_run0_eq : (box30328_18_gram49_left.bind (run row30328Orientation.signs 22 0x70a5a075a072a051a120a0b7a2b572b5b275b052b2107210b0a771a5b052a05172a0a1b7b2a571a5ba75a072)) = box30328_18_gram50_run0 := by decide +kernel

private theorem box30328_18_gram50_run : box30328_18_gram49_left.bind (run row30328Orientation.signs 22 0x70a5a075a072a051a120a0b7a2b572b5b275b052b2107210b0a771a5b052a05172a0a1b7b2a571a5ba75a072) = box30328_18_gram50_run0 :=
  box30328_18_gram50_run0_eq

def box30328_18_gram50 : Tree 12 := .close 22 0x70a5a075a072a051a120a0b7a2b572b5b275b052b2107210b0a771a5b052a05172a0a1b7b2a571a5ba75a072
private theorem box30328_18_gram50_checked : box30328_18_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram49_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram50_run (by decide +kernel)

private def box30328_18_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram49_right.bind (run row30328Orientation.signs 6 0x70b5b075b052b210b0a7ba75))).map Grid.toRows)
private def box30328_18_gram51_run0 : Option (Grid 12) := box30328_18_gram51_run0Rows.map Grid.ofRows
private theorem box30328_18_gram51_run0_eq : (box30328_18_gram49_right.bind (run row30328Orientation.signs 6 0x70b5b075b052b210b0a7ba75)) = box30328_18_gram51_run0 := by decide +kernel

private theorem box30328_18_gram51_run : box30328_18_gram49_right.bind (run row30328Orientation.signs 6 0x70b5b075b052b210b0a7ba75) = box30328_18_gram51_run0 :=
  box30328_18_gram51_run0_eq

def box30328_18_gram51 : Tree 12 := .close 6 0x70b5b075b052b210b0a7ba75
private theorem box30328_18_gram51_checked : box30328_18_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram51_run (by decide +kernel)

def box30328_18_gram49 : Tree 12 := .split 13 0x712072a0a072a051a1b771a5a1b771a5a1b771a5712072507230 5 7 (-143175304169175) box30328_18_gram50 box30328_18_gram51
private theorem box30328_18_gram49_checked : box30328_18_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram45_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram49_run box30328_18_gram49_left_eq box30328_18_gram49_right_eq box30328_18_gram50_checked box30328_18_gram51_checked

def box30328_18_gram45 : Tree 12 := .split 1 0x2150 0 7 (92309950884086) box30328_18_gram46 box30328_18_gram49
private theorem box30328_18_gram45_checked : box30328_18_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram39_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram45_run box30328_18_gram45_left_eq box30328_18_gram45_right_eq box30328_18_gram46_checked box30328_18_gram49_checked

def box30328_18_gram39 : Tree 12 := .split 3 0x65a7a1b5ba75 0 5 (92309950884086) box30328_18_gram40 box30328_18_gram45
theorem box30328_18_gram39_checked : box30328_18_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram9_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram39_run box30328_18_gram39_left_eq box30328_18_gram39_right_eq box30328_18_gram40_checked box30328_18_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
