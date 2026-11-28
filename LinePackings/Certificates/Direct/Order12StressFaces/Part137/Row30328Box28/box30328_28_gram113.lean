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
private def box30328_28_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram21_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_28_gram113_run0 : Option (Grid 12) := box30328_28_gram113_run0Rows.map Grid.ofRows
private theorem box30328_28_gram113_run0_eq : (box30328_28_gram21_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_28_gram113_run0 := by decide +kernel

private theorem box30328_28_gram113_run : box30328_28_gram21_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_28_gram113_run0 :=
  box30328_28_gram113_run0_eq

private def box30328_28_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram113_run0 0 0 0 5 (96415740332583) false).map Grid.toRows)
private def box30328_28_gram113_left : Option (Grid 12) := box30328_28_gram113_leftRows.map Grid.ofRows
private theorem box30328_28_gram113_left_eq : splitChild? row30328Orientation.signs box30328_28_gram113_run0 0 0 0 5 (96415740332583) false = box30328_28_gram113_left := by decide +kernel

private def box30328_28_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram113_run0 0 0 0 5 (96415740332583) true).map Grid.toRows)
private def box30328_28_gram113_right : Option (Grid 12) := box30328_28_gram113_rightRows.map Grid.ofRows
private theorem box30328_28_gram113_right_eq : splitChild? row30328Orientation.signs box30328_28_gram113_run0 0 0 0 5 (96415740332583) true = box30328_28_gram113_right := by decide +kernel

private def box30328_28_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram113_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
private def box30328_28_gram114_run0 : Option (Grid 12) := box30328_28_gram114_run0Rows.map Grid.ofRows
private theorem box30328_28_gram114_run0_eq : (box30328_28_gram113_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_28_gram114_run0 := by decide +kernel

private theorem box30328_28_gram114_run : box30328_28_gram113_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_28_gram114_run0 :=
  box30328_28_gram114_run0_eq

private def box30328_28_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram114_run0 0 0 0 7 (96415740332583) false).map Grid.toRows)
private def box30328_28_gram114_left : Option (Grid 12) := box30328_28_gram114_leftRows.map Grid.ofRows
private theorem box30328_28_gram114_left_eq : splitChild? row30328Orientation.signs box30328_28_gram114_run0 0 0 0 7 (96415740332583) false = box30328_28_gram114_left := by decide +kernel

private def box30328_28_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram114_run0 0 0 0 7 (96415740332583) true).map Grid.toRows)
private def box30328_28_gram114_right : Option (Grid 12) := box30328_28_gram114_rightRows.map Grid.ofRows
private theorem box30328_28_gram114_right_eq : splitChild? row30328Orientation.signs box30328_28_gram114_run0 0 0 0 7 (96415740332583) true = box30328_28_gram114_right := by decide +kernel

private def box30328_28_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram114_left.bind (run row30328Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30328_28_gram115_run0 : Option (Grid 12) := box30328_28_gram115_run0Rows.map Grid.ofRows
private theorem box30328_28_gram115_run0_eq : (box30328_28_gram114_left.bind (run row30328Orientation.signs 1 0xb0a7)) = box30328_28_gram115_run0 := by decide +kernel

private theorem box30328_28_gram115_run : box30328_28_gram114_left.bind (run row30328Orientation.signs 1 0xb0a7) = box30328_28_gram115_run0 :=
  box30328_28_gram115_run0_eq

private def box30328_28_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram115_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram115_left : Option (Grid 12) := box30328_28_gram115_leftRows.map Grid.ofRows
private theorem box30328_28_gram115_left_eq : splitChild? row30328Orientation.signs box30328_28_gram115_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram115_left := by decide +kernel

private def box30328_28_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram115_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram115_right : Option (Grid 12) := box30328_28_gram115_rightRows.map Grid.ofRows
private theorem box30328_28_gram115_right_eq : splitChild? row30328Orientation.signs box30328_28_gram115_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram115_right := by decide +kernel

private def box30328_28_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram115_left.bind (run row30328Orientation.signs 11 0xa075a072a05172a0a120a0b7b0a772b5b2a5ba75a072))).map Grid.toRows)
private def box30328_28_gram116_run0 : Option (Grid 12) := box30328_28_gram116_run0Rows.map Grid.ofRows
private theorem box30328_28_gram116_run0_eq : (box30328_28_gram115_left.bind (run row30328Orientation.signs 11 0xa075a072a05172a0a120a0b7b0a772b5b2a5ba75a072)) = box30328_28_gram116_run0 := by decide +kernel

private theorem box30328_28_gram116_run : box30328_28_gram115_left.bind (run row30328Orientation.signs 11 0xa075a072a05172a0a120a0b7b0a772b5b2a5ba75a072) = box30328_28_gram116_run0 :=
  box30328_28_gram116_run0_eq

def box30328_28_gram116 : Tree 12 := .close 11 0xa075a072a05172a0a120a0b7b0a772b5b2a5ba75a072
private theorem box30328_28_gram116_checked : box30328_28_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram115_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram116_run (by decide +kernel)

private def box30328_28_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram115_right.bind (run row30328Orientation.signs 4 0x50b7b0a7a0b5ba75))).map Grid.toRows)
private def box30328_28_gram117_run0 : Option (Grid 12) := box30328_28_gram117_run0Rows.map Grid.ofRows
private theorem box30328_28_gram117_run0_eq : (box30328_28_gram115_right.bind (run row30328Orientation.signs 4 0x50b7b0a7a0b5ba75)) = box30328_28_gram117_run0 := by decide +kernel

private theorem box30328_28_gram117_run : box30328_28_gram115_right.bind (run row30328Orientation.signs 4 0x50b7b0a7a0b5ba75) = box30328_28_gram117_run0 :=
  box30328_28_gram117_run0_eq

def box30328_28_gram117 : Tree 12 := .close 4 0x50b7b0a7a0b5ba75
private theorem box30328_28_gram117_checked : box30328_28_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram115_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram117_run (by decide +kernel)

def box30328_28_gram115 : Tree 12 := .split 1 0xb0a7 5 7 (-148820689048518) box30328_28_gram116 box30328_28_gram117
private theorem box30328_28_gram115_checked : box30328_28_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram114_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram115_run box30328_28_gram115_left_eq box30328_28_gram115_right_eq box30328_28_gram116_checked box30328_28_gram117_checked

private def box30328_28_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram114_right.bind (run row30328Orientation.signs 5 0xa07272a6a073a6727230))).map Grid.toRows)
private def box30328_28_gram118_run0 : Option (Grid 12) := box30328_28_gram118_run0Rows.map Grid.ofRows
private theorem box30328_28_gram118_run0_eq : (box30328_28_gram114_right.bind (run row30328Orientation.signs 5 0xa07272a6a073a6727230)) = box30328_28_gram118_run0 := by decide +kernel

private theorem box30328_28_gram118_run : box30328_28_gram114_right.bind (run row30328Orientation.signs 5 0xa07272a6a073a6727230) = box30328_28_gram118_run0 :=
  box30328_28_gram118_run0_eq

private def box30328_28_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram118_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram118_left : Option (Grid 12) := box30328_28_gram118_leftRows.map Grid.ofRows
private theorem box30328_28_gram118_left_eq : splitChild? row30328Orientation.signs box30328_28_gram118_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram118_left := by decide +kernel

private def box30328_28_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram118_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram118_right : Option (Grid 12) := box30328_28_gram118_rightRows.map Grid.ofRows
private theorem box30328_28_gram118_right_eq : splitChild? row30328Orientation.signs box30328_28_gram118_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram118_right := by decide +kernel

private def box30328_28_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram118_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_28_gram119_run0 : Option (Grid 12) := box30328_28_gram119_run0Rows.map Grid.ofRows
private theorem box30328_28_gram119_run0_eq : (box30328_28_gram118_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_28_gram119_run0 := by decide +kernel

private theorem box30328_28_gram119_run : box30328_28_gram118_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_28_gram119_run0 :=
  box30328_28_gram119_run0_eq

private def box30328_28_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram119_run0 0 0 0 5 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram119_left : Option (Grid 12) := box30328_28_gram119_leftRows.map Grid.ofRows
private theorem box30328_28_gram119_left_eq : splitChild? row30328Orientation.signs box30328_28_gram119_run0 0 0 0 5 (85142843986937) false = box30328_28_gram119_left := by decide +kernel

private def box30328_28_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram119_run0 0 0 0 5 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram119_right : Option (Grid 12) := box30328_28_gram119_rightRows.map Grid.ofRows
private theorem box30328_28_gram119_right_eq : splitChild? row30328Orientation.signs box30328_28_gram119_run0 0 0 0 5 (85142843986937) true = box30328_28_gram119_right := by decide +kernel

private def box30328_28_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram119_left.bind (run row30328Orientation.signs 8 0xa075a0b7a0b5b0a5a0b7b0a7a052b051))).map Grid.toRows)
private def box30328_28_gram120_run0 : Option (Grid 12) := box30328_28_gram120_run0Rows.map Grid.ofRows
private theorem box30328_28_gram120_run0_eq : (box30328_28_gram119_left.bind (run row30328Orientation.signs 8 0xa075a0b7a0b5b0a5a0b7b0a7a052b051)) = box30328_28_gram120_run0 := by decide +kernel

private theorem box30328_28_gram120_run : box30328_28_gram119_left.bind (run row30328Orientation.signs 8 0xa075a0b7a0b5b0a5a0b7b0a7a052b051) = box30328_28_gram120_run0 :=
  box30328_28_gram120_run0_eq

def box30328_28_gram120 : Tree 12 := .close 8 0xa075a0b7a0b5b0a5a0b7b0a7a052b051
private theorem box30328_28_gram120_checked : box30328_28_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram119_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram120_run (by decide +kernel)

private def box30328_28_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram119_right.bind (run row30328Orientation.signs 20 0x70a5a075a072a051a1b77120721071a5a1b77120721071a5a1b771a572a07120a072a05172502150))).map Grid.toRows)
private def box30328_28_gram121_run0 : Option (Grid 12) := box30328_28_gram121_run0Rows.map Grid.ofRows
private theorem box30328_28_gram121_run0_eq : (box30328_28_gram119_right.bind (run row30328Orientation.signs 20 0x70a5a075a072a051a1b77120721071a5a1b77120721071a5a1b771a572a07120a072a05172502150)) = box30328_28_gram121_run0 := by decide +kernel

private theorem box30328_28_gram121_run : box30328_28_gram119_right.bind (run row30328Orientation.signs 20 0x70a5a075a072a051a1b77120721071a5a1b77120721071a5a1b771a572a07120a072a05172502150) = box30328_28_gram121_run0 :=
  box30328_28_gram121_run0_eq

def box30328_28_gram121 : Tree 12 := .close 20 0x70a5a075a072a051a1b77120721071a5a1b77120721071a5a1b771a572a07120a072a05172502150
private theorem box30328_28_gram121_checked : box30328_28_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram119_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram121_run (by decide +kernel)

def box30328_28_gram119 : Tree 12 := .split 2 0xa1b5ba75 0 5 (85142843986937) box30328_28_gram120 box30328_28_gram121
private theorem box30328_28_gram119_checked : box30328_28_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram118_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram119_run box30328_28_gram119_left_eq box30328_28_gram119_right_eq box30328_28_gram120_checked box30328_28_gram121_checked

private def box30328_28_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram118_right.bind (run row30328Orientation.signs 7 0x75a0a0b7a0b5b0a5a0b7b0a7ba75))).map Grid.toRows)
private def box30328_28_gram122_run0 : Option (Grid 12) := box30328_28_gram122_run0Rows.map Grid.ofRows
private theorem box30328_28_gram122_run0_eq : (box30328_28_gram118_right.bind (run row30328Orientation.signs 7 0x75a0a0b7a0b5b0a5a0b7b0a7ba75)) = box30328_28_gram122_run0 := by decide +kernel

private theorem box30328_28_gram122_run : box30328_28_gram118_right.bind (run row30328Orientation.signs 7 0x75a0a0b7a0b5b0a5a0b7b0a7ba75) = box30328_28_gram122_run0 :=
  box30328_28_gram122_run0_eq

def box30328_28_gram122 : Tree 12 := .close 7 0x75a0a0b7a0b5b0a5a0b7b0a7ba75
private theorem box30328_28_gram122_checked : box30328_28_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram118_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram122_run (by decide +kernel)

def box30328_28_gram118 : Tree 12 := .split 5 0xa07272a6a073a6727230 5 7 (-148820689048518) box30328_28_gram119 box30328_28_gram122
private theorem box30328_28_gram118_checked : box30328_28_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram114_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram118_run box30328_28_gram118_left_eq box30328_28_gram118_right_eq box30328_28_gram119_checked box30328_28_gram122_checked

def box30328_28_gram114 : Tree 12 := .split 3 0xa052b0512150 0 7 (96415740332583) box30328_28_gram115 box30328_28_gram118
private theorem box30328_28_gram114_checked : box30328_28_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram114_run box30328_28_gram114_left_eq box30328_28_gram114_right_eq box30328_28_gram115_checked box30328_28_gram118_checked

private def box30328_28_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram113_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_28_gram123_run0 : Option (Grid 12) := box30328_28_gram123_run0Rows.map Grid.ofRows
private theorem box30328_28_gram123_run0_eq : (box30328_28_gram113_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_28_gram123_run0 := by decide +kernel

private theorem box30328_28_gram123_run : box30328_28_gram113_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_28_gram123_run0 :=
  box30328_28_gram123_run0_eq

private def box30328_28_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram123_run0 0 0 0 7 (96415740332583) false).map Grid.toRows)
private def box30328_28_gram123_left : Option (Grid 12) := box30328_28_gram123_leftRows.map Grid.ofRows
private theorem box30328_28_gram123_left_eq : splitChild? row30328Orientation.signs box30328_28_gram123_run0 0 0 0 7 (96415740332583) false = box30328_28_gram123_left := by decide +kernel

private def box30328_28_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram123_run0 0 0 0 7 (96415740332583) true).map Grid.toRows)
private def box30328_28_gram123_right : Option (Grid 12) := box30328_28_gram123_rightRows.map Grid.ofRows
private theorem box30328_28_gram123_right_eq : splitChild? row30328Orientation.signs box30328_28_gram123_run0 0 0 0 7 (96415740332583) true = box30328_28_gram123_right := by decide +kernel

private def box30328_28_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram123_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_28_gram124_run0 : Option (Grid 12) := box30328_28_gram124_run0Rows.map Grid.ofRows
private theorem box30328_28_gram124_run0_eq : (box30328_28_gram123_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_28_gram124_run0 := by decide +kernel

private theorem box30328_28_gram124_run : box30328_28_gram123_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_28_gram124_run0 :=
  box30328_28_gram124_run0_eq

private def box30328_28_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram124_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram124_left : Option (Grid 12) := box30328_28_gram124_leftRows.map Grid.ofRows
private theorem box30328_28_gram124_left_eq : splitChild? row30328Orientation.signs box30328_28_gram124_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram124_left := by decide +kernel

private def box30328_28_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram124_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram124_right : Option (Grid 12) := box30328_28_gram124_rightRows.map Grid.ofRows
private theorem box30328_28_gram124_right_eq : splitChild? row30328Orientation.signs box30328_28_gram124_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram124_right := by decide +kernel

private def box30328_28_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram124_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_28_gram125_run0 : Option (Grid 12) := box30328_28_gram125_run0Rows.map Grid.ofRows
private theorem box30328_28_gram125_run0_eq : (box30328_28_gram124_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75)) = box30328_28_gram125_run0 := by decide +kernel

private theorem box30328_28_gram125_run : box30328_28_gram124_left.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75) = box30328_28_gram125_run0 :=
  box30328_28_gram125_run0_eq

def box30328_28_gram125 : Tree 12 := .close 12 0x70a5a075a051a1b7a0b7a072b052712072b5b2a571a5ba75
private theorem box30328_28_gram125_checked : box30328_28_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram124_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram125_run (by decide +kernel)

private def box30328_28_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram124_right.bind (run row30328Orientation.signs 13 0xa075a0727251a05171507120a1b772a6a6b572b5b2a571a5ba75))).map Grid.toRows)
private def box30328_28_gram126_run0 : Option (Grid 12) := box30328_28_gram126_run0Rows.map Grid.ofRows
private theorem box30328_28_gram126_run0_eq : (box30328_28_gram124_right.bind (run row30328Orientation.signs 13 0xa075a0727251a05171507120a1b772a6a6b572b5b2a571a5ba75)) = box30328_28_gram126_run0 := by decide +kernel

private theorem box30328_28_gram126_run : box30328_28_gram124_right.bind (run row30328Orientation.signs 13 0xa075a0727251a05171507120a1b772a6a6b572b5b2a571a5ba75) = box30328_28_gram126_run0 :=
  box30328_28_gram126_run0_eq

def box30328_28_gram126 : Tree 12 := .close 13 0xa075a0727251a05171507120a1b772a6a6b572b5b2a571a5ba75
private theorem box30328_28_gram126_checked : box30328_28_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram124_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram126_run (by decide +kernel)

def box30328_28_gram124 : Tree 12 := .split 1 0x7120 5 7 (-148820689048518) box30328_28_gram125 box30328_28_gram126
private theorem box30328_28_gram124_checked : box30328_28_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram123_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram124_run box30328_28_gram124_left_eq box30328_28_gram124_right_eq box30328_28_gram125_checked box30328_28_gram126_checked

private def box30328_28_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram123_right.bind (run row30328Orientation.signs 4 0x712072a6a6727230))).map Grid.toRows)
private def box30328_28_gram127_run0 : Option (Grid 12) := box30328_28_gram127_run0Rows.map Grid.ofRows
private theorem box30328_28_gram127_run0_eq : (box30328_28_gram123_right.bind (run row30328Orientation.signs 4 0x712072a6a6727230)) = box30328_28_gram127_run0 := by decide +kernel

private theorem box30328_28_gram127_run : box30328_28_gram123_right.bind (run row30328Orientation.signs 4 0x712072a6a6727230) = box30328_28_gram127_run0 :=
  box30328_28_gram127_run0_eq

private def box30328_28_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram127_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram127_left : Option (Grid 12) := box30328_28_gram127_leftRows.map Grid.ofRows
private theorem box30328_28_gram127_left_eq : splitChild? row30328Orientation.signs box30328_28_gram127_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram127_left := by decide +kernel

private def box30328_28_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram127_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram127_right : Option (Grid 12) := box30328_28_gram127_rightRows.map Grid.ofRows
private theorem box30328_28_gram127_right_eq : splitChild? row30328Orientation.signs box30328_28_gram127_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram127_right := by decide +kernel

private def box30328_28_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram127_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram128_run0 : Option (Grid 12) := box30328_28_gram128_run0Rows.map Grid.ofRows
private theorem box30328_28_gram128_run0_eq : (box30328_28_gram127_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_28_gram128_run0 := by decide +kernel

private theorem box30328_28_gram128_run : box30328_28_gram127_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_28_gram128_run0 :=
  box30328_28_gram128_run0_eq

private def box30328_28_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram128_run0 0 0 0 5 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram128_left : Option (Grid 12) := box30328_28_gram128_leftRows.map Grid.ofRows
private theorem box30328_28_gram128_left_eq : splitChild? row30328Orientation.signs box30328_28_gram128_run0 0 0 0 5 (107688636678228) false = box30328_28_gram128_left := by decide +kernel

private def box30328_28_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram128_run0 0 0 0 5 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram128_right : Option (Grid 12) := box30328_28_gram128_rightRows.map Grid.ofRows
private theorem box30328_28_gram128_right_eq : splitChild? row30328Orientation.signs box30328_28_gram128_run0 0 0 0 5 (107688636678228) true = box30328_28_gram128_right := by decide +kernel

private def box30328_28_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram128_left.bind (run row30328Orientation.signs 32 0x72517150713031207210321031b7b3a5b1a5a175a37253207120321053a7a2b572b571a5b275a175a372a1723172b2713270721071a5a1727120312072b5b2a7721071a5a1b732707120721072a0a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_28_gram129_run0 : Option (Grid 12) := box30328_28_gram129_run0Rows.map Grid.ofRows
private theorem box30328_28_gram129_run0_eq : (box30328_28_gram128_left.bind (run row30328Orientation.signs 32 0x72517150713031207210321031b7b3a5b1a5a175a37253207120321053a7a2b572b571a5b275a175a372a1723172b2713270721071a5a1727120312072b5b2a7721071a5a1b732707120721072a0a0b7b0a7b052a0512150)) = box30328_28_gram129_run0 := by decide +kernel

private def box30328_28_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram129_run0.bind (run row30328Orientation.signs 12 0x72517150713031207210321031b7b3a5b1a5a175a3725320))).map Grid.toRows)
private def box30328_28_gram129_run32 : Option (Grid 12) := box30328_28_gram129_run32Rows.map Grid.ofRows
private theorem box30328_28_gram129_run32_eq : (box30328_28_gram129_run0.bind (run row30328Orientation.signs 12 0x72517150713031207210321031b7b3a5b1a5a175a3725320)) = box30328_28_gram129_run32 := by decide +kernel

private theorem box30328_28_gram129_run : box30328_28_gram128_left.bind (run row30328Orientation.signs 44 0x72517150713031207210321031b7b3a5b1a5a175a37253207120321053a7a2b572b571a5b275a175a372a1723172b2713270721071a5a1727120312072b5b2a7721071a5a1b732707120721072a0a0b7b0a7b052a0512150) = box30328_28_gram129_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x72517150713031207210321031b7b3a5b1a5a175a37253207120321053a7a2b572b571a5b275a175a372a1723172b2713270721071a5a1727120312072b5b2a7721071a5a1b732707120721072a0a0b7b0a7b052a0512150 box30328_28_gram129_run0_eq (box30328_28_gram129_run32_eq)

def box30328_28_gram129 : Tree 12 := .close 44 0x72517150713031207210321031b7b3a5b1a5a175a37253207120321053a7a2b572b571a5b275a175a372a1723172b2713270721071a5a1727120312072b5b2a7721071a5a1b732707120721072a0a0b7b0a7b052a0512150
private theorem box30328_28_gram129_checked : box30328_28_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram128_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram129_run (by decide +kernel)

private def box30328_28_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram128_right.bind (run row30328Orientation.signs 6 0x721071a5a1b7712031202150))).map Grid.toRows)
private def box30328_28_gram130_run0 : Option (Grid 12) := box30328_28_gram130_run0Rows.map Grid.ofRows
private theorem box30328_28_gram130_run0_eq : (box30328_28_gram128_right.bind (run row30328Orientation.signs 6 0x721071a5a1b7712031202150)) = box30328_28_gram130_run0 := by decide +kernel

private theorem box30328_28_gram130_run : box30328_28_gram128_right.bind (run row30328Orientation.signs 6 0x721071a5a1b7712031202150) = box30328_28_gram130_run0 :=
  box30328_28_gram130_run0_eq

private def box30328_28_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram130_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram130_left : Option (Grid 12) := box30328_28_gram130_leftRows.map Grid.ofRows
private theorem box30328_28_gram130_left_eq : splitChild? row30328Orientation.signs box30328_28_gram130_run0 0 0 0 7 (107688636678228) false = box30328_28_gram130_left := by decide +kernel

private def box30328_28_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram130_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram130_right : Option (Grid 12) := box30328_28_gram130_rightRows.map Grid.ofRows
private theorem box30328_28_gram130_right_eq : splitChild? row30328Orientation.signs box30328_28_gram130_run0 0 0 0 7 (107688636678228) true = box30328_28_gram130_right := by decide +kernel

private def box30328_28_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram130_left.bind (run row30328Orientation.signs 3 0x517071507120))).map Grid.toRows)
private def box30328_28_gram131_run0 : Option (Grid 12) := box30328_28_gram131_run0Rows.map Grid.ofRows
private theorem box30328_28_gram131_run0_eq : (box30328_28_gram130_left.bind (run row30328Orientation.signs 3 0x517071507120)) = box30328_28_gram131_run0 := by decide +kernel

private theorem box30328_28_gram131_run : box30328_28_gram130_left.bind (run row30328Orientation.signs 3 0x517071507120) = box30328_28_gram131_run0 :=
  box30328_28_gram131_run0_eq

def box30328_28_gram131 : Tree 12 := .close 3 0x517071507120
private theorem box30328_28_gram131_checked : box30328_28_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram130_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram131_run (by decide +kernel)

private def box30328_28_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram130_right.bind (run row30328Orientation.signs 28 0x658386536572637272515370715071305320321053b73170b3103172b052b271b07132707210b0a7b1a571a5a175a1207120a073a0727230))).map Grid.toRows)
private def box30328_28_gram132_run0 : Option (Grid 12) := box30328_28_gram132_run0Rows.map Grid.ofRows
private theorem box30328_28_gram132_run0_eq : (box30328_28_gram130_right.bind (run row30328Orientation.signs 28 0x658386536572637272515370715071305320321053b73170b3103172b052b271b07132707210b0a7b1a571a5a175a1207120a073a0727230)) = box30328_28_gram132_run0 := by decide +kernel

private theorem box30328_28_gram132_run : box30328_28_gram130_right.bind (run row30328Orientation.signs 28 0x658386536572637272515370715071305320321053b73170b3103172b052b271b07132707210b0a7b1a571a5a175a1207120a073a0727230) = box30328_28_gram132_run0 :=
  box30328_28_gram132_run0_eq

def box30328_28_gram132 : Tree 12 := .close 28 0x658386536572637272515370715071305320321053b73170b3103172b052b271b07132707210b0a7b1a571a5a175a1207120a073a0727230
private theorem box30328_28_gram132_checked : box30328_28_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram130_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram132_run (by decide +kernel)

def box30328_28_gram130 : Tree 12 := .split 6 0x721071a5a1b7712031202150 0 7 (107688636678228) box30328_28_gram131 box30328_28_gram132
private theorem box30328_28_gram130_checked : box30328_28_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram128_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram130_run box30328_28_gram130_left_eq box30328_28_gram130_right_eq box30328_28_gram131_checked box30328_28_gram132_checked

def box30328_28_gram128 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (107688636678228) box30328_28_gram129 box30328_28_gram130
private theorem box30328_28_gram128_checked : box30328_28_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram127_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram128_run box30328_28_gram128_left_eq box30328_28_gram128_right_eq box30328_28_gram129_checked box30328_28_gram130_checked

private def box30328_28_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram127_right.bind (run row30328Orientation.signs 11 0x75a0a0b7a0b5b052b210b0a7b052a051a1b771a5ba75))).map Grid.toRows)
private def box30328_28_gram133_run0 : Option (Grid 12) := box30328_28_gram133_run0Rows.map Grid.ofRows
private theorem box30328_28_gram133_run0_eq : (box30328_28_gram127_right.bind (run row30328Orientation.signs 11 0x75a0a0b7a0b5b052b210b0a7b052a051a1b771a5ba75)) = box30328_28_gram133_run0 := by decide +kernel

private theorem box30328_28_gram133_run : box30328_28_gram127_right.bind (run row30328Orientation.signs 11 0x75a0a0b7a0b5b052b210b0a7b052a051a1b771a5ba75) = box30328_28_gram133_run0 :=
  box30328_28_gram133_run0_eq

def box30328_28_gram133 : Tree 12 := .close 11 0x75a0a0b7a0b5b052b210b0a7b052a051a1b771a5ba75
private theorem box30328_28_gram133_checked : box30328_28_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram127_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram133_run (by decide +kernel)

def box30328_28_gram127 : Tree 12 := .split 4 0x712072a6a6727230 5 7 (-148820689048518) box30328_28_gram128 box30328_28_gram133
private theorem box30328_28_gram127_checked : box30328_28_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram123_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram127_run box30328_28_gram127_left_eq box30328_28_gram127_right_eq box30328_28_gram128_checked box30328_28_gram133_checked

def box30328_28_gram123 : Tree 12 := .split 1 0x2150 0 7 (96415740332583) box30328_28_gram124 box30328_28_gram127
private theorem box30328_28_gram123_checked : box30328_28_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram113_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram123_run box30328_28_gram123_left_eq box30328_28_gram123_right_eq box30328_28_gram124_checked box30328_28_gram127_checked

def box30328_28_gram113 : Tree 12 := .split 2 0xa1b5ba75 0 5 (96415740332583) box30328_28_gram114 box30328_28_gram123
theorem box30328_28_gram113_checked : box30328_28_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram21_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram113_run box30328_28_gram113_left_eq box30328_28_gram113_right_eq box30328_28_gram114_checked box30328_28_gram123_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
