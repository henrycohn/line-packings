module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram91_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram115_run0 : Option (Grid 12) := box30328_7_gram115_run0Rows.map Grid.ofRows
private theorem box30328_7_gram115_run0_eq : (box30328_7_gram91_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_7_gram115_run0 := by decide +kernel

private theorem box30328_7_gram115_run : box30328_7_gram91_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_7_gram115_run0 :=
  box30328_7_gram115_run0_eq

private def box30328_7_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram115_run0 0 0 0 5 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram115_left : Option (Grid 12) := box30328_7_gram115_leftRows.map Grid.ofRows
private theorem box30328_7_gram115_left_eq : splitChild? row30328Orientation.signs box30328_7_gram115_run0 0 0 0 5 (134803401766387) false = box30328_7_gram115_left := by decide +kernel

private def box30328_7_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram115_run0 0 0 0 5 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram115_right : Option (Grid 12) := box30328_7_gram115_rightRows.map Grid.ofRows
private theorem box30328_7_gram115_right_eq : splitChild? row30328Orientation.signs box30328_7_gram115_run0 0 0 0 5 (134803401766387) true = box30328_7_gram115_right := by decide +kernel

private def box30328_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram115_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_7_gram116_run0 : Option (Grid 12) := box30328_7_gram116_run0Rows.map Grid.ofRows
private theorem box30328_7_gram116_run0_eq : (box30328_7_gram115_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_7_gram116_run0 := by decide +kernel

private theorem box30328_7_gram116_run : box30328_7_gram115_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_7_gram116_run0 :=
  box30328_7_gram116_run0_eq

private def box30328_7_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram116_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram116_left : Option (Grid 12) := box30328_7_gram116_leftRows.map Grid.ofRows
private theorem box30328_7_gram116_left_eq : splitChild? row30328Orientation.signs box30328_7_gram116_run0 0 0 0 7 (87828585099816) false = box30328_7_gram116_left := by decide +kernel

private def box30328_7_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram116_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram116_right : Option (Grid 12) := box30328_7_gram116_rightRows.map Grid.ofRows
private theorem box30328_7_gram116_right_eq : splitChild? row30328Orientation.signs box30328_7_gram116_run0 0 0 0 7 (87828585099816) true = box30328_7_gram116_right := by decide +kernel

private theorem box30328_7_gram117_run : box30328_7_gram116_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram116_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram116_left

private def box30328_7_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram116_left 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram117_left : Option (Grid 12) := box30328_7_gram117_leftRows.map Grid.ofRows
private theorem box30328_7_gram117_left_eq : splitChild? row30328Orientation.signs box30328_7_gram116_left 0 0 5 7 (-137600055727039) false = box30328_7_gram117_left := by decide +kernel

private def box30328_7_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram116_left 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram117_right : Option (Grid 12) := box30328_7_gram117_rightRows.map Grid.ofRows
private theorem box30328_7_gram117_right_eq : splitChild? row30328Orientation.signs box30328_7_gram116_left 0 0 5 7 (-137600055727039) true = box30328_7_gram117_right := by decide +kernel

private def box30328_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram117_left.bind (run row30328Orientation.signs 13 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_7_gram118_run0 : Option (Grid 12) := box30328_7_gram118_run0Rows.map Grid.ofRows
private theorem box30328_7_gram118_run0_eq : (box30328_7_gram117_left.bind (run row30328Orientation.signs 13 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75)) = box30328_7_gram118_run0 := by decide +kernel

private theorem box30328_7_gram118_run : box30328_7_gram117_left.bind (run row30328Orientation.signs 13 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75) = box30328_7_gram118_run0 :=
  box30328_7_gram118_run0_eq

def box30328_7_gram118 : Tree 12 := .close 13 0xa075a0727251a05172a07150712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_7_gram118_checked : box30328_7_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram117_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram118_run (by decide +kernel)

private def box30328_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram117_right.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_7_gram119_run0 : Option (Grid 12) := box30328_7_gram119_run0Rows.map Grid.ofRows
private theorem box30328_7_gram119_run0_eq : (box30328_7_gram117_right.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75)) = box30328_7_gram119_run0 := by decide +kernel

private theorem box30328_7_gram119_run : box30328_7_gram117_right.bind (run row30328Orientation.signs 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75) = box30328_7_gram119_run0 :=
  box30328_7_gram119_run0_eq

def box30328_7_gram119 : Tree 12 := .close 11 0xa075a0727251a0517150712072b5a1b5b2a571a5ba75
private theorem box30328_7_gram119_checked : box30328_7_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram117_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram119_run (by decide +kernel)

def box30328_7_gram117 : Tree 12 := .split 0 0x0 5 7 (-137600055727039) box30328_7_gram118 box30328_7_gram119
private theorem box30328_7_gram117_checked : box30328_7_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram116_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram117_run box30328_7_gram117_left_eq box30328_7_gram117_right_eq box30328_7_gram118_checked box30328_7_gram119_checked

private def box30328_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram116_right.bind (run row30328Orientation.signs 3 0x7120a0737230))).map Grid.toRows)
private def box30328_7_gram120_run0 : Option (Grid 12) := box30328_7_gram120_run0Rows.map Grid.ofRows
private theorem box30328_7_gram120_run0_eq : (box30328_7_gram116_right.bind (run row30328Orientation.signs 3 0x7120a0737230)) = box30328_7_gram120_run0 := by decide +kernel

private theorem box30328_7_gram120_run : box30328_7_gram116_right.bind (run row30328Orientation.signs 3 0x7120a0737230) = box30328_7_gram120_run0 :=
  box30328_7_gram120_run0_eq

private def box30328_7_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram120_run0 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram120_left : Option (Grid 12) := box30328_7_gram120_leftRows.map Grid.ofRows
private theorem box30328_7_gram120_left_eq : splitChild? row30328Orientation.signs box30328_7_gram120_run0 0 0 5 7 (-137600055727039) false = box30328_7_gram120_left := by decide +kernel

private def box30328_7_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram120_run0 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram120_right : Option (Grid 12) := box30328_7_gram120_rightRows.map Grid.ofRows
private theorem box30328_7_gram120_right_eq : splitChild? row30328Orientation.signs box30328_7_gram120_run0 0 0 5 7 (-137600055727039) true = box30328_7_gram120_right := by decide +kernel

private def box30328_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram120_left.bind (run row30328Orientation.signs 28 0x70a5a075a072507171b075a072a0a0b7a2b572b571a5b052a051a1b0b2a0a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram121_run0 : Option (Grid 12) := box30328_7_gram121_run0Rows.map Grid.ofRows
private theorem box30328_7_gram121_run0_eq : (box30328_7_gram120_left.bind (run row30328Orientation.signs 28 0x70a5a075a072507171b075a072a0a0b7a2b572b571a5b052a051a1b0b2a0a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_7_gram121_run0 := by decide +kernel

private theorem box30328_7_gram121_run : box30328_7_gram120_left.bind (run row30328Orientation.signs 28 0x70a5a075a072507171b075a072a0a0b7a2b572b571a5b052a051a1b0b2a0a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_7_gram121_run0 :=
  box30328_7_gram121_run0_eq

def box30328_7_gram121 : Tree 12 := .close 28 0x70a5a075a072507171b075a072a0a0b7a2b572b571a5b052a051a1b0b2a0a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_7_gram121_checked : box30328_7_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram120_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram121_run (by decide +kernel)

private def box30328_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram120_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75))).map Grid.toRows)
private def box30328_7_gram122_run0 : Option (Grid 12) := box30328_7_gram122_run0Rows.map Grid.ofRows
private theorem box30328_7_gram122_run0_eq : (box30328_7_gram120_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75)) = box30328_7_gram122_run0 := by decide +kernel

private theorem box30328_7_gram122_run : box30328_7_gram120_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75) = box30328_7_gram122_run0 :=
  box30328_7_gram122_run0_eq

def box30328_7_gram122 : Tree 12 := .close 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75
private theorem box30328_7_gram122_checked : box30328_7_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram120_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram122_run (by decide +kernel)

def box30328_7_gram120 : Tree 12 := .split 3 0x7120a0737230 5 7 (-137600055727039) box30328_7_gram121 box30328_7_gram122
private theorem box30328_7_gram120_checked : box30328_7_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram116_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram120_run box30328_7_gram120_left_eq box30328_7_gram120_right_eq box30328_7_gram121_checked box30328_7_gram122_checked

def box30328_7_gram116 : Tree 12 := .split 3 0xb052a0512150 0 7 (87828585099816) box30328_7_gram117 box30328_7_gram120
private theorem box30328_7_gram116_checked : box30328_7_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram115_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram116_run box30328_7_gram116_left_eq box30328_7_gram116_right_eq box30328_7_gram117_checked box30328_7_gram120_checked

private def box30328_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram115_right.bind (run row30328Orientation.signs 1 0x6120))).map Grid.toRows)
private def box30328_7_gram123_run0 : Option (Grid 12) := box30328_7_gram123_run0Rows.map Grid.ofRows
private theorem box30328_7_gram123_run0_eq : (box30328_7_gram115_right.bind (run row30328Orientation.signs 1 0x6120)) = box30328_7_gram123_run0 := by decide +kernel

private theorem box30328_7_gram123_run : box30328_7_gram115_right.bind (run row30328Orientation.signs 1 0x6120) = box30328_7_gram123_run0 :=
  box30328_7_gram123_run0_eq

private def box30328_7_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram123_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram123_left : Option (Grid 12) := box30328_7_gram123_leftRows.map Grid.ofRows
private theorem box30328_7_gram123_left_eq : splitChild? row30328Orientation.signs box30328_7_gram123_run0 0 0 0 7 (87828585099816) false = box30328_7_gram123_left := by decide +kernel

private def box30328_7_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram123_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram123_right : Option (Grid 12) := box30328_7_gram123_rightRows.map Grid.ofRows
private theorem box30328_7_gram123_right_eq : splitChild? row30328Orientation.signs box30328_7_gram123_run0 0 0 0 7 (87828585099816) true = box30328_7_gram123_right := by decide +kernel

private theorem box30328_7_gram124_run : box30328_7_gram123_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram123_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram123_left

private def box30328_7_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram123_left 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram124_left : Option (Grid 12) := box30328_7_gram124_leftRows.map Grid.ofRows
private theorem box30328_7_gram124_left_eq : splitChild? row30328Orientation.signs box30328_7_gram123_left 0 0 5 7 (-137600055727039) false = box30328_7_gram124_left := by decide +kernel

private def box30328_7_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram123_left 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram124_right : Option (Grid 12) := box30328_7_gram124_rightRows.map Grid.ofRows
private theorem box30328_7_gram124_right_eq : splitChild? row30328Orientation.signs box30328_7_gram123_left 0 0 5 7 (-137600055727039) true = box30328_7_gram124_right := by decide +kernel

private def box30328_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram124_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram125_run0 : Option (Grid 12) := box30328_7_gram125_run0Rows.map Grid.ofRows
private theorem box30328_7_gram125_run0_eq : (box30328_7_gram124_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_7_gram125_run0 := by decide +kernel

private theorem box30328_7_gram125_run : box30328_7_gram124_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75) = box30328_7_gram125_run0 :=
  box30328_7_gram125_run0_eq

def box30328_7_gram125 : Tree 12 := .close 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_7_gram125_checked : box30328_7_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram124_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram125_run (by decide +kernel)

private def box30328_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram124_right.bind (run row30328Orientation.signs 14 0xa076a6b5a0756052a0516570a1b771a56052712065b772b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram126_run0 : Option (Grid 12) := box30328_7_gram126_run0Rows.map Grid.ofRows
private theorem box30328_7_gram126_run0_eq : (box30328_7_gram124_right.bind (run row30328Orientation.signs 14 0xa076a6b5a0756052a0516570a1b771a56052712065b772b5b2a5ba75)) = box30328_7_gram126_run0 := by decide +kernel

private theorem box30328_7_gram126_run : box30328_7_gram124_right.bind (run row30328Orientation.signs 14 0xa076a6b5a0756052a0516570a1b771a56052712065b772b5b2a5ba75) = box30328_7_gram126_run0 :=
  box30328_7_gram126_run0_eq

def box30328_7_gram126 : Tree 12 := .close 14 0xa076a6b5a0756052a0516570a1b771a56052712065b772b5b2a5ba75
private theorem box30328_7_gram126_checked : box30328_7_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram124_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram126_run (by decide +kernel)

def box30328_7_gram124 : Tree 12 := .split 0 0x0 5 7 (-137600055727039) box30328_7_gram125 box30328_7_gram126
private theorem box30328_7_gram124_checked : box30328_7_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram123_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram124_run box30328_7_gram124_left_eq box30328_7_gram124_right_eq box30328_7_gram125_checked box30328_7_gram126_checked

private def box30328_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram123_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_7_gram127_run0 : Option (Grid 12) := box30328_7_gram127_run0Rows.map Grid.ofRows
private theorem box30328_7_gram127_run0_eq : (box30328_7_gram123_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_7_gram127_run0 := by decide +kernel

private theorem box30328_7_gram127_run : box30328_7_gram123_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_7_gram127_run0 :=
  box30328_7_gram127_run0_eq

private def box30328_7_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram127_run0 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram127_left : Option (Grid 12) := box30328_7_gram127_leftRows.map Grid.ofRows
private theorem box30328_7_gram127_left_eq : splitChild? row30328Orientation.signs box30328_7_gram127_run0 0 0 5 7 (-137600055727039) false = box30328_7_gram127_left := by decide +kernel

private def box30328_7_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram127_run0 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram127_right : Option (Grid 12) := box30328_7_gram127_rightRows.map Grid.ofRows
private theorem box30328_7_gram127_right_eq : splitChild? row30328Orientation.signs box30328_7_gram127_run0 0 0 5 7 (-137600055727039) true = box30328_7_gram127_right := by decide +kernel

private def box30328_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram127_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram128_run0 : Option (Grid 12) := box30328_7_gram128_run0Rows.map Grid.ofRows
private theorem box30328_7_gram128_run0_eq : (box30328_7_gram127_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_7_gram128_run0 := by decide +kernel

private theorem box30328_7_gram128_run : box30328_7_gram127_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_7_gram128_run0 :=
  box30328_7_gram128_run0_eq

private def box30328_7_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram128_run0 0 0 0 5 (146547105933030) false).map Grid.toRows)
private def box30328_7_gram128_left : Option (Grid 12) := box30328_7_gram128_leftRows.map Grid.ofRows
private theorem box30328_7_gram128_left_eq : splitChild? row30328Orientation.signs box30328_7_gram128_run0 0 0 0 5 (146547105933030) false = box30328_7_gram128_left := by decide +kernel

private def box30328_7_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram128_run0 0 0 0 5 (146547105933030) true).map Grid.toRows)
private def box30328_7_gram128_right : Option (Grid 12) := box30328_7_gram128_rightRows.map Grid.ofRows
private theorem box30328_7_gram128_right_eq : splitChild? row30328Orientation.signs box30328_7_gram128_run0 0 0 0 5 (146547105933030) true = box30328_7_gram128_right := by decide +kernel

private def box30328_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram128_left.bind (run row30328Orientation.signs 32 0x7680867087608650873060b880b68675876587b380a3a8738073a8536572a37253726072b07172a032a0b3707120b3105310a0b7b0a7a2b572b5b1a571a5b275a175a3723172b052b271a05172a032a0a370a1207120a0b772b5b052b271a051a1b072a07120a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_7_gram129_run0 : Option (Grid 12) := box30328_7_gram129_run0Rows.map Grid.ofRows
private theorem box30328_7_gram129_run0_eq : (box30328_7_gram128_left.bind (run row30328Orientation.signs 32 0x7680867087608650873060b880b68675876587b380a3a8738073a8536572a37253726072b07172a032a0b3707120b3105310a0b7b0a7a2b572b5b1a571a5b275a175a3723172b052b271a05172a032a0a370a1207120a0b772b5b052b271a051a1b072a07120a0b7b0a7b052a0512150)) = box30328_7_gram129_run0 := by decide +kernel

private def box30328_7_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram129_run0.bind (run row30328Orientation.signs 24 0x7680867087608650873060b880b68675876587b380a3a8738073a8536572a37253726072b07172a032a0b3707120b310))).map Grid.toRows)
private def box30328_7_gram129_run32 : Option (Grid 12) := box30328_7_gram129_run32Rows.map Grid.ofRows
private theorem box30328_7_gram129_run32_eq : (box30328_7_gram129_run0.bind (run row30328Orientation.signs 24 0x7680867087608650873060b880b68675876587b380a3a8738073a8536572a37253726072b07172a032a0b3707120b310)) = box30328_7_gram129_run32 := by decide +kernel

private theorem box30328_7_gram129_run : box30328_7_gram128_left.bind (run row30328Orientation.signs 56 0x7680867087608650873060b880b68675876587b380a3a8738073a8536572a37253726072b07172a032a0b3707120b3105310a0b7b0a7a2b572b5b1a571a5b275a175a3723172b052b271a05172a032a0a370a1207120a0b772b5b052b271a051a1b072a07120a0b7b0a7b052a0512150) = box30328_7_gram129_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x7680867087608650873060b880b68675876587b380a3a8738073a8536572a37253726072b07172a032a0b3707120b3105310a0b7b0a7a2b572b5b1a571a5b275a175a3723172b052b271a05172a032a0a370a1207120a0b772b5b052b271a051a1b072a07120a0b7b0a7b052a0512150 box30328_7_gram129_run0_eq (box30328_7_gram129_run32_eq)

def box30328_7_gram129 : Tree 12 := .close 56 0x7680867087608650873060b880b68675876587b380a3a8738073a8536572a37253726072b07172a032a0b3707120b3105310a0b7b0a7a2b572b5b1a571a5b275a175a3723172b052b271a05172a032a0a370a1207120a0b772b5b052b271a051a1b072a07120a0b7b0a7b052a0512150
private theorem box30328_7_gram129_checked : box30328_7_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram128_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram129_run (by decide +kernel)

private def box30328_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram128_right.bind (run row30328Orientation.signs 32 0x632060b880b6327672b563856085b2656583807386536572637272a032a0531063b853b7a2b5867587656572a3723172a07260726571b271b071a05171b0b3a072a032a072b571a5a372a1726172a072b052b271a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150))).map Grid.toRows)
private def box30328_7_gram130_run0 : Option (Grid 12) := box30328_7_gram130_run0Rows.map Grid.ofRows
private theorem box30328_7_gram130_run0_eq : (box30328_7_gram128_right.bind (run row30328Orientation.signs 32 0x632060b880b6327672b563856085b2656583807386536572637272a032a0531063b853b7a2b5867587656572a3723172a07260726571b271b071a05171b0b3a072a032a072b571a5a372a1726172a072b052b271a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150)) = box30328_7_gram130_run0 := by decide +kernel

private def box30328_7_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram130_run0.bind (run row30328Orientation.signs 31 0x632060b880b6327672b563856085b2656583807386536572637272a032a0531063b853b7a2b5867587656572a3723172a07260726571b271b071a05171b0))).map Grid.toRows)
private def box30328_7_gram130_run32 : Option (Grid 12) := box30328_7_gram130_run32Rows.map Grid.ofRows
private theorem box30328_7_gram130_run32_eq : (box30328_7_gram130_run0.bind (run row30328Orientation.signs 31 0x632060b880b6327672b563856085b2656583807386536572637272a032a0531063b853b7a2b5867587656572a3723172a07260726571b271b071a05171b0)) = box30328_7_gram130_run32 := by decide +kernel

private theorem box30328_7_gram130_run : box30328_7_gram128_right.bind (run row30328Orientation.signs 63 0x632060b880b6327672b563856085b2656583807386536572637272a032a0531063b853b7a2b5867587656572a3723172a07260726571b271b071a05171b0b3a072a032a072b571a5a372a1726172a072b052b271a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150) = box30328_7_gram130_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x632060b880b6327672b563856085b2656583807386536572637272a032a0531063b853b7a2b5867587656572a3723172a07260726571b271b071a05171b0b3a072a032a072b571a5a372a1726172a072b052b271a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150 box30328_7_gram130_run0_eq (box30328_7_gram130_run32_eq)

def box30328_7_gram130 : Tree 12 := .close 63 0x632060b880b6327672b563856085b2656583807386536572637272a032a0531063b853b7a2b5867587656572a3723172a07260726571b271b071a05171b0b3a072a032a072b571a5a372a1726172a072b052b271a051a1b071b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150
private theorem box30328_7_gram130_checked : box30328_7_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram128_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram130_run (by decide +kernel)

def box30328_7_gram128 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (146547105933030) box30328_7_gram129 box30328_7_gram130
private theorem box30328_7_gram128_checked : box30328_7_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram127_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram128_run box30328_7_gram128_left_eq box30328_7_gram128_right_eq box30328_7_gram129_checked box30328_7_gram130_checked

private def box30328_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram127_right.bind (run row30328Orientation.signs 4 0x72a0a0b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram131_run0 : Option (Grid 12) := box30328_7_gram131_run0Rows.map Grid.ofRows
private theorem box30328_7_gram131_run0_eq : (box30328_7_gram127_right.bind (run row30328Orientation.signs 4 0x72a0a0b5b2a5ba75)) = box30328_7_gram131_run0 := by decide +kernel

private theorem box30328_7_gram131_run : box30328_7_gram127_right.bind (run row30328Orientation.signs 4 0x72a0a0b5b2a5ba75) = box30328_7_gram131_run0 :=
  box30328_7_gram131_run0_eq

private def box30328_7_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram131_run0 0 0 0 5 (146547105933030) false).map Grid.toRows)
private def box30328_7_gram131_left : Option (Grid 12) := box30328_7_gram131_leftRows.map Grid.ofRows
private theorem box30328_7_gram131_left_eq : splitChild? row30328Orientation.signs box30328_7_gram131_run0 0 0 0 5 (146547105933030) false = box30328_7_gram131_left := by decide +kernel

private def box30328_7_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram131_run0 0 0 0 5 (146547105933030) true).map Grid.toRows)
private def box30328_7_gram131_right : Option (Grid 12) := box30328_7_gram131_rightRows.map Grid.ofRows
private theorem box30328_7_gram131_right_eq : splitChild? row30328Orientation.signs box30328_7_gram131_run0 0 0 0 5 (146547105933030) true = box30328_7_gram131_right := by decide +kernel

private def box30328_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram131_left.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7b0522150))).map Grid.toRows)
private def box30328_7_gram132_run0 : Option (Grid 12) := box30328_7_gram132_run0Rows.map Grid.ofRows
private theorem box30328_7_gram132_run0_eq : (box30328_7_gram131_left.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7b0522150)) = box30328_7_gram132_run0 := by decide +kernel

private theorem box30328_7_gram132_run : box30328_7_gram131_left.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7b0522150) = box30328_7_gram132_run0 :=
  box30328_7_gram132_run0_eq

def box30328_7_gram132 : Tree 12 := .close 10 0xb0a7b075b052a051a120b210a0b7b0a7b0522150
private theorem box30328_7_gram132_checked : box30328_7_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram131_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram132_run (by decide +kernel)

private def box30328_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram131_right.bind (run row30328Orientation.signs 26 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b7b2a77120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_7_gram133_run0 : Option (Grid 12) := box30328_7_gram133_run0Rows.map Grid.ofRows
private theorem box30328_7_gram133_run0_eq : (box30328_7_gram131_right.bind (run row30328Orientation.signs 26 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b7b2a77120721072b571a5a152b2512150)) = box30328_7_gram133_run0 := by decide +kernel

private theorem box30328_7_gram133_run : box30328_7_gram131_right.bind (run row30328Orientation.signs 26 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b7b2a77120721072b571a5a152b2512150) = box30328_7_gram133_run0 :=
  box30328_7_gram133_run0_eq

def box30328_7_gram133 : Tree 12 := .close 26 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b7b2a77120721072b571a5a152b2512150
private theorem box30328_7_gram133_checked : box30328_7_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram131_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram133_run (by decide +kernel)

def box30328_7_gram131 : Tree 12 := .split 4 0x72a0a0b5b2a5ba75 0 5 (146547105933030) box30328_7_gram132 box30328_7_gram133
private theorem box30328_7_gram131_checked : box30328_7_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram127_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram131_run box30328_7_gram131_left_eq box30328_7_gram131_right_eq box30328_7_gram132_checked box30328_7_gram133_checked

def box30328_7_gram127 : Tree 12 := .split 1 0xa073 5 7 (-137600055727039) box30328_7_gram128 box30328_7_gram131
private theorem box30328_7_gram127_checked : box30328_7_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram123_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram127_run box30328_7_gram127_left_eq box30328_7_gram127_right_eq box30328_7_gram128_checked box30328_7_gram131_checked

def box30328_7_gram123 : Tree 12 := .split 1 0x6120 0 7 (87828585099816) box30328_7_gram124 box30328_7_gram127
private theorem box30328_7_gram123_checked : box30328_7_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram115_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram123_run box30328_7_gram123_left_eq box30328_7_gram123_right_eq box30328_7_gram124_checked box30328_7_gram127_checked

def box30328_7_gram115 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (134803401766387) box30328_7_gram116 box30328_7_gram123
theorem box30328_7_gram115_checked : box30328_7_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram91_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram115_run box30328_7_gram115_left_eq box30328_7_gram115_right_eq box30328_7_gram116_checked box30328_7_gram123_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
