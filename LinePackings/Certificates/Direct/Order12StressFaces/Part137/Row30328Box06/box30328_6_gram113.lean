module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram87_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram113_run0 : Option (Grid 12) := box30328_6_gram113_run0Rows.map Grid.ofRows
private theorem box30328_6_gram113_run0_eq : (box30328_6_gram87_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_6_gram113_run0 := by decide +kernel

private theorem box30328_6_gram113_run : box30328_6_gram87_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_6_gram113_run0 :=
  box30328_6_gram113_run0_eq

private def box30328_6_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram113_run0 0 0 0 5 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram113_left : Option (Grid 12) := box30328_6_gram113_leftRows.map Grid.ofRows
private theorem box30328_6_gram113_left_eq : splitChild? row30328Orientation.signs box30328_6_gram113_run0 0 0 0 5 (134486167441727) false = box30328_6_gram113_left := by decide +kernel

private def box30328_6_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram113_run0 0 0 0 5 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram113_right : Option (Grid 12) := box30328_6_gram113_rightRows.map Grid.ofRows
private theorem box30328_6_gram113_right_eq : splitChild? row30328Orientation.signs box30328_6_gram113_run0 0 0 0 5 (134486167441727) true = box30328_6_gram113_right := by decide +kernel

private def box30328_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram113_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_6_gram114_run0 : Option (Grid 12) := box30328_6_gram114_run0Rows.map Grid.ofRows
private theorem box30328_6_gram114_run0_eq : (box30328_6_gram113_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_6_gram114_run0 := by decide +kernel

private theorem box30328_6_gram114_run : box30328_6_gram113_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_6_gram114_run0 :=
  box30328_6_gram114_run0_eq

private def box30328_6_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram114_run0 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram114_left : Option (Grid 12) := box30328_6_gram114_leftRows.map Grid.ofRows
private theorem box30328_6_gram114_left_eq : splitChild? row30328Orientation.signs box30328_6_gram114_run0 0 0 0 7 (87423006527693) false = box30328_6_gram114_left := by decide +kernel

private def box30328_6_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram114_run0 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram114_right : Option (Grid 12) := box30328_6_gram114_rightRows.map Grid.ofRows
private theorem box30328_6_gram114_right_eq : splitChild? row30328Orientation.signs box30328_6_gram114_run0 0 0 0 7 (87423006527693) true = box30328_6_gram114_right := by decide +kernel

private def box30328_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram114_left.bind (run row30328Orientation.signs 1 0xa0b5))).map Grid.toRows)
private def box30328_6_gram115_run0 : Option (Grid 12) := box30328_6_gram115_run0Rows.map Grid.ofRows
private theorem box30328_6_gram115_run0_eq : (box30328_6_gram114_left.bind (run row30328Orientation.signs 1 0xa0b5)) = box30328_6_gram115_run0 := by decide +kernel

private theorem box30328_6_gram115_run : box30328_6_gram114_left.bind (run row30328Orientation.signs 1 0xa0b5) = box30328_6_gram115_run0 :=
  box30328_6_gram115_run0_eq

private def box30328_6_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram115_run0 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram115_left : Option (Grid 12) := box30328_6_gram115_leftRows.map Grid.ofRows
private theorem box30328_6_gram115_left_eq : splitChild? row30328Orientation.signs box30328_6_gram115_run0 0 0 5 7 (-137124678549732) false = box30328_6_gram115_left := by decide +kernel

private def box30328_6_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram115_run0 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram115_right : Option (Grid 12) := box30328_6_gram115_rightRows.map Grid.ofRows
private theorem box30328_6_gram115_right_eq : splitChild? row30328Orientation.signs box30328_6_gram115_run0 0 0 5 7 (-137124678549732) true = box30328_6_gram115_right := by decide +kernel

private def box30328_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram115_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram116_run0 : Option (Grid 12) := box30328_6_gram116_run0Rows.map Grid.ofRows
private theorem box30328_6_gram116_run0_eq : (box30328_6_gram115_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_6_gram116_run0 := by decide +kernel

private theorem box30328_6_gram116_run : box30328_6_gram115_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_6_gram116_run0 :=
  box30328_6_gram116_run0_eq

def box30328_6_gram116 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_6_gram116_checked : box30328_6_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram115_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram116_run (by decide +kernel)

private def box30328_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram115_right.bind (run row30328Orientation.signs 15 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_6_gram117_run0 : Option (Grid 12) := box30328_6_gram117_run0Rows.map Grid.ofRows
private theorem box30328_6_gram117_run0_eq : (box30328_6_gram115_right.bind (run row30328Orientation.signs 15 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5b0a5ba75)) = box30328_6_gram117_run0 := by decide +kernel

private theorem box30328_6_gram117_run : box30328_6_gram115_right.bind (run row30328Orientation.signs 15 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5b0a5ba75) = box30328_6_gram117_run0 :=
  box30328_6_gram117_run0_eq

def box30328_6_gram117 : Tree 12 := .close 15 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5b0a5ba75
private theorem box30328_6_gram117_checked : box30328_6_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram115_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram117_run (by decide +kernel)

def box30328_6_gram115 : Tree 12 := .split 1 0xa0b5 5 7 (-137124678549732) box30328_6_gram116 box30328_6_gram117
private theorem box30328_6_gram115_checked : box30328_6_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram114_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram115_run box30328_6_gram115_left_eq box30328_6_gram115_right_eq box30328_6_gram116_checked box30328_6_gram117_checked

private def box30328_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram114_right.bind (run row30328Orientation.signs 4 0x7120a07380737230))).map Grid.toRows)
private def box30328_6_gram118_run0 : Option (Grid 12) := box30328_6_gram118_run0Rows.map Grid.ofRows
private theorem box30328_6_gram118_run0_eq : (box30328_6_gram114_right.bind (run row30328Orientation.signs 4 0x7120a07380737230)) = box30328_6_gram118_run0 := by decide +kernel

private theorem box30328_6_gram118_run : box30328_6_gram114_right.bind (run row30328Orientation.signs 4 0x7120a07380737230) = box30328_6_gram118_run0 :=
  box30328_6_gram118_run0_eq

private def box30328_6_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram118_run0 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram118_left : Option (Grid 12) := box30328_6_gram118_leftRows.map Grid.ofRows
private theorem box30328_6_gram118_left_eq : splitChild? row30328Orientation.signs box30328_6_gram118_run0 0 0 5 7 (-137124678549732) false = box30328_6_gram118_left := by decide +kernel

private def box30328_6_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram118_run0 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram118_right : Option (Grid 12) := box30328_6_gram118_rightRows.map Grid.ofRows
private theorem box30328_6_gram118_right_eq : splitChild? row30328Orientation.signs box30328_6_gram118_run0 0 0 5 7 (-137124678549732) true = box30328_6_gram118_right := by decide +kernel

private def box30328_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram118_left.bind (run row30328Orientation.signs 32 0x82638653825385726372537287327632653282a072a032a05320321063b8a8b753b731b782b6a2b572b5b1a58675b275a17587656572a372a072a05175a0b3a032a0a370a12071207210a0b772b571a5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram119_run0 : Option (Grid 12) := box30328_6_gram119_run0Rows.map Grid.ofRows
private theorem box30328_6_gram119_run0_eq : (box30328_6_gram118_left.bind (run row30328Orientation.signs 32 0x82638653825385726372537287327632653282a072a032a05320321063b8a8b753b731b782b6a2b572b5b1a58675b275a17587656572a372a072a05175a0b3a032a0a370a12071207210a0b772b571a5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_6_gram119_run0 := by decide +kernel

private def box30328_6_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram119_run0.bind (run row30328Orientation.signs 19 0x82638653825385726372537287327632653282a072a032a05320321063b8a8b753b731b782b6))).map Grid.toRows)
private def box30328_6_gram119_run32 : Option (Grid 12) := box30328_6_gram119_run32Rows.map Grid.ofRows
private theorem box30328_6_gram119_run32_eq : (box30328_6_gram119_run0.bind (run row30328Orientation.signs 19 0x82638653825385726372537287327632653282a072a032a05320321063b8a8b753b731b782b6)) = box30328_6_gram119_run32 := by decide +kernel

private theorem box30328_6_gram119_run : box30328_6_gram118_left.bind (run row30328Orientation.signs 51 0x82638653825385726372537287327632653282a072a032a05320321063b8a8b753b731b782b6a2b572b5b1a58675b275a17587656572a372a072a05175a0b3a032a0a370a12071207210a0b772b571a5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_6_gram119_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x82638653825385726372537287327632653282a072a032a05320321063b8a8b753b731b782b6a2b572b5b1a58675b275a17587656572a372a072a05175a0b3a032a0a370a12071207210a0b772b571a5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75 box30328_6_gram119_run0_eq (box30328_6_gram119_run32_eq)

def box30328_6_gram119 : Tree 12 := .close 51 0x82638653825385726372537287327632653282a072a032a05320321063b8a8b753b731b782b6a2b572b5b1a58675b275a17587656572a372a072a05175a0b3a032a0a370a12071207210a0b772b571a5b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_6_gram119_checked : box30328_6_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram118_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram119_run (by decide +kernel)

private def box30328_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram118_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75))).map Grid.toRows)
private def box30328_6_gram120_run0 : Option (Grid 12) := box30328_6_gram120_run0Rows.map Grid.ofRows
private theorem box30328_6_gram120_run0_eq : (box30328_6_gram118_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75)) = box30328_6_gram120_run0 := by decide +kernel

private theorem box30328_6_gram120_run : box30328_6_gram118_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75) = box30328_6_gram120_run0 :=
  box30328_6_gram120_run0_eq

def box30328_6_gram120 : Tree 12 := .close 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75
private theorem box30328_6_gram120_checked : box30328_6_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram118_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram120_run (by decide +kernel)

def box30328_6_gram118 : Tree 12 := .split 4 0x7120a07380737230 5 7 (-137124678549732) box30328_6_gram119 box30328_6_gram120
private theorem box30328_6_gram118_checked : box30328_6_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram114_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram118_run box30328_6_gram118_left_eq box30328_6_gram118_right_eq box30328_6_gram119_checked box30328_6_gram120_checked

def box30328_6_gram114 : Tree 12 := .split 3 0xb052a0512150 0 7 (87423006527693) box30328_6_gram115 box30328_6_gram118
private theorem box30328_6_gram114_checked : box30328_6_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram114_run box30328_6_gram114_left_eq box30328_6_gram114_right_eq box30328_6_gram115_checked box30328_6_gram118_checked

private theorem box30328_6_gram121_run : box30328_6_gram113_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram113_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram113_right

private def box30328_6_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram113_right 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram121_left : Option (Grid 12) := box30328_6_gram121_leftRows.map Grid.ofRows
private theorem box30328_6_gram121_left_eq : splitChild? row30328Orientation.signs box30328_6_gram113_right 0 0 0 7 (87423006527693) false = box30328_6_gram121_left := by decide +kernel

private def box30328_6_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram113_right 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram121_right : Option (Grid 12) := box30328_6_gram121_rightRows.map Grid.ofRows
private theorem box30328_6_gram121_right_eq : splitChild? row30328Orientation.signs box30328_6_gram113_right 0 0 0 7 (87423006527693) true = box30328_6_gram121_right := by decide +kernel

private theorem box30328_6_gram122_run : box30328_6_gram121_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram121_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram121_left

private def box30328_6_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram121_left 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram122_left : Option (Grid 12) := box30328_6_gram122_leftRows.map Grid.ofRows
private theorem box30328_6_gram122_left_eq : splitChild? row30328Orientation.signs box30328_6_gram121_left 0 0 5 7 (-137124678549732) false = box30328_6_gram122_left := by decide +kernel

private def box30328_6_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram121_left 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram122_right : Option (Grid 12) := box30328_6_gram122_rightRows.map Grid.ofRows
private theorem box30328_6_gram122_right_eq : splitChild? row30328Orientation.signs box30328_6_gram121_left 0 0 5 7 (-137124678549732) true = box30328_6_gram122_right := by decide +kernel

private def box30328_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram122_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram123_run0 : Option (Grid 12) := box30328_6_gram123_run0Rows.map Grid.ofRows
private theorem box30328_6_gram123_run0_eq : (box30328_6_gram122_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_6_gram123_run0 := by decide +kernel

private theorem box30328_6_gram123_run : box30328_6_gram122_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75) = box30328_6_gram123_run0 :=
  box30328_6_gram123_run0_eq

def box30328_6_gram123 : Tree 12 := .close 14 0xb0a7b075a075b052a051a1b0b2a0a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_6_gram123_checked : box30328_6_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram122_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram123_run (by decide +kernel)

private def box30328_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram122_right.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7b052712072b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_6_gram124_run0 : Option (Grid 12) := box30328_6_gram124_run0Rows.map Grid.ofRows
private theorem box30328_6_gram124_run0_eq : (box30328_6_gram122_right.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7b052712072b5a0b5b2a571a5ba75)) = box30328_6_gram124_run0 := by decide +kernel

private theorem box30328_6_gram124_run : box30328_6_gram122_right.bind (run row30328Orientation.signs 12 0x70a5a075a051a1b7a0b7b052712072b5a0b5b2a571a5ba75) = box30328_6_gram124_run0 :=
  box30328_6_gram124_run0_eq

def box30328_6_gram124 : Tree 12 := .close 12 0x70a5a075a051a1b7a0b7b052712072b5a0b5b2a571a5ba75
private theorem box30328_6_gram124_checked : box30328_6_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram122_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram124_run (by decide +kernel)

def box30328_6_gram122 : Tree 12 := .split 0 0x0 5 7 (-137124678549732) box30328_6_gram123 box30328_6_gram124
private theorem box30328_6_gram122_checked : box30328_6_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram121_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram122_run box30328_6_gram122_left_eq box30328_6_gram122_right_eq box30328_6_gram123_checked box30328_6_gram124_checked

private def box30328_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram121_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_6_gram125_run0 : Option (Grid 12) := box30328_6_gram125_run0Rows.map Grid.ofRows
private theorem box30328_6_gram125_run0_eq : (box30328_6_gram121_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_6_gram125_run0 := by decide +kernel

private theorem box30328_6_gram125_run : box30328_6_gram121_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_6_gram125_run0 :=
  box30328_6_gram125_run0_eq

private def box30328_6_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram125_run0 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram125_left : Option (Grid 12) := box30328_6_gram125_leftRows.map Grid.ofRows
private theorem box30328_6_gram125_left_eq : splitChild? row30328Orientation.signs box30328_6_gram125_run0 0 0 5 7 (-137124678549732) false = box30328_6_gram125_left := by decide +kernel

private def box30328_6_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram125_run0 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram125_right : Option (Grid 12) := box30328_6_gram125_rightRows.map Grid.ofRows
private theorem box30328_6_gram125_right_eq : splitChild? row30328Orientation.signs box30328_6_gram125_run0 0 0 5 7 (-137124678549732) true = box30328_6_gram125_right := by decide +kernel

private def box30328_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram125_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram126_run0 : Option (Grid 12) := box30328_6_gram126_run0Rows.map Grid.ofRows
private theorem box30328_6_gram126_run0_eq : (box30328_6_gram125_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_6_gram126_run0 := by decide +kernel

private theorem box30328_6_gram126_run : box30328_6_gram125_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_6_gram126_run0 :=
  box30328_6_gram126_run0_eq

private def box30328_6_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram126_run0 0 0 0 5 (146251957670235) false).map Grid.toRows)
private def box30328_6_gram126_left : Option (Grid 12) := box30328_6_gram126_leftRows.map Grid.ofRows
private theorem box30328_6_gram126_left_eq : splitChild? row30328Orientation.signs box30328_6_gram126_run0 0 0 0 5 (146251957670235) false = box30328_6_gram126_left := by decide +kernel

private def box30328_6_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram126_run0 0 0 0 5 (146251957670235) true).map Grid.toRows)
private def box30328_6_gram126_right : Option (Grid 12) := box30328_6_gram126_rightRows.map Grid.ofRows
private theorem box30328_6_gram126_right_eq : splitChild? row30328Orientation.signs box30328_6_gram126_run0 0 0 0 5 (146251957670235) true = box30328_6_gram126_right := by decide +kernel

private def box30328_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram126_left.bind (run row30328Orientation.signs 32 0x60b880b6867587a380a3a8536572a37253726072b07171b072a032a05310a8b7a2b572b5b1a571a5b275a175a3723172a072b052b271a051a1b071b072a032a0a3703120a0b7b0a772b5b052b271a051a1b071b072a07120a0b7b0a7b052a0512150))).map Grid.toRows)
private def box30328_6_gram127_run0 : Option (Grid 12) := box30328_6_gram127_run0Rows.map Grid.ofRows
private theorem box30328_6_gram127_run0_eq : (box30328_6_gram126_left.bind (run row30328Orientation.signs 32 0x60b880b6867587a380a3a8536572a37253726072b07171b072a032a05310a8b7a2b572b5b1a571a5b275a175a3723172a072b052b271a051a1b071b072a032a0a3703120a0b7b0a772b5b052b271a051a1b071b072a07120a0b7b0a7b052a0512150)) = box30328_6_gram127_run0 := by decide +kernel

private def box30328_6_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram127_run0.bind (run row30328Orientation.signs 17 0x60b880b6867587a380a3a8536572a37253726072b07171b072a032a05310a8b7a2b5))).map Grid.toRows)
private def box30328_6_gram127_run32 : Option (Grid 12) := box30328_6_gram127_run32Rows.map Grid.ofRows
private theorem box30328_6_gram127_run32_eq : (box30328_6_gram127_run0.bind (run row30328Orientation.signs 17 0x60b880b6867587a380a3a8536572a37253726072b07171b072a032a05310a8b7a2b5)) = box30328_6_gram127_run32 := by decide +kernel

private theorem box30328_6_gram127_run : box30328_6_gram126_left.bind (run row30328Orientation.signs 49 0x60b880b6867587a380a3a8536572a37253726072b07171b072a032a05310a8b7a2b572b5b1a571a5b275a175a3723172a072b052b271a051a1b071b072a032a0a3703120a0b7b0a772b5b052b271a051a1b071b072a07120a0b7b0a7b052a0512150) = box30328_6_gram127_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x60b880b6867587a380a3a8536572a37253726072b07171b072a032a05310a8b7a2b572b5b1a571a5b275a175a3723172a072b052b271a051a1b071b072a032a0a3703120a0b7b0a772b5b052b271a051a1b071b072a07120a0b7b0a7b052a0512150 box30328_6_gram127_run0_eq (box30328_6_gram127_run32_eq)

def box30328_6_gram127 : Tree 12 := .close 49 0x60b880b6867587a380a3a8536572a37253726072b07171b072a032a05310a8b7a2b572b5b1a571a5b275a175a3723172a072b052b271a051a1b071b072a032a0a3703120a0b7b0a772b5b052b271a051a1b071b072a07120a0b7b0a7b052a0512150
private theorem box30328_6_gram127_checked : box30328_6_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram126_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram127_run (by decide +kernel)

private def box30328_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram126_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583865363726532b27172a032a0531063b886756572a372a072b3a072a032a0317065207120a0b772b571a5a372a17231726072b052b271a051a1b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150))).map Grid.toRows)
private def box30328_6_gram128_run0 : Option (Grid 12) := box30328_6_gram128_run0Rows.map Grid.ofRows
private theorem box30328_6_gram128_run0_eq : (box30328_6_gram126_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583865363726532b27172a032a0531063b886756572a372a072b3a072a032a0317065207120a0b772b571a5a372a17231726072b052b271a051a1b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150)) = box30328_6_gram128_run0 := by decide +kernel

private def box30328_6_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram128_run0.bind (run row30328Orientation.signs 21 0x327676b572b56385b2656583865363726532b27172a032a0531063b886756572a372a072b3a072a032a0))).map Grid.toRows)
private def box30328_6_gram128_run32 : Option (Grid 12) := box30328_6_gram128_run32Rows.map Grid.ofRows
private theorem box30328_6_gram128_run32_eq : (box30328_6_gram128_run0.bind (run row30328Orientation.signs 21 0x327676b572b56385b2656583865363726532b27172a032a0531063b886756572a372a072b3a072a032a0)) = box30328_6_gram128_run32 := by decide +kernel

private theorem box30328_6_gram128_run : box30328_6_gram126_right.bind (run row30328Orientation.signs 53 0x327676b572b56385b2656583865363726532b27172a032a0531063b886756572a372a072b3a072a032a0317065207120a0b772b571a5a372a17231726072b052b271a051a1b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150) = box30328_6_gram128_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x327676b572b56385b2656583865363726532b27172a032a0531063b886756572a372a072b3a072a032a0317065207120a0b772b571a5a372a17231726072b052b271a051a1b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150 box30328_6_gram128_run0_eq (box30328_6_gram128_run32_eq)

def box30328_6_gram128 : Tree 12 := .close 53 0x327676b572b56385b2656583865363726532b27172a032a0531063b886756572a372a072b3a072a032a0317065207120a0b772b571a5a372a17231726072b052b271a051a1b072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a0512150
private theorem box30328_6_gram128_checked : box30328_6_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram126_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram128_run (by decide +kernel)

def box30328_6_gram126 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (146251957670235) box30328_6_gram127 box30328_6_gram128
private theorem box30328_6_gram126_checked : box30328_6_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram125_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram126_run box30328_6_gram126_left_eq box30328_6_gram126_right_eq box30328_6_gram127_checked box30328_6_gram128_checked

private def box30328_6_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram125_right.bind (run row30328Orientation.signs 3 0xb0a7b2a5ba75))).map Grid.toRows)
private def box30328_6_gram129_run0 : Option (Grid 12) := box30328_6_gram129_run0Rows.map Grid.ofRows
private theorem box30328_6_gram129_run0_eq : (box30328_6_gram125_right.bind (run row30328Orientation.signs 3 0xb0a7b2a5ba75)) = box30328_6_gram129_run0 := by decide +kernel

private theorem box30328_6_gram129_run : box30328_6_gram125_right.bind (run row30328Orientation.signs 3 0xb0a7b2a5ba75) = box30328_6_gram129_run0 :=
  box30328_6_gram129_run0_eq

private def box30328_6_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram129_run0 0 0 0 5 (146251957670235) false).map Grid.toRows)
private def box30328_6_gram129_left : Option (Grid 12) := box30328_6_gram129_leftRows.map Grid.ofRows
private theorem box30328_6_gram129_left_eq : splitChild? row30328Orientation.signs box30328_6_gram129_run0 0 0 0 5 (146251957670235) false = box30328_6_gram129_left := by decide +kernel

private def box30328_6_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram129_run0 0 0 0 5 (146251957670235) true).map Grid.toRows)
private def box30328_6_gram129_right : Option (Grid 12) := box30328_6_gram129_rightRows.map Grid.ofRows
private theorem box30328_6_gram129_right_eq : splitChild? row30328Orientation.signs box30328_6_gram129_run0 0 0 0 5 (146251957670235) true = box30328_6_gram129_right := by decide +kernel

private def box30328_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram129_left.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7a0b5b0522150))).map Grid.toRows)
private def box30328_6_gram130_run0 : Option (Grid 12) := box30328_6_gram130_run0Rows.map Grid.ofRows
private theorem box30328_6_gram130_run0_eq : (box30328_6_gram129_left.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7a0b5b0522150)) = box30328_6_gram130_run0 := by decide +kernel

private theorem box30328_6_gram130_run : box30328_6_gram129_left.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7a0b5b0522150) = box30328_6_gram130_run0 :=
  box30328_6_gram130_run0_eq

def box30328_6_gram130 : Tree 12 := .close 10 0xb0a7b075b052a051a120b210a0b7a0b5b0522150
private theorem box30328_6_gram130_checked : box30328_6_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram129_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram130_run (by decide +kernel)

private def box30328_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram129_right.bind (run row30328Orientation.signs 24 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7a0b5b052b2512150))).map Grid.toRows)
private def box30328_6_gram131_run0 : Option (Grid 12) := box30328_6_gram131_run0Rows.map Grid.ofRows
private theorem box30328_6_gram131_run0_eq : (box30328_6_gram129_right.bind (run row30328Orientation.signs 24 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7a0b5b052b2512150)) = box30328_6_gram131_run0 := by decide +kernel

private theorem box30328_6_gram131_run : box30328_6_gram129_right.bind (run row30328Orientation.signs 24 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7a0b5b052b2512150) = box30328_6_gram131_run0 :=
  box30328_6_gram131_run0_eq

def box30328_6_gram131 : Tree 12 := .close 24 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7a0b5b052b2512150
private theorem box30328_6_gram131_checked : box30328_6_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram129_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram131_run (by decide +kernel)

def box30328_6_gram129 : Tree 12 := .split 3 0xb0a7b2a5ba75 0 5 (146251957670235) box30328_6_gram130 box30328_6_gram131
private theorem box30328_6_gram129_checked : box30328_6_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram125_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram129_run box30328_6_gram129_left_eq box30328_6_gram129_right_eq box30328_6_gram130_checked box30328_6_gram131_checked

def box30328_6_gram125 : Tree 12 := .split 1 0xa073 5 7 (-137124678549732) box30328_6_gram126 box30328_6_gram129
private theorem box30328_6_gram125_checked : box30328_6_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram121_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram125_run box30328_6_gram125_left_eq box30328_6_gram125_right_eq box30328_6_gram126_checked box30328_6_gram129_checked

def box30328_6_gram121 : Tree 12 := .split 0 0x0 0 7 (87423006527693) box30328_6_gram122 box30328_6_gram125
private theorem box30328_6_gram121_checked : box30328_6_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram113_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram121_run box30328_6_gram121_left_eq box30328_6_gram121_right_eq box30328_6_gram122_checked box30328_6_gram125_checked

def box30328_6_gram113 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (134486167441727) box30328_6_gram114 box30328_6_gram121
theorem box30328_6_gram113_checked : box30328_6_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram87_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram113_run box30328_6_gram113_left_eq box30328_6_gram113_right_eq box30328_6_gram114_checked box30328_6_gram121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
