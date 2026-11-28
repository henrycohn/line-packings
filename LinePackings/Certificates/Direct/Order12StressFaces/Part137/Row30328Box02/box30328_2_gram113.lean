module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

/-! # Gram checks for row 30328 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram97_right.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_2_gram113_run0 : Option (Grid 12) := box30328_2_gram113_run0Rows.map Grid.ofRows
private theorem box30328_2_gram113_run0_eq : (box30328_2_gram97_right.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_2_gram113_run0 := by decide +kernel

private theorem box30328_2_gram113_run : box30328_2_gram97_right.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_2_gram113_run0 :=
  box30328_2_gram113_run0_eq

private def box30328_2_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram113_run0 0 0 0 5 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram113_left : Option (Grid 12) := box30328_2_gram113_leftRows.map Grid.ofRows
private theorem box30328_2_gram113_left_eq : splitChild? row30328Orientation.signs box30328_2_gram113_run0 0 0 0 5 (133219048460435) false = box30328_2_gram113_left := by decide +kernel

private def box30328_2_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram113_run0 0 0 0 5 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram113_right : Option (Grid 12) := box30328_2_gram113_rightRows.map Grid.ofRows
private theorem box30328_2_gram113_right_eq : splitChild? row30328Orientation.signs box30328_2_gram113_run0 0 0 0 5 (133219048460435) true = box30328_2_gram113_right := by decide +kernel

private def box30328_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram113_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_2_gram114_run0 : Option (Grid 12) := box30328_2_gram114_run0Rows.map Grid.ofRows
private theorem box30328_2_gram114_run0_eq : (box30328_2_gram113_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_2_gram114_run0 := by decide +kernel

private theorem box30328_2_gram114_run : box30328_2_gram113_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_2_gram114_run0 :=
  box30328_2_gram114_run0_eq

private def box30328_2_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram114_run0 0 0 0 7 (85803722768117) false).map Grid.toRows)
private def box30328_2_gram114_left : Option (Grid 12) := box30328_2_gram114_leftRows.map Grid.ofRows
private theorem box30328_2_gram114_left_eq : splitChild? row30328Orientation.signs box30328_2_gram114_run0 0 0 0 7 (85803722768117) false = box30328_2_gram114_left := by decide +kernel

private def box30328_2_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram114_run0 0 0 0 7 (85803722768117) true).map Grid.toRows)
private def box30328_2_gram114_right : Option (Grid 12) := box30328_2_gram114_rightRows.map Grid.ofRows
private theorem box30328_2_gram114_right_eq : splitChild? row30328Orientation.signs box30328_2_gram114_run0 0 0 0 7 (85803722768117) true = box30328_2_gram114_right := by decide +kernel

private def box30328_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram114_left.bind (run row30328Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30328_2_gram115_run0 : Option (Grid 12) := box30328_2_gram115_run0Rows.map Grid.ofRows
private theorem box30328_2_gram115_run0_eq : (box30328_2_gram114_left.bind (run row30328Orientation.signs 1 0xb0a7)) = box30328_2_gram115_run0 := by decide +kernel

private theorem box30328_2_gram115_run : box30328_2_gram114_left.bind (run row30328Orientation.signs 1 0xb0a7) = box30328_2_gram115_run0 :=
  box30328_2_gram115_run0_eq

private def box30328_2_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram115_run0 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram115_left : Option (Grid 12) := box30328_2_gram115_leftRows.map Grid.ofRows
private theorem box30328_2_gram115_left_eq : splitChild? row30328Orientation.signs box30328_2_gram115_run0 0 0 5 7 (-135273902871945) false = box30328_2_gram115_left := by decide +kernel

private def box30328_2_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram115_run0 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram115_right : Option (Grid 12) := box30328_2_gram115_rightRows.map Grid.ofRows
private theorem box30328_2_gram115_right_eq : splitChild? row30328Orientation.signs box30328_2_gram115_run0 0 0 5 7 (-135273902871945) true = box30328_2_gram115_right := by decide +kernel

private def box30328_2_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram115_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_2_gram116_run0 : Option (Grid 12) := box30328_2_gram116_run0Rows.map Grid.ofRows
private theorem box30328_2_gram116_run0_eq : (box30328_2_gram115_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_2_gram116_run0 := by decide +kernel

private theorem box30328_2_gram116_run : box30328_2_gram115_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_2_gram116_run0 :=
  box30328_2_gram116_run0_eq

def box30328_2_gram116 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_2_gram116_checked : box30328_2_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram115_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram116_run (by decide +kernel)

private def box30328_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram115_right.bind (run row30328Orientation.signs 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_2_gram117_run0 : Option (Grid 12) := box30328_2_gram117_run0Rows.map Grid.ofRows
private theorem box30328_2_gram117_run0_eq : (box30328_2_gram115_right.bind (run row30328Orientation.signs 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75)) = box30328_2_gram117_run0 := by decide +kernel

private theorem box30328_2_gram117_run : box30328_2_gram115_right.bind (run row30328Orientation.signs 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75) = box30328_2_gram117_run0 :=
  box30328_2_gram117_run0_eq

def box30328_2_gram117 : Tree 12 := .close 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75
private theorem box30328_2_gram117_checked : box30328_2_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram115_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram117_run (by decide +kernel)

def box30328_2_gram115 : Tree 12 := .split 1 0xb0a7 5 7 (-135273902871945) box30328_2_gram116 box30328_2_gram117
private theorem box30328_2_gram115_checked : box30328_2_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram114_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram115_run box30328_2_gram115_left_eq box30328_2_gram115_right_eq box30328_2_gram116_checked box30328_2_gram117_checked

private def box30328_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram114_right.bind (run row30328Orientation.signs 3 0x7120a0737230))).map Grid.toRows)
private def box30328_2_gram118_run0 : Option (Grid 12) := box30328_2_gram118_run0Rows.map Grid.ofRows
private theorem box30328_2_gram118_run0_eq : (box30328_2_gram114_right.bind (run row30328Orientation.signs 3 0x7120a0737230)) = box30328_2_gram118_run0 := by decide +kernel

private theorem box30328_2_gram118_run : box30328_2_gram114_right.bind (run row30328Orientation.signs 3 0x7120a0737230) = box30328_2_gram118_run0 :=
  box30328_2_gram118_run0_eq

private def box30328_2_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram118_run0 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram118_left : Option (Grid 12) := box30328_2_gram118_leftRows.map Grid.ofRows
private theorem box30328_2_gram118_left_eq : splitChild? row30328Orientation.signs box30328_2_gram118_run0 0 0 5 7 (-135273902871945) false = box30328_2_gram118_left := by decide +kernel

private def box30328_2_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram118_run0 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram118_right : Option (Grid 12) := box30328_2_gram118_rightRows.map Grid.ofRows
private theorem box30328_2_gram118_right_eq : splitChild? row30328Orientation.signs box30328_2_gram118_run0 0 0 5 7 (-135273902871945) true = box30328_2_gram118_right := by decide +kernel

private def box30328_2_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram118_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_2_gram119_run0 : Option (Grid 12) := box30328_2_gram119_run0Rows.map Grid.ofRows
private theorem box30328_2_gram119_run0_eq : (box30328_2_gram118_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_2_gram119_run0 := by decide +kernel

private theorem box30328_2_gram119_run : box30328_2_gram118_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_2_gram119_run0 :=
  box30328_2_gram119_run0_eq

def box30328_2_gram119 : Tree 12 := .close 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_2_gram119_checked : box30328_2_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram118_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram119_run (by decide +kernel)

private def box30328_2_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram118_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75))).map Grid.toRows)
private def box30328_2_gram120_run0 : Option (Grid 12) := box30328_2_gram120_run0Rows.map Grid.ofRows
private theorem box30328_2_gram120_run0_eq : (box30328_2_gram118_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75)) = box30328_2_gram120_run0 := by decide +kernel

private theorem box30328_2_gram120_run : box30328_2_gram118_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75) = box30328_2_gram120_run0 :=
  box30328_2_gram120_run0_eq

def box30328_2_gram120 : Tree 12 := .close 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75
private theorem box30328_2_gram120_checked : box30328_2_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram118_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram120_run (by decide +kernel)

def box30328_2_gram118 : Tree 12 := .split 3 0x7120a0737230 5 7 (-135273902871945) box30328_2_gram119 box30328_2_gram120
private theorem box30328_2_gram118_checked : box30328_2_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram114_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram118_run box30328_2_gram118_left_eq box30328_2_gram118_right_eq box30328_2_gram119_checked box30328_2_gram120_checked

def box30328_2_gram114 : Tree 12 := .split 3 0xb052a0512150 0 7 (85803722768117) box30328_2_gram115 box30328_2_gram118
private theorem box30328_2_gram114_checked : box30328_2_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram113_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram114_run box30328_2_gram114_left_eq box30328_2_gram114_right_eq box30328_2_gram115_checked box30328_2_gram118_checked

private def box30328_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram113_right.bind (run row30328Orientation.signs 5 0xa051a152b052b2512150))).map Grid.toRows)
private def box30328_2_gram121_run0 : Option (Grid 12) := box30328_2_gram121_run0Rows.map Grid.ofRows
private theorem box30328_2_gram121_run0_eq : (box30328_2_gram113_right.bind (run row30328Orientation.signs 5 0xa051a152b052b2512150)) = box30328_2_gram121_run0 := by decide +kernel

private theorem box30328_2_gram121_run : box30328_2_gram113_right.bind (run row30328Orientation.signs 5 0xa051a152b052b2512150) = box30328_2_gram121_run0 :=
  box30328_2_gram121_run0_eq

private def box30328_2_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram121_run0 0 0 0 7 (85803722768117) false).map Grid.toRows)
private def box30328_2_gram121_left : Option (Grid 12) := box30328_2_gram121_leftRows.map Grid.ofRows
private theorem box30328_2_gram121_left_eq : splitChild? row30328Orientation.signs box30328_2_gram121_run0 0 0 0 7 (85803722768117) false = box30328_2_gram121_left := by decide +kernel

private def box30328_2_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram121_run0 0 0 0 7 (85803722768117) true).map Grid.toRows)
private def box30328_2_gram121_right : Option (Grid 12) := box30328_2_gram121_rightRows.map Grid.ofRows
private theorem box30328_2_gram121_right_eq : splitChild? row30328Orientation.signs box30328_2_gram121_run0 0 0 0 7 (85803722768117) true = box30328_2_gram121_right := by decide +kernel

private theorem box30328_2_gram122_run : box30328_2_gram121_left.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram121_left :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram121_left

private def box30328_2_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram121_left 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram122_left : Option (Grid 12) := box30328_2_gram122_leftRows.map Grid.ofRows
private theorem box30328_2_gram122_left_eq : splitChild? row30328Orientation.signs box30328_2_gram121_left 0 0 5 7 (-135273902871945) false = box30328_2_gram122_left := by decide +kernel

private def box30328_2_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram121_left 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram122_right : Option (Grid 12) := box30328_2_gram122_rightRows.map Grid.ofRows
private theorem box30328_2_gram122_right_eq : splitChild? row30328Orientation.signs box30328_2_gram121_left 0 0 5 7 (-135273902871945) true = box30328_2_gram122_right := by decide +kernel

private def box30328_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram122_left.bind (run row30328Orientation.signs 19 0x70b5b075b052b07171b0b2a0b0a771a5a172b052a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_2_gram123_run0 : Option (Grid 12) := box30328_2_gram123_run0Rows.map Grid.ofRows
private theorem box30328_2_gram123_run0_eq : (box30328_2_gram122_left.bind (run row30328Orientation.signs 19 0x70b5b075b052b07171b0b2a0b0a771a5a172b052a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_2_gram123_run0 := by decide +kernel

private theorem box30328_2_gram123_run : box30328_2_gram122_left.bind (run row30328Orientation.signs 19 0x70b5b075b052b07171b0b2a0b0a771a5a172b052a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_2_gram123_run0 :=
  box30328_2_gram123_run0_eq

def box30328_2_gram123 : Tree 12 := .close 19 0x70b5b075b052b07171b0b2a0b0a771a5a172b052a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_2_gram123_checked : box30328_2_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram122_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram123_run (by decide +kernel)

private def box30328_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram122_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75))).map Grid.toRows)
private def box30328_2_gram124_run0 : Option (Grid 12) := box30328_2_gram124_run0Rows.map Grid.ofRows
private theorem box30328_2_gram124_run0_eq : (box30328_2_gram122_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75)) = box30328_2_gram124_run0 := by decide +kernel

private theorem box30328_2_gram124_run : box30328_2_gram122_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75) = box30328_2_gram124_run0 :=
  box30328_2_gram124_run0_eq

def box30328_2_gram124 : Tree 12 := .close 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75
private theorem box30328_2_gram124_checked : box30328_2_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram122_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram124_run (by decide +kernel)

def box30328_2_gram122 : Tree 12 := .split 0 0x0 5 7 (-135273902871945) box30328_2_gram123 box30328_2_gram124
private theorem box30328_2_gram122_checked : box30328_2_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram121_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram122_run box30328_2_gram122_left_eq box30328_2_gram122_right_eq box30328_2_gram123_checked box30328_2_gram124_checked

private def box30328_2_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram121_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_2_gram125_run0 : Option (Grid 12) := box30328_2_gram125_run0Rows.map Grid.ofRows
private theorem box30328_2_gram125_run0_eq : (box30328_2_gram121_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_2_gram125_run0 := by decide +kernel

private theorem box30328_2_gram125_run : box30328_2_gram121_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_2_gram125_run0 :=
  box30328_2_gram125_run0_eq

private def box30328_2_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram125_run0 0 0 5 7 (-135273902871945) false).map Grid.toRows)
private def box30328_2_gram125_left : Option (Grid 12) := box30328_2_gram125_leftRows.map Grid.ofRows
private theorem box30328_2_gram125_left_eq : splitChild? row30328Orientation.signs box30328_2_gram125_run0 0 0 5 7 (-135273902871945) false = box30328_2_gram125_left := by decide +kernel

private def box30328_2_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram125_run0 0 0 5 7 (-135273902871945) true).map Grid.toRows)
private def box30328_2_gram125_right : Option (Grid 12) := box30328_2_gram125_rightRows.map Grid.ofRows
private theorem box30328_2_gram125_right_eq : splitChild? row30328Orientation.signs box30328_2_gram125_run0 0 0 5 7 (-135273902871945) true = box30328_2_gram125_right := by decide +kernel

private def box30328_2_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram125_left.bind (run row30328Orientation.signs 32 0x865353828572637253728732653272a032a063b853a782b6a2b58675b27582a3a8738273a8536572a37263725372a072a051a1b072a032a0a2b572b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032707210a0b753a7b0a772b571a5b052b271a051a1b072a07120a0b7b0a772b571a5a372b052b271a051a1b072a032707210a0b7b0a771a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_2_gram126_run0 : Option (Grid 12) := box30328_2_gram126_run0Rows.map Grid.ofRows
private theorem box30328_2_gram126_run0_eq : (box30328_2_gram125_left.bind (run row30328Orientation.signs 32 0x865353828572637253728732653272a032a063b853a782b6a2b58675b27582a3a8738273a8536572a37263725372a072a051a1b072a032a0a2b572b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032707210a0b753a7b0a772b571a5b052b271a051a1b072a07120a0b7b0a772b571a5a372b052b271a051a1b072a032707210a0b7b0a771a5b052a051712072b5a1b5b2a5ba75)) = box30328_2_gram126_run0 := by decide +kernel

private def box30328_2_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram126_run0.bind (run row30328Orientation.signs 32 0x865353828572637253728732653272a032a063b853a782b6a2b58675b27582a3a8738273a8536572a37263725372a072a051a1b072a032a0a2b572b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032707210a0b7))).map Grid.toRows)
private def box30328_2_gram126_run32 : Option (Grid 12) := box30328_2_gram126_run32Rows.map Grid.ofRows
private theorem box30328_2_gram126_run32_eq : (box30328_2_gram126_run0.bind (run row30328Orientation.signs 32 0x865353828572637253728732653272a032a063b853a782b6a2b58675b27582a3a8738273a8536572a37263725372a072a051a1b072a032a0a2b572b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032707210a0b7)) = box30328_2_gram126_run32 := by decide +kernel

private def box30328_2_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram126_run32.bind (run row30328Orientation.signs 14 0x865353828572637253728732653272a032a063b853a782b6a2b58675))).map Grid.toRows)
private def box30328_2_gram126_run64 : Option (Grid 12) := box30328_2_gram126_run64Rows.map Grid.ofRows
private theorem box30328_2_gram126_run64_eq : (box30328_2_gram126_run32.bind (run row30328Orientation.signs 14 0x865353828572637253728732653272a032a063b853a782b6a2b58675)) = box30328_2_gram126_run64 := by decide +kernel

private theorem box30328_2_gram126_run : box30328_2_gram125_left.bind (run row30328Orientation.signs 78 0x865353828572637253728732653272a032a063b853a782b6a2b58675b27582a3a8738273a8536572a37263725372a072a051a1b072a032a0a2b572b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032707210a0b753a7b0a772b571a5b052b271a051a1b072a07120a0b7b0a772b571a5a372b052b271a051a1b072a032707210a0b7b0a771a5b052a051712072b5a1b5b2a5ba75) = box30328_2_gram126_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x865353828572637253728732653272a032a063b853a782b6a2b58675b27582a3a8738273a8536572a37263725372a072a051a1b072a032a0a2b572b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032707210a0b753a7b0a772b571a5b052b271a051a1b072a07120a0b7b0a772b571a5a372b052b271a051a1b072a032707210a0b7b0a771a5b052a051712072b5a1b5b2a5ba75 box30328_2_gram126_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x865353828572637253728732653272a032a063b853a782b6a2b58675b27582a3a8738273a8536572a37263725372a072a051a1b072a032a0a2b572b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032707210a0b7 box30328_2_gram126_run32_eq (box30328_2_gram126_run64_eq))

def box30328_2_gram126 : Tree 12 := .close 78 0x865353828572637253728732653272a032a063b853a782b6a2b58675b27582a3a8738273a8536572a37263725372a072a051a1b072a032a0a2b572b5b1a5b275a175a372a072b052b271b071a051a1b071b0b3a072a032707210a0b753a7b0a772b571a5b052b271a051a1b072a07120a0b7b0a772b571a5a372b052b271a051a1b072a032707210a0b7b0a771a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_2_gram126_checked : box30328_2_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram125_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram126_run (by decide +kernel)

private def box30328_2_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram125_right.bind (run row30328Orientation.signs 22 0x7150712050b7b0a772b570b571a5b075b052a051a1b0b210b0a7b052a051b2a0a120a0b7b052b210b0a7ba75))).map Grid.toRows)
private def box30328_2_gram127_run0 : Option (Grid 12) := box30328_2_gram127_run0Rows.map Grid.ofRows
private theorem box30328_2_gram127_run0_eq : (box30328_2_gram125_right.bind (run row30328Orientation.signs 22 0x7150712050b7b0a772b570b571a5b075b052a051a1b0b210b0a7b052a051b2a0a120a0b7b052b210b0a7ba75)) = box30328_2_gram127_run0 := by decide +kernel

private theorem box30328_2_gram127_run : box30328_2_gram125_right.bind (run row30328Orientation.signs 22 0x7150712050b7b0a772b570b571a5b075b052a051a1b0b210b0a7b052a051b2a0a120a0b7b052b210b0a7ba75) = box30328_2_gram127_run0 :=
  box30328_2_gram127_run0_eq

def box30328_2_gram127 : Tree 12 := .close 22 0x7150712050b7b0a772b570b571a5b075b052a051a1b0b210b0a7b052a051b2a0a120a0b7b052b210b0a7ba75
private theorem box30328_2_gram127_checked : box30328_2_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram125_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram127_run (by decide +kernel)

def box30328_2_gram125 : Tree 12 := .split 1 0xa073 5 7 (-135273902871945) box30328_2_gram126 box30328_2_gram127
private theorem box30328_2_gram125_checked : box30328_2_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram121_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram125_run box30328_2_gram125_left_eq box30328_2_gram125_right_eq box30328_2_gram126_checked box30328_2_gram127_checked

def box30328_2_gram121 : Tree 12 := .split 5 0xa051a152b052b2512150 0 7 (85803722768117) box30328_2_gram122 box30328_2_gram125
private theorem box30328_2_gram121_checked : box30328_2_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram113_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram121_run box30328_2_gram121_left_eq box30328_2_gram121_right_eq box30328_2_gram122_checked box30328_2_gram125_checked

def box30328_2_gram113 : Tree 12 := .split 2 0xb2a5ba75 0 5 (133219048460435) box30328_2_gram114 box30328_2_gram121
theorem box30328_2_gram113_checked : box30328_2_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram97_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram113_run box30328_2_gram113_left_eq box30328_2_gram113_right_eq box30328_2_gram114_checked box30328_2_gram121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
