module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram85_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram107_run0 : Option (Grid 12) := box30328_5_gram107_run0Rows.map Grid.ofRows
private theorem box30328_5_gram107_run0_eq : (box30328_5_gram85_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_5_gram107_run0 := by decide +kernel

private theorem box30328_5_gram107_run : box30328_5_gram85_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_5_gram107_run0 :=
  box30328_5_gram107_run0_eq

private def box30328_5_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram107_run0 0 0 0 5 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram107_left : Option (Grid 12) := box30328_5_gram107_leftRows.map Grid.ofRows
private theorem box30328_5_gram107_left_eq : splitChild? row30328Orientation.signs box30328_5_gram107_run0 0 0 0 5 (134169114948800) false = box30328_5_gram107_left := by decide +kernel

private def box30328_5_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram107_run0 0 0 0 5 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram107_right : Option (Grid 12) := box30328_5_gram107_rightRows.map Grid.ofRows
private theorem box30328_5_gram107_right_eq : splitChild? row30328Orientation.signs box30328_5_gram107_run0 0 0 0 5 (134169114948800) true = box30328_5_gram107_right := by decide +kernel

private def box30328_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram107_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_5_gram108_run0 : Option (Grid 12) := box30328_5_gram108_run0Rows.map Grid.ofRows
private theorem box30328_5_gram108_run0_eq : (box30328_5_gram107_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_5_gram108_run0 := by decide +kernel

private theorem box30328_5_gram108_run : box30328_5_gram107_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_5_gram108_run0 :=
  box30328_5_gram108_run0_eq

private def box30328_5_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram108_run0 0 0 0 7 (87017731008459) false).map Grid.toRows)
private def box30328_5_gram108_left : Option (Grid 12) := box30328_5_gram108_leftRows.map Grid.ofRows
private theorem box30328_5_gram108_left_eq : splitChild? row30328Orientation.signs box30328_5_gram108_run0 0 0 0 7 (87017731008459) false = box30328_5_gram108_left := by decide +kernel

private def box30328_5_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram108_run0 0 0 0 7 (87017731008459) true).map Grid.toRows)
private def box30328_5_gram108_right : Option (Grid 12) := box30328_5_gram108_rightRows.map Grid.ofRows
private theorem box30328_5_gram108_right_eq : splitChild? row30328Orientation.signs box30328_5_gram108_run0 0 0 0 7 (87017731008459) true = box30328_5_gram108_right := by decide +kernel

private def box30328_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram108_left.bind (run row30328Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30328_5_gram109_run0 : Option (Grid 12) := box30328_5_gram109_run0Rows.map Grid.ofRows
private theorem box30328_5_gram109_run0_eq : (box30328_5_gram108_left.bind (run row30328Orientation.signs 1 0xb0a7)) = box30328_5_gram109_run0 := by decide +kernel

private theorem box30328_5_gram109_run : box30328_5_gram108_left.bind (run row30328Orientation.signs 1 0xb0a7) = box30328_5_gram109_run0 :=
  box30328_5_gram109_run0_eq

private def box30328_5_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram109_run0 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram109_left : Option (Grid 12) := box30328_5_gram109_leftRows.map Grid.ofRows
private theorem box30328_5_gram109_left_eq : splitChild? row30328Orientation.signs box30328_5_gram109_run0 0 0 5 7 (-136654405605973) false = box30328_5_gram109_left := by decide +kernel

private def box30328_5_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram109_run0 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram109_right : Option (Grid 12) := box30328_5_gram109_rightRows.map Grid.ofRows
private theorem box30328_5_gram109_right_eq : splitChild? row30328Orientation.signs box30328_5_gram109_run0 0 0 5 7 (-136654405605973) true = box30328_5_gram109_right := by decide +kernel

private def box30328_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram109_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram110_run0 : Option (Grid 12) := box30328_5_gram110_run0Rows.map Grid.ofRows
private theorem box30328_5_gram110_run0_eq : (box30328_5_gram109_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_5_gram110_run0 := by decide +kernel

private theorem box30328_5_gram110_run : box30328_5_gram109_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_5_gram110_run0 :=
  box30328_5_gram110_run0_eq

def box30328_5_gram110 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_5_gram110_checked : box30328_5_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram109_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram110_run (by decide +kernel)

private def box30328_5_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram109_right.bind (run row30328Orientation.signs 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_5_gram111_run0 : Option (Grid 12) := box30328_5_gram111_run0Rows.map Grid.ofRows
private theorem box30328_5_gram111_run0_eq : (box30328_5_gram109_right.bind (run row30328Orientation.signs 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75)) = box30328_5_gram111_run0 := by decide +kernel

private theorem box30328_5_gram111_run : box30328_5_gram109_right.bind (run row30328Orientation.signs 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75) = box30328_5_gram111_run0 :=
  box30328_5_gram111_run0_eq

def box30328_5_gram111 : Tree 12 := .close 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75
private theorem box30328_5_gram111_checked : box30328_5_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram109_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram111_run (by decide +kernel)

def box30328_5_gram109 : Tree 12 := .split 1 0xb0a7 5 7 (-136654405605973) box30328_5_gram110 box30328_5_gram111
private theorem box30328_5_gram109_checked : box30328_5_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram108_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram109_run box30328_5_gram109_left_eq box30328_5_gram109_right_eq box30328_5_gram110_checked box30328_5_gram111_checked

private def box30328_5_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram108_right.bind (run row30328Orientation.signs 3 0x7120a0737230))).map Grid.toRows)
private def box30328_5_gram112_run0 : Option (Grid 12) := box30328_5_gram112_run0Rows.map Grid.ofRows
private theorem box30328_5_gram112_run0_eq : (box30328_5_gram108_right.bind (run row30328Orientation.signs 3 0x7120a0737230)) = box30328_5_gram112_run0 := by decide +kernel

private theorem box30328_5_gram112_run : box30328_5_gram108_right.bind (run row30328Orientation.signs 3 0x7120a0737230) = box30328_5_gram112_run0 :=
  box30328_5_gram112_run0_eq

private def box30328_5_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram112_run0 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram112_left : Option (Grid 12) := box30328_5_gram112_leftRows.map Grid.ofRows
private theorem box30328_5_gram112_left_eq : splitChild? row30328Orientation.signs box30328_5_gram112_run0 0 0 5 7 (-136654405605973) false = box30328_5_gram112_left := by decide +kernel

private def box30328_5_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram112_run0 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram112_right : Option (Grid 12) := box30328_5_gram112_rightRows.map Grid.ofRows
private theorem box30328_5_gram112_right_eq : splitChild? row30328Orientation.signs box30328_5_gram112_run0 0 0 5 7 (-136654405605973) true = box30328_5_gram112_right := by decide +kernel

private def box30328_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram112_left.bind (run row30328Orientation.signs 19 0xa075a07270525071a2707120721072b571a5a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram113_run0 : Option (Grid 12) := box30328_5_gram113_run0Rows.map Grid.ofRows
private theorem box30328_5_gram113_run0_eq : (box30328_5_gram112_left.bind (run row30328Orientation.signs 19 0xa075a07270525071a2707120721072b571a5a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_5_gram113_run0 := by decide +kernel

private theorem box30328_5_gram113_run : box30328_5_gram112_left.bind (run row30328Orientation.signs 19 0xa075a07270525071a2707120721072b571a5a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_5_gram113_run0 :=
  box30328_5_gram113_run0_eq

def box30328_5_gram113 : Tree 12 := .close 19 0xa075a07270525071a2707120721072b571a5a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_5_gram113_checked : box30328_5_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram112_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram113_run (by decide +kernel)

private def box30328_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram112_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75))).map Grid.toRows)
private def box30328_5_gram114_run0 : Option (Grid 12) := box30328_5_gram114_run0Rows.map Grid.ofRows
private theorem box30328_5_gram114_run0_eq : (box30328_5_gram112_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75)) = box30328_5_gram114_run0 := by decide +kernel

private theorem box30328_5_gram114_run : box30328_5_gram112_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75) = box30328_5_gram114_run0 :=
  box30328_5_gram114_run0_eq

def box30328_5_gram114 : Tree 12 := .close 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75
private theorem box30328_5_gram114_checked : box30328_5_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram112_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram114_run (by decide +kernel)

def box30328_5_gram112 : Tree 12 := .split 3 0x7120a0737230 5 7 (-136654405605973) box30328_5_gram113 box30328_5_gram114
private theorem box30328_5_gram112_checked : box30328_5_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram108_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram112_run box30328_5_gram112_left_eq box30328_5_gram112_right_eq box30328_5_gram113_checked box30328_5_gram114_checked

def box30328_5_gram108 : Tree 12 := .split 3 0xb052a0512150 0 7 (87017731008459) box30328_5_gram109 box30328_5_gram112
private theorem box30328_5_gram108_checked : box30328_5_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram107_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram108_run box30328_5_gram108_left_eq box30328_5_gram108_right_eq box30328_5_gram109_checked box30328_5_gram112_checked

private def box30328_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram107_right.bind (run row30328Orientation.signs 5 0xa051a152b052b2512150))).map Grid.toRows)
private def box30328_5_gram115_run0 : Option (Grid 12) := box30328_5_gram115_run0Rows.map Grid.ofRows
private theorem box30328_5_gram115_run0_eq : (box30328_5_gram107_right.bind (run row30328Orientation.signs 5 0xa051a152b052b2512150)) = box30328_5_gram115_run0 := by decide +kernel

private theorem box30328_5_gram115_run : box30328_5_gram107_right.bind (run row30328Orientation.signs 5 0xa051a152b052b2512150) = box30328_5_gram115_run0 :=
  box30328_5_gram115_run0_eq

private def box30328_5_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram115_run0 0 0 0 7 (87017731008459) false).map Grid.toRows)
private def box30328_5_gram115_left : Option (Grid 12) := box30328_5_gram115_leftRows.map Grid.ofRows
private theorem box30328_5_gram115_left_eq : splitChild? row30328Orientation.signs box30328_5_gram115_run0 0 0 0 7 (87017731008459) false = box30328_5_gram115_left := by decide +kernel

private def box30328_5_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram115_run0 0 0 0 7 (87017731008459) true).map Grid.toRows)
private def box30328_5_gram115_right : Option (Grid 12) := box30328_5_gram115_rightRows.map Grid.ofRows
private theorem box30328_5_gram115_right_eq : splitChild? row30328Orientation.signs box30328_5_gram115_run0 0 0 0 7 (87017731008459) true = box30328_5_gram115_right := by decide +kernel

private theorem box30328_5_gram116_run : box30328_5_gram115_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram115_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram115_left

private def box30328_5_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram115_left 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram116_left : Option (Grid 12) := box30328_5_gram116_leftRows.map Grid.ofRows
private theorem box30328_5_gram116_left_eq : splitChild? row30328Orientation.signs box30328_5_gram115_left 0 0 5 7 (-136654405605973) false = box30328_5_gram116_left := by decide +kernel

private def box30328_5_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram115_left 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram116_right : Option (Grid 12) := box30328_5_gram116_rightRows.map Grid.ofRows
private theorem box30328_5_gram116_right_eq : splitChild? row30328Orientation.signs box30328_5_gram115_left 0 0 5 7 (-136654405605973) true = box30328_5_gram116_right := by decide +kernel

private def box30328_5_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram116_left.bind (run row30328Orientation.signs 17 0x20a7a2b572b5b275a075a051a1b0b2a072a0a0b7b0a7b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram117_run0 : Option (Grid 12) := box30328_5_gram117_run0Rows.map Grid.ofRows
private theorem box30328_5_gram117_run0_eq : (box30328_5_gram116_left.bind (run row30328Orientation.signs 17 0x20a7a2b572b5b275a075a051a1b0b2a072a0a0b7b0a7b052a05172b5a1b5b2a5ba75)) = box30328_5_gram117_run0 := by decide +kernel

private theorem box30328_5_gram117_run : box30328_5_gram116_left.bind (run row30328Orientation.signs 17 0x20a7a2b572b5b275a075a051a1b0b2a072a0a0b7b0a7b052a05172b5a1b5b2a5ba75) = box30328_5_gram117_run0 :=
  box30328_5_gram117_run0_eq

def box30328_5_gram117 : Tree 12 := .close 17 0x20a7a2b572b5b275a075a051a1b0b2a072a0a0b7b0a7b052a05172b5a1b5b2a5ba75
private theorem box30328_5_gram117_checked : box30328_5_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram116_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram117_run (by decide +kernel)

private def box30328_5_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram116_right.bind (run row30328Orientation.signs 17 0x7065657276526570721072b571a5605272a0a120b21065b7a0b765a7b0a7a0b5ba75))).map Grid.toRows)
private def box30328_5_gram118_run0 : Option (Grid 12) := box30328_5_gram118_run0Rows.map Grid.ofRows
private theorem box30328_5_gram118_run0_eq : (box30328_5_gram116_right.bind (run row30328Orientation.signs 17 0x7065657276526570721072b571a5605272a0a120b21065b7a0b765a7b0a7a0b5ba75)) = box30328_5_gram118_run0 := by decide +kernel

private theorem box30328_5_gram118_run : box30328_5_gram116_right.bind (run row30328Orientation.signs 17 0x7065657276526570721072b571a5605272a0a120b21065b7a0b765a7b0a7a0b5ba75) = box30328_5_gram118_run0 :=
  box30328_5_gram118_run0_eq

def box30328_5_gram118 : Tree 12 := .close 17 0x7065657276526570721072b571a5605272a0a120b21065b7a0b765a7b0a7a0b5ba75
private theorem box30328_5_gram118_checked : box30328_5_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram116_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram118_run (by decide +kernel)

def box30328_5_gram116 : Tree 12 := .split 0 0x0 5 7 (-136654405605973) box30328_5_gram117 box30328_5_gram118
private theorem box30328_5_gram116_checked : box30328_5_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram115_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram116_run box30328_5_gram116_left_eq box30328_5_gram116_right_eq box30328_5_gram117_checked box30328_5_gram118_checked

private def box30328_5_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram115_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_5_gram119_run0 : Option (Grid 12) := box30328_5_gram119_run0Rows.map Grid.ofRows
private theorem box30328_5_gram119_run0_eq : (box30328_5_gram115_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_5_gram119_run0 := by decide +kernel

private theorem box30328_5_gram119_run : box30328_5_gram115_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_5_gram119_run0 :=
  box30328_5_gram119_run0_eq

private def box30328_5_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram119_run0 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram119_left : Option (Grid 12) := box30328_5_gram119_leftRows.map Grid.ofRows
private theorem box30328_5_gram119_left_eq : splitChild? row30328Orientation.signs box30328_5_gram119_run0 0 0 5 7 (-136654405605973) false = box30328_5_gram119_left := by decide +kernel

private def box30328_5_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram119_run0 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram119_right : Option (Grid 12) := box30328_5_gram119_rightRows.map Grid.ofRows
private theorem box30328_5_gram119_right_eq : splitChild? row30328Orientation.signs box30328_5_gram119_run0 0 0 5 7 (-136654405605973) true = box30328_5_gram119_right := by decide +kernel

private def box30328_5_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram119_left.bind (run row30328Orientation.signs 32 0x72b571a5b0a5a072b052a051a1b0b2a072b5b0a5a072b052a051a1b0b2a072a072b5b0a5a072b052a051a1b0b2a072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0a072a051a1b072a0a051a1b0a072a051a1b072a0a07272a0a0b5b0a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram120_run0 : Option (Grid 12) := box30328_5_gram120_run0Rows.map Grid.ofRows
private theorem box30328_5_gram120_run0_eq : (box30328_5_gram119_left.bind (run row30328Orientation.signs 32 0x72b571a5b0a5a072b052a051a1b0b2a072b5b0a5a072b052a051a1b0b2a072a072b5b0a5a072b052a051a1b0b2a072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0a072a051a1b072a0a051a1b0a072a051a1b072a0a07272a0a0b5b0a5b052a05172b5a1b5b2a5ba75)) = box30328_5_gram120_run0 := by decide +kernel

private def box30328_5_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram120_run0.bind (run row30328Orientation.signs 27 0x72b571a5b0a5a072b052a051a1b0b2a072b5b0a5a072b052a051a1b0b2a072a072b5b0a5a072b052a051a1b0b2a072a0b0a5a072a051))).map Grid.toRows)
private def box30328_5_gram120_run32 : Option (Grid 12) := box30328_5_gram120_run32Rows.map Grid.ofRows
private theorem box30328_5_gram120_run32_eq : (box30328_5_gram120_run0.bind (run row30328Orientation.signs 27 0x72b571a5b0a5a072b052a051a1b0b2a072b5b0a5a072b052a051a1b0b2a072a072b5b0a5a072b052a051a1b0b2a072a0b0a5a072a051)) = box30328_5_gram120_run32 := by decide +kernel

private theorem box30328_5_gram120_run : box30328_5_gram119_left.bind (run row30328Orientation.signs 59 0x72b571a5b0a5a072b052a051a1b0b2a072b5b0a5a072b052a051a1b0b2a072a072b5b0a5a072b052a051a1b0b2a072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0a072a051a1b072a0a051a1b0a072a051a1b072a0a07272a0a0b5b0a5b052a05172b5a1b5b2a5ba75) = box30328_5_gram120_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x72b571a5b0a5a072b052a051a1b0b2a072b5b0a5a072b052a051a1b0b2a072a072b5b0a5a072b052a051a1b0b2a072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0a072a051a1b072a0a051a1b0a072a051a1b072a0a07272a0a0b5b0a5b052a05172b5a1b5b2a5ba75 box30328_5_gram120_run0_eq (box30328_5_gram120_run32_eq)

private def box30328_5_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram120_run32 0 0 0 5 (145956960933885) false).map Grid.toRows)
private def box30328_5_gram120_left : Option (Grid 12) := box30328_5_gram120_leftRows.map Grid.ofRows
private theorem box30328_5_gram120_left_eq : splitChild? row30328Orientation.signs box30328_5_gram120_run32 0 0 0 5 (145956960933885) false = box30328_5_gram120_left := by decide +kernel

private def box30328_5_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram120_run32 0 0 0 5 (145956960933885) true).map Grid.toRows)
private def box30328_5_gram120_right : Option (Grid 12) := box30328_5_gram120_rightRows.map Grid.ofRows
private theorem box30328_5_gram120_right_eq : splitChild? row30328Orientation.signs box30328_5_gram120_run32 0 0 0 5 (145956960933885) true = box30328_5_gram120_right := by decide +kernel

private def box30328_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram120_left.bind (run row30328Orientation.signs 32 0x873080b68675876587b380a3a8738073a8536572a3725372607253a072a032a0b370a370a270b310531031b7a0b7b0a772b5b1a571a5a175a172b052b271a051a1b071b0b3a072a0a37071203120a0b7b0a7b052b271a051a1b072a021507120))).map Grid.toRows)
private def box30328_5_gram121_run0 : Option (Grid 12) := box30328_5_gram121_run0Rows.map Grid.ofRows
private theorem box30328_5_gram121_run0_eq : (box30328_5_gram120_left.bind (run row30328Orientation.signs 32 0x873080b68675876587b380a3a8738073a8536572a3725372607253a072a032a0b370a370a270b310531031b7a0b7b0a772b5b1a571a5a175a172b052b271a051a1b071b0b3a072a0a37071203120a0b7b0a7b052b271a051a1b072a021507120)) = box30328_5_gram121_run0 := by decide +kernel

private def box30328_5_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram121_run0.bind (run row30328Orientation.signs 16 0x873080b68675876587b380a3a8738073a8536572a3725372607253a072a032a0))).map Grid.toRows)
private def box30328_5_gram121_run32 : Option (Grid 12) := box30328_5_gram121_run32Rows.map Grid.ofRows
private theorem box30328_5_gram121_run32_eq : (box30328_5_gram121_run0.bind (run row30328Orientation.signs 16 0x873080b68675876587b380a3a8738073a8536572a3725372607253a072a032a0)) = box30328_5_gram121_run32 := by decide +kernel

private theorem box30328_5_gram121_run : box30328_5_gram120_left.bind (run row30328Orientation.signs 48 0x873080b68675876587b380a3a8738073a8536572a3725372607253a072a032a0b370a370a270b310531031b7a0b7b0a772b5b1a571a5a175a172b052b271a051a1b071b0b3a072a0a37071203120a0b7b0a7b052b271a051a1b072a021507120) = box30328_5_gram121_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x873080b68675876587b380a3a8738073a8536572a3725372607253a072a032a0b370a370a270b310531031b7a0b7b0a772b5b1a571a5a175a172b052b271a051a1b071b0b3a072a0a37071203120a0b7b0a7b052b271a051a1b072a021507120 box30328_5_gram121_run0_eq (box30328_5_gram121_run32_eq)

def box30328_5_gram121 : Tree 12 := .close 48 0x873080b68675876587b380a3a8738073a8536572a3725372607253a072a032a0b370a370a270b310531031b7a0b7b0a772b5b1a571a5a175a172b052b271a051a1b071b0b3a072a0a37071203120a0b7b0a7b052b271a051a1b072a021507120
private theorem box30328_5_gram121_checked : box30328_5_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram120_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram121_run (by decide +kernel)

private def box30328_5_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram120_right.bind (run row30328Orientation.signs 32 0x8563865353826372653272a032a063b853b782b6a2b5867582a3a8738273a853a2536572a372a072b271a05165b0a1b071b072a032a0b310531053b7a2b572b565b2a3723172a0726072b052b271b071a051a1b071b0b3a072a032a0a0b7b0a772b571a5a372b052b271a051a1b071b072a03270712072b5a0b571a5b0a5b052b271a051a1b021507120))).map Grid.toRows)
private def box30328_5_gram122_run0 : Option (Grid 12) := box30328_5_gram122_run0Rows.map Grid.ofRows
private theorem box30328_5_gram122_run0_eq : (box30328_5_gram120_right.bind (run row30328Orientation.signs 32 0x8563865353826372653272a032a063b853b782b6a2b5867582a3a8738273a853a2536572a372a072b271a05165b0a1b071b072a032a0b310531053b7a2b572b565b2a3723172a0726072b052b271b071a051a1b071b0b3a072a032a0a0b7b0a772b571a5a372b052b271a051a1b071b072a03270712072b5a0b571a5b0a5b052b271a051a1b021507120)) = box30328_5_gram122_run0 := by decide +kernel

private def box30328_5_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram122_run0.bind (run row30328Orientation.signs 32 0x8563865353826372653272a032a063b853b782b6a2b5867582a3a8738273a853a2536572a372a072b271a05165b0a1b071b072a032a0b310531053b7a2b572b565b2a3723172a0726072))).map Grid.toRows)
private def box30328_5_gram122_run32 : Option (Grid 12) := box30328_5_gram122_run32Rows.map Grid.ofRows
private theorem box30328_5_gram122_run32_eq : (box30328_5_gram122_run0.bind (run row30328Orientation.signs 32 0x8563865353826372653272a032a063b853b782b6a2b5867582a3a8738273a853a2536572a372a072b271a05165b0a1b071b072a032a0b310531053b7a2b572b565b2a3723172a0726072)) = box30328_5_gram122_run32 := by decide +kernel

private def box30328_5_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram122_run32.bind (run row30328Orientation.signs 5 0x85638653538263726532))).map Grid.toRows)
private def box30328_5_gram122_run64 : Option (Grid 12) := box30328_5_gram122_run64Rows.map Grid.ofRows
private theorem box30328_5_gram122_run64_eq : (box30328_5_gram122_run32.bind (run row30328Orientation.signs 5 0x85638653538263726532)) = box30328_5_gram122_run64 := by decide +kernel

private theorem box30328_5_gram122_run : box30328_5_gram120_right.bind (run row30328Orientation.signs 69 0x8563865353826372653272a032a063b853b782b6a2b5867582a3a8738273a853a2536572a372a072b271a05165b0a1b071b072a032a0b310531053b7a2b572b565b2a3723172a0726072b052b271b071a051a1b071b0b3a072a032a0a0b7b0a772b571a5a372b052b271a051a1b071b072a03270712072b5a0b571a5b0a5b052b271a051a1b021507120) = box30328_5_gram122_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x8563865353826372653272a032a063b853b782b6a2b5867582a3a8738273a853a2536572a372a072b271a05165b0a1b071b072a032a0b310531053b7a2b572b565b2a3723172a0726072b052b271b071a051a1b071b0b3a072a032a0a0b7b0a772b571a5a372b052b271a051a1b071b072a03270712072b5a0b571a5b0a5b052b271a051a1b021507120 box30328_5_gram122_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x8563865353826372653272a032a063b853b782b6a2b5867582a3a8738273a853a2536572a372a072b271a05165b0a1b071b072a032a0b310531053b7a2b572b565b2a3723172a0726072 box30328_5_gram122_run32_eq (box30328_5_gram122_run64_eq))

def box30328_5_gram122 : Tree 12 := .close 69 0x8563865353826372653272a032a063b853b782b6a2b5867582a3a8738273a853a2536572a372a072b271a05165b0a1b071b072a032a0b310531053b7a2b572b565b2a3723172a0726072b052b271b071a051a1b071b0b3a072a032a0a0b7b0a772b571a5a372b052b271a051a1b071b072a03270712072b5a0b571a5b0a5b052b271a051a1b021507120
private theorem box30328_5_gram122_checked : box30328_5_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram120_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram122_run (by decide +kernel)

def box30328_5_gram120 : Tree 12 := .split 59 0x72b571a5b0a5a072b052a051a1b0b2a072b5b0a5a072b052a051a1b0b2a072a072b5b0a5a072b052a051a1b0b2a072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0b0a5a072a051a1b072a0a072a051a1b072a0a051a1b0a072a051a1b072a0a07272a0a0b5b0a5b052a05172b5a1b5b2a5ba75 0 5 (145956960933885) box30328_5_gram121 box30328_5_gram122
private theorem box30328_5_gram120_checked : box30328_5_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram119_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram120_run box30328_5_gram120_left_eq box30328_5_gram120_right_eq box30328_5_gram121_checked box30328_5_gram122_checked

private def box30328_5_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram119_right.bind (run row30328Orientation.signs 32 0xa0b7b0a772b571a5b052a051a1b0b2a0a0b7b0a7b052a051a120a0b7b2a7b05272a0b2a7a05172a0a120a0b7b052b2a772a0a0b7b052b2a772a0a0b7b052b2a772a0a0b772b5a0b5b052b210b0a7ba75))).map Grid.toRows)
private def box30328_5_gram123_run0 : Option (Grid 12) := box30328_5_gram123_run0Rows.map Grid.ofRows
private theorem box30328_5_gram123_run0_eq : (box30328_5_gram119_right.bind (run row30328Orientation.signs 32 0xa0b7b0a772b571a5b052a051a1b0b2a0a0b7b0a7b052a051a120a0b7b2a7b05272a0b2a7a05172a0a120a0b7b052b2a772a0a0b7b052b2a772a0a0b7b052b2a772a0a0b772b5a0b5b052b210b0a7ba75)) = box30328_5_gram123_run0 := by decide +kernel

private def box30328_5_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram123_run0.bind (run row30328Orientation.signs 8 0xa0b7b0a772b571a5b052a051a1b0b2a0))).map Grid.toRows)
private def box30328_5_gram123_run32 : Option (Grid 12) := box30328_5_gram123_run32Rows.map Grid.ofRows
private theorem box30328_5_gram123_run32_eq : (box30328_5_gram123_run0.bind (run row30328Orientation.signs 8 0xa0b7b0a772b571a5b052a051a1b0b2a0)) = box30328_5_gram123_run32 := by decide +kernel

private theorem box30328_5_gram123_run : box30328_5_gram119_right.bind (run row30328Orientation.signs 40 0xa0b7b0a772b571a5b052a051a1b0b2a0a0b7b0a7b052a051a120a0b7b2a7b05272a0b2a7a05172a0a120a0b7b052b2a772a0a0b7b052b2a772a0a0b7b052b2a772a0a0b772b5a0b5b052b210b0a7ba75) = box30328_5_gram123_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0xa0b7b0a772b571a5b052a051a1b0b2a0a0b7b0a7b052a051a120a0b7b2a7b05272a0b2a7a05172a0a120a0b7b052b2a772a0a0b7b052b2a772a0a0b7b052b2a772a0a0b772b5a0b5b052b210b0a7ba75 box30328_5_gram123_run0_eq (box30328_5_gram123_run32_eq)

private def box30328_5_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram123_run32 0 0 0 5 (145956960933885) false).map Grid.toRows)
private def box30328_5_gram123_left : Option (Grid 12) := box30328_5_gram123_leftRows.map Grid.ofRows
private theorem box30328_5_gram123_left_eq : splitChild? row30328Orientation.signs box30328_5_gram123_run32 0 0 0 5 (145956960933885) false = box30328_5_gram123_left := by decide +kernel

private def box30328_5_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram123_run32 0 0 0 5 (145956960933885) true).map Grid.toRows)
private def box30328_5_gram123_right : Option (Grid 12) := box30328_5_gram123_rightRows.map Grid.ofRows
private theorem box30328_5_gram123_right_eq : splitChild? row30328Orientation.signs box30328_5_gram123_run32 0 0 0 5 (145956960933885) true = box30328_5_gram123_right := by decide +kernel

private def box30328_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram123_left.bind (run row30328Orientation.signs 3 0x217072507150))).map Grid.toRows)
private def box30328_5_gram124_run0 : Option (Grid 12) := box30328_5_gram124_run0Rows.map Grid.ofRows
private theorem box30328_5_gram124_run0_eq : (box30328_5_gram123_left.bind (run row30328Orientation.signs 3 0x217072507150)) = box30328_5_gram124_run0 := by decide +kernel

private theorem box30328_5_gram124_run : box30328_5_gram123_left.bind (run row30328Orientation.signs 3 0x217072507150) = box30328_5_gram124_run0 :=
  box30328_5_gram124_run0_eq

def box30328_5_gram124 : Tree 12 := .close 3 0x217072507150
private theorem box30328_5_gram124_checked : box30328_5_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram123_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram124_run (by decide +kernel)

private def box30328_5_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram123_right.bind (run row30328Orientation.signs 7 0xb0a7b075a075b052a051a120b210))).map Grid.toRows)
private def box30328_5_gram125_run0 : Option (Grid 12) := box30328_5_gram125_run0Rows.map Grid.ofRows
private theorem box30328_5_gram125_run0_eq : (box30328_5_gram123_right.bind (run row30328Orientation.signs 7 0xb0a7b075a075b052a051a120b210)) = box30328_5_gram125_run0 := by decide +kernel

private theorem box30328_5_gram125_run : box30328_5_gram123_right.bind (run row30328Orientation.signs 7 0xb0a7b075a075b052a051a120b210) = box30328_5_gram125_run0 :=
  box30328_5_gram125_run0_eq

def box30328_5_gram125 : Tree 12 := .close 7 0xb0a7b075a075b052a051a120b210
private theorem box30328_5_gram125_checked : box30328_5_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram123_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram125_run (by decide +kernel)

def box30328_5_gram123 : Tree 12 := .split 40 0xa0b7b0a772b571a5b052a051a1b0b2a0a0b7b0a7b052a051a120a0b7b2a7b05272a0b2a7a05172a0a120a0b7b052b2a772a0a0b7b052b2a772a0a0b7b052b2a772a0a0b772b5a0b5b052b210b0a7ba75 0 5 (145956960933885) box30328_5_gram124 box30328_5_gram125
private theorem box30328_5_gram123_checked : box30328_5_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram119_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram123_run box30328_5_gram123_left_eq box30328_5_gram123_right_eq box30328_5_gram124_checked box30328_5_gram125_checked

def box30328_5_gram119 : Tree 12 := .split 1 0xa073 5 7 (-136654405605973) box30328_5_gram120 box30328_5_gram123
private theorem box30328_5_gram119_checked : box30328_5_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram115_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram119_run box30328_5_gram119_left_eq box30328_5_gram119_right_eq box30328_5_gram120_checked box30328_5_gram123_checked

def box30328_5_gram115 : Tree 12 := .split 5 0xa051a152b052b2512150 0 7 (87017731008459) box30328_5_gram116 box30328_5_gram119
private theorem box30328_5_gram115_checked : box30328_5_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram107_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram115_run box30328_5_gram115_left_eq box30328_5_gram115_right_eq box30328_5_gram116_checked box30328_5_gram119_checked

def box30328_5_gram107 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (134169114948800) box30328_5_gram108 box30328_5_gram115
theorem box30328_5_gram107_checked : box30328_5_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram85_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram107_run box30328_5_gram107_left_eq box30328_5_gram107_right_eq box30328_5_gram108_checked box30328_5_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
