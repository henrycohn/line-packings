module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds

/-! # Gram checks for row 27031 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_5_gram128_run : box27031_5_gram127_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram127_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram127_left

private def box27031_5_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram127_left 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box27031_5_gram128_left : Option (Grid 12) := box27031_5_gram128_leftRows.map Grid.ofRows
private theorem box27031_5_gram128_left_eq : splitChild? row27031Orientation.signs box27031_5_gram127_left 0 0 4 7 (-112494026408898) false = box27031_5_gram128_left := by decide +kernel

private def box27031_5_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram127_left 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box27031_5_gram128_right : Option (Grid 12) := box27031_5_gram128_rightRows.map Grid.ofRows
private theorem box27031_5_gram128_right_eq : splitChild? row27031Orientation.signs box27031_5_gram127_left 0 0 4 7 (-112494026408898) true = box27031_5_gram128_right := by decide +kernel

private def box27031_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram128_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_5_gram129_run0 : Option (Grid 12) := box27031_5_gram129_run0Rows.map Grid.ofRows
private theorem box27031_5_gram129_run0_eq : (box27031_5_gram128_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_5_gram129_run0 := by decide +kernel

private theorem box27031_5_gram129_run : box27031_5_gram128_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_5_gram129_run0 :=
  box27031_5_gram129_run0_eq

private def box27031_5_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram129_run0 0 0 0 10 (-63801106971718) false).map Grid.toRows)
private def box27031_5_gram129_left : Option (Grid 12) := box27031_5_gram129_leftRows.map Grid.ofRows
private theorem box27031_5_gram129_left_eq : splitChild? row27031Orientation.signs box27031_5_gram129_run0 0 0 0 10 (-63801106971718) false = box27031_5_gram129_left := by decide +kernel

private def box27031_5_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram129_run0 0 0 0 10 (-63801106971718) true).map Grid.toRows)
private def box27031_5_gram129_right : Option (Grid 12) := box27031_5_gram129_rightRows.map Grid.ofRows
private theorem box27031_5_gram129_right_eq : splitChild? row27031Orientation.signs box27031_5_gram129_run0 0 0 0 10 (-63801106971718) true = box27031_5_gram129_right := by decide +kernel

private theorem box27031_5_gram130_run : box27031_5_gram129_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram129_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram129_left

private def box27031_5_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram129_left 0 0 0 7 (65738790323292) false).map Grid.toRows)
private def box27031_5_gram130_left : Option (Grid 12) := box27031_5_gram130_leftRows.map Grid.ofRows
private theorem box27031_5_gram130_left_eq : splitChild? row27031Orientation.signs box27031_5_gram129_left 0 0 0 7 (65738790323292) false = box27031_5_gram130_left := by decide +kernel

private def box27031_5_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram129_left 0 0 0 7 (65738790323292) true).map Grid.toRows)
private def box27031_5_gram130_right : Option (Grid 12) := box27031_5_gram130_rightRows.map Grid.ofRows
private theorem box27031_5_gram130_right_eq : splitChild? row27031Orientation.signs box27031_5_gram129_left 0 0 0 7 (65738790323292) true = box27031_5_gram130_right := by decide +kernel

private theorem box27031_5_gram131_run : box27031_5_gram130_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram130_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram130_left

private def box27031_5_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram130_left 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram131_left : Option (Grid 12) := box27031_5_gram131_leftRows.map Grid.ofRows
private theorem box27031_5_gram131_left_eq : splitChild? row27031Orientation.signs box27031_5_gram130_left 0 0 4 7 (-159249262494504) false = box27031_5_gram131_left := by decide +kernel

private def box27031_5_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram130_left 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram131_right : Option (Grid 12) := box27031_5_gram131_rightRows.map Grid.ofRows
private theorem box27031_5_gram131_right_eq : splitChild? row27031Orientation.signs box27031_5_gram130_left 0 0 4 7 (-159249262494504) true = box27031_5_gram131_right := by decide +kernel

private def box27031_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram131_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_5_gram132_run0 : Option (Grid 12) := box27031_5_gram132_run0Rows.map Grid.ofRows
private theorem box27031_5_gram132_run0_eq : (box27031_5_gram131_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_5_gram132_run0 := by decide +kernel

private theorem box27031_5_gram132_run : box27031_5_gram131_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_5_gram132_run0 :=
  box27031_5_gram132_run0_eq

private def box27031_5_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram132_run0 0 0 0 10 (-87501672239784) false).map Grid.toRows)
private def box27031_5_gram132_left : Option (Grid 12) := box27031_5_gram132_leftRows.map Grid.ofRows
private theorem box27031_5_gram132_left_eq : splitChild? row27031Orientation.signs box27031_5_gram132_run0 0 0 0 10 (-87501672239784) false = box27031_5_gram132_left := by decide +kernel

private def box27031_5_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram132_run0 0 0 0 10 (-87501672239784) true).map Grid.toRows)
private def box27031_5_gram132_right : Option (Grid 12) := box27031_5_gram132_rightRows.map Grid.ofRows
private theorem box27031_5_gram132_right_eq : splitChild? row27031Orientation.signs box27031_5_gram132_run0 0 0 0 10 (-87501672239784) true = box27031_5_gram132_right := by decide +kernel

private def box27031_5_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram132_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_5_gram133_run0 : Option (Grid 12) := box27031_5_gram133_run0Rows.map Grid.ofRows
private theorem box27031_5_gram133_run0_eq : (box27031_5_gram132_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_5_gram133_run0 := by decide +kernel

private theorem box27031_5_gram133_run : box27031_5_gram132_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_5_gram133_run0 :=
  box27031_5_gram133_run0_eq

private def box27031_5_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram133_run0 0 0 0 7 (42361172280489) false).map Grid.toRows)
private def box27031_5_gram133_left : Option (Grid 12) := box27031_5_gram133_leftRows.map Grid.ofRows
private theorem box27031_5_gram133_left_eq : splitChild? row27031Orientation.signs box27031_5_gram133_run0 0 0 0 7 (42361172280489) false = box27031_5_gram133_left := by decide +kernel

private def box27031_5_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram133_run0 0 0 0 7 (42361172280489) true).map Grid.toRows)
private def box27031_5_gram133_right : Option (Grid 12) := box27031_5_gram133_rightRows.map Grid.ofRows
private theorem box27031_5_gram133_right_eq : splitChild? row27031Orientation.signs box27031_5_gram133_run0 0 0 0 7 (42361172280489) true = box27031_5_gram133_right := by decide +kernel

private theorem box27031_5_gram134_run : box27031_5_gram133_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram133_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram133_left

private def box27031_5_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram133_left 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram134_left : Option (Grid 12) := box27031_5_gram134_leftRows.map Grid.ofRows
private theorem box27031_5_gram134_left_eq : splitChild? row27031Orientation.signs box27031_5_gram133_left 0 0 4 7 (-182626880537307) false = box27031_5_gram134_left := by decide +kernel

private def box27031_5_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram133_left 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram134_right : Option (Grid 12) := box27031_5_gram134_rightRows.map Grid.ofRows
private theorem box27031_5_gram134_right_eq : splitChild? row27031Orientation.signs box27031_5_gram133_left 0 0 4 7 (-182626880537307) true = box27031_5_gram134_right := by decide +kernel

private def box27031_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram134_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_5_gram135_run0 : Option (Grid 12) := box27031_5_gram135_run0Rows.map Grid.ofRows
private theorem box27031_5_gram135_run0_eq : (box27031_5_gram134_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_5_gram135_run0 := by decide +kernel

private theorem box27031_5_gram135_run : box27031_5_gram134_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_5_gram135_run0 :=
  box27031_5_gram135_run0_eq

def box27031_5_gram135 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_5_gram135_checked : box27031_5_gram135.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram134_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram135_run (by decide +kernel)

private def box27031_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram134_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_5_gram136_run0 : Option (Grid 12) := box27031_5_gram136_run0Rows.map Grid.ofRows
private theorem box27031_5_gram136_run0_eq : (box27031_5_gram134_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_5_gram136_run0 := by decide +kernel

private theorem box27031_5_gram136_run : box27031_5_gram134_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_5_gram136_run0 :=
  box27031_5_gram136_run0_eq

def box27031_5_gram136 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_5_gram136_checked : box27031_5_gram136.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram134_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram136_run (by decide +kernel)

def box27031_5_gram134 : Tree 12 := .split 0 0x0 4 7 (-182626880537307) box27031_5_gram135 box27031_5_gram136
private theorem box27031_5_gram134_checked : box27031_5_gram134.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram133_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram134_run box27031_5_gram134_left_eq box27031_5_gram134_right_eq box27031_5_gram135_checked box27031_5_gram136_checked

private theorem box27031_5_gram137_run : box27031_5_gram133_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram133_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram133_right

private def box27031_5_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram133_right 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram137_left : Option (Grid 12) := box27031_5_gram137_leftRows.map Grid.ofRows
private theorem box27031_5_gram137_left_eq : splitChild? row27031Orientation.signs box27031_5_gram133_right 0 0 4 7 (-182626880537307) false = box27031_5_gram137_left := by decide +kernel

private def box27031_5_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram133_right 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram137_right : Option (Grid 12) := box27031_5_gram137_rightRows.map Grid.ofRows
private theorem box27031_5_gram137_right_eq : splitChild? row27031Orientation.signs box27031_5_gram133_right 0 0 4 7 (-182626880537307) true = box27031_5_gram137_right := by decide +kernel

private def box27031_5_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram137_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_5_gram138_run0 : Option (Grid 12) := box27031_5_gram138_run0Rows.map Grid.ofRows
private theorem box27031_5_gram138_run0_eq : (box27031_5_gram137_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_5_gram138_run0 := by decide +kernel

private theorem box27031_5_gram138_run : box27031_5_gram137_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_5_gram138_run0 :=
  box27031_5_gram138_run0_eq

def box27031_5_gram138 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_5_gram138_checked : box27031_5_gram138.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram137_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram138_run (by decide +kernel)

private def box27031_5_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram137_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_5_gram139_run0 : Option (Grid 12) := box27031_5_gram139_run0Rows.map Grid.ofRows
private theorem box27031_5_gram139_run0_eq : (box27031_5_gram137_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_5_gram139_run0 := by decide +kernel

private theorem box27031_5_gram139_run : box27031_5_gram137_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_5_gram139_run0 :=
  box27031_5_gram139_run0_eq

def box27031_5_gram139 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_5_gram139_checked : box27031_5_gram139.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram137_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram139_run (by decide +kernel)

def box27031_5_gram137 : Tree 12 := .split 0 0x0 4 7 (-182626880537307) box27031_5_gram138 box27031_5_gram139
private theorem box27031_5_gram137_checked : box27031_5_gram137.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram133_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram137_run box27031_5_gram137_left_eq box27031_5_gram137_right_eq box27031_5_gram138_checked box27031_5_gram139_checked

def box27031_5_gram133 : Tree 12 := .split 1 0xa430 0 7 (42361172280489) box27031_5_gram134 box27031_5_gram137
private theorem box27031_5_gram133_checked : box27031_5_gram133.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram132_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram133_run box27031_5_gram133_left_eq box27031_5_gram133_right_eq box27031_5_gram134_checked box27031_5_gram137_checked

private def box27031_5_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram132_right.bind (run row27031Orientation.signs 2 0x90a7a430))).map Grid.toRows)
private def box27031_5_gram140_run0 : Option (Grid 12) := box27031_5_gram140_run0Rows.map Grid.ofRows
private theorem box27031_5_gram140_run0_eq : (box27031_5_gram132_right.bind (run row27031Orientation.signs 2 0x90a7a430)) = box27031_5_gram140_run0 := by decide +kernel

private theorem box27031_5_gram140_run : box27031_5_gram132_right.bind (run row27031Orientation.signs 2 0x90a7a430) = box27031_5_gram140_run0 :=
  box27031_5_gram140_run0_eq

private def box27031_5_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram140_run0 0 0 0 7 (42361172280489) false).map Grid.toRows)
private def box27031_5_gram140_left : Option (Grid 12) := box27031_5_gram140_leftRows.map Grid.ofRows
private theorem box27031_5_gram140_left_eq : splitChild? row27031Orientation.signs box27031_5_gram140_run0 0 0 0 7 (42361172280489) false = box27031_5_gram140_left := by decide +kernel

private def box27031_5_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram140_run0 0 0 0 7 (42361172280489) true).map Grid.toRows)
private def box27031_5_gram140_right : Option (Grid 12) := box27031_5_gram140_rightRows.map Grid.ofRows
private theorem box27031_5_gram140_right_eq : splitChild? row27031Orientation.signs box27031_5_gram140_run0 0 0 0 7 (42361172280489) true = box27031_5_gram140_right := by decide +kernel

private def box27031_5_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram140_left.bind (run row27031Orientation.signs 6 0x109790a470a4a97474a0a470))).map Grid.toRows)
private def box27031_5_gram141_run0 : Option (Grid 12) := box27031_5_gram141_run0Rows.map Grid.ofRows
private theorem box27031_5_gram141_run0_eq : (box27031_5_gram140_left.bind (run row27031Orientation.signs 6 0x109790a470a4a97474a0a470)) = box27031_5_gram141_run0 := by decide +kernel

private theorem box27031_5_gram141_run : box27031_5_gram140_left.bind (run row27031Orientation.signs 6 0x109790a470a4a97474a0a470) = box27031_5_gram141_run0 :=
  box27031_5_gram141_run0_eq

def box27031_5_gram141 : Tree 12 := .close 6 0x109790a470a4a97474a0a470
private theorem box27031_5_gram141_checked : box27031_5_gram141.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram140_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram141_run (by decide +kernel)

private def box27031_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram140_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470))).map Grid.toRows)
private def box27031_5_gram142_run0 : Option (Grid 12) := box27031_5_gram142_run0Rows.map Grid.ofRows
private theorem box27031_5_gram142_run0_eq : (box27031_5_gram140_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470)) = box27031_5_gram142_run0 := by decide +kernel

private theorem box27031_5_gram142_run : box27031_5_gram140_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470) = box27031_5_gram142_run0 :=
  box27031_5_gram142_run0_eq

def box27031_5_gram142 : Tree 12 := .close 5 0x109790a4a97474a0a470
private theorem box27031_5_gram142_checked : box27031_5_gram142.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram140_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram142_run (by decide +kernel)

def box27031_5_gram140 : Tree 12 := .split 2 0x90a7a430 0 7 (42361172280489) box27031_5_gram141 box27031_5_gram142
private theorem box27031_5_gram140_checked : box27031_5_gram140.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram132_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram140_run box27031_5_gram140_left_eq box27031_5_gram140_right_eq box27031_5_gram141_checked box27031_5_gram142_checked

def box27031_5_gram132 : Tree 12 := .split 1 0xa497 0 10 (-87501672239784) box27031_5_gram133 box27031_5_gram140
private theorem box27031_5_gram132_checked : box27031_5_gram132.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram131_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram132_run box27031_5_gram132_left_eq box27031_5_gram132_right_eq box27031_5_gram133_checked box27031_5_gram140_checked

private theorem box27031_5_gram143_run : box27031_5_gram131_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram131_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram131_right

private def box27031_5_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram131_right 0 0 0 10 (-87501672239784) false).map Grid.toRows)
private def box27031_5_gram143_left : Option (Grid 12) := box27031_5_gram143_leftRows.map Grid.ofRows
private theorem box27031_5_gram143_left_eq : splitChild? row27031Orientation.signs box27031_5_gram131_right 0 0 0 10 (-87501672239784) false = box27031_5_gram143_left := by decide +kernel

private def box27031_5_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram131_right 0 0 0 10 (-87501672239784) true).map Grid.toRows)
private def box27031_5_gram143_right : Option (Grid 12) := box27031_5_gram143_rightRows.map Grid.ofRows
private theorem box27031_5_gram143_right_eq : splitChild? row27031Orientation.signs box27031_5_gram131_right 0 0 0 10 (-87501672239784) true = box27031_5_gram143_right := by decide +kernel

private theorem box27031_5_gram144_run : box27031_5_gram143_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram143_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram143_left

private def box27031_5_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram143_left 0 0 0 7 (42361172280489) false).map Grid.toRows)
private def box27031_5_gram144_left : Option (Grid 12) := box27031_5_gram144_leftRows.map Grid.ofRows
private theorem box27031_5_gram144_left_eq : splitChild? row27031Orientation.signs box27031_5_gram143_left 0 0 0 7 (42361172280489) false = box27031_5_gram144_left := by decide +kernel

private def box27031_5_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram143_left 0 0 0 7 (42361172280489) true).map Grid.toRows)
private def box27031_5_gram144_right : Option (Grid 12) := box27031_5_gram144_rightRows.map Grid.ofRows
private theorem box27031_5_gram144_right_eq : splitChild? row27031Orientation.signs box27031_5_gram143_left 0 0 0 7 (42361172280489) true = box27031_5_gram144_right := by decide +kernel

private def box27031_5_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram144_left.bind (run row27031Orientation.signs 15 0x8074804387a08470843080a78043804187a08470804187a0847080a787a0))).map Grid.toRows)
private def box27031_5_gram145_run0 : Option (Grid 12) := box27031_5_gram145_run0Rows.map Grid.ofRows
private theorem box27031_5_gram145_run0_eq : (box27031_5_gram144_left.bind (run row27031Orientation.signs 15 0x8074804387a08470843080a78043804187a08470804187a0847080a787a0)) = box27031_5_gram145_run0 := by decide +kernel

private theorem box27031_5_gram145_run : box27031_5_gram144_left.bind (run row27031Orientation.signs 15 0x8074804387a08470843080a78043804187a08470804187a0847080a787a0) = box27031_5_gram145_run0 :=
  box27031_5_gram145_run0_eq

def box27031_5_gram145 : Tree 12 := .close 15 0x8074804387a08470843080a78043804187a08470804187a0847080a787a0
private theorem box27031_5_gram145_checked : box27031_5_gram145.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram144_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram145_run (by decide +kernel)

private theorem box27031_5_gram146_run : box27031_5_gram144_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram144_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram144_right

private def box27031_5_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram144_right 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram146_left : Option (Grid 12) := box27031_5_gram146_leftRows.map Grid.ofRows
private theorem box27031_5_gram146_left_eq : splitChild? row27031Orientation.signs box27031_5_gram144_right 0 0 4 7 (-135871644451701) false = box27031_5_gram146_left := by decide +kernel

private def box27031_5_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram144_right 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram146_right : Option (Grid 12) := box27031_5_gram146_rightRows.map Grid.ofRows
private theorem box27031_5_gram146_right_eq : splitChild? row27031Orientation.signs box27031_5_gram144_right 0 0 4 7 (-135871644451701) true = box27031_5_gram146_right := by decide +kernel

private def box27031_5_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram146_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_5_gram147_run0 : Option (Grid 12) := box27031_5_gram147_run0Rows.map Grid.ofRows
private theorem box27031_5_gram147_run0_eq : (box27031_5_gram146_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_5_gram147_run0 := by decide +kernel

private theorem box27031_5_gram147_run : box27031_5_gram146_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_5_gram147_run0 :=
  box27031_5_gram147_run0_eq

def box27031_5_gram147 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_5_gram147_checked : box27031_5_gram147.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram146_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram147_run (by decide +kernel)

private def box27031_5_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram146_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_5_gram148_run0 : Option (Grid 12) := box27031_5_gram148_run0Rows.map Grid.ofRows
private theorem box27031_5_gram148_run0_eq : (box27031_5_gram146_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_5_gram148_run0 := by decide +kernel

private theorem box27031_5_gram148_run : box27031_5_gram146_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_5_gram148_run0 :=
  box27031_5_gram148_run0_eq

def box27031_5_gram148 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_5_gram148_checked : box27031_5_gram148.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram146_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram148_run (by decide +kernel)

def box27031_5_gram146 : Tree 12 := .split 0 0x0 4 7 (-135871644451701) box27031_5_gram147 box27031_5_gram148
private theorem box27031_5_gram146_checked : box27031_5_gram146.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram144_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram146_run box27031_5_gram146_left_eq box27031_5_gram146_right_eq box27031_5_gram147_checked box27031_5_gram148_checked

def box27031_5_gram144 : Tree 12 := .split 0 0x0 0 7 (42361172280489) box27031_5_gram145 box27031_5_gram146
private theorem box27031_5_gram144_checked : box27031_5_gram144.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram143_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram144_run box27031_5_gram144_left_eq box27031_5_gram144_right_eq box27031_5_gram145_checked box27031_5_gram146_checked

private def box27031_5_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram143_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_5_gram149_run0 : Option (Grid 12) := box27031_5_gram149_run0Rows.map Grid.ofRows
private theorem box27031_5_gram149_run0_eq : (box27031_5_gram143_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_5_gram149_run0 := by decide +kernel

private theorem box27031_5_gram149_run : box27031_5_gram143_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_5_gram149_run0 :=
  box27031_5_gram149_run0_eq

private def box27031_5_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram149_run0 0 0 0 7 (42361172280489) false).map Grid.toRows)
private def box27031_5_gram149_left : Option (Grid 12) := box27031_5_gram149_leftRows.map Grid.ofRows
private theorem box27031_5_gram149_left_eq : splitChild? row27031Orientation.signs box27031_5_gram149_run0 0 0 0 7 (42361172280489) false = box27031_5_gram149_left := by decide +kernel

private def box27031_5_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram149_run0 0 0 0 7 (42361172280489) true).map Grid.toRows)
private def box27031_5_gram149_right : Option (Grid 12) := box27031_5_gram149_rightRows.map Grid.ofRows
private theorem box27031_5_gram149_right_eq : splitChild? row27031Orientation.signs box27031_5_gram149_run0 0 0 0 7 (42361172280489) true = box27031_5_gram149_right := by decide +kernel

private def box27031_5_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram149_left.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_5_gram150_run0 : Option (Grid 12) := box27031_5_gram150_run0Rows.map Grid.ofRows
private theorem box27031_5_gram150_run0_eq : (box27031_5_gram149_left.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_5_gram150_run0 := by decide +kernel

private theorem box27031_5_gram150_run : box27031_5_gram149_left.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_5_gram150_run0 :=
  box27031_5_gram150_run0_eq

def box27031_5_gram150 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_5_gram150_checked : box27031_5_gram150.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram149_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram150_run (by decide +kernel)

private def box27031_5_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram149_right.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_5_gram151_run0 : Option (Grid 12) := box27031_5_gram151_run0Rows.map Grid.ofRows
private theorem box27031_5_gram151_run0_eq : (box27031_5_gram149_right.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_5_gram151_run0 := by decide +kernel

private theorem box27031_5_gram151_run : box27031_5_gram149_right.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_5_gram151_run0 :=
  box27031_5_gram151_run0_eq

def box27031_5_gram151 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_5_gram151_checked : box27031_5_gram151.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram149_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram151_run (by decide +kernel)

def box27031_5_gram149 : Tree 12 := .split 1 0xa430 0 7 (42361172280489) box27031_5_gram150 box27031_5_gram151
private theorem box27031_5_gram149_checked : box27031_5_gram149.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram143_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram149_run box27031_5_gram149_left_eq box27031_5_gram149_right_eq box27031_5_gram150_checked box27031_5_gram151_checked

def box27031_5_gram143 : Tree 12 := .split 0 0x0 0 10 (-87501672239784) box27031_5_gram144 box27031_5_gram149
private theorem box27031_5_gram143_checked : box27031_5_gram143.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram131_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram143_run box27031_5_gram143_left_eq box27031_5_gram143_right_eq box27031_5_gram144_checked box27031_5_gram149_checked

def box27031_5_gram131 : Tree 12 := .split 0 0x0 4 7 (-159249262494504) box27031_5_gram132 box27031_5_gram143
private theorem box27031_5_gram131_checked : box27031_5_gram131.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram130_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram131_run box27031_5_gram131_left_eq box27031_5_gram131_right_eq box27031_5_gram132_checked box27031_5_gram143_checked

private def box27031_5_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram130_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_5_gram152_run0 : Option (Grid 12) := box27031_5_gram152_run0Rows.map Grid.ofRows
private theorem box27031_5_gram152_run0_eq : (box27031_5_gram130_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_5_gram152_run0 := by decide +kernel

private theorem box27031_5_gram152_run : box27031_5_gram130_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_5_gram152_run0 :=
  box27031_5_gram152_run0_eq

private def box27031_5_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram152_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram152_left : Option (Grid 12) := box27031_5_gram152_leftRows.map Grid.ofRows
private theorem box27031_5_gram152_left_eq : splitChild? row27031Orientation.signs box27031_5_gram152_run0 0 0 4 7 (-159249262494504) false = box27031_5_gram152_left := by decide +kernel

private def box27031_5_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram152_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram152_right : Option (Grid 12) := box27031_5_gram152_rightRows.map Grid.ofRows
private theorem box27031_5_gram152_right_eq : splitChild? row27031Orientation.signs box27031_5_gram152_run0 0 0 4 7 (-159249262494504) true = box27031_5_gram152_right := by decide +kernel

private def box27031_5_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram152_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_5_gram153_run0 : Option (Grid 12) := box27031_5_gram153_run0Rows.map Grid.ofRows
private theorem box27031_5_gram153_run0_eq : (box27031_5_gram152_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_5_gram153_run0 := by decide +kernel

private theorem box27031_5_gram153_run : box27031_5_gram152_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_5_gram153_run0 :=
  box27031_5_gram153_run0_eq

private def box27031_5_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram153_run0 0 0 0 10 (-87501672239784) false).map Grid.toRows)
private def box27031_5_gram153_left : Option (Grid 12) := box27031_5_gram153_leftRows.map Grid.ofRows
private theorem box27031_5_gram153_left_eq : splitChild? row27031Orientation.signs box27031_5_gram153_run0 0 0 0 10 (-87501672239784) false = box27031_5_gram153_left := by decide +kernel

private def box27031_5_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram153_run0 0 0 0 10 (-87501672239784) true).map Grid.toRows)
private def box27031_5_gram153_right : Option (Grid 12) := box27031_5_gram153_rightRows.map Grid.ofRows
private theorem box27031_5_gram153_right_eq : splitChild? row27031Orientation.signs box27031_5_gram153_run0 0 0 0 10 (-87501672239784) true = box27031_5_gram153_right := by decide +kernel

private def box27031_5_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram153_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_5_gram154_run0 : Option (Grid 12) := box27031_5_gram154_run0Rows.map Grid.ofRows
private theorem box27031_5_gram154_run0_eq : (box27031_5_gram153_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_5_gram154_run0 := by decide +kernel

private theorem box27031_5_gram154_run : box27031_5_gram153_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_5_gram154_run0 :=
  box27031_5_gram154_run0_eq

private def box27031_5_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram154_run0 0 0 0 7 (89116408366095) false).map Grid.toRows)
private def box27031_5_gram154_left : Option (Grid 12) := box27031_5_gram154_leftRows.map Grid.ofRows
private theorem box27031_5_gram154_left_eq : splitChild? row27031Orientation.signs box27031_5_gram154_run0 0 0 0 7 (89116408366095) false = box27031_5_gram154_left := by decide +kernel

private def box27031_5_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram154_run0 0 0 0 7 (89116408366095) true).map Grid.toRows)
private def box27031_5_gram154_right : Option (Grid 12) := box27031_5_gram154_rightRows.map Grid.ofRows
private theorem box27031_5_gram154_right_eq : splitChild? row27031Orientation.signs box27031_5_gram154_run0 0 0 0 7 (89116408366095) true = box27031_5_gram154_right := by decide +kernel

private theorem box27031_5_gram155_run : box27031_5_gram154_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram154_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram154_left

private def box27031_5_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram154_left 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram155_left : Option (Grid 12) := box27031_5_gram155_leftRows.map Grid.ofRows
private theorem box27031_5_gram155_left_eq : splitChild? row27031Orientation.signs box27031_5_gram154_left 0 0 4 7 (-182626880537307) false = box27031_5_gram155_left := by decide +kernel

private def box27031_5_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram154_left 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram155_right : Option (Grid 12) := box27031_5_gram155_rightRows.map Grid.ofRows
private theorem box27031_5_gram155_right_eq : splitChild? row27031Orientation.signs box27031_5_gram154_left 0 0 4 7 (-182626880537307) true = box27031_5_gram155_right := by decide +kernel

private def box27031_5_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram155_left.bind (run row27031Orientation.signs 12 0x9074904174a0a47090a79174a971a4717140a49771949174))).map Grid.toRows)
private def box27031_5_gram156_run0 : Option (Grid 12) := box27031_5_gram156_run0Rows.map Grid.ofRows
private theorem box27031_5_gram156_run0_eq : (box27031_5_gram155_left.bind (run row27031Orientation.signs 12 0x9074904174a0a47090a79174a971a4717140a49771949174)) = box27031_5_gram156_run0 := by decide +kernel

private theorem box27031_5_gram156_run : box27031_5_gram155_left.bind (run row27031Orientation.signs 12 0x9074904174a0a47090a79174a971a4717140a49771949174) = box27031_5_gram156_run0 :=
  box27031_5_gram156_run0_eq

def box27031_5_gram156 : Tree 12 := .close 12 0x9074904174a0a47090a79174a971a4717140a49771949174
private theorem box27031_5_gram156_checked : box27031_5_gram156.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram155_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram156_run (by decide +kernel)

private def box27031_5_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram155_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_5_gram157_run0 : Option (Grid 12) := box27031_5_gram157_run0Rows.map Grid.ofRows
private theorem box27031_5_gram157_run0_eq : (box27031_5_gram155_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_5_gram157_run0 := by decide +kernel

private theorem box27031_5_gram157_run : box27031_5_gram155_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_5_gram157_run0 :=
  box27031_5_gram157_run0_eq

def box27031_5_gram157 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_5_gram157_checked : box27031_5_gram157.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram155_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram157_run (by decide +kernel)

def box27031_5_gram155 : Tree 12 := .split 0 0x0 4 7 (-182626880537307) box27031_5_gram156 box27031_5_gram157
private theorem box27031_5_gram155_checked : box27031_5_gram155.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram154_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram155_run box27031_5_gram155_left_eq box27031_5_gram155_right_eq box27031_5_gram156_checked box27031_5_gram157_checked

private def box27031_5_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram154_right.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_5_gram158_run0 : Option (Grid 12) := box27031_5_gram158_run0Rows.map Grid.ofRows
private theorem box27031_5_gram158_run0_eq : (box27031_5_gram154_right.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_5_gram158_run0 := by decide +kernel

private theorem box27031_5_gram158_run : box27031_5_gram154_right.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_5_gram158_run0 :=
  box27031_5_gram158_run0_eq

private def box27031_5_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram158_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram158_left : Option (Grid 12) := box27031_5_gram158_leftRows.map Grid.ofRows
private theorem box27031_5_gram158_left_eq : splitChild? row27031Orientation.signs box27031_5_gram158_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram158_left := by decide +kernel

private def box27031_5_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram158_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram158_right : Option (Grid 12) := box27031_5_gram158_rightRows.map Grid.ofRows
private theorem box27031_5_gram158_right_eq : splitChild? row27031Orientation.signs box27031_5_gram158_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram158_right := by decide +kernel

private def box27031_5_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram158_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194))).map Grid.toRows)
private def box27031_5_gram159_run0 : Option (Grid 12) := box27031_5_gram159_run0Rows.map Grid.ofRows
private theorem box27031_5_gram159_run0_eq : (box27031_5_gram158_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194)) = box27031_5_gram159_run0 := by decide +kernel

private theorem box27031_5_gram159_run : box27031_5_gram158_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194) = box27031_5_gram159_run0 :=
  box27031_5_gram159_run0_eq

def box27031_5_gram159 : Tree 12 := .close 16 0x90439372907292a1a97193419041734021309174734132a0a3407140a4977194
private theorem box27031_5_gram159_checked : box27031_5_gram159.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram158_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram159_run (by decide +kernel)

private def box27031_5_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram158_right.bind (run row27031Orientation.signs 13 0xa94292a1a97142a0a470a270a130a197a9749174a074a4717140))).map Grid.toRows)
private def box27031_5_gram160_run0 : Option (Grid 12) := box27031_5_gram160_run0Rows.map Grid.ofRows
private theorem box27031_5_gram160_run0_eq : (box27031_5_gram158_right.bind (run row27031Orientation.signs 13 0xa94292a1a97142a0a470a270a130a197a9749174a074a4717140)) = box27031_5_gram160_run0 := by decide +kernel

private theorem box27031_5_gram160_run : box27031_5_gram158_right.bind (run row27031Orientation.signs 13 0xa94292a1a97142a0a470a270a130a197a9749174a074a4717140) = box27031_5_gram160_run0 :=
  box27031_5_gram160_run0_eq

def box27031_5_gram160 : Tree 12 := .close 13 0xa94292a1a97142a0a470a270a130a197a9749174a074a4717140
private theorem box27031_5_gram160_checked : box27031_5_gram160.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram158_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram160_run (by decide +kernel)

def box27031_5_gram158 : Tree 12 := .split 3 0x213032a0a270 4 7 (-182626880537307) box27031_5_gram159 box27031_5_gram160
private theorem box27031_5_gram158_checked : box27031_5_gram158.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram154_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram158_run box27031_5_gram158_left_eq box27031_5_gram158_right_eq box27031_5_gram159_checked box27031_5_gram160_checked

def box27031_5_gram154 : Tree 12 := .split 1 0xa130 0 7 (89116408366095) box27031_5_gram155 box27031_5_gram158
private theorem box27031_5_gram154_checked : box27031_5_gram154.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram153_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram154_run box27031_5_gram154_left_eq box27031_5_gram154_right_eq box27031_5_gram155_checked box27031_5_gram158_checked

private def box27031_5_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram153_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_5_gram161_run0 : Option (Grid 12) := box27031_5_gram161_run0Rows.map Grid.ofRows
private theorem box27031_5_gram161_run0_eq : (box27031_5_gram153_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_5_gram161_run0 := by decide +kernel

private theorem box27031_5_gram161_run : box27031_5_gram153_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_5_gram161_run0 :=
  box27031_5_gram161_run0_eq

private def box27031_5_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram161_run0 0 0 0 7 (89116408366095) false).map Grid.toRows)
private def box27031_5_gram161_left : Option (Grid 12) := box27031_5_gram161_leftRows.map Grid.ofRows
private theorem box27031_5_gram161_left_eq : splitChild? row27031Orientation.signs box27031_5_gram161_run0 0 0 0 7 (89116408366095) false = box27031_5_gram161_left := by decide +kernel

private def box27031_5_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram161_run0 0 0 0 7 (89116408366095) true).map Grid.toRows)
private def box27031_5_gram161_right : Option (Grid 12) := box27031_5_gram161_rightRows.map Grid.ofRows
private theorem box27031_5_gram161_right_eq : splitChild? row27031Orientation.signs box27031_5_gram161_run0 0 0 0 7 (89116408366095) true = box27031_5_gram161_right := by decide +kernel

private def box27031_5_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram161_left.bind (run row27031Orientation.signs 3 0x904191747140))).map Grid.toRows)
private def box27031_5_gram162_run0 : Option (Grid 12) := box27031_5_gram162_run0Rows.map Grid.ofRows
private theorem box27031_5_gram162_run0_eq : (box27031_5_gram161_left.bind (run row27031Orientation.signs 3 0x904191747140)) = box27031_5_gram162_run0 := by decide +kernel

private theorem box27031_5_gram162_run : box27031_5_gram161_left.bind (run row27031Orientation.signs 3 0x904191747140) = box27031_5_gram162_run0 :=
  box27031_5_gram162_run0_eq

private def box27031_5_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram162_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram162_left : Option (Grid 12) := box27031_5_gram162_leftRows.map Grid.ofRows
private theorem box27031_5_gram162_left_eq : splitChild? row27031Orientation.signs box27031_5_gram162_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram162_left := by decide +kernel

private def box27031_5_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram162_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram162_right : Option (Grid 12) := box27031_5_gram162_rightRows.map Grid.ofRows
private theorem box27031_5_gram162_right_eq : splitChild? row27031Orientation.signs box27031_5_gram162_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram162_right := by decide +kernel

private def box27031_5_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram162_left.bind (run row27031Orientation.signs 5 0xa94090a7a497a974a470))).map Grid.toRows)
private def box27031_5_gram163_run0 : Option (Grid 12) := box27031_5_gram163_run0Rows.map Grid.ofRows
private theorem box27031_5_gram163_run0_eq : (box27031_5_gram162_left.bind (run row27031Orientation.signs 5 0xa94090a7a497a974a470)) = box27031_5_gram163_run0 := by decide +kernel

private theorem box27031_5_gram163_run : box27031_5_gram162_left.bind (run row27031Orientation.signs 5 0xa94090a7a497a974a470) = box27031_5_gram163_run0 :=
  box27031_5_gram163_run0_eq

def box27031_5_gram163 : Tree 12 := .close 5 0xa94090a7a497a974a470
private theorem box27031_5_gram163_checked : box27031_5_gram163.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram162_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram163_run (by decide +kernel)

private def box27031_5_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram162_right.bind (run row27031Orientation.signs 2 0xa074a470))).map Grid.toRows)
private def box27031_5_gram164_run0 : Option (Grid 12) := box27031_5_gram164_run0Rows.map Grid.ofRows
private theorem box27031_5_gram164_run0_eq : (box27031_5_gram162_right.bind (run row27031Orientation.signs 2 0xa074a470)) = box27031_5_gram164_run0 := by decide +kernel

private theorem box27031_5_gram164_run : box27031_5_gram162_right.bind (run row27031Orientation.signs 2 0xa074a470) = box27031_5_gram164_run0 :=
  box27031_5_gram164_run0_eq

def box27031_5_gram164 : Tree 12 := .close 2 0xa074a470
private theorem box27031_5_gram164_checked : box27031_5_gram164.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram162_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram164_run (by decide +kernel)

def box27031_5_gram162 : Tree 12 := .split 3 0x904191747140 4 7 (-182626880537307) box27031_5_gram163 box27031_5_gram164
private theorem box27031_5_gram162_checked : box27031_5_gram162.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram161_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram162_run box27031_5_gram162_left_eq box27031_5_gram162_right_eq box27031_5_gram163_checked box27031_5_gram164_checked

private def box27031_5_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram161_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_5_gram165_run0 : Option (Grid 12) := box27031_5_gram165_run0Rows.map Grid.ofRows
private theorem box27031_5_gram165_run0_eq : (box27031_5_gram161_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_5_gram165_run0 := by decide +kernel

private theorem box27031_5_gram165_run : box27031_5_gram161_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_5_gram165_run0 :=
  box27031_5_gram165_run0_eq

private def box27031_5_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram165_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram165_left : Option (Grid 12) := box27031_5_gram165_leftRows.map Grid.ofRows
private theorem box27031_5_gram165_left_eq : splitChild? row27031Orientation.signs box27031_5_gram165_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram165_left := by decide +kernel

private def box27031_5_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram165_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram165_right : Option (Grid 12) := box27031_5_gram165_rightRows.map Grid.ofRows
private theorem box27031_5_gram165_right_eq : splitChild? row27031Orientation.signs box27031_5_gram165_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram165_right := by decide +kernel

private def box27031_5_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram165_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194))).map Grid.toRows)
private def box27031_5_gram166_run0 : Option (Grid 12) := box27031_5_gram166_run0Rows.map Grid.ofRows
private theorem box27031_5_gram166_run0_eq : (box27031_5_gram165_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194)) = box27031_5_gram166_run0 := by decide +kernel

private theorem box27031_5_gram166_run : box27031_5_gram165_left.bind (run row27031Orientation.signs 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194) = box27031_5_gram166_run0 :=
  box27031_5_gram166_run0_eq

def box27031_5_gram166 : Tree 12 := .close 17 0x90439372907292a1a971934190417340a13021309174734132a0a3407140a4977194
private theorem box27031_5_gram166_checked : box27031_5_gram166.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram165_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram166_run (by decide +kernel)

private def box27031_5_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram165_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_5_gram167_run0 : Option (Grid 12) := box27031_5_gram167_run0Rows.map Grid.ofRows
private theorem box27031_5_gram167_run0_eq : (box27031_5_gram165_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_5_gram167_run0 := by decide +kernel

private theorem box27031_5_gram167_run : box27031_5_gram165_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_5_gram167_run0 :=
  box27031_5_gram167_run0_eq

def box27031_5_gram167 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_5_gram167_checked : box27031_5_gram167.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram165_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram167_run (by decide +kernel)

def box27031_5_gram165 : Tree 12 := .split 2 0x90a7a270 4 7 (-182626880537307) box27031_5_gram166 box27031_5_gram167
private theorem box27031_5_gram165_checked : box27031_5_gram165.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram161_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram165_run box27031_5_gram165_left_eq box27031_5_gram165_right_eq box27031_5_gram166_checked box27031_5_gram167_checked

def box27031_5_gram161 : Tree 12 := .split 1 0xa430 0 7 (89116408366095) box27031_5_gram162 box27031_5_gram165
private theorem box27031_5_gram161_checked : box27031_5_gram161.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram153_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram161_run box27031_5_gram161_left_eq box27031_5_gram161_right_eq box27031_5_gram162_checked box27031_5_gram165_checked

def box27031_5_gram153 : Tree 12 := .split 2 0xa4977194 0 10 (-87501672239784) box27031_5_gram154 box27031_5_gram161
private theorem box27031_5_gram153_checked : box27031_5_gram153.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram152_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram153_run box27031_5_gram153_left_eq box27031_5_gram153_right_eq box27031_5_gram154_checked box27031_5_gram161_checked

private theorem box27031_5_gram168_run : box27031_5_gram152_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram152_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram152_right

private def box27031_5_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram152_right 0 0 0 10 (-87501672239784) false).map Grid.toRows)
private def box27031_5_gram168_left : Option (Grid 12) := box27031_5_gram168_leftRows.map Grid.ofRows
private theorem box27031_5_gram168_left_eq : splitChild? row27031Orientation.signs box27031_5_gram152_right 0 0 0 10 (-87501672239784) false = box27031_5_gram168_left := by decide +kernel

private def box27031_5_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram152_right 0 0 0 10 (-87501672239784) true).map Grid.toRows)
private def box27031_5_gram168_right : Option (Grid 12) := box27031_5_gram168_rightRows.map Grid.ofRows
private theorem box27031_5_gram168_right_eq : splitChild? row27031Orientation.signs box27031_5_gram152_right 0 0 0 10 (-87501672239784) true = box27031_5_gram168_right := by decide +kernel

private def box27031_5_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram168_left.bind (run row27031Orientation.signs 5 0x213032a0a270a130a310))).map Grid.toRows)
private def box27031_5_gram169_run0 : Option (Grid 12) := box27031_5_gram169_run0Rows.map Grid.ofRows
private theorem box27031_5_gram169_run0_eq : (box27031_5_gram168_left.bind (run row27031Orientation.signs 5 0x213032a0a270a130a310)) = box27031_5_gram169_run0 := by decide +kernel

private theorem box27031_5_gram169_run : box27031_5_gram168_left.bind (run row27031Orientation.signs 5 0x213032a0a270a130a310) = box27031_5_gram169_run0 :=
  box27031_5_gram169_run0_eq

private def box27031_5_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram169_run0 0 0 0 7 (89116408366095) false).map Grid.toRows)
private def box27031_5_gram169_left : Option (Grid 12) := box27031_5_gram169_leftRows.map Grid.ofRows
private theorem box27031_5_gram169_left_eq : splitChild? row27031Orientation.signs box27031_5_gram169_run0 0 0 0 7 (89116408366095) false = box27031_5_gram169_left := by decide +kernel

private def box27031_5_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram169_run0 0 0 0 7 (89116408366095) true).map Grid.toRows)
private def box27031_5_gram169_right : Option (Grid 12) := box27031_5_gram169_rightRows.map Grid.ofRows
private theorem box27031_5_gram169_right_eq : splitChild? row27031Orientation.signs box27031_5_gram169_run0 0 0 0 7 (89116408366095) true = box27031_5_gram169_right := by decide +kernel

private def box27031_5_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram169_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270))).map Grid.toRows)
private def box27031_5_gram170_run0 : Option (Grid 12) := box27031_5_gram170_run0Rows.map Grid.ofRows
private theorem box27031_5_gram170_run0_eq : (box27031_5_gram169_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270)) = box27031_5_gram170_run0 := by decide +kernel

private theorem box27031_5_gram170_run : box27031_5_gram169_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270) = box27031_5_gram170_run0 :=
  box27031_5_gram170_run0_eq

private def box27031_5_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram170_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram170_left : Option (Grid 12) := box27031_5_gram170_leftRows.map Grid.ofRows
private theorem box27031_5_gram170_left_eq : splitChild? row27031Orientation.signs box27031_5_gram170_run0 0 0 4 7 (-135871644451701) false = box27031_5_gram170_left := by decide +kernel

private def box27031_5_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram170_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram170_right : Option (Grid 12) := box27031_5_gram170_rightRows.map Grid.ofRows
private theorem box27031_5_gram170_right_eq : splitChild? row27031Orientation.signs box27031_5_gram170_run0 0 0 4 7 (-135871644451701) true = box27031_5_gram170_right := by decide +kernel

private def box27031_5_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram170_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270))).map Grid.toRows)
private def box27031_5_gram171_run0 : Option (Grid 12) := box27031_5_gram171_run0Rows.map Grid.ofRows
private theorem box27031_5_gram171_run0_eq : (box27031_5_gram170_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270)) = box27031_5_gram171_run0 := by decide +kernel

private theorem box27031_5_gram171_run : box27031_5_gram170_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270) = box27031_5_gram171_run0 :=
  box27031_5_gram171_run0_eq

def box27031_5_gram171 : Tree 12 := .close 4 0x742042a7a4974270
private theorem box27031_5_gram171_checked : box27031_5_gram171.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram170_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram171_run (by decide +kernel)

private def box27031_5_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram170_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_5_gram172_run0 : Option (Grid 12) := box27031_5_gram172_run0Rows.map Grid.ofRows
private theorem box27031_5_gram172_run0_eq : (box27031_5_gram170_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_5_gram172_run0 := by decide +kernel

private theorem box27031_5_gram172_run : box27031_5_gram170_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_5_gram172_run0 :=
  box27031_5_gram172_run0_eq

def box27031_5_gram172 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_5_gram172_checked : box27031_5_gram172.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram170_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram172_run (by decide +kernel)

def box27031_5_gram170 : Tree 12 := .split 5 0x42a0423132a0a2704270 4 7 (-135871644451701) box27031_5_gram171 box27031_5_gram172
private theorem box27031_5_gram170_checked : box27031_5_gram170.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram169_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram170_run box27031_5_gram170_left_eq box27031_5_gram170_right_eq box27031_5_gram171_checked box27031_5_gram172_checked

private def box27031_5_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram169_right.bind (run row27031Orientation.signs 2 0x71307320))).map Grid.toRows)
private def box27031_5_gram173_run0 : Option (Grid 12) := box27031_5_gram173_run0Rows.map Grid.ofRows
private theorem box27031_5_gram173_run0_eq : (box27031_5_gram169_right.bind (run row27031Orientation.signs 2 0x71307320)) = box27031_5_gram173_run0 := by decide +kernel

private theorem box27031_5_gram173_run : box27031_5_gram169_right.bind (run row27031Orientation.signs 2 0x71307320) = box27031_5_gram173_run0 :=
  box27031_5_gram173_run0_eq

private def box27031_5_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram173_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram173_left : Option (Grid 12) := box27031_5_gram173_leftRows.map Grid.ofRows
private theorem box27031_5_gram173_left_eq : splitChild? row27031Orientation.signs box27031_5_gram173_run0 0 0 4 7 (-135871644451701) false = box27031_5_gram173_left := by decide +kernel

private def box27031_5_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram173_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram173_right : Option (Grid 12) := box27031_5_gram173_rightRows.map Grid.ofRows
private theorem box27031_5_gram173_right_eq : splitChild? row27031Orientation.signs box27031_5_gram173_run0 0 0 4 7 (-135871644451701) true = box27031_5_gram173_right := by decide +kernel

private def box27031_5_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram173_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_5_gram174_run0 : Option (Grid 12) := box27031_5_gram174_run0Rows.map Grid.ofRows
private theorem box27031_5_gram174_run0_eq : (box27031_5_gram173_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_5_gram174_run0 := by decide +kernel

private theorem box27031_5_gram174_run : box27031_5_gram173_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_5_gram174_run0 :=
  box27031_5_gram174_run0_eq

def box27031_5_gram174 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_5_gram174_checked : box27031_5_gram174.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram173_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram174_run (by decide +kernel)

private def box27031_5_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram173_right.bind (run row27031Orientation.signs 3 0xa074a4717140))).map Grid.toRows)
private def box27031_5_gram175_run0 : Option (Grid 12) := box27031_5_gram175_run0Rows.map Grid.ofRows
private theorem box27031_5_gram175_run0_eq : (box27031_5_gram173_right.bind (run row27031Orientation.signs 3 0xa074a4717140)) = box27031_5_gram175_run0 := by decide +kernel

private theorem box27031_5_gram175_run : box27031_5_gram173_right.bind (run row27031Orientation.signs 3 0xa074a4717140) = box27031_5_gram175_run0 :=
  box27031_5_gram175_run0_eq

def box27031_5_gram175 : Tree 12 := .close 3 0xa074a4717140
private theorem box27031_5_gram175_checked : box27031_5_gram175.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram173_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram175_run (by decide +kernel)

def box27031_5_gram173 : Tree 12 := .split 2 0x71307320 4 7 (-135871644451701) box27031_5_gram174 box27031_5_gram175
private theorem box27031_5_gram173_checked : box27031_5_gram173.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram169_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram173_run box27031_5_gram173_left_eq box27031_5_gram173_right_eq box27031_5_gram174_checked box27031_5_gram175_checked

def box27031_5_gram169 : Tree 12 := .split 5 0x213032a0a270a130a310 0 7 (89116408366095) box27031_5_gram170 box27031_5_gram173
private theorem box27031_5_gram169_checked : box27031_5_gram169.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram168_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram169_run box27031_5_gram169_left_eq box27031_5_gram169_right_eq box27031_5_gram170_checked box27031_5_gram173_checked

private def box27031_5_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram168_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_5_gram176_run0 : Option (Grid 12) := box27031_5_gram176_run0Rows.map Grid.ofRows
private theorem box27031_5_gram176_run0_eq : (box27031_5_gram168_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_5_gram176_run0 := by decide +kernel

private theorem box27031_5_gram176_run : box27031_5_gram168_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_5_gram176_run0 :=
  box27031_5_gram176_run0_eq

private def box27031_5_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram176_run0 0 0 0 7 (89116408366095) false).map Grid.toRows)
private def box27031_5_gram176_left : Option (Grid 12) := box27031_5_gram176_leftRows.map Grid.ofRows
private theorem box27031_5_gram176_left_eq : splitChild? row27031Orientation.signs box27031_5_gram176_run0 0 0 0 7 (89116408366095) false = box27031_5_gram176_left := by decide +kernel

private def box27031_5_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram176_run0 0 0 0 7 (89116408366095) true).map Grid.toRows)
private def box27031_5_gram176_right : Option (Grid 12) := box27031_5_gram176_rightRows.map Grid.ofRows
private theorem box27031_5_gram176_right_eq : splitChild? row27031Orientation.signs box27031_5_gram176_run0 0 0 0 7 (89116408366095) true = box27031_5_gram176_right := by decide +kernel

private def box27031_5_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram176_left.bind (run row27031Orientation.signs 5 0xa74074a9a49774a0a470))).map Grid.toRows)
private def box27031_5_gram177_run0 : Option (Grid 12) := box27031_5_gram177_run0Rows.map Grid.ofRows
private theorem box27031_5_gram177_run0_eq : (box27031_5_gram176_left.bind (run row27031Orientation.signs 5 0xa74074a9a49774a0a470)) = box27031_5_gram177_run0 := by decide +kernel

private theorem box27031_5_gram177_run : box27031_5_gram176_left.bind (run row27031Orientation.signs 5 0xa74074a9a49774a0a470) = box27031_5_gram177_run0 :=
  box27031_5_gram177_run0_eq

def box27031_5_gram177 : Tree 12 := .close 5 0xa74074a9a49774a0a470
private theorem box27031_5_gram177_checked : box27031_5_gram177.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram176_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram177_run (by decide +kernel)

private def box27031_5_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram176_right.bind (run row27031Orientation.signs 20 0x927492a1a97174a0a940a1407140214074a990a7a49771a4917474a042a0a470a270714071307320))).map Grid.toRows)
private def box27031_5_gram178_run0 : Option (Grid 12) := box27031_5_gram178_run0Rows.map Grid.ofRows
private theorem box27031_5_gram178_run0_eq : (box27031_5_gram176_right.bind (run row27031Orientation.signs 20 0x927492a1a97174a0a940a1407140214074a990a7a49771a4917474a042a0a470a270714071307320)) = box27031_5_gram178_run0 := by decide +kernel

private theorem box27031_5_gram178_run : box27031_5_gram176_right.bind (run row27031Orientation.signs 20 0x927492a1a97174a0a940a1407140214074a990a7a49771a4917474a042a0a470a270714071307320) = box27031_5_gram178_run0 :=
  box27031_5_gram178_run0_eq

def box27031_5_gram178 : Tree 12 := .close 20 0x927492a1a97174a0a940a1407140214074a990a7a49771a4917474a042a0a470a270714071307320
private theorem box27031_5_gram178_checked : box27031_5_gram178.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram176_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram178_run (by decide +kernel)

def box27031_5_gram176 : Tree 12 := .split 1 0xa430 0 7 (89116408366095) box27031_5_gram177 box27031_5_gram178
private theorem box27031_5_gram176_checked : box27031_5_gram176.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram168_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram176_run box27031_5_gram176_left_eq box27031_5_gram176_right_eq box27031_5_gram177_checked box27031_5_gram178_checked

def box27031_5_gram168 : Tree 12 := .split 0 0x0 0 10 (-87501672239784) box27031_5_gram169 box27031_5_gram176
private theorem box27031_5_gram168_checked : box27031_5_gram168.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram152_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram168_run box27031_5_gram168_left_eq box27031_5_gram168_right_eq box27031_5_gram169_checked box27031_5_gram176_checked

def box27031_5_gram152 : Tree 12 := .split 1 0x7340 4 7 (-159249262494504) box27031_5_gram153 box27031_5_gram168
private theorem box27031_5_gram152_checked : box27031_5_gram152.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram130_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram152_run box27031_5_gram152_left_eq box27031_5_gram152_right_eq box27031_5_gram153_checked box27031_5_gram168_checked

def box27031_5_gram130 : Tree 12 := .split 0 0x0 0 7 (65738790323292) box27031_5_gram131 box27031_5_gram152
private theorem box27031_5_gram130_checked : box27031_5_gram130.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram129_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram130_run box27031_5_gram130_left_eq box27031_5_gram130_right_eq box27031_5_gram131_checked box27031_5_gram152_checked

private def box27031_5_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram129_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_5_gram179_run0 : Option (Grid 12) := box27031_5_gram179_run0Rows.map Grid.ofRows
private theorem box27031_5_gram179_run0_eq : (box27031_5_gram129_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_5_gram179_run0 := by decide +kernel

private theorem box27031_5_gram179_run : box27031_5_gram129_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_5_gram179_run0 :=
  box27031_5_gram179_run0_eq

private def box27031_5_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram179_run0 0 0 0 7 (65738790323292) false).map Grid.toRows)
private def box27031_5_gram179_left : Option (Grid 12) := box27031_5_gram179_leftRows.map Grid.ofRows
private theorem box27031_5_gram179_left_eq : splitChild? row27031Orientation.signs box27031_5_gram179_run0 0 0 0 7 (65738790323292) false = box27031_5_gram179_left := by decide +kernel

private def box27031_5_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram179_run0 0 0 0 7 (65738790323292) true).map Grid.toRows)
private def box27031_5_gram179_right : Option (Grid 12) := box27031_5_gram179_rightRows.map Grid.ofRows
private theorem box27031_5_gram179_right_eq : splitChild? row27031Orientation.signs box27031_5_gram179_run0 0 0 0 7 (65738790323292) true = box27031_5_gram179_right := by decide +kernel

private def box27031_5_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram179_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_5_gram180_run0 : Option (Grid 12) := box27031_5_gram180_run0Rows.map Grid.ofRows
private theorem box27031_5_gram180_run0_eq : (box27031_5_gram179_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_5_gram180_run0 := by decide +kernel

private theorem box27031_5_gram180_run : box27031_5_gram179_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_5_gram180_run0 :=
  box27031_5_gram180_run0_eq

private def box27031_5_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram180_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram180_left : Option (Grid 12) := box27031_5_gram180_leftRows.map Grid.ofRows
private theorem box27031_5_gram180_left_eq : splitChild? row27031Orientation.signs box27031_5_gram180_run0 0 0 4 7 (-159249262494504) false = box27031_5_gram180_left := by decide +kernel

private def box27031_5_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram180_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram180_right : Option (Grid 12) := box27031_5_gram180_rightRows.map Grid.ofRows
private theorem box27031_5_gram180_right_eq : splitChild? row27031Orientation.signs box27031_5_gram180_run0 0 0 4 7 (-159249262494504) true = box27031_5_gram180_right := by decide +kernel

private def box27031_5_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram180_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470))).map Grid.toRows)
private def box27031_5_gram181_run0 : Option (Grid 12) := box27031_5_gram181_run0Rows.map Grid.ofRows
private theorem box27031_5_gram181_run0_eq : (box27031_5_gram180_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470)) = box27031_5_gram181_run0 := by decide +kernel

private theorem box27031_5_gram181_run : box27031_5_gram180_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470) = box27031_5_gram181_run0 :=
  box27031_5_gram181_run0_eq

def box27031_5_gram181 : Tree 12 := .close 4 0xa497a940a497a470
private theorem box27031_5_gram181_checked : box27031_5_gram181.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram180_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram181_run (by decide +kernel)

private def box27031_5_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram180_right.bind (run row27031Orientation.signs 6 0xa07474a9a497a97474a0a470))).map Grid.toRows)
private def box27031_5_gram182_run0 : Option (Grid 12) := box27031_5_gram182_run0Rows.map Grid.ofRows
private theorem box27031_5_gram182_run0_eq : (box27031_5_gram180_right.bind (run row27031Orientation.signs 6 0xa07474a9a497a97474a0a470)) = box27031_5_gram182_run0 := by decide +kernel

private theorem box27031_5_gram182_run : box27031_5_gram180_right.bind (run row27031Orientation.signs 6 0xa07474a9a497a97474a0a470) = box27031_5_gram182_run0 :=
  box27031_5_gram182_run0_eq

def box27031_5_gram182 : Tree 12 := .close 6 0xa07474a9a497a97474a0a470
private theorem box27031_5_gram182_checked : box27031_5_gram182.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram180_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram182_run (by decide +kernel)

def box27031_5_gram180 : Tree 12 := .split 1 0x90a7 4 7 (-159249262494504) box27031_5_gram181 box27031_5_gram182
private theorem box27031_5_gram180_checked : box27031_5_gram180.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram179_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram180_run box27031_5_gram180_left_eq box27031_5_gram180_right_eq box27031_5_gram181_checked box27031_5_gram182_checked

private theorem box27031_5_gram183_run : box27031_5_gram179_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram179_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram179_right

private def box27031_5_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram179_right 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram183_left : Option (Grid 12) := box27031_5_gram183_leftRows.map Grid.ofRows
private theorem box27031_5_gram183_left_eq : splitChild? row27031Orientation.signs box27031_5_gram179_right 0 0 4 7 (-159249262494504) false = box27031_5_gram183_left := by decide +kernel

private def box27031_5_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram179_right 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram183_right : Option (Grid 12) := box27031_5_gram183_rightRows.map Grid.ofRows
private theorem box27031_5_gram183_right_eq : splitChild? row27031Orientation.signs box27031_5_gram179_right 0 0 4 7 (-159249262494504) true = box27031_5_gram183_right := by decide +kernel

private def box27031_5_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram183_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_5_gram184_run0 : Option (Grid 12) := box27031_5_gram184_run0Rows.map Grid.ofRows
private theorem box27031_5_gram184_run0_eq : (box27031_5_gram183_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_5_gram184_run0 := by decide +kernel

private theorem box27031_5_gram184_run : box27031_5_gram183_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_5_gram184_run0 :=
  box27031_5_gram184_run0_eq

private def box27031_5_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram184_run0 0 0 0 10 (-40100541703653) false).map Grid.toRows)
private def box27031_5_gram184_left : Option (Grid 12) := box27031_5_gram184_leftRows.map Grid.ofRows
private theorem box27031_5_gram184_left_eq : splitChild? row27031Orientation.signs box27031_5_gram184_run0 0 0 0 10 (-40100541703653) false = box27031_5_gram184_left := by decide +kernel

private def box27031_5_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram184_run0 0 0 0 10 (-40100541703653) true).map Grid.toRows)
private def box27031_5_gram184_right : Option (Grid 12) := box27031_5_gram184_rightRows.map Grid.ofRows
private theorem box27031_5_gram184_right_eq : splitChild? row27031Orientation.signs box27031_5_gram184_run0 0 0 0 10 (-40100541703653) true = box27031_5_gram184_right := by decide +kernel

private def box27031_5_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram184_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_5_gram185_run0 : Option (Grid 12) := box27031_5_gram185_run0Rows.map Grid.ofRows
private theorem box27031_5_gram185_run0_eq : (box27031_5_gram184_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_5_gram185_run0 := by decide +kernel

private theorem box27031_5_gram185_run : box27031_5_gram184_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_5_gram185_run0 :=
  box27031_5_gram185_run0_eq

private def box27031_5_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram185_run0 0 0 0 7 (89116408366095) false).map Grid.toRows)
private def box27031_5_gram185_left : Option (Grid 12) := box27031_5_gram185_leftRows.map Grid.ofRows
private theorem box27031_5_gram185_left_eq : splitChild? row27031Orientation.signs box27031_5_gram185_run0 0 0 0 7 (89116408366095) false = box27031_5_gram185_left := by decide +kernel

private def box27031_5_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram185_run0 0 0 0 7 (89116408366095) true).map Grid.toRows)
private def box27031_5_gram185_right : Option (Grid 12) := box27031_5_gram185_rightRows.map Grid.ofRows
private theorem box27031_5_gram185_right_eq : splitChild? row27031Orientation.signs box27031_5_gram185_run0 0 0 0 7 (89116408366095) true = box27031_5_gram185_right := by decide +kernel

private def box27031_5_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram185_left.bind (run row27031Orientation.signs 18 0xa094a974907292a1904174a0a940a140214090a7a497a974917474a042a0a470a2707140))).map Grid.toRows)
private def box27031_5_gram186_run0 : Option (Grid 12) := box27031_5_gram186_run0Rows.map Grid.ofRows
private theorem box27031_5_gram186_run0_eq : (box27031_5_gram185_left.bind (run row27031Orientation.signs 18 0xa094a974907292a1904174a0a940a140214090a7a497a974917474a042a0a470a2707140)) = box27031_5_gram186_run0 := by decide +kernel

private theorem box27031_5_gram186_run : box27031_5_gram185_left.bind (run row27031Orientation.signs 18 0xa094a974907292a1904174a0a940a140214090a7a497a974917474a042a0a470a2707140) = box27031_5_gram186_run0 :=
  box27031_5_gram186_run0_eq

def box27031_5_gram186 : Tree 12 := .close 18 0xa094a974907292a1904174a0a940a140214090a7a497a974917474a042a0a470a2707140
private theorem box27031_5_gram186_checked : box27031_5_gram186.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram185_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram186_run (by decide +kernel)

private def box27031_5_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram185_right.bind (run row27031Orientation.signs 2 0xa470a270))).map Grid.toRows)
private def box27031_5_gram187_run0 : Option (Grid 12) := box27031_5_gram187_run0Rows.map Grid.ofRows
private theorem box27031_5_gram187_run0_eq : (box27031_5_gram185_right.bind (run row27031Orientation.signs 2 0xa470a270)) = box27031_5_gram187_run0 := by decide +kernel

private theorem box27031_5_gram187_run : box27031_5_gram185_right.bind (run row27031Orientation.signs 2 0xa470a270) = box27031_5_gram187_run0 :=
  box27031_5_gram187_run0_eq

private def box27031_5_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram187_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram187_left : Option (Grid 12) := box27031_5_gram187_leftRows.map Grid.ofRows
private theorem box27031_5_gram187_left_eq : splitChild? row27031Orientation.signs box27031_5_gram187_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram187_left := by decide +kernel

private def box27031_5_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram187_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram187_right : Option (Grid 12) := box27031_5_gram187_rightRows.map Grid.ofRows
private theorem box27031_5_gram187_right_eq : splitChild? row27031Orientation.signs box27031_5_gram187_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram187_right := by decide +kernel

private def box27031_5_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram187_left.bind (run row27031Orientation.signs 7 0x209792a490a4a97442a090a7a497))).map Grid.toRows)
private def box27031_5_gram188_run0 : Option (Grid 12) := box27031_5_gram188_run0Rows.map Grid.ofRows
private theorem box27031_5_gram188_run0_eq : (box27031_5_gram187_left.bind (run row27031Orientation.signs 7 0x209792a490a4a97442a090a7a497)) = box27031_5_gram188_run0 := by decide +kernel

private theorem box27031_5_gram188_run : box27031_5_gram187_left.bind (run row27031Orientation.signs 7 0x209792a490a4a97442a090a7a497) = box27031_5_gram188_run0 :=
  box27031_5_gram188_run0_eq

def box27031_5_gram188 : Tree 12 := .close 7 0x209792a490a4a97442a090a7a497
private theorem box27031_5_gram188_checked : box27031_5_gram188.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram187_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram188_run (by decide +kernel)

private def box27031_5_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram187_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470))).map Grid.toRows)
private def box27031_5_gram189_run0 : Option (Grid 12) := box27031_5_gram189_run0Rows.map Grid.ofRows
private theorem box27031_5_gram189_run0_eq : (box27031_5_gram187_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470)) = box27031_5_gram189_run0 := by decide +kernel

private theorem box27031_5_gram189_run : box27031_5_gram187_right.bind (run row27031Orientation.signs 4 0xa294a97442a0a470) = box27031_5_gram189_run0 :=
  box27031_5_gram189_run0_eq

def box27031_5_gram189 : Tree 12 := .close 4 0xa294a97442a0a470
private theorem box27031_5_gram189_checked : box27031_5_gram189.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram187_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram189_run (by decide +kernel)

def box27031_5_gram187 : Tree 12 := .split 2 0xa470a270 4 7 (-182626880537307) box27031_5_gram188 box27031_5_gram189
private theorem box27031_5_gram187_checked : box27031_5_gram187.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram185_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram187_run box27031_5_gram187_left_eq box27031_5_gram187_right_eq box27031_5_gram188_checked box27031_5_gram189_checked

def box27031_5_gram185 : Tree 12 := .split 1 0xa430 0 7 (89116408366095) box27031_5_gram186 box27031_5_gram187
private theorem box27031_5_gram185_checked : box27031_5_gram185.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram184_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram185_run box27031_5_gram185_left_eq box27031_5_gram185_right_eq box27031_5_gram186_checked box27031_5_gram187_checked

private theorem box27031_5_gram190_run : box27031_5_gram184_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram184_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram184_right

private def box27031_5_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram184_right 0 0 0 7 (89116408366095) false).map Grid.toRows)
private def box27031_5_gram190_left : Option (Grid 12) := box27031_5_gram190_leftRows.map Grid.ofRows
private theorem box27031_5_gram190_left_eq : splitChild? row27031Orientation.signs box27031_5_gram184_right 0 0 0 7 (89116408366095) false = box27031_5_gram190_left := by decide +kernel

private def box27031_5_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram184_right 0 0 0 7 (89116408366095) true).map Grid.toRows)
private def box27031_5_gram190_right : Option (Grid 12) := box27031_5_gram190_rightRows.map Grid.ofRows
private theorem box27031_5_gram190_right_eq : splitChild? row27031Orientation.signs box27031_5_gram184_right 0 0 0 7 (89116408366095) true = box27031_5_gram190_right := by decide +kernel

private def box27031_5_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram190_left.bind (run row27031Orientation.signs 18 0xa094907292a1a940907292a1904191747140713073a0a340a1402140a97442a0a470a270))).map Grid.toRows)
private def box27031_5_gram191_run0 : Option (Grid 12) := box27031_5_gram191_run0Rows.map Grid.ofRows
private theorem box27031_5_gram191_run0_eq : (box27031_5_gram190_left.bind (run row27031Orientation.signs 18 0xa094907292a1a940907292a1904191747140713073a0a340a1402140a97442a0a470a270)) = box27031_5_gram191_run0 := by decide +kernel

private theorem box27031_5_gram191_run : box27031_5_gram190_left.bind (run row27031Orientation.signs 18 0xa094907292a1a940907292a1904191747140713073a0a340a1402140a97442a0a470a270) = box27031_5_gram191_run0 :=
  box27031_5_gram191_run0_eq

def box27031_5_gram191 : Tree 12 := .close 18 0xa094907292a1a940907292a1904191747140713073a0a340a1402140a97442a0a470a270
private theorem box27031_5_gram191_checked : box27031_5_gram191.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram190_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram191_run (by decide +kernel)

private def box27031_5_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram190_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_5_gram192_run0 : Option (Grid 12) := box27031_5_gram192_run0Rows.map Grid.ofRows
private theorem box27031_5_gram192_run0_eq : (box27031_5_gram190_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_5_gram192_run0 := by decide +kernel

private theorem box27031_5_gram192_run : box27031_5_gram190_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_5_gram192_run0 :=
  box27031_5_gram192_run0_eq

private def box27031_5_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram192_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram192_left : Option (Grid 12) := box27031_5_gram192_leftRows.map Grid.ofRows
private theorem box27031_5_gram192_left_eq : splitChild? row27031Orientation.signs box27031_5_gram192_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram192_left := by decide +kernel

private def box27031_5_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram192_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram192_right : Option (Grid 12) := box27031_5_gram192_rightRows.map Grid.ofRows
private theorem box27031_5_gram192_right_eq : splitChild? row27031Orientation.signs box27031_5_gram192_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram192_right := by decide +kernel

private def box27031_5_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram192_left.bind (run row27031Orientation.signs 7 0xa92092a790a4a9749072a497a470))).map Grid.toRows)
private def box27031_5_gram193_run0 : Option (Grid 12) := box27031_5_gram193_run0Rows.map Grid.ofRows
private theorem box27031_5_gram193_run0_eq : (box27031_5_gram192_left.bind (run row27031Orientation.signs 7 0xa92092a790a4a9749072a497a470)) = box27031_5_gram193_run0 := by decide +kernel

private theorem box27031_5_gram193_run : box27031_5_gram192_left.bind (run row27031Orientation.signs 7 0xa92092a790a4a9749072a497a470) = box27031_5_gram193_run0 :=
  box27031_5_gram193_run0_eq

def box27031_5_gram193 : Tree 12 := .close 7 0xa92092a790a4a9749072a497a470
private theorem box27031_5_gram193_checked : box27031_5_gram193.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram192_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram193_run (by decide +kernel)

private def box27031_5_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram192_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_5_gram194_run0 : Option (Grid 12) := box27031_5_gram194_run0Rows.map Grid.ofRows
private theorem box27031_5_gram194_run0_eq : (box27031_5_gram192_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_5_gram194_run0 := by decide +kernel

private theorem box27031_5_gram194_run : box27031_5_gram192_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_5_gram194_run0 :=
  box27031_5_gram194_run0_eq

def box27031_5_gram194 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_5_gram194_checked : box27031_5_gram194.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram192_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram194_run (by decide +kernel)

def box27031_5_gram192 : Tree 12 := .split 2 0x90a7a270 4 7 (-182626880537307) box27031_5_gram193 box27031_5_gram194
private theorem box27031_5_gram192_checked : box27031_5_gram192.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram190_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram192_run box27031_5_gram192_left_eq box27031_5_gram192_right_eq box27031_5_gram193_checked box27031_5_gram194_checked

def box27031_5_gram190 : Tree 12 := .split 0 0x0 0 7 (89116408366095) box27031_5_gram191 box27031_5_gram192
private theorem box27031_5_gram190_checked : box27031_5_gram190.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram184_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram190_run box27031_5_gram190_left_eq box27031_5_gram190_right_eq box27031_5_gram191_checked box27031_5_gram192_checked

def box27031_5_gram184 : Tree 12 := .split 2 0xa4977194 0 10 (-40100541703653) box27031_5_gram185 box27031_5_gram190
private theorem box27031_5_gram184_checked : box27031_5_gram184.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram183_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram184_run box27031_5_gram184_left_eq box27031_5_gram184_right_eq box27031_5_gram185_checked box27031_5_gram190_checked

private theorem box27031_5_gram195_run : box27031_5_gram183_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram183_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram183_right

private def box27031_5_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram183_right 0 0 0 10 (-40100541703653) false).map Grid.toRows)
private def box27031_5_gram195_left : Option (Grid 12) := box27031_5_gram195_leftRows.map Grid.ofRows
private theorem box27031_5_gram195_left_eq : splitChild? row27031Orientation.signs box27031_5_gram183_right 0 0 0 10 (-40100541703653) false = box27031_5_gram195_left := by decide +kernel

private def box27031_5_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram183_right 0 0 0 10 (-40100541703653) true).map Grid.toRows)
private def box27031_5_gram195_right : Option (Grid 12) := box27031_5_gram195_rightRows.map Grid.ofRows
private theorem box27031_5_gram195_right_eq : splitChild? row27031Orientation.signs box27031_5_gram183_right 0 0 0 10 (-40100541703653) true = box27031_5_gram195_right := by decide +kernel

private def box27031_5_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram195_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270))).map Grid.toRows)
private def box27031_5_gram196_run0 : Option (Grid 12) := box27031_5_gram196_run0Rows.map Grid.ofRows
private theorem box27031_5_gram196_run0_eq : (box27031_5_gram195_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270)) = box27031_5_gram196_run0 := by decide +kernel

private theorem box27031_5_gram196_run : box27031_5_gram195_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270) = box27031_5_gram196_run0 :=
  box27031_5_gram196_run0_eq

def box27031_5_gram196 : Tree 12 := .close 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270
private theorem box27031_5_gram196_checked : box27031_5_gram196.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram195_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram196_run (by decide +kernel)

private def box27031_5_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram195_right.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270))).map Grid.toRows)
private def box27031_5_gram197_run0 : Option (Grid 12) := box27031_5_gram197_run0Rows.map Grid.ofRows
private theorem box27031_5_gram197_run0_eq : (box27031_5_gram195_right.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270)) = box27031_5_gram197_run0 := by decide +kernel

private theorem box27031_5_gram197_run : box27031_5_gram195_right.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270) = box27031_5_gram197_run0 :=
  box27031_5_gram197_run0_eq

def box27031_5_gram197 : Tree 12 := .close 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270
private theorem box27031_5_gram197_checked : box27031_5_gram197.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram195_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram197_run (by decide +kernel)

def box27031_5_gram195 : Tree 12 := .split 0 0x0 0 10 (-40100541703653) box27031_5_gram196 box27031_5_gram197
private theorem box27031_5_gram195_checked : box27031_5_gram195.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram183_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram195_run box27031_5_gram195_left_eq box27031_5_gram195_right_eq box27031_5_gram196_checked box27031_5_gram197_checked

def box27031_5_gram183 : Tree 12 := .split 0 0x0 4 7 (-159249262494504) box27031_5_gram184 box27031_5_gram195
private theorem box27031_5_gram183_checked : box27031_5_gram183.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram179_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram183_run box27031_5_gram183_left_eq box27031_5_gram183_right_eq box27031_5_gram184_checked box27031_5_gram195_checked

def box27031_5_gram179 : Tree 12 := .split 1 0xa430 0 7 (65738790323292) box27031_5_gram180 box27031_5_gram183
private theorem box27031_5_gram179_checked : box27031_5_gram179.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram129_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram179_run box27031_5_gram179_left_eq box27031_5_gram179_right_eq box27031_5_gram180_checked box27031_5_gram183_checked

def box27031_5_gram129 : Tree 12 := .split 1 0xa497 0 10 (-63801106971718) box27031_5_gram130 box27031_5_gram179
private theorem box27031_5_gram129_checked : box27031_5_gram129.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram128_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram129_run box27031_5_gram129_left_eq box27031_5_gram129_right_eq box27031_5_gram130_checked box27031_5_gram179_checked

private theorem box27031_5_gram198_run : box27031_5_gram128_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram128_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram128_right

private def box27031_5_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram128_right 0 0 0 10 (-63801106971718) false).map Grid.toRows)
private def box27031_5_gram198_left : Option (Grid 12) := box27031_5_gram198_leftRows.map Grid.ofRows
private theorem box27031_5_gram198_left_eq : splitChild? row27031Orientation.signs box27031_5_gram128_right 0 0 0 10 (-63801106971718) false = box27031_5_gram198_left := by decide +kernel

private def box27031_5_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram128_right 0 0 0 10 (-63801106971718) true).map Grid.toRows)
private def box27031_5_gram198_right : Option (Grid 12) := box27031_5_gram198_rightRows.map Grid.ofRows
private theorem box27031_5_gram198_right_eq : splitChild? row27031Orientation.signs box27031_5_gram128_right 0 0 0 10 (-63801106971718) true = box27031_5_gram198_right := by decide +kernel

private def box27031_5_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram198_left.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_5_gram199_run0 : Option (Grid 12) := box27031_5_gram199_run0Rows.map Grid.ofRows
private theorem box27031_5_gram199_run0_eq : (box27031_5_gram198_left.bind (run row27031Orientation.signs 1 0xa410)) = box27031_5_gram199_run0 := by decide +kernel

private theorem box27031_5_gram199_run : box27031_5_gram198_left.bind (run row27031Orientation.signs 1 0xa410) = box27031_5_gram199_run0 :=
  box27031_5_gram199_run0_eq

private def box27031_5_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram199_run0 0 0 0 7 (65738790323292) false).map Grid.toRows)
private def box27031_5_gram199_left : Option (Grid 12) := box27031_5_gram199_leftRows.map Grid.ofRows
private theorem box27031_5_gram199_left_eq : splitChild? row27031Orientation.signs box27031_5_gram199_run0 0 0 0 7 (65738790323292) false = box27031_5_gram199_left := by decide +kernel

private def box27031_5_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram199_run0 0 0 0 7 (65738790323292) true).map Grid.toRows)
private def box27031_5_gram199_right : Option (Grid 12) := box27031_5_gram199_rightRows.map Grid.ofRows
private theorem box27031_5_gram199_right_eq : splitChild? row27031Orientation.signs box27031_5_gram199_run0 0 0 0 7 (65738790323292) true = box27031_5_gram199_right := by decide +kernel

private def box27031_5_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram199_left.bind (run row27031Orientation.signs 14 0xa074a04174a0a470a430a3707340734171407130734173a071407120))).map Grid.toRows)
private def box27031_5_gram200_run0 : Option (Grid 12) := box27031_5_gram200_run0Rows.map Grid.ofRows
private theorem box27031_5_gram200_run0_eq : (box27031_5_gram199_left.bind (run row27031Orientation.signs 14 0xa074a04174a0a470a430a3707340734171407130734173a071407120)) = box27031_5_gram200_run0 := by decide +kernel

private theorem box27031_5_gram200_run : box27031_5_gram199_left.bind (run row27031Orientation.signs 14 0xa074a04174a0a470a430a3707340734171407130734173a071407120) = box27031_5_gram200_run0 :=
  box27031_5_gram200_run0_eq

def box27031_5_gram200 : Tree 12 := .close 14 0xa074a04174a0a470a430a3707340734171407130734173a071407120
private theorem box27031_5_gram200_checked : box27031_5_gram200.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram199_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram200_run (by decide +kernel)

private def box27031_5_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram199_right.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_5_gram201_run0 : Option (Grid 12) := box27031_5_gram201_run0Rows.map Grid.ofRows
private theorem box27031_5_gram201_run0_eq : (box27031_5_gram199_right.bind (run row27031Orientation.signs 1 0x7120)) = box27031_5_gram201_run0 := by decide +kernel

private theorem box27031_5_gram201_run : box27031_5_gram199_right.bind (run row27031Orientation.signs 1 0x7120) = box27031_5_gram201_run0 :=
  box27031_5_gram201_run0_eq

private def box27031_5_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram201_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27031_5_gram201_left : Option (Grid 12) := box27031_5_gram201_leftRows.map Grid.ofRows
private theorem box27031_5_gram201_left_eq : splitChild? row27031Orientation.signs box27031_5_gram201_run0 0 0 4 7 (-65738790323292) false = box27031_5_gram201_left := by decide +kernel

private def box27031_5_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram201_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27031_5_gram201_right : Option (Grid 12) := box27031_5_gram201_rightRows.map Grid.ofRows
private theorem box27031_5_gram201_right_eq : splitChild? row27031Orientation.signs box27031_5_gram201_run0 0 0 4 7 (-65738790323292) true = box27031_5_gram201_right := by decide +kernel

private def box27031_5_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram201_left.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_5_gram202_run0 : Option (Grid 12) := box27031_5_gram202_run0Rows.map Grid.ofRows
private theorem box27031_5_gram202_run0_eq : (box27031_5_gram201_left.bind (run row27031Orientation.signs 1 0x7140)) = box27031_5_gram202_run0 := by decide +kernel

private theorem box27031_5_gram202_run : box27031_5_gram201_left.bind (run row27031Orientation.signs 1 0x7140) = box27031_5_gram202_run0 :=
  box27031_5_gram202_run0_eq

private def box27031_5_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram202_run0 0 0 0 10 (-87501672239784) false).map Grid.toRows)
private def box27031_5_gram202_left : Option (Grid 12) := box27031_5_gram202_leftRows.map Grid.ofRows
private theorem box27031_5_gram202_left_eq : splitChild? row27031Orientation.signs box27031_5_gram202_run0 0 0 0 10 (-87501672239784) false = box27031_5_gram202_left := by decide +kernel

private def box27031_5_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram202_run0 0 0 0 10 (-87501672239784) true).map Grid.toRows)
private def box27031_5_gram202_right : Option (Grid 12) := box27031_5_gram202_rightRows.map Grid.ofRows
private theorem box27031_5_gram202_right_eq : splitChild? row27031Orientation.signs box27031_5_gram202_run0 0 0 0 10 (-87501672239784) true = box27031_5_gram202_right := by decide +kernel

private def box27031_5_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram202_left.bind (run row27031Orientation.signs 8 0x73417120213073a032a0a270a430a410))).map Grid.toRows)
private def box27031_5_gram203_run0 : Option (Grid 12) := box27031_5_gram203_run0Rows.map Grid.ofRows
private theorem box27031_5_gram203_run0_eq : (box27031_5_gram202_left.bind (run row27031Orientation.signs 8 0x73417120213073a032a0a270a430a410)) = box27031_5_gram203_run0 := by decide +kernel

private theorem box27031_5_gram203_run : box27031_5_gram202_left.bind (run row27031Orientation.signs 8 0x73417120213073a032a0a270a430a410) = box27031_5_gram203_run0 :=
  box27031_5_gram203_run0_eq

private def box27031_5_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram203_run0 0 0 0 7 (89116408366095) false).map Grid.toRows)
private def box27031_5_gram203_left : Option (Grid 12) := box27031_5_gram203_leftRows.map Grid.ofRows
private theorem box27031_5_gram203_left_eq : splitChild? row27031Orientation.signs box27031_5_gram203_run0 0 0 0 7 (89116408366095) false = box27031_5_gram203_left := by decide +kernel

private def box27031_5_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram203_run0 0 0 0 7 (89116408366095) true).map Grid.toRows)
private def box27031_5_gram203_right : Option (Grid 12) := box27031_5_gram203_rightRows.map Grid.ofRows
private theorem box27031_5_gram203_right_eq : splitChild? row27031Orientation.signs box27031_5_gram203_run0 0 0 0 7 (89116408366095) true = box27031_5_gram203_right := by decide +kernel

private def box27031_5_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram203_left.bind (run row27031Orientation.signs 7 0x874187a084a074a0a47071407130))).map Grid.toRows)
private def box27031_5_gram204_run0 : Option (Grid 12) := box27031_5_gram204_run0Rows.map Grid.ofRows
private theorem box27031_5_gram204_run0_eq : (box27031_5_gram203_left.bind (run row27031Orientation.signs 7 0x874187a084a074a0a47071407130)) = box27031_5_gram204_run0 := by decide +kernel

private theorem box27031_5_gram204_run : box27031_5_gram203_left.bind (run row27031Orientation.signs 7 0x874187a084a074a0a47071407130) = box27031_5_gram204_run0 :=
  box27031_5_gram204_run0_eq

def box27031_5_gram204 : Tree 12 := .close 7 0x874187a084a074a0a47071407130
private theorem box27031_5_gram204_checked : box27031_5_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram203_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram204_run (by decide +kernel)

private def box27031_5_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram203_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_5_gram205_run0 : Option (Grid 12) := box27031_5_gram205_run0Rows.map Grid.ofRows
private theorem box27031_5_gram205_run0_eq : (box27031_5_gram203_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_5_gram205_run0 := by decide +kernel

private theorem box27031_5_gram205_run : box27031_5_gram203_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_5_gram205_run0 :=
  box27031_5_gram205_run0_eq

def box27031_5_gram205 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_5_gram205_checked : box27031_5_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram203_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram205_run (by decide +kernel)

def box27031_5_gram203 : Tree 12 := .split 8 0x73417120213073a032a0a270a430a410 0 7 (89116408366095) box27031_5_gram204 box27031_5_gram205
private theorem box27031_5_gram203_checked : box27031_5_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram202_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram203_run box27031_5_gram203_left_eq box27031_5_gram203_right_eq box27031_5_gram204_checked box27031_5_gram205_checked

private def box27031_5_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram202_right.bind (run row27031Orientation.signs 9 0x73417120213073a032a0a270a130a410a310))).map Grid.toRows)
private def box27031_5_gram206_run0 : Option (Grid 12) := box27031_5_gram206_run0Rows.map Grid.ofRows
private theorem box27031_5_gram206_run0_eq : (box27031_5_gram202_right.bind (run row27031Orientation.signs 9 0x73417120213073a032a0a270a130a410a310)) = box27031_5_gram206_run0 := by decide +kernel

private theorem box27031_5_gram206_run : box27031_5_gram202_right.bind (run row27031Orientation.signs 9 0x73417120213073a032a0a270a130a410a310) = box27031_5_gram206_run0 :=
  box27031_5_gram206_run0_eq

private def box27031_5_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram206_run0 0 0 0 7 (89116408366095) false).map Grid.toRows)
private def box27031_5_gram206_left : Option (Grid 12) := box27031_5_gram206_leftRows.map Grid.ofRows
private theorem box27031_5_gram206_left_eq : splitChild? row27031Orientation.signs box27031_5_gram206_run0 0 0 0 7 (89116408366095) false = box27031_5_gram206_left := by decide +kernel

private def box27031_5_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram206_run0 0 0 0 7 (89116408366095) true).map Grid.toRows)
private def box27031_5_gram206_right : Option (Grid 12) := box27031_5_gram206_rightRows.map Grid.ofRows
private theorem box27031_5_gram206_right_eq : splitChild? row27031Orientation.signs box27031_5_gram206_run0 0 0 0 7 (89116408366095) true = box27031_5_gram206_right := by decide +kernel

private def box27031_5_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram206_left.bind (run row27031Orientation.signs 7 0x74a0a470a410a074a47171407130))).map Grid.toRows)
private def box27031_5_gram207_run0 : Option (Grid 12) := box27031_5_gram207_run0Rows.map Grid.ofRows
private theorem box27031_5_gram207_run0_eq : (box27031_5_gram206_left.bind (run row27031Orientation.signs 7 0x74a0a470a410a074a47171407130)) = box27031_5_gram207_run0 := by decide +kernel

private theorem box27031_5_gram207_run : box27031_5_gram206_left.bind (run row27031Orientation.signs 7 0x74a0a470a410a074a47171407130) = box27031_5_gram207_run0 :=
  box27031_5_gram207_run0_eq

def box27031_5_gram207 : Tree 12 := .close 7 0x74a0a470a410a074a47171407130
private theorem box27031_5_gram207_checked : box27031_5_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram206_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram207_run (by decide +kernel)

private def box27031_5_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram206_right.bind (run row27031Orientation.signs 12 0xa084a041804184a0a4708073a471734187a0714071307320))).map Grid.toRows)
private def box27031_5_gram208_run0 : Option (Grid 12) := box27031_5_gram208_run0Rows.map Grid.ofRows
private theorem box27031_5_gram208_run0_eq : (box27031_5_gram206_right.bind (run row27031Orientation.signs 12 0xa084a041804184a0a4708073a471734187a0714071307320)) = box27031_5_gram208_run0 := by decide +kernel

private theorem box27031_5_gram208_run : box27031_5_gram206_right.bind (run row27031Orientation.signs 12 0xa084a041804184a0a4708073a471734187a0714071307320) = box27031_5_gram208_run0 :=
  box27031_5_gram208_run0_eq

def box27031_5_gram208 : Tree 12 := .close 12 0xa084a041804184a0a4708073a471734187a0714071307320
private theorem box27031_5_gram208_checked : box27031_5_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram206_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram208_run (by decide +kernel)

def box27031_5_gram206 : Tree 12 := .split 9 0x73417120213073a032a0a270a130a410a310 0 7 (89116408366095) box27031_5_gram207 box27031_5_gram208
private theorem box27031_5_gram206_checked : box27031_5_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram202_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram206_run box27031_5_gram206_left_eq box27031_5_gram206_right_eq box27031_5_gram207_checked box27031_5_gram208_checked

def box27031_5_gram202 : Tree 12 := .split 1 0x7140 0 10 (-87501672239784) box27031_5_gram203 box27031_5_gram206
private theorem box27031_5_gram202_checked : box27031_5_gram202.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram201_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram202_run box27031_5_gram202_left_eq box27031_5_gram202_right_eq box27031_5_gram203_checked box27031_5_gram206_checked

private def box27031_5_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram201_right.bind (run row27031Orientation.signs 6 0xa370a34073407341a4707140))).map Grid.toRows)
private def box27031_5_gram209_run0 : Option (Grid 12) := box27031_5_gram209_run0Rows.map Grid.ofRows
private theorem box27031_5_gram209_run0_eq : (box27031_5_gram201_right.bind (run row27031Orientation.signs 6 0xa370a34073407341a4707140)) = box27031_5_gram209_run0 := by decide +kernel

private theorem box27031_5_gram209_run : box27031_5_gram201_right.bind (run row27031Orientation.signs 6 0xa370a34073407341a4707140) = box27031_5_gram209_run0 :=
  box27031_5_gram209_run0_eq

def box27031_5_gram209 : Tree 12 := .close 6 0xa370a34073407341a4707140
private theorem box27031_5_gram209_checked : box27031_5_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram201_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram209_run (by decide +kernel)

def box27031_5_gram201 : Tree 12 := .split 1 0x7120 4 7 (-65738790323292) box27031_5_gram202 box27031_5_gram209
private theorem box27031_5_gram201_checked : box27031_5_gram201.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram199_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram201_run box27031_5_gram201_left_eq box27031_5_gram201_right_eq box27031_5_gram202_checked box27031_5_gram209_checked

def box27031_5_gram199 : Tree 12 := .split 1 0xa410 0 7 (65738790323292) box27031_5_gram200 box27031_5_gram201
private theorem box27031_5_gram199_checked : box27031_5_gram199.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram198_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram199_run box27031_5_gram199_left_eq box27031_5_gram199_right_eq box27031_5_gram200_checked box27031_5_gram201_checked

private def box27031_5_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram198_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_5_gram210_run0 : Option (Grid 12) := box27031_5_gram210_run0Rows.map Grid.ofRows
private theorem box27031_5_gram210_run0_eq : (box27031_5_gram198_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_5_gram210_run0 := by decide +kernel

private theorem box27031_5_gram210_run : box27031_5_gram198_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_5_gram210_run0 :=
  box27031_5_gram210_run0_eq

private def box27031_5_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram210_run0 0 0 0 7 (65738790323292) false).map Grid.toRows)
private def box27031_5_gram210_left : Option (Grid 12) := box27031_5_gram210_leftRows.map Grid.ofRows
private theorem box27031_5_gram210_left_eq : splitChild? row27031Orientation.signs box27031_5_gram210_run0 0 0 0 7 (65738790323292) false = box27031_5_gram210_left := by decide +kernel

private def box27031_5_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram210_run0 0 0 0 7 (65738790323292) true).map Grid.toRows)
private def box27031_5_gram210_right : Option (Grid 12) := box27031_5_gram210_rightRows.map Grid.ofRows
private theorem box27031_5_gram210_right_eq : splitChild? row27031Orientation.signs box27031_5_gram210_run0 0 0 0 7 (65738790323292) true = box27031_5_gram210_right := by decide +kernel

private def box27031_5_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram210_left.bind (run row27031Orientation.signs 15 0xa084804384a0a470a43080a3a37073407341714071307341734071407120))).map Grid.toRows)
private def box27031_5_gram211_run0 : Option (Grid 12) := box27031_5_gram211_run0Rows.map Grid.ofRows
private theorem box27031_5_gram211_run0_eq : (box27031_5_gram210_left.bind (run row27031Orientation.signs 15 0xa084804384a0a470a43080a3a37073407341714071307341734071407120)) = box27031_5_gram211_run0 := by decide +kernel

private theorem box27031_5_gram211_run : box27031_5_gram210_left.bind (run row27031Orientation.signs 15 0xa084804384a0a470a43080a3a37073407341714071307341734071407120) = box27031_5_gram211_run0 :=
  box27031_5_gram211_run0_eq

def box27031_5_gram211 : Tree 12 := .close 15 0xa084804384a0a470a43080a3a37073407341714071307341734071407120
private theorem box27031_5_gram211_checked : box27031_5_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram210_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram211_run (by decide +kernel)

private def box27031_5_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram210_right.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_5_gram212_run0 : Option (Grid 12) := box27031_5_gram212_run0Rows.map Grid.ofRows
private theorem box27031_5_gram212_run0_eq : (box27031_5_gram210_right.bind (run row27031Orientation.signs 1 0x7120)) = box27031_5_gram212_run0 := by decide +kernel

private theorem box27031_5_gram212_run : box27031_5_gram210_right.bind (run row27031Orientation.signs 1 0x7120) = box27031_5_gram212_run0 :=
  box27031_5_gram212_run0_eq

private def box27031_5_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram212_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27031_5_gram212_left : Option (Grid 12) := box27031_5_gram212_leftRows.map Grid.ofRows
private theorem box27031_5_gram212_left_eq : splitChild? row27031Orientation.signs box27031_5_gram212_run0 0 0 4 7 (-65738790323292) false = box27031_5_gram212_left := by decide +kernel

private def box27031_5_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram212_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27031_5_gram212_right : Option (Grid 12) := box27031_5_gram212_rightRows.map Grid.ofRows
private theorem box27031_5_gram212_right_eq : splitChild? row27031Orientation.signs box27031_5_gram212_run0 0 0 4 7 (-65738790323292) true = box27031_5_gram212_right := by decide +kernel

private def box27031_5_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram212_left.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_5_gram213_run0 : Option (Grid 12) := box27031_5_gram213_run0Rows.map Grid.ofRows
private theorem box27031_5_gram213_run0_eq : (box27031_5_gram212_left.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_5_gram213_run0 := by decide +kernel

private theorem box27031_5_gram213_run : box27031_5_gram212_left.bind (run row27031Orientation.signs 2 0x91747140) = box27031_5_gram213_run0 :=
  box27031_5_gram213_run0_eq

private def box27031_5_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram213_run0 0 0 0 10 (-40100541703653) false).map Grid.toRows)
private def box27031_5_gram213_left : Option (Grid 12) := box27031_5_gram213_leftRows.map Grid.ofRows
private theorem box27031_5_gram213_left_eq : splitChild? row27031Orientation.signs box27031_5_gram213_run0 0 0 0 10 (-40100541703653) false = box27031_5_gram213_left := by decide +kernel

private def box27031_5_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram213_run0 0 0 0 10 (-40100541703653) true).map Grid.toRows)
private def box27031_5_gram213_right : Option (Grid 12) := box27031_5_gram213_rightRows.map Grid.ofRows
private theorem box27031_5_gram213_right_eq : splitChild? row27031Orientation.signs box27031_5_gram213_run0 0 0 0 10 (-40100541703653) true = box27031_5_gram213_right := by decide +kernel

private def box27031_5_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram213_left.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430))).map Grid.toRows)
private def box27031_5_gram214_run0 : Option (Grid 12) := box27031_5_gram214_run0Rows.map Grid.ofRows
private theorem box27031_5_gram214_run0_eq : (box27031_5_gram213_left.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430)) = box27031_5_gram214_run0 := by decide +kernel

private theorem box27031_5_gram214_run : box27031_5_gram213_left.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430) = box27031_5_gram214_run0 :=
  box27031_5_gram214_run0_eq

def box27031_5_gram214 : Tree 12 := .close 10 0x7420429792a121a0a140a97442a0a470a270a430
private theorem box27031_5_gram214_checked : box27031_5_gram214.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram213_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram214_run (by decide +kernel)

private def box27031_5_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram213_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430))).map Grid.toRows)
private def box27031_5_gram215_run0 : Option (Grid 12) := box27031_5_gram215_run0Rows.map Grid.ofRows
private theorem box27031_5_gram215_run0_eq : (box27031_5_gram213_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430)) = box27031_5_gram215_run0 := by decide +kernel

private theorem box27031_5_gram215_run : box27031_5_gram213_right.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430) = box27031_5_gram215_run0 :=
  box27031_5_gram215_run0_eq

def box27031_5_gram215 : Tree 12 := .close 10 0x7420429792a121a0a140a97442a0a470a270a430
private theorem box27031_5_gram215_checked : box27031_5_gram215.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram213_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram215_run (by decide +kernel)

def box27031_5_gram213 : Tree 12 := .split 2 0x91747140 0 10 (-40100541703653) box27031_5_gram214 box27031_5_gram215
private theorem box27031_5_gram213_checked : box27031_5_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram212_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram213_run box27031_5_gram213_left_eq box27031_5_gram213_right_eq box27031_5_gram214_checked box27031_5_gram215_checked

private def box27031_5_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram212_right.bind (run row27031Orientation.signs 10 0xa084804384a0a470a43080a3a370734073417140))).map Grid.toRows)
private def box27031_5_gram216_run0 : Option (Grid 12) := box27031_5_gram216_run0Rows.map Grid.ofRows
private theorem box27031_5_gram216_run0_eq : (box27031_5_gram212_right.bind (run row27031Orientation.signs 10 0xa084804384a0a470a43080a3a370734073417140)) = box27031_5_gram216_run0 := by decide +kernel

private theorem box27031_5_gram216_run : box27031_5_gram212_right.bind (run row27031Orientation.signs 10 0xa084804384a0a470a43080a3a370734073417140) = box27031_5_gram216_run0 :=
  box27031_5_gram216_run0_eq

def box27031_5_gram216 : Tree 12 := .close 10 0xa084804384a0a470a43080a3a370734073417140
private theorem box27031_5_gram216_checked : box27031_5_gram216.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram212_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram216_run (by decide +kernel)

def box27031_5_gram212 : Tree 12 := .split 1 0x7120 4 7 (-65738790323292) box27031_5_gram213 box27031_5_gram216
private theorem box27031_5_gram212_checked : box27031_5_gram212.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram210_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram212_run box27031_5_gram212_left_eq box27031_5_gram212_right_eq box27031_5_gram213_checked box27031_5_gram216_checked

def box27031_5_gram210 : Tree 12 := .split 1 0xa410 0 7 (65738790323292) box27031_5_gram211 box27031_5_gram212
private theorem box27031_5_gram210_checked : box27031_5_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram198_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram210_run box27031_5_gram210_left_eq box27031_5_gram210_right_eq box27031_5_gram211_checked box27031_5_gram212_checked

def box27031_5_gram198 : Tree 12 := .split 0 0x0 0 10 (-63801106971718) box27031_5_gram199 box27031_5_gram210
private theorem box27031_5_gram198_checked : box27031_5_gram198.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram128_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram198_run box27031_5_gram198_left_eq box27031_5_gram198_right_eq box27031_5_gram199_checked box27031_5_gram210_checked

def box27031_5_gram128 : Tree 12 := .split 0 0x0 4 7 (-112494026408898) box27031_5_gram129 box27031_5_gram198
theorem box27031_5_gram128_checked : box27031_5_gram128.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram127_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram128_run box27031_5_gram128_left_eq box27031_5_gram128_right_eq box27031_5_gram129_checked box27031_5_gram198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
