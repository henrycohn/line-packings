module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

/-! # Gram checks for row 27031 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram129_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_6_gram130_run0 : Option (Grid 12) := box27031_6_gram130_run0Rows.map Grid.ofRows
private theorem box27031_6_gram130_run0_eq : (box27031_6_gram129_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_6_gram130_run0 := by decide +kernel

private theorem box27031_6_gram130_run : box27031_6_gram129_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_6_gram130_run0 :=
  box27031_6_gram130_run0_eq

private def box27031_6_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram130_run0 0 0 4 7 (-113219021286511) false).map Grid.toRows)
private def box27031_6_gram130_left : Option (Grid 12) := box27031_6_gram130_leftRows.map Grid.ofRows
private theorem box27031_6_gram130_left_eq : splitChild? row27031Orientation.signs box27031_6_gram130_run0 0 0 4 7 (-113219021286511) false = box27031_6_gram130_left := by decide +kernel

private def box27031_6_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram130_run0 0 0 4 7 (-113219021286511) true).map Grid.toRows)
private def box27031_6_gram130_right : Option (Grid 12) := box27031_6_gram130_rightRows.map Grid.ofRows
private theorem box27031_6_gram130_right_eq : splitChild? row27031Orientation.signs box27031_6_gram130_run0 0 0 4 7 (-113219021286511) true = box27031_6_gram130_right := by decide +kernel

private def box27031_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram130_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_6_gram131_run0 : Option (Grid 12) := box27031_6_gram131_run0Rows.map Grid.ofRows
private theorem box27031_6_gram131_run0_eq : (box27031_6_gram130_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_6_gram131_run0 := by decide +kernel

private theorem box27031_6_gram131_run : box27031_6_gram130_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_6_gram131_run0 :=
  box27031_6_gram131_run0_eq

private def box27031_6_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram131_run0 0 0 0 10 (-64470224410969) false).map Grid.toRows)
private def box27031_6_gram131_left : Option (Grid 12) := box27031_6_gram131_leftRows.map Grid.ofRows
private theorem box27031_6_gram131_left_eq : splitChild? row27031Orientation.signs box27031_6_gram131_run0 0 0 0 10 (-64470224410969) false = box27031_6_gram131_left := by decide +kernel

private def box27031_6_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram131_run0 0 0 0 10 (-64470224410969) true).map Grid.toRows)
private def box27031_6_gram131_right : Option (Grid 12) := box27031_6_gram131_rightRows.map Grid.ofRows
private theorem box27031_6_gram131_right_eq : splitChild? row27031Orientation.signs box27031_6_gram131_run0 0 0 0 10 (-64470224410969) true = box27031_6_gram131_right := by decide +kernel

private theorem box27031_6_gram132_run : box27031_6_gram131_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram131_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram131_left

private def box27031_6_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram131_left 0 0 0 7 (66641564686244) false).map Grid.toRows)
private def box27031_6_gram132_left : Option (Grid 12) := box27031_6_gram132_leftRows.map Grid.ofRows
private theorem box27031_6_gram132_left_eq : splitChild? row27031Orientation.signs box27031_6_gram131_left 0 0 0 7 (66641564686244) false = box27031_6_gram132_left := by decide +kernel

private def box27031_6_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram131_left 0 0 0 7 (66641564686244) true).map Grid.toRows)
private def box27031_6_gram132_right : Option (Grid 12) := box27031_6_gram132_rightRows.map Grid.ofRows
private theorem box27031_6_gram132_right_eq : splitChild? row27031Orientation.signs box27031_6_gram131_left 0 0 0 7 (66641564686244) true = box27031_6_gram132_right := by decide +kernel

private theorem box27031_6_gram133_run : box27031_6_gram132_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram132_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram132_left

private def box27031_6_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram132_left 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram133_left : Option (Grid 12) := box27031_6_gram133_leftRows.map Grid.ofRows
private theorem box27031_6_gram133_left_eq : splitChild? row27031Orientation.signs box27031_6_gram132_left 0 0 4 7 (-159796477886777) false = box27031_6_gram133_left := by decide +kernel

private def box27031_6_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram132_left 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram133_right : Option (Grid 12) := box27031_6_gram133_rightRows.map Grid.ofRows
private theorem box27031_6_gram133_right_eq : splitChild? row27031Orientation.signs box27031_6_gram132_left 0 0 4 7 (-159796477886777) true = box27031_6_gram133_right := by decide +kernel

private def box27031_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram133_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_6_gram134_run0 : Option (Grid 12) := box27031_6_gram134_run0Rows.map Grid.ofRows
private theorem box27031_6_gram134_run0_eq : (box27031_6_gram133_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_6_gram134_run0 := by decide +kernel

private theorem box27031_6_gram134_run : box27031_6_gram133_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_6_gram134_run0 :=
  box27031_6_gram134_run0_eq

private def box27031_6_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram134_run0 0 0 0 10 (-88120842756982) false).map Grid.toRows)
private def box27031_6_gram134_left : Option (Grid 12) := box27031_6_gram134_leftRows.map Grid.ofRows
private theorem box27031_6_gram134_left_eq : splitChild? row27031Orientation.signs box27031_6_gram134_run0 0 0 0 10 (-88120842756982) false = box27031_6_gram134_left := by decide +kernel

private def box27031_6_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram134_run0 0 0 0 10 (-88120842756982) true).map Grid.toRows)
private def box27031_6_gram134_right : Option (Grid 12) := box27031_6_gram134_rightRows.map Grid.ofRows
private theorem box27031_6_gram134_right_eq : splitChild? row27031Orientation.signs box27031_6_gram134_run0 0 0 0 10 (-88120842756982) true = box27031_6_gram134_right := by decide +kernel

private def box27031_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram134_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_6_gram135_run0 : Option (Grid 12) := box27031_6_gram135_run0Rows.map Grid.ofRows
private theorem box27031_6_gram135_run0_eq : (box27031_6_gram134_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_6_gram135_run0 := by decide +kernel

private theorem box27031_6_gram135_run : box27031_6_gram134_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_6_gram135_run0 :=
  box27031_6_gram135_run0_eq

private def box27031_6_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram135_run0 0 0 0 7 (43352836386111) false).map Grid.toRows)
private def box27031_6_gram135_left : Option (Grid 12) := box27031_6_gram135_leftRows.map Grid.ofRows
private theorem box27031_6_gram135_left_eq : splitChild? row27031Orientation.signs box27031_6_gram135_run0 0 0 0 7 (43352836386111) false = box27031_6_gram135_left := by decide +kernel

private def box27031_6_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram135_run0 0 0 0 7 (43352836386111) true).map Grid.toRows)
private def box27031_6_gram135_right : Option (Grid 12) := box27031_6_gram135_rightRows.map Grid.ofRows
private theorem box27031_6_gram135_right_eq : splitChild? row27031Orientation.signs box27031_6_gram135_run0 0 0 0 7 (43352836386111) true = box27031_6_gram135_right := by decide +kernel

private theorem box27031_6_gram136_run : box27031_6_gram135_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram135_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram135_left

private def box27031_6_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram135_left 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram136_left : Option (Grid 12) := box27031_6_gram136_leftRows.map Grid.ofRows
private theorem box27031_6_gram136_left_eq : splitChild? row27031Orientation.signs box27031_6_gram135_left 0 0 4 7 (-183085206186910) false = box27031_6_gram136_left := by decide +kernel

private def box27031_6_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram135_left 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram136_right : Option (Grid 12) := box27031_6_gram136_rightRows.map Grid.ofRows
private theorem box27031_6_gram136_right_eq : splitChild? row27031Orientation.signs box27031_6_gram135_left 0 0 4 7 (-183085206186910) true = box27031_6_gram136_right := by decide +kernel

private def box27031_6_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram136_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_6_gram137_run0 : Option (Grid 12) := box27031_6_gram137_run0Rows.map Grid.ofRows
private theorem box27031_6_gram137_run0_eq : (box27031_6_gram136_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_6_gram137_run0 := by decide +kernel

private theorem box27031_6_gram137_run : box27031_6_gram136_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_6_gram137_run0 :=
  box27031_6_gram137_run0_eq

def box27031_6_gram137 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_6_gram137_checked : box27031_6_gram137.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram136_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram137_run (by decide +kernel)

private def box27031_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram136_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_6_gram138_run0 : Option (Grid 12) := box27031_6_gram138_run0Rows.map Grid.ofRows
private theorem box27031_6_gram138_run0_eq : (box27031_6_gram136_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_6_gram138_run0 := by decide +kernel

private theorem box27031_6_gram138_run : box27031_6_gram136_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_6_gram138_run0 :=
  box27031_6_gram138_run0_eq

def box27031_6_gram138 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_6_gram138_checked : box27031_6_gram138.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram136_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram138_run (by decide +kernel)

def box27031_6_gram136 : Tree 12 := .split 0 0x0 4 7 (-183085206186910) box27031_6_gram137 box27031_6_gram138
private theorem box27031_6_gram136_checked : box27031_6_gram136.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram135_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram136_run box27031_6_gram136_left_eq box27031_6_gram136_right_eq box27031_6_gram137_checked box27031_6_gram138_checked

private theorem box27031_6_gram139_run : box27031_6_gram135_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram135_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram135_right

private def box27031_6_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram135_right 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram139_left : Option (Grid 12) := box27031_6_gram139_leftRows.map Grid.ofRows
private theorem box27031_6_gram139_left_eq : splitChild? row27031Orientation.signs box27031_6_gram135_right 0 0 4 7 (-183085206186910) false = box27031_6_gram139_left := by decide +kernel

private def box27031_6_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram135_right 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram139_right : Option (Grid 12) := box27031_6_gram139_rightRows.map Grid.ofRows
private theorem box27031_6_gram139_right_eq : splitChild? row27031Orientation.signs box27031_6_gram135_right 0 0 4 7 (-183085206186910) true = box27031_6_gram139_right := by decide +kernel

private def box27031_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram139_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_6_gram140_run0 : Option (Grid 12) := box27031_6_gram140_run0Rows.map Grid.ofRows
private theorem box27031_6_gram140_run0_eq : (box27031_6_gram139_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_6_gram140_run0 := by decide +kernel

private theorem box27031_6_gram140_run : box27031_6_gram139_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_6_gram140_run0 :=
  box27031_6_gram140_run0_eq

def box27031_6_gram140 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_6_gram140_checked : box27031_6_gram140.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram139_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram140_run (by decide +kernel)

private def box27031_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram139_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_6_gram141_run0 : Option (Grid 12) := box27031_6_gram141_run0Rows.map Grid.ofRows
private theorem box27031_6_gram141_run0_eq : (box27031_6_gram139_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_6_gram141_run0 := by decide +kernel

private theorem box27031_6_gram141_run : box27031_6_gram139_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_6_gram141_run0 :=
  box27031_6_gram141_run0_eq

def box27031_6_gram141 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_6_gram141_checked : box27031_6_gram141.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram139_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram141_run (by decide +kernel)

def box27031_6_gram139 : Tree 12 := .split 0 0x0 4 7 (-183085206186910) box27031_6_gram140 box27031_6_gram141
private theorem box27031_6_gram139_checked : box27031_6_gram139.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram135_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram139_run box27031_6_gram139_left_eq box27031_6_gram139_right_eq box27031_6_gram140_checked box27031_6_gram141_checked

def box27031_6_gram135 : Tree 12 := .split 1 0xa430 0 7 (43352836386111) box27031_6_gram136 box27031_6_gram139
private theorem box27031_6_gram135_checked : box27031_6_gram135.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram134_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram135_run box27031_6_gram135_left_eq box27031_6_gram135_right_eq box27031_6_gram136_checked box27031_6_gram139_checked

private def box27031_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram134_right.bind (run row27031Orientation.signs 2 0x90a7a430))).map Grid.toRows)
private def box27031_6_gram142_run0 : Option (Grid 12) := box27031_6_gram142_run0Rows.map Grid.ofRows
private theorem box27031_6_gram142_run0_eq : (box27031_6_gram134_right.bind (run row27031Orientation.signs 2 0x90a7a430)) = box27031_6_gram142_run0 := by decide +kernel

private theorem box27031_6_gram142_run : box27031_6_gram134_right.bind (run row27031Orientation.signs 2 0x90a7a430) = box27031_6_gram142_run0 :=
  box27031_6_gram142_run0_eq

private def box27031_6_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram142_run0 0 0 0 7 (43352836386111) false).map Grid.toRows)
private def box27031_6_gram142_left : Option (Grid 12) := box27031_6_gram142_leftRows.map Grid.ofRows
private theorem box27031_6_gram142_left_eq : splitChild? row27031Orientation.signs box27031_6_gram142_run0 0 0 0 7 (43352836386111) false = box27031_6_gram142_left := by decide +kernel

private def box27031_6_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram142_run0 0 0 0 7 (43352836386111) true).map Grid.toRows)
private def box27031_6_gram142_right : Option (Grid 12) := box27031_6_gram142_rightRows.map Grid.ofRows
private theorem box27031_6_gram142_right_eq : splitChild? row27031Orientation.signs box27031_6_gram142_run0 0 0 0 7 (43352836386111) true = box27031_6_gram142_right := by decide +kernel

private def box27031_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram142_left.bind (run row27031Orientation.signs 6 0x109790a470a4a97474a0a470))).map Grid.toRows)
private def box27031_6_gram143_run0 : Option (Grid 12) := box27031_6_gram143_run0Rows.map Grid.ofRows
private theorem box27031_6_gram143_run0_eq : (box27031_6_gram142_left.bind (run row27031Orientation.signs 6 0x109790a470a4a97474a0a470)) = box27031_6_gram143_run0 := by decide +kernel

private theorem box27031_6_gram143_run : box27031_6_gram142_left.bind (run row27031Orientation.signs 6 0x109790a470a4a97474a0a470) = box27031_6_gram143_run0 :=
  box27031_6_gram143_run0_eq

def box27031_6_gram143 : Tree 12 := .close 6 0x109790a470a4a97474a0a470
private theorem box27031_6_gram143_checked : box27031_6_gram143.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram142_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram143_run (by decide +kernel)

private def box27031_6_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram142_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470))).map Grid.toRows)
private def box27031_6_gram144_run0 : Option (Grid 12) := box27031_6_gram144_run0Rows.map Grid.ofRows
private theorem box27031_6_gram144_run0_eq : (box27031_6_gram142_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470)) = box27031_6_gram144_run0 := by decide +kernel

private theorem box27031_6_gram144_run : box27031_6_gram142_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470) = box27031_6_gram144_run0 :=
  box27031_6_gram144_run0_eq

def box27031_6_gram144 : Tree 12 := .close 5 0x109790a4a97474a0a470
private theorem box27031_6_gram144_checked : box27031_6_gram144.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram142_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram144_run (by decide +kernel)

def box27031_6_gram142 : Tree 12 := .split 2 0x90a7a430 0 7 (43352836386111) box27031_6_gram143 box27031_6_gram144
private theorem box27031_6_gram142_checked : box27031_6_gram142.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram134_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram142_run box27031_6_gram142_left_eq box27031_6_gram142_right_eq box27031_6_gram143_checked box27031_6_gram144_checked

def box27031_6_gram134 : Tree 12 := .split 1 0xa497 0 10 (-88120842756982) box27031_6_gram135 box27031_6_gram142
private theorem box27031_6_gram134_checked : box27031_6_gram134.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram133_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram134_run box27031_6_gram134_left_eq box27031_6_gram134_right_eq box27031_6_gram135_checked box27031_6_gram142_checked

private theorem box27031_6_gram145_run : box27031_6_gram133_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram133_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram133_right

private def box27031_6_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram133_right 0 0 0 10 (-88120842756982) false).map Grid.toRows)
private def box27031_6_gram145_left : Option (Grid 12) := box27031_6_gram145_leftRows.map Grid.ofRows
private theorem box27031_6_gram145_left_eq : splitChild? row27031Orientation.signs box27031_6_gram133_right 0 0 0 10 (-88120842756982) false = box27031_6_gram145_left := by decide +kernel

private def box27031_6_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram133_right 0 0 0 10 (-88120842756982) true).map Grid.toRows)
private def box27031_6_gram145_right : Option (Grid 12) := box27031_6_gram145_rightRows.map Grid.ofRows
private theorem box27031_6_gram145_right_eq : splitChild? row27031Orientation.signs box27031_6_gram133_right 0 0 0 10 (-88120842756982) true = box27031_6_gram145_right := by decide +kernel

private theorem box27031_6_gram146_run : box27031_6_gram145_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram145_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram145_left

private def box27031_6_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram145_left 0 0 0 7 (43352836386111) false).map Grid.toRows)
private def box27031_6_gram146_left : Option (Grid 12) := box27031_6_gram146_leftRows.map Grid.ofRows
private theorem box27031_6_gram146_left_eq : splitChild? row27031Orientation.signs box27031_6_gram145_left 0 0 0 7 (43352836386111) false = box27031_6_gram146_left := by decide +kernel

private def box27031_6_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram145_left 0 0 0 7 (43352836386111) true).map Grid.toRows)
private def box27031_6_gram146_right : Option (Grid 12) := box27031_6_gram146_rightRows.map Grid.ofRows
private theorem box27031_6_gram146_right_eq : splitChild? row27031Orientation.signs box27031_6_gram145_left 0 0 0 7 (43352836386111) true = box27031_6_gram146_right := by decide +kernel

private def box27031_6_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram146_left.bind (run row27031Orientation.signs 15 0x87a08740843080a7804387a08470804187a08470804187a0847080a787a0))).map Grid.toRows)
private def box27031_6_gram147_run0 : Option (Grid 12) := box27031_6_gram147_run0Rows.map Grid.ofRows
private theorem box27031_6_gram147_run0_eq : (box27031_6_gram146_left.bind (run row27031Orientation.signs 15 0x87a08740843080a7804387a08470804187a08470804187a0847080a787a0)) = box27031_6_gram147_run0 := by decide +kernel

private theorem box27031_6_gram147_run : box27031_6_gram146_left.bind (run row27031Orientation.signs 15 0x87a08740843080a7804387a08470804187a08470804187a0847080a787a0) = box27031_6_gram147_run0 :=
  box27031_6_gram147_run0_eq

def box27031_6_gram147 : Tree 12 := .close 15 0x87a08740843080a7804387a08470804187a08470804187a0847080a787a0
private theorem box27031_6_gram147_checked : box27031_6_gram147.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram146_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram147_run (by decide +kernel)

private theorem box27031_6_gram148_run : box27031_6_gram146_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram146_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram146_right

private def box27031_6_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram146_right 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram148_left : Option (Grid 12) := box27031_6_gram148_leftRows.map Grid.ofRows
private theorem box27031_6_gram148_left_eq : splitChild? row27031Orientation.signs box27031_6_gram146_right 0 0 4 7 (-136507749586644) false = box27031_6_gram148_left := by decide +kernel

private def box27031_6_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram146_right 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram148_right : Option (Grid 12) := box27031_6_gram148_rightRows.map Grid.ofRows
private theorem box27031_6_gram148_right_eq : splitChild? row27031Orientation.signs box27031_6_gram146_right 0 0 4 7 (-136507749586644) true = box27031_6_gram148_right := by decide +kernel

private def box27031_6_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram148_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_6_gram149_run0 : Option (Grid 12) := box27031_6_gram149_run0Rows.map Grid.ofRows
private theorem box27031_6_gram149_run0_eq : (box27031_6_gram148_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_6_gram149_run0 := by decide +kernel

private theorem box27031_6_gram149_run : box27031_6_gram148_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_6_gram149_run0 :=
  box27031_6_gram149_run0_eq

def box27031_6_gram149 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_6_gram149_checked : box27031_6_gram149.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram148_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram149_run (by decide +kernel)

private def box27031_6_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram148_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_6_gram150_run0 : Option (Grid 12) := box27031_6_gram150_run0Rows.map Grid.ofRows
private theorem box27031_6_gram150_run0_eq : (box27031_6_gram148_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_6_gram150_run0 := by decide +kernel

private theorem box27031_6_gram150_run : box27031_6_gram148_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_6_gram150_run0 :=
  box27031_6_gram150_run0_eq

def box27031_6_gram150 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_6_gram150_checked : box27031_6_gram150.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram148_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram150_run (by decide +kernel)

def box27031_6_gram148 : Tree 12 := .split 0 0x0 4 7 (-136507749586644) box27031_6_gram149 box27031_6_gram150
private theorem box27031_6_gram148_checked : box27031_6_gram148.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram146_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram148_run box27031_6_gram148_left_eq box27031_6_gram148_right_eq box27031_6_gram149_checked box27031_6_gram150_checked

def box27031_6_gram146 : Tree 12 := .split 0 0x0 0 7 (43352836386111) box27031_6_gram147 box27031_6_gram148
private theorem box27031_6_gram146_checked : box27031_6_gram146.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram145_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram146_run box27031_6_gram146_left_eq box27031_6_gram146_right_eq box27031_6_gram147_checked box27031_6_gram148_checked

private def box27031_6_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram145_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_6_gram151_run0 : Option (Grid 12) := box27031_6_gram151_run0Rows.map Grid.ofRows
private theorem box27031_6_gram151_run0_eq : (box27031_6_gram145_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_6_gram151_run0 := by decide +kernel

private theorem box27031_6_gram151_run : box27031_6_gram145_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_6_gram151_run0 :=
  box27031_6_gram151_run0_eq

private def box27031_6_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram151_run0 0 0 0 7 (43352836386111) false).map Grid.toRows)
private def box27031_6_gram151_left : Option (Grid 12) := box27031_6_gram151_leftRows.map Grid.ofRows
private theorem box27031_6_gram151_left_eq : splitChild? row27031Orientation.signs box27031_6_gram151_run0 0 0 0 7 (43352836386111) false = box27031_6_gram151_left := by decide +kernel

private def box27031_6_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram151_run0 0 0 0 7 (43352836386111) true).map Grid.toRows)
private def box27031_6_gram151_right : Option (Grid 12) := box27031_6_gram151_rightRows.map Grid.ofRows
private theorem box27031_6_gram151_right_eq : splitChild? row27031Orientation.signs box27031_6_gram151_run0 0 0 0 7 (43352836386111) true = box27031_6_gram151_right := by decide +kernel

private def box27031_6_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram151_left.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_6_gram152_run0 : Option (Grid 12) := box27031_6_gram152_run0Rows.map Grid.ofRows
private theorem box27031_6_gram152_run0_eq : (box27031_6_gram151_left.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_6_gram152_run0 := by decide +kernel

private theorem box27031_6_gram152_run : box27031_6_gram151_left.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_6_gram152_run0 :=
  box27031_6_gram152_run0_eq

def box27031_6_gram152 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_6_gram152_checked : box27031_6_gram152.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram151_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram152_run (by decide +kernel)

private def box27031_6_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram151_right.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_6_gram153_run0 : Option (Grid 12) := box27031_6_gram153_run0Rows.map Grid.ofRows
private theorem box27031_6_gram153_run0_eq : (box27031_6_gram151_right.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_6_gram153_run0 := by decide +kernel

private theorem box27031_6_gram153_run : box27031_6_gram151_right.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_6_gram153_run0 :=
  box27031_6_gram153_run0_eq

def box27031_6_gram153 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_6_gram153_checked : box27031_6_gram153.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram151_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram153_run (by decide +kernel)

def box27031_6_gram151 : Tree 12 := .split 1 0xa430 0 7 (43352836386111) box27031_6_gram152 box27031_6_gram153
private theorem box27031_6_gram151_checked : box27031_6_gram151.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram145_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram151_run box27031_6_gram151_left_eq box27031_6_gram151_right_eq box27031_6_gram152_checked box27031_6_gram153_checked

def box27031_6_gram145 : Tree 12 := .split 0 0x0 0 10 (-88120842756982) box27031_6_gram146 box27031_6_gram151
private theorem box27031_6_gram145_checked : box27031_6_gram145.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram133_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram145_run box27031_6_gram145_left_eq box27031_6_gram145_right_eq box27031_6_gram146_checked box27031_6_gram151_checked

def box27031_6_gram133 : Tree 12 := .split 0 0x0 4 7 (-159796477886777) box27031_6_gram134 box27031_6_gram145
private theorem box27031_6_gram133_checked : box27031_6_gram133.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram132_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram133_run box27031_6_gram133_left_eq box27031_6_gram133_right_eq box27031_6_gram134_checked box27031_6_gram145_checked

private theorem box27031_6_gram154_run : box27031_6_gram132_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram132_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram132_right

private def box27031_6_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram132_right 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram154_left : Option (Grid 12) := box27031_6_gram154_leftRows.map Grid.ofRows
private theorem box27031_6_gram154_left_eq : splitChild? row27031Orientation.signs box27031_6_gram132_right 0 0 4 7 (-159796477886777) false = box27031_6_gram154_left := by decide +kernel

private def box27031_6_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram132_right 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram154_right : Option (Grid 12) := box27031_6_gram154_rightRows.map Grid.ofRows
private theorem box27031_6_gram154_right_eq : splitChild? row27031Orientation.signs box27031_6_gram132_right 0 0 4 7 (-159796477886777) true = box27031_6_gram154_right := by decide +kernel

private def box27031_6_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram154_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_6_gram155_run0 : Option (Grid 12) := box27031_6_gram155_run0Rows.map Grid.ofRows
private theorem box27031_6_gram155_run0_eq : (box27031_6_gram154_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_6_gram155_run0 := by decide +kernel

private theorem box27031_6_gram155_run : box27031_6_gram154_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_6_gram155_run0 :=
  box27031_6_gram155_run0_eq

private def box27031_6_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram155_run0 0 0 0 10 (-88120842756982) false).map Grid.toRows)
private def box27031_6_gram155_left : Option (Grid 12) := box27031_6_gram155_leftRows.map Grid.ofRows
private theorem box27031_6_gram155_left_eq : splitChild? row27031Orientation.signs box27031_6_gram155_run0 0 0 0 10 (-88120842756982) false = box27031_6_gram155_left := by decide +kernel

private def box27031_6_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram155_run0 0 0 0 10 (-88120842756982) true).map Grid.toRows)
private def box27031_6_gram155_right : Option (Grid 12) := box27031_6_gram155_rightRows.map Grid.ofRows
private theorem box27031_6_gram155_right_eq : splitChild? row27031Orientation.signs box27031_6_gram155_run0 0 0 0 10 (-88120842756982) true = box27031_6_gram155_right := by decide +kernel

private def box27031_6_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram155_left.bind (run row27031Orientation.signs 2 0xa430a130))).map Grid.toRows)
private def box27031_6_gram156_run0 : Option (Grid 12) := box27031_6_gram156_run0Rows.map Grid.ofRows
private theorem box27031_6_gram156_run0_eq : (box27031_6_gram155_left.bind (run row27031Orientation.signs 2 0xa430a130)) = box27031_6_gram156_run0 := by decide +kernel

private theorem box27031_6_gram156_run : box27031_6_gram155_left.bind (run row27031Orientation.signs 2 0xa430a130) = box27031_6_gram156_run0 :=
  box27031_6_gram156_run0_eq

private def box27031_6_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram156_run0 0 0 0 7 (89930292986377) false).map Grid.toRows)
private def box27031_6_gram156_left : Option (Grid 12) := box27031_6_gram156_leftRows.map Grid.ofRows
private theorem box27031_6_gram156_left_eq : splitChild? row27031Orientation.signs box27031_6_gram156_run0 0 0 0 7 (89930292986377) false = box27031_6_gram156_left := by decide +kernel

private def box27031_6_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram156_run0 0 0 0 7 (89930292986377) true).map Grid.toRows)
private def box27031_6_gram156_right : Option (Grid 12) := box27031_6_gram156_rightRows.map Grid.ofRows
private theorem box27031_6_gram156_right_eq : splitChild? row27031Orientation.signs box27031_6_gram156_run0 0 0 0 7 (89930292986377) true = box27031_6_gram156_right := by decide +kernel

private theorem box27031_6_gram157_run : box27031_6_gram156_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram156_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram156_left

private def box27031_6_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram156_left 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram157_left : Option (Grid 12) := box27031_6_gram157_leftRows.map Grid.ofRows
private theorem box27031_6_gram157_left_eq : splitChild? row27031Orientation.signs box27031_6_gram156_left 0 0 4 7 (-183085206186910) false = box27031_6_gram157_left := by decide +kernel

private def box27031_6_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram156_left 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram157_right : Option (Grid 12) := box27031_6_gram157_rightRows.map Grid.ofRows
private theorem box27031_6_gram157_right_eq : splitChild? row27031Orientation.signs box27031_6_gram156_left 0 0 4 7 (-183085206186910) true = box27031_6_gram157_right := by decide +kernel

private def box27031_6_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram157_left.bind (run row27031Orientation.signs 12 0x9074904174a0a47090a79174a971a4717140a49771949174))).map Grid.toRows)
private def box27031_6_gram158_run0 : Option (Grid 12) := box27031_6_gram158_run0Rows.map Grid.ofRows
private theorem box27031_6_gram158_run0_eq : (box27031_6_gram157_left.bind (run row27031Orientation.signs 12 0x9074904174a0a47090a79174a971a4717140a49771949174)) = box27031_6_gram158_run0 := by decide +kernel

private theorem box27031_6_gram158_run : box27031_6_gram157_left.bind (run row27031Orientation.signs 12 0x9074904174a0a47090a79174a971a4717140a49771949174) = box27031_6_gram158_run0 :=
  box27031_6_gram158_run0_eq

def box27031_6_gram158 : Tree 12 := .close 12 0x9074904174a0a47090a79174a971a4717140a49771949174
private theorem box27031_6_gram158_checked : box27031_6_gram158.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram157_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram158_run (by decide +kernel)

private def box27031_6_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram157_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_6_gram159_run0 : Option (Grid 12) := box27031_6_gram159_run0Rows.map Grid.ofRows
private theorem box27031_6_gram159_run0_eq : (box27031_6_gram157_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_6_gram159_run0 := by decide +kernel

private theorem box27031_6_gram159_run : box27031_6_gram157_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_6_gram159_run0 :=
  box27031_6_gram159_run0_eq

def box27031_6_gram159 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_6_gram159_checked : box27031_6_gram159.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram157_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram159_run (by decide +kernel)

def box27031_6_gram157 : Tree 12 := .split 0 0x0 4 7 (-183085206186910) box27031_6_gram158 box27031_6_gram159
private theorem box27031_6_gram157_checked : box27031_6_gram157.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram156_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram157_run box27031_6_gram157_left_eq box27031_6_gram157_right_eq box27031_6_gram158_checked box27031_6_gram159_checked

private def box27031_6_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram156_right.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_6_gram160_run0 : Option (Grid 12) := box27031_6_gram160_run0Rows.map Grid.ofRows
private theorem box27031_6_gram160_run0_eq : (box27031_6_gram156_right.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_6_gram160_run0 := by decide +kernel

private theorem box27031_6_gram160_run : box27031_6_gram156_right.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_6_gram160_run0 :=
  box27031_6_gram160_run0_eq

private def box27031_6_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram160_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram160_left : Option (Grid 12) := box27031_6_gram160_leftRows.map Grid.ofRows
private theorem box27031_6_gram160_left_eq : splitChild? row27031Orientation.signs box27031_6_gram160_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram160_left := by decide +kernel

private def box27031_6_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram160_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram160_right : Option (Grid 12) := box27031_6_gram160_rightRows.map Grid.ofRows
private theorem box27031_6_gram160_right_eq : splitChild? row27031Orientation.signs box27031_6_gram160_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram160_right := by decide +kernel

private def box27031_6_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram160_left.bind (run row27031Orientation.signs 17 0x109390439372907292a1a9719341a13021309174734173a032a0a3407140a4977194))).map Grid.toRows)
private def box27031_6_gram161_run0 : Option (Grid 12) := box27031_6_gram161_run0Rows.map Grid.ofRows
private theorem box27031_6_gram161_run0_eq : (box27031_6_gram160_left.bind (run row27031Orientation.signs 17 0x109390439372907292a1a9719341a13021309174734173a032a0a3407140a4977194)) = box27031_6_gram161_run0 := by decide +kernel

private theorem box27031_6_gram161_run : box27031_6_gram160_left.bind (run row27031Orientation.signs 17 0x109390439372907292a1a9719341a13021309174734173a032a0a3407140a4977194) = box27031_6_gram161_run0 :=
  box27031_6_gram161_run0_eq

def box27031_6_gram161 : Tree 12 := .close 17 0x109390439372907292a1a9719341a13021309174734173a032a0a3407140a4977194
private theorem box27031_6_gram161_checked : box27031_6_gram161.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram160_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram161_run (by decide +kernel)

private def box27031_6_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram160_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a270a3409174a074a47173417140))).map Grid.toRows)
private def box27031_6_gram162_run0 : Option (Grid 12) := box27031_6_gram162_run0Rows.map Grid.ofRows
private theorem box27031_6_gram162_run0_eq : (box27031_6_gram160_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a270a3409174a074a47173417140)) = box27031_6_gram162_run0 := by decide +kernel

private theorem box27031_6_gram162_run : box27031_6_gram160_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a270a3409174a074a47173417140) = box27031_6_gram162_run0 :=
  box27031_6_gram162_run0_eq

def box27031_6_gram162 : Tree 12 := .close 16 0x90439372907292a1a9719071934173a032a0a270a3409174a074a47173417140
private theorem box27031_6_gram162_checked : box27031_6_gram162.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram160_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram162_run (by decide +kernel)

def box27031_6_gram160 : Tree 12 := .split 3 0x213032a0a270 4 7 (-183085206186910) box27031_6_gram161 box27031_6_gram162
private theorem box27031_6_gram160_checked : box27031_6_gram160.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram156_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram160_run box27031_6_gram160_left_eq box27031_6_gram160_right_eq box27031_6_gram161_checked box27031_6_gram162_checked

def box27031_6_gram156 : Tree 12 := .split 2 0xa430a130 0 7 (89930292986377) box27031_6_gram157 box27031_6_gram160
private theorem box27031_6_gram156_checked : box27031_6_gram156.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram155_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram156_run box27031_6_gram156_left_eq box27031_6_gram156_right_eq box27031_6_gram157_checked box27031_6_gram160_checked

private def box27031_6_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram155_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_6_gram163_run0 : Option (Grid 12) := box27031_6_gram163_run0Rows.map Grid.ofRows
private theorem box27031_6_gram163_run0_eq : (box27031_6_gram155_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_6_gram163_run0 := by decide +kernel

private theorem box27031_6_gram163_run : box27031_6_gram155_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_6_gram163_run0 :=
  box27031_6_gram163_run0_eq

private def box27031_6_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram163_run0 0 0 0 7 (89930292986377) false).map Grid.toRows)
private def box27031_6_gram163_left : Option (Grid 12) := box27031_6_gram163_leftRows.map Grid.ofRows
private theorem box27031_6_gram163_left_eq : splitChild? row27031Orientation.signs box27031_6_gram163_run0 0 0 0 7 (89930292986377) false = box27031_6_gram163_left := by decide +kernel

private def box27031_6_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram163_run0 0 0 0 7 (89930292986377) true).map Grid.toRows)
private def box27031_6_gram163_right : Option (Grid 12) := box27031_6_gram163_rightRows.map Grid.ofRows
private theorem box27031_6_gram163_right_eq : splitChild? row27031Orientation.signs box27031_6_gram163_run0 0 0 0 7 (89930292986377) true = box27031_6_gram163_right := by decide +kernel

private def box27031_6_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram163_left.bind (run row27031Orientation.signs 3 0x904191747140))).map Grid.toRows)
private def box27031_6_gram164_run0 : Option (Grid 12) := box27031_6_gram164_run0Rows.map Grid.ofRows
private theorem box27031_6_gram164_run0_eq : (box27031_6_gram163_left.bind (run row27031Orientation.signs 3 0x904191747140)) = box27031_6_gram164_run0 := by decide +kernel

private theorem box27031_6_gram164_run : box27031_6_gram163_left.bind (run row27031Orientation.signs 3 0x904191747140) = box27031_6_gram164_run0 :=
  box27031_6_gram164_run0_eq

private def box27031_6_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram164_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram164_left : Option (Grid 12) := box27031_6_gram164_leftRows.map Grid.ofRows
private theorem box27031_6_gram164_left_eq : splitChild? row27031Orientation.signs box27031_6_gram164_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram164_left := by decide +kernel

private def box27031_6_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram164_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram164_right : Option (Grid 12) := box27031_6_gram164_rightRows.map Grid.ofRows
private theorem box27031_6_gram164_right_eq : splitChild? row27031Orientation.signs box27031_6_gram164_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram164_right := by decide +kernel

private def box27031_6_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram164_left.bind (run row27031Orientation.signs 5 0xa94090a7a497a974a470))).map Grid.toRows)
private def box27031_6_gram165_run0 : Option (Grid 12) := box27031_6_gram165_run0Rows.map Grid.ofRows
private theorem box27031_6_gram165_run0_eq : (box27031_6_gram164_left.bind (run row27031Orientation.signs 5 0xa94090a7a497a974a470)) = box27031_6_gram165_run0 := by decide +kernel

private theorem box27031_6_gram165_run : box27031_6_gram164_left.bind (run row27031Orientation.signs 5 0xa94090a7a497a974a470) = box27031_6_gram165_run0 :=
  box27031_6_gram165_run0_eq

def box27031_6_gram165 : Tree 12 := .close 5 0xa94090a7a497a974a470
private theorem box27031_6_gram165_checked : box27031_6_gram165.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram164_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram165_run (by decide +kernel)

private def box27031_6_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram164_right.bind (run row27031Orientation.signs 2 0xa074a470))).map Grid.toRows)
private def box27031_6_gram166_run0 : Option (Grid 12) := box27031_6_gram166_run0Rows.map Grid.ofRows
private theorem box27031_6_gram166_run0_eq : (box27031_6_gram164_right.bind (run row27031Orientation.signs 2 0xa074a470)) = box27031_6_gram166_run0 := by decide +kernel

private theorem box27031_6_gram166_run : box27031_6_gram164_right.bind (run row27031Orientation.signs 2 0xa074a470) = box27031_6_gram166_run0 :=
  box27031_6_gram166_run0_eq

def box27031_6_gram166 : Tree 12 := .close 2 0xa074a470
private theorem box27031_6_gram166_checked : box27031_6_gram166.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram164_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram166_run (by decide +kernel)

def box27031_6_gram164 : Tree 12 := .split 3 0x904191747140 4 7 (-183085206186910) box27031_6_gram165 box27031_6_gram166
private theorem box27031_6_gram164_checked : box27031_6_gram164.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram163_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram164_run box27031_6_gram164_left_eq box27031_6_gram164_right_eq box27031_6_gram165_checked box27031_6_gram166_checked

private def box27031_6_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram163_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_6_gram167_run0 : Option (Grid 12) := box27031_6_gram167_run0Rows.map Grid.ofRows
private theorem box27031_6_gram167_run0_eq : (box27031_6_gram163_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_6_gram167_run0 := by decide +kernel

private theorem box27031_6_gram167_run : box27031_6_gram163_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_6_gram167_run0 :=
  box27031_6_gram167_run0_eq

private def box27031_6_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram167_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram167_left : Option (Grid 12) := box27031_6_gram167_leftRows.map Grid.ofRows
private theorem box27031_6_gram167_left_eq : splitChild? row27031Orientation.signs box27031_6_gram167_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram167_left := by decide +kernel

private def box27031_6_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram167_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram167_right : Option (Grid 12) := box27031_6_gram167_rightRows.map Grid.ofRows
private theorem box27031_6_gram167_right_eq : splitChild? row27031Orientation.signs box27031_6_gram167_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram167_right := by decide +kernel

private def box27031_6_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram167_left.bind (run row27031Orientation.signs 13 0x70949074907292a1a9719041a1302130917432a0a34071407194))).map Grid.toRows)
private def box27031_6_gram168_run0 : Option (Grid 12) := box27031_6_gram168_run0Rows.map Grid.ofRows
private theorem box27031_6_gram168_run0_eq : (box27031_6_gram167_left.bind (run row27031Orientation.signs 13 0x70949074907292a1a9719041a1302130917432a0a34071407194)) = box27031_6_gram168_run0 := by decide +kernel

private theorem box27031_6_gram168_run : box27031_6_gram167_left.bind (run row27031Orientation.signs 13 0x70949074907292a1a9719041a1302130917432a0a34071407194) = box27031_6_gram168_run0 :=
  box27031_6_gram168_run0_eq

def box27031_6_gram168 : Tree 12 := .close 13 0x70949074907292a1a9719041a1302130917432a0a34071407194
private theorem box27031_6_gram168_checked : box27031_6_gram168.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram167_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram168_run (by decide +kernel)

private def box27031_6_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram167_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_6_gram169_run0 : Option (Grid 12) := box27031_6_gram169_run0Rows.map Grid.ofRows
private theorem box27031_6_gram169_run0_eq : (box27031_6_gram167_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_6_gram169_run0 := by decide +kernel

private theorem box27031_6_gram169_run : box27031_6_gram167_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_6_gram169_run0 :=
  box27031_6_gram169_run0_eq

def box27031_6_gram169 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_6_gram169_checked : box27031_6_gram169.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram167_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram169_run (by decide +kernel)

def box27031_6_gram167 : Tree 12 := .split 2 0x90a7a270 4 7 (-183085206186910) box27031_6_gram168 box27031_6_gram169
private theorem box27031_6_gram167_checked : box27031_6_gram167.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram163_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram167_run box27031_6_gram167_left_eq box27031_6_gram167_right_eq box27031_6_gram168_checked box27031_6_gram169_checked

def box27031_6_gram163 : Tree 12 := .split 1 0xa430 0 7 (89930292986377) box27031_6_gram164 box27031_6_gram167
private theorem box27031_6_gram163_checked : box27031_6_gram163.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram155_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram163_run box27031_6_gram163_left_eq box27031_6_gram163_right_eq box27031_6_gram164_checked box27031_6_gram167_checked

def box27031_6_gram155 : Tree 12 := .split 2 0xa4977194 0 10 (-88120842756982) box27031_6_gram156 box27031_6_gram163
private theorem box27031_6_gram155_checked : box27031_6_gram155.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram154_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram155_run box27031_6_gram155_left_eq box27031_6_gram155_right_eq box27031_6_gram156_checked box27031_6_gram163_checked

private theorem box27031_6_gram170_run : box27031_6_gram154_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram154_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram154_right

private def box27031_6_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram154_right 0 0 0 10 (-88120842756982) false).map Grid.toRows)
private def box27031_6_gram170_left : Option (Grid 12) := box27031_6_gram170_leftRows.map Grid.ofRows
private theorem box27031_6_gram170_left_eq : splitChild? row27031Orientation.signs box27031_6_gram154_right 0 0 0 10 (-88120842756982) false = box27031_6_gram170_left := by decide +kernel

private def box27031_6_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram154_right 0 0 0 10 (-88120842756982) true).map Grid.toRows)
private def box27031_6_gram170_right : Option (Grid 12) := box27031_6_gram170_rightRows.map Grid.ofRows
private theorem box27031_6_gram170_right_eq : splitChild? row27031Orientation.signs box27031_6_gram154_right 0 0 0 10 (-88120842756982) true = box27031_6_gram170_right := by decide +kernel

private def box27031_6_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram170_left.bind (run row27031Orientation.signs 6 0x213032a0a270a430a130a310))).map Grid.toRows)
private def box27031_6_gram171_run0 : Option (Grid 12) := box27031_6_gram171_run0Rows.map Grid.ofRows
private theorem box27031_6_gram171_run0_eq : (box27031_6_gram170_left.bind (run row27031Orientation.signs 6 0x213032a0a270a430a130a310)) = box27031_6_gram171_run0 := by decide +kernel

private theorem box27031_6_gram171_run : box27031_6_gram170_left.bind (run row27031Orientation.signs 6 0x213032a0a270a430a130a310) = box27031_6_gram171_run0 :=
  box27031_6_gram171_run0_eq

private def box27031_6_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram171_run0 0 0 0 7 (89930292986377) false).map Grid.toRows)
private def box27031_6_gram171_left : Option (Grid 12) := box27031_6_gram171_leftRows.map Grid.ofRows
private theorem box27031_6_gram171_left_eq : splitChild? row27031Orientation.signs box27031_6_gram171_run0 0 0 0 7 (89930292986377) false = box27031_6_gram171_left := by decide +kernel

private def box27031_6_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram171_run0 0 0 0 7 (89930292986377) true).map Grid.toRows)
private def box27031_6_gram171_right : Option (Grid 12) := box27031_6_gram171_rightRows.map Grid.ofRows
private theorem box27031_6_gram171_right_eq : splitChild? row27031Orientation.signs box27031_6_gram171_run0 0 0 0 7 (89930292986377) true = box27031_6_gram171_right := by decide +kernel

private def box27031_6_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram171_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270))).map Grid.toRows)
private def box27031_6_gram172_run0 : Option (Grid 12) := box27031_6_gram172_run0Rows.map Grid.ofRows
private theorem box27031_6_gram172_run0_eq : (box27031_6_gram171_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270)) = box27031_6_gram172_run0 := by decide +kernel

private theorem box27031_6_gram172_run : box27031_6_gram171_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270) = box27031_6_gram172_run0 :=
  box27031_6_gram172_run0_eq

private def box27031_6_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram172_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram172_left : Option (Grid 12) := box27031_6_gram172_leftRows.map Grid.ofRows
private theorem box27031_6_gram172_left_eq : splitChild? row27031Orientation.signs box27031_6_gram172_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram172_left := by decide +kernel

private def box27031_6_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram172_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram172_right : Option (Grid 12) := box27031_6_gram172_rightRows.map Grid.ofRows
private theorem box27031_6_gram172_right_eq : splitChild? row27031Orientation.signs box27031_6_gram172_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram172_right := by decide +kernel

private def box27031_6_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram172_left.bind (run row27031Orientation.signs 5 0xa470742042a7a4974270))).map Grid.toRows)
private def box27031_6_gram173_run0 : Option (Grid 12) := box27031_6_gram173_run0Rows.map Grid.ofRows
private theorem box27031_6_gram173_run0_eq : (box27031_6_gram172_left.bind (run row27031Orientation.signs 5 0xa470742042a7a4974270)) = box27031_6_gram173_run0 := by decide +kernel

private theorem box27031_6_gram173_run : box27031_6_gram172_left.bind (run row27031Orientation.signs 5 0xa470742042a7a4974270) = box27031_6_gram173_run0 :=
  box27031_6_gram173_run0_eq

def box27031_6_gram173 : Tree 12 := .close 5 0xa470742042a7a4974270
private theorem box27031_6_gram173_checked : box27031_6_gram173.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram172_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram173_run (by decide +kernel)

private def box27031_6_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram172_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_6_gram174_run0 : Option (Grid 12) := box27031_6_gram174_run0Rows.map Grid.ofRows
private theorem box27031_6_gram174_run0_eq : (box27031_6_gram172_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_6_gram174_run0 := by decide +kernel

private theorem box27031_6_gram174_run : box27031_6_gram172_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_6_gram174_run0 :=
  box27031_6_gram174_run0_eq

def box27031_6_gram174 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_6_gram174_checked : box27031_6_gram174.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram172_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram174_run (by decide +kernel)

def box27031_6_gram172 : Tree 12 := .split 5 0x42a0423132a0a2704270 4 7 (-136507749586644) box27031_6_gram173 box27031_6_gram174
private theorem box27031_6_gram172_checked : box27031_6_gram172.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram171_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram172_run box27031_6_gram172_left_eq box27031_6_gram172_right_eq box27031_6_gram173_checked box27031_6_gram174_checked

private def box27031_6_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram171_right.bind (run row27031Orientation.signs 3 0x713073407320))).map Grid.toRows)
private def box27031_6_gram175_run0 : Option (Grid 12) := box27031_6_gram175_run0Rows.map Grid.ofRows
private theorem box27031_6_gram175_run0_eq : (box27031_6_gram171_right.bind (run row27031Orientation.signs 3 0x713073407320)) = box27031_6_gram175_run0 := by decide +kernel

private theorem box27031_6_gram175_run : box27031_6_gram171_right.bind (run row27031Orientation.signs 3 0x713073407320) = box27031_6_gram175_run0 :=
  box27031_6_gram175_run0_eq

private def box27031_6_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram175_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram175_left : Option (Grid 12) := box27031_6_gram175_leftRows.map Grid.ofRows
private theorem box27031_6_gram175_left_eq : splitChild? row27031Orientation.signs box27031_6_gram175_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram175_left := by decide +kernel

private def box27031_6_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram175_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram175_right : Option (Grid 12) := box27031_6_gram175_rightRows.map Grid.ofRows
private theorem box27031_6_gram175_right_eq : splitChild? row27031Orientation.signs box27031_6_gram175_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram175_right := by decide +kernel

private def box27031_6_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram175_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_6_gram176_run0 : Option (Grid 12) := box27031_6_gram176_run0Rows.map Grid.ofRows
private theorem box27031_6_gram176_run0_eq : (box27031_6_gram175_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_6_gram176_run0 := by decide +kernel

private theorem box27031_6_gram176_run : box27031_6_gram175_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_6_gram176_run0 :=
  box27031_6_gram176_run0_eq

def box27031_6_gram176 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_6_gram176_checked : box27031_6_gram176.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram175_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram176_run (by decide +kernel)

private def box27031_6_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram175_right.bind (run row27031Orientation.signs 3 0xa074a4717140))).map Grid.toRows)
private def box27031_6_gram177_run0 : Option (Grid 12) := box27031_6_gram177_run0Rows.map Grid.ofRows
private theorem box27031_6_gram177_run0_eq : (box27031_6_gram175_right.bind (run row27031Orientation.signs 3 0xa074a4717140)) = box27031_6_gram177_run0 := by decide +kernel

private theorem box27031_6_gram177_run : box27031_6_gram175_right.bind (run row27031Orientation.signs 3 0xa074a4717140) = box27031_6_gram177_run0 :=
  box27031_6_gram177_run0_eq

def box27031_6_gram177 : Tree 12 := .close 3 0xa074a4717140
private theorem box27031_6_gram177_checked : box27031_6_gram177.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram175_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram177_run (by decide +kernel)

def box27031_6_gram175 : Tree 12 := .split 3 0x713073407320 4 7 (-136507749586644) box27031_6_gram176 box27031_6_gram177
private theorem box27031_6_gram175_checked : box27031_6_gram175.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram171_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram175_run box27031_6_gram175_left_eq box27031_6_gram175_right_eq box27031_6_gram176_checked box27031_6_gram177_checked

def box27031_6_gram171 : Tree 12 := .split 6 0x213032a0a270a430a130a310 0 7 (89930292986377) box27031_6_gram172 box27031_6_gram175
private theorem box27031_6_gram171_checked : box27031_6_gram171.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram170_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram171_run box27031_6_gram171_left_eq box27031_6_gram171_right_eq box27031_6_gram172_checked box27031_6_gram175_checked

private def box27031_6_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram170_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_6_gram178_run0 : Option (Grid 12) := box27031_6_gram178_run0Rows.map Grid.ofRows
private theorem box27031_6_gram178_run0_eq : (box27031_6_gram170_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_6_gram178_run0 := by decide +kernel

private theorem box27031_6_gram178_run : box27031_6_gram170_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_6_gram178_run0 :=
  box27031_6_gram178_run0_eq

private def box27031_6_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram178_run0 0 0 0 7 (89930292986377) false).map Grid.toRows)
private def box27031_6_gram178_left : Option (Grid 12) := box27031_6_gram178_leftRows.map Grid.ofRows
private theorem box27031_6_gram178_left_eq : splitChild? row27031Orientation.signs box27031_6_gram178_run0 0 0 0 7 (89930292986377) false = box27031_6_gram178_left := by decide +kernel

private def box27031_6_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram178_run0 0 0 0 7 (89930292986377) true).map Grid.toRows)
private def box27031_6_gram178_right : Option (Grid 12) := box27031_6_gram178_rightRows.map Grid.ofRows
private theorem box27031_6_gram178_right_eq : splitChild? row27031Orientation.signs box27031_6_gram178_run0 0 0 0 7 (89930292986377) true = box27031_6_gram178_right := by decide +kernel

private def box27031_6_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram178_left.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470))).map Grid.toRows)
private def box27031_6_gram179_run0 : Option (Grid 12) := box27031_6_gram179_run0Rows.map Grid.ofRows
private theorem box27031_6_gram179_run0_eq : (box27031_6_gram178_left.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470)) = box27031_6_gram179_run0 := by decide +kernel

private theorem box27031_6_gram179_run : box27031_6_gram178_left.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470) = box27031_6_gram179_run0 :=
  box27031_6_gram179_run0_eq

def box27031_6_gram179 : Tree 12 := .close 6 0xa74074a9a497a97474a0a470
private theorem box27031_6_gram179_checked : box27031_6_gram179.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram178_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram179_run (by decide +kernel)

private def box27031_6_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram178_right.bind (run row27031Orientation.signs 20 0xa094a9749074907292a1a97174a0a1407140214074a990a7a49771a4917474a042a0a470a2707140))).map Grid.toRows)
private def box27031_6_gram180_run0 : Option (Grid 12) := box27031_6_gram180_run0Rows.map Grid.ofRows
private theorem box27031_6_gram180_run0_eq : (box27031_6_gram178_right.bind (run row27031Orientation.signs 20 0xa094a9749074907292a1a97174a0a1407140214074a990a7a49771a4917474a042a0a470a2707140)) = box27031_6_gram180_run0 := by decide +kernel

private theorem box27031_6_gram180_run : box27031_6_gram178_right.bind (run row27031Orientation.signs 20 0xa094a9749074907292a1a97174a0a1407140214074a990a7a49771a4917474a042a0a470a2707140) = box27031_6_gram180_run0 :=
  box27031_6_gram180_run0_eq

def box27031_6_gram180 : Tree 12 := .close 20 0xa094a9749074907292a1a97174a0a1407140214074a990a7a49771a4917474a042a0a470a2707140
private theorem box27031_6_gram180_checked : box27031_6_gram180.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram178_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram180_run (by decide +kernel)

def box27031_6_gram178 : Tree 12 := .split 1 0xa430 0 7 (89930292986377) box27031_6_gram179 box27031_6_gram180
private theorem box27031_6_gram178_checked : box27031_6_gram178.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram170_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram178_run box27031_6_gram178_left_eq box27031_6_gram178_right_eq box27031_6_gram179_checked box27031_6_gram180_checked

def box27031_6_gram170 : Tree 12 := .split 0 0x0 0 10 (-88120842756982) box27031_6_gram171 box27031_6_gram178
private theorem box27031_6_gram170_checked : box27031_6_gram170.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram154_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram170_run box27031_6_gram170_left_eq box27031_6_gram170_right_eq box27031_6_gram171_checked box27031_6_gram178_checked

def box27031_6_gram154 : Tree 12 := .split 0 0x0 4 7 (-159796477886777) box27031_6_gram155 box27031_6_gram170
private theorem box27031_6_gram154_checked : box27031_6_gram154.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram132_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram154_run box27031_6_gram154_left_eq box27031_6_gram154_right_eq box27031_6_gram155_checked box27031_6_gram170_checked

def box27031_6_gram132 : Tree 12 := .split 0 0x0 0 7 (66641564686244) box27031_6_gram133 box27031_6_gram154
private theorem box27031_6_gram132_checked : box27031_6_gram132.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram131_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram132_run box27031_6_gram132_left_eq box27031_6_gram132_right_eq box27031_6_gram133_checked box27031_6_gram154_checked

private def box27031_6_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram131_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_6_gram181_run0 : Option (Grid 12) := box27031_6_gram181_run0Rows.map Grid.ofRows
private theorem box27031_6_gram181_run0_eq : (box27031_6_gram131_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_6_gram181_run0 := by decide +kernel

private theorem box27031_6_gram181_run : box27031_6_gram131_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_6_gram181_run0 :=
  box27031_6_gram181_run0_eq

private def box27031_6_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram181_run0 0 0 0 7 (66641564686244) false).map Grid.toRows)
private def box27031_6_gram181_left : Option (Grid 12) := box27031_6_gram181_leftRows.map Grid.ofRows
private theorem box27031_6_gram181_left_eq : splitChild? row27031Orientation.signs box27031_6_gram181_run0 0 0 0 7 (66641564686244) false = box27031_6_gram181_left := by decide +kernel

private def box27031_6_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram181_run0 0 0 0 7 (66641564686244) true).map Grid.toRows)
private def box27031_6_gram181_right : Option (Grid 12) := box27031_6_gram181_rightRows.map Grid.ofRows
private theorem box27031_6_gram181_right_eq : splitChild? row27031Orientation.signs box27031_6_gram181_run0 0 0 0 7 (66641564686244) true = box27031_6_gram181_right := by decide +kernel

private def box27031_6_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram181_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_6_gram182_run0 : Option (Grid 12) := box27031_6_gram182_run0Rows.map Grid.ofRows
private theorem box27031_6_gram182_run0_eq : (box27031_6_gram181_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_6_gram182_run0 := by decide +kernel

private theorem box27031_6_gram182_run : box27031_6_gram181_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_6_gram182_run0 :=
  box27031_6_gram182_run0_eq

private def box27031_6_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram182_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram182_left : Option (Grid 12) := box27031_6_gram182_leftRows.map Grid.ofRows
private theorem box27031_6_gram182_left_eq : splitChild? row27031Orientation.signs box27031_6_gram182_run0 0 0 4 7 (-159796477886777) false = box27031_6_gram182_left := by decide +kernel

private def box27031_6_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram182_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram182_right : Option (Grid 12) := box27031_6_gram182_rightRows.map Grid.ofRows
private theorem box27031_6_gram182_right_eq : splitChild? row27031Orientation.signs box27031_6_gram182_run0 0 0 4 7 (-159796477886777) true = box27031_6_gram182_right := by decide +kernel

private def box27031_6_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram182_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470))).map Grid.toRows)
private def box27031_6_gram183_run0 : Option (Grid 12) := box27031_6_gram183_run0Rows.map Grid.ofRows
private theorem box27031_6_gram183_run0_eq : (box27031_6_gram182_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470)) = box27031_6_gram183_run0 := by decide +kernel

private theorem box27031_6_gram183_run : box27031_6_gram182_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470) = box27031_6_gram183_run0 :=
  box27031_6_gram183_run0_eq

def box27031_6_gram183 : Tree 12 := .close 4 0xa497a940a497a470
private theorem box27031_6_gram183_checked : box27031_6_gram183.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram182_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram183_run (by decide +kernel)

private def box27031_6_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram182_right.bind (run row27031Orientation.signs 6 0xa07474a9a497a97474a0a470))).map Grid.toRows)
private def box27031_6_gram184_run0 : Option (Grid 12) := box27031_6_gram184_run0Rows.map Grid.ofRows
private theorem box27031_6_gram184_run0_eq : (box27031_6_gram182_right.bind (run row27031Orientation.signs 6 0xa07474a9a497a97474a0a470)) = box27031_6_gram184_run0 := by decide +kernel

private theorem box27031_6_gram184_run : box27031_6_gram182_right.bind (run row27031Orientation.signs 6 0xa07474a9a497a97474a0a470) = box27031_6_gram184_run0 :=
  box27031_6_gram184_run0_eq

def box27031_6_gram184 : Tree 12 := .close 6 0xa07474a9a497a97474a0a470
private theorem box27031_6_gram184_checked : box27031_6_gram184.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram182_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram184_run (by decide +kernel)

def box27031_6_gram182 : Tree 12 := .split 1 0x90a7 4 7 (-159796477886777) box27031_6_gram183 box27031_6_gram184
private theorem box27031_6_gram182_checked : box27031_6_gram182.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram181_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram182_run box27031_6_gram182_left_eq box27031_6_gram182_right_eq box27031_6_gram183_checked box27031_6_gram184_checked

private def box27031_6_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram181_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_6_gram185_run0 : Option (Grid 12) := box27031_6_gram185_run0Rows.map Grid.ofRows
private theorem box27031_6_gram185_run0_eq : (box27031_6_gram181_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_6_gram185_run0 := by decide +kernel

private theorem box27031_6_gram185_run : box27031_6_gram181_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_6_gram185_run0 :=
  box27031_6_gram185_run0_eq

private def box27031_6_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram185_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram185_left : Option (Grid 12) := box27031_6_gram185_leftRows.map Grid.ofRows
private theorem box27031_6_gram185_left_eq : splitChild? row27031Orientation.signs box27031_6_gram185_run0 0 0 4 7 (-159796477886777) false = box27031_6_gram185_left := by decide +kernel

private def box27031_6_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram185_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram185_right : Option (Grid 12) := box27031_6_gram185_rightRows.map Grid.ofRows
private theorem box27031_6_gram185_right_eq : splitChild? row27031Orientation.signs box27031_6_gram185_run0 0 0 4 7 (-159796477886777) true = box27031_6_gram185_right := by decide +kernel

private def box27031_6_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram185_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_6_gram186_run0 : Option (Grid 12) := box27031_6_gram186_run0Rows.map Grid.ofRows
private theorem box27031_6_gram186_run0_eq : (box27031_6_gram185_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_6_gram186_run0 := by decide +kernel

private theorem box27031_6_gram186_run : box27031_6_gram185_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_6_gram186_run0 :=
  box27031_6_gram186_run0_eq

private def box27031_6_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram186_run0 0 0 0 10 (-40819606064957) false).map Grid.toRows)
private def box27031_6_gram186_left : Option (Grid 12) := box27031_6_gram186_leftRows.map Grid.ofRows
private theorem box27031_6_gram186_left_eq : splitChild? row27031Orientation.signs box27031_6_gram186_run0 0 0 0 10 (-40819606064957) false = box27031_6_gram186_left := by decide +kernel

private def box27031_6_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram186_run0 0 0 0 10 (-40819606064957) true).map Grid.toRows)
private def box27031_6_gram186_right : Option (Grid 12) := box27031_6_gram186_rightRows.map Grid.ofRows
private theorem box27031_6_gram186_right_eq : splitChild? row27031Orientation.signs box27031_6_gram186_run0 0 0 0 10 (-40819606064957) true = box27031_6_gram186_right := by decide +kernel

private def box27031_6_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram186_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_6_gram187_run0 : Option (Grid 12) := box27031_6_gram187_run0Rows.map Grid.ofRows
private theorem box27031_6_gram187_run0_eq : (box27031_6_gram186_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_6_gram187_run0 := by decide +kernel

private theorem box27031_6_gram187_run : box27031_6_gram186_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_6_gram187_run0 :=
  box27031_6_gram187_run0_eq

private def box27031_6_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram187_run0 0 0 0 7 (89930292986377) false).map Grid.toRows)
private def box27031_6_gram187_left : Option (Grid 12) := box27031_6_gram187_leftRows.map Grid.ofRows
private theorem box27031_6_gram187_left_eq : splitChild? row27031Orientation.signs box27031_6_gram187_run0 0 0 0 7 (89930292986377) false = box27031_6_gram187_left := by decide +kernel

private def box27031_6_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram187_run0 0 0 0 7 (89930292986377) true).map Grid.toRows)
private def box27031_6_gram187_right : Option (Grid 12) := box27031_6_gram187_rightRows.map Grid.ofRows
private theorem box27031_6_gram187_right_eq : splitChild? row27031Orientation.signs box27031_6_gram187_run0 0 0 0 7 (89930292986377) true = box27031_6_gram187_right := by decide +kernel

private def box27031_6_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram187_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470))).map Grid.toRows)
private def box27031_6_gram188_run0 : Option (Grid 12) := box27031_6_gram188_run0Rows.map Grid.ofRows
private theorem box27031_6_gram188_run0_eq : (box27031_6_gram187_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470)) = box27031_6_gram188_run0 := by decide +kernel

private theorem box27031_6_gram188_run : box27031_6_gram187_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470) = box27031_6_gram188_run0 :=
  box27031_6_gram188_run0_eq

def box27031_6_gram188 : Tree 12 := .close 4 0xa497a94090a7a470
private theorem box27031_6_gram188_checked : box27031_6_gram188.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram187_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram188_run (by decide +kernel)

private def box27031_6_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram187_right.bind (run row27031Orientation.signs 3 0x90a7a470a270))).map Grid.toRows)
private def box27031_6_gram189_run0 : Option (Grid 12) := box27031_6_gram189_run0Rows.map Grid.ofRows
private theorem box27031_6_gram189_run0_eq : (box27031_6_gram187_right.bind (run row27031Orientation.signs 3 0x90a7a470a270)) = box27031_6_gram189_run0 := by decide +kernel

private theorem box27031_6_gram189_run : box27031_6_gram187_right.bind (run row27031Orientation.signs 3 0x90a7a470a270) = box27031_6_gram189_run0 :=
  box27031_6_gram189_run0_eq

private def box27031_6_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram189_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram189_left : Option (Grid 12) := box27031_6_gram189_leftRows.map Grid.ofRows
private theorem box27031_6_gram189_left_eq : splitChild? row27031Orientation.signs box27031_6_gram189_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram189_left := by decide +kernel

private def box27031_6_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram189_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram189_right : Option (Grid 12) := box27031_6_gram189_rightRows.map Grid.ofRows
private theorem box27031_6_gram189_right_eq : splitChild? row27031Orientation.signs box27031_6_gram189_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram189_right := by decide +kernel

private def box27031_6_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram189_left.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a497))).map Grid.toRows)
private def box27031_6_gram190_run0 : Option (Grid 12) := box27031_6_gram190_run0Rows.map Grid.ofRows
private theorem box27031_6_gram190_run0_eq : (box27031_6_gram189_left.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a497)) = box27031_6_gram190_run0 := by decide +kernel

private theorem box27031_6_gram190_run : box27031_6_gram189_left.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a497) = box27031_6_gram190_run0 :=
  box27031_6_gram190_run0_eq

def box27031_6_gram190 : Tree 12 := .close 6 0x209792a490a4a97442a0a497
private theorem box27031_6_gram190_checked : box27031_6_gram190.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram189_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram190_run (by decide +kernel)

private def box27031_6_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram189_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_6_gram191_run0 : Option (Grid 12) := box27031_6_gram191_run0Rows.map Grid.ofRows
private theorem box27031_6_gram191_run0_eq : (box27031_6_gram189_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_6_gram191_run0 := by decide +kernel

private theorem box27031_6_gram191_run : box27031_6_gram189_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_6_gram191_run0 :=
  box27031_6_gram191_run0_eq

def box27031_6_gram191 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_6_gram191_checked : box27031_6_gram191.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram189_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram191_run (by decide +kernel)

def box27031_6_gram189 : Tree 12 := .split 3 0x90a7a470a270 4 7 (-183085206186910) box27031_6_gram190 box27031_6_gram191
private theorem box27031_6_gram189_checked : box27031_6_gram189.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram187_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram189_run box27031_6_gram189_left_eq box27031_6_gram189_right_eq box27031_6_gram190_checked box27031_6_gram191_checked

def box27031_6_gram187 : Tree 12 := .split 1 0xa430 0 7 (89930292986377) box27031_6_gram188 box27031_6_gram189
private theorem box27031_6_gram187_checked : box27031_6_gram187.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram186_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram187_run box27031_6_gram187_left_eq box27031_6_gram187_right_eq box27031_6_gram188_checked box27031_6_gram189_checked

private theorem box27031_6_gram192_run : box27031_6_gram186_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram186_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram186_right

private def box27031_6_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram186_right 0 0 0 7 (89930292986377) false).map Grid.toRows)
private def box27031_6_gram192_left : Option (Grid 12) := box27031_6_gram192_leftRows.map Grid.ofRows
private theorem box27031_6_gram192_left_eq : splitChild? row27031Orientation.signs box27031_6_gram186_right 0 0 0 7 (89930292986377) false = box27031_6_gram192_left := by decide +kernel

private def box27031_6_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram186_right 0 0 0 7 (89930292986377) true).map Grid.toRows)
private def box27031_6_gram192_right : Option (Grid 12) := box27031_6_gram192_rightRows.map Grid.ofRows
private theorem box27031_6_gram192_right_eq : splitChild? row27031Orientation.signs box27031_6_gram186_right 0 0 0 7 (89930292986377) true = box27031_6_gram192_right := by decide +kernel

private def box27031_6_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram192_left.bind (run row27031Orientation.signs 18 0xa094907292a1a940907292a1904191747140713073a0a340a1402140a97442a0a470a270))).map Grid.toRows)
private def box27031_6_gram193_run0 : Option (Grid 12) := box27031_6_gram193_run0Rows.map Grid.ofRows
private theorem box27031_6_gram193_run0_eq : (box27031_6_gram192_left.bind (run row27031Orientation.signs 18 0xa094907292a1a940907292a1904191747140713073a0a340a1402140a97442a0a470a270)) = box27031_6_gram193_run0 := by decide +kernel

private theorem box27031_6_gram193_run : box27031_6_gram192_left.bind (run row27031Orientation.signs 18 0xa094907292a1a940907292a1904191747140713073a0a340a1402140a97442a0a470a270) = box27031_6_gram193_run0 :=
  box27031_6_gram193_run0_eq

def box27031_6_gram193 : Tree 12 := .close 18 0xa094907292a1a940907292a1904191747140713073a0a340a1402140a97442a0a470a270
private theorem box27031_6_gram193_checked : box27031_6_gram193.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram192_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram193_run (by decide +kernel)

private def box27031_6_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram192_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_6_gram194_run0 : Option (Grid 12) := box27031_6_gram194_run0Rows.map Grid.ofRows
private theorem box27031_6_gram194_run0_eq : (box27031_6_gram192_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_6_gram194_run0 := by decide +kernel

private theorem box27031_6_gram194_run : box27031_6_gram192_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_6_gram194_run0 :=
  box27031_6_gram194_run0_eq

private def box27031_6_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram194_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram194_left : Option (Grid 12) := box27031_6_gram194_leftRows.map Grid.ofRows
private theorem box27031_6_gram194_left_eq : splitChild? row27031Orientation.signs box27031_6_gram194_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram194_left := by decide +kernel

private def box27031_6_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram194_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram194_right : Option (Grid 12) := box27031_6_gram194_rightRows.map Grid.ofRows
private theorem box27031_6_gram194_right_eq : splitChild? row27031Orientation.signs box27031_6_gram194_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram194_right := by decide +kernel

private def box27031_6_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram194_left.bind (run row27031Orientation.signs 9 0xa92092a790a4a974907292a7a497a974a470))).map Grid.toRows)
private def box27031_6_gram195_run0 : Option (Grid 12) := box27031_6_gram195_run0Rows.map Grid.ofRows
private theorem box27031_6_gram195_run0_eq : (box27031_6_gram194_left.bind (run row27031Orientation.signs 9 0xa92092a790a4a974907292a7a497a974a470)) = box27031_6_gram195_run0 := by decide +kernel

private theorem box27031_6_gram195_run : box27031_6_gram194_left.bind (run row27031Orientation.signs 9 0xa92092a790a4a974907292a7a497a974a470) = box27031_6_gram195_run0 :=
  box27031_6_gram195_run0_eq

def box27031_6_gram195 : Tree 12 := .close 9 0xa92092a790a4a974907292a7a497a974a470
private theorem box27031_6_gram195_checked : box27031_6_gram195.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram194_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram195_run (by decide +kernel)

private def box27031_6_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram194_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_6_gram196_run0 : Option (Grid 12) := box27031_6_gram196_run0Rows.map Grid.ofRows
private theorem box27031_6_gram196_run0_eq : (box27031_6_gram194_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_6_gram196_run0 := by decide +kernel

private theorem box27031_6_gram196_run : box27031_6_gram194_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_6_gram196_run0 :=
  box27031_6_gram196_run0_eq

def box27031_6_gram196 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_6_gram196_checked : box27031_6_gram196.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram194_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram196_run (by decide +kernel)

def box27031_6_gram194 : Tree 12 := .split 2 0x90a7a270 4 7 (-183085206186910) box27031_6_gram195 box27031_6_gram196
private theorem box27031_6_gram194_checked : box27031_6_gram194.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram192_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram194_run box27031_6_gram194_left_eq box27031_6_gram194_right_eq box27031_6_gram195_checked box27031_6_gram196_checked

def box27031_6_gram192 : Tree 12 := .split 0 0x0 0 7 (89930292986377) box27031_6_gram193 box27031_6_gram194
private theorem box27031_6_gram192_checked : box27031_6_gram192.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram186_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram192_run box27031_6_gram192_left_eq box27031_6_gram192_right_eq box27031_6_gram193_checked box27031_6_gram194_checked

def box27031_6_gram186 : Tree 12 := .split 1 0xa497 0 10 (-40819606064957) box27031_6_gram187 box27031_6_gram192
private theorem box27031_6_gram186_checked : box27031_6_gram186.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram185_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram186_run box27031_6_gram186_left_eq box27031_6_gram186_right_eq box27031_6_gram187_checked box27031_6_gram192_checked

private theorem box27031_6_gram197_run : box27031_6_gram185_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram185_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram185_right

private def box27031_6_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram185_right 0 0 0 10 (-40819606064957) false).map Grid.toRows)
private def box27031_6_gram197_left : Option (Grid 12) := box27031_6_gram197_leftRows.map Grid.ofRows
private theorem box27031_6_gram197_left_eq : splitChild? row27031Orientation.signs box27031_6_gram185_right 0 0 0 10 (-40819606064957) false = box27031_6_gram197_left := by decide +kernel

private def box27031_6_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram185_right 0 0 0 10 (-40819606064957) true).map Grid.toRows)
private def box27031_6_gram197_right : Option (Grid 12) := box27031_6_gram197_rightRows.map Grid.ofRows
private theorem box27031_6_gram197_right_eq : splitChild? row27031Orientation.signs box27031_6_gram185_right 0 0 0 10 (-40819606064957) true = box27031_6_gram197_right := by decide +kernel

private def box27031_6_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram197_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270))).map Grid.toRows)
private def box27031_6_gram198_run0 : Option (Grid 12) := box27031_6_gram198_run0Rows.map Grid.ofRows
private theorem box27031_6_gram198_run0_eq : (box27031_6_gram197_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270)) = box27031_6_gram198_run0 := by decide +kernel

private theorem box27031_6_gram198_run : box27031_6_gram197_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270) = box27031_6_gram198_run0 :=
  box27031_6_gram198_run0_eq

def box27031_6_gram198 : Tree 12 := .close 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270
private theorem box27031_6_gram198_checked : box27031_6_gram198.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram197_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram198_run (by decide +kernel)

private def box27031_6_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram197_right.bind (run row27031Orientation.signs 14 0x7420429792a1a97191747140713073a021a0a340a14042a0a470a270))).map Grid.toRows)
private def box27031_6_gram199_run0 : Option (Grid 12) := box27031_6_gram199_run0Rows.map Grid.ofRows
private theorem box27031_6_gram199_run0_eq : (box27031_6_gram197_right.bind (run row27031Orientation.signs 14 0x7420429792a1a97191747140713073a021a0a340a14042a0a470a270)) = box27031_6_gram199_run0 := by decide +kernel

private theorem box27031_6_gram199_run : box27031_6_gram197_right.bind (run row27031Orientation.signs 14 0x7420429792a1a97191747140713073a021a0a340a14042a0a470a270) = box27031_6_gram199_run0 :=
  box27031_6_gram199_run0_eq

def box27031_6_gram199 : Tree 12 := .close 14 0x7420429792a1a97191747140713073a021a0a340a14042a0a470a270
private theorem box27031_6_gram199_checked : box27031_6_gram199.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram197_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram199_run (by decide +kernel)

def box27031_6_gram197 : Tree 12 := .split 0 0x0 0 10 (-40819606064957) box27031_6_gram198 box27031_6_gram199
private theorem box27031_6_gram197_checked : box27031_6_gram197.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram185_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram197_run box27031_6_gram197_left_eq box27031_6_gram197_right_eq box27031_6_gram198_checked box27031_6_gram199_checked

def box27031_6_gram185 : Tree 12 := .split 1 0x7340 4 7 (-159796477886777) box27031_6_gram186 box27031_6_gram197
private theorem box27031_6_gram185_checked : box27031_6_gram185.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram181_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram185_run box27031_6_gram185_left_eq box27031_6_gram185_right_eq box27031_6_gram186_checked box27031_6_gram197_checked

def box27031_6_gram181 : Tree 12 := .split 1 0xa430 0 7 (66641564686244) box27031_6_gram182 box27031_6_gram185
private theorem box27031_6_gram181_checked : box27031_6_gram181.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram131_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram181_run box27031_6_gram181_left_eq box27031_6_gram181_right_eq box27031_6_gram182_checked box27031_6_gram185_checked

def box27031_6_gram131 : Tree 12 := .split 1 0xa497 0 10 (-64470224410969) box27031_6_gram132 box27031_6_gram181
private theorem box27031_6_gram131_checked : box27031_6_gram131.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram130_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram131_run box27031_6_gram131_left_eq box27031_6_gram131_right_eq box27031_6_gram132_checked box27031_6_gram181_checked

private def box27031_6_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram130_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_6_gram200_run0 : Option (Grid 12) := box27031_6_gram200_run0Rows.map Grid.ofRows
private theorem box27031_6_gram200_run0_eq : (box27031_6_gram130_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_6_gram200_run0 := by decide +kernel

private theorem box27031_6_gram200_run : box27031_6_gram130_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_6_gram200_run0 :=
  box27031_6_gram200_run0_eq

private def box27031_6_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram200_run0 0 0 0 10 (-64470224410969) false).map Grid.toRows)
private def box27031_6_gram200_left : Option (Grid 12) := box27031_6_gram200_leftRows.map Grid.ofRows
private theorem box27031_6_gram200_left_eq : splitChild? row27031Orientation.signs box27031_6_gram200_run0 0 0 0 10 (-64470224410969) false = box27031_6_gram200_left := by decide +kernel

private def box27031_6_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram200_run0 0 0 0 10 (-64470224410969) true).map Grid.toRows)
private def box27031_6_gram200_right : Option (Grid 12) := box27031_6_gram200_rightRows.map Grid.ofRows
private theorem box27031_6_gram200_right_eq : splitChild? row27031Orientation.signs box27031_6_gram200_run0 0 0 0 10 (-64470224410969) true = box27031_6_gram200_right := by decide +kernel

private def box27031_6_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram200_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_6_gram201_run0 : Option (Grid 12) := box27031_6_gram201_run0Rows.map Grid.ofRows
private theorem box27031_6_gram201_run0_eq : (box27031_6_gram200_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_6_gram201_run0 := by decide +kernel

private theorem box27031_6_gram201_run : box27031_6_gram200_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_6_gram201_run0 :=
  box27031_6_gram201_run0_eq

private def box27031_6_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram201_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram201_left : Option (Grid 12) := box27031_6_gram201_leftRows.map Grid.ofRows
private theorem box27031_6_gram201_left_eq : splitChild? row27031Orientation.signs box27031_6_gram201_run0 0 0 4 7 (-66641564686245) false = box27031_6_gram201_left := by decide +kernel

private def box27031_6_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram201_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram201_right : Option (Grid 12) := box27031_6_gram201_rightRows.map Grid.ofRows
private theorem box27031_6_gram201_right_eq : splitChild? row27031Orientation.signs box27031_6_gram201_run0 0 0 4 7 (-66641564686245) true = box27031_6_gram201_right := by decide +kernel

private theorem box27031_6_gram202_run : box27031_6_gram201_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram201_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram201_left

private def box27031_6_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram201_left 0 0 0 7 (66641564686244) false).map Grid.toRows)
private def box27031_6_gram202_left : Option (Grid 12) := box27031_6_gram202_leftRows.map Grid.ofRows
private theorem box27031_6_gram202_left_eq : splitChild? row27031Orientation.signs box27031_6_gram201_left 0 0 0 7 (66641564686244) false = box27031_6_gram202_left := by decide +kernel

private def box27031_6_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram201_left 0 0 0 7 (66641564686244) true).map Grid.toRows)
private def box27031_6_gram202_right : Option (Grid 12) := box27031_6_gram202_rightRows.map Grid.ofRows
private theorem box27031_6_gram202_right_eq : splitChild? row27031Orientation.signs box27031_6_gram201_left 0 0 0 7 (66641564686244) true = box27031_6_gram202_right := by decide +kernel

private def box27031_6_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram202_left.bind (run row27031Orientation.signs 9 0xa074a041a470a47171307341734071407120))).map Grid.toRows)
private def box27031_6_gram203_run0 : Option (Grid 12) := box27031_6_gram203_run0Rows.map Grid.ofRows
private theorem box27031_6_gram203_run0_eq : (box27031_6_gram202_left.bind (run row27031Orientation.signs 9 0xa074a041a470a47171307341734071407120)) = box27031_6_gram203_run0 := by decide +kernel

private theorem box27031_6_gram203_run : box27031_6_gram202_left.bind (run row27031Orientation.signs 9 0xa074a041a470a47171307341734071407120) = box27031_6_gram203_run0 :=
  box27031_6_gram203_run0_eq

def box27031_6_gram203 : Tree 12 := .close 9 0xa074a041a470a47171307341734071407120
private theorem box27031_6_gram203_checked : box27031_6_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram202_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram203_run (by decide +kernel)

private def box27031_6_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram202_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_6_gram204_run0 : Option (Grid 12) := box27031_6_gram204_run0Rows.map Grid.ofRows
private theorem box27031_6_gram204_run0_eq : (box27031_6_gram202_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_6_gram204_run0 := by decide +kernel

private theorem box27031_6_gram204_run : box27031_6_gram202_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_6_gram204_run0 :=
  box27031_6_gram204_run0_eq

private def box27031_6_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram204_run0 0 0 0 10 (-88120842756982) false).map Grid.toRows)
private def box27031_6_gram204_left : Option (Grid 12) := box27031_6_gram204_leftRows.map Grid.ofRows
private theorem box27031_6_gram204_left_eq : splitChild? row27031Orientation.signs box27031_6_gram204_run0 0 0 0 10 (-88120842756982) false = box27031_6_gram204_left := by decide +kernel

private def box27031_6_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram204_run0 0 0 0 10 (-88120842756982) true).map Grid.toRows)
private def box27031_6_gram204_right : Option (Grid 12) := box27031_6_gram204_rightRows.map Grid.ofRows
private theorem box27031_6_gram204_right_eq : splitChild? row27031Orientation.signs box27031_6_gram204_run0 0 0 0 10 (-88120842756982) true = box27031_6_gram204_right := by decide +kernel

private def box27031_6_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram204_left.bind (run row27031Orientation.signs 8 0x73417120213032a0a270a430a410a310))).map Grid.toRows)
private def box27031_6_gram205_run0 : Option (Grid 12) := box27031_6_gram205_run0Rows.map Grid.ofRows
private theorem box27031_6_gram205_run0_eq : (box27031_6_gram204_left.bind (run row27031Orientation.signs 8 0x73417120213032a0a270a430a410a310)) = box27031_6_gram205_run0 := by decide +kernel

private theorem box27031_6_gram205_run : box27031_6_gram204_left.bind (run row27031Orientation.signs 8 0x73417120213032a0a270a430a410a310) = box27031_6_gram205_run0 :=
  box27031_6_gram205_run0_eq

private def box27031_6_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram205_run0 0 0 0 7 (89930292986377) false).map Grid.toRows)
private def box27031_6_gram205_left : Option (Grid 12) := box27031_6_gram205_leftRows.map Grid.ofRows
private theorem box27031_6_gram205_left_eq : splitChild? row27031Orientation.signs box27031_6_gram205_run0 0 0 0 7 (89930292986377) false = box27031_6_gram205_left := by decide +kernel

private def box27031_6_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram205_run0 0 0 0 7 (89930292986377) true).map Grid.toRows)
private def box27031_6_gram205_right : Option (Grid 12) := box27031_6_gram205_rightRows.map Grid.ofRows
private theorem box27031_6_gram205_right_eq : splitChild? row27031Orientation.signs box27031_6_gram205_run0 0 0 0 7 (89930292986377) true = box27031_6_gram205_right := by decide +kernel

private def box27031_6_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram205_left.bind (run row27031Orientation.signs 7 0x874187a084a074a0a47071407130))).map Grid.toRows)
private def box27031_6_gram206_run0 : Option (Grid 12) := box27031_6_gram206_run0Rows.map Grid.ofRows
private theorem box27031_6_gram206_run0_eq : (box27031_6_gram205_left.bind (run row27031Orientation.signs 7 0x874187a084a074a0a47071407130)) = box27031_6_gram206_run0 := by decide +kernel

private theorem box27031_6_gram206_run : box27031_6_gram205_left.bind (run row27031Orientation.signs 7 0x874187a084a074a0a47071407130) = box27031_6_gram206_run0 :=
  box27031_6_gram206_run0_eq

def box27031_6_gram206 : Tree 12 := .close 7 0x874187a084a074a0a47071407130
private theorem box27031_6_gram206_checked : box27031_6_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram205_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram206_run (by decide +kernel)

private def box27031_6_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram205_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_6_gram207_run0 : Option (Grid 12) := box27031_6_gram207_run0Rows.map Grid.ofRows
private theorem box27031_6_gram207_run0_eq : (box27031_6_gram205_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_6_gram207_run0 := by decide +kernel

private theorem box27031_6_gram207_run : box27031_6_gram205_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_6_gram207_run0 :=
  box27031_6_gram207_run0_eq

def box27031_6_gram207 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_6_gram207_checked : box27031_6_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram205_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram207_run (by decide +kernel)

def box27031_6_gram205 : Tree 12 := .split 8 0x73417120213032a0a270a430a410a310 0 7 (89930292986377) box27031_6_gram206 box27031_6_gram207
private theorem box27031_6_gram205_checked : box27031_6_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram204_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram205_run box27031_6_gram205_left_eq box27031_6_gram205_right_eq box27031_6_gram206_checked box27031_6_gram207_checked

private def box27031_6_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram204_right.bind (run row27031Orientation.signs 7 0x73417120213073a032a0a270a310))).map Grid.toRows)
private def box27031_6_gram208_run0 : Option (Grid 12) := box27031_6_gram208_run0Rows.map Grid.ofRows
private theorem box27031_6_gram208_run0_eq : (box27031_6_gram204_right.bind (run row27031Orientation.signs 7 0x73417120213073a032a0a270a310)) = box27031_6_gram208_run0 := by decide +kernel

private theorem box27031_6_gram208_run : box27031_6_gram204_right.bind (run row27031Orientation.signs 7 0x73417120213073a032a0a270a310) = box27031_6_gram208_run0 :=
  box27031_6_gram208_run0_eq

private def box27031_6_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram208_run0 0 0 0 7 (89930292986377) false).map Grid.toRows)
private def box27031_6_gram208_left : Option (Grid 12) := box27031_6_gram208_leftRows.map Grid.ofRows
private theorem box27031_6_gram208_left_eq : splitChild? row27031Orientation.signs box27031_6_gram208_run0 0 0 0 7 (89930292986377) false = box27031_6_gram208_left := by decide +kernel

private def box27031_6_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram208_run0 0 0 0 7 (89930292986377) true).map Grid.toRows)
private def box27031_6_gram208_right : Option (Grid 12) := box27031_6_gram208_rightRows.map Grid.ofRows
private theorem box27031_6_gram208_right_eq : splitChild? row27031Orientation.signs box27031_6_gram208_run0 0 0 0 7 (89930292986377) true = box27031_6_gram208_right := by decide +kernel

private def box27031_6_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram208_left.bind (run row27031Orientation.signs 11 0xa480a470847087a380a3a431a3707340734173a07130))).map Grid.toRows)
private def box27031_6_gram209_run0 : Option (Grid 12) := box27031_6_gram209_run0Rows.map Grid.ofRows
private theorem box27031_6_gram209_run0_eq : (box27031_6_gram208_left.bind (run row27031Orientation.signs 11 0xa480a470847087a380a3a431a3707340734173a07130)) = box27031_6_gram209_run0 := by decide +kernel

private theorem box27031_6_gram209_run : box27031_6_gram208_left.bind (run row27031Orientation.signs 11 0xa480a470847087a380a3a431a3707340734173a07130) = box27031_6_gram209_run0 :=
  box27031_6_gram209_run0_eq

def box27031_6_gram209 : Tree 12 := .close 11 0xa480a470847087a380a3a431a3707340734173a07130
private theorem box27031_6_gram209_checked : box27031_6_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram208_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram209_run (by decide +kernel)

private def box27031_6_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram208_right.bind (run row27031Orientation.signs 10 0x80a48043a041804184a0a470a471714071307320))).map Grid.toRows)
private def box27031_6_gram210_run0 : Option (Grid 12) := box27031_6_gram210_run0Rows.map Grid.ofRows
private theorem box27031_6_gram210_run0_eq : (box27031_6_gram208_right.bind (run row27031Orientation.signs 10 0x80a48043a041804184a0a470a471714071307320)) = box27031_6_gram210_run0 := by decide +kernel

private theorem box27031_6_gram210_run : box27031_6_gram208_right.bind (run row27031Orientation.signs 10 0x80a48043a041804184a0a470a471714071307320) = box27031_6_gram210_run0 :=
  box27031_6_gram210_run0_eq

def box27031_6_gram210 : Tree 12 := .close 10 0x80a48043a041804184a0a470a471714071307320
private theorem box27031_6_gram210_checked : box27031_6_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram208_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram210_run (by decide +kernel)

def box27031_6_gram208 : Tree 12 := .split 7 0x73417120213073a032a0a270a310 0 7 (89930292986377) box27031_6_gram209 box27031_6_gram210
private theorem box27031_6_gram208_checked : box27031_6_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram204_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram208_run box27031_6_gram208_left_eq box27031_6_gram208_right_eq box27031_6_gram209_checked box27031_6_gram210_checked

def box27031_6_gram204 : Tree 12 := .split 1 0x7140 0 10 (-88120842756982) box27031_6_gram205 box27031_6_gram208
private theorem box27031_6_gram204_checked : box27031_6_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram202_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram204_run box27031_6_gram204_left_eq box27031_6_gram204_right_eq box27031_6_gram205_checked box27031_6_gram208_checked

def box27031_6_gram202 : Tree 12 := .split 0 0x0 0 7 (66641564686244) box27031_6_gram203 box27031_6_gram204
private theorem box27031_6_gram202_checked : box27031_6_gram202.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram201_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram202_run box27031_6_gram202_left_eq box27031_6_gram202_right_eq box27031_6_gram203_checked box27031_6_gram204_checked

private def box27031_6_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram201_right.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_6_gram211_run0 : Option (Grid 12) := box27031_6_gram211_run0Rows.map Grid.ofRows
private theorem box27031_6_gram211_run0_eq : (box27031_6_gram201_right.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_6_gram211_run0 := by decide +kernel

private theorem box27031_6_gram211_run : box27031_6_gram201_right.bind (run row27031Orientation.signs 2 0x73417140) = box27031_6_gram211_run0 :=
  box27031_6_gram211_run0_eq

private def box27031_6_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram211_run0 0 0 0 7 (66641564686244) false).map Grid.toRows)
private def box27031_6_gram211_left : Option (Grid 12) := box27031_6_gram211_leftRows.map Grid.ofRows
private theorem box27031_6_gram211_left_eq : splitChild? row27031Orientation.signs box27031_6_gram211_run0 0 0 0 7 (66641564686244) false = box27031_6_gram211_left := by decide +kernel

private def box27031_6_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram211_run0 0 0 0 7 (66641564686244) true).map Grid.toRows)
private def box27031_6_gram211_right : Option (Grid 12) := box27031_6_gram211_rightRows.map Grid.ofRows
private theorem box27031_6_gram211_right_eq : splitChild? row27031Orientation.signs box27031_6_gram211_run0 0 0 0 7 (66641564686244) true = box27031_6_gram211_right := by decide +kernel

private def box27031_6_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram211_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_6_gram212_run0 : Option (Grid 12) := box27031_6_gram212_run0Rows.map Grid.ofRows
private theorem box27031_6_gram212_run0_eq : (box27031_6_gram211_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_6_gram212_run0 := by decide +kernel

private theorem box27031_6_gram212_run : box27031_6_gram211_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_6_gram212_run0 :=
  box27031_6_gram212_run0_eq

def box27031_6_gram212 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_6_gram212_checked : box27031_6_gram212.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram211_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram212_run (by decide +kernel)

private def box27031_6_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram211_right.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_6_gram213_run0 : Option (Grid 12) := box27031_6_gram213_run0Rows.map Grid.ofRows
private theorem box27031_6_gram213_run0_eq : (box27031_6_gram211_right.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_6_gram213_run0 := by decide +kernel

private theorem box27031_6_gram213_run : box27031_6_gram211_right.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_6_gram213_run0 :=
  box27031_6_gram213_run0_eq

def box27031_6_gram213 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_6_gram213_checked : box27031_6_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram211_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram213_run (by decide +kernel)

def box27031_6_gram211 : Tree 12 := .split 2 0x73417140 0 7 (66641564686244) box27031_6_gram212 box27031_6_gram213
private theorem box27031_6_gram211_checked : box27031_6_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram201_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram211_run box27031_6_gram211_left_eq box27031_6_gram211_right_eq box27031_6_gram212_checked box27031_6_gram213_checked

def box27031_6_gram201 : Tree 12 := .split 2 0xa130a410 4 7 (-66641564686245) box27031_6_gram202 box27031_6_gram211
private theorem box27031_6_gram201_checked : box27031_6_gram201.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram200_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram201_run box27031_6_gram201_left_eq box27031_6_gram201_right_eq box27031_6_gram202_checked box27031_6_gram211_checked

private def box27031_6_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram200_right.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_6_gram214_run0 : Option (Grid 12) := box27031_6_gram214_run0Rows.map Grid.ofRows
private theorem box27031_6_gram214_run0_eq : (box27031_6_gram200_right.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_6_gram214_run0 := by decide +kernel

private theorem box27031_6_gram214_run : box27031_6_gram200_right.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_6_gram214_run0 :=
  box27031_6_gram214_run0_eq

private def box27031_6_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram214_run0 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box27031_6_gram214_left : Option (Grid 12) := box27031_6_gram214_leftRows.map Grid.ofRows
private theorem box27031_6_gram214_left_eq : splitChild? row27031Orientation.signs box27031_6_gram214_run0 0 0 4 7 (-66641564686245) false = box27031_6_gram214_left := by decide +kernel

private def box27031_6_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram214_run0 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box27031_6_gram214_right : Option (Grid 12) := box27031_6_gram214_rightRows.map Grid.ofRows
private theorem box27031_6_gram214_right_eq : splitChild? row27031Orientation.signs box27031_6_gram214_run0 0 0 4 7 (-66641564686245) true = box27031_6_gram214_right := by decide +kernel

private def box27031_6_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram214_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_6_gram215_run0 : Option (Grid 12) := box27031_6_gram215_run0Rows.map Grid.ofRows
private theorem box27031_6_gram215_run0_eq : (box27031_6_gram214_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_6_gram215_run0 := by decide +kernel

private theorem box27031_6_gram215_run : box27031_6_gram214_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_6_gram215_run0 :=
  box27031_6_gram215_run0_eq

private def box27031_6_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram215_run0 0 0 0 7 (66641564686244) false).map Grid.toRows)
private def box27031_6_gram215_left : Option (Grid 12) := box27031_6_gram215_leftRows.map Grid.ofRows
private theorem box27031_6_gram215_left_eq : splitChild? row27031Orientation.signs box27031_6_gram215_run0 0 0 0 7 (66641564686244) false = box27031_6_gram215_left := by decide +kernel

private def box27031_6_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram215_run0 0 0 0 7 (66641564686244) true).map Grid.toRows)
private def box27031_6_gram215_right : Option (Grid 12) := box27031_6_gram215_rightRows.map Grid.ofRows
private theorem box27031_6_gram215_right_eq : splitChild? row27031Orientation.signs box27031_6_gram215_run0 0 0 0 7 (66641564686244) true = box27031_6_gram215_right := by decide +kernel

private def box27031_6_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram215_left.bind (run row27031Orientation.signs 7 0xa084a483804184a080a3a340a470))).map Grid.toRows)
private def box27031_6_gram216_run0 : Option (Grid 12) := box27031_6_gram216_run0Rows.map Grid.ofRows
private theorem box27031_6_gram216_run0_eq : (box27031_6_gram215_left.bind (run row27031Orientation.signs 7 0xa084a483804184a080a3a340a470)) = box27031_6_gram216_run0 := by decide +kernel

private theorem box27031_6_gram216_run : box27031_6_gram215_left.bind (run row27031Orientation.signs 7 0xa084a483804184a080a3a340a470) = box27031_6_gram216_run0 :=
  box27031_6_gram216_run0_eq

def box27031_6_gram216 : Tree 12 := .close 7 0xa084a483804184a080a3a340a470
private theorem box27031_6_gram216_checked : box27031_6_gram216.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram215_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram216_run (by decide +kernel)

private def box27031_6_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram215_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_6_gram217_run0 : Option (Grid 12) := box27031_6_gram217_run0Rows.map Grid.ofRows
private theorem box27031_6_gram217_run0_eq : (box27031_6_gram215_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_6_gram217_run0 := by decide +kernel

private theorem box27031_6_gram217_run : box27031_6_gram215_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_6_gram217_run0 :=
  box27031_6_gram217_run0_eq

private def box27031_6_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram217_run0 0 0 0 10 (-40819606064957) false).map Grid.toRows)
private def box27031_6_gram217_left : Option (Grid 12) := box27031_6_gram217_leftRows.map Grid.ofRows
private theorem box27031_6_gram217_left_eq : splitChild? row27031Orientation.signs box27031_6_gram217_run0 0 0 0 10 (-40819606064957) false = box27031_6_gram217_left := by decide +kernel

private def box27031_6_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram217_run0 0 0 0 10 (-40819606064957) true).map Grid.toRows)
private def box27031_6_gram217_right : Option (Grid 12) := box27031_6_gram217_rightRows.map Grid.ofRows
private theorem box27031_6_gram217_right_eq : splitChild? row27031Orientation.signs box27031_6_gram217_run0 0 0 0 10 (-40819606064957) true = box27031_6_gram217_right := by decide +kernel

private def box27031_6_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram217_left.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430))).map Grid.toRows)
private def box27031_6_gram218_run0 : Option (Grid 12) := box27031_6_gram218_run0Rows.map Grid.ofRows
private theorem box27031_6_gram218_run0_eq : (box27031_6_gram217_left.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430)) = box27031_6_gram218_run0 := by decide +kernel

private theorem box27031_6_gram218_run : box27031_6_gram217_left.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430) = box27031_6_gram218_run0 :=
  box27031_6_gram218_run0_eq

def box27031_6_gram218 : Tree 12 := .close 10 0x7420429792a121a0a140a97442a0a470a270a430
private theorem box27031_6_gram218_checked : box27031_6_gram218.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram217_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram218_run (by decide +kernel)

private def box27031_6_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram217_right.bind (run row27031Orientation.signs 29 0x804282a180a1a27184a082a042a0a480a180a240a140714021408430a4207420429780a392a121a0a340a14071a4a97442a0a470a270a430a310))).map Grid.toRows)
private def box27031_6_gram219_run0 : Option (Grid 12) := box27031_6_gram219_run0Rows.map Grid.ofRows
private theorem box27031_6_gram219_run0_eq : (box27031_6_gram217_right.bind (run row27031Orientation.signs 29 0x804282a180a1a27184a082a042a0a480a180a240a140714021408430a4207420429780a392a121a0a340a14071a4a97442a0a470a270a430a310)) = box27031_6_gram219_run0 := by decide +kernel

private theorem box27031_6_gram219_run : box27031_6_gram217_right.bind (run row27031Orientation.signs 29 0x804282a180a1a27184a082a042a0a480a180a240a140714021408430a4207420429780a392a121a0a340a14071a4a97442a0a470a270a430a310) = box27031_6_gram219_run0 :=
  box27031_6_gram219_run0_eq

def box27031_6_gram219 : Tree 12 := .close 29 0x804282a180a1a27184a082a042a0a480a180a240a140714021408430a4207420429780a392a121a0a340a14071a4a97442a0a470a270a430a310
private theorem box27031_6_gram219_checked : box27031_6_gram219.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram217_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram219_run (by decide +kernel)

def box27031_6_gram217 : Tree 12 := .split 2 0x91747140 0 10 (-40819606064957) box27031_6_gram218 box27031_6_gram219
private theorem box27031_6_gram217_checked : box27031_6_gram217.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram215_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram217_run box27031_6_gram217_left_eq box27031_6_gram217_right_eq box27031_6_gram218_checked box27031_6_gram219_checked

def box27031_6_gram215 : Tree 12 := .split 1 0xa497 0 7 (66641564686244) box27031_6_gram216 box27031_6_gram217
private theorem box27031_6_gram215_checked : box27031_6_gram215.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram214_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram215_run box27031_6_gram215_left_eq box27031_6_gram215_right_eq box27031_6_gram216_checked box27031_6_gram217_checked

private def box27031_6_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram214_right.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_6_gram220_run0 : Option (Grid 12) := box27031_6_gram220_run0Rows.map Grid.ofRows
private theorem box27031_6_gram220_run0_eq : (box27031_6_gram214_right.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_6_gram220_run0 := by decide +kernel

private theorem box27031_6_gram220_run : box27031_6_gram214_right.bind (run row27031Orientation.signs 2 0x73417140) = box27031_6_gram220_run0 :=
  box27031_6_gram220_run0_eq

private def box27031_6_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram220_run0 0 0 0 7 (66641564686244) false).map Grid.toRows)
private def box27031_6_gram220_left : Option (Grid 12) := box27031_6_gram220_leftRows.map Grid.ofRows
private theorem box27031_6_gram220_left_eq : splitChild? row27031Orientation.signs box27031_6_gram220_run0 0 0 0 7 (66641564686244) false = box27031_6_gram220_left := by decide +kernel

private def box27031_6_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram220_run0 0 0 0 7 (66641564686244) true).map Grid.toRows)
private def box27031_6_gram220_right : Option (Grid 12) := box27031_6_gram220_rightRows.map Grid.ofRows
private theorem box27031_6_gram220_right_eq : splitChild? row27031Orientation.signs box27031_6_gram220_run0 0 0 0 7 (66641564686244) true = box27031_6_gram220_right := by decide +kernel

private def box27031_6_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram220_left.bind (run row27031Orientation.signs 7 0xa48384a0a470a43080a3a3707340))).map Grid.toRows)
private def box27031_6_gram221_run0 : Option (Grid 12) := box27031_6_gram221_run0Rows.map Grid.ofRows
private theorem box27031_6_gram221_run0_eq : (box27031_6_gram220_left.bind (run row27031Orientation.signs 7 0xa48384a0a470a43080a3a3707340)) = box27031_6_gram221_run0 := by decide +kernel

private theorem box27031_6_gram221_run : box27031_6_gram220_left.bind (run row27031Orientation.signs 7 0xa48384a0a470a43080a3a3707340) = box27031_6_gram221_run0 :=
  box27031_6_gram221_run0_eq

def box27031_6_gram221 : Tree 12 := .close 7 0xa48384a0a470a43080a3a3707340
private theorem box27031_6_gram221_checked : box27031_6_gram221.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram220_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram221_run (by decide +kernel)

private def box27031_6_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram220_right.bind (run row27031Orientation.signs 15 0xa480847087408430a41080a480a3a041a470a3707340a471734171407130))).map Grid.toRows)
private def box27031_6_gram222_run0 : Option (Grid 12) := box27031_6_gram222_run0Rows.map Grid.ofRows
private theorem box27031_6_gram222_run0_eq : (box27031_6_gram220_right.bind (run row27031Orientation.signs 15 0xa480847087408430a41080a480a3a041a470a3707340a471734171407130)) = box27031_6_gram222_run0 := by decide +kernel

private theorem box27031_6_gram222_run : box27031_6_gram220_right.bind (run row27031Orientation.signs 15 0xa480847087408430a41080a480a3a041a470a3707340a471734171407130) = box27031_6_gram222_run0 :=
  box27031_6_gram222_run0_eq

def box27031_6_gram222 : Tree 12 := .close 15 0xa480847087408430a41080a480a3a041a470a3707340a471734171407130
private theorem box27031_6_gram222_checked : box27031_6_gram222.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram220_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram222_run (by decide +kernel)

def box27031_6_gram220 : Tree 12 := .split 2 0x73417140 0 7 (66641564686244) box27031_6_gram221 box27031_6_gram222
private theorem box27031_6_gram220_checked : box27031_6_gram220.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram214_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram220_run box27031_6_gram220_left_eq box27031_6_gram220_right_eq box27031_6_gram221_checked box27031_6_gram222_checked

def box27031_6_gram214 : Tree 12 := .split 3 0xa430a130a410 4 7 (-66641564686245) box27031_6_gram215 box27031_6_gram220
private theorem box27031_6_gram214_checked : box27031_6_gram214.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram200_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram214_run box27031_6_gram214_left_eq box27031_6_gram214_right_eq box27031_6_gram215_checked box27031_6_gram220_checked

def box27031_6_gram200 : Tree 12 := .split 1 0x7340 0 10 (-64470224410969) box27031_6_gram201 box27031_6_gram214
private theorem box27031_6_gram200_checked : box27031_6_gram200.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram130_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram200_run box27031_6_gram200_left_eq box27031_6_gram200_right_eq box27031_6_gram201_checked box27031_6_gram214_checked

def box27031_6_gram130 : Tree 12 := .split 1 0x7120 4 7 (-113219021286511) box27031_6_gram131 box27031_6_gram200
theorem box27031_6_gram130_checked : box27031_6_gram130.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram129_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram130_run box27031_6_gram130_left_eq box27031_6_gram130_right_eq box27031_6_gram131_checked box27031_6_gram200_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
