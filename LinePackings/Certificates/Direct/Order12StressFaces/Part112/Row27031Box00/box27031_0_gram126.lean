module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.Bounds

/-! # Gram checks for row 27031 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_0_gram126_run : box27031_0_gram125_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram125_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram125_left

private def box27031_0_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram125_left 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box27031_0_gram126_left : Option (Grid 12) := box27031_0_gram126_leftRows.map Grid.ofRows
private theorem box27031_0_gram126_left_eq : splitChild? row27031Orientation.signs box27031_0_gram125_left 0 0 4 7 (-108883598559678) false = box27031_0_gram126_left := by decide +kernel

private def box27031_0_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram125_left 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box27031_0_gram126_right : Option (Grid 12) := box27031_0_gram126_rightRows.map Grid.ofRows
private theorem box27031_0_gram126_right_eq : splitChild? row27031Orientation.signs box27031_0_gram125_left 0 0 4 7 (-108883598559678) true = box27031_0_gram126_right := by decide +kernel

private def box27031_0_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram126_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_0_gram127_run0 : Option (Grid 12) := box27031_0_gram127_run0Rows.map Grid.ofRows
private theorem box27031_0_gram127_run0_eq : (box27031_0_gram126_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_0_gram127_run0 := by decide +kernel

private theorem box27031_0_gram127_run : box27031_0_gram126_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_0_gram127_run0 :=
  box27031_0_gram127_run0_eq

private def box27031_0_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram127_run0 0 0 0 10 (-60506952112073) false).map Grid.toRows)
private def box27031_0_gram127_left : Option (Grid 12) := box27031_0_gram127_leftRows.map Grid.ofRows
private theorem box27031_0_gram127_left_eq : splitChild? row27031Orientation.signs box27031_0_gram127_run0 0 0 0 10 (-60506952112073) false = box27031_0_gram127_left := by decide +kernel

private def box27031_0_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram127_run0 0 0 0 10 (-60506952112073) true).map Grid.toRows)
private def box27031_0_gram127_right : Option (Grid 12) := box27031_0_gram127_rightRows.map Grid.ofRows
private theorem box27031_0_gram127_right_eq : splitChild? row27031Orientation.signs box27031_0_gram127_run0 0 0 0 10 (-60506952112073) true = box27031_0_gram127_right := by decide +kernel

private theorem box27031_0_gram128_run : box27031_0_gram127_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram127_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram127_left

private def box27031_0_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram127_left 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box27031_0_gram128_left : Option (Grid 12) := box27031_0_gram128_leftRows.map Grid.ofRows
private theorem box27031_0_gram128_left_eq : splitChild? row27031Orientation.signs box27031_0_gram127_left 0 0 0 7 (61246738316794) false = box27031_0_gram128_left := by decide +kernel

private def box27031_0_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram127_left 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box27031_0_gram128_right : Option (Grid 12) := box27031_0_gram128_rightRows.map Grid.ofRows
private theorem box27031_0_gram128_right_eq : splitChild? row27031Orientation.signs box27031_0_gram127_left 0 0 0 7 (61246738316794) true = box27031_0_gram128_right := by decide +kernel

private theorem box27031_0_gram129_run : box27031_0_gram128_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram128_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram128_left

private def box27031_0_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram128_left 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram129_left : Option (Grid 12) := box27031_0_gram129_leftRows.map Grid.ofRows
private theorem box27031_0_gram129_left_eq : splitChild? row27031Orientation.signs box27031_0_gram128_left 0 0 4 7 (-156520458802562) false = box27031_0_gram129_left := by decide +kernel

private def box27031_0_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram128_left 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram129_right : Option (Grid 12) := box27031_0_gram129_rightRows.map Grid.ofRows
private theorem box27031_0_gram129_right_eq : splitChild? row27031Orientation.signs box27031_0_gram128_left 0 0 4 7 (-156520458802562) true = box27031_0_gram129_right := by decide +kernel

private def box27031_0_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram129_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_0_gram130_run0 : Option (Grid 12) := box27031_0_gram130_run0Rows.map Grid.ofRows
private theorem box27031_0_gram130_run0_eq : (box27031_0_gram129_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_0_gram130_run0 := by decide +kernel

private theorem box27031_0_gram130_run : box27031_0_gram129_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_0_gram130_run0 :=
  box27031_0_gram130_run0_eq

private def box27031_0_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram130_run0 0 0 0 10 (-84448679934302) false).map Grid.toRows)
private def box27031_0_gram130_left : Option (Grid 12) := box27031_0_gram130_leftRows.map Grid.ofRows
private theorem box27031_0_gram130_left_eq : splitChild? row27031Orientation.signs box27031_0_gram130_run0 0 0 0 10 (-84448679934302) false = box27031_0_gram130_left := by decide +kernel

private def box27031_0_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram130_run0 0 0 0 10 (-84448679934302) true).map Grid.toRows)
private def box27031_0_gram130_right : Option (Grid 12) := box27031_0_gram130_rightRows.map Grid.ofRows
private theorem box27031_0_gram130_right_eq : splitChild? row27031Orientation.signs box27031_0_gram130_run0 0 0 0 10 (-84448679934302) true = box27031_0_gram130_right := by decide +kernel

private theorem box27031_0_gram131_run : box27031_0_gram130_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram130_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram130_left

private def box27031_0_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram130_left 0 0 0 7 (37428308195352) false).map Grid.toRows)
private def box27031_0_gram131_left : Option (Grid 12) := box27031_0_gram131_leftRows.map Grid.ofRows
private theorem box27031_0_gram131_left_eq : splitChild? row27031Orientation.signs box27031_0_gram130_left 0 0 0 7 (37428308195352) false = box27031_0_gram131_left := by decide +kernel

private def box27031_0_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram130_left 0 0 0 7 (37428308195352) true).map Grid.toRows)
private def box27031_0_gram131_right : Option (Grid 12) := box27031_0_gram131_rightRows.map Grid.ofRows
private theorem box27031_0_gram131_right_eq : splitChild? row27031Orientation.signs box27031_0_gram130_left 0 0 0 7 (37428308195352) true = box27031_0_gram131_right := by decide +kernel

private theorem box27031_0_gram132_run : box27031_0_gram131_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram131_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram131_left

private def box27031_0_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram131_left 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram132_left : Option (Grid 12) := box27031_0_gram132_leftRows.map Grid.ofRows
private theorem box27031_0_gram132_left_eq : splitChild? row27031Orientation.signs box27031_0_gram131_left 0 0 4 7 (-180338888924004) false = box27031_0_gram132_left := by decide +kernel

private def box27031_0_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram131_left 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram132_right : Option (Grid 12) := box27031_0_gram132_rightRows.map Grid.ofRows
private theorem box27031_0_gram132_right_eq : splitChild? row27031Orientation.signs box27031_0_gram131_left 0 0 4 7 (-180338888924004) true = box27031_0_gram132_right := by decide +kernel

private def box27031_0_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram132_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_0_gram133_run0 : Option (Grid 12) := box27031_0_gram133_run0Rows.map Grid.ofRows
private theorem box27031_0_gram133_run0_eq : (box27031_0_gram132_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_0_gram133_run0 := by decide +kernel

private theorem box27031_0_gram133_run : box27031_0_gram132_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_0_gram133_run0 :=
  box27031_0_gram133_run0_eq

def box27031_0_gram133 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_0_gram133_checked : box27031_0_gram133.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram132_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram133_run (by decide +kernel)

private def box27031_0_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram132_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_0_gram134_run0 : Option (Grid 12) := box27031_0_gram134_run0Rows.map Grid.ofRows
private theorem box27031_0_gram134_run0_eq : (box27031_0_gram132_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_0_gram134_run0 := by decide +kernel

private theorem box27031_0_gram134_run : box27031_0_gram132_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_0_gram134_run0 :=
  box27031_0_gram134_run0_eq

def box27031_0_gram134 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_0_gram134_checked : box27031_0_gram134.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram132_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram134_run (by decide +kernel)

def box27031_0_gram132 : Tree 12 := .split 0 0x0 4 7 (-180338888924004) box27031_0_gram133 box27031_0_gram134
private theorem box27031_0_gram132_checked : box27031_0_gram132.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram131_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram132_run box27031_0_gram132_left_eq box27031_0_gram132_right_eq box27031_0_gram133_checked box27031_0_gram134_checked

private def box27031_0_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram131_right.bind (run row27031Orientation.signs 4 0x904190a791747140))).map Grid.toRows)
private def box27031_0_gram135_run0 : Option (Grid 12) := box27031_0_gram135_run0Rows.map Grid.ofRows
private theorem box27031_0_gram135_run0_eq : (box27031_0_gram131_right.bind (run row27031Orientation.signs 4 0x904190a791747140)) = box27031_0_gram135_run0 := by decide +kernel

private theorem box27031_0_gram135_run : box27031_0_gram131_right.bind (run row27031Orientation.signs 4 0x904190a791747140) = box27031_0_gram135_run0 :=
  box27031_0_gram135_run0_eq

private def box27031_0_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram135_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram135_left : Option (Grid 12) := box27031_0_gram135_leftRows.map Grid.ofRows
private theorem box27031_0_gram135_left_eq : splitChild? row27031Orientation.signs box27031_0_gram135_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram135_left := by decide +kernel

private def box27031_0_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram135_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram135_right : Option (Grid 12) := box27031_0_gram135_rightRows.map Grid.ofRows
private theorem box27031_0_gram135_right_eq : splitChild? row27031Orientation.signs box27031_0_gram135_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram135_right := by decide +kernel

private def box27031_0_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram135_left.bind (run row27031Orientation.signs 8 0x31909170934071407194917490747140))).map Grid.toRows)
private def box27031_0_gram136_run0 : Option (Grid 12) := box27031_0_gram136_run0Rows.map Grid.ofRows
private theorem box27031_0_gram136_run0_eq : (box27031_0_gram135_left.bind (run row27031Orientation.signs 8 0x31909170934071407194917490747140)) = box27031_0_gram136_run0 := by decide +kernel

private theorem box27031_0_gram136_run : box27031_0_gram135_left.bind (run row27031Orientation.signs 8 0x31909170934071407194917490747140) = box27031_0_gram136_run0 :=
  box27031_0_gram136_run0_eq

def box27031_0_gram136 : Tree 12 := .close 8 0x31909170934071407194917490747140
private theorem box27031_0_gram136_checked : box27031_0_gram136.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram135_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram136_run (by decide +kernel)

private def box27031_0_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram135_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_0_gram137_run0 : Option (Grid 12) := box27031_0_gram137_run0Rows.map Grid.ofRows
private theorem box27031_0_gram137_run0_eq : (box27031_0_gram135_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_0_gram137_run0 := by decide +kernel

private theorem box27031_0_gram137_run : box27031_0_gram135_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_0_gram137_run0 :=
  box27031_0_gram137_run0_eq

def box27031_0_gram137 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_0_gram137_checked : box27031_0_gram137.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram135_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram137_run (by decide +kernel)

def box27031_0_gram135 : Tree 12 := .split 4 0x904190a791747140 4 7 (-180338888924004) box27031_0_gram136 box27031_0_gram137
private theorem box27031_0_gram135_checked : box27031_0_gram135.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram131_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram135_run box27031_0_gram135_left_eq box27031_0_gram135_right_eq box27031_0_gram136_checked box27031_0_gram137_checked

def box27031_0_gram131 : Tree 12 := .split 0 0x0 0 7 (37428308195352) box27031_0_gram132 box27031_0_gram135
private theorem box27031_0_gram131_checked : box27031_0_gram131.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram130_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram131_run box27031_0_gram131_left_eq box27031_0_gram131_right_eq box27031_0_gram132_checked box27031_0_gram135_checked

private def box27031_0_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram130_right.bind (run row27031Orientation.signs 2 0x90a7a430))).map Grid.toRows)
private def box27031_0_gram138_run0 : Option (Grid 12) := box27031_0_gram138_run0Rows.map Grid.ofRows
private theorem box27031_0_gram138_run0_eq : (box27031_0_gram130_right.bind (run row27031Orientation.signs 2 0x90a7a430)) = box27031_0_gram138_run0 := by decide +kernel

private theorem box27031_0_gram138_run : box27031_0_gram130_right.bind (run row27031Orientation.signs 2 0x90a7a430) = box27031_0_gram138_run0 :=
  box27031_0_gram138_run0_eq

private def box27031_0_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram138_run0 0 0 0 7 (37428308195352) false).map Grid.toRows)
private def box27031_0_gram138_left : Option (Grid 12) := box27031_0_gram138_leftRows.map Grid.ofRows
private theorem box27031_0_gram138_left_eq : splitChild? row27031Orientation.signs box27031_0_gram138_run0 0 0 0 7 (37428308195352) false = box27031_0_gram138_left := by decide +kernel

private def box27031_0_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram138_run0 0 0 0 7 (37428308195352) true).map Grid.toRows)
private def box27031_0_gram138_right : Option (Grid 12) := box27031_0_gram138_rightRows.map Grid.ofRows
private theorem box27031_0_gram138_right_eq : splitChild? row27031Orientation.signs box27031_0_gram138_run0 0 0 0 7 (37428308195352) true = box27031_0_gram138_right := by decide +kernel

private def box27031_0_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram138_left.bind (run row27031Orientation.signs 3 0xa07474a0a470))).map Grid.toRows)
private def box27031_0_gram139_run0 : Option (Grid 12) := box27031_0_gram139_run0Rows.map Grid.ofRows
private theorem box27031_0_gram139_run0_eq : (box27031_0_gram138_left.bind (run row27031Orientation.signs 3 0xa07474a0a470)) = box27031_0_gram139_run0 := by decide +kernel

private theorem box27031_0_gram139_run : box27031_0_gram138_left.bind (run row27031Orientation.signs 3 0xa07474a0a470) = box27031_0_gram139_run0 :=
  box27031_0_gram139_run0_eq

def box27031_0_gram139 : Tree 12 := .close 3 0xa07474a0a470
private theorem box27031_0_gram139_checked : box27031_0_gram139.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram138_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram139_run (by decide +kernel)

private def box27031_0_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram138_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470))).map Grid.toRows)
private def box27031_0_gram140_run0 : Option (Grid 12) := box27031_0_gram140_run0Rows.map Grid.ofRows
private theorem box27031_0_gram140_run0_eq : (box27031_0_gram138_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470)) = box27031_0_gram140_run0 := by decide +kernel

private theorem box27031_0_gram140_run : box27031_0_gram138_right.bind (run row27031Orientation.signs 5 0x109790a4a97474a0a470) = box27031_0_gram140_run0 :=
  box27031_0_gram140_run0_eq

def box27031_0_gram140 : Tree 12 := .close 5 0x109790a4a97474a0a470
private theorem box27031_0_gram140_checked : box27031_0_gram140.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram138_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram140_run (by decide +kernel)

def box27031_0_gram138 : Tree 12 := .split 2 0x90a7a430 0 7 (37428308195352) box27031_0_gram139 box27031_0_gram140
private theorem box27031_0_gram138_checked : box27031_0_gram138.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram130_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram138_run box27031_0_gram138_left_eq box27031_0_gram138_right_eq box27031_0_gram139_checked box27031_0_gram140_checked

def box27031_0_gram130 : Tree 12 := .split 2 0xa4977194 0 10 (-84448679934302) box27031_0_gram131 box27031_0_gram138
private theorem box27031_0_gram130_checked : box27031_0_gram130.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram129_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram130_run box27031_0_gram130_left_eq box27031_0_gram130_right_eq box27031_0_gram131_checked box27031_0_gram138_checked

private theorem box27031_0_gram141_run : box27031_0_gram129_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram129_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram129_right

private def box27031_0_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram129_right 0 0 0 10 (-84448679934302) false).map Grid.toRows)
private def box27031_0_gram141_left : Option (Grid 12) := box27031_0_gram141_leftRows.map Grid.ofRows
private theorem box27031_0_gram141_left_eq : splitChild? row27031Orientation.signs box27031_0_gram129_right 0 0 0 10 (-84448679934302) false = box27031_0_gram141_left := by decide +kernel

private def box27031_0_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram129_right 0 0 0 10 (-84448679934302) true).map Grid.toRows)
private def box27031_0_gram141_right : Option (Grid 12) := box27031_0_gram141_rightRows.map Grid.ofRows
private theorem box27031_0_gram141_right_eq : splitChild? row27031Orientation.signs box27031_0_gram129_right 0 0 0 10 (-84448679934302) true = box27031_0_gram141_right := by decide +kernel

private def box27031_0_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram141_left.bind (run row27031Orientation.signs 32 0x80a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a7804187a084708041847087a080a787a080a787a0))).map Grid.toRows)
private def box27031_0_gram142_run0 : Option (Grid 12) := box27031_0_gram142_run0Rows.map Grid.ofRows
private theorem box27031_0_gram142_run0_eq : (box27031_0_gram141_left.bind (run row27031Orientation.signs 32 0x80a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a7804187a084708041847087a080a787a080a787a0)) = box27031_0_gram142_run0 := by decide +kernel

private def box27031_0_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram142_run0.bind (run row27031Orientation.signs 6 0x80a7804187a0847080a78041))).map Grid.toRows)
private def box27031_0_gram142_run32 : Option (Grid 12) := box27031_0_gram142_run32Rows.map Grid.ofRows
private theorem box27031_0_gram142_run32_eq : (box27031_0_gram142_run0.bind (run row27031Orientation.signs 6 0x80a7804187a0847080a78041)) = box27031_0_gram142_run32 := by decide +kernel

private theorem box27031_0_gram142_run : box27031_0_gram141_left.bind (run row27031Orientation.signs 38 0x80a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a7804187a084708041847087a080a787a080a787a0) = box27031_0_gram142_run32 :=
  run_from_eq row27031Orientation.signs 32 6 0x80a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a7804187a084708041847087a080a787a080a787a0 box27031_0_gram142_run0_eq (box27031_0_gram142_run32_eq)

private def box27031_0_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram142_run32 0 0 0 7 (37428308195352) false).map Grid.toRows)
private def box27031_0_gram142_left : Option (Grid 12) := box27031_0_gram142_leftRows.map Grid.ofRows
private theorem box27031_0_gram142_left_eq : splitChild? row27031Orientation.signs box27031_0_gram142_run32 0 0 0 7 (37428308195352) false = box27031_0_gram142_left := by decide +kernel

private def box27031_0_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram142_run32 0 0 0 7 (37428308195352) true).map Grid.toRows)
private def box27031_0_gram142_right : Option (Grid 12) := box27031_0_gram142_rightRows.map Grid.ofRows
private theorem box27031_0_gram142_right_eq : splitChild? row27031Orientation.signs box27031_0_gram142_run32 0 0 0 7 (37428308195352) true = box27031_0_gram142_right := by decide +kernel

private def box27031_0_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram142_left.bind (run row27031Orientation.signs 8 0x87a08740843080a78043804187a08470))).map Grid.toRows)
private def box27031_0_gram143_run0 : Option (Grid 12) := box27031_0_gram143_run0Rows.map Grid.ofRows
private theorem box27031_0_gram143_run0_eq : (box27031_0_gram142_left.bind (run row27031Orientation.signs 8 0x87a08740843080a78043804187a08470)) = box27031_0_gram143_run0 := by decide +kernel

private theorem box27031_0_gram143_run : box27031_0_gram142_left.bind (run row27031Orientation.signs 8 0x87a08740843080a78043804187a08470) = box27031_0_gram143_run0 :=
  box27031_0_gram143_run0_eq

def box27031_0_gram143 : Tree 12 := .close 8 0x87a08740843080a78043804187a08470
private theorem box27031_0_gram143_checked : box27031_0_gram143.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram142_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram143_run (by decide +kernel)

private def box27031_0_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram142_right.bind (run row27031Orientation.signs 11 0x8074804387a08470843080a780438470804187a08470))).map Grid.toRows)
private def box27031_0_gram144_run0 : Option (Grid 12) := box27031_0_gram144_run0Rows.map Grid.ofRows
private theorem box27031_0_gram144_run0_eq : (box27031_0_gram142_right.bind (run row27031Orientation.signs 11 0x8074804387a08470843080a780438470804187a08470)) = box27031_0_gram144_run0 := by decide +kernel

private theorem box27031_0_gram144_run : box27031_0_gram142_right.bind (run row27031Orientation.signs 11 0x8074804387a08470843080a780438470804187a08470) = box27031_0_gram144_run0 :=
  box27031_0_gram144_run0_eq

def box27031_0_gram144 : Tree 12 := .close 11 0x8074804387a08470843080a780438470804187a08470
private theorem box27031_0_gram144_checked : box27031_0_gram144.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram142_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram144_run (by decide +kernel)

def box27031_0_gram142 : Tree 12 := .split 38 0x80a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a0847080a7804187a08470804187a0847080a7804187a084708041847087a080a787a080a787a0 0 7 (37428308195352) box27031_0_gram143 box27031_0_gram144
private theorem box27031_0_gram142_checked : box27031_0_gram142.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram141_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram142_run box27031_0_gram142_left_eq box27031_0_gram142_right_eq box27031_0_gram143_checked box27031_0_gram144_checked

private def box27031_0_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram141_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_0_gram145_run0 : Option (Grid 12) := box27031_0_gram145_run0Rows.map Grid.ofRows
private theorem box27031_0_gram145_run0_eq : (box27031_0_gram141_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_0_gram145_run0 := by decide +kernel

private theorem box27031_0_gram145_run : box27031_0_gram141_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_0_gram145_run0 :=
  box27031_0_gram145_run0_eq

private def box27031_0_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram145_run0 0 0 0 7 (37428308195352) false).map Grid.toRows)
private def box27031_0_gram145_left : Option (Grid 12) := box27031_0_gram145_leftRows.map Grid.ofRows
private theorem box27031_0_gram145_left_eq : splitChild? row27031Orientation.signs box27031_0_gram145_run0 0 0 0 7 (37428308195352) false = box27031_0_gram145_left := by decide +kernel

private def box27031_0_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram145_run0 0 0 0 7 (37428308195352) true).map Grid.toRows)
private def box27031_0_gram145_right : Option (Grid 12) := box27031_0_gram145_rightRows.map Grid.ofRows
private theorem box27031_0_gram145_right_eq : splitChild? row27031Orientation.signs box27031_0_gram145_run0 0 0 0 7 (37428308195352) true = box27031_0_gram145_right := by decide +kernel

private def box27031_0_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram145_left.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_0_gram146_run0 : Option (Grid 12) := box27031_0_gram146_run0Rows.map Grid.ofRows
private theorem box27031_0_gram146_run0_eq : (box27031_0_gram145_left.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_0_gram146_run0 := by decide +kernel

private theorem box27031_0_gram146_run : box27031_0_gram145_left.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_0_gram146_run0 :=
  box27031_0_gram146_run0_eq

def box27031_0_gram146 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_0_gram146_checked : box27031_0_gram146.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram145_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram146_run (by decide +kernel)

private def box27031_0_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram145_right.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_0_gram147_run0 : Option (Grid 12) := box27031_0_gram147_run0Rows.map Grid.ofRows
private theorem box27031_0_gram147_run0_eq : (box27031_0_gram145_right.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_0_gram147_run0 := by decide +kernel

private theorem box27031_0_gram147_run : box27031_0_gram145_right.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_0_gram147_run0 :=
  box27031_0_gram147_run0_eq

def box27031_0_gram147 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_0_gram147_checked : box27031_0_gram147.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram145_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram147_run (by decide +kernel)

def box27031_0_gram145 : Tree 12 := .split 1 0xa430 0 7 (37428308195352) box27031_0_gram146 box27031_0_gram147
private theorem box27031_0_gram145_checked : box27031_0_gram145.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram141_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram145_run box27031_0_gram145_left_eq box27031_0_gram145_right_eq box27031_0_gram146_checked box27031_0_gram147_checked

def box27031_0_gram141 : Tree 12 := .split 0 0x0 0 10 (-84448679934302) box27031_0_gram142 box27031_0_gram145
private theorem box27031_0_gram141_checked : box27031_0_gram141.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram129_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram141_run box27031_0_gram141_left_eq box27031_0_gram141_right_eq box27031_0_gram142_checked box27031_0_gram145_checked

def box27031_0_gram129 : Tree 12 := .split 0 0x0 4 7 (-156520458802562) box27031_0_gram130 box27031_0_gram141
private theorem box27031_0_gram129_checked : box27031_0_gram129.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram128_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram129_run box27031_0_gram129_left_eq box27031_0_gram129_right_eq box27031_0_gram130_checked box27031_0_gram141_checked

private theorem box27031_0_gram148_run : box27031_0_gram128_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram128_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram128_right

private def box27031_0_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram128_right 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram148_left : Option (Grid 12) := box27031_0_gram148_leftRows.map Grid.ofRows
private theorem box27031_0_gram148_left_eq : splitChild? row27031Orientation.signs box27031_0_gram128_right 0 0 4 7 (-156520458802562) false = box27031_0_gram148_left := by decide +kernel

private def box27031_0_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram128_right 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram148_right : Option (Grid 12) := box27031_0_gram148_rightRows.map Grid.ofRows
private theorem box27031_0_gram148_right_eq : splitChild? row27031Orientation.signs box27031_0_gram128_right 0 0 4 7 (-156520458802562) true = box27031_0_gram148_right := by decide +kernel

private def box27031_0_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram148_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_0_gram149_run0 : Option (Grid 12) := box27031_0_gram149_run0Rows.map Grid.ofRows
private theorem box27031_0_gram149_run0_eq : (box27031_0_gram148_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_0_gram149_run0 := by decide +kernel

private theorem box27031_0_gram149_run : box27031_0_gram148_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_0_gram149_run0 :=
  box27031_0_gram149_run0_eq

private def box27031_0_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram149_run0 0 0 0 10 (-84448679934302) false).map Grid.toRows)
private def box27031_0_gram149_left : Option (Grid 12) := box27031_0_gram149_leftRows.map Grid.ofRows
private theorem box27031_0_gram149_left_eq : splitChild? row27031Orientation.signs box27031_0_gram149_run0 0 0 0 10 (-84448679934302) false = box27031_0_gram149_left := by decide +kernel

private def box27031_0_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram149_run0 0 0 0 10 (-84448679934302) true).map Grid.toRows)
private def box27031_0_gram149_right : Option (Grid 12) := box27031_0_gram149_rightRows.map Grid.ofRows
private theorem box27031_0_gram149_right_eq : splitChild? row27031Orientation.signs box27031_0_gram149_run0 0 0 0 10 (-84448679934302) true = box27031_0_gram149_right := by decide +kernel

private def box27031_0_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram149_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_0_gram150_run0 : Option (Grid 12) := box27031_0_gram150_run0Rows.map Grid.ofRows
private theorem box27031_0_gram150_run0_eq : (box27031_0_gram149_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_0_gram150_run0 := by decide +kernel

private theorem box27031_0_gram150_run : box27031_0_gram149_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_0_gram150_run0 :=
  box27031_0_gram150_run0_eq

private def box27031_0_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram150_run0 0 0 0 7 (85065168438236) false).map Grid.toRows)
private def box27031_0_gram150_left : Option (Grid 12) := box27031_0_gram150_leftRows.map Grid.ofRows
private theorem box27031_0_gram150_left_eq : splitChild? row27031Orientation.signs box27031_0_gram150_run0 0 0 0 7 (85065168438236) false = box27031_0_gram150_left := by decide +kernel

private def box27031_0_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram150_run0 0 0 0 7 (85065168438236) true).map Grid.toRows)
private def box27031_0_gram150_right : Option (Grid 12) := box27031_0_gram150_rightRows.map Grid.ofRows
private theorem box27031_0_gram150_right_eq : splitChild? row27031Orientation.signs box27031_0_gram150_run0 0 0 0 7 (85065168438236) true = box27031_0_gram150_right := by decide +kernel

private theorem box27031_0_gram151_run : box27031_0_gram150_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram150_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram150_left

private def box27031_0_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram150_left 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram151_left : Option (Grid 12) := box27031_0_gram151_leftRows.map Grid.ofRows
private theorem box27031_0_gram151_left_eq : splitChild? row27031Orientation.signs box27031_0_gram150_left 0 0 4 7 (-180338888924004) false = box27031_0_gram151_left := by decide +kernel

private def box27031_0_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram150_left 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram151_right : Option (Grid 12) := box27031_0_gram151_rightRows.map Grid.ofRows
private theorem box27031_0_gram151_right_eq : splitChild? row27031Orientation.signs box27031_0_gram150_left 0 0 4 7 (-180338888924004) true = box27031_0_gram151_right := by decide +kernel

private def box27031_0_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram151_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_0_gram152_run0 : Option (Grid 12) := box27031_0_gram152_run0Rows.map Grid.ofRows
private theorem box27031_0_gram152_run0_eq : (box27031_0_gram151_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_0_gram152_run0 := by decide +kernel

private theorem box27031_0_gram152_run : box27031_0_gram151_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_0_gram152_run0 :=
  box27031_0_gram152_run0_eq

def box27031_0_gram152 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_0_gram152_checked : box27031_0_gram152.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram151_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram152_run (by decide +kernel)

private def box27031_0_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram151_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_0_gram153_run0 : Option (Grid 12) := box27031_0_gram153_run0Rows.map Grid.ofRows
private theorem box27031_0_gram153_run0_eq : (box27031_0_gram151_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_0_gram153_run0 := by decide +kernel

private theorem box27031_0_gram153_run : box27031_0_gram151_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_0_gram153_run0 :=
  box27031_0_gram153_run0_eq

def box27031_0_gram153 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_0_gram153_checked : box27031_0_gram153.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram151_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram153_run (by decide +kernel)

def box27031_0_gram151 : Tree 12 := .split 0 0x0 4 7 (-180338888924004) box27031_0_gram152 box27031_0_gram153
private theorem box27031_0_gram151_checked : box27031_0_gram151.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram150_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram151_run box27031_0_gram151_left_eq box27031_0_gram151_right_eq box27031_0_gram152_checked box27031_0_gram153_checked

private def box27031_0_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram150_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_0_gram154_run0 : Option (Grid 12) := box27031_0_gram154_run0Rows.map Grid.ofRows
private theorem box27031_0_gram154_run0_eq : (box27031_0_gram150_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_0_gram154_run0 := by decide +kernel

private theorem box27031_0_gram154_run : box27031_0_gram150_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_0_gram154_run0 :=
  box27031_0_gram154_run0_eq

private def box27031_0_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram154_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram154_left : Option (Grid 12) := box27031_0_gram154_leftRows.map Grid.ofRows
private theorem box27031_0_gram154_left_eq : splitChild? row27031Orientation.signs box27031_0_gram154_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram154_left := by decide +kernel

private def box27031_0_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram154_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram154_right : Option (Grid 12) := box27031_0_gram154_rightRows.map Grid.ofRows
private theorem box27031_0_gram154_right_eq : splitChild? row27031Orientation.signs box27031_0_gram154_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram154_right := by decide +kernel

private def box27031_0_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram154_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719341904121309174734173a032a0a3407140a4977194))).map Grid.toRows)
private def box27031_0_gram155_run0 : Option (Grid 12) := box27031_0_gram155_run0Rows.map Grid.ofRows
private theorem box27031_0_gram155_run0_eq : (box27031_0_gram154_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719341904121309174734173a032a0a3407140a4977194)) = box27031_0_gram155_run0 := by decide +kernel

private theorem box27031_0_gram155_run : box27031_0_gram154_left.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719341904121309174734173a032a0a3407140a4977194) = box27031_0_gram155_run0 :=
  box27031_0_gram155_run0_eq

def box27031_0_gram155 : Tree 12 := .close 16 0x90439372907292a1a9719341904121309174734173a032a0a3407140a4977194
private theorem box27031_0_gram155_checked : box27031_0_gram155.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram154_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram155_run (by decide +kernel)

private def box27031_0_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram154_right.bind (run row27031Orientation.signs 3 0xa074a4717140))).map Grid.toRows)
private def box27031_0_gram156_run0 : Option (Grid 12) := box27031_0_gram156_run0Rows.map Grid.ofRows
private theorem box27031_0_gram156_run0_eq : (box27031_0_gram154_right.bind (run row27031Orientation.signs 3 0xa074a4717140)) = box27031_0_gram156_run0 := by decide +kernel

private theorem box27031_0_gram156_run : box27031_0_gram154_right.bind (run row27031Orientation.signs 3 0xa074a4717140) = box27031_0_gram156_run0 :=
  box27031_0_gram156_run0_eq

def box27031_0_gram156 : Tree 12 := .close 3 0xa074a4717140
private theorem box27031_0_gram156_checked : box27031_0_gram156.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram154_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram156_run (by decide +kernel)

def box27031_0_gram154 : Tree 12 := .split 1 0xa270 4 7 (-180338888924004) box27031_0_gram155 box27031_0_gram156
private theorem box27031_0_gram154_checked : box27031_0_gram154.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram150_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram154_run box27031_0_gram154_left_eq box27031_0_gram154_right_eq box27031_0_gram155_checked box27031_0_gram156_checked

def box27031_0_gram150 : Tree 12 := .split 1 0xa130 0 7 (85065168438236) box27031_0_gram151 box27031_0_gram154
private theorem box27031_0_gram150_checked : box27031_0_gram150.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram149_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram150_run box27031_0_gram150_left_eq box27031_0_gram150_right_eq box27031_0_gram151_checked box27031_0_gram154_checked

private def box27031_0_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram149_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_0_gram157_run0 : Option (Grid 12) := box27031_0_gram157_run0Rows.map Grid.ofRows
private theorem box27031_0_gram157_run0_eq : (box27031_0_gram149_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_0_gram157_run0 := by decide +kernel

private theorem box27031_0_gram157_run : box27031_0_gram149_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_0_gram157_run0 :=
  box27031_0_gram157_run0_eq

private def box27031_0_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram157_run0 0 0 0 7 (85065168438236) false).map Grid.toRows)
private def box27031_0_gram157_left : Option (Grid 12) := box27031_0_gram157_leftRows.map Grid.ofRows
private theorem box27031_0_gram157_left_eq : splitChild? row27031Orientation.signs box27031_0_gram157_run0 0 0 0 7 (85065168438236) false = box27031_0_gram157_left := by decide +kernel

private def box27031_0_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram157_run0 0 0 0 7 (85065168438236) true).map Grid.toRows)
private def box27031_0_gram157_right : Option (Grid 12) := box27031_0_gram157_rightRows.map Grid.ofRows
private theorem box27031_0_gram157_right_eq : splitChild? row27031Orientation.signs box27031_0_gram157_run0 0 0 0 7 (85065168438236) true = box27031_0_gram157_right := by decide +kernel

private def box27031_0_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram157_left.bind (run row27031Orientation.signs 4 0x904190a791747140))).map Grid.toRows)
private def box27031_0_gram158_run0 : Option (Grid 12) := box27031_0_gram158_run0Rows.map Grid.ofRows
private theorem box27031_0_gram158_run0_eq : (box27031_0_gram157_left.bind (run row27031Orientation.signs 4 0x904190a791747140)) = box27031_0_gram158_run0 := by decide +kernel

private theorem box27031_0_gram158_run : box27031_0_gram157_left.bind (run row27031Orientation.signs 4 0x904190a791747140) = box27031_0_gram158_run0 :=
  box27031_0_gram158_run0_eq

private def box27031_0_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram158_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram158_left : Option (Grid 12) := box27031_0_gram158_leftRows.map Grid.ofRows
private theorem box27031_0_gram158_left_eq : splitChild? row27031Orientation.signs box27031_0_gram158_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram158_left := by decide +kernel

private def box27031_0_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram158_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram158_right : Option (Grid 12) := box27031_0_gram158_rightRows.map Grid.ofRows
private theorem box27031_0_gram158_right_eq : splitChild? row27031Orientation.signs box27031_0_gram158_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram158_right := by decide +kernel

private def box27031_0_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram158_left.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_0_gram159_run0 : Option (Grid 12) := box27031_0_gram159_run0Rows.map Grid.ofRows
private theorem box27031_0_gram159_run0_eq : (box27031_0_gram158_left.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_0_gram159_run0 := by decide +kernel

private theorem box27031_0_gram159_run : box27031_0_gram158_left.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_0_gram159_run0 :=
  box27031_0_gram159_run0_eq

def box27031_0_gram159 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_0_gram159_checked : box27031_0_gram159.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram158_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram159_run (by decide +kernel)

private def box27031_0_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram158_right.bind (run row27031Orientation.signs 1 0xa470))).map Grid.toRows)
private def box27031_0_gram160_run0 : Option (Grid 12) := box27031_0_gram160_run0Rows.map Grid.ofRows
private theorem box27031_0_gram160_run0_eq : (box27031_0_gram158_right.bind (run row27031Orientation.signs 1 0xa470)) = box27031_0_gram160_run0 := by decide +kernel

private theorem box27031_0_gram160_run : box27031_0_gram158_right.bind (run row27031Orientation.signs 1 0xa470) = box27031_0_gram160_run0 :=
  box27031_0_gram160_run0_eq

def box27031_0_gram160 : Tree 12 := .close 1 0xa470
private theorem box27031_0_gram160_checked : box27031_0_gram160.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram158_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram160_run (by decide +kernel)

def box27031_0_gram158 : Tree 12 := .split 4 0x904190a791747140 4 7 (-180338888924004) box27031_0_gram159 box27031_0_gram160
private theorem box27031_0_gram158_checked : box27031_0_gram158.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram157_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram158_run box27031_0_gram158_left_eq box27031_0_gram158_right_eq box27031_0_gram159_checked box27031_0_gram160_checked

private def box27031_0_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram157_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_0_gram161_run0 : Option (Grid 12) := box27031_0_gram161_run0Rows.map Grid.ofRows
private theorem box27031_0_gram161_run0_eq : (box27031_0_gram157_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_0_gram161_run0 := by decide +kernel

private theorem box27031_0_gram161_run : box27031_0_gram157_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_0_gram161_run0 :=
  box27031_0_gram161_run0_eq

private def box27031_0_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram161_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram161_left : Option (Grid 12) := box27031_0_gram161_leftRows.map Grid.ofRows
private theorem box27031_0_gram161_left_eq : splitChild? row27031Orientation.signs box27031_0_gram161_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram161_left := by decide +kernel

private def box27031_0_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram161_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram161_right : Option (Grid 12) := box27031_0_gram161_rightRows.map Grid.ofRows
private theorem box27031_0_gram161_right_eq : splitChild? row27031Orientation.signs box27031_0_gram161_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram161_right := by decide +kernel

private def box27031_0_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram161_left.bind (run row27031Orientation.signs 4 0xa974a940a497a470))).map Grid.toRows)
private def box27031_0_gram162_run0 : Option (Grid 12) := box27031_0_gram162_run0Rows.map Grid.ofRows
private theorem box27031_0_gram162_run0_eq : (box27031_0_gram161_left.bind (run row27031Orientation.signs 4 0xa974a940a497a470)) = box27031_0_gram162_run0 := by decide +kernel

private theorem box27031_0_gram162_run : box27031_0_gram161_left.bind (run row27031Orientation.signs 4 0xa974a940a497a470) = box27031_0_gram162_run0 :=
  box27031_0_gram162_run0_eq

def box27031_0_gram162 : Tree 12 := .close 4 0xa974a940a497a470
private theorem box27031_0_gram162_checked : box27031_0_gram162.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram161_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram162_run (by decide +kernel)

private def box27031_0_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram161_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470))).map Grid.toRows)
private def box27031_0_gram163_run0 : Option (Grid 12) := box27031_0_gram163_run0Rows.map Grid.ofRows
private theorem box27031_0_gram163_run0_eq : (box27031_0_gram161_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470)) = box27031_0_gram163_run0 := by decide +kernel

private theorem box27031_0_gram163_run : box27031_0_gram161_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470) = box27031_0_gram163_run0 :=
  box27031_0_gram163_run0_eq

def box27031_0_gram163 : Tree 12 := .close 4 0xa974a94242a0a470
private theorem box27031_0_gram163_checked : box27031_0_gram163.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram161_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram163_run (by decide +kernel)

def box27031_0_gram161 : Tree 12 := .split 2 0x90a7a270 4 7 (-180338888924004) box27031_0_gram162 box27031_0_gram163
private theorem box27031_0_gram161_checked : box27031_0_gram161.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram157_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram161_run box27031_0_gram161_left_eq box27031_0_gram161_right_eq box27031_0_gram162_checked box27031_0_gram163_checked

def box27031_0_gram157 : Tree 12 := .split 1 0xa430 0 7 (85065168438236) box27031_0_gram158 box27031_0_gram161
private theorem box27031_0_gram157_checked : box27031_0_gram157.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram149_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram157_run box27031_0_gram157_left_eq box27031_0_gram157_right_eq box27031_0_gram158_checked box27031_0_gram161_checked

def box27031_0_gram149 : Tree 12 := .split 2 0xa4977194 0 10 (-84448679934302) box27031_0_gram150 box27031_0_gram157
private theorem box27031_0_gram149_checked : box27031_0_gram149.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram148_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram149_run box27031_0_gram149_left_eq box27031_0_gram149_right_eq box27031_0_gram150_checked box27031_0_gram157_checked

private theorem box27031_0_gram164_run : box27031_0_gram148_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram148_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram148_right

private def box27031_0_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram148_right 0 0 0 10 (-84448679934302) false).map Grid.toRows)
private def box27031_0_gram164_left : Option (Grid 12) := box27031_0_gram164_leftRows.map Grid.ofRows
private theorem box27031_0_gram164_left_eq : splitChild? row27031Orientation.signs box27031_0_gram148_right 0 0 0 10 (-84448679934302) false = box27031_0_gram164_left := by decide +kernel

private def box27031_0_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram148_right 0 0 0 10 (-84448679934302) true).map Grid.toRows)
private def box27031_0_gram164_right : Option (Grid 12) := box27031_0_gram164_rightRows.map Grid.ofRows
private theorem box27031_0_gram164_right_eq : splitChild? row27031Orientation.signs box27031_0_gram148_right 0 0 0 10 (-84448679934302) true = box27031_0_gram164_right := by decide +kernel

private def box27031_0_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram164_left.bind (run row27031Orientation.signs 4 0x213032a0a270a340))).map Grid.toRows)
private def box27031_0_gram165_run0 : Option (Grid 12) := box27031_0_gram165_run0Rows.map Grid.ofRows
private theorem box27031_0_gram165_run0_eq : (box27031_0_gram164_left.bind (run row27031Orientation.signs 4 0x213032a0a270a340)) = box27031_0_gram165_run0 := by decide +kernel

private theorem box27031_0_gram165_run : box27031_0_gram164_left.bind (run row27031Orientation.signs 4 0x213032a0a270a340) = box27031_0_gram165_run0 :=
  box27031_0_gram165_run0_eq

private def box27031_0_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram165_run0 0 0 0 7 (85065168438236) false).map Grid.toRows)
private def box27031_0_gram165_left : Option (Grid 12) := box27031_0_gram165_leftRows.map Grid.ofRows
private theorem box27031_0_gram165_left_eq : splitChild? row27031Orientation.signs box27031_0_gram165_run0 0 0 0 7 (85065168438236) false = box27031_0_gram165_left := by decide +kernel

private def box27031_0_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram165_run0 0 0 0 7 (85065168438236) true).map Grid.toRows)
private def box27031_0_gram165_right : Option (Grid 12) := box27031_0_gram165_rightRows.map Grid.ofRows
private theorem box27031_0_gram165_right_eq : splitChild? row27031Orientation.signs box27031_0_gram165_run0 0 0 0 7 (85065168438236) true = box27031_0_gram165_right := by decide +kernel

private def box27031_0_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram165_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270))).map Grid.toRows)
private def box27031_0_gram166_run0 : Option (Grid 12) := box27031_0_gram166_run0Rows.map Grid.ofRows
private theorem box27031_0_gram166_run0_eq : (box27031_0_gram165_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270)) = box27031_0_gram166_run0 := by decide +kernel

private theorem box27031_0_gram166_run : box27031_0_gram165_left.bind (run row27031Orientation.signs 5 0x42a0423132a0a2704270) = box27031_0_gram166_run0 :=
  box27031_0_gram166_run0_eq

private def box27031_0_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram166_run0 0 0 4 7 (-132702028681120) false).map Grid.toRows)
private def box27031_0_gram166_left : Option (Grid 12) := box27031_0_gram166_leftRows.map Grid.ofRows
private theorem box27031_0_gram166_left_eq : splitChild? row27031Orientation.signs box27031_0_gram166_run0 0 0 4 7 (-132702028681120) false = box27031_0_gram166_left := by decide +kernel

private def box27031_0_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram166_run0 0 0 4 7 (-132702028681120) true).map Grid.toRows)
private def box27031_0_gram166_right : Option (Grid 12) := box27031_0_gram166_rightRows.map Grid.ofRows
private theorem box27031_0_gram166_right_eq : splitChild? row27031Orientation.signs box27031_0_gram166_run0 0 0 4 7 (-132702028681120) true = box27031_0_gram166_right := by decide +kernel

private def box27031_0_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram166_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270))).map Grid.toRows)
private def box27031_0_gram167_run0 : Option (Grid 12) := box27031_0_gram167_run0Rows.map Grid.ofRows
private theorem box27031_0_gram167_run0_eq : (box27031_0_gram166_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270)) = box27031_0_gram167_run0 := by decide +kernel

private theorem box27031_0_gram167_run : box27031_0_gram166_left.bind (run row27031Orientation.signs 4 0x742042a7a4974270) = box27031_0_gram167_run0 :=
  box27031_0_gram167_run0_eq

def box27031_0_gram167 : Tree 12 := .close 4 0x742042a7a4974270
private theorem box27031_0_gram167_checked : box27031_0_gram167.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram166_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram167_run (by decide +kernel)

private def box27031_0_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram166_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_0_gram168_run0 : Option (Grid 12) := box27031_0_gram168_run0Rows.map Grid.ofRows
private theorem box27031_0_gram168_run0_eq : (box27031_0_gram166_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_0_gram168_run0 := by decide +kernel

private theorem box27031_0_gram168_run : box27031_0_gram166_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_0_gram168_run0 :=
  box27031_0_gram168_run0_eq

def box27031_0_gram168 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_0_gram168_checked : box27031_0_gram168.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram166_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram168_run (by decide +kernel)

def box27031_0_gram166 : Tree 12 := .split 5 0x42a0423132a0a2704270 4 7 (-132702028681120) box27031_0_gram167 box27031_0_gram168
private theorem box27031_0_gram166_checked : box27031_0_gram166.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram165_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram166_run box27031_0_gram166_left_eq box27031_0_gram166_right_eq box27031_0_gram167_checked box27031_0_gram168_checked

private def box27031_0_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram165_right.bind (run row27031Orientation.signs 8 0x90419174a130713090a7734071407320))).map Grid.toRows)
private def box27031_0_gram169_run0 : Option (Grid 12) := box27031_0_gram169_run0Rows.map Grid.ofRows
private theorem box27031_0_gram169_run0_eq : (box27031_0_gram165_right.bind (run row27031Orientation.signs 8 0x90419174a130713090a7734071407320)) = box27031_0_gram169_run0 := by decide +kernel

private theorem box27031_0_gram169_run : box27031_0_gram165_right.bind (run row27031Orientation.signs 8 0x90419174a130713090a7734071407320) = box27031_0_gram169_run0 :=
  box27031_0_gram169_run0_eq

private def box27031_0_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram169_run0 0 0 4 7 (-132702028681120) false).map Grid.toRows)
private def box27031_0_gram169_left : Option (Grid 12) := box27031_0_gram169_leftRows.map Grid.ofRows
private theorem box27031_0_gram169_left_eq : splitChild? row27031Orientation.signs box27031_0_gram169_run0 0 0 4 7 (-132702028681120) false = box27031_0_gram169_left := by decide +kernel

private def box27031_0_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram169_run0 0 0 4 7 (-132702028681120) true).map Grid.toRows)
private def box27031_0_gram169_right : Option (Grid 12) := box27031_0_gram169_rightRows.map Grid.ofRows
private theorem box27031_0_gram169_right_eq : splitChild? row27031Orientation.signs box27031_0_gram169_run0 0 0 4 7 (-132702028681120) true = box27031_0_gram169_right := by decide +kernel

private def box27031_0_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram169_left.bind (run row27031Orientation.signs 4 0x9140913093109074))).map Grid.toRows)
private def box27031_0_gram170_run0 : Option (Grid 12) := box27031_0_gram170_run0Rows.map Grid.ofRows
private theorem box27031_0_gram170_run0_eq : (box27031_0_gram169_left.bind (run row27031Orientation.signs 4 0x9140913093109074)) = box27031_0_gram170_run0 := by decide +kernel

private theorem box27031_0_gram170_run : box27031_0_gram169_left.bind (run row27031Orientation.signs 4 0x9140913093109074) = box27031_0_gram170_run0 :=
  box27031_0_gram170_run0_eq

def box27031_0_gram170 : Tree 12 := .close 4 0x9140913093109074
private theorem box27031_0_gram170_checked : box27031_0_gram170.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram169_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram170_run (by decide +kernel)

private def box27031_0_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram169_right.bind (run row27031Orientation.signs 3 0xa074a4717140))).map Grid.toRows)
private def box27031_0_gram171_run0 : Option (Grid 12) := box27031_0_gram171_run0Rows.map Grid.ofRows
private theorem box27031_0_gram171_run0_eq : (box27031_0_gram169_right.bind (run row27031Orientation.signs 3 0xa074a4717140)) = box27031_0_gram171_run0 := by decide +kernel

private theorem box27031_0_gram171_run : box27031_0_gram169_right.bind (run row27031Orientation.signs 3 0xa074a4717140) = box27031_0_gram171_run0 :=
  box27031_0_gram171_run0_eq

def box27031_0_gram171 : Tree 12 := .close 3 0xa074a4717140
private theorem box27031_0_gram171_checked : box27031_0_gram171.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram169_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram171_run (by decide +kernel)

def box27031_0_gram169 : Tree 12 := .split 8 0x90419174a130713090a7734071407320 4 7 (-132702028681120) box27031_0_gram170 box27031_0_gram171
private theorem box27031_0_gram169_checked : box27031_0_gram169.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram165_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram169_run box27031_0_gram169_left_eq box27031_0_gram169_right_eq box27031_0_gram170_checked box27031_0_gram171_checked

def box27031_0_gram165 : Tree 12 := .split 4 0x213032a0a270a340 0 7 (85065168438236) box27031_0_gram166 box27031_0_gram169
private theorem box27031_0_gram165_checked : box27031_0_gram165.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram164_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram165_run box27031_0_gram165_left_eq box27031_0_gram165_right_eq box27031_0_gram166_checked box27031_0_gram169_checked

private def box27031_0_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram164_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_0_gram172_run0 : Option (Grid 12) := box27031_0_gram172_run0Rows.map Grid.ofRows
private theorem box27031_0_gram172_run0_eq : (box27031_0_gram164_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_0_gram172_run0 := by decide +kernel

private theorem box27031_0_gram172_run : box27031_0_gram164_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_0_gram172_run0 :=
  box27031_0_gram172_run0_eq

private def box27031_0_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram172_run0 0 0 0 7 (85065168438236) false).map Grid.toRows)
private def box27031_0_gram172_left : Option (Grid 12) := box27031_0_gram172_leftRows.map Grid.ofRows
private theorem box27031_0_gram172_left_eq : splitChild? row27031Orientation.signs box27031_0_gram172_run0 0 0 0 7 (85065168438236) false = box27031_0_gram172_left := by decide +kernel

private def box27031_0_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram172_run0 0 0 0 7 (85065168438236) true).map Grid.toRows)
private def box27031_0_gram172_right : Option (Grid 12) := box27031_0_gram172_rightRows.map Grid.ofRows
private theorem box27031_0_gram172_right_eq : splitChild? row27031Orientation.signs box27031_0_gram172_run0 0 0 0 7 (85065168438236) true = box27031_0_gram172_right := by decide +kernel

private def box27031_0_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram172_left.bind (run row27031Orientation.signs 6 0x4297927474a042a0a470a270))).map Grid.toRows)
private def box27031_0_gram173_run0 : Option (Grid 12) := box27031_0_gram173_run0Rows.map Grid.ofRows
private theorem box27031_0_gram173_run0_eq : (box27031_0_gram172_left.bind (run row27031Orientation.signs 6 0x4297927474a042a0a470a270)) = box27031_0_gram173_run0 := by decide +kernel

private theorem box27031_0_gram173_run : box27031_0_gram172_left.bind (run row27031Orientation.signs 6 0x4297927474a042a0a470a270) = box27031_0_gram173_run0 :=
  box27031_0_gram173_run0_eq

def box27031_0_gram173 : Tree 12 := .close 6 0x4297927474a042a0a470a270
private theorem box27031_0_gram173_checked : box27031_0_gram173.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram172_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram173_run (by decide +kernel)

private def box27031_0_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram172_right.bind (run row27031Orientation.signs 5 0x713090a7a27073407320))).map Grid.toRows)
private def box27031_0_gram174_run0 : Option (Grid 12) := box27031_0_gram174_run0Rows.map Grid.ofRows
private theorem box27031_0_gram174_run0_eq : (box27031_0_gram172_right.bind (run row27031Orientation.signs 5 0x713090a7a27073407320)) = box27031_0_gram174_run0 := by decide +kernel

private theorem box27031_0_gram174_run : box27031_0_gram172_right.bind (run row27031Orientation.signs 5 0x713090a7a27073407320) = box27031_0_gram174_run0 :=
  box27031_0_gram174_run0_eq

private def box27031_0_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram174_run0 0 0 4 7 (-132702028681120) false).map Grid.toRows)
private def box27031_0_gram174_left : Option (Grid 12) := box27031_0_gram174_leftRows.map Grid.ofRows
private theorem box27031_0_gram174_left_eq : splitChild? row27031Orientation.signs box27031_0_gram174_run0 0 0 4 7 (-132702028681120) false = box27031_0_gram174_left := by decide +kernel

private def box27031_0_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram174_run0 0 0 4 7 (-132702028681120) true).map Grid.toRows)
private def box27031_0_gram174_right : Option (Grid 12) := box27031_0_gram174_rightRows.map Grid.ofRows
private theorem box27031_0_gram174_right_eq : splitChild? row27031Orientation.signs box27031_0_gram174_run0 0 0 4 7 (-132702028681120) true = box27031_0_gram174_right := by decide +kernel

private def box27031_0_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram174_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_0_gram175_run0 : Option (Grid 12) := box27031_0_gram175_run0Rows.map Grid.ofRows
private theorem box27031_0_gram175_run0_eq : (box27031_0_gram174_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_0_gram175_run0 := by decide +kernel

private theorem box27031_0_gram175_run : box27031_0_gram174_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_0_gram175_run0 :=
  box27031_0_gram175_run0_eq

def box27031_0_gram175 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_0_gram175_checked : box27031_0_gram175.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram174_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram175_run (by decide +kernel)

private def box27031_0_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram174_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140))).map Grid.toRows)
private def box27031_0_gram176_run0 : Option (Grid 12) := box27031_0_gram176_run0Rows.map Grid.ofRows
private theorem box27031_0_gram176_run0_eq : (box27031_0_gram174_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140)) = box27031_0_gram176_run0 := by decide +kernel

private theorem box27031_0_gram176_run : box27031_0_gram174_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140) = box27031_0_gram176_run0 :=
  box27031_0_gram176_run0_eq

def box27031_0_gram176 : Tree 12 := .close 6 0x10949174907474a0a4707140
private theorem box27031_0_gram176_checked : box27031_0_gram176.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram174_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram176_run (by decide +kernel)

def box27031_0_gram174 : Tree 12 := .split 5 0x713090a7a27073407320 4 7 (-132702028681120) box27031_0_gram175 box27031_0_gram176
private theorem box27031_0_gram174_checked : box27031_0_gram174.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram172_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram174_run box27031_0_gram174_left_eq box27031_0_gram174_right_eq box27031_0_gram175_checked box27031_0_gram176_checked

def box27031_0_gram172 : Tree 12 := .split 1 0xa430 0 7 (85065168438236) box27031_0_gram173 box27031_0_gram174
private theorem box27031_0_gram172_checked : box27031_0_gram172.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram164_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram172_run box27031_0_gram172_left_eq box27031_0_gram172_right_eq box27031_0_gram173_checked box27031_0_gram174_checked

def box27031_0_gram164 : Tree 12 := .split 0 0x0 0 10 (-84448679934302) box27031_0_gram165 box27031_0_gram172
private theorem box27031_0_gram164_checked : box27031_0_gram164.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram148_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram164_run box27031_0_gram164_left_eq box27031_0_gram164_right_eq box27031_0_gram165_checked box27031_0_gram172_checked

def box27031_0_gram148 : Tree 12 := .split 0 0x0 4 7 (-156520458802562) box27031_0_gram149 box27031_0_gram164
private theorem box27031_0_gram148_checked : box27031_0_gram148.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram128_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram148_run box27031_0_gram148_left_eq box27031_0_gram148_right_eq box27031_0_gram149_checked box27031_0_gram164_checked

def box27031_0_gram128 : Tree 12 := .split 0 0x0 0 7 (61246738316794) box27031_0_gram129 box27031_0_gram148
private theorem box27031_0_gram128_checked : box27031_0_gram128.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram127_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram128_run box27031_0_gram128_left_eq box27031_0_gram128_right_eq box27031_0_gram129_checked box27031_0_gram148_checked

private def box27031_0_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram127_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_0_gram177_run0 : Option (Grid 12) := box27031_0_gram177_run0Rows.map Grid.ofRows
private theorem box27031_0_gram177_run0_eq : (box27031_0_gram127_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_0_gram177_run0 := by decide +kernel

private theorem box27031_0_gram177_run : box27031_0_gram127_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_0_gram177_run0 :=
  box27031_0_gram177_run0_eq

private def box27031_0_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram177_run0 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box27031_0_gram177_left : Option (Grid 12) := box27031_0_gram177_leftRows.map Grid.ofRows
private theorem box27031_0_gram177_left_eq : splitChild? row27031Orientation.signs box27031_0_gram177_run0 0 0 0 7 (61246738316794) false = box27031_0_gram177_left := by decide +kernel

private def box27031_0_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram177_run0 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box27031_0_gram177_right : Option (Grid 12) := box27031_0_gram177_rightRows.map Grid.ofRows
private theorem box27031_0_gram177_right_eq : splitChild? row27031Orientation.signs box27031_0_gram177_run0 0 0 0 7 (61246738316794) true = box27031_0_gram177_right := by decide +kernel

private def box27031_0_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram177_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_0_gram178_run0 : Option (Grid 12) := box27031_0_gram178_run0Rows.map Grid.ofRows
private theorem box27031_0_gram178_run0_eq : (box27031_0_gram177_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_0_gram178_run0 := by decide +kernel

private theorem box27031_0_gram178_run : box27031_0_gram177_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_0_gram178_run0 :=
  box27031_0_gram178_run0_eq

private def box27031_0_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram178_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram178_left : Option (Grid 12) := box27031_0_gram178_leftRows.map Grid.ofRows
private theorem box27031_0_gram178_left_eq : splitChild? row27031Orientation.signs box27031_0_gram178_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram178_left := by decide +kernel

private def box27031_0_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram178_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram178_right : Option (Grid 12) := box27031_0_gram178_rightRows.map Grid.ofRows
private theorem box27031_0_gram178_right_eq : splitChild? row27031Orientation.signs box27031_0_gram178_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram178_right := by decide +kernel

private def box27031_0_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram178_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470))).map Grid.toRows)
private def box27031_0_gram179_run0 : Option (Grid 12) := box27031_0_gram179_run0Rows.map Grid.ofRows
private theorem box27031_0_gram179_run0_eq : (box27031_0_gram178_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470)) = box27031_0_gram179_run0 := by decide +kernel

private theorem box27031_0_gram179_run : box27031_0_gram178_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470) = box27031_0_gram179_run0 :=
  box27031_0_gram179_run0_eq

def box27031_0_gram179 : Tree 12 := .close 4 0xa497a940a497a470
private theorem box27031_0_gram179_checked : box27031_0_gram179.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram178_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram179_run (by decide +kernel)

private def box27031_0_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram178_right.bind (run row27031Orientation.signs 5 0xa74074a9a49774a0a470))).map Grid.toRows)
private def box27031_0_gram180_run0 : Option (Grid 12) := box27031_0_gram180_run0Rows.map Grid.ofRows
private theorem box27031_0_gram180_run0_eq : (box27031_0_gram178_right.bind (run row27031Orientation.signs 5 0xa74074a9a49774a0a470)) = box27031_0_gram180_run0 := by decide +kernel

private theorem box27031_0_gram180_run : box27031_0_gram178_right.bind (run row27031Orientation.signs 5 0xa74074a9a49774a0a470) = box27031_0_gram180_run0 :=
  box27031_0_gram180_run0_eq

def box27031_0_gram180 : Tree 12 := .close 5 0xa74074a9a49774a0a470
private theorem box27031_0_gram180_checked : box27031_0_gram180.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram178_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram180_run (by decide +kernel)

def box27031_0_gram178 : Tree 12 := .split 1 0x90a7 4 7 (-156520458802562) box27031_0_gram179 box27031_0_gram180
private theorem box27031_0_gram178_checked : box27031_0_gram178.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram177_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram178_run box27031_0_gram178_left_eq box27031_0_gram178_right_eq box27031_0_gram179_checked box27031_0_gram180_checked

private theorem box27031_0_gram181_run : box27031_0_gram177_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram177_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram177_right

private def box27031_0_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram177_right 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram181_left : Option (Grid 12) := box27031_0_gram181_leftRows.map Grid.ofRows
private theorem box27031_0_gram181_left_eq : splitChild? row27031Orientation.signs box27031_0_gram177_right 0 0 4 7 (-156520458802562) false = box27031_0_gram181_left := by decide +kernel

private def box27031_0_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram177_right 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram181_right : Option (Grid 12) := box27031_0_gram181_rightRows.map Grid.ofRows
private theorem box27031_0_gram181_right_eq : splitChild? row27031Orientation.signs box27031_0_gram177_right 0 0 4 7 (-156520458802562) true = box27031_0_gram181_right := by decide +kernel

private def box27031_0_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram181_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_0_gram182_run0 : Option (Grid 12) := box27031_0_gram182_run0Rows.map Grid.ofRows
private theorem box27031_0_gram182_run0_eq : (box27031_0_gram181_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_0_gram182_run0 := by decide +kernel

private theorem box27031_0_gram182_run : box27031_0_gram181_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_0_gram182_run0 :=
  box27031_0_gram182_run0_eq

private def box27031_0_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram182_run0 0 0 0 10 (-36565224289844) false).map Grid.toRows)
private def box27031_0_gram182_left : Option (Grid 12) := box27031_0_gram182_leftRows.map Grid.ofRows
private theorem box27031_0_gram182_left_eq : splitChild? row27031Orientation.signs box27031_0_gram182_run0 0 0 0 10 (-36565224289844) false = box27031_0_gram182_left := by decide +kernel

private def box27031_0_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram182_run0 0 0 0 10 (-36565224289844) true).map Grid.toRows)
private def box27031_0_gram182_right : Option (Grid 12) := box27031_0_gram182_rightRows.map Grid.ofRows
private theorem box27031_0_gram182_right_eq : splitChild? row27031Orientation.signs box27031_0_gram182_run0 0 0 0 10 (-36565224289844) true = box27031_0_gram182_right := by decide +kernel

private theorem box27031_0_gram183_run : box27031_0_gram182_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram182_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram182_left

private def box27031_0_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram182_left 0 0 0 7 (85065168438236) false).map Grid.toRows)
private def box27031_0_gram183_left : Option (Grid 12) := box27031_0_gram183_leftRows.map Grid.ofRows
private theorem box27031_0_gram183_left_eq : splitChild? row27031Orientation.signs box27031_0_gram182_left 0 0 0 7 (85065168438236) false = box27031_0_gram183_left := by decide +kernel

private def box27031_0_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram182_left 0 0 0 7 (85065168438236) true).map Grid.toRows)
private def box27031_0_gram183_right : Option (Grid 12) := box27031_0_gram183_rightRows.map Grid.ofRows
private theorem box27031_0_gram183_right_eq : splitChild? row27031Orientation.signs box27031_0_gram182_left 0 0 0 7 (85065168438236) true = box27031_0_gram183_right := by decide +kernel

private def box27031_0_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram183_left.bind (run row27031Orientation.signs 16 0x927492a174a0a470a940a140214074a990a7a497a974917474a042a0a470a270))).map Grid.toRows)
private def box27031_0_gram184_run0 : Option (Grid 12) := box27031_0_gram184_run0Rows.map Grid.ofRows
private theorem box27031_0_gram184_run0_eq : (box27031_0_gram183_left.bind (run row27031Orientation.signs 16 0x927492a174a0a470a940a140214074a990a7a497a974917474a042a0a470a270)) = box27031_0_gram184_run0 := by decide +kernel

private theorem box27031_0_gram184_run : box27031_0_gram183_left.bind (run row27031Orientation.signs 16 0x927492a174a0a470a940a140214074a990a7a497a974917474a042a0a470a270) = box27031_0_gram184_run0 :=
  box27031_0_gram184_run0_eq

def box27031_0_gram184 : Tree 12 := .close 16 0x927492a174a0a470a940a140214074a990a7a497a974917474a042a0a470a270
private theorem box27031_0_gram184_checked : box27031_0_gram184.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram183_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram184_run (by decide +kernel)

private def box27031_0_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram183_right.bind (run row27031Orientation.signs 24 0x429792a1a940907292a1904191747180804387a084a0804384a0804384a080a3a340a1402140a97442a0a470a2707140))).map Grid.toRows)
private def box27031_0_gram185_run0 : Option (Grid 12) := box27031_0_gram185_run0Rows.map Grid.ofRows
private theorem box27031_0_gram185_run0_eq : (box27031_0_gram183_right.bind (run row27031Orientation.signs 24 0x429792a1a940907292a1904191747180804387a084a0804384a0804384a080a3a340a1402140a97442a0a470a2707140)) = box27031_0_gram185_run0 := by decide +kernel

private theorem box27031_0_gram185_run : box27031_0_gram183_right.bind (run row27031Orientation.signs 24 0x429792a1a940907292a1904191747180804387a084a0804384a0804384a080a3a340a1402140a97442a0a470a2707140) = box27031_0_gram185_run0 :=
  box27031_0_gram185_run0_eq

def box27031_0_gram185 : Tree 12 := .close 24 0x429792a1a940907292a1904191747180804387a084a0804384a0804384a080a3a340a1402140a97442a0a470a2707140
private theorem box27031_0_gram185_checked : box27031_0_gram185.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram183_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram185_run (by decide +kernel)

def box27031_0_gram183 : Tree 12 := .split 0 0x0 0 7 (85065168438236) box27031_0_gram184 box27031_0_gram185
private theorem box27031_0_gram183_checked : box27031_0_gram183.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram182_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram183_run box27031_0_gram183_left_eq box27031_0_gram183_right_eq box27031_0_gram184_checked box27031_0_gram185_checked

private theorem box27031_0_gram186_run : box27031_0_gram182_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram182_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram182_right

private def box27031_0_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram182_right 0 0 0 7 (85065168438236) false).map Grid.toRows)
private def box27031_0_gram186_left : Option (Grid 12) := box27031_0_gram186_leftRows.map Grid.ofRows
private theorem box27031_0_gram186_left_eq : splitChild? row27031Orientation.signs box27031_0_gram182_right 0 0 0 7 (85065168438236) false = box27031_0_gram186_left := by decide +kernel

private def box27031_0_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram182_right 0 0 0 7 (85065168438236) true).map Grid.toRows)
private def box27031_0_gram186_right : Option (Grid 12) := box27031_0_gram186_rightRows.map Grid.ofRows
private theorem box27031_0_gram186_right_eq : splitChild? row27031Orientation.signs box27031_0_gram182_right 0 0 0 7 (85065168438236) true = box27031_0_gram186_right := by decide +kernel

private def box27031_0_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram186_left.bind (run row27031Orientation.signs 10 0xa094a974907292a790a7a497a97474a0a470a270))).map Grid.toRows)
private def box27031_0_gram187_run0 : Option (Grid 12) := box27031_0_gram187_run0Rows.map Grid.ofRows
private theorem box27031_0_gram187_run0_eq : (box27031_0_gram186_left.bind (run row27031Orientation.signs 10 0xa094a974907292a790a7a497a97474a0a470a270)) = box27031_0_gram187_run0 := by decide +kernel

private theorem box27031_0_gram187_run : box27031_0_gram186_left.bind (run row27031Orientation.signs 10 0xa094a974907292a790a7a497a97474a0a470a270) = box27031_0_gram187_run0 :=
  box27031_0_gram187_run0_eq

def box27031_0_gram187 : Tree 12 := .close 10 0xa094a974907292a790a7a497a97474a0a470a270
private theorem box27031_0_gram187_checked : box27031_0_gram187.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram186_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram187_run (by decide +kernel)

private def box27031_0_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram186_right.bind (run row27031Orientation.signs 2 0xa470a270))).map Grid.toRows)
private def box27031_0_gram188_run0 : Option (Grid 12) := box27031_0_gram188_run0Rows.map Grid.ofRows
private theorem box27031_0_gram188_run0_eq : (box27031_0_gram186_right.bind (run row27031Orientation.signs 2 0xa470a270)) = box27031_0_gram188_run0 := by decide +kernel

private theorem box27031_0_gram188_run : box27031_0_gram186_right.bind (run row27031Orientation.signs 2 0xa470a270) = box27031_0_gram188_run0 :=
  box27031_0_gram188_run0_eq

private def box27031_0_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram188_run0 0 0 4 7 (-180338888924004) false).map Grid.toRows)
private def box27031_0_gram188_left : Option (Grid 12) := box27031_0_gram188_leftRows.map Grid.ofRows
private theorem box27031_0_gram188_left_eq : splitChild? row27031Orientation.signs box27031_0_gram188_run0 0 0 4 7 (-180338888924004) false = box27031_0_gram188_left := by decide +kernel

private def box27031_0_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram188_run0 0 0 4 7 (-180338888924004) true).map Grid.toRows)
private def box27031_0_gram188_right : Option (Grid 12) := box27031_0_gram188_rightRows.map Grid.ofRows
private theorem box27031_0_gram188_right_eq : splitChild? row27031Orientation.signs box27031_0_gram188_run0 0 0 4 7 (-180338888924004) true = box27031_0_gram188_right := by decide +kernel

private def box27031_0_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram188_left.bind (run row27031Orientation.signs 5 0xa094907292a790a7a974))).map Grid.toRows)
private def box27031_0_gram189_run0 : Option (Grid 12) := box27031_0_gram189_run0Rows.map Grid.ofRows
private theorem box27031_0_gram189_run0_eq : (box27031_0_gram188_left.bind (run row27031Orientation.signs 5 0xa094907292a790a7a974)) = box27031_0_gram189_run0 := by decide +kernel

private theorem box27031_0_gram189_run : box27031_0_gram188_left.bind (run row27031Orientation.signs 5 0xa094907292a790a7a974) = box27031_0_gram189_run0 :=
  box27031_0_gram189_run0_eq

def box27031_0_gram189 : Tree 12 := .close 5 0xa094907292a790a7a974
private theorem box27031_0_gram189_checked : box27031_0_gram189.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram188_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram189_run (by decide +kernel)

private def box27031_0_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram188_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470))).map Grid.toRows)
private def box27031_0_gram190_run0 : Option (Grid 12) := box27031_0_gram190_run0Rows.map Grid.ofRows
private theorem box27031_0_gram190_run0_eq : (box27031_0_gram188_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470)) = box27031_0_gram190_run0 := by decide +kernel

private theorem box27031_0_gram190_run : box27031_0_gram188_right.bind (run row27031Orientation.signs 4 0xa974a94242a0a470) = box27031_0_gram190_run0 :=
  box27031_0_gram190_run0_eq

def box27031_0_gram190 : Tree 12 := .close 4 0xa974a94242a0a470
private theorem box27031_0_gram190_checked : box27031_0_gram190.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram188_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram190_run (by decide +kernel)

def box27031_0_gram188 : Tree 12 := .split 2 0xa470a270 4 7 (-180338888924004) box27031_0_gram189 box27031_0_gram190
private theorem box27031_0_gram188_checked : box27031_0_gram188.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram186_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram188_run box27031_0_gram188_left_eq box27031_0_gram188_right_eq box27031_0_gram189_checked box27031_0_gram190_checked

def box27031_0_gram186 : Tree 12 := .split 0 0x0 0 7 (85065168438236) box27031_0_gram187 box27031_0_gram188
private theorem box27031_0_gram186_checked : box27031_0_gram186.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram182_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram186_run box27031_0_gram186_left_eq box27031_0_gram186_right_eq box27031_0_gram187_checked box27031_0_gram188_checked

def box27031_0_gram182 : Tree 12 := .split 2 0xa4977194 0 10 (-36565224289844) box27031_0_gram183 box27031_0_gram186
private theorem box27031_0_gram182_checked : box27031_0_gram182.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram181_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram182_run box27031_0_gram182_left_eq box27031_0_gram182_right_eq box27031_0_gram183_checked box27031_0_gram186_checked

private theorem box27031_0_gram191_run : box27031_0_gram181_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram181_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram181_right

private def box27031_0_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram181_right 0 0 0 10 (-36565224289844) false).map Grid.toRows)
private def box27031_0_gram191_left : Option (Grid 12) := box27031_0_gram191_leftRows.map Grid.ofRows
private theorem box27031_0_gram191_left_eq : splitChild? row27031Orientation.signs box27031_0_gram181_right 0 0 0 10 (-36565224289844) false = box27031_0_gram191_left := by decide +kernel

private def box27031_0_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram181_right 0 0 0 10 (-36565224289844) true).map Grid.toRows)
private def box27031_0_gram191_right : Option (Grid 12) := box27031_0_gram191_rightRows.map Grid.ofRows
private theorem box27031_0_gram191_right_eq : splitChild? row27031Orientation.signs box27031_0_gram181_right 0 0 0 10 (-36565224289844) true = box27031_0_gram191_right := by decide +kernel

private def box27031_0_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram191_left.bind (run row27031Orientation.signs 8 0xa497a470a94074a990a7a49774a0a470))).map Grid.toRows)
private def box27031_0_gram192_run0 : Option (Grid 12) := box27031_0_gram192_run0Rows.map Grid.ofRows
private theorem box27031_0_gram192_run0_eq : (box27031_0_gram191_left.bind (run row27031Orientation.signs 8 0xa497a470a94074a990a7a49774a0a470)) = box27031_0_gram192_run0 := by decide +kernel

private theorem box27031_0_gram192_run : box27031_0_gram191_left.bind (run row27031Orientation.signs 8 0xa497a470a94074a990a7a49774a0a470) = box27031_0_gram192_run0 :=
  box27031_0_gram192_run0_eq

def box27031_0_gram192 : Tree 12 := .close 8 0xa497a470a94074a990a7a49774a0a470
private theorem box27031_0_gram192_checked : box27031_0_gram192.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram191_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram192_run (by decide +kernel)

private def box27031_0_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram191_right.bind (run row27031Orientation.signs 19 0xa094a974907292a1a9719041a4809174804384a07140713080a373a021a0a340a140a470a270))).map Grid.toRows)
private def box27031_0_gram193_run0 : Option (Grid 12) := box27031_0_gram193_run0Rows.map Grid.ofRows
private theorem box27031_0_gram193_run0_eq : (box27031_0_gram191_right.bind (run row27031Orientation.signs 19 0xa094a974907292a1a9719041a4809174804384a07140713080a373a021a0a340a140a470a270)) = box27031_0_gram193_run0 := by decide +kernel

private theorem box27031_0_gram193_run : box27031_0_gram191_right.bind (run row27031Orientation.signs 19 0xa094a974907292a1a9719041a4809174804384a07140713080a373a021a0a340a140a470a270) = box27031_0_gram193_run0 :=
  box27031_0_gram193_run0_eq

def box27031_0_gram193 : Tree 12 := .close 19 0xa094a974907292a1a9719041a4809174804384a07140713080a373a021a0a340a140a470a270
private theorem box27031_0_gram193_checked : box27031_0_gram193.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram191_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram193_run (by decide +kernel)

def box27031_0_gram191 : Tree 12 := .split 0 0x0 0 10 (-36565224289844) box27031_0_gram192 box27031_0_gram193
private theorem box27031_0_gram191_checked : box27031_0_gram191.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram181_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram191_run box27031_0_gram191_left_eq box27031_0_gram191_right_eq box27031_0_gram192_checked box27031_0_gram193_checked

def box27031_0_gram181 : Tree 12 := .split 0 0x0 4 7 (-156520458802562) box27031_0_gram182 box27031_0_gram191
private theorem box27031_0_gram181_checked : box27031_0_gram181.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram177_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram181_run box27031_0_gram181_left_eq box27031_0_gram181_right_eq box27031_0_gram182_checked box27031_0_gram191_checked

def box27031_0_gram177 : Tree 12 := .split 1 0xa430 0 7 (61246738316794) box27031_0_gram178 box27031_0_gram181
private theorem box27031_0_gram177_checked : box27031_0_gram177.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram127_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram177_run box27031_0_gram177_left_eq box27031_0_gram177_right_eq box27031_0_gram178_checked box27031_0_gram181_checked

def box27031_0_gram127 : Tree 12 := .split 1 0xa497 0 10 (-60506952112073) box27031_0_gram128 box27031_0_gram177
private theorem box27031_0_gram127_checked : box27031_0_gram127.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram126_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram127_run box27031_0_gram127_left_eq box27031_0_gram127_right_eq box27031_0_gram128_checked box27031_0_gram177_checked

private theorem box27031_0_gram194_run : box27031_0_gram126_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram126_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram126_right

private def box27031_0_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram126_right 0 0 0 10 (-60506952112073) false).map Grid.toRows)
private def box27031_0_gram194_left : Option (Grid 12) := box27031_0_gram194_leftRows.map Grid.ofRows
private theorem box27031_0_gram194_left_eq : splitChild? row27031Orientation.signs box27031_0_gram126_right 0 0 0 10 (-60506952112073) false = box27031_0_gram194_left := by decide +kernel

private def box27031_0_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram126_right 0 0 0 10 (-60506952112073) true).map Grid.toRows)
private def box27031_0_gram194_right : Option (Grid 12) := box27031_0_gram194_rightRows.map Grid.ofRows
private theorem box27031_0_gram194_right_eq : splitChild? row27031Orientation.signs box27031_0_gram126_right 0 0 0 10 (-60506952112073) true = box27031_0_gram194_right := by decide +kernel

private def box27031_0_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram194_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_0_gram195_run0 : Option (Grid 12) := box27031_0_gram195_run0Rows.map Grid.ofRows
private theorem box27031_0_gram195_run0_eq : (box27031_0_gram194_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_0_gram195_run0 := by decide +kernel

private theorem box27031_0_gram195_run : box27031_0_gram194_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_0_gram195_run0 :=
  box27031_0_gram195_run0_eq

private def box27031_0_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram195_run0 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box27031_0_gram195_left : Option (Grid 12) := box27031_0_gram195_leftRows.map Grid.ofRows
private theorem box27031_0_gram195_left_eq : splitChild? row27031Orientation.signs box27031_0_gram195_run0 0 0 0 7 (61246738316794) false = box27031_0_gram195_left := by decide +kernel

private def box27031_0_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram195_run0 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box27031_0_gram195_right : Option (Grid 12) := box27031_0_gram195_rightRows.map Grid.ofRows
private theorem box27031_0_gram195_right_eq : splitChild? row27031Orientation.signs box27031_0_gram195_run0 0 0 0 7 (61246738316794) true = box27031_0_gram195_right := by decide +kernel

private def box27031_0_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram195_left.bind (run row27031Orientation.signs 14 0x8074804387a0847080737340734171407130734187a073a071407120))).map Grid.toRows)
private def box27031_0_gram196_run0 : Option (Grid 12) := box27031_0_gram196_run0Rows.map Grid.ofRows
private theorem box27031_0_gram196_run0_eq : (box27031_0_gram195_left.bind (run row27031Orientation.signs 14 0x8074804387a0847080737340734171407130734187a073a071407120)) = box27031_0_gram196_run0 := by decide +kernel

private theorem box27031_0_gram196_run : box27031_0_gram195_left.bind (run row27031Orientation.signs 14 0x8074804387a0847080737340734171407130734187a073a071407120) = box27031_0_gram196_run0 :=
  box27031_0_gram196_run0_eq

def box27031_0_gram196 : Tree 12 := .close 14 0x8074804387a0847080737340734171407130734187a073a071407120
private theorem box27031_0_gram196_checked : box27031_0_gram196.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram195_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram196_run (by decide +kernel)

private def box27031_0_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram195_right.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_0_gram197_run0 : Option (Grid 12) := box27031_0_gram197_run0Rows.map Grid.ofRows
private theorem box27031_0_gram197_run0_eq : (box27031_0_gram195_right.bind (run row27031Orientation.signs 1 0x7120)) = box27031_0_gram197_run0 := by decide +kernel

private theorem box27031_0_gram197_run : box27031_0_gram195_right.bind (run row27031Orientation.signs 1 0x7120) = box27031_0_gram197_run0 :=
  box27031_0_gram197_run0_eq

private def box27031_0_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram197_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box27031_0_gram197_left : Option (Grid 12) := box27031_0_gram197_leftRows.map Grid.ofRows
private theorem box27031_0_gram197_left_eq : splitChild? row27031Orientation.signs box27031_0_gram197_run0 0 0 4 7 (-61246738316794) false = box27031_0_gram197_left := by decide +kernel

private def box27031_0_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram197_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box27031_0_gram197_right : Option (Grid 12) := box27031_0_gram197_rightRows.map Grid.ofRows
private theorem box27031_0_gram197_right_eq : splitChild? row27031Orientation.signs box27031_0_gram197_run0 0 0 4 7 (-61246738316794) true = box27031_0_gram197_right := by decide +kernel

private def box27031_0_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram197_left.bind (run row27031Orientation.signs 29 0x908490748043907298a192a184a021a0a270a140a974917480a3a04174a0a470a3707340a4717341714071307341713073417130734173407140))).map Grid.toRows)
private def box27031_0_gram198_run0 : Option (Grid 12) := box27031_0_gram198_run0Rows.map Grid.ofRows
private theorem box27031_0_gram198_run0_eq : (box27031_0_gram197_left.bind (run row27031Orientation.signs 29 0x908490748043907298a192a184a021a0a270a140a974917480a3a04174a0a470a3707340a4717341714071307341713073417130734173407140)) = box27031_0_gram198_run0 := by decide +kernel

private theorem box27031_0_gram198_run : box27031_0_gram197_left.bind (run row27031Orientation.signs 29 0x908490748043907298a192a184a021a0a270a140a974917480a3a04174a0a470a3707340a4717341714071307341713073417130734173407140) = box27031_0_gram198_run0 :=
  box27031_0_gram198_run0_eq

def box27031_0_gram198 : Tree 12 := .close 29 0x908490748043907298a192a184a021a0a270a140a974917480a3a04174a0a470a3707340a4717341714071307341713073417130734173407140
private theorem box27031_0_gram198_checked : box27031_0_gram198.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram197_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram198_run (by decide +kernel)

private def box27031_0_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram197_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_0_gram199_run0 : Option (Grid 12) := box27031_0_gram199_run0Rows.map Grid.ofRows
private theorem box27031_0_gram199_run0_eq : (box27031_0_gram197_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_0_gram199_run0 := by decide +kernel

private theorem box27031_0_gram199_run : box27031_0_gram197_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_0_gram199_run0 :=
  box27031_0_gram199_run0_eq

def box27031_0_gram199 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_0_gram199_checked : box27031_0_gram199.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram197_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram199_run (by decide +kernel)

def box27031_0_gram197 : Tree 12 := .split 1 0x7120 4 7 (-61246738316794) box27031_0_gram198 box27031_0_gram199
private theorem box27031_0_gram197_checked : box27031_0_gram197.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram195_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram197_run box27031_0_gram197_left_eq box27031_0_gram197_right_eq box27031_0_gram198_checked box27031_0_gram199_checked

def box27031_0_gram195 : Tree 12 := .split 2 0xa130a410 0 7 (61246738316794) box27031_0_gram196 box27031_0_gram197
private theorem box27031_0_gram195_checked : box27031_0_gram195.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram194_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram195_run box27031_0_gram195_left_eq box27031_0_gram195_right_eq box27031_0_gram196_checked box27031_0_gram197_checked

private def box27031_0_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram194_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_0_gram200_run0 : Option (Grid 12) := box27031_0_gram200_run0Rows.map Grid.ofRows
private theorem box27031_0_gram200_run0_eq : (box27031_0_gram194_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_0_gram200_run0 := by decide +kernel

private theorem box27031_0_gram200_run : box27031_0_gram194_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_0_gram200_run0 :=
  box27031_0_gram200_run0_eq

private def box27031_0_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram200_run0 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box27031_0_gram200_left : Option (Grid 12) := box27031_0_gram200_leftRows.map Grid.ofRows
private theorem box27031_0_gram200_left_eq : splitChild? row27031Orientation.signs box27031_0_gram200_run0 0 0 0 7 (61246738316794) false = box27031_0_gram200_left := by decide +kernel

private def box27031_0_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram200_run0 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box27031_0_gram200_right : Option (Grid 12) := box27031_0_gram200_rightRows.map Grid.ofRows
private theorem box27031_0_gram200_right_eq : splitChild? row27031Orientation.signs box27031_0_gram200_run0 0 0 0 7 (61246738316794) true = box27031_0_gram200_right := by decide +kernel

private def box27031_0_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram200_left.bind (run row27031Orientation.signs 17 0xa084804384a0a4708470a43080a3a3707340734171407130734187a0734071407120))).map Grid.toRows)
private def box27031_0_gram201_run0 : Option (Grid 12) := box27031_0_gram201_run0Rows.map Grid.ofRows
private theorem box27031_0_gram201_run0_eq : (box27031_0_gram200_left.bind (run row27031Orientation.signs 17 0xa084804384a0a4708470a43080a3a3707340734171407130734187a0734071407120)) = box27031_0_gram201_run0 := by decide +kernel

private theorem box27031_0_gram201_run : box27031_0_gram200_left.bind (run row27031Orientation.signs 17 0xa084804384a0a4708470a43080a3a3707340734171407130734187a0734071407120) = box27031_0_gram201_run0 :=
  box27031_0_gram201_run0_eq

def box27031_0_gram201 : Tree 12 := .close 17 0xa084804384a0a4708470a43080a3a3707340734171407130734187a0734071407120
private theorem box27031_0_gram201_checked : box27031_0_gram201.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram200_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram201_run (by decide +kernel)

private def box27031_0_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram200_right.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_0_gram202_run0 : Option (Grid 12) := box27031_0_gram202_run0Rows.map Grid.ofRows
private theorem box27031_0_gram202_run0_eq : (box27031_0_gram200_right.bind (run row27031Orientation.signs 1 0x7120)) = box27031_0_gram202_run0 := by decide +kernel

private theorem box27031_0_gram202_run : box27031_0_gram200_right.bind (run row27031Orientation.signs 1 0x7120) = box27031_0_gram202_run0 :=
  box27031_0_gram202_run0_eq

private def box27031_0_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram202_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box27031_0_gram202_left : Option (Grid 12) := box27031_0_gram202_leftRows.map Grid.ofRows
private theorem box27031_0_gram202_left_eq : splitChild? row27031Orientation.signs box27031_0_gram202_run0 0 0 4 7 (-61246738316794) false = box27031_0_gram202_left := by decide +kernel

private def box27031_0_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram202_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box27031_0_gram202_right : Option (Grid 12) := box27031_0_gram202_rightRows.map Grid.ofRows
private theorem box27031_0_gram202_right_eq : splitChild? row27031Orientation.signs box27031_0_gram202_run0 0 0 4 7 (-61246738316794) true = box27031_0_gram202_right := by decide +kernel

private def box27031_0_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram202_left.bind (run row27031Orientation.signs 19 0x40a8804384a080a3a470a3707340a4717341714071307341713073417130a497734173407140))).map Grid.toRows)
private def box27031_0_gram203_run0 : Option (Grid 12) := box27031_0_gram203_run0Rows.map Grid.ofRows
private theorem box27031_0_gram203_run0_eq : (box27031_0_gram202_left.bind (run row27031Orientation.signs 19 0x40a8804384a080a3a470a3707340a4717341714071307341713073417130a497734173407140)) = box27031_0_gram203_run0 := by decide +kernel

private theorem box27031_0_gram203_run : box27031_0_gram202_left.bind (run row27031Orientation.signs 19 0x40a8804384a080a3a470a3707340a4717341714071307341713073417130a497734173407140) = box27031_0_gram203_run0 :=
  box27031_0_gram203_run0_eq

def box27031_0_gram203 : Tree 12 := .close 19 0x40a8804384a080a3a470a3707340a4717341714071307341713073417130a497734173407140
private theorem box27031_0_gram203_checked : box27031_0_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram202_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram203_run (by decide +kernel)

private def box27031_0_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram202_right.bind (run row27031Orientation.signs 10 0xa380a34080a48073a470a3707340a47173417140))).map Grid.toRows)
private def box27031_0_gram204_run0 : Option (Grid 12) := box27031_0_gram204_run0Rows.map Grid.ofRows
private theorem box27031_0_gram204_run0_eq : (box27031_0_gram202_right.bind (run row27031Orientation.signs 10 0xa380a34080a48073a470a3707340a47173417140)) = box27031_0_gram204_run0 := by decide +kernel

private theorem box27031_0_gram204_run : box27031_0_gram202_right.bind (run row27031Orientation.signs 10 0xa380a34080a48073a470a3707340a47173417140) = box27031_0_gram204_run0 :=
  box27031_0_gram204_run0_eq

def box27031_0_gram204 : Tree 12 := .close 10 0xa380a34080a48073a470a3707340a47173417140
private theorem box27031_0_gram204_checked : box27031_0_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram202_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram204_run (by decide +kernel)

def box27031_0_gram202 : Tree 12 := .split 1 0x7120 4 7 (-61246738316794) box27031_0_gram203 box27031_0_gram204
private theorem box27031_0_gram202_checked : box27031_0_gram202.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram200_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram202_run box27031_0_gram202_left_eq box27031_0_gram202_right_eq box27031_0_gram203_checked box27031_0_gram204_checked

def box27031_0_gram200 : Tree 12 := .split 2 0xa130a410 0 7 (61246738316794) box27031_0_gram201 box27031_0_gram202
private theorem box27031_0_gram200_checked : box27031_0_gram200.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram194_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram200_run box27031_0_gram200_left_eq box27031_0_gram200_right_eq box27031_0_gram201_checked box27031_0_gram202_checked

def box27031_0_gram194 : Tree 12 := .split 0 0x0 0 10 (-60506952112073) box27031_0_gram195 box27031_0_gram200
private theorem box27031_0_gram194_checked : box27031_0_gram194.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram126_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram194_run box27031_0_gram194_left_eq box27031_0_gram194_right_eq box27031_0_gram195_checked box27031_0_gram200_checked

def box27031_0_gram126 : Tree 12 := .split 0 0x0 4 7 (-108883598559678) box27031_0_gram127 box27031_0_gram194
theorem box27031_0_gram126_checked : box27031_0_gram126.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram125_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram126_run box27031_0_gram126_left_eq box27031_0_gram126_right_eq box27031_0_gram127_checked box27031_0_gram194_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
