module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds

/-! # Gram checks for row 27031 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram107_left.bind (run row27031Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27031_12_gram108_run0 : Option (Grid 12) := box27031_12_gram108_run0Rows.map Grid.ofRows
private theorem box27031_12_gram108_run0_eq : (box27031_12_gram107_left.bind (run row27031Orientation.signs 1 0x9072)) = box27031_12_gram108_run0 := by decide +kernel

private theorem box27031_12_gram108_run : box27031_12_gram107_left.bind (run row27031Orientation.signs 1 0x9072) = box27031_12_gram108_run0 :=
  box27031_12_gram108_run0_eq

private def box27031_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram108_run0 0 0 4 7 (-117589355706549) false).map Grid.toRows)
private def box27031_12_gram108_left : Option (Grid 12) := box27031_12_gram108_leftRows.map Grid.ofRows
private theorem box27031_12_gram108_left_eq : splitChild? row27031Orientation.signs box27031_12_gram108_run0 0 0 4 7 (-117589355706549) false = box27031_12_gram108_left := by decide +kernel

private def box27031_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram108_run0 0 0 4 7 (-117589355706549) true).map Grid.toRows)
private def box27031_12_gram108_right : Option (Grid 12) := box27031_12_gram108_rightRows.map Grid.ofRows
private theorem box27031_12_gram108_right_eq : splitChild? row27031Orientation.signs box27031_12_gram108_run0 0 0 4 7 (-117589355706549) true = box27031_12_gram108_right := by decide +kernel

private def box27031_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram108_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_12_gram109_run0 : Option (Grid 12) := box27031_12_gram109_run0Rows.map Grid.ofRows
private theorem box27031_12_gram109_run0_eq : (box27031_12_gram108_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_12_gram109_run0 := by decide +kernel

private theorem box27031_12_gram109_run : box27031_12_gram108_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_12_gram109_run0 :=
  box27031_12_gram109_run0_eq

private def box27031_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram109_run0 0 0 0 10 (-68557402938540) false).map Grid.toRows)
private def box27031_12_gram109_left : Option (Grid 12) := box27031_12_gram109_leftRows.map Grid.ofRows
private theorem box27031_12_gram109_left_eq : splitChild? row27031Orientation.signs box27031_12_gram109_run0 0 0 0 10 (-68557402938540) false = box27031_12_gram109_left := by decide +kernel

private def box27031_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram109_run0 0 0 0 10 (-68557402938540) true).map Grid.toRows)
private def box27031_12_gram109_right : Option (Grid 12) := box27031_12_gram109_rightRows.map Grid.ofRows
private theorem box27031_12_gram109_right_eq : splitChild? row27031Orientation.signs box27031_12_gram109_run0 0 0 0 10 (-68557402938540) true = box27031_12_gram109_right := by decide +kernel

private theorem box27031_12_gram110_run : box27031_12_gram109_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram109_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram109_left

private def box27031_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram109_left 0 0 0 7 (72088758595503) false).map Grid.toRows)
private def box27031_12_gram110_left : Option (Grid 12) := box27031_12_gram110_leftRows.map Grid.ofRows
private theorem box27031_12_gram110_left_eq : splitChild? row27031Orientation.signs box27031_12_gram109_left 0 0 0 7 (72088758595503) false = box27031_12_gram110_left := by decide +kernel

private def box27031_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram109_left 0 0 0 7 (72088758595503) true).map Grid.toRows)
private def box27031_12_gram110_right : Option (Grid 12) := box27031_12_gram110_rightRows.map Grid.ofRows
private theorem box27031_12_gram110_right_eq : splitChild? row27031Orientation.signs box27031_12_gram109_left 0 0 0 7 (72088758595503) true = box27031_12_gram110_right := by decide +kernel

private theorem box27031_12_gram111_run : box27031_12_gram110_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram110_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram110_left

private def box27031_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram110_left 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram111_left : Option (Grid 12) := box27031_12_gram111_leftRows.map Grid.ofRows
private theorem box27031_12_gram111_left_eq : splitChild? row27031Orientation.signs box27031_12_gram110_left 0 0 4 7 (-163089952817595) false = box27031_12_gram111_left := by decide +kernel

private def box27031_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram110_left 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram111_right : Option (Grid 12) := box27031_12_gram111_rightRows.map Grid.ofRows
private theorem box27031_12_gram111_right_eq : splitChild? row27031Orientation.signs box27031_12_gram110_left 0 0 4 7 (-163089952817595) true = box27031_12_gram111_right := by decide +kernel

private def box27031_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram111_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_12_gram112_run0 : Option (Grid 12) := box27031_12_gram112_run0Rows.map Grid.ofRows
private theorem box27031_12_gram112_run0_eq : (box27031_12_gram111_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_12_gram112_run0 := by decide +kernel

private theorem box27031_12_gram112_run : box27031_12_gram111_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_12_gram112_run0 :=
  box27031_12_gram112_run0_eq

private def box27031_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram112_run0 0 0 0 10 (-91896260770224) false).map Grid.toRows)
private def box27031_12_gram112_left : Option (Grid 12) := box27031_12_gram112_leftRows.map Grid.ofRows
private theorem box27031_12_gram112_left_eq : splitChild? row27031Orientation.signs box27031_12_gram112_run0 0 0 0 10 (-91896260770224) false = box27031_12_gram112_left := by decide +kernel

private def box27031_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram112_run0 0 0 0 10 (-91896260770224) true).map Grid.toRows)
private def box27031_12_gram112_right : Option (Grid 12) := box27031_12_gram112_rightRows.map Grid.ofRows
private theorem box27031_12_gram112_right_eq : splitChild? row27031Orientation.signs box27031_12_gram112_run0 0 0 0 10 (-91896260770224) true = box27031_12_gram112_right := by decide +kernel

private def box27031_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram112_left.bind (run row27031Orientation.signs 2 0xa430a130))).map Grid.toRows)
private def box27031_12_gram113_run0 : Option (Grid 12) := box27031_12_gram113_run0Rows.map Grid.ofRows
private theorem box27031_12_gram113_run0_eq : (box27031_12_gram112_left.bind (run row27031Orientation.signs 2 0xa430a130)) = box27031_12_gram113_run0 := by decide +kernel

private theorem box27031_12_gram113_run : box27031_12_gram112_left.bind (run row27031Orientation.signs 2 0xa430a130) = box27031_12_gram113_run0 :=
  box27031_12_gram113_run0_eq

private def box27031_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram113_run0 0 0 0 7 (49338460039980) false).map Grid.toRows)
private def box27031_12_gram113_left : Option (Grid 12) := box27031_12_gram113_leftRows.map Grid.ofRows
private theorem box27031_12_gram113_left_eq : splitChild? row27031Orientation.signs box27031_12_gram113_run0 0 0 0 7 (49338460039980) false = box27031_12_gram113_left := by decide +kernel

private def box27031_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram113_run0 0 0 0 7 (49338460039980) true).map Grid.toRows)
private def box27031_12_gram113_right : Option (Grid 12) := box27031_12_gram113_rightRows.map Grid.ofRows
private theorem box27031_12_gram113_right_eq : splitChild? row27031Orientation.signs box27031_12_gram113_run0 0 0 0 7 (49338460039980) true = box27031_12_gram113_right := by decide +kernel

private theorem box27031_12_gram114_run : box27031_12_gram113_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram113_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram113_left

private def box27031_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram113_left 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram114_left : Option (Grid 12) := box27031_12_gram114_leftRows.map Grid.ofRows
private theorem box27031_12_gram114_left_eq : splitChild? row27031Orientation.signs box27031_12_gram113_left 0 0 4 7 (-185840251373118) false = box27031_12_gram114_left := by decide +kernel

private def box27031_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram113_left 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram114_right : Option (Grid 12) := box27031_12_gram114_rightRows.map Grid.ofRows
private theorem box27031_12_gram114_right_eq : splitChild? row27031Orientation.signs box27031_12_gram113_left 0 0 4 7 (-185840251373118) true = box27031_12_gram114_right := by decide +kernel

private def box27031_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram114_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_12_gram115_run0 : Option (Grid 12) := box27031_12_gram115_run0Rows.map Grid.ofRows
private theorem box27031_12_gram115_run0_eq : (box27031_12_gram114_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_12_gram115_run0 := by decide +kernel

private theorem box27031_12_gram115_run : box27031_12_gram114_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_12_gram115_run0 :=
  box27031_12_gram115_run0_eq

def box27031_12_gram115 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_12_gram115_checked : box27031_12_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram114_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram115_run (by decide +kernel)

private def box27031_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram114_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_12_gram116_run0 : Option (Grid 12) := box27031_12_gram116_run0Rows.map Grid.ofRows
private theorem box27031_12_gram116_run0_eq : (box27031_12_gram114_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_12_gram116_run0 := by decide +kernel

private theorem box27031_12_gram116_run : box27031_12_gram114_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_12_gram116_run0 :=
  box27031_12_gram116_run0_eq

def box27031_12_gram116 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_12_gram116_checked : box27031_12_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram114_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram116_run (by decide +kernel)

def box27031_12_gram114 : Tree 12 := .split 0 0x0 4 7 (-185840251373118) box27031_12_gram115 box27031_12_gram116
private theorem box27031_12_gram114_checked : box27031_12_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram113_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram114_run box27031_12_gram114_left_eq box27031_12_gram114_right_eq box27031_12_gram115_checked box27031_12_gram116_checked

private theorem box27031_12_gram117_run : box27031_12_gram113_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram113_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram113_right

private def box27031_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram113_right 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram117_left : Option (Grid 12) := box27031_12_gram117_leftRows.map Grid.ofRows
private theorem box27031_12_gram117_left_eq : splitChild? row27031Orientation.signs box27031_12_gram113_right 0 0 4 7 (-185840251373118) false = box27031_12_gram117_left := by decide +kernel

private def box27031_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram113_right 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram117_right : Option (Grid 12) := box27031_12_gram117_rightRows.map Grid.ofRows
private theorem box27031_12_gram117_right_eq : splitChild? row27031Orientation.signs box27031_12_gram113_right 0 0 4 7 (-185840251373118) true = box27031_12_gram117_right := by decide +kernel

private def box27031_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram117_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_12_gram118_run0 : Option (Grid 12) := box27031_12_gram118_run0Rows.map Grid.ofRows
private theorem box27031_12_gram118_run0_eq : (box27031_12_gram117_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_12_gram118_run0 := by decide +kernel

private theorem box27031_12_gram118_run : box27031_12_gram117_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_12_gram118_run0 :=
  box27031_12_gram118_run0_eq

def box27031_12_gram118 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_12_gram118_checked : box27031_12_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram117_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram118_run (by decide +kernel)

private def box27031_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram117_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_12_gram119_run0 : Option (Grid 12) := box27031_12_gram119_run0Rows.map Grid.ofRows
private theorem box27031_12_gram119_run0_eq : (box27031_12_gram117_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_12_gram119_run0 := by decide +kernel

private theorem box27031_12_gram119_run : box27031_12_gram117_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_12_gram119_run0 :=
  box27031_12_gram119_run0_eq

def box27031_12_gram119 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_12_gram119_checked : box27031_12_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram117_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram119_run (by decide +kernel)

def box27031_12_gram117 : Tree 12 := .split 0 0x0 4 7 (-185840251373118) box27031_12_gram118 box27031_12_gram119
private theorem box27031_12_gram117_checked : box27031_12_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram113_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram117_run box27031_12_gram117_left_eq box27031_12_gram117_right_eq box27031_12_gram118_checked box27031_12_gram119_checked

def box27031_12_gram113 : Tree 12 := .split 2 0xa430a130 0 7 (49338460039980) box27031_12_gram114 box27031_12_gram117
private theorem box27031_12_gram113_checked : box27031_12_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram112_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram113_run box27031_12_gram113_left_eq box27031_12_gram113_right_eq box27031_12_gram114_checked box27031_12_gram117_checked

private def box27031_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram112_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_12_gram120_run0 : Option (Grid 12) := box27031_12_gram120_run0Rows.map Grid.ofRows
private theorem box27031_12_gram120_run0_eq : (box27031_12_gram112_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_12_gram120_run0 := by decide +kernel

private theorem box27031_12_gram120_run : box27031_12_gram112_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_12_gram120_run0 :=
  box27031_12_gram120_run0_eq

private def box27031_12_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram120_run0 0 0 0 7 (49338460039980) false).map Grid.toRows)
private def box27031_12_gram120_left : Option (Grid 12) := box27031_12_gram120_leftRows.map Grid.ofRows
private theorem box27031_12_gram120_left_eq : splitChild? row27031Orientation.signs box27031_12_gram120_run0 0 0 0 7 (49338460039980) false = box27031_12_gram120_left := by decide +kernel

private def box27031_12_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram120_run0 0 0 0 7 (49338460039980) true).map Grid.toRows)
private def box27031_12_gram120_right : Option (Grid 12) := box27031_12_gram120_rightRows.map Grid.ofRows
private theorem box27031_12_gram120_right_eq : splitChild? row27031Orientation.signs box27031_12_gram120_run0 0 0 0 7 (49338460039980) true = box27031_12_gram120_right := by decide +kernel

private def box27031_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram120_left.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_12_gram121_run0 : Option (Grid 12) := box27031_12_gram121_run0Rows.map Grid.ofRows
private theorem box27031_12_gram121_run0_eq : (box27031_12_gram120_left.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_12_gram121_run0 := by decide +kernel

private theorem box27031_12_gram121_run : box27031_12_gram120_left.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_12_gram121_run0 :=
  box27031_12_gram121_run0_eq

def box27031_12_gram121 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_12_gram121_checked : box27031_12_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram120_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram121_run (by decide +kernel)

private def box27031_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram120_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470))).map Grid.toRows)
private def box27031_12_gram122_run0 : Option (Grid 12) := box27031_12_gram122_run0Rows.map Grid.ofRows
private theorem box27031_12_gram122_run0_eq : (box27031_12_gram120_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470)) = box27031_12_gram122_run0 := by decide +kernel

private theorem box27031_12_gram122_run : box27031_12_gram120_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470) = box27031_12_gram122_run0 :=
  box27031_12_gram122_run0_eq

def box27031_12_gram122 : Tree 12 := .close 6 0xa47074a9a497a97474a0a470
private theorem box27031_12_gram122_checked : box27031_12_gram122.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram120_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram122_run (by decide +kernel)

def box27031_12_gram120 : Tree 12 := .split 1 0xa430 0 7 (49338460039980) box27031_12_gram121 box27031_12_gram122
private theorem box27031_12_gram120_checked : box27031_12_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram112_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram120_run box27031_12_gram120_left_eq box27031_12_gram120_right_eq box27031_12_gram121_checked box27031_12_gram122_checked

def box27031_12_gram112 : Tree 12 := .split 1 0xa497 0 10 (-91896260770224) box27031_12_gram113 box27031_12_gram120
private theorem box27031_12_gram112_checked : box27031_12_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram111_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram112_run box27031_12_gram112_left_eq box27031_12_gram112_right_eq box27031_12_gram113_checked box27031_12_gram120_checked

private theorem box27031_12_gram123_run : box27031_12_gram111_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram111_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram111_right

private def box27031_12_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram111_right 0 0 0 10 (-91896260770224) false).map Grid.toRows)
private def box27031_12_gram123_left : Option (Grid 12) := box27031_12_gram123_leftRows.map Grid.ofRows
private theorem box27031_12_gram123_left_eq : splitChild? row27031Orientation.signs box27031_12_gram111_right 0 0 0 10 (-91896260770224) false = box27031_12_gram123_left := by decide +kernel

private def box27031_12_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram111_right 0 0 0 10 (-91896260770224) true).map Grid.toRows)
private def box27031_12_gram123_right : Option (Grid 12) := box27031_12_gram123_rightRows.map Grid.ofRows
private theorem box27031_12_gram123_right_eq : splitChild? row27031Orientation.signs box27031_12_gram111_right 0 0 0 10 (-91896260770224) true = box27031_12_gram123_right := by decide +kernel

private def box27031_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram123_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_12_gram124_run0 : Option (Grid 12) := box27031_12_gram124_run0Rows.map Grid.ofRows
private theorem box27031_12_gram124_run0_eq : (box27031_12_gram123_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_12_gram124_run0 := by decide +kernel

private theorem box27031_12_gram124_run : box27031_12_gram123_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_12_gram124_run0 :=
  box27031_12_gram124_run0_eq

private def box27031_12_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram124_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram124_left : Option (Grid 12) := box27031_12_gram124_leftRows.map Grid.ofRows
private theorem box27031_12_gram124_left_eq : splitChild? row27031Orientation.signs box27031_12_gram124_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram124_left := by decide +kernel

private def box27031_12_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram124_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram124_right : Option (Grid 12) := box27031_12_gram124_rightRows.map Grid.ofRows
private theorem box27031_12_gram124_right_eq : splitChild? row27031Orientation.signs box27031_12_gram124_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram124_right := by decide +kernel

private def box27031_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram124_left.bind (run row27031Orientation.signs 26 0x9074904174a0a4709174a074a47171407130734171307341713073417130734171307341713090a7734173a0a340a49771947140))).map Grid.toRows)
private def box27031_12_gram125_run0 : Option (Grid 12) := box27031_12_gram125_run0Rows.map Grid.ofRows
private theorem box27031_12_gram125_run0_eq : (box27031_12_gram124_left.bind (run row27031Orientation.signs 26 0x9074904174a0a4709174a074a47171407130734171307341713073417130734171307341713090a7734173a0a340a49771947140)) = box27031_12_gram125_run0 := by decide +kernel

private theorem box27031_12_gram125_run : box27031_12_gram124_left.bind (run row27031Orientation.signs 26 0x9074904174a0a4709174a074a47171407130734171307341713073417130734171307341713090a7734173a0a340a49771947140) = box27031_12_gram125_run0 :=
  box27031_12_gram125_run0_eq

def box27031_12_gram125 : Tree 12 := .close 26 0x9074904174a0a4709174a074a47171407130734171307341713073417130734171307341713090a7734173a0a340a49771947140
private theorem box27031_12_gram125_checked : box27031_12_gram125.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram124_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram125_run (by decide +kernel)

private def box27031_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram124_right.bind (run row27031Orientation.signs 10 0x70a4a074a4717140713073417130734173407140))).map Grid.toRows)
private def box27031_12_gram126_run0 : Option (Grid 12) := box27031_12_gram126_run0Rows.map Grid.ofRows
private theorem box27031_12_gram126_run0_eq : (box27031_12_gram124_right.bind (run row27031Orientation.signs 10 0x70a4a074a4717140713073417130734173407140)) = box27031_12_gram126_run0 := by decide +kernel

private theorem box27031_12_gram126_run : box27031_12_gram124_right.bind (run row27031Orientation.signs 10 0x70a4a074a4717140713073417130734173407140) = box27031_12_gram126_run0 :=
  box27031_12_gram126_run0_eq

def box27031_12_gram126 : Tree 12 := .close 10 0x70a4a074a4717140713073417130734173407140
private theorem box27031_12_gram126_checked : box27031_12_gram126.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram124_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram126_run (by decide +kernel)

def box27031_12_gram124 : Tree 12 := .split 2 0xa130a410 4 7 (-140339654262072) box27031_12_gram125 box27031_12_gram126
private theorem box27031_12_gram124_checked : box27031_12_gram124.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram123_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram124_run box27031_12_gram124_left_eq box27031_12_gram124_right_eq box27031_12_gram125_checked box27031_12_gram126_checked

private def box27031_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram123_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_12_gram127_run0 : Option (Grid 12) := box27031_12_gram127_run0Rows.map Grid.ofRows
private theorem box27031_12_gram127_run0_eq : (box27031_12_gram123_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_12_gram127_run0 := by decide +kernel

private theorem box27031_12_gram127_run : box27031_12_gram123_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_12_gram127_run0 :=
  box27031_12_gram127_run0_eq

private def box27031_12_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram127_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram127_left : Option (Grid 12) := box27031_12_gram127_leftRows.map Grid.ofRows
private theorem box27031_12_gram127_left_eq : splitChild? row27031Orientation.signs box27031_12_gram127_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram127_left := by decide +kernel

private def box27031_12_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram127_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram127_right : Option (Grid 12) := box27031_12_gram127_rightRows.map Grid.ofRows
private theorem box27031_12_gram127_right_eq : splitChild? row27031Orientation.signs box27031_12_gram127_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram127_right := by decide +kernel

private def box27031_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram127_left.bind (run row27031Orientation.signs 3 0x40a7a497a470))).map Grid.toRows)
private def box27031_12_gram128_run0 : Option (Grid 12) := box27031_12_gram128_run0Rows.map Grid.ofRows
private theorem box27031_12_gram128_run0_eq : (box27031_12_gram127_left.bind (run row27031Orientation.signs 3 0x40a7a497a470)) = box27031_12_gram128_run0 := by decide +kernel

private theorem box27031_12_gram128_run : box27031_12_gram127_left.bind (run row27031Orientation.signs 3 0x40a7a497a470) = box27031_12_gram128_run0 :=
  box27031_12_gram128_run0_eq

def box27031_12_gram128 : Tree 12 := .close 3 0x40a7a497a470
private theorem box27031_12_gram128_checked : box27031_12_gram128.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram127_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram128_run (by decide +kernel)

private def box27031_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram127_right.bind (run row27031Orientation.signs 2 0xa074a470))).map Grid.toRows)
private def box27031_12_gram129_run0 : Option (Grid 12) := box27031_12_gram129_run0Rows.map Grid.ofRows
private theorem box27031_12_gram129_run0_eq : (box27031_12_gram127_right.bind (run row27031Orientation.signs 2 0xa074a470)) = box27031_12_gram129_run0 := by decide +kernel

private theorem box27031_12_gram129_run : box27031_12_gram127_right.bind (run row27031Orientation.signs 2 0xa074a470) = box27031_12_gram129_run0 :=
  box27031_12_gram129_run0_eq

def box27031_12_gram129 : Tree 12 := .close 2 0xa074a470
private theorem box27031_12_gram129_checked : box27031_12_gram129.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram127_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram129_run (by decide +kernel)

def box27031_12_gram127 : Tree 12 := .split 1 0xa430 4 7 (-140339654262072) box27031_12_gram128 box27031_12_gram129
private theorem box27031_12_gram127_checked : box27031_12_gram127.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram123_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram127_run box27031_12_gram127_left_eq box27031_12_gram127_right_eq box27031_12_gram128_checked box27031_12_gram129_checked

def box27031_12_gram123 : Tree 12 := .split 0 0x0 0 10 (-91896260770224) box27031_12_gram124 box27031_12_gram127
private theorem box27031_12_gram123_checked : box27031_12_gram123.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram111_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram123_run box27031_12_gram123_left_eq box27031_12_gram123_right_eq box27031_12_gram124_checked box27031_12_gram127_checked

def box27031_12_gram111 : Tree 12 := .split 0 0x0 4 7 (-163089952817595) box27031_12_gram112 box27031_12_gram123
private theorem box27031_12_gram111_checked : box27031_12_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram110_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram111_run box27031_12_gram111_left_eq box27031_12_gram111_right_eq box27031_12_gram112_checked box27031_12_gram123_checked

private theorem box27031_12_gram130_run : box27031_12_gram110_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram110_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram110_right

private def box27031_12_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram110_right 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram130_left : Option (Grid 12) := box27031_12_gram130_leftRows.map Grid.ofRows
private theorem box27031_12_gram130_left_eq : splitChild? row27031Orientation.signs box27031_12_gram110_right 0 0 4 7 (-163089952817595) false = box27031_12_gram130_left := by decide +kernel

private def box27031_12_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram110_right 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram130_right : Option (Grid 12) := box27031_12_gram130_rightRows.map Grid.ofRows
private theorem box27031_12_gram130_right_eq : splitChild? row27031Orientation.signs box27031_12_gram110_right 0 0 4 7 (-163089952817595) true = box27031_12_gram130_right := by decide +kernel

private def box27031_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram130_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_12_gram131_run0 : Option (Grid 12) := box27031_12_gram131_run0Rows.map Grid.ofRows
private theorem box27031_12_gram131_run0_eq : (box27031_12_gram130_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_12_gram131_run0 := by decide +kernel

private theorem box27031_12_gram131_run : box27031_12_gram130_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_12_gram131_run0 :=
  box27031_12_gram131_run0_eq

private def box27031_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram131_run0 0 0 0 10 (-91896260770224) false).map Grid.toRows)
private def box27031_12_gram131_left : Option (Grid 12) := box27031_12_gram131_leftRows.map Grid.ofRows
private theorem box27031_12_gram131_left_eq : splitChild? row27031Orientation.signs box27031_12_gram131_run0 0 0 0 10 (-91896260770224) false = box27031_12_gram131_left := by decide +kernel

private def box27031_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram131_run0 0 0 0 10 (-91896260770224) true).map Grid.toRows)
private def box27031_12_gram131_right : Option (Grid 12) := box27031_12_gram131_rightRows.map Grid.ofRows
private theorem box27031_12_gram131_right_eq : splitChild? row27031Orientation.signs box27031_12_gram131_run0 0 0 0 10 (-91896260770224) true = box27031_12_gram131_right := by decide +kernel

private def box27031_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram131_left.bind (run row27031Orientation.signs 2 0xa340a130))).map Grid.toRows)
private def box27031_12_gram132_run0 : Option (Grid 12) := box27031_12_gram132_run0Rows.map Grid.ofRows
private theorem box27031_12_gram132_run0_eq : (box27031_12_gram131_left.bind (run row27031Orientation.signs 2 0xa340a130)) = box27031_12_gram132_run0 := by decide +kernel

private theorem box27031_12_gram132_run : box27031_12_gram131_left.bind (run row27031Orientation.signs 2 0xa340a130) = box27031_12_gram132_run0 :=
  box27031_12_gram132_run0_eq

private def box27031_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram132_run0 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box27031_12_gram132_left : Option (Grid 12) := box27031_12_gram132_leftRows.map Grid.ofRows
private theorem box27031_12_gram132_left_eq : splitChild? row27031Orientation.signs box27031_12_gram132_run0 0 0 0 7 (94839057151026) false = box27031_12_gram132_left := by decide +kernel

private def box27031_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram132_run0 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box27031_12_gram132_right : Option (Grid 12) := box27031_12_gram132_rightRows.map Grid.ofRows
private theorem box27031_12_gram132_right_eq : splitChild? row27031Orientation.signs box27031_12_gram132_run0 0 0 0 7 (94839057151026) true = box27031_12_gram132_right := by decide +kernel

private theorem box27031_12_gram133_run : box27031_12_gram132_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram132_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram132_left

private def box27031_12_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram132_left 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram133_left : Option (Grid 12) := box27031_12_gram133_leftRows.map Grid.ofRows
private theorem box27031_12_gram133_left_eq : splitChild? row27031Orientation.signs box27031_12_gram132_left 0 0 4 7 (-185840251373118) false = box27031_12_gram133_left := by decide +kernel

private def box27031_12_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram132_left 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram133_right : Option (Grid 12) := box27031_12_gram133_rightRows.map Grid.ofRows
private theorem box27031_12_gram133_right_eq : splitChild? row27031Orientation.signs box27031_12_gram132_left 0 0 4 7 (-185840251373118) true = box27031_12_gram133_right := by decide +kernel

private def box27031_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram133_left.bind (run row27031Orientation.signs 15 0xa490a470a940a43090a7a9719041a3707340a174917473417140a4977194))).map Grid.toRows)
private def box27031_12_gram134_run0 : Option (Grid 12) := box27031_12_gram134_run0Rows.map Grid.ofRows
private theorem box27031_12_gram134_run0_eq : (box27031_12_gram133_left.bind (run row27031Orientation.signs 15 0xa490a470a940a43090a7a9719041a3707340a174917473417140a4977194)) = box27031_12_gram134_run0 := by decide +kernel

private theorem box27031_12_gram134_run : box27031_12_gram133_left.bind (run row27031Orientation.signs 15 0xa490a470a940a43090a7a9719041a3707340a174917473417140a4977194) = box27031_12_gram134_run0 :=
  box27031_12_gram134_run0_eq

def box27031_12_gram134 : Tree 12 := .close 15 0xa490a470a940a43090a7a9719041a3707340a174917473417140a4977194
private theorem box27031_12_gram134_checked : box27031_12_gram134.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram133_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram134_run (by decide +kernel)

private def box27031_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram133_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140))).map Grid.toRows)
private def box27031_12_gram135_run0 : Option (Grid 12) := box27031_12_gram135_run0Rows.map Grid.ofRows
private theorem box27031_12_gram135_run0_eq : (box27031_12_gram133_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140)) = box27031_12_gram135_run0 := by decide +kernel

private theorem box27031_12_gram135_run : box27031_12_gram133_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140) = box27031_12_gram135_run0 :=
  box27031_12_gram135_run0_eq

def box27031_12_gram135 : Tree 12 := .close 4 0xa470a074a4717140
private theorem box27031_12_gram135_checked : box27031_12_gram135.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram133_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram135_run (by decide +kernel)

def box27031_12_gram133 : Tree 12 := .split 0 0x0 4 7 (-185840251373118) box27031_12_gram134 box27031_12_gram135
private theorem box27031_12_gram133_checked : box27031_12_gram133.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram132_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram133_run box27031_12_gram133_left_eq box27031_12_gram133_right_eq box27031_12_gram134_checked box27031_12_gram135_checked

private def box27031_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram132_right.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_12_gram136_run0 : Option (Grid 12) := box27031_12_gram136_run0Rows.map Grid.ofRows
private theorem box27031_12_gram136_run0_eq : (box27031_12_gram132_right.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_12_gram136_run0 := by decide +kernel

private theorem box27031_12_gram136_run : box27031_12_gram132_right.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_12_gram136_run0 :=
  box27031_12_gram136_run0_eq

private def box27031_12_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram136_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram136_left : Option (Grid 12) := box27031_12_gram136_leftRows.map Grid.ofRows
private theorem box27031_12_gram136_left_eq : splitChild? row27031Orientation.signs box27031_12_gram136_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram136_left := by decide +kernel

private def box27031_12_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram136_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram136_right : Option (Grid 12) := box27031_12_gram136_rightRows.map Grid.ofRows
private theorem box27031_12_gram136_right_eq : splitChild? row27031Orientation.signs box27031_12_gram136_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram136_right := by decide +kernel

private def box27031_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram136_left.bind (run row27031Orientation.signs 20 0x709490439072923190319310907292a1a9719341903191749071934132a0a340a497719491747140))).map Grid.toRows)
private def box27031_12_gram137_run0 : Option (Grid 12) := box27031_12_gram137_run0Rows.map Grid.ofRows
private theorem box27031_12_gram137_run0_eq : (box27031_12_gram136_left.bind (run row27031Orientation.signs 20 0x709490439072923190319310907292a1a9719341903191749071934132a0a340a497719491747140)) = box27031_12_gram137_run0 := by decide +kernel

private theorem box27031_12_gram137_run : box27031_12_gram136_left.bind (run row27031Orientation.signs 20 0x709490439072923190319310907292a1a9719341903191749071934132a0a340a497719491747140) = box27031_12_gram137_run0 :=
  box27031_12_gram137_run0_eq

def box27031_12_gram137 : Tree 12 := .close 20 0x709490439072923190319310907292a1a9719341903191749071934132a0a340a497719491747140
private theorem box27031_12_gram137_checked : box27031_12_gram137.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram136_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram137_run (by decide +kernel)

private def box27031_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram136_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140))).map Grid.toRows)
private def box27031_12_gram138_run0 : Option (Grid 12) := box27031_12_gram138_run0Rows.map Grid.ofRows
private theorem box27031_12_gram138_run0_eq : (box27031_12_gram136_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140)) = box27031_12_gram138_run0 := by decide +kernel

private theorem box27031_12_gram138_run : box27031_12_gram136_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140) = box27031_12_gram138_run0 :=
  box27031_12_gram138_run0_eq

def box27031_12_gram138 : Tree 12 := .close 8 0x70949074907292a1a971907191747140
private theorem box27031_12_gram138_checked : box27031_12_gram138.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram136_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram138_run (by decide +kernel)

def box27031_12_gram136 : Tree 12 := .split 3 0x213032a0a270 4 7 (-185840251373118) box27031_12_gram137 box27031_12_gram138
private theorem box27031_12_gram136_checked : box27031_12_gram136.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram132_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram136_run box27031_12_gram136_left_eq box27031_12_gram136_right_eq box27031_12_gram137_checked box27031_12_gram138_checked

def box27031_12_gram132 : Tree 12 := .split 2 0xa340a130 0 7 (94839057151026) box27031_12_gram133 box27031_12_gram136
private theorem box27031_12_gram132_checked : box27031_12_gram132.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram131_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram132_run box27031_12_gram132_left_eq box27031_12_gram132_right_eq box27031_12_gram133_checked box27031_12_gram136_checked

private def box27031_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram131_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_12_gram139_run0 : Option (Grid 12) := box27031_12_gram139_run0Rows.map Grid.ofRows
private theorem box27031_12_gram139_run0_eq : (box27031_12_gram131_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_12_gram139_run0 := by decide +kernel

private theorem box27031_12_gram139_run : box27031_12_gram131_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_12_gram139_run0 :=
  box27031_12_gram139_run0_eq

private def box27031_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram139_run0 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box27031_12_gram139_left : Option (Grid 12) := box27031_12_gram139_leftRows.map Grid.ofRows
private theorem box27031_12_gram139_left_eq : splitChild? row27031Orientation.signs box27031_12_gram139_run0 0 0 0 7 (94839057151026) false = box27031_12_gram139_left := by decide +kernel

private def box27031_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram139_run0 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box27031_12_gram139_right : Option (Grid 12) := box27031_12_gram139_rightRows.map Grid.ofRows
private theorem box27031_12_gram139_right_eq : splitChild? row27031Orientation.signs box27031_12_gram139_run0 0 0 0 7 (94839057151026) true = box27031_12_gram139_right := by decide +kernel

private def box27031_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram139_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_12_gram140_run0 : Option (Grid 12) := box27031_12_gram140_run0Rows.map Grid.ofRows
private theorem box27031_12_gram140_run0_eq : (box27031_12_gram139_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_12_gram140_run0 := by decide +kernel

private theorem box27031_12_gram140_run : box27031_12_gram139_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_12_gram140_run0 :=
  box27031_12_gram140_run0_eq

private def box27031_12_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram140_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram140_left : Option (Grid 12) := box27031_12_gram140_leftRows.map Grid.ofRows
private theorem box27031_12_gram140_left_eq : splitChild? row27031Orientation.signs box27031_12_gram140_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram140_left := by decide +kernel

private def box27031_12_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram140_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram140_right : Option (Grid 12) := box27031_12_gram140_rightRows.map Grid.ofRows
private theorem box27031_12_gram140_right_eq : splitChild? row27031Orientation.signs box27031_12_gram140_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram140_right := by decide +kernel

private def box27031_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram140_left.bind (run row27031Orientation.signs 4 0xa974a940a497a470))).map Grid.toRows)
private def box27031_12_gram141_run0 : Option (Grid 12) := box27031_12_gram141_run0Rows.map Grid.ofRows
private theorem box27031_12_gram141_run0_eq : (box27031_12_gram140_left.bind (run row27031Orientation.signs 4 0xa974a940a497a470)) = box27031_12_gram141_run0 := by decide +kernel

private theorem box27031_12_gram141_run : box27031_12_gram140_left.bind (run row27031Orientation.signs 4 0xa974a940a497a470) = box27031_12_gram141_run0 :=
  box27031_12_gram141_run0_eq

def box27031_12_gram141 : Tree 12 := .close 4 0xa974a940a497a470
private theorem box27031_12_gram141_checked : box27031_12_gram141.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram140_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram141_run (by decide +kernel)

private def box27031_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram140_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_12_gram142_run0 : Option (Grid 12) := box27031_12_gram142_run0Rows.map Grid.ofRows
private theorem box27031_12_gram142_run0_eq : (box27031_12_gram140_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_12_gram142_run0 := by decide +kernel

private theorem box27031_12_gram142_run : box27031_12_gram140_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_12_gram142_run0 :=
  box27031_12_gram142_run0_eq

def box27031_12_gram142 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_12_gram142_checked : box27031_12_gram142.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram140_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram142_run (by decide +kernel)

def box27031_12_gram140 : Tree 12 := .split 1 0x90a7 4 7 (-185840251373118) box27031_12_gram141 box27031_12_gram142
private theorem box27031_12_gram140_checked : box27031_12_gram140.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram139_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram140_run box27031_12_gram140_left_eq box27031_12_gram140_right_eq box27031_12_gram141_checked box27031_12_gram142_checked

private def box27031_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram139_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_12_gram143_run0 : Option (Grid 12) := box27031_12_gram143_run0Rows.map Grid.ofRows
private theorem box27031_12_gram143_run0_eq : (box27031_12_gram139_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_12_gram143_run0 := by decide +kernel

private theorem box27031_12_gram143_run : box27031_12_gram139_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_12_gram143_run0 :=
  box27031_12_gram143_run0_eq

private def box27031_12_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram143_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram143_left : Option (Grid 12) := box27031_12_gram143_leftRows.map Grid.ofRows
private theorem box27031_12_gram143_left_eq : splitChild? row27031Orientation.signs box27031_12_gram143_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram143_left := by decide +kernel

private def box27031_12_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram143_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram143_right : Option (Grid 12) := box27031_12_gram143_rightRows.map Grid.ofRows
private theorem box27031_12_gram143_right_eq : splitChild? row27031Orientation.signs box27031_12_gram143_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram143_right := by decide +kernel

private def box27031_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram143_left.bind (run row27031Orientation.signs 22 0x709490439072903193a092a0907292a1a97193419031a130213091749071934132a0a340a497719491747140))).map Grid.toRows)
private def box27031_12_gram144_run0 : Option (Grid 12) := box27031_12_gram144_run0Rows.map Grid.ofRows
private theorem box27031_12_gram144_run0_eq : (box27031_12_gram143_left.bind (run row27031Orientation.signs 22 0x709490439072903193a092a0907292a1a97193419031a130213091749071934132a0a340a497719491747140)) = box27031_12_gram144_run0 := by decide +kernel

private theorem box27031_12_gram144_run : box27031_12_gram143_left.bind (run row27031Orientation.signs 22 0x709490439072903193a092a0907292a1a97193419031a130213091749071934132a0a340a497719491747140) = box27031_12_gram144_run0 :=
  box27031_12_gram144_run0_eq

def box27031_12_gram144 : Tree 12 := .close 22 0x709490439072903193a092a0907292a1a97193419031a130213091749071934132a0a340a497719491747140
private theorem box27031_12_gram144_checked : box27031_12_gram144.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram143_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram144_run (by decide +kernel)

private def box27031_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram143_right.bind (run row27031Orientation.signs 8 0x209792a490a4a974907142a0a4707140))).map Grid.toRows)
private def box27031_12_gram145_run0 : Option (Grid 12) := box27031_12_gram145_run0Rows.map Grid.ofRows
private theorem box27031_12_gram145_run0_eq : (box27031_12_gram143_right.bind (run row27031Orientation.signs 8 0x209792a490a4a974907142a0a4707140)) = box27031_12_gram145_run0 := by decide +kernel

private theorem box27031_12_gram145_run : box27031_12_gram143_right.bind (run row27031Orientation.signs 8 0x209792a490a4a974907142a0a4707140) = box27031_12_gram145_run0 :=
  box27031_12_gram145_run0_eq

def box27031_12_gram145 : Tree 12 := .close 8 0x209792a490a4a974907142a0a4707140
private theorem box27031_12_gram145_checked : box27031_12_gram145.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram143_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram145_run (by decide +kernel)

def box27031_12_gram143 : Tree 12 := .split 1 0xa270 4 7 (-185840251373118) box27031_12_gram144 box27031_12_gram145
private theorem box27031_12_gram143_checked : box27031_12_gram143.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram139_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram143_run box27031_12_gram143_left_eq box27031_12_gram143_right_eq box27031_12_gram144_checked box27031_12_gram145_checked

def box27031_12_gram139 : Tree 12 := .split 1 0xa430 0 7 (94839057151026) box27031_12_gram140 box27031_12_gram143
private theorem box27031_12_gram139_checked : box27031_12_gram139.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram131_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram139_run box27031_12_gram139_left_eq box27031_12_gram139_right_eq box27031_12_gram140_checked box27031_12_gram143_checked

def box27031_12_gram131 : Tree 12 := .split 2 0xa4977194 0 10 (-91896260770224) box27031_12_gram132 box27031_12_gram139
private theorem box27031_12_gram131_checked : box27031_12_gram131.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram130_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram131_run box27031_12_gram131_left_eq box27031_12_gram131_right_eq box27031_12_gram132_checked box27031_12_gram139_checked

private theorem box27031_12_gram146_run : box27031_12_gram130_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram130_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram130_right

private def box27031_12_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram130_right 0 0 0 10 (-91896260770224) false).map Grid.toRows)
private def box27031_12_gram146_left : Option (Grid 12) := box27031_12_gram146_leftRows.map Grid.ofRows
private theorem box27031_12_gram146_left_eq : splitChild? row27031Orientation.signs box27031_12_gram130_right 0 0 0 10 (-91896260770224) false = box27031_12_gram146_left := by decide +kernel

private def box27031_12_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram130_right 0 0 0 10 (-91896260770224) true).map Grid.toRows)
private def box27031_12_gram146_right : Option (Grid 12) := box27031_12_gram146_rightRows.map Grid.ofRows
private theorem box27031_12_gram146_right_eq : splitChild? row27031Orientation.signs box27031_12_gram130_right 0 0 0 10 (-91896260770224) true = box27031_12_gram146_right := by decide +kernel

private def box27031_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram146_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_12_gram147_run0 : Option (Grid 12) := box27031_12_gram147_run0Rows.map Grid.ofRows
private theorem box27031_12_gram147_run0_eq : (box27031_12_gram146_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_12_gram147_run0 := by decide +kernel

private theorem box27031_12_gram147_run : box27031_12_gram146_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_12_gram147_run0 :=
  box27031_12_gram147_run0_eq

private def box27031_12_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram147_run0 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box27031_12_gram147_left : Option (Grid 12) := box27031_12_gram147_leftRows.map Grid.ofRows
private theorem box27031_12_gram147_left_eq : splitChild? row27031Orientation.signs box27031_12_gram147_run0 0 0 0 7 (94839057151026) false = box27031_12_gram147_left := by decide +kernel

private def box27031_12_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram147_run0 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box27031_12_gram147_right : Option (Grid 12) := box27031_12_gram147_rightRows.map Grid.ofRows
private theorem box27031_12_gram147_right_eq : splitChild? row27031Orientation.signs box27031_12_gram147_run0 0 0 0 7 (94839057151026) true = box27031_12_gram147_right := by decide +kernel

private def box27031_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram147_left.bind (run row27031Orientation.signs 1 0x73a0))).map Grid.toRows)
private def box27031_12_gram148_run0 : Option (Grid 12) := box27031_12_gram148_run0Rows.map Grid.ofRows
private theorem box27031_12_gram148_run0_eq : (box27031_12_gram147_left.bind (run row27031Orientation.signs 1 0x73a0)) = box27031_12_gram148_run0 := by decide +kernel

private theorem box27031_12_gram148_run : box27031_12_gram147_left.bind (run row27031Orientation.signs 1 0x73a0) = box27031_12_gram148_run0 :=
  box27031_12_gram148_run0_eq

private def box27031_12_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram148_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram148_left : Option (Grid 12) := box27031_12_gram148_leftRows.map Grid.ofRows
private theorem box27031_12_gram148_left_eq : splitChild? row27031Orientation.signs box27031_12_gram148_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram148_left := by decide +kernel

private def box27031_12_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram148_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram148_right : Option (Grid 12) := box27031_12_gram148_rightRows.map Grid.ofRows
private theorem box27031_12_gram148_right_eq : splitChild? row27031Orientation.signs box27031_12_gram148_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram148_right := by decide +kernel

private def box27031_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram148_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_12_gram149_run0 : Option (Grid 12) := box27031_12_gram149_run0Rows.map Grid.ofRows
private theorem box27031_12_gram149_run0_eq : (box27031_12_gram148_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_12_gram149_run0 := by decide +kernel

private theorem box27031_12_gram149_run : box27031_12_gram148_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_12_gram149_run0 :=
  box27031_12_gram149_run0_eq

def box27031_12_gram149 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_12_gram149_checked : box27031_12_gram149.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram148_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram149_run (by decide +kernel)

private def box27031_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram148_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140))).map Grid.toRows)
private def box27031_12_gram150_run0 : Option (Grid 12) := box27031_12_gram150_run0Rows.map Grid.ofRows
private theorem box27031_12_gram150_run0_eq : (box27031_12_gram148_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140)) = box27031_12_gram150_run0 := by decide +kernel

private theorem box27031_12_gram150_run : box27031_12_gram148_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140) = box27031_12_gram150_run0 :=
  box27031_12_gram150_run0_eq

def box27031_12_gram150 : Tree 12 := .close 6 0xa074a4717140713073417140
private theorem box27031_12_gram150_checked : box27031_12_gram150.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram148_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram150_run (by decide +kernel)

def box27031_12_gram148 : Tree 12 := .split 1 0x73a0 4 7 (-140339654262072) box27031_12_gram149 box27031_12_gram150
private theorem box27031_12_gram148_checked : box27031_12_gram148.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram147_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram148_run box27031_12_gram148_left_eq box27031_12_gram148_right_eq box27031_12_gram149_checked box27031_12_gram150_checked

private def box27031_12_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram147_right.bind (run row27031Orientation.signs 8 0x42317130213032a0a270427073407320))).map Grid.toRows)
private def box27031_12_gram151_run0 : Option (Grid 12) := box27031_12_gram151_run0Rows.map Grid.ofRows
private theorem box27031_12_gram151_run0_eq : (box27031_12_gram147_right.bind (run row27031Orientation.signs 8 0x42317130213032a0a270427073407320)) = box27031_12_gram151_run0 := by decide +kernel

private theorem box27031_12_gram151_run : box27031_12_gram147_right.bind (run row27031Orientation.signs 8 0x42317130213032a0a270427073407320) = box27031_12_gram151_run0 :=
  box27031_12_gram151_run0_eq

private def box27031_12_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram151_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram151_left : Option (Grid 12) := box27031_12_gram151_leftRows.map Grid.ofRows
private theorem box27031_12_gram151_left_eq : splitChild? row27031Orientation.signs box27031_12_gram151_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram151_left := by decide +kernel

private def box27031_12_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram151_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram151_right : Option (Grid 12) := box27031_12_gram151_rightRows.map Grid.ofRows
private theorem box27031_12_gram151_right_eq : splitChild? row27031Orientation.signs box27031_12_gram151_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram151_right := by decide +kernel

private def box27031_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram151_left.bind (run row27031Orientation.signs 8 0x9074907292a1a9719071917471407194))).map Grid.toRows)
private def box27031_12_gram152_run0 : Option (Grid 12) := box27031_12_gram152_run0Rows.map Grid.ofRows
private theorem box27031_12_gram152_run0_eq : (box27031_12_gram151_left.bind (run row27031Orientation.signs 8 0x9074907292a1a9719071917471407194)) = box27031_12_gram152_run0 := by decide +kernel

private theorem box27031_12_gram152_run : box27031_12_gram151_left.bind (run row27031Orientation.signs 8 0x9074907292a1a9719071917471407194) = box27031_12_gram152_run0 :=
  box27031_12_gram152_run0_eq

def box27031_12_gram152 : Tree 12 := .close 8 0x9074907292a1a9719071917471407194
private theorem box27031_12_gram152_checked : box27031_12_gram152.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram151_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram152_run (by decide +kernel)

private def box27031_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram151_right.bind (run row27031Orientation.signs 14 0x947292a1a97174a042a0a470a270a14091742174a074a47142707140))).map Grid.toRows)
private def box27031_12_gram153_run0 : Option (Grid 12) := box27031_12_gram153_run0Rows.map Grid.ofRows
private theorem box27031_12_gram153_run0_eq : (box27031_12_gram151_right.bind (run row27031Orientation.signs 14 0x947292a1a97174a042a0a470a270a14091742174a074a47142707140)) = box27031_12_gram153_run0 := by decide +kernel

private theorem box27031_12_gram153_run : box27031_12_gram151_right.bind (run row27031Orientation.signs 14 0x947292a1a97174a042a0a470a270a14091742174a074a47142707140) = box27031_12_gram153_run0 :=
  box27031_12_gram153_run0_eq

def box27031_12_gram153 : Tree 12 := .close 14 0x947292a1a97174a042a0a470a270a14091742174a074a47142707140
private theorem box27031_12_gram153_checked : box27031_12_gram153.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram151_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram153_run (by decide +kernel)

def box27031_12_gram151 : Tree 12 := .split 8 0x42317130213032a0a270427073407320 4 7 (-140339654262072) box27031_12_gram152 box27031_12_gram153
private theorem box27031_12_gram151_checked : box27031_12_gram151.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram147_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram151_run box27031_12_gram151_left_eq box27031_12_gram151_right_eq box27031_12_gram152_checked box27031_12_gram153_checked

def box27031_12_gram147 : Tree 12 := .split 1 0xa130 0 7 (94839057151026) box27031_12_gram148 box27031_12_gram151
private theorem box27031_12_gram147_checked : box27031_12_gram147.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram146_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram147_run box27031_12_gram147_left_eq box27031_12_gram147_right_eq box27031_12_gram148_checked box27031_12_gram151_checked

private def box27031_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram146_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_12_gram154_run0 : Option (Grid 12) := box27031_12_gram154_run0Rows.map Grid.ofRows
private theorem box27031_12_gram154_run0_eq : (box27031_12_gram146_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_12_gram154_run0 := by decide +kernel

private theorem box27031_12_gram154_run : box27031_12_gram146_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_12_gram154_run0 :=
  box27031_12_gram154_run0_eq

private def box27031_12_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram154_run0 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box27031_12_gram154_left : Option (Grid 12) := box27031_12_gram154_leftRows.map Grid.ofRows
private theorem box27031_12_gram154_left_eq : splitChild? row27031Orientation.signs box27031_12_gram154_run0 0 0 0 7 (94839057151026) false = box27031_12_gram154_left := by decide +kernel

private def box27031_12_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram154_run0 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box27031_12_gram154_right : Option (Grid 12) := box27031_12_gram154_rightRows.map Grid.ofRows
private theorem box27031_12_gram154_right_eq : splitChild? row27031Orientation.signs box27031_12_gram154_run0 0 0 0 7 (94839057151026) true = box27031_12_gram154_right := by decide +kernel

private def box27031_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram154_left.bind (run row27031Orientation.signs 6 0xa07474a9a497a97474a0a470))).map Grid.toRows)
private def box27031_12_gram155_run0 : Option (Grid 12) := box27031_12_gram155_run0Rows.map Grid.ofRows
private theorem box27031_12_gram155_run0_eq : (box27031_12_gram154_left.bind (run row27031Orientation.signs 6 0xa07474a9a497a97474a0a470)) = box27031_12_gram155_run0 := by decide +kernel

private theorem box27031_12_gram155_run : box27031_12_gram154_left.bind (run row27031Orientation.signs 6 0xa07474a9a497a97474a0a470) = box27031_12_gram155_run0 :=
  box27031_12_gram155_run0_eq

def box27031_12_gram155 : Tree 12 := .close 6 0xa07474a9a497a97474a0a470
private theorem box27031_12_gram155_checked : box27031_12_gram155.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram154_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram155_run (by decide +kernel)

private def box27031_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram154_right.bind (run row27031Orientation.signs 14 0xa094907292a1a97171402140917442a071a0a140714071a4a470a270))).map Grid.toRows)
private def box27031_12_gram156_run0 : Option (Grid 12) := box27031_12_gram156_run0Rows.map Grid.ofRows
private theorem box27031_12_gram156_run0_eq : (box27031_12_gram154_right.bind (run row27031Orientation.signs 14 0xa094907292a1a97171402140917442a071a0a140714071a4a470a270)) = box27031_12_gram156_run0 := by decide +kernel

private theorem box27031_12_gram156_run : box27031_12_gram154_right.bind (run row27031Orientation.signs 14 0xa094907292a1a97171402140917442a071a0a140714071a4a470a270) = box27031_12_gram156_run0 :=
  box27031_12_gram156_run0_eq

def box27031_12_gram156 : Tree 12 := .close 14 0xa094907292a1a97171402140917442a071a0a140714071a4a470a270
private theorem box27031_12_gram156_checked : box27031_12_gram156.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram154_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram156_run (by decide +kernel)

def box27031_12_gram154 : Tree 12 := .split 1 0xa430 0 7 (94839057151026) box27031_12_gram155 box27031_12_gram156
private theorem box27031_12_gram154_checked : box27031_12_gram154.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram146_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram154_run box27031_12_gram154_left_eq box27031_12_gram154_right_eq box27031_12_gram155_checked box27031_12_gram156_checked

def box27031_12_gram146 : Tree 12 := .split 0 0x0 0 10 (-91896260770224) box27031_12_gram147 box27031_12_gram154
private theorem box27031_12_gram146_checked : box27031_12_gram146.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram130_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram146_run box27031_12_gram146_left_eq box27031_12_gram146_right_eq box27031_12_gram147_checked box27031_12_gram154_checked

def box27031_12_gram130 : Tree 12 := .split 0 0x0 4 7 (-163089952817595) box27031_12_gram131 box27031_12_gram146
private theorem box27031_12_gram130_checked : box27031_12_gram130.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram110_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram130_run box27031_12_gram130_left_eq box27031_12_gram130_right_eq box27031_12_gram131_checked box27031_12_gram146_checked

def box27031_12_gram110 : Tree 12 := .split 0 0x0 0 7 (72088758595503) box27031_12_gram111 box27031_12_gram130
private theorem box27031_12_gram110_checked : box27031_12_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram109_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram110_run box27031_12_gram110_left_eq box27031_12_gram110_right_eq box27031_12_gram111_checked box27031_12_gram130_checked

private def box27031_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram109_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_12_gram157_run0 : Option (Grid 12) := box27031_12_gram157_run0Rows.map Grid.ofRows
private theorem box27031_12_gram157_run0_eq : (box27031_12_gram109_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_12_gram157_run0 := by decide +kernel

private theorem box27031_12_gram157_run : box27031_12_gram109_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_12_gram157_run0 :=
  box27031_12_gram157_run0_eq

private def box27031_12_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram157_run0 0 0 0 7 (72088758595503) false).map Grid.toRows)
private def box27031_12_gram157_left : Option (Grid 12) := box27031_12_gram157_leftRows.map Grid.ofRows
private theorem box27031_12_gram157_left_eq : splitChild? row27031Orientation.signs box27031_12_gram157_run0 0 0 0 7 (72088758595503) false = box27031_12_gram157_left := by decide +kernel

private def box27031_12_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram157_run0 0 0 0 7 (72088758595503) true).map Grid.toRows)
private def box27031_12_gram157_right : Option (Grid 12) := box27031_12_gram157_rightRows.map Grid.ofRows
private theorem box27031_12_gram157_right_eq : splitChild? row27031Orientation.signs box27031_12_gram157_run0 0 0 0 7 (72088758595503) true = box27031_12_gram157_right := by decide +kernel

private def box27031_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram157_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_12_gram158_run0 : Option (Grid 12) := box27031_12_gram158_run0Rows.map Grid.ofRows
private theorem box27031_12_gram158_run0_eq : (box27031_12_gram157_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_12_gram158_run0 := by decide +kernel

private theorem box27031_12_gram158_run : box27031_12_gram157_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_12_gram158_run0 :=
  box27031_12_gram158_run0_eq

private def box27031_12_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram158_run0 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram158_left : Option (Grid 12) := box27031_12_gram158_leftRows.map Grid.ofRows
private theorem box27031_12_gram158_left_eq : splitChild? row27031Orientation.signs box27031_12_gram158_run0 0 0 4 7 (-163089952817595) false = box27031_12_gram158_left := by decide +kernel

private def box27031_12_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram158_run0 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram158_right : Option (Grid 12) := box27031_12_gram158_rightRows.map Grid.ofRows
private theorem box27031_12_gram158_right_eq : splitChild? row27031Orientation.signs box27031_12_gram158_run0 0 0 4 7 (-163089952817595) true = box27031_12_gram158_right := by decide +kernel

private def box27031_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram158_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470))).map Grid.toRows)
private def box27031_12_gram159_run0 : Option (Grid 12) := box27031_12_gram159_run0Rows.map Grid.ofRows
private theorem box27031_12_gram159_run0_eq : (box27031_12_gram158_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470)) = box27031_12_gram159_run0 := by decide +kernel

private theorem box27031_12_gram159_run : box27031_12_gram158_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470) = box27031_12_gram159_run0 :=
  box27031_12_gram159_run0_eq

def box27031_12_gram159 : Tree 12 := .close 4 0xa497a940a497a470
private theorem box27031_12_gram159_checked : box27031_12_gram159.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram158_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram159_run (by decide +kernel)

private def box27031_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram158_right.bind (run row27031Orientation.signs 9 0x109790a470a4a974a47074a9a49774a0a470))).map Grid.toRows)
private def box27031_12_gram160_run0 : Option (Grid 12) := box27031_12_gram160_run0Rows.map Grid.ofRows
private theorem box27031_12_gram160_run0_eq : (box27031_12_gram158_right.bind (run row27031Orientation.signs 9 0x109790a470a4a974a47074a9a49774a0a470)) = box27031_12_gram160_run0 := by decide +kernel

private theorem box27031_12_gram160_run : box27031_12_gram158_right.bind (run row27031Orientation.signs 9 0x109790a470a4a974a47074a9a49774a0a470) = box27031_12_gram160_run0 :=
  box27031_12_gram160_run0_eq

def box27031_12_gram160 : Tree 12 := .close 9 0x109790a470a4a974a47074a9a49774a0a470
private theorem box27031_12_gram160_checked : box27031_12_gram160.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram158_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram160_run (by decide +kernel)

def box27031_12_gram158 : Tree 12 := .split 1 0x90a7 4 7 (-163089952817595) box27031_12_gram159 box27031_12_gram160
private theorem box27031_12_gram158_checked : box27031_12_gram158.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram157_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram158_run box27031_12_gram158_left_eq box27031_12_gram158_right_eq box27031_12_gram159_checked box27031_12_gram160_checked

private theorem box27031_12_gram161_run : box27031_12_gram157_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram157_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram157_right

private def box27031_12_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram157_right 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram161_left : Option (Grid 12) := box27031_12_gram161_leftRows.map Grid.ofRows
private theorem box27031_12_gram161_left_eq : splitChild? row27031Orientation.signs box27031_12_gram157_right 0 0 4 7 (-163089952817595) false = box27031_12_gram161_left := by decide +kernel

private def box27031_12_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram157_right 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram161_right : Option (Grid 12) := box27031_12_gram161_rightRows.map Grid.ofRows
private theorem box27031_12_gram161_right_eq : splitChild? row27031Orientation.signs box27031_12_gram157_right 0 0 4 7 (-163089952817595) true = box27031_12_gram161_right := by decide +kernel

private def box27031_12_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram161_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_12_gram162_run0 : Option (Grid 12) := box27031_12_gram162_run0Rows.map Grid.ofRows
private theorem box27031_12_gram162_run0_eq : (box27031_12_gram161_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_12_gram162_run0 := by decide +kernel

private theorem box27031_12_gram162_run : box27031_12_gram161_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_12_gram162_run0 :=
  box27031_12_gram162_run0_eq

private def box27031_12_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram162_run0 0 0 0 10 (-45218545106857) false).map Grid.toRows)
private def box27031_12_gram162_left : Option (Grid 12) := box27031_12_gram162_leftRows.map Grid.ofRows
private theorem box27031_12_gram162_left_eq : splitChild? row27031Orientation.signs box27031_12_gram162_run0 0 0 0 10 (-45218545106857) false = box27031_12_gram162_left := by decide +kernel

private def box27031_12_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram162_run0 0 0 0 10 (-45218545106857) true).map Grid.toRows)
private def box27031_12_gram162_right : Option (Grid 12) := box27031_12_gram162_rightRows.map Grid.ofRows
private theorem box27031_12_gram162_right_eq : splitChild? row27031Orientation.signs box27031_12_gram162_run0 0 0 0 10 (-45218545106857) true = box27031_12_gram162_right := by decide +kernel

private theorem box27031_12_gram163_run : box27031_12_gram162_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram162_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram162_left

private def box27031_12_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram162_left 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box27031_12_gram163_left : Option (Grid 12) := box27031_12_gram163_leftRows.map Grid.ofRows
private theorem box27031_12_gram163_left_eq : splitChild? row27031Orientation.signs box27031_12_gram162_left 0 0 0 7 (94839057151026) false = box27031_12_gram163_left := by decide +kernel

private def box27031_12_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram162_left 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box27031_12_gram163_right : Option (Grid 12) := box27031_12_gram163_rightRows.map Grid.ofRows
private theorem box27031_12_gram163_right_eq : splitChild? row27031Orientation.signs box27031_12_gram162_left 0 0 0 7 (94839057151026) true = box27031_12_gram163_right := by decide +kernel

private def box27031_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram163_left.bind (run row27031Orientation.signs 3 0x90a7a470a270))).map Grid.toRows)
private def box27031_12_gram164_run0 : Option (Grid 12) := box27031_12_gram164_run0Rows.map Grid.ofRows
private theorem box27031_12_gram164_run0_eq : (box27031_12_gram163_left.bind (run row27031Orientation.signs 3 0x90a7a470a270)) = box27031_12_gram164_run0 := by decide +kernel

private theorem box27031_12_gram164_run : box27031_12_gram163_left.bind (run row27031Orientation.signs 3 0x90a7a470a270) = box27031_12_gram164_run0 :=
  box27031_12_gram164_run0_eq

private def box27031_12_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram164_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram164_left : Option (Grid 12) := box27031_12_gram164_leftRows.map Grid.ofRows
private theorem box27031_12_gram164_left_eq : splitChild? row27031Orientation.signs box27031_12_gram164_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram164_left := by decide +kernel

private def box27031_12_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram164_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram164_right : Option (Grid 12) := box27031_12_gram164_rightRows.map Grid.ofRows
private theorem box27031_12_gram164_right_eq : splitChild? row27031Orientation.signs box27031_12_gram164_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram164_right := by decide +kernel

private def box27031_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram164_left.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a497))).map Grid.toRows)
private def box27031_12_gram165_run0 : Option (Grid 12) := box27031_12_gram165_run0Rows.map Grid.ofRows
private theorem box27031_12_gram165_run0_eq : (box27031_12_gram164_left.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a497)) = box27031_12_gram165_run0 := by decide +kernel

private theorem box27031_12_gram165_run : box27031_12_gram164_left.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a497) = box27031_12_gram165_run0 :=
  box27031_12_gram165_run0_eq

def box27031_12_gram165 : Tree 12 := .close 6 0x209792a490a4a97442a0a497
private theorem box27031_12_gram165_checked : box27031_12_gram165.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram164_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram165_run (by decide +kernel)

private def box27031_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram164_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_12_gram166_run0 : Option (Grid 12) := box27031_12_gram166_run0Rows.map Grid.ofRows
private theorem box27031_12_gram166_run0_eq : (box27031_12_gram164_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_12_gram166_run0 := by decide +kernel

private theorem box27031_12_gram166_run : box27031_12_gram164_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_12_gram166_run0 :=
  box27031_12_gram166_run0_eq

def box27031_12_gram166 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_12_gram166_checked : box27031_12_gram166.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram164_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram166_run (by decide +kernel)

def box27031_12_gram164 : Tree 12 := .split 3 0x90a7a470a270 4 7 (-185840251373118) box27031_12_gram165 box27031_12_gram166
private theorem box27031_12_gram164_checked : box27031_12_gram164.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram163_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram164_run box27031_12_gram164_left_eq box27031_12_gram164_right_eq box27031_12_gram165_checked box27031_12_gram166_checked

private def box27031_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram163_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_12_gram167_run0 : Option (Grid 12) := box27031_12_gram167_run0Rows.map Grid.ofRows
private theorem box27031_12_gram167_run0_eq : (box27031_12_gram163_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_12_gram167_run0 := by decide +kernel

private theorem box27031_12_gram167_run : box27031_12_gram163_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_12_gram167_run0 :=
  box27031_12_gram167_run0_eq

private def box27031_12_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram167_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram167_left : Option (Grid 12) := box27031_12_gram167_leftRows.map Grid.ofRows
private theorem box27031_12_gram167_left_eq : splitChild? row27031Orientation.signs box27031_12_gram167_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram167_left := by decide +kernel

private def box27031_12_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram167_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram167_right : Option (Grid 12) := box27031_12_gram167_rightRows.map Grid.ofRows
private theorem box27031_12_gram167_right_eq : splitChild? row27031Orientation.signs box27031_12_gram167_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram167_right := by decide +kernel

private def box27031_12_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram167_left.bind (run row27031Orientation.signs 7 0x7094907292a090a4a974a497a470))).map Grid.toRows)
private def box27031_12_gram168_run0 : Option (Grid 12) := box27031_12_gram168_run0Rows.map Grid.ofRows
private theorem box27031_12_gram168_run0_eq : (box27031_12_gram167_left.bind (run row27031Orientation.signs 7 0x7094907292a090a4a974a497a470)) = box27031_12_gram168_run0 := by decide +kernel

private theorem box27031_12_gram168_run : box27031_12_gram167_left.bind (run row27031Orientation.signs 7 0x7094907292a090a4a974a497a470) = box27031_12_gram168_run0 :=
  box27031_12_gram168_run0_eq

def box27031_12_gram168 : Tree 12 := .close 7 0x7094907292a090a4a974a497a470
private theorem box27031_12_gram168_checked : box27031_12_gram168.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram167_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram168_run (by decide +kernel)

private def box27031_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram167_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_12_gram169_run0 : Option (Grid 12) := box27031_12_gram169_run0Rows.map Grid.ofRows
private theorem box27031_12_gram169_run0_eq : (box27031_12_gram167_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_12_gram169_run0 := by decide +kernel

private theorem box27031_12_gram169_run : box27031_12_gram167_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_12_gram169_run0 :=
  box27031_12_gram169_run0_eq

def box27031_12_gram169 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_12_gram169_checked : box27031_12_gram169.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram167_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram169_run (by decide +kernel)

def box27031_12_gram167 : Tree 12 := .split 2 0x90a7a270 4 7 (-185840251373118) box27031_12_gram168 box27031_12_gram169
private theorem box27031_12_gram167_checked : box27031_12_gram167.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram163_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram167_run box27031_12_gram167_left_eq box27031_12_gram167_right_eq box27031_12_gram168_checked box27031_12_gram169_checked

def box27031_12_gram163 : Tree 12 := .split 0 0x0 0 7 (94839057151026) box27031_12_gram164 box27031_12_gram167
private theorem box27031_12_gram163_checked : box27031_12_gram163.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram162_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram163_run box27031_12_gram163_left_eq box27031_12_gram163_right_eq box27031_12_gram164_checked box27031_12_gram167_checked

private def box27031_12_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram162_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_12_gram170_run0 : Option (Grid 12) := box27031_12_gram170_run0Rows.map Grid.ofRows
private theorem box27031_12_gram170_run0_eq : (box27031_12_gram162_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_12_gram170_run0 := by decide +kernel

private theorem box27031_12_gram170_run : box27031_12_gram162_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_12_gram170_run0 :=
  box27031_12_gram170_run0_eq

private def box27031_12_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram170_run0 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box27031_12_gram170_left : Option (Grid 12) := box27031_12_gram170_leftRows.map Grid.ofRows
private theorem box27031_12_gram170_left_eq : splitChild? row27031Orientation.signs box27031_12_gram170_run0 0 0 0 7 (94839057151026) false = box27031_12_gram170_left := by decide +kernel

private def box27031_12_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram170_run0 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box27031_12_gram170_right : Option (Grid 12) := box27031_12_gram170_rightRows.map Grid.ofRows
private theorem box27031_12_gram170_right_eq : splitChild? row27031Orientation.signs box27031_12_gram170_run0 0 0 0 7 (94839057151026) true = box27031_12_gram170_right := by decide +kernel

private def box27031_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram170_left.bind (run row27031Orientation.signs 3 0x90a7a470a270))).map Grid.toRows)
private def box27031_12_gram171_run0 : Option (Grid 12) := box27031_12_gram171_run0Rows.map Grid.ofRows
private theorem box27031_12_gram171_run0_eq : (box27031_12_gram170_left.bind (run row27031Orientation.signs 3 0x90a7a470a270)) = box27031_12_gram171_run0 := by decide +kernel

private theorem box27031_12_gram171_run : box27031_12_gram170_left.bind (run row27031Orientation.signs 3 0x90a7a470a270) = box27031_12_gram171_run0 :=
  box27031_12_gram171_run0_eq

private def box27031_12_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram171_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram171_left : Option (Grid 12) := box27031_12_gram171_leftRows.map Grid.ofRows
private theorem box27031_12_gram171_left_eq : splitChild? row27031Orientation.signs box27031_12_gram171_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram171_left := by decide +kernel

private def box27031_12_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram171_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram171_right : Option (Grid 12) := box27031_12_gram171_rightRows.map Grid.ofRows
private theorem box27031_12_gram171_right_eq : splitChild? row27031Orientation.signs box27031_12_gram171_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram171_right := by decide +kernel

private def box27031_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram171_left.bind (run row27031Orientation.signs 6 0x429792a4a97442a0a4974270))).map Grid.toRows)
private def box27031_12_gram172_run0 : Option (Grid 12) := box27031_12_gram172_run0Rows.map Grid.ofRows
private theorem box27031_12_gram172_run0_eq : (box27031_12_gram171_left.bind (run row27031Orientation.signs 6 0x429792a4a97442a0a4974270)) = box27031_12_gram172_run0 := by decide +kernel

private theorem box27031_12_gram172_run : box27031_12_gram171_left.bind (run row27031Orientation.signs 6 0x429792a4a97442a0a4974270) = box27031_12_gram172_run0 :=
  box27031_12_gram172_run0_eq

def box27031_12_gram172 : Tree 12 := .close 6 0x429792a4a97442a0a4974270
private theorem box27031_12_gram172_checked : box27031_12_gram172.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram171_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram172_run (by decide +kernel)

private def box27031_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram171_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_12_gram173_run0 : Option (Grid 12) := box27031_12_gram173_run0Rows.map Grid.ofRows
private theorem box27031_12_gram173_run0_eq : (box27031_12_gram171_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_12_gram173_run0 := by decide +kernel

private theorem box27031_12_gram173_run : box27031_12_gram171_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_12_gram173_run0 :=
  box27031_12_gram173_run0_eq

def box27031_12_gram173 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_12_gram173_checked : box27031_12_gram173.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram171_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram173_run (by decide +kernel)

def box27031_12_gram171 : Tree 12 := .split 3 0x90a7a470a270 4 7 (-185840251373118) box27031_12_gram172 box27031_12_gram173
private theorem box27031_12_gram171_checked : box27031_12_gram171.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram170_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram171_run box27031_12_gram171_left_eq box27031_12_gram171_right_eq box27031_12_gram172_checked box27031_12_gram173_checked

private def box27031_12_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram170_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_12_gram174_run0 : Option (Grid 12) := box27031_12_gram174_run0Rows.map Grid.ofRows
private theorem box27031_12_gram174_run0_eq : (box27031_12_gram170_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_12_gram174_run0 := by decide +kernel

private theorem box27031_12_gram174_run : box27031_12_gram170_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_12_gram174_run0 :=
  box27031_12_gram174_run0_eq

private def box27031_12_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram174_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram174_left : Option (Grid 12) := box27031_12_gram174_leftRows.map Grid.ofRows
private theorem box27031_12_gram174_left_eq : splitChild? row27031Orientation.signs box27031_12_gram174_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram174_left := by decide +kernel

private def box27031_12_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram174_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram174_right : Option (Grid 12) := box27031_12_gram174_rightRows.map Grid.ofRows
private theorem box27031_12_gram174_right_eq : splitChild? row27031Orientation.signs box27031_12_gram174_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram174_right := by decide +kernel

private def box27031_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram174_left.bind (run row27031Orientation.signs 18 0x90439072934193a092a0a940914090a4a97491749072a34092a7a4977194a974a4707140))).map Grid.toRows)
private def box27031_12_gram175_run0 : Option (Grid 12) := box27031_12_gram175_run0Rows.map Grid.ofRows
private theorem box27031_12_gram175_run0_eq : (box27031_12_gram174_left.bind (run row27031Orientation.signs 18 0x90439072934193a092a0a940914090a4a97491749072a34092a7a4977194a974a4707140)) = box27031_12_gram175_run0 := by decide +kernel

private theorem box27031_12_gram175_run : box27031_12_gram174_left.bind (run row27031Orientation.signs 18 0x90439072934193a092a0a940914090a4a97491749072a34092a7a4977194a974a4707140) = box27031_12_gram175_run0 :=
  box27031_12_gram175_run0_eq

def box27031_12_gram175 : Tree 12 := .close 18 0x90439072934193a092a0a940914090a4a97491749072a34092a7a4977194a974a4707140
private theorem box27031_12_gram175_checked : box27031_12_gram175.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram174_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram175_run (by decide +kernel)

private def box27031_12_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram174_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470))).map Grid.toRows)
private def box27031_12_gram176_run0 : Option (Grid 12) := box27031_12_gram176_run0Rows.map Grid.ofRows
private theorem box27031_12_gram176_run0_eq : (box27031_12_gram174_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470)) = box27031_12_gram176_run0 := by decide +kernel

private theorem box27031_12_gram176_run : box27031_12_gram174_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470) = box27031_12_gram176_run0 :=
  box27031_12_gram176_run0_eq

def box27031_12_gram176 : Tree 12 := .close 5 0xa92092a790a4a974a470
private theorem box27031_12_gram176_checked : box27031_12_gram176.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram174_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram176_run (by decide +kernel)

def box27031_12_gram174 : Tree 12 := .split 2 0x90a7a270 4 7 (-185840251373118) box27031_12_gram175 box27031_12_gram176
private theorem box27031_12_gram174_checked : box27031_12_gram174.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram170_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram174_run box27031_12_gram174_left_eq box27031_12_gram174_right_eq box27031_12_gram175_checked box27031_12_gram176_checked

def box27031_12_gram170 : Tree 12 := .split 1 0xa430 0 7 (94839057151026) box27031_12_gram171 box27031_12_gram174
private theorem box27031_12_gram170_checked : box27031_12_gram170.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram162_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram170_run box27031_12_gram170_left_eq box27031_12_gram170_right_eq box27031_12_gram171_checked box27031_12_gram174_checked

def box27031_12_gram162 : Tree 12 := .split 1 0xa497 0 10 (-45218545106857) box27031_12_gram163 box27031_12_gram170
private theorem box27031_12_gram162_checked : box27031_12_gram162.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram161_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram162_run box27031_12_gram162_left_eq box27031_12_gram162_right_eq box27031_12_gram163_checked box27031_12_gram170_checked

private theorem box27031_12_gram177_run : box27031_12_gram161_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram161_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram161_right

private def box27031_12_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram161_right 0 0 0 10 (-45218545106857) false).map Grid.toRows)
private def box27031_12_gram177_left : Option (Grid 12) := box27031_12_gram177_leftRows.map Grid.ofRows
private theorem box27031_12_gram177_left_eq : splitChild? row27031Orientation.signs box27031_12_gram161_right 0 0 0 10 (-45218545106857) false = box27031_12_gram177_left := by decide +kernel

private def box27031_12_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram161_right 0 0 0 10 (-45218545106857) true).map Grid.toRows)
private def box27031_12_gram177_right : Option (Grid 12) := box27031_12_gram177_rightRows.map Grid.ofRows
private theorem box27031_12_gram177_right_eq : splitChild? row27031Orientation.signs box27031_12_gram161_right 0 0 0 10 (-45218545106857) true = box27031_12_gram177_right := by decide +kernel

private def box27031_12_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram177_left.bind (run row27031Orientation.signs 21 0xa420a497429792a1a940907292a1a9719041917471407130734073a021a0a340a140214042a0a470a270))).map Grid.toRows)
private def box27031_12_gram178_run0 : Option (Grid 12) := box27031_12_gram178_run0Rows.map Grid.ofRows
private theorem box27031_12_gram178_run0_eq : (box27031_12_gram177_left.bind (run row27031Orientation.signs 21 0xa420a497429792a1a940907292a1a9719041917471407130734073a021a0a340a140214042a0a470a270)) = box27031_12_gram178_run0 := by decide +kernel

private theorem box27031_12_gram178_run : box27031_12_gram177_left.bind (run row27031Orientation.signs 21 0xa420a497429792a1a940907292a1a9719041917471407130734073a021a0a340a140214042a0a470a270) = box27031_12_gram178_run0 :=
  box27031_12_gram178_run0_eq

def box27031_12_gram178 : Tree 12 := .close 21 0xa420a497429792a1a940907292a1a9719041917471407130734073a021a0a340a140214042a0a470a270
private theorem box27031_12_gram178_checked : box27031_12_gram178.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram177_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram178_run (by decide +kernel)

private def box27031_12_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram177_right.bind (run row27031Orientation.signs 8 0x917471407130734073a0a340a140a470))).map Grid.toRows)
private def box27031_12_gram179_run0 : Option (Grid 12) := box27031_12_gram179_run0Rows.map Grid.ofRows
private theorem box27031_12_gram179_run0_eq : (box27031_12_gram177_right.bind (run row27031Orientation.signs 8 0x917471407130734073a0a340a140a470)) = box27031_12_gram179_run0 := by decide +kernel

private theorem box27031_12_gram179_run : box27031_12_gram177_right.bind (run row27031Orientation.signs 8 0x917471407130734073a0a340a140a470) = box27031_12_gram179_run0 :=
  box27031_12_gram179_run0_eq

private def box27031_12_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram179_run0 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box27031_12_gram179_left : Option (Grid 12) := box27031_12_gram179_leftRows.map Grid.ofRows
private theorem box27031_12_gram179_left_eq : splitChild? row27031Orientation.signs box27031_12_gram179_run0 0 0 0 7 (94839057151026) false = box27031_12_gram179_left := by decide +kernel

private def box27031_12_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram179_run0 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box27031_12_gram179_right : Option (Grid 12) := box27031_12_gram179_rightRows.map Grid.ofRows
private theorem box27031_12_gram179_right_eq : splitChild? row27031Orientation.signs box27031_12_gram179_run0 0 0 0 7 (94839057151026) true = box27031_12_gram179_right := by decide +kernel

private def box27031_12_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram179_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a2707140))).map Grid.toRows)
private def box27031_12_gram180_run0 : Option (Grid 12) := box27031_12_gram180_run0Rows.map Grid.ofRows
private theorem box27031_12_gram180_run0_eq : (box27031_12_gram179_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a2707140)) = box27031_12_gram180_run0 := by decide +kernel

private theorem box27031_12_gram180_run : box27031_12_gram179_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a2707140) = box27031_12_gram180_run0 :=
  box27031_12_gram180_run0_eq

def box27031_12_gram180 : Tree 12 := .close 8 0x7420429792a1a97142a021a0a2707140
private theorem box27031_12_gram180_checked : box27031_12_gram180.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram179_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram180_run (by decide +kernel)

private def box27031_12_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram179_right.bind (run row27031Orientation.signs 7 0x429792a1a97142a021a0a2707140))).map Grid.toRows)
private def box27031_12_gram181_run0 : Option (Grid 12) := box27031_12_gram181_run0Rows.map Grid.ofRows
private theorem box27031_12_gram181_run0_eq : (box27031_12_gram179_right.bind (run row27031Orientation.signs 7 0x429792a1a97142a021a0a2707140)) = box27031_12_gram181_run0 := by decide +kernel

private theorem box27031_12_gram181_run : box27031_12_gram179_right.bind (run row27031Orientation.signs 7 0x429792a1a97142a021a0a2707140) = box27031_12_gram181_run0 :=
  box27031_12_gram181_run0_eq

def box27031_12_gram181 : Tree 12 := .close 7 0x429792a1a97142a021a0a2707140
private theorem box27031_12_gram181_checked : box27031_12_gram181.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram179_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram181_run (by decide +kernel)

def box27031_12_gram179 : Tree 12 := .split 8 0x917471407130734073a0a340a140a470 0 7 (94839057151026) box27031_12_gram180 box27031_12_gram181
private theorem box27031_12_gram179_checked : box27031_12_gram179.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram177_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram179_run box27031_12_gram179_left_eq box27031_12_gram179_right_eq box27031_12_gram180_checked box27031_12_gram181_checked

def box27031_12_gram177 : Tree 12 := .split 0 0x0 0 10 (-45218545106857) box27031_12_gram178 box27031_12_gram179
private theorem box27031_12_gram177_checked : box27031_12_gram177.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram161_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram177_run box27031_12_gram177_left_eq box27031_12_gram177_right_eq box27031_12_gram178_checked box27031_12_gram179_checked

def box27031_12_gram161 : Tree 12 := .split 0 0x0 4 7 (-163089952817595) box27031_12_gram162 box27031_12_gram177
private theorem box27031_12_gram161_checked : box27031_12_gram161.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram157_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram161_run box27031_12_gram161_left_eq box27031_12_gram161_right_eq box27031_12_gram162_checked box27031_12_gram177_checked

def box27031_12_gram157 : Tree 12 := .split 1 0xa430 0 7 (72088758595503) box27031_12_gram158 box27031_12_gram161
private theorem box27031_12_gram157_checked : box27031_12_gram157.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram109_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram157_run box27031_12_gram157_left_eq box27031_12_gram157_right_eq box27031_12_gram158_checked box27031_12_gram161_checked

def box27031_12_gram109 : Tree 12 := .split 2 0xa4977194 0 10 (-68557402938540) box27031_12_gram110 box27031_12_gram157
private theorem box27031_12_gram109_checked : box27031_12_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram108_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram109_run box27031_12_gram109_left_eq box27031_12_gram109_right_eq box27031_12_gram110_checked box27031_12_gram157_checked

private theorem box27031_12_gram182_run : box27031_12_gram108_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram108_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram108_right

private def box27031_12_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram108_right 0 0 0 10 (-68557402938540) false).map Grid.toRows)
private def box27031_12_gram182_left : Option (Grid 12) := box27031_12_gram182_leftRows.map Grid.ofRows
private theorem box27031_12_gram182_left_eq : splitChild? row27031Orientation.signs box27031_12_gram108_right 0 0 0 10 (-68557402938540) false = box27031_12_gram182_left := by decide +kernel

private def box27031_12_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram108_right 0 0 0 10 (-68557402938540) true).map Grid.toRows)
private def box27031_12_gram182_right : Option (Grid 12) := box27031_12_gram182_rightRows.map Grid.ofRows
private theorem box27031_12_gram182_right_eq : splitChild? row27031Orientation.signs box27031_12_gram108_right 0 0 0 10 (-68557402938540) true = box27031_12_gram182_right := by decide +kernel

private def box27031_12_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram182_left.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_12_gram183_run0 : Option (Grid 12) := box27031_12_gram183_run0Rows.map Grid.ofRows
private theorem box27031_12_gram183_run0_eq : (box27031_12_gram182_left.bind (run row27031Orientation.signs 1 0xa410)) = box27031_12_gram183_run0 := by decide +kernel

private theorem box27031_12_gram183_run : box27031_12_gram182_left.bind (run row27031Orientation.signs 1 0xa410) = box27031_12_gram183_run0 :=
  box27031_12_gram183_run0_eq

private def box27031_12_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram183_run0 0 0 0 7 (72088758595503) false).map Grid.toRows)
private def box27031_12_gram183_left : Option (Grid 12) := box27031_12_gram183_leftRows.map Grid.ofRows
private theorem box27031_12_gram183_left_eq : splitChild? row27031Orientation.signs box27031_12_gram183_run0 0 0 0 7 (72088758595503) false = box27031_12_gram183_left := by decide +kernel

private def box27031_12_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram183_run0 0 0 0 7 (72088758595503) true).map Grid.toRows)
private def box27031_12_gram183_right : Option (Grid 12) := box27031_12_gram183_rightRows.map Grid.ofRows
private theorem box27031_12_gram183_right_eq : splitChild? row27031Orientation.signs box27031_12_gram183_run0 0 0 0 7 (72088758595503) true = box27031_12_gram183_right := by decide +kernel

private def box27031_12_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram183_left.bind (run row27031Orientation.signs 13 0xa074a041a470a430a3707340734171407130734173a071407120))).map Grid.toRows)
private def box27031_12_gram184_run0 : Option (Grid 12) := box27031_12_gram184_run0Rows.map Grid.ofRows
private theorem box27031_12_gram184_run0_eq : (box27031_12_gram183_left.bind (run row27031Orientation.signs 13 0xa074a041a470a430a3707340734171407130734173a071407120)) = box27031_12_gram184_run0 := by decide +kernel

private theorem box27031_12_gram184_run : box27031_12_gram183_left.bind (run row27031Orientation.signs 13 0xa074a041a470a430a3707340734171407130734173a071407120) = box27031_12_gram184_run0 :=
  box27031_12_gram184_run0_eq

def box27031_12_gram184 : Tree 12 := .close 13 0xa074a041a470a430a3707340734171407130734173a071407120
private theorem box27031_12_gram184_checked : box27031_12_gram184.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram183_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram184_run (by decide +kernel)

private def box27031_12_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram183_right.bind (run row27031Orientation.signs 2 0x73407120))).map Grid.toRows)
private def box27031_12_gram185_run0 : Option (Grid 12) := box27031_12_gram185_run0Rows.map Grid.ofRows
private theorem box27031_12_gram185_run0_eq : (box27031_12_gram183_right.bind (run row27031Orientation.signs 2 0x73407120)) = box27031_12_gram185_run0 := by decide +kernel

private theorem box27031_12_gram185_run : box27031_12_gram183_right.bind (run row27031Orientation.signs 2 0x73407120) = box27031_12_gram185_run0 :=
  box27031_12_gram185_run0_eq

private def box27031_12_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram185_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27031_12_gram185_left : Option (Grid 12) := box27031_12_gram185_leftRows.map Grid.ofRows
private theorem box27031_12_gram185_left_eq : splitChild? row27031Orientation.signs box27031_12_gram185_run0 0 0 4 7 (-72088758595504) false = box27031_12_gram185_left := by decide +kernel

private def box27031_12_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram185_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27031_12_gram185_right : Option (Grid 12) := box27031_12_gram185_rightRows.map Grid.ofRows
private theorem box27031_12_gram185_right_eq : splitChild? row27031Orientation.signs box27031_12_gram185_run0 0 0 4 7 (-72088758595504) true = box27031_12_gram185_right := by decide +kernel

private theorem box27031_12_gram186_run : box27031_12_gram185_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram185_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram185_left

private def box27031_12_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram185_left 0 0 0 10 (-91896260770224) false).map Grid.toRows)
private def box27031_12_gram186_left : Option (Grid 12) := box27031_12_gram186_leftRows.map Grid.ofRows
private theorem box27031_12_gram186_left_eq : splitChild? row27031Orientation.signs box27031_12_gram185_left 0 0 0 10 (-91896260770224) false = box27031_12_gram186_left := by decide +kernel

private def box27031_12_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram185_left 0 0 0 10 (-91896260770224) true).map Grid.toRows)
private def box27031_12_gram186_right : Option (Grid 12) := box27031_12_gram186_rightRows.map Grid.ofRows
private theorem box27031_12_gram186_right_eq : splitChild? row27031Orientation.signs box27031_12_gram185_left 0 0 0 10 (-91896260770224) true = box27031_12_gram186_right := by decide +kernel

private def box27031_12_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram186_left.bind (run row27031Orientation.signs 4 0x74a0a470a430a410))).map Grid.toRows)
private def box27031_12_gram187_run0 : Option (Grid 12) := box27031_12_gram187_run0Rows.map Grid.ofRows
private theorem box27031_12_gram187_run0_eq : (box27031_12_gram186_left.bind (run row27031Orientation.signs 4 0x74a0a470a430a410)) = box27031_12_gram187_run0 := by decide +kernel

private theorem box27031_12_gram187_run : box27031_12_gram186_left.bind (run row27031Orientation.signs 4 0x74a0a470a430a410) = box27031_12_gram187_run0 :=
  box27031_12_gram187_run0_eq

def box27031_12_gram187 : Tree 12 := .close 4 0x74a0a470a430a410
private theorem box27031_12_gram187_checked : box27031_12_gram187.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram186_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram187_run (by decide +kernel)

private def box27031_12_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram186_right.bind (run row27031Orientation.signs 2 0xa430a410))).map Grid.toRows)
private def box27031_12_gram188_run0 : Option (Grid 12) := box27031_12_gram188_run0Rows.map Grid.ofRows
private theorem box27031_12_gram188_run0_eq : (box27031_12_gram186_right.bind (run row27031Orientation.signs 2 0xa430a410)) = box27031_12_gram188_run0 := by decide +kernel

private theorem box27031_12_gram188_run : box27031_12_gram186_right.bind (run row27031Orientation.signs 2 0xa430a410) = box27031_12_gram188_run0 :=
  box27031_12_gram188_run0_eq

private def box27031_12_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram188_run0 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box27031_12_gram188_left : Option (Grid 12) := box27031_12_gram188_leftRows.map Grid.ofRows
private theorem box27031_12_gram188_left_eq : splitChild? row27031Orientation.signs box27031_12_gram188_run0 0 0 0 7 (94839057151026) false = box27031_12_gram188_left := by decide +kernel

private def box27031_12_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram188_run0 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box27031_12_gram188_right : Option (Grid 12) := box27031_12_gram188_rightRows.map Grid.ofRows
private theorem box27031_12_gram188_right_eq : splitChild? row27031Orientation.signs box27031_12_gram188_run0 0 0 0 7 (94839057151026) true = box27031_12_gram188_right := by decide +kernel

private def box27031_12_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram188_left.bind (run row27031Orientation.signs 2 0xa041a470))).map Grid.toRows)
private def box27031_12_gram189_run0 : Option (Grid 12) := box27031_12_gram189_run0Rows.map Grid.ofRows
private theorem box27031_12_gram189_run0_eq : (box27031_12_gram188_left.bind (run row27031Orientation.signs 2 0xa041a470)) = box27031_12_gram189_run0 := by decide +kernel

private theorem box27031_12_gram189_run : box27031_12_gram188_left.bind (run row27031Orientation.signs 2 0xa041a470) = box27031_12_gram189_run0 :=
  box27031_12_gram189_run0_eq

def box27031_12_gram189 : Tree 12 := .close 2 0xa041a470
private theorem box27031_12_gram189_checked : box27031_12_gram189.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram188_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram189_run (by decide +kernel)

private def box27031_12_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram188_right.bind (run row27031Orientation.signs 10 0x209792a490a4a9749274907474a042a0a470a270))).map Grid.toRows)
private def box27031_12_gram190_run0 : Option (Grid 12) := box27031_12_gram190_run0Rows.map Grid.ofRows
private theorem box27031_12_gram190_run0_eq : (box27031_12_gram188_right.bind (run row27031Orientation.signs 10 0x209792a490a4a9749274907474a042a0a470a270)) = box27031_12_gram190_run0 := by decide +kernel

private theorem box27031_12_gram190_run : box27031_12_gram188_right.bind (run row27031Orientation.signs 10 0x209792a490a4a9749274907474a042a0a470a270) = box27031_12_gram190_run0 :=
  box27031_12_gram190_run0_eq

def box27031_12_gram190 : Tree 12 := .close 10 0x209792a490a4a9749274907474a042a0a470a270
private theorem box27031_12_gram190_checked : box27031_12_gram190.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram188_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram190_run (by decide +kernel)

def box27031_12_gram188 : Tree 12 := .split 2 0xa430a410 0 7 (94839057151026) box27031_12_gram189 box27031_12_gram190
private theorem box27031_12_gram188_checked : box27031_12_gram188.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram186_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram188_run box27031_12_gram188_left_eq box27031_12_gram188_right_eq box27031_12_gram189_checked box27031_12_gram190_checked

def box27031_12_gram186 : Tree 12 := .split 0 0x0 0 10 (-91896260770224) box27031_12_gram187 box27031_12_gram188
private theorem box27031_12_gram186_checked : box27031_12_gram186.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram185_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram186_run box27031_12_gram186_left_eq box27031_12_gram186_right_eq box27031_12_gram187_checked box27031_12_gram188_checked

private def box27031_12_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram185_right.bind (run row27031Orientation.signs 7 0x743173a0a34071307341a4707140))).map Grid.toRows)
private def box27031_12_gram191_run0 : Option (Grid 12) := box27031_12_gram191_run0Rows.map Grid.ofRows
private theorem box27031_12_gram191_run0_eq : (box27031_12_gram185_right.bind (run row27031Orientation.signs 7 0x743173a0a34071307341a4707140)) = box27031_12_gram191_run0 := by decide +kernel

private theorem box27031_12_gram191_run : box27031_12_gram185_right.bind (run row27031Orientation.signs 7 0x743173a0a34071307341a4707140) = box27031_12_gram191_run0 :=
  box27031_12_gram191_run0_eq

def box27031_12_gram191 : Tree 12 := .close 7 0x743173a0a34071307341a4707140
private theorem box27031_12_gram191_checked : box27031_12_gram191.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram185_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram191_run (by decide +kernel)

def box27031_12_gram185 : Tree 12 := .split 2 0x73407120 4 7 (-72088758595504) box27031_12_gram186 box27031_12_gram191
private theorem box27031_12_gram185_checked : box27031_12_gram185.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram183_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram185_run box27031_12_gram185_left_eq box27031_12_gram185_right_eq box27031_12_gram186_checked box27031_12_gram191_checked

def box27031_12_gram183 : Tree 12 := .split 1 0xa410 0 7 (72088758595503) box27031_12_gram184 box27031_12_gram185
private theorem box27031_12_gram183_checked : box27031_12_gram183.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram182_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram183_run box27031_12_gram183_left_eq box27031_12_gram183_right_eq box27031_12_gram184_checked box27031_12_gram185_checked

private def box27031_12_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram182_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_12_gram192_run0 : Option (Grid 12) := box27031_12_gram192_run0Rows.map Grid.ofRows
private theorem box27031_12_gram192_run0_eq : (box27031_12_gram182_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_12_gram192_run0 := by decide +kernel

private theorem box27031_12_gram192_run : box27031_12_gram182_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_12_gram192_run0 :=
  box27031_12_gram192_run0_eq

private def box27031_12_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram192_run0 0 0 0 7 (72088758595503) false).map Grid.toRows)
private def box27031_12_gram192_left : Option (Grid 12) := box27031_12_gram192_leftRows.map Grid.ofRows
private theorem box27031_12_gram192_left_eq : splitChild? row27031Orientation.signs box27031_12_gram192_run0 0 0 0 7 (72088758595503) false = box27031_12_gram192_left := by decide +kernel

private def box27031_12_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram192_run0 0 0 0 7 (72088758595503) true).map Grid.toRows)
private def box27031_12_gram192_right : Option (Grid 12) := box27031_12_gram192_rightRows.map Grid.ofRows
private theorem box27031_12_gram192_right_eq : splitChild? row27031Orientation.signs box27031_12_gram192_run0 0 0 0 7 (72088758595503) true = box27031_12_gram192_right := by decide +kernel

private def box27031_12_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram192_left.bind (run row27031Orientation.signs 18 0xa084a07484a0a480804384a0a470a43080a3a37073407341714071307341734071407120))).map Grid.toRows)
private def box27031_12_gram193_run0 : Option (Grid 12) := box27031_12_gram193_run0Rows.map Grid.ofRows
private theorem box27031_12_gram193_run0_eq : (box27031_12_gram192_left.bind (run row27031Orientation.signs 18 0xa084a07484a0a480804384a0a470a43080a3a37073407341714071307341734071407120)) = box27031_12_gram193_run0 := by decide +kernel

private theorem box27031_12_gram193_run : box27031_12_gram192_left.bind (run row27031Orientation.signs 18 0xa084a07484a0a480804384a0a470a43080a3a37073407341714071307341734071407120) = box27031_12_gram193_run0 :=
  box27031_12_gram193_run0_eq

def box27031_12_gram193 : Tree 12 := .close 18 0xa084a07484a0a480804384a0a470a43080a3a37073407341714071307341734071407120
private theorem box27031_12_gram193_checked : box27031_12_gram193.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram192_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram193_run (by decide +kernel)

private def box27031_12_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram192_right.bind (run row27031Orientation.signs 2 0x73407120))).map Grid.toRows)
private def box27031_12_gram194_run0 : Option (Grid 12) := box27031_12_gram194_run0Rows.map Grid.ofRows
private theorem box27031_12_gram194_run0_eq : (box27031_12_gram192_right.bind (run row27031Orientation.signs 2 0x73407120)) = box27031_12_gram194_run0 := by decide +kernel

private theorem box27031_12_gram194_run : box27031_12_gram192_right.bind (run row27031Orientation.signs 2 0x73407120) = box27031_12_gram194_run0 :=
  box27031_12_gram194_run0_eq

private def box27031_12_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram194_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27031_12_gram194_left : Option (Grid 12) := box27031_12_gram194_leftRows.map Grid.ofRows
private theorem box27031_12_gram194_left_eq : splitChild? row27031Orientation.signs box27031_12_gram194_run0 0 0 4 7 (-72088758595504) false = box27031_12_gram194_left := by decide +kernel

private def box27031_12_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram194_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27031_12_gram194_right : Option (Grid 12) := box27031_12_gram194_rightRows.map Grid.ofRows
private theorem box27031_12_gram194_right_eq : splitChild? row27031Orientation.signs box27031_12_gram194_run0 0 0 4 7 (-72088758595504) true = box27031_12_gram194_right := by decide +kernel

private def box27031_12_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram194_left.bind (run row27031Orientation.signs 2 0xa4977140))).map Grid.toRows)
private def box27031_12_gram195_run0 : Option (Grid 12) := box27031_12_gram195_run0Rows.map Grid.ofRows
private theorem box27031_12_gram195_run0_eq : (box27031_12_gram194_left.bind (run row27031Orientation.signs 2 0xa4977140)) = box27031_12_gram195_run0 := by decide +kernel

private theorem box27031_12_gram195_run : box27031_12_gram194_left.bind (run row27031Orientation.signs 2 0xa4977140) = box27031_12_gram195_run0 :=
  box27031_12_gram195_run0_eq

private def box27031_12_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram195_run0 0 0 0 10 (-45218545106857) false).map Grid.toRows)
private def box27031_12_gram195_left : Option (Grid 12) := box27031_12_gram195_leftRows.map Grid.ofRows
private theorem box27031_12_gram195_left_eq : splitChild? row27031Orientation.signs box27031_12_gram195_run0 0 0 0 10 (-45218545106857) false = box27031_12_gram195_left := by decide +kernel

private def box27031_12_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram195_run0 0 0 0 10 (-45218545106857) true).map Grid.toRows)
private def box27031_12_gram195_right : Option (Grid 12) := box27031_12_gram195_rightRows.map Grid.ofRows
private theorem box27031_12_gram195_right_eq : splitChild? row27031Orientation.signs box27031_12_gram195_run0 0 0 0 10 (-45218545106857) true = box27031_12_gram195_right := by decide +kernel

private def box27031_12_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram195_left.bind (run row27031Orientation.signs 18 0x429792a174a042a0a4808430917480a321a0a340a140714071a4a974a470a270a430a310))).map Grid.toRows)
private def box27031_12_gram196_run0 : Option (Grid 12) := box27031_12_gram196_run0Rows.map Grid.ofRows
private theorem box27031_12_gram196_run0_eq : (box27031_12_gram195_left.bind (run row27031Orientation.signs 18 0x429792a174a042a0a4808430917480a321a0a340a140714071a4a974a470a270a430a310)) = box27031_12_gram196_run0 := by decide +kernel

private theorem box27031_12_gram196_run : box27031_12_gram195_left.bind (run row27031Orientation.signs 18 0x429792a174a042a0a4808430917480a321a0a340a140714071a4a974a470a270a430a310) = box27031_12_gram196_run0 :=
  box27031_12_gram196_run0_eq

def box27031_12_gram196 : Tree 12 := .close 18 0x429792a174a042a0a4808430917480a321a0a340a140714071a4a974a470a270a430a310
private theorem box27031_12_gram196_checked : box27031_12_gram196.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram195_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram196_run (by decide +kernel)

private def box27031_12_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram195_right.bind (run row27031Orientation.signs 21 0xa074704274a042a0a48074204297804392a184a042a0917480a321a0a340a14071a4a974a470a270a430))).map Grid.toRows)
private def box27031_12_gram197_run0 : Option (Grid 12) := box27031_12_gram197_run0Rows.map Grid.ofRows
private theorem box27031_12_gram197_run0_eq : (box27031_12_gram195_right.bind (run row27031Orientation.signs 21 0xa074704274a042a0a48074204297804392a184a042a0917480a321a0a340a14071a4a974a470a270a430)) = box27031_12_gram197_run0 := by decide +kernel

private theorem box27031_12_gram197_run : box27031_12_gram195_right.bind (run row27031Orientation.signs 21 0xa074704274a042a0a48074204297804392a184a042a0917480a321a0a340a14071a4a974a470a270a430) = box27031_12_gram197_run0 :=
  box27031_12_gram197_run0_eq

def box27031_12_gram197 : Tree 12 := .close 21 0xa074704274a042a0a48074204297804392a184a042a0917480a321a0a340a14071a4a974a470a270a430
private theorem box27031_12_gram197_checked : box27031_12_gram197.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram195_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram197_run (by decide +kernel)

def box27031_12_gram195 : Tree 12 := .split 2 0xa4977140 0 10 (-45218545106857) box27031_12_gram196 box27031_12_gram197
private theorem box27031_12_gram195_checked : box27031_12_gram195.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram194_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram195_run box27031_12_gram195_left_eq box27031_12_gram195_right_eq box27031_12_gram196_checked box27031_12_gram197_checked

private def box27031_12_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram194_right.bind (run row27031Orientation.signs 17 0x807487a1804187a084a0a140a41080a3a041a470a370a47173417140713073417140))).map Grid.toRows)
private def box27031_12_gram198_run0 : Option (Grid 12) := box27031_12_gram198_run0Rows.map Grid.ofRows
private theorem box27031_12_gram198_run0_eq : (box27031_12_gram194_right.bind (run row27031Orientation.signs 17 0x807487a1804187a084a0a140a41080a3a041a470a370a47173417140713073417140)) = box27031_12_gram198_run0 := by decide +kernel

private theorem box27031_12_gram198_run : box27031_12_gram194_right.bind (run row27031Orientation.signs 17 0x807487a1804187a084a0a140a41080a3a041a470a370a47173417140713073417140) = box27031_12_gram198_run0 :=
  box27031_12_gram198_run0_eq

def box27031_12_gram198 : Tree 12 := .close 17 0x807487a1804187a084a0a140a41080a3a041a470a370a47173417140713073417140
private theorem box27031_12_gram198_checked : box27031_12_gram198.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram194_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram198_run (by decide +kernel)

def box27031_12_gram194 : Tree 12 := .split 2 0x73407120 4 7 (-72088758595504) box27031_12_gram195 box27031_12_gram198
private theorem box27031_12_gram194_checked : box27031_12_gram194.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram192_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram194_run box27031_12_gram194_left_eq box27031_12_gram194_right_eq box27031_12_gram195_checked box27031_12_gram198_checked

def box27031_12_gram192 : Tree 12 := .split 2 0xa130a410 0 7 (72088758595503) box27031_12_gram193 box27031_12_gram194
private theorem box27031_12_gram192_checked : box27031_12_gram192.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram182_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram192_run box27031_12_gram192_left_eq box27031_12_gram192_right_eq box27031_12_gram193_checked box27031_12_gram194_checked

def box27031_12_gram182 : Tree 12 := .split 0 0x0 0 10 (-68557402938540) box27031_12_gram183 box27031_12_gram192
private theorem box27031_12_gram182_checked : box27031_12_gram182.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram108_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram182_run box27031_12_gram182_left_eq box27031_12_gram182_right_eq box27031_12_gram183_checked box27031_12_gram192_checked

def box27031_12_gram108 : Tree 12 := .split 1 0x9072 4 7 (-117589355706549) box27031_12_gram109 box27031_12_gram182
theorem box27031_12_gram108_checked : box27031_12_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram107_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram108_run box27031_12_gram108_left_eq box27031_12_gram108_right_eq box27031_12_gram109_checked box27031_12_gram182_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
