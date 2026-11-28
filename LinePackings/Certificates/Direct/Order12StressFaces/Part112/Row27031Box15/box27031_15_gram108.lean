module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.Bounds

/-! # Gram checks for row 27031 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram107_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_15_gram108_run0 : Option (Grid 12) := box27031_15_gram108_run0Rows.map Grid.ofRows
private theorem box27031_15_gram108_run0_eq : (box27031_15_gram107_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_15_gram108_run0 := by decide +kernel

private theorem box27031_15_gram108_run : box27031_15_gram107_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_15_gram108_run0 :=
  box27031_15_gram108_run0_eq

private def box27031_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram108_run0 0 0 4 7 (-119787614801521) false).map Grid.toRows)
private def box27031_15_gram108_left : Option (Grid 12) := box27031_15_gram108_leftRows.map Grid.ofRows
private theorem box27031_15_gram108_left_eq : splitChild? row27031Orientation.signs box27031_15_gram108_run0 0 0 4 7 (-119787614801521) false = box27031_15_gram108_left := by decide +kernel

private def box27031_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram108_run0 0 0 4 7 (-119787614801521) true).map Grid.toRows)
private def box27031_15_gram108_right : Option (Grid 12) := box27031_15_gram108_rightRows.map Grid.ofRows
private theorem box27031_15_gram108_right_eq : splitChild? row27031Orientation.signs box27031_15_gram108_run0 0 0 4 7 (-119787614801521) true = box27031_15_gram108_right := by decide +kernel

private def box27031_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram108_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_15_gram109_run0 : Option (Grid 12) := box27031_15_gram109_run0Rows.map Grid.ofRows
private theorem box27031_15_gram109_run0_eq : (box27031_15_gram108_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_15_gram109_run0 := by decide +kernel

private theorem box27031_15_gram109_run : box27031_15_gram108_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_15_gram109_run0 :=
  box27031_15_gram109_run0_eq

private def box27031_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram109_run0 0 0 0 10 (-70647831499354) false).map Grid.toRows)
private def box27031_15_gram109_left : Option (Grid 12) := box27031_15_gram109_leftRows.map Grid.ofRows
private theorem box27031_15_gram109_left_eq : splitChild? row27031Orientation.signs box27031_15_gram109_run0 0 0 0 10 (-70647831499354) false = box27031_15_gram109_left := by decide +kernel

private def box27031_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram109_run0 0 0 0 10 (-70647831499354) true).map Grid.toRows)
private def box27031_15_gram109_right : Option (Grid 12) := box27031_15_gram109_rightRows.map Grid.ofRows
private theorem box27031_15_gram109_right_eq : splitChild? row27031Orientation.signs box27031_15_gram109_run0 0 0 0 10 (-70647831499354) true = box27031_15_gram109_right := by decide +kernel

private theorem box27031_15_gram110_run : box27031_15_gram109_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram109_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram109_left

private def box27031_15_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram109_left 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box27031_15_gram110_left : Option (Grid 12) := box27031_15_gram110_leftRows.map Grid.ofRows
private theorem box27031_15_gram110_left_eq : splitChild? row27031Orientation.signs box27031_15_gram109_left 0 0 0 7 (74831993377561) false = box27031_15_gram110_left := by decide +kernel

private def box27031_15_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram109_left 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box27031_15_gram110_right : Option (Grid 12) := box27031_15_gram110_rightRows.map Grid.ofRows
private theorem box27031_15_gram110_right_eq : splitChild? row27031Orientation.signs box27031_15_gram109_left 0 0 0 7 (74831993377561) true = box27031_15_gram110_right := by decide +kernel

private theorem box27031_15_gram111_run : box27031_15_gram110_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram110_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram110_left

private def box27031_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram110_left 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram111_left : Option (Grid 12) := box27031_15_gram111_leftRows.map Grid.ofRows
private theorem box27031_15_gram111_left_eq : splitChild? row27031Orientation.signs box27031_15_gram110_left 0 0 4 7 (-164743236225480) false = box27031_15_gram111_left := by decide +kernel

private def box27031_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram110_left 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram111_right : Option (Grid 12) := box27031_15_gram111_rightRows.map Grid.ofRows
private theorem box27031_15_gram111_right_eq : splitChild? row27031Orientation.signs box27031_15_gram110_left 0 0 4 7 (-164743236225480) true = box27031_15_gram111_right := by decide +kernel

private def box27031_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram111_left.bind (run row27031Orientation.signs 5 0x90419174a49771947140))).map Grid.toRows)
private def box27031_15_gram112_run0 : Option (Grid 12) := box27031_15_gram112_run0Rows.map Grid.ofRows
private theorem box27031_15_gram112_run0_eq : (box27031_15_gram111_left.bind (run row27031Orientation.signs 5 0x90419174a49771947140)) = box27031_15_gram112_run0 := by decide +kernel

private theorem box27031_15_gram112_run : box27031_15_gram111_left.bind (run row27031Orientation.signs 5 0x90419174a49771947140) = box27031_15_gram112_run0 :=
  box27031_15_gram112_run0_eq

private def box27031_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram112_run0 0 0 0 10 (-93823002524368) false).map Grid.toRows)
private def box27031_15_gram112_left : Option (Grid 12) := box27031_15_gram112_leftRows.map Grid.ofRows
private theorem box27031_15_gram112_left_eq : splitChild? row27031Orientation.signs box27031_15_gram112_run0 0 0 0 10 (-93823002524368) false = box27031_15_gram112_left := by decide +kernel

private def box27031_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram112_run0 0 0 0 10 (-93823002524368) true).map Grid.toRows)
private def box27031_15_gram112_right : Option (Grid 12) := box27031_15_gram112_rightRows.map Grid.ofRows
private theorem box27031_15_gram112_right_eq : splitChild? row27031Orientation.signs box27031_15_gram112_run0 0 0 0 10 (-93823002524368) true = box27031_15_gram112_right := by decide +kernel

private def box27031_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram112_left.bind (run row27031Orientation.signs 2 0xa430a130))).map Grid.toRows)
private def box27031_15_gram113_run0 : Option (Grid 12) := box27031_15_gram113_run0Rows.map Grid.ofRows
private theorem box27031_15_gram113_run0_eq : (box27031_15_gram112_left.bind (run row27031Orientation.signs 2 0xa430a130)) = box27031_15_gram113_run0 := by decide +kernel

private theorem box27031_15_gram113_run : box27031_15_gram112_left.bind (run row27031Orientation.signs 2 0xa430a130) = box27031_15_gram113_run0 :=
  box27031_15_gram113_run0_eq

private def box27031_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram113_run0 0 0 0 7 (52354182665581) false).map Grid.toRows)
private def box27031_15_gram113_left : Option (Grid 12) := box27031_15_gram113_leftRows.map Grid.ofRows
private theorem box27031_15_gram113_left_eq : splitChild? row27031Orientation.signs box27031_15_gram113_run0 0 0 0 7 (52354182665581) false = box27031_15_gram113_left := by decide +kernel

private def box27031_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram113_run0 0 0 0 7 (52354182665581) true).map Grid.toRows)
private def box27031_15_gram113_right : Option (Grid 12) := box27031_15_gram113_rightRows.map Grid.ofRows
private theorem box27031_15_gram113_right_eq : splitChild? row27031Orientation.signs box27031_15_gram113_run0 0 0 0 7 (52354182665581) true = box27031_15_gram113_right := by decide +kernel

private theorem box27031_15_gram114_run : box27031_15_gram113_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram113_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram113_left

private def box27031_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram113_left 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram114_left : Option (Grid 12) := box27031_15_gram114_leftRows.map Grid.ofRows
private theorem box27031_15_gram114_left_eq : splitChild? row27031Orientation.signs box27031_15_gram113_left 0 0 4 7 (-187221046937460) false = box27031_15_gram114_left := by decide +kernel

private def box27031_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram113_left 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram114_right : Option (Grid 12) := box27031_15_gram114_rightRows.map Grid.ofRows
private theorem box27031_15_gram114_right_eq : splitChild? row27031Orientation.signs box27031_15_gram113_left 0 0 4 7 (-187221046937460) true = box27031_15_gram114_right := by decide +kernel

private def box27031_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram114_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_15_gram115_run0 : Option (Grid 12) := box27031_15_gram115_run0Rows.map Grid.ofRows
private theorem box27031_15_gram115_run0_eq : (box27031_15_gram114_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_15_gram115_run0 := by decide +kernel

private theorem box27031_15_gram115_run : box27031_15_gram114_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_15_gram115_run0 :=
  box27031_15_gram115_run0_eq

def box27031_15_gram115 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_15_gram115_checked : box27031_15_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram114_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram115_run (by decide +kernel)

private def box27031_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram114_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_15_gram116_run0 : Option (Grid 12) := box27031_15_gram116_run0Rows.map Grid.ofRows
private theorem box27031_15_gram116_run0_eq : (box27031_15_gram114_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_15_gram116_run0 := by decide +kernel

private theorem box27031_15_gram116_run : box27031_15_gram114_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_15_gram116_run0 :=
  box27031_15_gram116_run0_eq

def box27031_15_gram116 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_15_gram116_checked : box27031_15_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram114_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram116_run (by decide +kernel)

def box27031_15_gram114 : Tree 12 := .split 0 0x0 4 7 (-187221046937460) box27031_15_gram115 box27031_15_gram116
private theorem box27031_15_gram114_checked : box27031_15_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram113_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram114_run box27031_15_gram114_left_eq box27031_15_gram114_right_eq box27031_15_gram115_checked box27031_15_gram116_checked

private theorem box27031_15_gram117_run : box27031_15_gram113_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram113_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram113_right

private def box27031_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram113_right 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram117_left : Option (Grid 12) := box27031_15_gram117_leftRows.map Grid.ofRows
private theorem box27031_15_gram117_left_eq : splitChild? row27031Orientation.signs box27031_15_gram113_right 0 0 4 7 (-187221046937460) false = box27031_15_gram117_left := by decide +kernel

private def box27031_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram113_right 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram117_right : Option (Grid 12) := box27031_15_gram117_rightRows.map Grid.ofRows
private theorem box27031_15_gram117_right_eq : splitChild? row27031Orientation.signs box27031_15_gram113_right 0 0 4 7 (-187221046937460) true = box27031_15_gram117_right := by decide +kernel

private def box27031_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram117_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_15_gram118_run0 : Option (Grid 12) := box27031_15_gram118_run0Rows.map Grid.ofRows
private theorem box27031_15_gram118_run0_eq : (box27031_15_gram117_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_15_gram118_run0 := by decide +kernel

private theorem box27031_15_gram118_run : box27031_15_gram117_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_15_gram118_run0 :=
  box27031_15_gram118_run0_eq

def box27031_15_gram118 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_15_gram118_checked : box27031_15_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram117_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram118_run (by decide +kernel)

private def box27031_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram117_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_15_gram119_run0 : Option (Grid 12) := box27031_15_gram119_run0Rows.map Grid.ofRows
private theorem box27031_15_gram119_run0_eq : (box27031_15_gram117_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_15_gram119_run0 := by decide +kernel

private theorem box27031_15_gram119_run : box27031_15_gram117_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_15_gram119_run0 :=
  box27031_15_gram119_run0_eq

def box27031_15_gram119 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_15_gram119_checked : box27031_15_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram117_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram119_run (by decide +kernel)

def box27031_15_gram117 : Tree 12 := .split 0 0x0 4 7 (-187221046937460) box27031_15_gram118 box27031_15_gram119
private theorem box27031_15_gram117_checked : box27031_15_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram113_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram117_run box27031_15_gram117_left_eq box27031_15_gram117_right_eq box27031_15_gram118_checked box27031_15_gram119_checked

def box27031_15_gram113 : Tree 12 := .split 2 0xa430a130 0 7 (52354182665581) box27031_15_gram114 box27031_15_gram117
private theorem box27031_15_gram113_checked : box27031_15_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram112_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram113_run box27031_15_gram113_left_eq box27031_15_gram113_right_eq box27031_15_gram114_checked box27031_15_gram117_checked

private def box27031_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram112_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_15_gram120_run0 : Option (Grid 12) := box27031_15_gram120_run0Rows.map Grid.ofRows
private theorem box27031_15_gram120_run0_eq : (box27031_15_gram112_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_15_gram120_run0 := by decide +kernel

private theorem box27031_15_gram120_run : box27031_15_gram112_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_15_gram120_run0 :=
  box27031_15_gram120_run0_eq

private def box27031_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram120_run0 0 0 0 7 (52354182665581) false).map Grid.toRows)
private def box27031_15_gram120_left : Option (Grid 12) := box27031_15_gram120_leftRows.map Grid.ofRows
private theorem box27031_15_gram120_left_eq : splitChild? row27031Orientation.signs box27031_15_gram120_run0 0 0 0 7 (52354182665581) false = box27031_15_gram120_left := by decide +kernel

private def box27031_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram120_run0 0 0 0 7 (52354182665581) true).map Grid.toRows)
private def box27031_15_gram120_right : Option (Grid 12) := box27031_15_gram120_rightRows.map Grid.ofRows
private theorem box27031_15_gram120_right_eq : splitChild? row27031Orientation.signs box27031_15_gram120_run0 0 0 0 7 (52354182665581) true = box27031_15_gram120_right := by decide +kernel

private def box27031_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram120_left.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_15_gram121_run0 : Option (Grid 12) := box27031_15_gram121_run0Rows.map Grid.ofRows
private theorem box27031_15_gram121_run0_eq : (box27031_15_gram120_left.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_15_gram121_run0 := by decide +kernel

private theorem box27031_15_gram121_run : box27031_15_gram120_left.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_15_gram121_run0 :=
  box27031_15_gram121_run0_eq

def box27031_15_gram121 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_15_gram121_checked : box27031_15_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram120_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram121_run (by decide +kernel)

private def box27031_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram120_right.bind (run row27031Orientation.signs 9 0xa97474a0a94074a990a7a497a97474a0a470))).map Grid.toRows)
private def box27031_15_gram122_run0 : Option (Grid 12) := box27031_15_gram122_run0Rows.map Grid.ofRows
private theorem box27031_15_gram122_run0_eq : (box27031_15_gram120_right.bind (run row27031Orientation.signs 9 0xa97474a0a94074a990a7a497a97474a0a470)) = box27031_15_gram122_run0 := by decide +kernel

private theorem box27031_15_gram122_run : box27031_15_gram120_right.bind (run row27031Orientation.signs 9 0xa97474a0a94074a990a7a497a97474a0a470) = box27031_15_gram122_run0 :=
  box27031_15_gram122_run0_eq

def box27031_15_gram122 : Tree 12 := .close 9 0xa97474a0a94074a990a7a497a97474a0a470
private theorem box27031_15_gram122_checked : box27031_15_gram122.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram120_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram122_run (by decide +kernel)

def box27031_15_gram120 : Tree 12 := .split 1 0xa430 0 7 (52354182665581) box27031_15_gram121 box27031_15_gram122
private theorem box27031_15_gram120_checked : box27031_15_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram120_run box27031_15_gram120_left_eq box27031_15_gram120_right_eq box27031_15_gram121_checked box27031_15_gram122_checked

def box27031_15_gram112 : Tree 12 := .split 5 0x90419174a49771947140 0 10 (-93823002524368) box27031_15_gram113 box27031_15_gram120
private theorem box27031_15_gram112_checked : box27031_15_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram111_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram112_run box27031_15_gram112_left_eq box27031_15_gram112_right_eq box27031_15_gram113_checked box27031_15_gram120_checked

private theorem box27031_15_gram123_run : box27031_15_gram111_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram111_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram111_right

private def box27031_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram111_right 0 0 0 10 (-93823002524368) false).map Grid.toRows)
private def box27031_15_gram123_left : Option (Grid 12) := box27031_15_gram123_leftRows.map Grid.ofRows
private theorem box27031_15_gram123_left_eq : splitChild? row27031Orientation.signs box27031_15_gram111_right 0 0 0 10 (-93823002524368) false = box27031_15_gram123_left := by decide +kernel

private def box27031_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram111_right 0 0 0 10 (-93823002524368) true).map Grid.toRows)
private def box27031_15_gram123_right : Option (Grid 12) := box27031_15_gram123_rightRows.map Grid.ofRows
private theorem box27031_15_gram123_right_eq : splitChild? row27031Orientation.signs box27031_15_gram111_right 0 0 0 10 (-93823002524368) true = box27031_15_gram123_right := by decide +kernel

private def box27031_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram123_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_15_gram124_run0 : Option (Grid 12) := box27031_15_gram124_run0Rows.map Grid.ofRows
private theorem box27031_15_gram124_run0_eq : (box27031_15_gram123_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_15_gram124_run0 := by decide +kernel

private theorem box27031_15_gram124_run : box27031_15_gram123_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_15_gram124_run0 :=
  box27031_15_gram124_run0_eq

private def box27031_15_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram124_run0 0 0 0 7 (52354182665581) false).map Grid.toRows)
private def box27031_15_gram124_left : Option (Grid 12) := box27031_15_gram124_leftRows.map Grid.ofRows
private theorem box27031_15_gram124_left_eq : splitChild? row27031Orientation.signs box27031_15_gram124_run0 0 0 0 7 (52354182665581) false = box27031_15_gram124_left := by decide +kernel

private def box27031_15_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram124_run0 0 0 0 7 (52354182665581) true).map Grid.toRows)
private def box27031_15_gram124_right : Option (Grid 12) := box27031_15_gram124_rightRows.map Grid.ofRows
private theorem box27031_15_gram124_right_eq : splitChild? row27031Orientation.signs box27031_15_gram124_run0 0 0 0 7 (52354182665581) true = box27031_15_gram124_right := by decide +kernel

private theorem box27031_15_gram125_run : box27031_15_gram124_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram124_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram124_left

private def box27031_15_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram124_left 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram125_left : Option (Grid 12) := box27031_15_gram125_leftRows.map Grid.ofRows
private theorem box27031_15_gram125_left_eq : splitChild? row27031Orientation.signs box27031_15_gram124_left 0 0 4 7 (-142265425513501) false = box27031_15_gram125_left := by decide +kernel

private def box27031_15_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram124_left 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram125_right : Option (Grid 12) := box27031_15_gram125_rightRows.map Grid.ofRows
private theorem box27031_15_gram125_right_eq : splitChild? row27031Orientation.signs box27031_15_gram124_left 0 0 4 7 (-142265425513501) true = box27031_15_gram125_right := by decide +kernel

private def box27031_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram125_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_15_gram126_run0 : Option (Grid 12) := box27031_15_gram126_run0Rows.map Grid.ofRows
private theorem box27031_15_gram126_run0_eq : (box27031_15_gram125_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_15_gram126_run0 := by decide +kernel

private theorem box27031_15_gram126_run : box27031_15_gram125_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_15_gram126_run0 :=
  box27031_15_gram126_run0_eq

def box27031_15_gram126 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_15_gram126_checked : box27031_15_gram126.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram125_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram126_run (by decide +kernel)

private def box27031_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram125_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_15_gram127_run0 : Option (Grid 12) := box27031_15_gram127_run0Rows.map Grid.ofRows
private theorem box27031_15_gram127_run0_eq : (box27031_15_gram125_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_15_gram127_run0 := by decide +kernel

private theorem box27031_15_gram127_run : box27031_15_gram125_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_15_gram127_run0 :=
  box27031_15_gram127_run0_eq

def box27031_15_gram127 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_15_gram127_checked : box27031_15_gram127.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram125_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram127_run (by decide +kernel)

def box27031_15_gram125 : Tree 12 := .split 0 0x0 4 7 (-142265425513501) box27031_15_gram126 box27031_15_gram127
private theorem box27031_15_gram125_checked : box27031_15_gram125.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram124_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram125_run box27031_15_gram125_left_eq box27031_15_gram125_right_eq box27031_15_gram126_checked box27031_15_gram127_checked

private theorem box27031_15_gram128_run : box27031_15_gram124_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram124_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram124_right

private def box27031_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram124_right 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram128_left : Option (Grid 12) := box27031_15_gram128_leftRows.map Grid.ofRows
private theorem box27031_15_gram128_left_eq : splitChild? row27031Orientation.signs box27031_15_gram124_right 0 0 4 7 (-142265425513501) false = box27031_15_gram128_left := by decide +kernel

private def box27031_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram124_right 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram128_right : Option (Grid 12) := box27031_15_gram128_rightRows.map Grid.ofRows
private theorem box27031_15_gram128_right_eq : splitChild? row27031Orientation.signs box27031_15_gram124_right 0 0 4 7 (-142265425513501) true = box27031_15_gram128_right := by decide +kernel

private def box27031_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram128_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_15_gram129_run0 : Option (Grid 12) := box27031_15_gram129_run0Rows.map Grid.ofRows
private theorem box27031_15_gram129_run0_eq : (box27031_15_gram128_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_15_gram129_run0 := by decide +kernel

private theorem box27031_15_gram129_run : box27031_15_gram128_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_15_gram129_run0 :=
  box27031_15_gram129_run0_eq

def box27031_15_gram129 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_15_gram129_checked : box27031_15_gram129.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram128_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram129_run (by decide +kernel)

private def box27031_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram128_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_15_gram130_run0 : Option (Grid 12) := box27031_15_gram130_run0Rows.map Grid.ofRows
private theorem box27031_15_gram130_run0_eq : (box27031_15_gram128_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_15_gram130_run0 := by decide +kernel

private theorem box27031_15_gram130_run : box27031_15_gram128_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_15_gram130_run0 :=
  box27031_15_gram130_run0_eq

def box27031_15_gram130 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_15_gram130_checked : box27031_15_gram130.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram128_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram130_run (by decide +kernel)

def box27031_15_gram128 : Tree 12 := .split 0 0x0 4 7 (-142265425513501) box27031_15_gram129 box27031_15_gram130
private theorem box27031_15_gram128_checked : box27031_15_gram128.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram124_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram128_run box27031_15_gram128_left_eq box27031_15_gram128_right_eq box27031_15_gram129_checked box27031_15_gram130_checked

def box27031_15_gram124 : Tree 12 := .split 1 0xa430 0 7 (52354182665581) box27031_15_gram125 box27031_15_gram128
private theorem box27031_15_gram124_checked : box27031_15_gram124.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram123_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram124_run box27031_15_gram124_left_eq box27031_15_gram124_right_eq box27031_15_gram125_checked box27031_15_gram128_checked

private def box27031_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram123_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_15_gram131_run0 : Option (Grid 12) := box27031_15_gram131_run0Rows.map Grid.ofRows
private theorem box27031_15_gram131_run0_eq : (box27031_15_gram123_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_15_gram131_run0 := by decide +kernel

private theorem box27031_15_gram131_run : box27031_15_gram123_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_15_gram131_run0 :=
  box27031_15_gram131_run0_eq

private def box27031_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram131_run0 0 0 0 7 (52354182665581) false).map Grid.toRows)
private def box27031_15_gram131_left : Option (Grid 12) := box27031_15_gram131_leftRows.map Grid.ofRows
private theorem box27031_15_gram131_left_eq : splitChild? row27031Orientation.signs box27031_15_gram131_run0 0 0 0 7 (52354182665581) false = box27031_15_gram131_left := by decide +kernel

private def box27031_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram131_run0 0 0 0 7 (52354182665581) true).map Grid.toRows)
private def box27031_15_gram131_right : Option (Grid 12) := box27031_15_gram131_rightRows.map Grid.ofRows
private theorem box27031_15_gram131_right_eq : splitChild? row27031Orientation.signs box27031_15_gram131_run0 0 0 0 7 (52354182665581) true = box27031_15_gram131_right := by decide +kernel

private def box27031_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram131_left.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_15_gram132_run0 : Option (Grid 12) := box27031_15_gram132_run0Rows.map Grid.ofRows
private theorem box27031_15_gram132_run0_eq : (box27031_15_gram131_left.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_15_gram132_run0 := by decide +kernel

private theorem box27031_15_gram132_run : box27031_15_gram131_left.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_15_gram132_run0 :=
  box27031_15_gram132_run0_eq

def box27031_15_gram132 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_15_gram132_checked : box27031_15_gram132.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram131_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram132_run (by decide +kernel)

private def box27031_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram131_right.bind (run row27031Orientation.signs 4 0x40a7a49774a0a470))).map Grid.toRows)
private def box27031_15_gram133_run0 : Option (Grid 12) := box27031_15_gram133_run0Rows.map Grid.ofRows
private theorem box27031_15_gram133_run0_eq : (box27031_15_gram131_right.bind (run row27031Orientation.signs 4 0x40a7a49774a0a470)) = box27031_15_gram133_run0 := by decide +kernel

private theorem box27031_15_gram133_run : box27031_15_gram131_right.bind (run row27031Orientation.signs 4 0x40a7a49774a0a470) = box27031_15_gram133_run0 :=
  box27031_15_gram133_run0_eq

def box27031_15_gram133 : Tree 12 := .close 4 0x40a7a49774a0a470
private theorem box27031_15_gram133_checked : box27031_15_gram133.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram131_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram133_run (by decide +kernel)

def box27031_15_gram131 : Tree 12 := .split 1 0xa430 0 7 (52354182665581) box27031_15_gram132 box27031_15_gram133
private theorem box27031_15_gram131_checked : box27031_15_gram131.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram123_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram131_run box27031_15_gram131_left_eq box27031_15_gram131_right_eq box27031_15_gram132_checked box27031_15_gram133_checked

def box27031_15_gram123 : Tree 12 := .split 0 0x0 0 10 (-93823002524368) box27031_15_gram124 box27031_15_gram131
private theorem box27031_15_gram123_checked : box27031_15_gram123.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram111_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram123_run box27031_15_gram123_left_eq box27031_15_gram123_right_eq box27031_15_gram124_checked box27031_15_gram131_checked

def box27031_15_gram111 : Tree 12 := .split 0 0x0 4 7 (-164743236225480) box27031_15_gram112 box27031_15_gram123
private theorem box27031_15_gram111_checked : box27031_15_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram110_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram111_run box27031_15_gram111_left_eq box27031_15_gram111_right_eq box27031_15_gram112_checked box27031_15_gram123_checked

private theorem box27031_15_gram134_run : box27031_15_gram110_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram110_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram110_right

private def box27031_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram110_right 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram134_left : Option (Grid 12) := box27031_15_gram134_leftRows.map Grid.ofRows
private theorem box27031_15_gram134_left_eq : splitChild? row27031Orientation.signs box27031_15_gram110_right 0 0 4 7 (-164743236225480) false = box27031_15_gram134_left := by decide +kernel

private def box27031_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram110_right 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram134_right : Option (Grid 12) := box27031_15_gram134_rightRows.map Grid.ofRows
private theorem box27031_15_gram134_right_eq : splitChild? row27031Orientation.signs box27031_15_gram110_right 0 0 4 7 (-164743236225480) true = box27031_15_gram134_right := by decide +kernel

private def box27031_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram134_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_15_gram135_run0 : Option (Grid 12) := box27031_15_gram135_run0Rows.map Grid.ofRows
private theorem box27031_15_gram135_run0_eq : (box27031_15_gram134_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_15_gram135_run0 := by decide +kernel

private theorem box27031_15_gram135_run : box27031_15_gram134_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_15_gram135_run0 :=
  box27031_15_gram135_run0_eq

private def box27031_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram135_run0 0 0 0 10 (-93823002524368) false).map Grid.toRows)
private def box27031_15_gram135_left : Option (Grid 12) := box27031_15_gram135_leftRows.map Grid.ofRows
private theorem box27031_15_gram135_left_eq : splitChild? row27031Orientation.signs box27031_15_gram135_run0 0 0 0 10 (-93823002524368) false = box27031_15_gram135_left := by decide +kernel

private def box27031_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram135_run0 0 0 0 10 (-93823002524368) true).map Grid.toRows)
private def box27031_15_gram135_right : Option (Grid 12) := box27031_15_gram135_rightRows.map Grid.ofRows
private theorem box27031_15_gram135_right_eq : splitChild? row27031Orientation.signs box27031_15_gram135_run0 0 0 0 10 (-93823002524368) true = box27031_15_gram135_right := by decide +kernel

private def box27031_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram135_left.bind (run row27031Orientation.signs 2 0xa340a130))).map Grid.toRows)
private def box27031_15_gram136_run0 : Option (Grid 12) := box27031_15_gram136_run0Rows.map Grid.ofRows
private theorem box27031_15_gram136_run0_eq : (box27031_15_gram135_left.bind (run row27031Orientation.signs 2 0xa340a130)) = box27031_15_gram136_run0 := by decide +kernel

private theorem box27031_15_gram136_run : box27031_15_gram135_left.bind (run row27031Orientation.signs 2 0xa340a130) = box27031_15_gram136_run0 :=
  box27031_15_gram136_run0_eq

private def box27031_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram136_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27031_15_gram136_left : Option (Grid 12) := box27031_15_gram136_leftRows.map Grid.ofRows
private theorem box27031_15_gram136_left_eq : splitChild? row27031Orientation.signs box27031_15_gram136_run0 0 0 0 7 (97309804089540) false = box27031_15_gram136_left := by decide +kernel

private def box27031_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram136_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27031_15_gram136_right : Option (Grid 12) := box27031_15_gram136_rightRows.map Grid.ofRows
private theorem box27031_15_gram136_right_eq : splitChild? row27031Orientation.signs box27031_15_gram136_run0 0 0 0 7 (97309804089540) true = box27031_15_gram136_right := by decide +kernel

private theorem box27031_15_gram137_run : box27031_15_gram136_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram136_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram136_left

private def box27031_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram136_left 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram137_left : Option (Grid 12) := box27031_15_gram137_leftRows.map Grid.ofRows
private theorem box27031_15_gram137_left_eq : splitChild? row27031Orientation.signs box27031_15_gram136_left 0 0 4 7 (-187221046937460) false = box27031_15_gram137_left := by decide +kernel

private def box27031_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram136_left 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram137_right : Option (Grid 12) := box27031_15_gram137_rightRows.map Grid.ofRows
private theorem box27031_15_gram137_right_eq : splitChild? row27031Orientation.signs box27031_15_gram136_left 0 0 4 7 (-187221046937460) true = box27031_15_gram137_right := by decide +kernel

private def box27031_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram137_left.bind (run row27031Orientation.signs 10 0x70949074903190a7a97193419041917471947140))).map Grid.toRows)
private def box27031_15_gram138_run0 : Option (Grid 12) := box27031_15_gram138_run0Rows.map Grid.ofRows
private theorem box27031_15_gram138_run0_eq : (box27031_15_gram137_left.bind (run row27031Orientation.signs 10 0x70949074903190a7a97193419041917471947140)) = box27031_15_gram138_run0 := by decide +kernel

private theorem box27031_15_gram138_run : box27031_15_gram137_left.bind (run row27031Orientation.signs 10 0x70949074903190a7a97193419041917471947140) = box27031_15_gram138_run0 :=
  box27031_15_gram138_run0_eq

def box27031_15_gram138 : Tree 12 := .close 10 0x70949074903190a7a97193419041917471947140
private theorem box27031_15_gram138_checked : box27031_15_gram138.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram137_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram138_run (by decide +kernel)

private def box27031_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram137_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140))).map Grid.toRows)
private def box27031_15_gram139_run0 : Option (Grid 12) := box27031_15_gram139_run0Rows.map Grid.ofRows
private theorem box27031_15_gram139_run0_eq : (box27031_15_gram137_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140)) = box27031_15_gram139_run0 := by decide +kernel

private theorem box27031_15_gram139_run : box27031_15_gram137_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140) = box27031_15_gram139_run0 :=
  box27031_15_gram139_run0_eq

def box27031_15_gram139 : Tree 12 := .close 4 0xa470a074a4717140
private theorem box27031_15_gram139_checked : box27031_15_gram139.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram137_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram139_run (by decide +kernel)

def box27031_15_gram137 : Tree 12 := .split 0 0x0 4 7 (-187221046937460) box27031_15_gram138 box27031_15_gram139
private theorem box27031_15_gram137_checked : box27031_15_gram137.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram136_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram137_run box27031_15_gram137_left_eq box27031_15_gram137_right_eq box27031_15_gram138_checked box27031_15_gram139_checked

private def box27031_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram136_right.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_15_gram140_run0 : Option (Grid 12) := box27031_15_gram140_run0Rows.map Grid.ofRows
private theorem box27031_15_gram140_run0_eq : (box27031_15_gram136_right.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_15_gram140_run0 := by decide +kernel

private theorem box27031_15_gram140_run : box27031_15_gram136_right.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_15_gram140_run0 :=
  box27031_15_gram140_run0_eq

private def box27031_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram140_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram140_left : Option (Grid 12) := box27031_15_gram140_leftRows.map Grid.ofRows
private theorem box27031_15_gram140_left_eq : splitChild? row27031Orientation.signs box27031_15_gram140_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram140_left := by decide +kernel

private def box27031_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram140_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram140_right : Option (Grid 12) := box27031_15_gram140_rightRows.map Grid.ofRows
private theorem box27031_15_gram140_right_eq : splitChild? row27031Orientation.signs box27031_15_gram140_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram140_right := by decide +kernel

private def box27031_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram140_left.bind (run row27031Orientation.signs 22 0x9740709490439072923190319310907292a1a97193419031213091749071934132a0a340a497719491747140))).map Grid.toRows)
private def box27031_15_gram141_run0 : Option (Grid 12) := box27031_15_gram141_run0Rows.map Grid.ofRows
private theorem box27031_15_gram141_run0_eq : (box27031_15_gram140_left.bind (run row27031Orientation.signs 22 0x9740709490439072923190319310907292a1a97193419031213091749071934132a0a340a497719491747140)) = box27031_15_gram141_run0 := by decide +kernel

private theorem box27031_15_gram141_run : box27031_15_gram140_left.bind (run row27031Orientation.signs 22 0x9740709490439072923190319310907292a1a97193419031213091749071934132a0a340a497719491747140) = box27031_15_gram141_run0 :=
  box27031_15_gram141_run0_eq

def box27031_15_gram141 : Tree 12 := .close 22 0x9740709490439072923190319310907292a1a97193419031213091749071934132a0a340a497719491747140
private theorem box27031_15_gram141_checked : box27031_15_gram141.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram140_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram141_run (by decide +kernel)

private def box27031_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram140_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140))).map Grid.toRows)
private def box27031_15_gram142_run0 : Option (Grid 12) := box27031_15_gram142_run0Rows.map Grid.ofRows
private theorem box27031_15_gram142_run0_eq : (box27031_15_gram140_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140)) = box27031_15_gram142_run0 := by decide +kernel

private theorem box27031_15_gram142_run : box27031_15_gram140_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140) = box27031_15_gram142_run0 :=
  box27031_15_gram142_run0_eq

def box27031_15_gram142 : Tree 12 := .close 8 0x70949074907292a1a971907191747140
private theorem box27031_15_gram142_checked : box27031_15_gram142.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram140_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram142_run (by decide +kernel)

def box27031_15_gram140 : Tree 12 := .split 3 0x213032a0a270 4 7 (-187221046937460) box27031_15_gram141 box27031_15_gram142
private theorem box27031_15_gram140_checked : box27031_15_gram140.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram136_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram140_run box27031_15_gram140_left_eq box27031_15_gram140_right_eq box27031_15_gram141_checked box27031_15_gram142_checked

def box27031_15_gram136 : Tree 12 := .split 2 0xa340a130 0 7 (97309804089540) box27031_15_gram137 box27031_15_gram140
private theorem box27031_15_gram136_checked : box27031_15_gram136.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram135_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram136_run box27031_15_gram136_left_eq box27031_15_gram136_right_eq box27031_15_gram137_checked box27031_15_gram140_checked

private def box27031_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram135_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_15_gram143_run0 : Option (Grid 12) := box27031_15_gram143_run0Rows.map Grid.ofRows
private theorem box27031_15_gram143_run0_eq : (box27031_15_gram135_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_15_gram143_run0 := by decide +kernel

private theorem box27031_15_gram143_run : box27031_15_gram135_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_15_gram143_run0 :=
  box27031_15_gram143_run0_eq

private def box27031_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram143_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27031_15_gram143_left : Option (Grid 12) := box27031_15_gram143_leftRows.map Grid.ofRows
private theorem box27031_15_gram143_left_eq : splitChild? row27031Orientation.signs box27031_15_gram143_run0 0 0 0 7 (97309804089540) false = box27031_15_gram143_left := by decide +kernel

private def box27031_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram143_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27031_15_gram143_right : Option (Grid 12) := box27031_15_gram143_rightRows.map Grid.ofRows
private theorem box27031_15_gram143_right_eq : splitChild? row27031Orientation.signs box27031_15_gram143_run0 0 0 0 7 (97309804089540) true = box27031_15_gram143_right := by decide +kernel

private def box27031_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram143_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_15_gram144_run0 : Option (Grid 12) := box27031_15_gram144_run0Rows.map Grid.ofRows
private theorem box27031_15_gram144_run0_eq : (box27031_15_gram143_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_15_gram144_run0 := by decide +kernel

private theorem box27031_15_gram144_run : box27031_15_gram143_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_15_gram144_run0 :=
  box27031_15_gram144_run0_eq

private def box27031_15_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram144_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram144_left : Option (Grid 12) := box27031_15_gram144_leftRows.map Grid.ofRows
private theorem box27031_15_gram144_left_eq : splitChild? row27031Orientation.signs box27031_15_gram144_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram144_left := by decide +kernel

private def box27031_15_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram144_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram144_right : Option (Grid 12) := box27031_15_gram144_rightRows.map Grid.ofRows
private theorem box27031_15_gram144_right_eq : splitChild? row27031Orientation.signs box27031_15_gram144_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram144_right := by decide +kernel

private def box27031_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram144_left.bind (run row27031Orientation.signs 6 0xa974a94090a7a497a974a470))).map Grid.toRows)
private def box27031_15_gram145_run0 : Option (Grid 12) := box27031_15_gram145_run0Rows.map Grid.ofRows
private theorem box27031_15_gram145_run0_eq : (box27031_15_gram144_left.bind (run row27031Orientation.signs 6 0xa974a94090a7a497a974a470)) = box27031_15_gram145_run0 := by decide +kernel

private theorem box27031_15_gram145_run : box27031_15_gram144_left.bind (run row27031Orientation.signs 6 0xa974a94090a7a497a974a470) = box27031_15_gram145_run0 :=
  box27031_15_gram145_run0_eq

def box27031_15_gram145 : Tree 12 := .close 6 0xa974a94090a7a497a974a470
private theorem box27031_15_gram145_checked : box27031_15_gram145.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram144_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram145_run (by decide +kernel)

private def box27031_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram144_right.bind (run row27031Orientation.signs 4 0xa094a974a074a470))).map Grid.toRows)
private def box27031_15_gram146_run0 : Option (Grid 12) := box27031_15_gram146_run0Rows.map Grid.ofRows
private theorem box27031_15_gram146_run0_eq : (box27031_15_gram144_right.bind (run row27031Orientation.signs 4 0xa094a974a074a470)) = box27031_15_gram146_run0 := by decide +kernel

private theorem box27031_15_gram146_run : box27031_15_gram144_right.bind (run row27031Orientation.signs 4 0xa094a974a074a470) = box27031_15_gram146_run0 :=
  box27031_15_gram146_run0_eq

def box27031_15_gram146 : Tree 12 := .close 4 0xa094a974a074a470
private theorem box27031_15_gram146_checked : box27031_15_gram146.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram144_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram146_run (by decide +kernel)

def box27031_15_gram144 : Tree 12 := .split 1 0x90a7 4 7 (-187221046937460) box27031_15_gram145 box27031_15_gram146
private theorem box27031_15_gram144_checked : box27031_15_gram144.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram143_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram144_run box27031_15_gram144_left_eq box27031_15_gram144_right_eq box27031_15_gram145_checked box27031_15_gram146_checked

private def box27031_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram143_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_15_gram147_run0 : Option (Grid 12) := box27031_15_gram147_run0Rows.map Grid.ofRows
private theorem box27031_15_gram147_run0_eq : (box27031_15_gram143_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_15_gram147_run0 := by decide +kernel

private theorem box27031_15_gram147_run : box27031_15_gram143_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_15_gram147_run0 :=
  box27031_15_gram147_run0_eq

private def box27031_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram147_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram147_left : Option (Grid 12) := box27031_15_gram147_leftRows.map Grid.ofRows
private theorem box27031_15_gram147_left_eq : splitChild? row27031Orientation.signs box27031_15_gram147_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram147_left := by decide +kernel

private def box27031_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram147_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram147_right : Option (Grid 12) := box27031_15_gram147_rightRows.map Grid.ofRows
private theorem box27031_15_gram147_right_eq : splitChild? row27031Orientation.signs box27031_15_gram147_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram147_right := by decide +kernel

private def box27031_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram147_left.bind (run row27031Orientation.signs 25 0x91409130931090439072903193a092a0a940907292a1a97193419031a130213091749071934132a0a340a497719491747140))).map Grid.toRows)
private def box27031_15_gram148_run0 : Option (Grid 12) := box27031_15_gram148_run0Rows.map Grid.ofRows
private theorem box27031_15_gram148_run0_eq : (box27031_15_gram147_left.bind (run row27031Orientation.signs 25 0x91409130931090439072903193a092a0a940907292a1a97193419031a130213091749071934132a0a340a497719491747140)) = box27031_15_gram148_run0 := by decide +kernel

private theorem box27031_15_gram148_run : box27031_15_gram147_left.bind (run row27031Orientation.signs 25 0x91409130931090439072903193a092a0a940907292a1a97193419031a130213091749071934132a0a340a497719491747140) = box27031_15_gram148_run0 :=
  box27031_15_gram148_run0_eq

def box27031_15_gram148 : Tree 12 := .close 25 0x91409130931090439072903193a092a0a940907292a1a97193419031a130213091749071934132a0a340a497719491747140
private theorem box27031_15_gram148_checked : box27031_15_gram148.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram147_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram148_run (by decide +kernel)

private def box27031_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram147_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_15_gram149_run0 : Option (Grid 12) := box27031_15_gram149_run0Rows.map Grid.ofRows
private theorem box27031_15_gram149_run0_eq : (box27031_15_gram147_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_15_gram149_run0 := by decide +kernel

private theorem box27031_15_gram149_run : box27031_15_gram147_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_15_gram149_run0 :=
  box27031_15_gram149_run0_eq

def box27031_15_gram149 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_15_gram149_checked : box27031_15_gram149.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram147_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram149_run (by decide +kernel)

def box27031_15_gram147 : Tree 12 := .split 2 0x90a7a270 4 7 (-187221046937460) box27031_15_gram148 box27031_15_gram149
private theorem box27031_15_gram147_checked : box27031_15_gram147.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram143_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram147_run box27031_15_gram147_left_eq box27031_15_gram147_right_eq box27031_15_gram148_checked box27031_15_gram149_checked

def box27031_15_gram143 : Tree 12 := .split 1 0xa430 0 7 (97309804089540) box27031_15_gram144 box27031_15_gram147
private theorem box27031_15_gram143_checked : box27031_15_gram143.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram135_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram143_run box27031_15_gram143_left_eq box27031_15_gram143_right_eq box27031_15_gram144_checked box27031_15_gram147_checked

def box27031_15_gram135 : Tree 12 := .split 2 0xa4977194 0 10 (-93823002524368) box27031_15_gram136 box27031_15_gram143
private theorem box27031_15_gram135_checked : box27031_15_gram135.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram134_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram135_run box27031_15_gram135_left_eq box27031_15_gram135_right_eq box27031_15_gram136_checked box27031_15_gram143_checked

private theorem box27031_15_gram150_run : box27031_15_gram134_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram134_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram134_right

private def box27031_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram134_right 0 0 0 10 (-93823002524368) false).map Grid.toRows)
private def box27031_15_gram150_left : Option (Grid 12) := box27031_15_gram150_leftRows.map Grid.ofRows
private theorem box27031_15_gram150_left_eq : splitChild? row27031Orientation.signs box27031_15_gram134_right 0 0 0 10 (-93823002524368) false = box27031_15_gram150_left := by decide +kernel

private def box27031_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram134_right 0 0 0 10 (-93823002524368) true).map Grid.toRows)
private def box27031_15_gram150_right : Option (Grid 12) := box27031_15_gram150_rightRows.map Grid.ofRows
private theorem box27031_15_gram150_right_eq : splitChild? row27031Orientation.signs box27031_15_gram134_right 0 0 0 10 (-93823002524368) true = box27031_15_gram150_right := by decide +kernel

private def box27031_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram150_left.bind (run row27031Orientation.signs 4 0xa430a130a410a310))).map Grid.toRows)
private def box27031_15_gram151_run0 : Option (Grid 12) := box27031_15_gram151_run0Rows.map Grid.ofRows
private theorem box27031_15_gram151_run0_eq : (box27031_15_gram150_left.bind (run row27031Orientation.signs 4 0xa430a130a410a310)) = box27031_15_gram151_run0 := by decide +kernel

private theorem box27031_15_gram151_run : box27031_15_gram150_left.bind (run row27031Orientation.signs 4 0xa430a130a410a310) = box27031_15_gram151_run0 :=
  box27031_15_gram151_run0_eq

private def box27031_15_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram151_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27031_15_gram151_left : Option (Grid 12) := box27031_15_gram151_leftRows.map Grid.ofRows
private theorem box27031_15_gram151_left_eq : splitChild? row27031Orientation.signs box27031_15_gram151_run0 0 0 0 7 (97309804089540) false = box27031_15_gram151_left := by decide +kernel

private def box27031_15_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram151_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27031_15_gram151_right : Option (Grid 12) := box27031_15_gram151_rightRows.map Grid.ofRows
private theorem box27031_15_gram151_right_eq : splitChild? row27031Orientation.signs box27031_15_gram151_run0 0 0 0 7 (97309804089540) true = box27031_15_gram151_right := by decide +kernel

private theorem box27031_15_gram152_run : box27031_15_gram151_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram151_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram151_left

private def box27031_15_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram151_left 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram152_left : Option (Grid 12) := box27031_15_gram152_leftRows.map Grid.ofRows
private theorem box27031_15_gram152_left_eq : splitChild? row27031Orientation.signs box27031_15_gram151_left 0 0 4 7 (-142265425513501) false = box27031_15_gram152_left := by decide +kernel

private def box27031_15_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram151_left 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram152_right : Option (Grid 12) := box27031_15_gram152_rightRows.map Grid.ofRows
private theorem box27031_15_gram152_right_eq : splitChild? row27031Orientation.signs box27031_15_gram151_left 0 0 4 7 (-142265425513501) true = box27031_15_gram152_right := by decide +kernel

private def box27031_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram152_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_15_gram153_run0 : Option (Grid 12) := box27031_15_gram153_run0Rows.map Grid.ofRows
private theorem box27031_15_gram153_run0_eq : (box27031_15_gram152_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_15_gram153_run0 := by decide +kernel

private theorem box27031_15_gram153_run : box27031_15_gram152_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_15_gram153_run0 :=
  box27031_15_gram153_run0_eq

def box27031_15_gram153 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_15_gram153_checked : box27031_15_gram153.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram152_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram153_run (by decide +kernel)

private def box27031_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram152_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_15_gram154_run0 : Option (Grid 12) := box27031_15_gram154_run0Rows.map Grid.ofRows
private theorem box27031_15_gram154_run0_eq : (box27031_15_gram152_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_15_gram154_run0 := by decide +kernel

private theorem box27031_15_gram154_run : box27031_15_gram152_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_15_gram154_run0 :=
  box27031_15_gram154_run0_eq

def box27031_15_gram154 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_15_gram154_checked : box27031_15_gram154.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram152_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram154_run (by decide +kernel)

def box27031_15_gram152 : Tree 12 := .split 0 0x0 4 7 (-142265425513501) box27031_15_gram153 box27031_15_gram154
private theorem box27031_15_gram152_checked : box27031_15_gram152.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram151_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram152_run box27031_15_gram152_left_eq box27031_15_gram152_right_eq box27031_15_gram153_checked box27031_15_gram154_checked

private def box27031_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram151_right.bind (run row27031Orientation.signs 8 0x42317130213073a032a0a27042707320))).map Grid.toRows)
private def box27031_15_gram155_run0 : Option (Grid 12) := box27031_15_gram155_run0Rows.map Grid.ofRows
private theorem box27031_15_gram155_run0_eq : (box27031_15_gram151_right.bind (run row27031Orientation.signs 8 0x42317130213073a032a0a27042707320)) = box27031_15_gram155_run0 := by decide +kernel

private theorem box27031_15_gram155_run : box27031_15_gram151_right.bind (run row27031Orientation.signs 8 0x42317130213073a032a0a27042707320) = box27031_15_gram155_run0 :=
  box27031_15_gram155_run0_eq

private def box27031_15_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram155_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram155_left : Option (Grid 12) := box27031_15_gram155_leftRows.map Grid.ofRows
private theorem box27031_15_gram155_left_eq : splitChild? row27031Orientation.signs box27031_15_gram155_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram155_left := by decide +kernel

private def box27031_15_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram155_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram155_right : Option (Grid 12) := box27031_15_gram155_rightRows.map Grid.ofRows
private theorem box27031_15_gram155_right_eq : splitChild? row27031Orientation.signs box27031_15_gram155_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram155_right := by decide +kernel

private def box27031_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram155_left.bind (run row27031Orientation.signs 8 0x9074907292a1a9719071917471407194))).map Grid.toRows)
private def box27031_15_gram156_run0 : Option (Grid 12) := box27031_15_gram156_run0Rows.map Grid.ofRows
private theorem box27031_15_gram156_run0_eq : (box27031_15_gram155_left.bind (run row27031Orientation.signs 8 0x9074907292a1a9719071917471407194)) = box27031_15_gram156_run0 := by decide +kernel

private theorem box27031_15_gram156_run : box27031_15_gram155_left.bind (run row27031Orientation.signs 8 0x9074907292a1a9719071917471407194) = box27031_15_gram156_run0 :=
  box27031_15_gram156_run0_eq

def box27031_15_gram156 : Tree 12 := .close 8 0x9074907292a1a9719071917471407194
private theorem box27031_15_gram156_checked : box27031_15_gram156.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram155_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram156_run (by decide +kernel)

private def box27031_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram155_right.bind (run row27031Orientation.signs 14 0xa94292a1a97142a0a470a270a140a41091742174a074a47142707140))).map Grid.toRows)
private def box27031_15_gram157_run0 : Option (Grid 12) := box27031_15_gram157_run0Rows.map Grid.ofRows
private theorem box27031_15_gram157_run0_eq : (box27031_15_gram155_right.bind (run row27031Orientation.signs 14 0xa94292a1a97142a0a470a270a140a41091742174a074a47142707140)) = box27031_15_gram157_run0 := by decide +kernel

private theorem box27031_15_gram157_run : box27031_15_gram155_right.bind (run row27031Orientation.signs 14 0xa94292a1a97142a0a470a270a140a41091742174a074a47142707140) = box27031_15_gram157_run0 :=
  box27031_15_gram157_run0_eq

def box27031_15_gram157 : Tree 12 := .close 14 0xa94292a1a97142a0a470a270a140a41091742174a074a47142707140
private theorem box27031_15_gram157_checked : box27031_15_gram157.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram155_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram157_run (by decide +kernel)

def box27031_15_gram155 : Tree 12 := .split 8 0x42317130213073a032a0a27042707320 4 7 (-142265425513501) box27031_15_gram156 box27031_15_gram157
private theorem box27031_15_gram155_checked : box27031_15_gram155.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram151_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram155_run box27031_15_gram155_left_eq box27031_15_gram155_right_eq box27031_15_gram156_checked box27031_15_gram157_checked

def box27031_15_gram151 : Tree 12 := .split 4 0xa430a130a410a310 0 7 (97309804089540) box27031_15_gram152 box27031_15_gram155
private theorem box27031_15_gram151_checked : box27031_15_gram151.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram150_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram151_run box27031_15_gram151_left_eq box27031_15_gram151_right_eq box27031_15_gram152_checked box27031_15_gram155_checked

private def box27031_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram150_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_15_gram158_run0 : Option (Grid 12) := box27031_15_gram158_run0Rows.map Grid.ofRows
private theorem box27031_15_gram158_run0_eq : (box27031_15_gram150_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_15_gram158_run0 := by decide +kernel

private theorem box27031_15_gram158_run : box27031_15_gram150_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_15_gram158_run0 :=
  box27031_15_gram158_run0_eq

private def box27031_15_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram158_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27031_15_gram158_left : Option (Grid 12) := box27031_15_gram158_leftRows.map Grid.ofRows
private theorem box27031_15_gram158_left_eq : splitChild? row27031Orientation.signs box27031_15_gram158_run0 0 0 0 7 (97309804089540) false = box27031_15_gram158_left := by decide +kernel

private def box27031_15_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram158_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27031_15_gram158_right : Option (Grid 12) := box27031_15_gram158_rightRows.map Grid.ofRows
private theorem box27031_15_gram158_right_eq : splitChild? row27031Orientation.signs box27031_15_gram158_run0 0 0 0 7 (97309804089540) true = box27031_15_gram158_right := by decide +kernel

private def box27031_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram158_left.bind (run row27031Orientation.signs 12 0x10949174907474a0714074a990a7a49771a4a97474a0a470))).map Grid.toRows)
private def box27031_15_gram159_run0 : Option (Grid 12) := box27031_15_gram159_run0Rows.map Grid.ofRows
private theorem box27031_15_gram159_run0_eq : (box27031_15_gram158_left.bind (run row27031Orientation.signs 12 0x10949174907474a0714074a990a7a49771a4a97474a0a470)) = box27031_15_gram159_run0 := by decide +kernel

private theorem box27031_15_gram159_run : box27031_15_gram158_left.bind (run row27031Orientation.signs 12 0x10949174907474a0714074a990a7a49771a4a97474a0a470) = box27031_15_gram159_run0 :=
  box27031_15_gram159_run0_eq

def box27031_15_gram159 : Tree 12 := .close 12 0x10949174907474a0714074a990a7a49771a4a97474a0a470
private theorem box27031_15_gram159_checked : box27031_15_gram159.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram158_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram159_run (by decide +kernel)

private def box27031_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram158_right.bind (run row27031Orientation.signs 15 0x109790a4907292a1a9717140917471a0a140214071a442a0a470a2707140))).map Grid.toRows)
private def box27031_15_gram160_run0 : Option (Grid 12) := box27031_15_gram160_run0Rows.map Grid.ofRows
private theorem box27031_15_gram160_run0_eq : (box27031_15_gram158_right.bind (run row27031Orientation.signs 15 0x109790a4907292a1a9717140917471a0a140214071a442a0a470a2707140)) = box27031_15_gram160_run0 := by decide +kernel

private theorem box27031_15_gram160_run : box27031_15_gram158_right.bind (run row27031Orientation.signs 15 0x109790a4907292a1a9717140917471a0a140214071a442a0a470a2707140) = box27031_15_gram160_run0 :=
  box27031_15_gram160_run0_eq

def box27031_15_gram160 : Tree 12 := .close 15 0x109790a4907292a1a9717140917471a0a140214071a442a0a470a2707140
private theorem box27031_15_gram160_checked : box27031_15_gram160.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram158_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram160_run (by decide +kernel)

def box27031_15_gram158 : Tree 12 := .split 1 0xa430 0 7 (97309804089540) box27031_15_gram159 box27031_15_gram160
private theorem box27031_15_gram158_checked : box27031_15_gram158.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram150_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram158_run box27031_15_gram158_left_eq box27031_15_gram158_right_eq box27031_15_gram159_checked box27031_15_gram160_checked

def box27031_15_gram150 : Tree 12 := .split 0 0x0 0 10 (-93823002524368) box27031_15_gram151 box27031_15_gram158
private theorem box27031_15_gram150_checked : box27031_15_gram150.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram134_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram150_run box27031_15_gram150_left_eq box27031_15_gram150_right_eq box27031_15_gram151_checked box27031_15_gram158_checked

def box27031_15_gram134 : Tree 12 := .split 0 0x0 4 7 (-164743236225480) box27031_15_gram135 box27031_15_gram150
private theorem box27031_15_gram134_checked : box27031_15_gram134.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram110_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram134_run box27031_15_gram134_left_eq box27031_15_gram134_right_eq box27031_15_gram135_checked box27031_15_gram150_checked

def box27031_15_gram110 : Tree 12 := .split 0 0x0 0 7 (74831993377561) box27031_15_gram111 box27031_15_gram134
private theorem box27031_15_gram110_checked : box27031_15_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram109_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram110_run box27031_15_gram110_left_eq box27031_15_gram110_right_eq box27031_15_gram111_checked box27031_15_gram134_checked

private def box27031_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram109_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_15_gram161_run0 : Option (Grid 12) := box27031_15_gram161_run0Rows.map Grid.ofRows
private theorem box27031_15_gram161_run0_eq : (box27031_15_gram109_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_15_gram161_run0 := by decide +kernel

private theorem box27031_15_gram161_run : box27031_15_gram109_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_15_gram161_run0 :=
  box27031_15_gram161_run0_eq

private def box27031_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram161_run0 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box27031_15_gram161_left : Option (Grid 12) := box27031_15_gram161_leftRows.map Grid.ofRows
private theorem box27031_15_gram161_left_eq : splitChild? row27031Orientation.signs box27031_15_gram161_run0 0 0 0 7 (74831993377561) false = box27031_15_gram161_left := by decide +kernel

private def box27031_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram161_run0 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box27031_15_gram161_right : Option (Grid 12) := box27031_15_gram161_rightRows.map Grid.ofRows
private theorem box27031_15_gram161_right_eq : splitChild? row27031Orientation.signs box27031_15_gram161_run0 0 0 0 7 (74831993377561) true = box27031_15_gram161_right := by decide +kernel

private def box27031_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram161_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_15_gram162_run0 : Option (Grid 12) := box27031_15_gram162_run0Rows.map Grid.ofRows
private theorem box27031_15_gram162_run0_eq : (box27031_15_gram161_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_15_gram162_run0 := by decide +kernel

private theorem box27031_15_gram162_run : box27031_15_gram161_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_15_gram162_run0 :=
  box27031_15_gram162_run0_eq

private def box27031_15_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram162_run0 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram162_left : Option (Grid 12) := box27031_15_gram162_leftRows.map Grid.ofRows
private theorem box27031_15_gram162_left_eq : splitChild? row27031Orientation.signs box27031_15_gram162_run0 0 0 4 7 (-164743236225480) false = box27031_15_gram162_left := by decide +kernel

private def box27031_15_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram162_run0 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram162_right : Option (Grid 12) := box27031_15_gram162_rightRows.map Grid.ofRows
private theorem box27031_15_gram162_right_eq : splitChild? row27031Orientation.signs box27031_15_gram162_run0 0 0 4 7 (-164743236225480) true = box27031_15_gram162_right := by decide +kernel

private def box27031_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram162_left.bind (run row27031Orientation.signs 7 0xa497a94090419174a4977194a470))).map Grid.toRows)
private def box27031_15_gram163_run0 : Option (Grid 12) := box27031_15_gram163_run0Rows.map Grid.ofRows
private theorem box27031_15_gram163_run0_eq : (box27031_15_gram162_left.bind (run row27031Orientation.signs 7 0xa497a94090419174a4977194a470)) = box27031_15_gram163_run0 := by decide +kernel

private theorem box27031_15_gram163_run : box27031_15_gram162_left.bind (run row27031Orientation.signs 7 0xa497a94090419174a4977194a470) = box27031_15_gram163_run0 :=
  box27031_15_gram163_run0_eq

def box27031_15_gram163 : Tree 12 := .close 7 0xa497a94090419174a4977194a470
private theorem box27031_15_gram163_checked : box27031_15_gram163.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram162_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram163_run (by decide +kernel)

private def box27031_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram162_right.bind (run row27031Orientation.signs 17 0xa094a974a0749041a47074a9a497a974917474a0a470714074a9a49771a474a0a470))).map Grid.toRows)
private def box27031_15_gram164_run0 : Option (Grid 12) := box27031_15_gram164_run0Rows.map Grid.ofRows
private theorem box27031_15_gram164_run0_eq : (box27031_15_gram162_right.bind (run row27031Orientation.signs 17 0xa094a974a0749041a47074a9a497a974917474a0a470714074a9a49771a474a0a470)) = box27031_15_gram164_run0 := by decide +kernel

private theorem box27031_15_gram164_run : box27031_15_gram162_right.bind (run row27031Orientation.signs 17 0xa094a974a0749041a47074a9a497a974917474a0a470714074a9a49771a474a0a470) = box27031_15_gram164_run0 :=
  box27031_15_gram164_run0_eq

def box27031_15_gram164 : Tree 12 := .close 17 0xa094a974a0749041a47074a9a497a974917474a0a470714074a9a49771a474a0a470
private theorem box27031_15_gram164_checked : box27031_15_gram164.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram162_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram164_run (by decide +kernel)

def box27031_15_gram162 : Tree 12 := .split 1 0x90a7 4 7 (-164743236225480) box27031_15_gram163 box27031_15_gram164
private theorem box27031_15_gram162_checked : box27031_15_gram162.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram161_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram162_run box27031_15_gram162_left_eq box27031_15_gram162_right_eq box27031_15_gram163_checked box27031_15_gram164_checked

private theorem box27031_15_gram165_run : box27031_15_gram161_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram161_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram161_right

private def box27031_15_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram161_right 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram165_left : Option (Grid 12) := box27031_15_gram165_leftRows.map Grid.ofRows
private theorem box27031_15_gram165_left_eq : splitChild? row27031Orientation.signs box27031_15_gram161_right 0 0 4 7 (-164743236225480) false = box27031_15_gram165_left := by decide +kernel

private def box27031_15_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram161_right 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram165_right : Option (Grid 12) := box27031_15_gram165_rightRows.map Grid.ofRows
private theorem box27031_15_gram165_right_eq : splitChild? row27031Orientation.signs box27031_15_gram161_right 0 0 4 7 (-164743236225480) true = box27031_15_gram165_right := by decide +kernel

private def box27031_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram165_left.bind (run row27031Orientation.signs 2 0xa4974270))).map Grid.toRows)
private def box27031_15_gram166_run0 : Option (Grid 12) := box27031_15_gram166_run0Rows.map Grid.ofRows
private theorem box27031_15_gram166_run0_eq : (box27031_15_gram165_left.bind (run row27031Orientation.signs 2 0xa4974270)) = box27031_15_gram166_run0 := by decide +kernel

private theorem box27031_15_gram166_run : box27031_15_gram165_left.bind (run row27031Orientation.signs 2 0xa4974270) = box27031_15_gram166_run0 :=
  box27031_15_gram166_run0_eq

private def box27031_15_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram166_run0 0 0 0 10 (-47472660474340) false).map Grid.toRows)
private def box27031_15_gram166_left : Option (Grid 12) := box27031_15_gram166_leftRows.map Grid.ofRows
private theorem box27031_15_gram166_left_eq : splitChild? row27031Orientation.signs box27031_15_gram166_run0 0 0 0 10 (-47472660474340) false = box27031_15_gram166_left := by decide +kernel

private def box27031_15_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram166_run0 0 0 0 10 (-47472660474340) true).map Grid.toRows)
private def box27031_15_gram166_right : Option (Grid 12) := box27031_15_gram166_rightRows.map Grid.ofRows
private theorem box27031_15_gram166_right_eq : splitChild? row27031Orientation.signs box27031_15_gram166_run0 0 0 0 10 (-47472660474340) true = box27031_15_gram166_right := by decide +kernel

private def box27031_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram166_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_15_gram167_run0 : Option (Grid 12) := box27031_15_gram167_run0Rows.map Grid.ofRows
private theorem box27031_15_gram167_run0_eq : (box27031_15_gram166_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_15_gram167_run0 := by decide +kernel

private theorem box27031_15_gram167_run : box27031_15_gram166_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_15_gram167_run0 :=
  box27031_15_gram167_run0_eq

private def box27031_15_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram167_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27031_15_gram167_left : Option (Grid 12) := box27031_15_gram167_leftRows.map Grid.ofRows
private theorem box27031_15_gram167_left_eq : splitChild? row27031Orientation.signs box27031_15_gram167_run0 0 0 0 7 (97309804089540) false = box27031_15_gram167_left := by decide +kernel

private def box27031_15_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram167_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27031_15_gram167_right : Option (Grid 12) := box27031_15_gram167_rightRows.map Grid.ofRows
private theorem box27031_15_gram167_right_eq : splitChild? row27031Orientation.signs box27031_15_gram167_run0 0 0 0 7 (97309804089540) true = box27031_15_gram167_right := by decide +kernel

private def box27031_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram167_left.bind (run row27031Orientation.signs 3 0x90a7a470a270))).map Grid.toRows)
private def box27031_15_gram168_run0 : Option (Grid 12) := box27031_15_gram168_run0Rows.map Grid.ofRows
private theorem box27031_15_gram168_run0_eq : (box27031_15_gram167_left.bind (run row27031Orientation.signs 3 0x90a7a470a270)) = box27031_15_gram168_run0 := by decide +kernel

private theorem box27031_15_gram168_run : box27031_15_gram167_left.bind (run row27031Orientation.signs 3 0x90a7a470a270) = box27031_15_gram168_run0 :=
  box27031_15_gram168_run0_eq

private def box27031_15_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram168_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram168_left : Option (Grid 12) := box27031_15_gram168_leftRows.map Grid.ofRows
private theorem box27031_15_gram168_left_eq : splitChild? row27031Orientation.signs box27031_15_gram168_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram168_left := by decide +kernel

private def box27031_15_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram168_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram168_right : Option (Grid 12) := box27031_15_gram168_rightRows.map Grid.ofRows
private theorem box27031_15_gram168_right_eq : splitChild? row27031Orientation.signs box27031_15_gram168_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram168_right := by decide +kernel

private def box27031_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram168_left.bind (run row27031Orientation.signs 6 0xa420429792a4a97442a0a497))).map Grid.toRows)
private def box27031_15_gram169_run0 : Option (Grid 12) := box27031_15_gram169_run0Rows.map Grid.ofRows
private theorem box27031_15_gram169_run0_eq : (box27031_15_gram168_left.bind (run row27031Orientation.signs 6 0xa420429792a4a97442a0a497)) = box27031_15_gram169_run0 := by decide +kernel

private theorem box27031_15_gram169_run : box27031_15_gram168_left.bind (run row27031Orientation.signs 6 0xa420429792a4a97442a0a497) = box27031_15_gram169_run0 :=
  box27031_15_gram169_run0_eq

def box27031_15_gram169 : Tree 12 := .close 6 0xa420429792a4a97442a0a497
private theorem box27031_15_gram169_checked : box27031_15_gram169.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram168_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram169_run (by decide +kernel)

private def box27031_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram168_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_15_gram170_run0 : Option (Grid 12) := box27031_15_gram170_run0Rows.map Grid.ofRows
private theorem box27031_15_gram170_run0_eq : (box27031_15_gram168_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_15_gram170_run0 := by decide +kernel

private theorem box27031_15_gram170_run : box27031_15_gram168_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_15_gram170_run0 :=
  box27031_15_gram170_run0_eq

def box27031_15_gram170 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_15_gram170_checked : box27031_15_gram170.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram168_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram170_run (by decide +kernel)

def box27031_15_gram168 : Tree 12 := .split 3 0x90a7a470a270 4 7 (-187221046937460) box27031_15_gram169 box27031_15_gram170
private theorem box27031_15_gram168_checked : box27031_15_gram168.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram167_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram168_run box27031_15_gram168_left_eq box27031_15_gram168_right_eq box27031_15_gram169_checked box27031_15_gram170_checked

private def box27031_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram167_right.bind (run row27031Orientation.signs 2 0xa2707320))).map Grid.toRows)
private def box27031_15_gram171_run0 : Option (Grid 12) := box27031_15_gram171_run0Rows.map Grid.ofRows
private theorem box27031_15_gram171_run0_eq : (box27031_15_gram167_right.bind (run row27031Orientation.signs 2 0xa2707320)) = box27031_15_gram171_run0 := by decide +kernel

private theorem box27031_15_gram171_run : box27031_15_gram167_right.bind (run row27031Orientation.signs 2 0xa2707320) = box27031_15_gram171_run0 :=
  box27031_15_gram171_run0_eq

private def box27031_15_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram171_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram171_left : Option (Grid 12) := box27031_15_gram171_leftRows.map Grid.ofRows
private theorem box27031_15_gram171_left_eq : splitChild? row27031Orientation.signs box27031_15_gram171_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram171_left := by decide +kernel

private def box27031_15_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram171_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram171_right : Option (Grid 12) := box27031_15_gram171_rightRows.map Grid.ofRows
private theorem box27031_15_gram171_right_eq : splitChild? row27031Orientation.signs box27031_15_gram171_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram171_right := by decide +kernel

private def box27031_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram171_left.bind (run row27031Orientation.signs 20 0x914091309310904393729072934192a090a4a9749174907132a0a34090a7a4977194917473407140))).map Grid.toRows)
private def box27031_15_gram172_run0 : Option (Grid 12) := box27031_15_gram172_run0Rows.map Grid.ofRows
private theorem box27031_15_gram172_run0_eq : (box27031_15_gram171_left.bind (run row27031Orientation.signs 20 0x914091309310904393729072934192a090a4a9749174907132a0a34090a7a4977194917473407140)) = box27031_15_gram172_run0 := by decide +kernel

private theorem box27031_15_gram172_run : box27031_15_gram171_left.bind (run row27031Orientation.signs 20 0x914091309310904393729072934192a090a4a9749174907132a0a34090a7a4977194917473407140) = box27031_15_gram172_run0 :=
  box27031_15_gram172_run0_eq

def box27031_15_gram172 : Tree 12 := .close 20 0x914091309310904393729072934192a090a4a9749174907132a0a34090a7a4977194917473407140
private theorem box27031_15_gram172_checked : box27031_15_gram172.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram171_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram172_run (by decide +kernel)

private def box27031_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram171_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470))).map Grid.toRows)
private def box27031_15_gram173_run0 : Option (Grid 12) := box27031_15_gram173_run0Rows.map Grid.ofRows
private theorem box27031_15_gram173_run0_eq : (box27031_15_gram171_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470)) = box27031_15_gram173_run0 := by decide +kernel

private theorem box27031_15_gram173_run : box27031_15_gram171_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470) = box27031_15_gram173_run0 :=
  box27031_15_gram173_run0_eq

def box27031_15_gram173 : Tree 12 := .close 5 0x429792a4a97442a0a470
private theorem box27031_15_gram173_checked : box27031_15_gram173.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram171_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram173_run (by decide +kernel)

def box27031_15_gram171 : Tree 12 := .split 2 0xa2707320 4 7 (-187221046937460) box27031_15_gram172 box27031_15_gram173
private theorem box27031_15_gram171_checked : box27031_15_gram171.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram167_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram171_run box27031_15_gram171_left_eq box27031_15_gram171_right_eq box27031_15_gram172_checked box27031_15_gram173_checked

def box27031_15_gram167 : Tree 12 := .split 1 0xa430 0 7 (97309804089540) box27031_15_gram168 box27031_15_gram171
private theorem box27031_15_gram167_checked : box27031_15_gram167.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram166_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram167_run box27031_15_gram167_left_eq box27031_15_gram167_right_eq box27031_15_gram168_checked box27031_15_gram171_checked

private def box27031_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram166_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_15_gram174_run0 : Option (Grid 12) := box27031_15_gram174_run0Rows.map Grid.ofRows
private theorem box27031_15_gram174_run0_eq : (box27031_15_gram166_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_15_gram174_run0 := by decide +kernel

private theorem box27031_15_gram174_run : box27031_15_gram166_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_15_gram174_run0 :=
  box27031_15_gram174_run0_eq

private def box27031_15_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram174_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27031_15_gram174_left : Option (Grid 12) := box27031_15_gram174_leftRows.map Grid.ofRows
private theorem box27031_15_gram174_left_eq : splitChild? row27031Orientation.signs box27031_15_gram174_run0 0 0 0 7 (97309804089540) false = box27031_15_gram174_left := by decide +kernel

private def box27031_15_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram174_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27031_15_gram174_right : Option (Grid 12) := box27031_15_gram174_rightRows.map Grid.ofRows
private theorem box27031_15_gram174_right_eq : splitChild? row27031Orientation.signs box27031_15_gram174_run0 0 0 0 7 (97309804089540) true = box27031_15_gram174_right := by decide +kernel

private def box27031_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram174_left.bind (run row27031Orientation.signs 3 0x42a0a470a270))).map Grid.toRows)
private def box27031_15_gram175_run0 : Option (Grid 12) := box27031_15_gram175_run0Rows.map Grid.ofRows
private theorem box27031_15_gram175_run0_eq : (box27031_15_gram174_left.bind (run row27031Orientation.signs 3 0x42a0a470a270)) = box27031_15_gram175_run0 := by decide +kernel

private theorem box27031_15_gram175_run : box27031_15_gram174_left.bind (run row27031Orientation.signs 3 0x42a0a470a270) = box27031_15_gram175_run0 :=
  box27031_15_gram175_run0_eq

private def box27031_15_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram175_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram175_left : Option (Grid 12) := box27031_15_gram175_leftRows.map Grid.ofRows
private theorem box27031_15_gram175_left_eq : splitChild? row27031Orientation.signs box27031_15_gram175_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram175_left := by decide +kernel

private def box27031_15_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram175_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram175_right : Option (Grid 12) := box27031_15_gram175_rightRows.map Grid.ofRows
private theorem box27031_15_gram175_right_eq : splitChild? row27031Orientation.signs box27031_15_gram175_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram175_right := by decide +kernel

private def box27031_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram175_left.bind (run row27031Orientation.signs 7 0xa420429792a4a97442a0a4974270))).map Grid.toRows)
private def box27031_15_gram176_run0 : Option (Grid 12) := box27031_15_gram176_run0Rows.map Grid.ofRows
private theorem box27031_15_gram176_run0_eq : (box27031_15_gram175_left.bind (run row27031Orientation.signs 7 0xa420429792a4a97442a0a4974270)) = box27031_15_gram176_run0 := by decide +kernel

private theorem box27031_15_gram176_run : box27031_15_gram175_left.bind (run row27031Orientation.signs 7 0xa420429792a4a97442a0a4974270) = box27031_15_gram176_run0 :=
  box27031_15_gram176_run0_eq

def box27031_15_gram176 : Tree 12 := .close 7 0xa420429792a4a97442a0a4974270
private theorem box27031_15_gram176_checked : box27031_15_gram176.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram175_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram176_run (by decide +kernel)

private def box27031_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram175_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470))).map Grid.toRows)
private def box27031_15_gram177_run0 : Option (Grid 12) := box27031_15_gram177_run0Rows.map Grid.ofRows
private theorem box27031_15_gram177_run0_eq : (box27031_15_gram175_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470)) = box27031_15_gram177_run0 := by decide +kernel

private theorem box27031_15_gram177_run : box27031_15_gram175_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470) = box27031_15_gram177_run0 :=
  box27031_15_gram177_run0_eq

def box27031_15_gram177 : Tree 12 := .close 5 0x429792a4a97442a0a470
private theorem box27031_15_gram177_checked : box27031_15_gram177.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram175_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram177_run (by decide +kernel)

def box27031_15_gram175 : Tree 12 := .split 3 0x42a0a470a270 4 7 (-187221046937460) box27031_15_gram176 box27031_15_gram177
private theorem box27031_15_gram175_checked : box27031_15_gram175.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram174_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram175_run box27031_15_gram175_left_eq box27031_15_gram175_right_eq box27031_15_gram176_checked box27031_15_gram177_checked

private def box27031_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram174_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_15_gram178_run0 : Option (Grid 12) := box27031_15_gram178_run0Rows.map Grid.ofRows
private theorem box27031_15_gram178_run0_eq : (box27031_15_gram174_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_15_gram178_run0 := by decide +kernel

private theorem box27031_15_gram178_run : box27031_15_gram174_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_15_gram178_run0 :=
  box27031_15_gram178_run0_eq

private def box27031_15_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram178_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram178_left : Option (Grid 12) := box27031_15_gram178_leftRows.map Grid.ofRows
private theorem box27031_15_gram178_left_eq : splitChild? row27031Orientation.signs box27031_15_gram178_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram178_left := by decide +kernel

private def box27031_15_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram178_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram178_right : Option (Grid 12) := box27031_15_gram178_rightRows.map Grid.ofRows
private theorem box27031_15_gram178_right_eq : splitChild? row27031Orientation.signs box27031_15_gram178_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram178_right := by decide +kernel

private def box27031_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram178_left.bind (run row27031Orientation.signs 24 0x9732934193a073a092a032a0a940a340a2409140a420429792a490a4a9749174907242a092a7a4977194a974a4707140))).map Grid.toRows)
private def box27031_15_gram179_run0 : Option (Grid 12) := box27031_15_gram179_run0Rows.map Grid.ofRows
private theorem box27031_15_gram179_run0_eq : (box27031_15_gram178_left.bind (run row27031Orientation.signs 24 0x9732934193a073a092a032a0a940a340a2409140a420429792a490a4a9749174907242a092a7a4977194a974a4707140)) = box27031_15_gram179_run0 := by decide +kernel

private theorem box27031_15_gram179_run : box27031_15_gram178_left.bind (run row27031Orientation.signs 24 0x9732934193a073a092a032a0a940a340a2409140a420429792a490a4a9749174907242a092a7a4977194a974a4707140) = box27031_15_gram179_run0 :=
  box27031_15_gram179_run0_eq

def box27031_15_gram179 : Tree 12 := .close 24 0x9732934193a073a092a032a0a940a340a2409140a420429792a490a4a9749174907242a092a7a4977194a974a4707140
private theorem box27031_15_gram179_checked : box27031_15_gram179.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram178_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram179_run (by decide +kernel)

private def box27031_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram178_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470))).map Grid.toRows)
private def box27031_15_gram180_run0 : Option (Grid 12) := box27031_15_gram180_run0Rows.map Grid.ofRows
private theorem box27031_15_gram180_run0_eq : (box27031_15_gram178_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470)) = box27031_15_gram180_run0 := by decide +kernel

private theorem box27031_15_gram180_run : box27031_15_gram178_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470) = box27031_15_gram180_run0 :=
  box27031_15_gram180_run0_eq

def box27031_15_gram180 : Tree 12 := .close 5 0x907292a090a4a974a470
private theorem box27031_15_gram180_checked : box27031_15_gram180.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram178_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram180_run (by decide +kernel)

def box27031_15_gram178 : Tree 12 := .split 2 0x90a7a270 4 7 (-187221046937460) box27031_15_gram179 box27031_15_gram180
private theorem box27031_15_gram178_checked : box27031_15_gram178.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram174_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram178_run box27031_15_gram178_left_eq box27031_15_gram178_right_eq box27031_15_gram179_checked box27031_15_gram180_checked

def box27031_15_gram174 : Tree 12 := .split 1 0xa430 0 7 (97309804089540) box27031_15_gram175 box27031_15_gram178
private theorem box27031_15_gram174_checked : box27031_15_gram174.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram166_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram174_run box27031_15_gram174_left_eq box27031_15_gram174_right_eq box27031_15_gram175_checked box27031_15_gram178_checked

def box27031_15_gram166 : Tree 12 := .split 2 0xa4974270 0 10 (-47472660474340) box27031_15_gram167 box27031_15_gram174
private theorem box27031_15_gram166_checked : box27031_15_gram166.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram165_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram166_run box27031_15_gram166_left_eq box27031_15_gram166_right_eq box27031_15_gram167_checked box27031_15_gram174_checked

private theorem box27031_15_gram181_run : box27031_15_gram165_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram165_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram165_right

private def box27031_15_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram165_right 0 0 0 10 (-47472660474340) false).map Grid.toRows)
private def box27031_15_gram181_left : Option (Grid 12) := box27031_15_gram181_leftRows.map Grid.ofRows
private theorem box27031_15_gram181_left_eq : splitChild? row27031Orientation.signs box27031_15_gram165_right 0 0 0 10 (-47472660474340) false = box27031_15_gram181_left := by decide +kernel

private def box27031_15_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram165_right 0 0 0 10 (-47472660474340) true).map Grid.toRows)
private def box27031_15_gram181_right : Option (Grid 12) := box27031_15_gram181_rightRows.map Grid.ofRows
private theorem box27031_15_gram181_right_eq : splitChild? row27031Orientation.signs box27031_15_gram165_right 0 0 0 10 (-47472660474340) true = box27031_15_gram181_right := by decide +kernel

private def box27031_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram181_left.bind (run row27031Orientation.signs 10 0x917471407180804387a084a080a3a340a140a470))).map Grid.toRows)
private def box27031_15_gram182_run0 : Option (Grid 12) := box27031_15_gram182_run0Rows.map Grid.ofRows
private theorem box27031_15_gram182_run0_eq : (box27031_15_gram181_left.bind (run row27031Orientation.signs 10 0x917471407180804387a084a080a3a340a140a470)) = box27031_15_gram182_run0 := by decide +kernel

private theorem box27031_15_gram182_run : box27031_15_gram181_left.bind (run row27031Orientation.signs 10 0x917471407180804387a084a080a3a340a140a470) = box27031_15_gram182_run0 :=
  box27031_15_gram182_run0_eq

private def box27031_15_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram182_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27031_15_gram182_left : Option (Grid 12) := box27031_15_gram182_leftRows.map Grid.ofRows
private theorem box27031_15_gram182_left_eq : splitChild? row27031Orientation.signs box27031_15_gram182_run0 0 0 0 7 (97309804089540) false = box27031_15_gram182_left := by decide +kernel

private def box27031_15_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram182_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27031_15_gram182_right : Option (Grid 12) := box27031_15_gram182_rightRows.map Grid.ofRows
private theorem box27031_15_gram182_right_eq : splitChild? row27031Orientation.signs box27031_15_gram182_run0 0 0 0 7 (97309804089540) true = box27031_15_gram182_right := by decide +kernel

private def box27031_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram182_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a2707140))).map Grid.toRows)
private def box27031_15_gram183_run0 : Option (Grid 12) := box27031_15_gram183_run0Rows.map Grid.ofRows
private theorem box27031_15_gram183_run0_eq : (box27031_15_gram182_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a2707140)) = box27031_15_gram183_run0 := by decide +kernel

private theorem box27031_15_gram183_run : box27031_15_gram182_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a2707140) = box27031_15_gram183_run0 :=
  box27031_15_gram183_run0_eq

def box27031_15_gram183 : Tree 12 := .close 8 0x7420429792a1a97142a021a0a2707140
private theorem box27031_15_gram183_checked : box27031_15_gram183.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram182_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram183_run (by decide +kernel)

private def box27031_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram182_right.bind (run row27031Orientation.signs 8 0x429792a1a97142a021a0a470a2707140))).map Grid.toRows)
private def box27031_15_gram184_run0 : Option (Grid 12) := box27031_15_gram184_run0Rows.map Grid.ofRows
private theorem box27031_15_gram184_run0_eq : (box27031_15_gram182_right.bind (run row27031Orientation.signs 8 0x429792a1a97142a021a0a470a2707140)) = box27031_15_gram184_run0 := by decide +kernel

private theorem box27031_15_gram184_run : box27031_15_gram182_right.bind (run row27031Orientation.signs 8 0x429792a1a97142a021a0a470a2707140) = box27031_15_gram184_run0 :=
  box27031_15_gram184_run0_eq

def box27031_15_gram184 : Tree 12 := .close 8 0x429792a1a97142a021a0a470a2707140
private theorem box27031_15_gram184_checked : box27031_15_gram184.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram182_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram184_run (by decide +kernel)

def box27031_15_gram182 : Tree 12 := .split 10 0x917471407180804387a084a080a3a340a140a470 0 7 (97309804089540) box27031_15_gram183 box27031_15_gram184
private theorem box27031_15_gram182_checked : box27031_15_gram182.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram181_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram182_run box27031_15_gram182_left_eq box27031_15_gram182_right_eq box27031_15_gram183_checked box27031_15_gram184_checked

private def box27031_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram181_right.bind (run row27031Orientation.signs 24 0x7180804387a084a0804384a0804384a0804384a0804384a0804384a0804384a0804384a0804384a080a373a0a340a470))).map Grid.toRows)
private def box27031_15_gram185_run0 : Option (Grid 12) := box27031_15_gram185_run0Rows.map Grid.ofRows
private theorem box27031_15_gram185_run0_eq : (box27031_15_gram181_right.bind (run row27031Orientation.signs 24 0x7180804387a084a0804384a0804384a0804384a0804384a0804384a0804384a0804384a0804384a080a373a0a340a470)) = box27031_15_gram185_run0 := by decide +kernel

private theorem box27031_15_gram185_run : box27031_15_gram181_right.bind (run row27031Orientation.signs 24 0x7180804387a084a0804384a0804384a0804384a0804384a0804384a0804384a0804384a0804384a080a373a0a340a470) = box27031_15_gram185_run0 :=
  box27031_15_gram185_run0_eq

private def box27031_15_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram185_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27031_15_gram185_left : Option (Grid 12) := box27031_15_gram185_leftRows.map Grid.ofRows
private theorem box27031_15_gram185_left_eq : splitChild? row27031Orientation.signs box27031_15_gram185_run0 0 0 0 7 (97309804089540) false = box27031_15_gram185_left := by decide +kernel

private def box27031_15_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram185_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27031_15_gram185_right : Option (Grid 12) := box27031_15_gram185_rightRows.map Grid.ofRows
private theorem box27031_15_gram185_right_eq : splitChild? row27031Orientation.signs box27031_15_gram185_run0 0 0 0 7 (97309804089540) true = box27031_15_gram185_right := by decide +kernel

private def box27031_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram185_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130))).map Grid.toRows)
private def box27031_15_gram186_run0 : Option (Grid 12) := box27031_15_gram186_run0Rows.map Grid.ofRows
private theorem box27031_15_gram186_run0_eq : (box27031_15_gram185_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130)) = box27031_15_gram186_run0 := by decide +kernel

private theorem box27031_15_gram186_run : box27031_15_gram185_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130) = box27031_15_gram186_run0 :=
  box27031_15_gram186_run0_eq

def box27031_15_gram186 : Tree 12 := .close 11 0x429792a1a97121a0a140917442a0a470a27071407130
private theorem box27031_15_gram186_checked : box27031_15_gram186.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram185_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram186_run (by decide +kernel)

private def box27031_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram185_right.bind (run row27031Orientation.signs 10 0x7420429792a1a971a1402140917442a0a2707140))).map Grid.toRows)
private def box27031_15_gram187_run0 : Option (Grid 12) := box27031_15_gram187_run0Rows.map Grid.ofRows
private theorem box27031_15_gram187_run0_eq : (box27031_15_gram185_right.bind (run row27031Orientation.signs 10 0x7420429792a1a971a1402140917442a0a2707140)) = box27031_15_gram187_run0 := by decide +kernel

private theorem box27031_15_gram187_run : box27031_15_gram185_right.bind (run row27031Orientation.signs 10 0x7420429792a1a971a1402140917442a0a2707140) = box27031_15_gram187_run0 :=
  box27031_15_gram187_run0_eq

def box27031_15_gram187 : Tree 12 := .close 10 0x7420429792a1a971a1402140917442a0a2707140
private theorem box27031_15_gram187_checked : box27031_15_gram187.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram185_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram187_run (by decide +kernel)

def box27031_15_gram185 : Tree 12 := .split 24 0x7180804387a084a0804384a0804384a0804384a0804384a0804384a0804384a0804384a0804384a080a373a0a340a470 0 7 (97309804089540) box27031_15_gram186 box27031_15_gram187
private theorem box27031_15_gram185_checked : box27031_15_gram185.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram181_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram185_run box27031_15_gram185_left_eq box27031_15_gram185_right_eq box27031_15_gram186_checked box27031_15_gram187_checked

def box27031_15_gram181 : Tree 12 := .split 0 0x0 0 10 (-47472660474340) box27031_15_gram182 box27031_15_gram185
private theorem box27031_15_gram181_checked : box27031_15_gram181.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram165_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram181_run box27031_15_gram181_left_eq box27031_15_gram181_right_eq box27031_15_gram182_checked box27031_15_gram185_checked

def box27031_15_gram165 : Tree 12 := .split 0 0x0 4 7 (-164743236225480) box27031_15_gram166 box27031_15_gram181
private theorem box27031_15_gram165_checked : box27031_15_gram165.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram161_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram165_run box27031_15_gram165_left_eq box27031_15_gram165_right_eq box27031_15_gram166_checked box27031_15_gram181_checked

def box27031_15_gram161 : Tree 12 := .split 1 0xa430 0 7 (74831993377561) box27031_15_gram162 box27031_15_gram165
private theorem box27031_15_gram161_checked : box27031_15_gram161.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram109_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram161_run box27031_15_gram161_left_eq box27031_15_gram161_right_eq box27031_15_gram162_checked box27031_15_gram165_checked

def box27031_15_gram109 : Tree 12 := .split 1 0xa497 0 10 (-70647831499354) box27031_15_gram110 box27031_15_gram161
private theorem box27031_15_gram109_checked : box27031_15_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram108_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram109_run box27031_15_gram109_left_eq box27031_15_gram109_right_eq box27031_15_gram110_checked box27031_15_gram161_checked

private theorem box27031_15_gram188_run : box27031_15_gram108_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram108_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram108_right

private def box27031_15_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram108_right 0 0 0 10 (-70647831499354) false).map Grid.toRows)
private def box27031_15_gram188_left : Option (Grid 12) := box27031_15_gram188_leftRows.map Grid.ofRows
private theorem box27031_15_gram188_left_eq : splitChild? row27031Orientation.signs box27031_15_gram108_right 0 0 0 10 (-70647831499354) false = box27031_15_gram188_left := by decide +kernel

private def box27031_15_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram108_right 0 0 0 10 (-70647831499354) true).map Grid.toRows)
private def box27031_15_gram188_right : Option (Grid 12) := box27031_15_gram188_rightRows.map Grid.ofRows
private theorem box27031_15_gram188_right_eq : splitChild? row27031Orientation.signs box27031_15_gram108_right 0 0 0 10 (-70647831499354) true = box27031_15_gram188_right := by decide +kernel

private def box27031_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram188_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_15_gram189_run0 : Option (Grid 12) := box27031_15_gram189_run0Rows.map Grid.ofRows
private theorem box27031_15_gram189_run0_eq : (box27031_15_gram188_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_15_gram189_run0 := by decide +kernel

private theorem box27031_15_gram189_run : box27031_15_gram188_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_15_gram189_run0 :=
  box27031_15_gram189_run0_eq

private def box27031_15_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram189_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27031_15_gram189_left : Option (Grid 12) := box27031_15_gram189_leftRows.map Grid.ofRows
private theorem box27031_15_gram189_left_eq : splitChild? row27031Orientation.signs box27031_15_gram189_run0 0 0 4 7 (-74831993377562) false = box27031_15_gram189_left := by decide +kernel

private def box27031_15_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram189_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27031_15_gram189_right : Option (Grid 12) := box27031_15_gram189_rightRows.map Grid.ofRows
private theorem box27031_15_gram189_right_eq : splitChild? row27031Orientation.signs box27031_15_gram189_run0 0 0 4 7 (-74831993377562) true = box27031_15_gram189_right := by decide +kernel

private theorem box27031_15_gram190_run : box27031_15_gram189_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram189_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram189_left

private def box27031_15_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram189_left 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box27031_15_gram190_left : Option (Grid 12) := box27031_15_gram190_leftRows.map Grid.ofRows
private theorem box27031_15_gram190_left_eq : splitChild? row27031Orientation.signs box27031_15_gram189_left 0 0 0 7 (74831993377561) false = box27031_15_gram190_left := by decide +kernel

private def box27031_15_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram189_left 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box27031_15_gram190_right : Option (Grid 12) := box27031_15_gram190_rightRows.map Grid.ofRows
private theorem box27031_15_gram190_right_eq : splitChild? row27031Orientation.signs box27031_15_gram189_left 0 0 0 7 (74831993377561) true = box27031_15_gram190_right := by decide +kernel

private def box27031_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram190_left.bind (run row27031Orientation.signs 12 0xa041a470a074a47171407130734171307341734071407120))).map Grid.toRows)
private def box27031_15_gram191_run0 : Option (Grid 12) := box27031_15_gram191_run0Rows.map Grid.ofRows
private theorem box27031_15_gram191_run0_eq : (box27031_15_gram190_left.bind (run row27031Orientation.signs 12 0xa041a470a074a47171407130734171307341734071407120)) = box27031_15_gram191_run0 := by decide +kernel

private theorem box27031_15_gram191_run : box27031_15_gram190_left.bind (run row27031Orientation.signs 12 0xa041a470a074a47171407130734171307341734071407120) = box27031_15_gram191_run0 :=
  box27031_15_gram191_run0_eq

def box27031_15_gram191 : Tree 12 := .close 12 0xa041a470a074a47171407130734171307341734071407120
private theorem box27031_15_gram191_checked : box27031_15_gram191.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram190_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram191_run (by decide +kernel)

private theorem box27031_15_gram192_run : box27031_15_gram190_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram190_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram190_right

private def box27031_15_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram190_right 0 0 0 10 (-93823002524368) false).map Grid.toRows)
private def box27031_15_gram192_left : Option (Grid 12) := box27031_15_gram192_leftRows.map Grid.ofRows
private theorem box27031_15_gram192_left_eq : splitChild? row27031Orientation.signs box27031_15_gram190_right 0 0 0 10 (-93823002524368) false = box27031_15_gram192_left := by decide +kernel

private def box27031_15_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram190_right 0 0 0 10 (-93823002524368) true).map Grid.toRows)
private def box27031_15_gram192_right : Option (Grid 12) := box27031_15_gram192_rightRows.map Grid.ofRows
private theorem box27031_15_gram192_right_eq : splitChild? row27031Orientation.signs box27031_15_gram190_right 0 0 0 10 (-93823002524368) true = box27031_15_gram192_right := by decide +kernel

private def box27031_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram192_left.bind (run row27031Orientation.signs 4 0x74a0a470a430a410))).map Grid.toRows)
private def box27031_15_gram193_run0 : Option (Grid 12) := box27031_15_gram193_run0Rows.map Grid.ofRows
private theorem box27031_15_gram193_run0_eq : (box27031_15_gram192_left.bind (run row27031Orientation.signs 4 0x74a0a470a430a410)) = box27031_15_gram193_run0 := by decide +kernel

private theorem box27031_15_gram193_run : box27031_15_gram192_left.bind (run row27031Orientation.signs 4 0x74a0a470a430a410) = box27031_15_gram193_run0 :=
  box27031_15_gram193_run0_eq

def box27031_15_gram193 : Tree 12 := .close 4 0x74a0a470a430a410
private theorem box27031_15_gram193_checked : box27031_15_gram193.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram192_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram193_run (by decide +kernel)

private def box27031_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram192_right.bind (run row27031Orientation.signs 2 0xa430a410))).map Grid.toRows)
private def box27031_15_gram194_run0 : Option (Grid 12) := box27031_15_gram194_run0Rows.map Grid.ofRows
private theorem box27031_15_gram194_run0_eq : (box27031_15_gram192_right.bind (run row27031Orientation.signs 2 0xa430a410)) = box27031_15_gram194_run0 := by decide +kernel

private theorem box27031_15_gram194_run : box27031_15_gram192_right.bind (run row27031Orientation.signs 2 0xa430a410) = box27031_15_gram194_run0 :=
  box27031_15_gram194_run0_eq

private def box27031_15_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram194_run0 0 0 0 7 (97309804089540) false).map Grid.toRows)
private def box27031_15_gram194_left : Option (Grid 12) := box27031_15_gram194_leftRows.map Grid.ofRows
private theorem box27031_15_gram194_left_eq : splitChild? row27031Orientation.signs box27031_15_gram194_run0 0 0 0 7 (97309804089540) false = box27031_15_gram194_left := by decide +kernel

private def box27031_15_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram194_run0 0 0 0 7 (97309804089540) true).map Grid.toRows)
private def box27031_15_gram194_right : Option (Grid 12) := box27031_15_gram194_rightRows.map Grid.ofRows
private theorem box27031_15_gram194_right_eq : splitChild? row27031Orientation.signs box27031_15_gram194_run0 0 0 0 7 (97309804089540) true = box27031_15_gram194_right := by decide +kernel

private def box27031_15_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram194_left.bind (run row27031Orientation.signs 2 0xa041a470))).map Grid.toRows)
private def box27031_15_gram195_run0 : Option (Grid 12) := box27031_15_gram195_run0Rows.map Grid.ofRows
private theorem box27031_15_gram195_run0_eq : (box27031_15_gram194_left.bind (run row27031Orientation.signs 2 0xa041a470)) = box27031_15_gram195_run0 := by decide +kernel

private theorem box27031_15_gram195_run : box27031_15_gram194_left.bind (run row27031Orientation.signs 2 0xa041a470) = box27031_15_gram195_run0 :=
  box27031_15_gram195_run0_eq

def box27031_15_gram195 : Tree 12 := .close 2 0xa041a470
private theorem box27031_15_gram195_checked : box27031_15_gram195.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram194_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram195_run (by decide +kernel)

private def box27031_15_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram194_right.bind (run row27031Orientation.signs 7 0xa294a974927474a042a0a470a270))).map Grid.toRows)
private def box27031_15_gram196_run0 : Option (Grid 12) := box27031_15_gram196_run0Rows.map Grid.ofRows
private theorem box27031_15_gram196_run0_eq : (box27031_15_gram194_right.bind (run row27031Orientation.signs 7 0xa294a974927474a042a0a470a270)) = box27031_15_gram196_run0 := by decide +kernel

private theorem box27031_15_gram196_run : box27031_15_gram194_right.bind (run row27031Orientation.signs 7 0xa294a974927474a042a0a470a270) = box27031_15_gram196_run0 :=
  box27031_15_gram196_run0_eq

def box27031_15_gram196 : Tree 12 := .close 7 0xa294a974927474a042a0a470a270
private theorem box27031_15_gram196_checked : box27031_15_gram196.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram194_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram196_run (by decide +kernel)

def box27031_15_gram194 : Tree 12 := .split 2 0xa430a410 0 7 (97309804089540) box27031_15_gram195 box27031_15_gram196
private theorem box27031_15_gram194_checked : box27031_15_gram194.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram192_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram194_run box27031_15_gram194_left_eq box27031_15_gram194_right_eq box27031_15_gram195_checked box27031_15_gram196_checked

def box27031_15_gram192 : Tree 12 := .split 0 0x0 0 10 (-93823002524368) box27031_15_gram193 box27031_15_gram194
private theorem box27031_15_gram192_checked : box27031_15_gram192.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram190_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram192_run box27031_15_gram192_left_eq box27031_15_gram192_right_eq box27031_15_gram193_checked box27031_15_gram194_checked

def box27031_15_gram190 : Tree 12 := .split 0 0x0 0 7 (74831993377561) box27031_15_gram191 box27031_15_gram192
private theorem box27031_15_gram190_checked : box27031_15_gram190.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram189_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram190_run box27031_15_gram190_left_eq box27031_15_gram190_right_eq box27031_15_gram191_checked box27031_15_gram192_checked

private def box27031_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram189_right.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_15_gram197_run0 : Option (Grid 12) := box27031_15_gram197_run0Rows.map Grid.ofRows
private theorem box27031_15_gram197_run0_eq : (box27031_15_gram189_right.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_15_gram197_run0 := by decide +kernel

private theorem box27031_15_gram197_run : box27031_15_gram189_right.bind (run row27031Orientation.signs 2 0x73417140) = box27031_15_gram197_run0 :=
  box27031_15_gram197_run0_eq

private def box27031_15_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram197_run0 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box27031_15_gram197_left : Option (Grid 12) := box27031_15_gram197_leftRows.map Grid.ofRows
private theorem box27031_15_gram197_left_eq : splitChild? row27031Orientation.signs box27031_15_gram197_run0 0 0 0 7 (74831993377561) false = box27031_15_gram197_left := by decide +kernel

private def box27031_15_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram197_run0 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box27031_15_gram197_right : Option (Grid 12) := box27031_15_gram197_rightRows.map Grid.ofRows
private theorem box27031_15_gram197_right_eq : splitChild? row27031Orientation.signs box27031_15_gram197_run0 0 0 0 7 (74831993377561) true = box27031_15_gram197_right := by decide +kernel

private def box27031_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram197_left.bind (run row27031Orientation.signs 4 0xa471a47071307320))).map Grid.toRows)
private def box27031_15_gram198_run0 : Option (Grid 12) := box27031_15_gram198_run0Rows.map Grid.ofRows
private theorem box27031_15_gram198_run0_eq : (box27031_15_gram197_left.bind (run row27031Orientation.signs 4 0xa471a47071307320)) = box27031_15_gram198_run0 := by decide +kernel

private theorem box27031_15_gram198_run : box27031_15_gram197_left.bind (run row27031Orientation.signs 4 0xa471a47071307320) = box27031_15_gram198_run0 :=
  box27031_15_gram198_run0_eq

def box27031_15_gram198 : Tree 12 := .close 4 0xa471a47071307320
private theorem box27031_15_gram198_checked : box27031_15_gram198.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram197_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram198_run (by decide +kernel)

private def box27031_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram197_right.bind (run row27031Orientation.signs 9 0x743173a0a34071407130734173a0a4707140))).map Grid.toRows)
private def box27031_15_gram199_run0 : Option (Grid 12) := box27031_15_gram199_run0Rows.map Grid.ofRows
private theorem box27031_15_gram199_run0_eq : (box27031_15_gram197_right.bind (run row27031Orientation.signs 9 0x743173a0a34071407130734173a0a4707140)) = box27031_15_gram199_run0 := by decide +kernel

private theorem box27031_15_gram199_run : box27031_15_gram197_right.bind (run row27031Orientation.signs 9 0x743173a0a34071407130734173a0a4707140) = box27031_15_gram199_run0 :=
  box27031_15_gram199_run0_eq

def box27031_15_gram199 : Tree 12 := .close 9 0x743173a0a34071407130734173a0a4707140
private theorem box27031_15_gram199_checked : box27031_15_gram199.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram197_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram199_run (by decide +kernel)

def box27031_15_gram197 : Tree 12 := .split 2 0x73417140 0 7 (74831993377561) box27031_15_gram198 box27031_15_gram199
private theorem box27031_15_gram197_checked : box27031_15_gram197.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram189_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram197_run box27031_15_gram197_left_eq box27031_15_gram197_right_eq box27031_15_gram198_checked box27031_15_gram199_checked

def box27031_15_gram189 : Tree 12 := .split 2 0xa130a410 4 7 (-74831993377562) box27031_15_gram190 box27031_15_gram197
private theorem box27031_15_gram189_checked : box27031_15_gram189.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram188_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram189_run box27031_15_gram189_left_eq box27031_15_gram189_right_eq box27031_15_gram190_checked box27031_15_gram197_checked

private def box27031_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram188_right.bind (run row27031Orientation.signs 4 0xa430a130a410a310))).map Grid.toRows)
private def box27031_15_gram200_run0 : Option (Grid 12) := box27031_15_gram200_run0Rows.map Grid.ofRows
private theorem box27031_15_gram200_run0_eq : (box27031_15_gram188_right.bind (run row27031Orientation.signs 4 0xa430a130a410a310)) = box27031_15_gram200_run0 := by decide +kernel

private theorem box27031_15_gram200_run : box27031_15_gram188_right.bind (run row27031Orientation.signs 4 0xa430a130a410a310) = box27031_15_gram200_run0 :=
  box27031_15_gram200_run0_eq

private def box27031_15_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram200_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27031_15_gram200_left : Option (Grid 12) := box27031_15_gram200_leftRows.map Grid.ofRows
private theorem box27031_15_gram200_left_eq : splitChild? row27031Orientation.signs box27031_15_gram200_run0 0 0 4 7 (-74831993377562) false = box27031_15_gram200_left := by decide +kernel

private def box27031_15_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram200_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27031_15_gram200_right : Option (Grid 12) := box27031_15_gram200_rightRows.map Grid.ofRows
private theorem box27031_15_gram200_right_eq : splitChild? row27031Orientation.signs box27031_15_gram200_run0 0 0 4 7 (-74831993377562) true = box27031_15_gram200_right := by decide +kernel

private def box27031_15_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram200_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_15_gram201_run0 : Option (Grid 12) := box27031_15_gram201_run0Rows.map Grid.ofRows
private theorem box27031_15_gram201_run0_eq : (box27031_15_gram200_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_15_gram201_run0 := by decide +kernel

private theorem box27031_15_gram201_run : box27031_15_gram200_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_15_gram201_run0 :=
  box27031_15_gram201_run0_eq

private def box27031_15_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram201_run0 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box27031_15_gram201_left : Option (Grid 12) := box27031_15_gram201_leftRows.map Grid.ofRows
private theorem box27031_15_gram201_left_eq : splitChild? row27031Orientation.signs box27031_15_gram201_run0 0 0 0 7 (74831993377561) false = box27031_15_gram201_left := by decide +kernel

private def box27031_15_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram201_run0 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box27031_15_gram201_right : Option (Grid 12) := box27031_15_gram201_rightRows.map Grid.ofRows
private theorem box27031_15_gram201_right_eq : splitChild? row27031Orientation.signs box27031_15_gram201_run0 0 0 0 7 (74831993377561) true = box27031_15_gram201_right := by decide +kernel

private def box27031_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram201_left.bind (run row27031Orientation.signs 17 0xa08780a470a4a084a074804387a084a0a480a4708740a084804384a080a3a340a470))).map Grid.toRows)
private def box27031_15_gram202_run0 : Option (Grid 12) := box27031_15_gram202_run0Rows.map Grid.ofRows
private theorem box27031_15_gram202_run0_eq : (box27031_15_gram201_left.bind (run row27031Orientation.signs 17 0xa08780a470a4a084a074804387a084a0a480a4708740a084804384a080a3a340a470)) = box27031_15_gram202_run0 := by decide +kernel

private theorem box27031_15_gram202_run : box27031_15_gram201_left.bind (run row27031Orientation.signs 17 0xa08780a470a4a084a074804387a084a0a480a4708740a084804384a080a3a340a470) = box27031_15_gram202_run0 :=
  box27031_15_gram202_run0_eq

def box27031_15_gram202 : Tree 12 := .close 17 0xa08780a470a4a084a074804387a084a0a480a4708740a084804384a080a3a340a470
private theorem box27031_15_gram202_checked : box27031_15_gram202.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram201_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram202_run (by decide +kernel)

private theorem box27031_15_gram203_run : box27031_15_gram201_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram201_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram201_right

private def box27031_15_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram201_right 0 0 0 10 (-47472660474340) false).map Grid.toRows)
private def box27031_15_gram203_left : Option (Grid 12) := box27031_15_gram203_leftRows.map Grid.ofRows
private theorem box27031_15_gram203_left_eq : splitChild? row27031Orientation.signs box27031_15_gram201_right 0 0 0 10 (-47472660474340) false = box27031_15_gram203_left := by decide +kernel

private def box27031_15_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram201_right 0 0 0 10 (-47472660474340) true).map Grid.toRows)
private def box27031_15_gram203_right : Option (Grid 12) := box27031_15_gram203_rightRows.map Grid.ofRows
private theorem box27031_15_gram203_right_eq : splitChild? row27031Orientation.signs box27031_15_gram201_right 0 0 0 10 (-47472660474340) true = box27031_15_gram203_right := by decide +kernel

private def box27031_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram203_left.bind (run row27031Orientation.signs 13 0x7420429792a1917421a0a140714071a4a97442a0a470a270a430))).map Grid.toRows)
private def box27031_15_gram204_run0 : Option (Grid 12) := box27031_15_gram204_run0Rows.map Grid.ofRows
private theorem box27031_15_gram204_run0_eq : (box27031_15_gram203_left.bind (run row27031Orientation.signs 13 0x7420429792a1917421a0a140714071a4a97442a0a470a270a430)) = box27031_15_gram204_run0 := by decide +kernel

private theorem box27031_15_gram204_run : box27031_15_gram203_left.bind (run row27031Orientation.signs 13 0x7420429792a1917421a0a140714071a4a97442a0a470a270a430) = box27031_15_gram204_run0 :=
  box27031_15_gram204_run0_eq

def box27031_15_gram204 : Tree 12 := .close 13 0x7420429792a1917421a0a140714071a4a97442a0a470a270a430
private theorem box27031_15_gram204_checked : box27031_15_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram203_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram204_run (by decide +kernel)

private def box27031_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram203_right.bind (run row27031Orientation.signs 22 0xa072a240429792a1a971a480a1809174804384a0a48071408430713080a373a021a0a340a140a470a270a310))).map Grid.toRows)
private def box27031_15_gram205_run0 : Option (Grid 12) := box27031_15_gram205_run0Rows.map Grid.ofRows
private theorem box27031_15_gram205_run0_eq : (box27031_15_gram203_right.bind (run row27031Orientation.signs 22 0xa072a240429792a1a971a480a1809174804384a0a48071408430713080a373a021a0a340a140a470a270a310)) = box27031_15_gram205_run0 := by decide +kernel

private theorem box27031_15_gram205_run : box27031_15_gram203_right.bind (run row27031Orientation.signs 22 0xa072a240429792a1a971a480a1809174804384a0a48071408430713080a373a021a0a340a140a470a270a310) = box27031_15_gram205_run0 :=
  box27031_15_gram205_run0_eq

def box27031_15_gram205 : Tree 12 := .close 22 0xa072a240429792a1a971a480a1809174804384a0a48071408430713080a373a021a0a340a140a470a270a310
private theorem box27031_15_gram205_checked : box27031_15_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram203_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram205_run (by decide +kernel)

def box27031_15_gram203 : Tree 12 := .split 0 0x0 0 10 (-47472660474340) box27031_15_gram204 box27031_15_gram205
private theorem box27031_15_gram203_checked : box27031_15_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram201_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram203_run box27031_15_gram203_left_eq box27031_15_gram203_right_eq box27031_15_gram204_checked box27031_15_gram205_checked

def box27031_15_gram201 : Tree 12 := .split 1 0xa497 0 7 (74831993377561) box27031_15_gram202 box27031_15_gram203
private theorem box27031_15_gram201_checked : box27031_15_gram201.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram200_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram201_run box27031_15_gram201_left_eq box27031_15_gram201_right_eq box27031_15_gram202_checked box27031_15_gram203_checked

private def box27031_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram200_right.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_15_gram206_run0 : Option (Grid 12) := box27031_15_gram206_run0Rows.map Grid.ofRows
private theorem box27031_15_gram206_run0_eq : (box27031_15_gram200_right.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_15_gram206_run0 := by decide +kernel

private theorem box27031_15_gram206_run : box27031_15_gram200_right.bind (run row27031Orientation.signs 2 0x73417140) = box27031_15_gram206_run0 :=
  box27031_15_gram206_run0_eq

private def box27031_15_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram206_run0 0 0 0 7 (74831993377561) false).map Grid.toRows)
private def box27031_15_gram206_left : Option (Grid 12) := box27031_15_gram206_leftRows.map Grid.ofRows
private theorem box27031_15_gram206_left_eq : splitChild? row27031Orientation.signs box27031_15_gram206_run0 0 0 0 7 (74831993377561) false = box27031_15_gram206_left := by decide +kernel

private def box27031_15_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram206_run0 0 0 0 7 (74831993377561) true).map Grid.toRows)
private def box27031_15_gram206_right : Option (Grid 12) := box27031_15_gram206_rightRows.map Grid.ofRows
private theorem box27031_15_gram206_right_eq : splitChild? row27031Orientation.signs box27031_15_gram206_run0 0 0 0 7 (74831993377561) true = box27031_15_gram206_right := by decide +kernel

private def box27031_15_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram206_left.bind (run row27031Orientation.signs 8 0xa470a41070a4a074a471714071307320))).map Grid.toRows)
private def box27031_15_gram207_run0 : Option (Grid 12) := box27031_15_gram207_run0Rows.map Grid.ofRows
private theorem box27031_15_gram207_run0_eq : (box27031_15_gram206_left.bind (run row27031Orientation.signs 8 0xa470a41070a4a074a471714071307320)) = box27031_15_gram207_run0 := by decide +kernel

private theorem box27031_15_gram207_run : box27031_15_gram206_left.bind (run row27031Orientation.signs 8 0xa470a41070a4a074a471714071307320) = box27031_15_gram207_run0 :=
  box27031_15_gram207_run0_eq

def box27031_15_gram207 : Tree 12 := .close 8 0xa470a41070a4a074a471714071307320
private theorem box27031_15_gram207_checked : box27031_15_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram206_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram207_run (by decide +kernel)

private def box27031_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram206_right.bind (run row27031Orientation.signs 21 0xa084a074a48380a1804184a0a340a140a31080a3a041a470a3707340a471734171407130734173407140))).map Grid.toRows)
private def box27031_15_gram208_run0 : Option (Grid 12) := box27031_15_gram208_run0Rows.map Grid.ofRows
private theorem box27031_15_gram208_run0_eq : (box27031_15_gram206_right.bind (run row27031Orientation.signs 21 0xa084a074a48380a1804184a0a340a140a31080a3a041a470a3707340a471734171407130734173407140)) = box27031_15_gram208_run0 := by decide +kernel

private theorem box27031_15_gram208_run : box27031_15_gram206_right.bind (run row27031Orientation.signs 21 0xa084a074a48380a1804184a0a340a140a31080a3a041a470a3707340a471734171407130734173407140) = box27031_15_gram208_run0 :=
  box27031_15_gram208_run0_eq

def box27031_15_gram208 : Tree 12 := .close 21 0xa084a074a48380a1804184a0a340a140a31080a3a041a470a3707340a471734171407130734173407140
private theorem box27031_15_gram208_checked : box27031_15_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram206_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram208_run (by decide +kernel)

def box27031_15_gram206 : Tree 12 := .split 2 0x73417140 0 7 (74831993377561) box27031_15_gram207 box27031_15_gram208
private theorem box27031_15_gram206_checked : box27031_15_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram200_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram206_run box27031_15_gram206_left_eq box27031_15_gram206_right_eq box27031_15_gram207_checked box27031_15_gram208_checked

def box27031_15_gram200 : Tree 12 := .split 4 0xa430a130a410a310 4 7 (-74831993377562) box27031_15_gram201 box27031_15_gram206
private theorem box27031_15_gram200_checked : box27031_15_gram200.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram188_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram200_run box27031_15_gram200_left_eq box27031_15_gram200_right_eq box27031_15_gram201_checked box27031_15_gram206_checked

def box27031_15_gram188 : Tree 12 := .split 0 0x0 0 10 (-70647831499354) box27031_15_gram189 box27031_15_gram200
private theorem box27031_15_gram188_checked : box27031_15_gram188.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram108_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram188_run box27031_15_gram188_left_eq box27031_15_gram188_right_eq box27031_15_gram189_checked box27031_15_gram200_checked

def box27031_15_gram108 : Tree 12 := .split 1 0x7120 4 7 (-119787614801521) box27031_15_gram109 box27031_15_gram188
theorem box27031_15_gram108_checked : box27031_15_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram107_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram108_run box27031_15_gram108_left_eq box27031_15_gram108_right_eq box27031_15_gram109_checked box27031_15_gram188_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
