module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.Bounds

/-! # Gram checks for row 27031 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram105_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_13_gram106_run0 : Option (Grid 12) := box27031_13_gram106_run0Rows.map Grid.ofRows
private theorem box27031_13_gram106_run0_eq : (box27031_13_gram105_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_13_gram106_run0 := by decide +kernel

private theorem box27031_13_gram106_run : box27031_13_gram105_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_13_gram106_run0 :=
  box27031_13_gram106_run0_eq

private def box27031_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram106_run0 0 0 4 7 (-118321138968951) false).map Grid.toRows)
private def box27031_13_gram106_left : Option (Grid 12) := box27031_13_gram106_leftRows.map Grid.ofRows
private theorem box27031_13_gram106_left_eq : splitChild? row27031Orientation.signs box27031_13_gram106_run0 0 0 4 7 (-118321138968951) false = box27031_13_gram106_left := by decide +kernel

private def box27031_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram106_run0 0 0 4 7 (-118321138968951) true).map Grid.toRows)
private def box27031_13_gram106_right : Option (Grid 12) := box27031_13_gram106_rightRows.map Grid.ofRows
private theorem box27031_13_gram106_right_eq : splitChild? row27031Orientation.signs box27031_13_gram106_run0 0 0 4 7 (-118321138968951) true = box27031_13_gram106_right := by decide +kernel

private def box27031_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram106_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_13_gram107_run0 : Option (Grid 12) := box27031_13_gram107_run0Rows.map Grid.ofRows
private theorem box27031_13_gram107_run0_eq : (box27031_13_gram106_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_13_gram107_run0 := by decide +kernel

private theorem box27031_13_gram107_run : box27031_13_gram106_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_13_gram107_run0 :=
  box27031_13_gram107_run0_eq

private def box27031_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram107_run0 0 0 0 10 (-69250730031355) false).map Grid.toRows)
private def box27031_13_gram107_left : Option (Grid 12) := box27031_13_gram107_leftRows.map Grid.ofRows
private theorem box27031_13_gram107_left_eq : splitChild? row27031Orientation.signs box27031_13_gram107_run0 0 0 0 10 (-69250730031355) false = box27031_13_gram107_left := by decide +kernel

private def box27031_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram107_run0 0 0 0 10 (-69250730031355) true).map Grid.toRows)
private def box27031_13_gram107_right : Option (Grid 12) := box27031_13_gram107_rightRows.map Grid.ofRows
private theorem box27031_13_gram107_right_eq : splitChild? row27031Orientation.signs box27031_13_gram107_run0 0 0 0 10 (-69250730031355) true = box27031_13_gram107_right := by decide +kernel

private theorem box27031_13_gram108_run : box27031_13_gram107_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram107_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram107_left

private def box27031_13_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram107_left 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box27031_13_gram108_left : Option (Grid 12) := box27031_13_gram108_leftRows.map Grid.ofRows
private theorem box27031_13_gram108_left_eq : splitChild? row27031Orientation.signs box27031_13_gram107_left 0 0 0 7 (73001715535639) false = box27031_13_gram108_left := by decide +kernel

private def box27031_13_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram107_left 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box27031_13_gram108_right : Option (Grid 12) := box27031_13_gram108_rightRows.map Grid.ofRows
private theorem box27031_13_gram108_right_eq : splitChild? row27031Orientation.signs box27031_13_gram107_left 0 0 0 7 (73001715535639) true = box27031_13_gram108_right := by decide +kernel

private theorem box27031_13_gram109_run : box27031_13_gram108_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram108_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram108_left

private def box27031_13_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram108_left 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram109_left : Option (Grid 12) := box27031_13_gram109_leftRows.map Grid.ofRows
private theorem box27031_13_gram109_left_eq : splitChild? row27031Orientation.signs box27031_13_gram108_left 0 0 4 7 (-163640562402262) false = box27031_13_gram109_left := by decide +kernel

private def box27031_13_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram108_left 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram109_right : Option (Grid 12) := box27031_13_gram109_rightRows.map Grid.ofRows
private theorem box27031_13_gram109_right_eq : splitChild? row27031Orientation.signs box27031_13_gram108_left 0 0 4 7 (-163640562402262) true = box27031_13_gram109_right := by decide +kernel

private def box27031_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram109_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_13_gram110_run0 : Option (Grid 12) := box27031_13_gram110_run0Rows.map Grid.ofRows
private theorem box27031_13_gram110_run0_eq : (box27031_13_gram109_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_13_gram110_run0 := by decide +kernel

private theorem box27031_13_gram110_run : box27031_13_gram109_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_13_gram110_run0 :=
  box27031_13_gram110_run0_eq

private def box27031_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram110_run0 0 0 0 10 (-92535605998725) false).map Grid.toRows)
private def box27031_13_gram110_left : Option (Grid 12) := box27031_13_gram110_leftRows.map Grid.ofRows
private theorem box27031_13_gram110_left_eq : splitChild? row27031Orientation.signs box27031_13_gram110_run0 0 0 0 10 (-92535605998725) false = box27031_13_gram110_left := by decide +kernel

private def box27031_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram110_run0 0 0 0 10 (-92535605998725) true).map Grid.toRows)
private def box27031_13_gram110_right : Option (Grid 12) := box27031_13_gram110_rightRows.map Grid.ofRows
private theorem box27031_13_gram110_right_eq : splitChild? row27031Orientation.signs box27031_13_gram110_run0 0 0 0 10 (-92535605998725) true = box27031_13_gram110_right := by decide +kernel

private def box27031_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram110_left.bind (run row27031Orientation.signs 2 0xa430a130))).map Grid.toRows)
private def box27031_13_gram111_run0 : Option (Grid 12) := box27031_13_gram111_run0Rows.map Grid.ofRows
private theorem box27031_13_gram111_run0_eq : (box27031_13_gram110_left.bind (run row27031Orientation.signs 2 0xa430a130)) = box27031_13_gram111_run0 := by decide +kernel

private theorem box27031_13_gram111_run : box27031_13_gram110_left.bind (run row27031Orientation.signs 2 0xa430a130) = box27031_13_gram111_run0 :=
  box27031_13_gram111_run0_eq

private def box27031_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram111_run0 0 0 0 7 (50342003818983) false).map Grid.toRows)
private def box27031_13_gram111_left : Option (Grid 12) := box27031_13_gram111_leftRows.map Grid.ofRows
private theorem box27031_13_gram111_left_eq : splitChild? row27031Orientation.signs box27031_13_gram111_run0 0 0 0 7 (50342003818983) false = box27031_13_gram111_left := by decide +kernel

private def box27031_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram111_run0 0 0 0 7 (50342003818983) true).map Grid.toRows)
private def box27031_13_gram111_right : Option (Grid 12) := box27031_13_gram111_rightRows.map Grid.ofRows
private theorem box27031_13_gram111_right_eq : splitChild? row27031Orientation.signs box27031_13_gram111_run0 0 0 0 7 (50342003818983) true = box27031_13_gram111_right := by decide +kernel

private theorem box27031_13_gram112_run : box27031_13_gram111_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram111_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram111_left

private def box27031_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram111_left 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram112_left : Option (Grid 12) := box27031_13_gram112_leftRows.map Grid.ofRows
private theorem box27031_13_gram112_left_eq : splitChild? row27031Orientation.signs box27031_13_gram111_left 0 0 4 7 (-186300274118918) false = box27031_13_gram112_left := by decide +kernel

private def box27031_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram111_left 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram112_right : Option (Grid 12) := box27031_13_gram112_rightRows.map Grid.ofRows
private theorem box27031_13_gram112_right_eq : splitChild? row27031Orientation.signs box27031_13_gram111_left 0 0 4 7 (-186300274118918) true = box27031_13_gram112_right := by decide +kernel

private def box27031_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram112_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_13_gram113_run0 : Option (Grid 12) := box27031_13_gram113_run0Rows.map Grid.ofRows
private theorem box27031_13_gram113_run0_eq : (box27031_13_gram112_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_13_gram113_run0 := by decide +kernel

private theorem box27031_13_gram113_run : box27031_13_gram112_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_13_gram113_run0 :=
  box27031_13_gram113_run0_eq

def box27031_13_gram113 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_13_gram113_checked : box27031_13_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram112_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram113_run (by decide +kernel)

private def box27031_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram112_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_13_gram114_run0 : Option (Grid 12) := box27031_13_gram114_run0Rows.map Grid.ofRows
private theorem box27031_13_gram114_run0_eq : (box27031_13_gram112_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_13_gram114_run0 := by decide +kernel

private theorem box27031_13_gram114_run : box27031_13_gram112_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_13_gram114_run0 :=
  box27031_13_gram114_run0_eq

def box27031_13_gram114 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_13_gram114_checked : box27031_13_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram112_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram114_run (by decide +kernel)

def box27031_13_gram112 : Tree 12 := .split 0 0x0 4 7 (-186300274118918) box27031_13_gram113 box27031_13_gram114
private theorem box27031_13_gram112_checked : box27031_13_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram111_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram112_run box27031_13_gram112_left_eq box27031_13_gram112_right_eq box27031_13_gram113_checked box27031_13_gram114_checked

private theorem box27031_13_gram115_run : box27031_13_gram111_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram111_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram111_right

private def box27031_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram111_right 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram115_left : Option (Grid 12) := box27031_13_gram115_leftRows.map Grid.ofRows
private theorem box27031_13_gram115_left_eq : splitChild? row27031Orientation.signs box27031_13_gram111_right 0 0 4 7 (-186300274118918) false = box27031_13_gram115_left := by decide +kernel

private def box27031_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram111_right 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram115_right : Option (Grid 12) := box27031_13_gram115_rightRows.map Grid.ofRows
private theorem box27031_13_gram115_right_eq : splitChild? row27031Orientation.signs box27031_13_gram111_right 0 0 4 7 (-186300274118918) true = box27031_13_gram115_right := by decide +kernel

private def box27031_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram115_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_13_gram116_run0 : Option (Grid 12) := box27031_13_gram116_run0Rows.map Grid.ofRows
private theorem box27031_13_gram116_run0_eq : (box27031_13_gram115_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_13_gram116_run0 := by decide +kernel

private theorem box27031_13_gram116_run : box27031_13_gram115_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_13_gram116_run0 :=
  box27031_13_gram116_run0_eq

def box27031_13_gram116 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_13_gram116_checked : box27031_13_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram115_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram116_run (by decide +kernel)

private def box27031_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram115_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_13_gram117_run0 : Option (Grid 12) := box27031_13_gram117_run0Rows.map Grid.ofRows
private theorem box27031_13_gram117_run0_eq : (box27031_13_gram115_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_13_gram117_run0 := by decide +kernel

private theorem box27031_13_gram117_run : box27031_13_gram115_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_13_gram117_run0 :=
  box27031_13_gram117_run0_eq

def box27031_13_gram117 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_13_gram117_checked : box27031_13_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram115_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram117_run (by decide +kernel)

def box27031_13_gram115 : Tree 12 := .split 0 0x0 4 7 (-186300274118918) box27031_13_gram116 box27031_13_gram117
private theorem box27031_13_gram115_checked : box27031_13_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram111_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram115_run box27031_13_gram115_left_eq box27031_13_gram115_right_eq box27031_13_gram116_checked box27031_13_gram117_checked

def box27031_13_gram111 : Tree 12 := .split 2 0xa430a130 0 7 (50342003818983) box27031_13_gram112 box27031_13_gram115
private theorem box27031_13_gram111_checked : box27031_13_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram110_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram111_run box27031_13_gram111_left_eq box27031_13_gram111_right_eq box27031_13_gram112_checked box27031_13_gram115_checked

private def box27031_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram110_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_13_gram118_run0 : Option (Grid 12) := box27031_13_gram118_run0Rows.map Grid.ofRows
private theorem box27031_13_gram118_run0_eq : (box27031_13_gram110_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_13_gram118_run0 := by decide +kernel

private theorem box27031_13_gram118_run : box27031_13_gram110_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_13_gram118_run0 :=
  box27031_13_gram118_run0_eq

private def box27031_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram118_run0 0 0 0 7 (50342003818983) false).map Grid.toRows)
private def box27031_13_gram118_left : Option (Grid 12) := box27031_13_gram118_leftRows.map Grid.ofRows
private theorem box27031_13_gram118_left_eq : splitChild? row27031Orientation.signs box27031_13_gram118_run0 0 0 0 7 (50342003818983) false = box27031_13_gram118_left := by decide +kernel

private def box27031_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram118_run0 0 0 0 7 (50342003818983) true).map Grid.toRows)
private def box27031_13_gram118_right : Option (Grid 12) := box27031_13_gram118_rightRows.map Grid.ofRows
private theorem box27031_13_gram118_right_eq : splitChild? row27031Orientation.signs box27031_13_gram118_run0 0 0 0 7 (50342003818983) true = box27031_13_gram118_right := by decide +kernel

private def box27031_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram118_left.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_13_gram119_run0 : Option (Grid 12) := box27031_13_gram119_run0Rows.map Grid.ofRows
private theorem box27031_13_gram119_run0_eq : (box27031_13_gram118_left.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_13_gram119_run0 := by decide +kernel

private theorem box27031_13_gram119_run : box27031_13_gram118_left.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_13_gram119_run0 :=
  box27031_13_gram119_run0_eq

def box27031_13_gram119 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_13_gram119_checked : box27031_13_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram118_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram119_run (by decide +kernel)

private def box27031_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram118_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470))).map Grid.toRows)
private def box27031_13_gram120_run0 : Option (Grid 12) := box27031_13_gram120_run0Rows.map Grid.ofRows
private theorem box27031_13_gram120_run0_eq : (box27031_13_gram118_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470)) = box27031_13_gram120_run0 := by decide +kernel

private theorem box27031_13_gram120_run : box27031_13_gram118_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470) = box27031_13_gram120_run0 :=
  box27031_13_gram120_run0_eq

def box27031_13_gram120 : Tree 12 := .close 6 0xa47074a9a497a97474a0a470
private theorem box27031_13_gram120_checked : box27031_13_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram118_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram120_run (by decide +kernel)

def box27031_13_gram118 : Tree 12 := .split 1 0xa430 0 7 (50342003818983) box27031_13_gram119 box27031_13_gram120
private theorem box27031_13_gram118_checked : box27031_13_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram110_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram118_run box27031_13_gram118_left_eq box27031_13_gram118_right_eq box27031_13_gram119_checked box27031_13_gram120_checked

def box27031_13_gram110 : Tree 12 := .split 1 0xa497 0 10 (-92535605998725) box27031_13_gram111 box27031_13_gram118
private theorem box27031_13_gram110_checked : box27031_13_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram109_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram110_run box27031_13_gram110_left_eq box27031_13_gram110_right_eq box27031_13_gram111_checked box27031_13_gram118_checked

private theorem box27031_13_gram121_run : box27031_13_gram109_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram109_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram109_right

private def box27031_13_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram109_right 0 0 0 10 (-92535605998725) false).map Grid.toRows)
private def box27031_13_gram121_left : Option (Grid 12) := box27031_13_gram121_leftRows.map Grid.ofRows
private theorem box27031_13_gram121_left_eq : splitChild? row27031Orientation.signs box27031_13_gram109_right 0 0 0 10 (-92535605998725) false = box27031_13_gram121_left := by decide +kernel

private def box27031_13_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram109_right 0 0 0 10 (-92535605998725) true).map Grid.toRows)
private def box27031_13_gram121_right : Option (Grid 12) := box27031_13_gram121_rightRows.map Grid.ofRows
private theorem box27031_13_gram121_right_eq : splitChild? row27031Orientation.signs box27031_13_gram109_right 0 0 0 10 (-92535605998725) true = box27031_13_gram121_right := by decide +kernel

private def box27031_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram121_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_13_gram122_run0 : Option (Grid 12) := box27031_13_gram122_run0Rows.map Grid.ofRows
private theorem box27031_13_gram122_run0_eq : (box27031_13_gram121_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_13_gram122_run0 := by decide +kernel

private theorem box27031_13_gram122_run : box27031_13_gram121_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_13_gram122_run0 :=
  box27031_13_gram122_run0_eq

private def box27031_13_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram122_run0 0 0 0 7 (50342003818983) false).map Grid.toRows)
private def box27031_13_gram122_left : Option (Grid 12) := box27031_13_gram122_leftRows.map Grid.ofRows
private theorem box27031_13_gram122_left_eq : splitChild? row27031Orientation.signs box27031_13_gram122_run0 0 0 0 7 (50342003818983) false = box27031_13_gram122_left := by decide +kernel

private def box27031_13_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram122_run0 0 0 0 7 (50342003818983) true).map Grid.toRows)
private def box27031_13_gram122_right : Option (Grid 12) := box27031_13_gram122_rightRows.map Grid.ofRows
private theorem box27031_13_gram122_right_eq : splitChild? row27031Orientation.signs box27031_13_gram122_run0 0 0 0 7 (50342003818983) true = box27031_13_gram122_right := by decide +kernel

private theorem box27031_13_gram123_run : box27031_13_gram122_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram122_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram122_left

private def box27031_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram122_left 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram123_left : Option (Grid 12) := box27031_13_gram123_leftRows.map Grid.ofRows
private theorem box27031_13_gram123_left_eq : splitChild? row27031Orientation.signs box27031_13_gram122_left 0 0 4 7 (-140980850685607) false = box27031_13_gram123_left := by decide +kernel

private def box27031_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram122_left 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram123_right : Option (Grid 12) := box27031_13_gram123_rightRows.map Grid.ofRows
private theorem box27031_13_gram123_right_eq : splitChild? row27031Orientation.signs box27031_13_gram122_left 0 0 4 7 (-140980850685607) true = box27031_13_gram123_right := by decide +kernel

private def box27031_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram123_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_13_gram124_run0 : Option (Grid 12) := box27031_13_gram124_run0Rows.map Grid.ofRows
private theorem box27031_13_gram124_run0_eq : (box27031_13_gram123_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_13_gram124_run0 := by decide +kernel

private theorem box27031_13_gram124_run : box27031_13_gram123_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_13_gram124_run0 :=
  box27031_13_gram124_run0_eq

def box27031_13_gram124 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_13_gram124_checked : box27031_13_gram124.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram123_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram124_run (by decide +kernel)

private def box27031_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram123_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_13_gram125_run0 : Option (Grid 12) := box27031_13_gram125_run0Rows.map Grid.ofRows
private theorem box27031_13_gram125_run0_eq : (box27031_13_gram123_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_13_gram125_run0 := by decide +kernel

private theorem box27031_13_gram125_run : box27031_13_gram123_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_13_gram125_run0 :=
  box27031_13_gram125_run0_eq

def box27031_13_gram125 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_13_gram125_checked : box27031_13_gram125.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram123_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram125_run (by decide +kernel)

def box27031_13_gram123 : Tree 12 := .split 0 0x0 4 7 (-140980850685607) box27031_13_gram124 box27031_13_gram125
private theorem box27031_13_gram123_checked : box27031_13_gram123.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram122_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram123_run box27031_13_gram123_left_eq box27031_13_gram123_right_eq box27031_13_gram124_checked box27031_13_gram125_checked

private theorem box27031_13_gram126_run : box27031_13_gram122_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram122_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram122_right

private def box27031_13_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram122_right 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram126_left : Option (Grid 12) := box27031_13_gram126_leftRows.map Grid.ofRows
private theorem box27031_13_gram126_left_eq : splitChild? row27031Orientation.signs box27031_13_gram122_right 0 0 4 7 (-140980850685607) false = box27031_13_gram126_left := by decide +kernel

private def box27031_13_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram122_right 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram126_right : Option (Grid 12) := box27031_13_gram126_rightRows.map Grid.ofRows
private theorem box27031_13_gram126_right_eq : splitChild? row27031Orientation.signs box27031_13_gram122_right 0 0 4 7 (-140980850685607) true = box27031_13_gram126_right := by decide +kernel

private def box27031_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram126_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_13_gram127_run0 : Option (Grid 12) := box27031_13_gram127_run0Rows.map Grid.ofRows
private theorem box27031_13_gram127_run0_eq : (box27031_13_gram126_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_13_gram127_run0 := by decide +kernel

private theorem box27031_13_gram127_run : box27031_13_gram126_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_13_gram127_run0 :=
  box27031_13_gram127_run0_eq

def box27031_13_gram127 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_13_gram127_checked : box27031_13_gram127.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram126_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram127_run (by decide +kernel)

private def box27031_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram126_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_13_gram128_run0 : Option (Grid 12) := box27031_13_gram128_run0Rows.map Grid.ofRows
private theorem box27031_13_gram128_run0_eq : (box27031_13_gram126_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_13_gram128_run0 := by decide +kernel

private theorem box27031_13_gram128_run : box27031_13_gram126_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_13_gram128_run0 :=
  box27031_13_gram128_run0_eq

def box27031_13_gram128 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_13_gram128_checked : box27031_13_gram128.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram126_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram128_run (by decide +kernel)

def box27031_13_gram126 : Tree 12 := .split 0 0x0 4 7 (-140980850685607) box27031_13_gram127 box27031_13_gram128
private theorem box27031_13_gram126_checked : box27031_13_gram126.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram122_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram126_run box27031_13_gram126_left_eq box27031_13_gram126_right_eq box27031_13_gram127_checked box27031_13_gram128_checked

def box27031_13_gram122 : Tree 12 := .split 1 0xa430 0 7 (50342003818983) box27031_13_gram123 box27031_13_gram126
private theorem box27031_13_gram122_checked : box27031_13_gram122.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram121_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram122_run box27031_13_gram122_left_eq box27031_13_gram122_right_eq box27031_13_gram123_checked box27031_13_gram126_checked

private def box27031_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram121_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_13_gram129_run0 : Option (Grid 12) := box27031_13_gram129_run0Rows.map Grid.ofRows
private theorem box27031_13_gram129_run0_eq : (box27031_13_gram121_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_13_gram129_run0 := by decide +kernel

private theorem box27031_13_gram129_run : box27031_13_gram121_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_13_gram129_run0 :=
  box27031_13_gram129_run0_eq

private def box27031_13_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram129_run0 0 0 0 7 (50342003818983) false).map Grid.toRows)
private def box27031_13_gram129_left : Option (Grid 12) := box27031_13_gram129_leftRows.map Grid.ofRows
private theorem box27031_13_gram129_left_eq : splitChild? row27031Orientation.signs box27031_13_gram129_run0 0 0 0 7 (50342003818983) false = box27031_13_gram129_left := by decide +kernel

private def box27031_13_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram129_run0 0 0 0 7 (50342003818983) true).map Grid.toRows)
private def box27031_13_gram129_right : Option (Grid 12) := box27031_13_gram129_rightRows.map Grid.ofRows
private theorem box27031_13_gram129_right_eq : splitChild? row27031Orientation.signs box27031_13_gram129_run0 0 0 0 7 (50342003818983) true = box27031_13_gram129_right := by decide +kernel

private def box27031_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram129_left.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_13_gram130_run0 : Option (Grid 12) := box27031_13_gram130_run0Rows.map Grid.ofRows
private theorem box27031_13_gram130_run0_eq : (box27031_13_gram129_left.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_13_gram130_run0 := by decide +kernel

private theorem box27031_13_gram130_run : box27031_13_gram129_left.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_13_gram130_run0 :=
  box27031_13_gram130_run0_eq

def box27031_13_gram130 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_13_gram130_checked : box27031_13_gram130.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram129_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram130_run (by decide +kernel)

private def box27031_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram129_right.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_13_gram131_run0 : Option (Grid 12) := box27031_13_gram131_run0Rows.map Grid.ofRows
private theorem box27031_13_gram131_run0_eq : (box27031_13_gram129_right.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_13_gram131_run0 := by decide +kernel

private theorem box27031_13_gram131_run : box27031_13_gram129_right.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_13_gram131_run0 :=
  box27031_13_gram131_run0_eq

def box27031_13_gram131 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_13_gram131_checked : box27031_13_gram131.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram129_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram131_run (by decide +kernel)

def box27031_13_gram129 : Tree 12 := .split 1 0xa430 0 7 (50342003818983) box27031_13_gram130 box27031_13_gram131
private theorem box27031_13_gram129_checked : box27031_13_gram129.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram121_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram129_run box27031_13_gram129_left_eq box27031_13_gram129_right_eq box27031_13_gram130_checked box27031_13_gram131_checked

def box27031_13_gram121 : Tree 12 := .split 0 0x0 0 10 (-92535605998725) box27031_13_gram122 box27031_13_gram129
private theorem box27031_13_gram121_checked : box27031_13_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram109_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram121_run box27031_13_gram121_left_eq box27031_13_gram121_right_eq box27031_13_gram122_checked box27031_13_gram129_checked

def box27031_13_gram109 : Tree 12 := .split 0 0x0 4 7 (-163640562402262) box27031_13_gram110 box27031_13_gram121
private theorem box27031_13_gram109_checked : box27031_13_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram108_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram109_run box27031_13_gram109_left_eq box27031_13_gram109_right_eq box27031_13_gram110_checked box27031_13_gram121_checked

private theorem box27031_13_gram132_run : box27031_13_gram108_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram108_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram108_right

private def box27031_13_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram108_right 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram132_left : Option (Grid 12) := box27031_13_gram132_leftRows.map Grid.ofRows
private theorem box27031_13_gram132_left_eq : splitChild? row27031Orientation.signs box27031_13_gram108_right 0 0 4 7 (-163640562402262) false = box27031_13_gram132_left := by decide +kernel

private def box27031_13_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram108_right 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram132_right : Option (Grid 12) := box27031_13_gram132_rightRows.map Grid.ofRows
private theorem box27031_13_gram132_right_eq : splitChild? row27031Orientation.signs box27031_13_gram108_right 0 0 4 7 (-163640562402262) true = box27031_13_gram132_right := by decide +kernel

private def box27031_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram132_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_13_gram133_run0 : Option (Grid 12) := box27031_13_gram133_run0Rows.map Grid.ofRows
private theorem box27031_13_gram133_run0_eq : (box27031_13_gram132_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_13_gram133_run0 := by decide +kernel

private theorem box27031_13_gram133_run : box27031_13_gram132_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_13_gram133_run0 :=
  box27031_13_gram133_run0_eq

private def box27031_13_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram133_run0 0 0 0 10 (-92535605998725) false).map Grid.toRows)
private def box27031_13_gram133_left : Option (Grid 12) := box27031_13_gram133_leftRows.map Grid.ofRows
private theorem box27031_13_gram133_left_eq : splitChild? row27031Orientation.signs box27031_13_gram133_run0 0 0 0 10 (-92535605998725) false = box27031_13_gram133_left := by decide +kernel

private def box27031_13_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram133_run0 0 0 0 10 (-92535605998725) true).map Grid.toRows)
private def box27031_13_gram133_right : Option (Grid 12) := box27031_13_gram133_rightRows.map Grid.ofRows
private theorem box27031_13_gram133_right_eq : splitChild? row27031Orientation.signs box27031_13_gram133_run0 0 0 0 10 (-92535605998725) true = box27031_13_gram133_right := by decide +kernel

private def box27031_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram133_left.bind (run row27031Orientation.signs 2 0xa340a130))).map Grid.toRows)
private def box27031_13_gram134_run0 : Option (Grid 12) := box27031_13_gram134_run0Rows.map Grid.ofRows
private theorem box27031_13_gram134_run0_eq : (box27031_13_gram133_left.bind (run row27031Orientation.signs 2 0xa340a130)) = box27031_13_gram134_run0 := by decide +kernel

private theorem box27031_13_gram134_run : box27031_13_gram133_left.bind (run row27031Orientation.signs 2 0xa340a130) = box27031_13_gram134_run0 :=
  box27031_13_gram134_run0_eq

private def box27031_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram134_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box27031_13_gram134_left : Option (Grid 12) := box27031_13_gram134_leftRows.map Grid.ofRows
private theorem box27031_13_gram134_left_eq : splitChild? row27031Orientation.signs box27031_13_gram134_run0 0 0 0 7 (95661427252294) false = box27031_13_gram134_left := by decide +kernel

private def box27031_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram134_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box27031_13_gram134_right : Option (Grid 12) := box27031_13_gram134_rightRows.map Grid.ofRows
private theorem box27031_13_gram134_right_eq : splitChild? row27031Orientation.signs box27031_13_gram134_run0 0 0 0 7 (95661427252294) true = box27031_13_gram134_right := by decide +kernel

private def box27031_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram134_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram135_run0 : Option (Grid 12) := box27031_13_gram135_run0Rows.map Grid.ofRows
private theorem box27031_13_gram135_run0_eq : (box27031_13_gram134_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram135_run0 := by decide +kernel

private theorem box27031_13_gram135_run : box27031_13_gram134_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram135_run0 :=
  box27031_13_gram135_run0_eq

private def box27031_13_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram135_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram135_left : Option (Grid 12) := box27031_13_gram135_leftRows.map Grid.ofRows
private theorem box27031_13_gram135_left_eq : splitChild? row27031Orientation.signs box27031_13_gram135_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram135_left := by decide +kernel

private def box27031_13_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram135_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram135_right : Option (Grid 12) := box27031_13_gram135_rightRows.map Grid.ofRows
private theorem box27031_13_gram135_right_eq : splitChild? row27031Orientation.signs box27031_13_gram135_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram135_right := by decide +kernel

private def box27031_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram135_left.bind (run row27031Orientation.signs 20 0x90749072903192a0a940a43090a7a97193419041a3707340a1979174a97173417140a49771949174))).map Grid.toRows)
private def box27031_13_gram136_run0 : Option (Grid 12) := box27031_13_gram136_run0Rows.map Grid.ofRows
private theorem box27031_13_gram136_run0_eq : (box27031_13_gram135_left.bind (run row27031Orientation.signs 20 0x90749072903192a0a940a43090a7a97193419041a3707340a1979174a97173417140a49771949174)) = box27031_13_gram136_run0 := by decide +kernel

private theorem box27031_13_gram136_run : box27031_13_gram135_left.bind (run row27031Orientation.signs 20 0x90749072903192a0a940a43090a7a97193419041a3707340a1979174a97173417140a49771949174) = box27031_13_gram136_run0 :=
  box27031_13_gram136_run0_eq

def box27031_13_gram136 : Tree 12 := .close 20 0x90749072903192a0a940a43090a7a97193419041a3707340a1979174a97173417140a49771949174
private theorem box27031_13_gram136_checked : box27031_13_gram136.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram135_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram136_run (by decide +kernel)

private def box27031_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram135_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140))).map Grid.toRows)
private def box27031_13_gram137_run0 : Option (Grid 12) := box27031_13_gram137_run0Rows.map Grid.ofRows
private theorem box27031_13_gram137_run0_eq : (box27031_13_gram135_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140)) = box27031_13_gram137_run0 := by decide +kernel

private theorem box27031_13_gram137_run : box27031_13_gram135_right.bind (run row27031Orientation.signs 4 0xa470a074a4717140) = box27031_13_gram137_run0 :=
  box27031_13_gram137_run0_eq

def box27031_13_gram137 : Tree 12 := .close 4 0xa470a074a4717140
private theorem box27031_13_gram137_checked : box27031_13_gram137.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram135_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram137_run (by decide +kernel)

def box27031_13_gram135 : Tree 12 := .split 1 0xa270 4 7 (-186300274118918) box27031_13_gram136 box27031_13_gram137
private theorem box27031_13_gram135_checked : box27031_13_gram135.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram134_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram135_run box27031_13_gram135_left_eq box27031_13_gram135_right_eq box27031_13_gram136_checked box27031_13_gram137_checked

private def box27031_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram134_right.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_13_gram138_run0 : Option (Grid 12) := box27031_13_gram138_run0Rows.map Grid.ofRows
private theorem box27031_13_gram138_run0_eq : (box27031_13_gram134_right.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_13_gram138_run0 := by decide +kernel

private theorem box27031_13_gram138_run : box27031_13_gram134_right.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_13_gram138_run0 :=
  box27031_13_gram138_run0_eq

private def box27031_13_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram138_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram138_left : Option (Grid 12) := box27031_13_gram138_leftRows.map Grid.ofRows
private theorem box27031_13_gram138_left_eq : splitChild? row27031Orientation.signs box27031_13_gram138_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram138_left := by decide +kernel

private def box27031_13_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram138_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram138_right : Option (Grid 12) := box27031_13_gram138_rightRows.map Grid.ofRows
private theorem box27031_13_gram138_right_eq : splitChild? row27031Orientation.signs box27031_13_gram138_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram138_right := by decide +kernel

private def box27031_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram138_left.bind (run row27031Orientation.signs 21 0x70949043907292319310907292a1a97193419031a130213091749071934132a0a340a497719491747140))).map Grid.toRows)
private def box27031_13_gram139_run0 : Option (Grid 12) := box27031_13_gram139_run0Rows.map Grid.ofRows
private theorem box27031_13_gram139_run0_eq : (box27031_13_gram138_left.bind (run row27031Orientation.signs 21 0x70949043907292319310907292a1a97193419031a130213091749071934132a0a340a497719491747140)) = box27031_13_gram139_run0 := by decide +kernel

private theorem box27031_13_gram139_run : box27031_13_gram138_left.bind (run row27031Orientation.signs 21 0x70949043907292319310907292a1a97193419031a130213091749071934132a0a340a497719491747140) = box27031_13_gram139_run0 :=
  box27031_13_gram139_run0_eq

def box27031_13_gram139 : Tree 12 := .close 21 0x70949043907292319310907292a1a97193419031a130213091749071934132a0a340a497719491747140
private theorem box27031_13_gram139_checked : box27031_13_gram139.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram138_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram139_run (by decide +kernel)

private def box27031_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram138_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140))).map Grid.toRows)
private def box27031_13_gram140_run0 : Option (Grid 12) := box27031_13_gram140_run0Rows.map Grid.ofRows
private theorem box27031_13_gram140_run0_eq : (box27031_13_gram138_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140)) = box27031_13_gram140_run0 := by decide +kernel

private theorem box27031_13_gram140_run : box27031_13_gram138_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140) = box27031_13_gram140_run0 :=
  box27031_13_gram140_run0_eq

def box27031_13_gram140 : Tree 12 := .close 8 0x70949074907292a1a971907191747140
private theorem box27031_13_gram140_checked : box27031_13_gram140.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram138_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram140_run (by decide +kernel)

def box27031_13_gram138 : Tree 12 := .split 3 0x213032a0a270 4 7 (-186300274118918) box27031_13_gram139 box27031_13_gram140
private theorem box27031_13_gram138_checked : box27031_13_gram138.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram134_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram138_run box27031_13_gram138_left_eq box27031_13_gram138_right_eq box27031_13_gram139_checked box27031_13_gram140_checked

def box27031_13_gram134 : Tree 12 := .split 2 0xa340a130 0 7 (95661427252294) box27031_13_gram135 box27031_13_gram138
private theorem box27031_13_gram134_checked : box27031_13_gram134.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram133_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram134_run box27031_13_gram134_left_eq box27031_13_gram134_right_eq box27031_13_gram135_checked box27031_13_gram138_checked

private def box27031_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram133_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_13_gram141_run0 : Option (Grid 12) := box27031_13_gram141_run0Rows.map Grid.ofRows
private theorem box27031_13_gram141_run0_eq : (box27031_13_gram133_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_13_gram141_run0 := by decide +kernel

private theorem box27031_13_gram141_run : box27031_13_gram133_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_13_gram141_run0 :=
  box27031_13_gram141_run0_eq

private def box27031_13_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram141_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box27031_13_gram141_left : Option (Grid 12) := box27031_13_gram141_leftRows.map Grid.ofRows
private theorem box27031_13_gram141_left_eq : splitChild? row27031Orientation.signs box27031_13_gram141_run0 0 0 0 7 (95661427252294) false = box27031_13_gram141_left := by decide +kernel

private def box27031_13_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram141_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box27031_13_gram141_right : Option (Grid 12) := box27031_13_gram141_rightRows.map Grid.ofRows
private theorem box27031_13_gram141_right_eq : splitChild? row27031Orientation.signs box27031_13_gram141_run0 0 0 0 7 (95661427252294) true = box27031_13_gram141_right := by decide +kernel

private def box27031_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram141_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_13_gram142_run0 : Option (Grid 12) := box27031_13_gram142_run0Rows.map Grid.ofRows
private theorem box27031_13_gram142_run0_eq : (box27031_13_gram141_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_13_gram142_run0 := by decide +kernel

private theorem box27031_13_gram142_run : box27031_13_gram141_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_13_gram142_run0 :=
  box27031_13_gram142_run0_eq

private def box27031_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram142_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram142_left : Option (Grid 12) := box27031_13_gram142_leftRows.map Grid.ofRows
private theorem box27031_13_gram142_left_eq : splitChild? row27031Orientation.signs box27031_13_gram142_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram142_left := by decide +kernel

private def box27031_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram142_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram142_right : Option (Grid 12) := box27031_13_gram142_rightRows.map Grid.ofRows
private theorem box27031_13_gram142_right_eq : splitChild? row27031Orientation.signs box27031_13_gram142_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram142_right := by decide +kernel

private def box27031_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram142_left.bind (run row27031Orientation.signs 6 0xa974a94090a7a497a974a470))).map Grid.toRows)
private def box27031_13_gram143_run0 : Option (Grid 12) := box27031_13_gram143_run0Rows.map Grid.ofRows
private theorem box27031_13_gram143_run0_eq : (box27031_13_gram142_left.bind (run row27031Orientation.signs 6 0xa974a94090a7a497a974a470)) = box27031_13_gram143_run0 := by decide +kernel

private theorem box27031_13_gram143_run : box27031_13_gram142_left.bind (run row27031Orientation.signs 6 0xa974a94090a7a497a974a470) = box27031_13_gram143_run0 :=
  box27031_13_gram143_run0_eq

def box27031_13_gram143 : Tree 12 := .close 6 0xa974a94090a7a497a974a470
private theorem box27031_13_gram143_checked : box27031_13_gram143.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram142_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram143_run (by decide +kernel)

private def box27031_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram142_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_13_gram144_run0 : Option (Grid 12) := box27031_13_gram144_run0Rows.map Grid.ofRows
private theorem box27031_13_gram144_run0_eq : (box27031_13_gram142_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_13_gram144_run0 := by decide +kernel

private theorem box27031_13_gram144_run : box27031_13_gram142_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_13_gram144_run0 :=
  box27031_13_gram144_run0_eq

def box27031_13_gram144 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_13_gram144_checked : box27031_13_gram144.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram142_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram144_run (by decide +kernel)

def box27031_13_gram142 : Tree 12 := .split 1 0x90a7 4 7 (-186300274118918) box27031_13_gram143 box27031_13_gram144
private theorem box27031_13_gram142_checked : box27031_13_gram142.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram141_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram142_run box27031_13_gram142_left_eq box27031_13_gram142_right_eq box27031_13_gram143_checked box27031_13_gram144_checked

private def box27031_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram141_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_13_gram145_run0 : Option (Grid 12) := box27031_13_gram145_run0Rows.map Grid.ofRows
private theorem box27031_13_gram145_run0_eq : (box27031_13_gram141_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_13_gram145_run0 := by decide +kernel

private theorem box27031_13_gram145_run : box27031_13_gram141_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_13_gram145_run0 :=
  box27031_13_gram145_run0_eq

private def box27031_13_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram145_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram145_left : Option (Grid 12) := box27031_13_gram145_leftRows.map Grid.ofRows
private theorem box27031_13_gram145_left_eq : splitChild? row27031Orientation.signs box27031_13_gram145_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram145_left := by decide +kernel

private def box27031_13_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram145_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram145_right : Option (Grid 12) := box27031_13_gram145_rightRows.map Grid.ofRows
private theorem box27031_13_gram145_right_eq : splitChild? row27031Orientation.signs box27031_13_gram145_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram145_right := by decide +kernel

private def box27031_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram145_left.bind (run row27031Orientation.signs 22 0x70949043907293a092a0a940907292a1a97193419031a130213091749071934132a0a340a497719491747140))).map Grid.toRows)
private def box27031_13_gram146_run0 : Option (Grid 12) := box27031_13_gram146_run0Rows.map Grid.ofRows
private theorem box27031_13_gram146_run0_eq : (box27031_13_gram145_left.bind (run row27031Orientation.signs 22 0x70949043907293a092a0a940907292a1a97193419031a130213091749071934132a0a340a497719491747140)) = box27031_13_gram146_run0 := by decide +kernel

private theorem box27031_13_gram146_run : box27031_13_gram145_left.bind (run row27031Orientation.signs 22 0x70949043907293a092a0a940907292a1a97193419031a130213091749071934132a0a340a497719491747140) = box27031_13_gram146_run0 :=
  box27031_13_gram146_run0_eq

def box27031_13_gram146 : Tree 12 := .close 22 0x70949043907293a092a0a940907292a1a97193419031a130213091749071934132a0a340a497719491747140
private theorem box27031_13_gram146_checked : box27031_13_gram146.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram145_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram146_run (by decide +kernel)

private def box27031_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram145_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_13_gram147_run0 : Option (Grid 12) := box27031_13_gram147_run0Rows.map Grid.ofRows
private theorem box27031_13_gram147_run0_eq : (box27031_13_gram145_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_13_gram147_run0 := by decide +kernel

private theorem box27031_13_gram147_run : box27031_13_gram145_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_13_gram147_run0 :=
  box27031_13_gram147_run0_eq

def box27031_13_gram147 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_13_gram147_checked : box27031_13_gram147.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram145_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram147_run (by decide +kernel)

def box27031_13_gram145 : Tree 12 := .split 2 0x90a7a270 4 7 (-186300274118918) box27031_13_gram146 box27031_13_gram147
private theorem box27031_13_gram145_checked : box27031_13_gram145.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram141_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram145_run box27031_13_gram145_left_eq box27031_13_gram145_right_eq box27031_13_gram146_checked box27031_13_gram147_checked

def box27031_13_gram141 : Tree 12 := .split 1 0xa430 0 7 (95661427252294) box27031_13_gram142 box27031_13_gram145
private theorem box27031_13_gram141_checked : box27031_13_gram141.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram133_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram141_run box27031_13_gram141_left_eq box27031_13_gram141_right_eq box27031_13_gram142_checked box27031_13_gram145_checked

def box27031_13_gram133 : Tree 12 := .split 2 0xa4977194 0 10 (-92535605998725) box27031_13_gram134 box27031_13_gram141
private theorem box27031_13_gram133_checked : box27031_13_gram133.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram132_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram133_run box27031_13_gram133_left_eq box27031_13_gram133_right_eq box27031_13_gram134_checked box27031_13_gram141_checked

private theorem box27031_13_gram148_run : box27031_13_gram132_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram132_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram132_right

private def box27031_13_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram132_right 0 0 0 10 (-92535605998725) false).map Grid.toRows)
private def box27031_13_gram148_left : Option (Grid 12) := box27031_13_gram148_leftRows.map Grid.ofRows
private theorem box27031_13_gram148_left_eq : splitChild? row27031Orientation.signs box27031_13_gram132_right 0 0 0 10 (-92535605998725) false = box27031_13_gram148_left := by decide +kernel

private def box27031_13_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram132_right 0 0 0 10 (-92535605998725) true).map Grid.toRows)
private def box27031_13_gram148_right : Option (Grid 12) := box27031_13_gram148_rightRows.map Grid.ofRows
private theorem box27031_13_gram148_right_eq : splitChild? row27031Orientation.signs box27031_13_gram132_right 0 0 0 10 (-92535605998725) true = box27031_13_gram148_right := by decide +kernel

private def box27031_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram148_left.bind (run row27031Orientation.signs 2 0xa130a310))).map Grid.toRows)
private def box27031_13_gram149_run0 : Option (Grid 12) := box27031_13_gram149_run0Rows.map Grid.ofRows
private theorem box27031_13_gram149_run0_eq : (box27031_13_gram148_left.bind (run row27031Orientation.signs 2 0xa130a310)) = box27031_13_gram149_run0 := by decide +kernel

private theorem box27031_13_gram149_run : box27031_13_gram148_left.bind (run row27031Orientation.signs 2 0xa130a310) = box27031_13_gram149_run0 :=
  box27031_13_gram149_run0_eq

private def box27031_13_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram149_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box27031_13_gram149_left : Option (Grid 12) := box27031_13_gram149_leftRows.map Grid.ofRows
private theorem box27031_13_gram149_left_eq : splitChild? row27031Orientation.signs box27031_13_gram149_run0 0 0 0 7 (95661427252294) false = box27031_13_gram149_left := by decide +kernel

private def box27031_13_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram149_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box27031_13_gram149_right : Option (Grid 12) := box27031_13_gram149_rightRows.map Grid.ofRows
private theorem box27031_13_gram149_right_eq : splitChild? row27031Orientation.signs box27031_13_gram149_run0 0 0 0 7 (95661427252294) true = box27031_13_gram149_right := by decide +kernel

private def box27031_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram149_left.bind (run row27031Orientation.signs 1 0x73a0))).map Grid.toRows)
private def box27031_13_gram150_run0 : Option (Grid 12) := box27031_13_gram150_run0Rows.map Grid.ofRows
private theorem box27031_13_gram150_run0_eq : (box27031_13_gram149_left.bind (run row27031Orientation.signs 1 0x73a0)) = box27031_13_gram150_run0 := by decide +kernel

private theorem box27031_13_gram150_run : box27031_13_gram149_left.bind (run row27031Orientation.signs 1 0x73a0) = box27031_13_gram150_run0 :=
  box27031_13_gram150_run0_eq

private def box27031_13_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram150_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram150_left : Option (Grid 12) := box27031_13_gram150_leftRows.map Grid.ofRows
private theorem box27031_13_gram150_left_eq : splitChild? row27031Orientation.signs box27031_13_gram150_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram150_left := by decide +kernel

private def box27031_13_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram150_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram150_right : Option (Grid 12) := box27031_13_gram150_rightRows.map Grid.ofRows
private theorem box27031_13_gram150_right_eq : splitChild? row27031Orientation.signs box27031_13_gram150_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram150_right := by decide +kernel

private def box27031_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram150_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_13_gram151_run0 : Option (Grid 12) := box27031_13_gram151_run0Rows.map Grid.ofRows
private theorem box27031_13_gram151_run0_eq : (box27031_13_gram150_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_13_gram151_run0 := by decide +kernel

private theorem box27031_13_gram151_run : box27031_13_gram150_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_13_gram151_run0 :=
  box27031_13_gram151_run0_eq

def box27031_13_gram151 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_13_gram151_checked : box27031_13_gram151.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram150_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram151_run (by decide +kernel)

private def box27031_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram150_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140))).map Grid.toRows)
private def box27031_13_gram152_run0 : Option (Grid 12) := box27031_13_gram152_run0Rows.map Grid.ofRows
private theorem box27031_13_gram152_run0_eq : (box27031_13_gram150_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140)) = box27031_13_gram152_run0 := by decide +kernel

private theorem box27031_13_gram152_run : box27031_13_gram150_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140) = box27031_13_gram152_run0 :=
  box27031_13_gram152_run0_eq

def box27031_13_gram152 : Tree 12 := .close 6 0xa074a4717140713073417140
private theorem box27031_13_gram152_checked : box27031_13_gram152.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram150_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram152_run (by decide +kernel)

def box27031_13_gram150 : Tree 12 := .split 1 0x73a0 4 7 (-140980850685607) box27031_13_gram151 box27031_13_gram152
private theorem box27031_13_gram150_checked : box27031_13_gram150.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram149_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram150_run box27031_13_gram150_left_eq box27031_13_gram150_right_eq box27031_13_gram151_checked box27031_13_gram152_checked

private def box27031_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram149_right.bind (run row27031Orientation.signs 8 0x42317130213073a032a0a27042707320))).map Grid.toRows)
private def box27031_13_gram153_run0 : Option (Grid 12) := box27031_13_gram153_run0Rows.map Grid.ofRows
private theorem box27031_13_gram153_run0_eq : (box27031_13_gram149_right.bind (run row27031Orientation.signs 8 0x42317130213073a032a0a27042707320)) = box27031_13_gram153_run0 := by decide +kernel

private theorem box27031_13_gram153_run : box27031_13_gram149_right.bind (run row27031Orientation.signs 8 0x42317130213073a032a0a27042707320) = box27031_13_gram153_run0 :=
  box27031_13_gram153_run0_eq

private def box27031_13_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram153_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram153_left : Option (Grid 12) := box27031_13_gram153_leftRows.map Grid.ofRows
private theorem box27031_13_gram153_left_eq : splitChild? row27031Orientation.signs box27031_13_gram153_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram153_left := by decide +kernel

private def box27031_13_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram153_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram153_right : Option (Grid 12) := box27031_13_gram153_rightRows.map Grid.ofRows
private theorem box27031_13_gram153_right_eq : splitChild? row27031Orientation.signs box27031_13_gram153_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram153_right := by decide +kernel

private def box27031_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram153_left.bind (run row27031Orientation.signs 8 0x9074907292a1a9719071917471407194))).map Grid.toRows)
private def box27031_13_gram154_run0 : Option (Grid 12) := box27031_13_gram154_run0Rows.map Grid.ofRows
private theorem box27031_13_gram154_run0_eq : (box27031_13_gram153_left.bind (run row27031Orientation.signs 8 0x9074907292a1a9719071917471407194)) = box27031_13_gram154_run0 := by decide +kernel

private theorem box27031_13_gram154_run : box27031_13_gram153_left.bind (run row27031Orientation.signs 8 0x9074907292a1a9719071917471407194) = box27031_13_gram154_run0 :=
  box27031_13_gram154_run0_eq

def box27031_13_gram154 : Tree 12 := .close 8 0x9074907292a1a9719071917471407194
private theorem box27031_13_gram154_checked : box27031_13_gram154.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram153_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram154_run (by decide +kernel)

private def box27031_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram153_right.bind (run row27031Orientation.signs 18 0x947292a1a97174a042a0a470a270a940a140a41090a7a97491742174a074a47142707140))).map Grid.toRows)
private def box27031_13_gram155_run0 : Option (Grid 12) := box27031_13_gram155_run0Rows.map Grid.ofRows
private theorem box27031_13_gram155_run0_eq : (box27031_13_gram153_right.bind (run row27031Orientation.signs 18 0x947292a1a97174a042a0a470a270a940a140a41090a7a97491742174a074a47142707140)) = box27031_13_gram155_run0 := by decide +kernel

private theorem box27031_13_gram155_run : box27031_13_gram153_right.bind (run row27031Orientation.signs 18 0x947292a1a97174a042a0a470a270a940a140a41090a7a97491742174a074a47142707140) = box27031_13_gram155_run0 :=
  box27031_13_gram155_run0_eq

def box27031_13_gram155 : Tree 12 := .close 18 0x947292a1a97174a042a0a470a270a940a140a41090a7a97491742174a074a47142707140
private theorem box27031_13_gram155_checked : box27031_13_gram155.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram153_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram155_run (by decide +kernel)

def box27031_13_gram153 : Tree 12 := .split 8 0x42317130213073a032a0a27042707320 4 7 (-140980850685607) box27031_13_gram154 box27031_13_gram155
private theorem box27031_13_gram153_checked : box27031_13_gram153.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram149_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram153_run box27031_13_gram153_left_eq box27031_13_gram153_right_eq box27031_13_gram154_checked box27031_13_gram155_checked

def box27031_13_gram149 : Tree 12 := .split 2 0xa130a310 0 7 (95661427252294) box27031_13_gram150 box27031_13_gram153
private theorem box27031_13_gram149_checked : box27031_13_gram149.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram148_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram149_run box27031_13_gram149_left_eq box27031_13_gram149_right_eq box27031_13_gram150_checked box27031_13_gram153_checked

private def box27031_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram148_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_13_gram156_run0 : Option (Grid 12) := box27031_13_gram156_run0Rows.map Grid.ofRows
private theorem box27031_13_gram156_run0_eq : (box27031_13_gram148_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_13_gram156_run0 := by decide +kernel

private theorem box27031_13_gram156_run : box27031_13_gram148_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_13_gram156_run0 :=
  box27031_13_gram156_run0_eq

private def box27031_13_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram156_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box27031_13_gram156_left : Option (Grid 12) := box27031_13_gram156_leftRows.map Grid.ofRows
private theorem box27031_13_gram156_left_eq : splitChild? row27031Orientation.signs box27031_13_gram156_run0 0 0 0 7 (95661427252294) false = box27031_13_gram156_left := by decide +kernel

private def box27031_13_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram156_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box27031_13_gram156_right : Option (Grid 12) := box27031_13_gram156_rightRows.map Grid.ofRows
private theorem box27031_13_gram156_right_eq : splitChild? row27031Orientation.signs box27031_13_gram156_run0 0 0 0 7 (95661427252294) true = box27031_13_gram156_right := by decide +kernel

private def box27031_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram156_left.bind (run row27031Orientation.signs 9 0xa97474a0a94074a990a7a497a97474a0a470))).map Grid.toRows)
private def box27031_13_gram157_run0 : Option (Grid 12) := box27031_13_gram157_run0Rows.map Grid.ofRows
private theorem box27031_13_gram157_run0_eq : (box27031_13_gram156_left.bind (run row27031Orientation.signs 9 0xa97474a0a94074a990a7a497a97474a0a470)) = box27031_13_gram157_run0 := by decide +kernel

private theorem box27031_13_gram157_run : box27031_13_gram156_left.bind (run row27031Orientation.signs 9 0xa97474a0a94074a990a7a497a97474a0a470) = box27031_13_gram157_run0 :=
  box27031_13_gram157_run0_eq

def box27031_13_gram157 : Tree 12 := .close 9 0xa97474a0a94074a990a7a497a97474a0a470
private theorem box27031_13_gram157_checked : box27031_13_gram157.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram156_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram157_run (by decide +kernel)

private def box27031_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram156_right.bind (run row27031Orientation.signs 15 0xa0949074907292a1a97171402140917442a071a0a140714071a4a470a270))).map Grid.toRows)
private def box27031_13_gram158_run0 : Option (Grid 12) := box27031_13_gram158_run0Rows.map Grid.ofRows
private theorem box27031_13_gram158_run0_eq : (box27031_13_gram156_right.bind (run row27031Orientation.signs 15 0xa0949074907292a1a97171402140917442a071a0a140714071a4a470a270)) = box27031_13_gram158_run0 := by decide +kernel

private theorem box27031_13_gram158_run : box27031_13_gram156_right.bind (run row27031Orientation.signs 15 0xa0949074907292a1a97171402140917442a071a0a140714071a4a470a270) = box27031_13_gram158_run0 :=
  box27031_13_gram158_run0_eq

def box27031_13_gram158 : Tree 12 := .close 15 0xa0949074907292a1a97171402140917442a071a0a140714071a4a470a270
private theorem box27031_13_gram158_checked : box27031_13_gram158.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram156_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram158_run (by decide +kernel)

def box27031_13_gram156 : Tree 12 := .split 1 0xa430 0 7 (95661427252294) box27031_13_gram157 box27031_13_gram158
private theorem box27031_13_gram156_checked : box27031_13_gram156.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram148_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram156_run box27031_13_gram156_left_eq box27031_13_gram156_right_eq box27031_13_gram157_checked box27031_13_gram158_checked

def box27031_13_gram148 : Tree 12 := .split 0 0x0 0 10 (-92535605998725) box27031_13_gram149 box27031_13_gram156
private theorem box27031_13_gram148_checked : box27031_13_gram148.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram132_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram148_run box27031_13_gram148_left_eq box27031_13_gram148_right_eq box27031_13_gram149_checked box27031_13_gram156_checked

def box27031_13_gram132 : Tree 12 := .split 0 0x0 4 7 (-163640562402262) box27031_13_gram133 box27031_13_gram148
private theorem box27031_13_gram132_checked : box27031_13_gram132.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram108_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram132_run box27031_13_gram132_left_eq box27031_13_gram132_right_eq box27031_13_gram133_checked box27031_13_gram148_checked

def box27031_13_gram108 : Tree 12 := .split 0 0x0 0 7 (73001715535639) box27031_13_gram109 box27031_13_gram132
private theorem box27031_13_gram108_checked : box27031_13_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram107_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram108_run box27031_13_gram108_left_eq box27031_13_gram108_right_eq box27031_13_gram109_checked box27031_13_gram132_checked

private def box27031_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram107_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_13_gram159_run0 : Option (Grid 12) := box27031_13_gram159_run0Rows.map Grid.ofRows
private theorem box27031_13_gram159_run0_eq : (box27031_13_gram107_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_13_gram159_run0 := by decide +kernel

private theorem box27031_13_gram159_run : box27031_13_gram107_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_13_gram159_run0 :=
  box27031_13_gram159_run0_eq

private def box27031_13_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram159_run0 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box27031_13_gram159_left : Option (Grid 12) := box27031_13_gram159_leftRows.map Grid.ofRows
private theorem box27031_13_gram159_left_eq : splitChild? row27031Orientation.signs box27031_13_gram159_run0 0 0 0 7 (73001715535639) false = box27031_13_gram159_left := by decide +kernel

private def box27031_13_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram159_run0 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box27031_13_gram159_right : Option (Grid 12) := box27031_13_gram159_rightRows.map Grid.ofRows
private theorem box27031_13_gram159_right_eq : splitChild? row27031Orientation.signs box27031_13_gram159_run0 0 0 0 7 (73001715535639) true = box27031_13_gram159_right := by decide +kernel

private def box27031_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram159_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_13_gram160_run0 : Option (Grid 12) := box27031_13_gram160_run0Rows.map Grid.ofRows
private theorem box27031_13_gram160_run0_eq : (box27031_13_gram159_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_13_gram160_run0 := by decide +kernel

private theorem box27031_13_gram160_run : box27031_13_gram159_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_13_gram160_run0 :=
  box27031_13_gram160_run0_eq

private def box27031_13_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram160_run0 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram160_left : Option (Grid 12) := box27031_13_gram160_leftRows.map Grid.ofRows
private theorem box27031_13_gram160_left_eq : splitChild? row27031Orientation.signs box27031_13_gram160_run0 0 0 4 7 (-163640562402262) false = box27031_13_gram160_left := by decide +kernel

private def box27031_13_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram160_run0 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram160_right : Option (Grid 12) := box27031_13_gram160_rightRows.map Grid.ofRows
private theorem box27031_13_gram160_right_eq : splitChild? row27031Orientation.signs box27031_13_gram160_run0 0 0 4 7 (-163640562402262) true = box27031_13_gram160_right := by decide +kernel

private def box27031_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram160_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470))).map Grid.toRows)
private def box27031_13_gram161_run0 : Option (Grid 12) := box27031_13_gram161_run0Rows.map Grid.ofRows
private theorem box27031_13_gram161_run0_eq : (box27031_13_gram160_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470)) = box27031_13_gram161_run0 := by decide +kernel

private theorem box27031_13_gram161_run : box27031_13_gram160_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470) = box27031_13_gram161_run0 :=
  box27031_13_gram161_run0_eq

def box27031_13_gram161 : Tree 12 := .close 4 0xa497a940a497a470
private theorem box27031_13_gram161_checked : box27031_13_gram161.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram160_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram161_run (by decide +kernel)

private def box27031_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram160_right.bind (run row27031Orientation.signs 15 0xa97474a0a470a94074a990a7a49770a4a97474a0a47074a9a49774a0a470))).map Grid.toRows)
private def box27031_13_gram162_run0 : Option (Grid 12) := box27031_13_gram162_run0Rows.map Grid.ofRows
private theorem box27031_13_gram162_run0_eq : (box27031_13_gram160_right.bind (run row27031Orientation.signs 15 0xa97474a0a470a94074a990a7a49770a4a97474a0a47074a9a49774a0a470)) = box27031_13_gram162_run0 := by decide +kernel

private theorem box27031_13_gram162_run : box27031_13_gram160_right.bind (run row27031Orientation.signs 15 0xa97474a0a470a94074a990a7a49770a4a97474a0a47074a9a49774a0a470) = box27031_13_gram162_run0 :=
  box27031_13_gram162_run0_eq

def box27031_13_gram162 : Tree 12 := .close 15 0xa97474a0a470a94074a990a7a49770a4a97474a0a47074a9a49774a0a470
private theorem box27031_13_gram162_checked : box27031_13_gram162.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram160_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram162_run (by decide +kernel)

def box27031_13_gram160 : Tree 12 := .split 1 0x90a7 4 7 (-163640562402262) box27031_13_gram161 box27031_13_gram162
private theorem box27031_13_gram160_checked : box27031_13_gram160.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram159_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram160_run box27031_13_gram160_left_eq box27031_13_gram160_right_eq box27031_13_gram161_checked box27031_13_gram162_checked

private theorem box27031_13_gram163_run : box27031_13_gram159_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram159_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram159_right

private def box27031_13_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram159_right 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram163_left : Option (Grid 12) := box27031_13_gram163_leftRows.map Grid.ofRows
private theorem box27031_13_gram163_left_eq : splitChild? row27031Orientation.signs box27031_13_gram159_right 0 0 4 7 (-163640562402262) false = box27031_13_gram163_left := by decide +kernel

private def box27031_13_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram159_right 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram163_right : Option (Grid 12) := box27031_13_gram163_rightRows.map Grid.ofRows
private theorem box27031_13_gram163_right_eq : splitChild? row27031Orientation.signs box27031_13_gram159_right 0 0 4 7 (-163640562402262) true = box27031_13_gram163_right := by decide +kernel

private def box27031_13_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram163_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_13_gram164_run0 : Option (Grid 12) := box27031_13_gram164_run0Rows.map Grid.ofRows
private theorem box27031_13_gram164_run0_eq : (box27031_13_gram163_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_13_gram164_run0 := by decide +kernel

private theorem box27031_13_gram164_run : box27031_13_gram163_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_13_gram164_run0 :=
  box27031_13_gram164_run0_eq

private def box27031_13_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram164_run0 0 0 0 10 (-45965854063985) false).map Grid.toRows)
private def box27031_13_gram164_left : Option (Grid 12) := box27031_13_gram164_leftRows.map Grid.ofRows
private theorem box27031_13_gram164_left_eq : splitChild? row27031Orientation.signs box27031_13_gram164_run0 0 0 0 10 (-45965854063985) false = box27031_13_gram164_left := by decide +kernel

private def box27031_13_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram164_run0 0 0 0 10 (-45965854063985) true).map Grid.toRows)
private def box27031_13_gram164_right : Option (Grid 12) := box27031_13_gram164_rightRows.map Grid.ofRows
private theorem box27031_13_gram164_right_eq : splitChild? row27031Orientation.signs box27031_13_gram164_run0 0 0 0 10 (-45965854063985) true = box27031_13_gram164_right := by decide +kernel

private def box27031_13_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram164_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_13_gram165_run0 : Option (Grid 12) := box27031_13_gram165_run0Rows.map Grid.ofRows
private theorem box27031_13_gram165_run0_eq : (box27031_13_gram164_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_13_gram165_run0 := by decide +kernel

private theorem box27031_13_gram165_run : box27031_13_gram164_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_13_gram165_run0 :=
  box27031_13_gram165_run0_eq

private def box27031_13_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram165_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box27031_13_gram165_left : Option (Grid 12) := box27031_13_gram165_leftRows.map Grid.ofRows
private theorem box27031_13_gram165_left_eq : splitChild? row27031Orientation.signs box27031_13_gram165_run0 0 0 0 7 (95661427252294) false = box27031_13_gram165_left := by decide +kernel

private def box27031_13_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram165_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box27031_13_gram165_right : Option (Grid 12) := box27031_13_gram165_rightRows.map Grid.ofRows
private theorem box27031_13_gram165_right_eq : splitChild? row27031Orientation.signs box27031_13_gram165_run0 0 0 0 7 (95661427252294) true = box27031_13_gram165_right := by decide +kernel

private def box27031_13_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram165_left.bind (run row27031Orientation.signs 3 0x90a7a470a270))).map Grid.toRows)
private def box27031_13_gram166_run0 : Option (Grid 12) := box27031_13_gram166_run0Rows.map Grid.ofRows
private theorem box27031_13_gram166_run0_eq : (box27031_13_gram165_left.bind (run row27031Orientation.signs 3 0x90a7a470a270)) = box27031_13_gram166_run0 := by decide +kernel

private theorem box27031_13_gram166_run : box27031_13_gram165_left.bind (run row27031Orientation.signs 3 0x90a7a470a270) = box27031_13_gram166_run0 :=
  box27031_13_gram166_run0_eq

private def box27031_13_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram166_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram166_left : Option (Grid 12) := box27031_13_gram166_leftRows.map Grid.ofRows
private theorem box27031_13_gram166_left_eq : splitChild? row27031Orientation.signs box27031_13_gram166_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram166_left := by decide +kernel

private def box27031_13_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram166_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram166_right : Option (Grid 12) := box27031_13_gram166_rightRows.map Grid.ofRows
private theorem box27031_13_gram166_right_eq : splitChild? row27031Orientation.signs box27031_13_gram166_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram166_right := by decide +kernel

private def box27031_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram166_left.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a497))).map Grid.toRows)
private def box27031_13_gram167_run0 : Option (Grid 12) := box27031_13_gram167_run0Rows.map Grid.ofRows
private theorem box27031_13_gram167_run0_eq : (box27031_13_gram166_left.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a497)) = box27031_13_gram167_run0 := by decide +kernel

private theorem box27031_13_gram167_run : box27031_13_gram166_left.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a497) = box27031_13_gram167_run0 :=
  box27031_13_gram167_run0_eq

def box27031_13_gram167 : Tree 12 := .close 6 0x209792a490a4a97442a0a497
private theorem box27031_13_gram167_checked : box27031_13_gram167.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram166_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram167_run (by decide +kernel)

private def box27031_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram166_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_13_gram168_run0 : Option (Grid 12) := box27031_13_gram168_run0Rows.map Grid.ofRows
private theorem box27031_13_gram168_run0_eq : (box27031_13_gram166_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_13_gram168_run0 := by decide +kernel

private theorem box27031_13_gram168_run : box27031_13_gram166_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_13_gram168_run0 :=
  box27031_13_gram168_run0_eq

def box27031_13_gram168 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_13_gram168_checked : box27031_13_gram168.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram166_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram168_run (by decide +kernel)

def box27031_13_gram166 : Tree 12 := .split 3 0x90a7a470a270 4 7 (-186300274118918) box27031_13_gram167 box27031_13_gram168
private theorem box27031_13_gram166_checked : box27031_13_gram166.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram165_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram166_run box27031_13_gram166_left_eq box27031_13_gram166_right_eq box27031_13_gram167_checked box27031_13_gram168_checked

private def box27031_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram165_right.bind (run row27031Orientation.signs 2 0xa2707320))).map Grid.toRows)
private def box27031_13_gram169_run0 : Option (Grid 12) := box27031_13_gram169_run0Rows.map Grid.ofRows
private theorem box27031_13_gram169_run0_eq : (box27031_13_gram165_right.bind (run row27031Orientation.signs 2 0xa2707320)) = box27031_13_gram169_run0 := by decide +kernel

private theorem box27031_13_gram169_run : box27031_13_gram165_right.bind (run row27031Orientation.signs 2 0xa2707320) = box27031_13_gram169_run0 :=
  box27031_13_gram169_run0_eq

private def box27031_13_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram169_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram169_left : Option (Grid 12) := box27031_13_gram169_leftRows.map Grid.ofRows
private theorem box27031_13_gram169_left_eq : splitChild? row27031Orientation.signs box27031_13_gram169_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram169_left := by decide +kernel

private def box27031_13_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram169_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram169_right : Option (Grid 12) := box27031_13_gram169_rightRows.map Grid.ofRows
private theorem box27031_13_gram169_right_eq : splitChild? row27031Orientation.signs box27031_13_gram169_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram169_right := by decide +kernel

private def box27031_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram169_left.bind (run row27031Orientation.signs 18 0x7094904393729072934192a090a4a974917432a0a34090a7a4977194a974a47073407140))).map Grid.toRows)
private def box27031_13_gram170_run0 : Option (Grid 12) := box27031_13_gram170_run0Rows.map Grid.ofRows
private theorem box27031_13_gram170_run0_eq : (box27031_13_gram169_left.bind (run row27031Orientation.signs 18 0x7094904393729072934192a090a4a974917432a0a34090a7a4977194a974a47073407140)) = box27031_13_gram170_run0 := by decide +kernel

private theorem box27031_13_gram170_run : box27031_13_gram169_left.bind (run row27031Orientation.signs 18 0x7094904393729072934192a090a4a974917432a0a34090a7a4977194a974a47073407140) = box27031_13_gram170_run0 :=
  box27031_13_gram170_run0_eq

def box27031_13_gram170 : Tree 12 := .close 18 0x7094904393729072934192a090a4a974917432a0a34090a7a4977194a974a47073407140
private theorem box27031_13_gram170_checked : box27031_13_gram170.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram169_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram170_run (by decide +kernel)

private def box27031_13_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram169_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470))).map Grid.toRows)
private def box27031_13_gram171_run0 : Option (Grid 12) := box27031_13_gram171_run0Rows.map Grid.ofRows
private theorem box27031_13_gram171_run0_eq : (box27031_13_gram169_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470)) = box27031_13_gram171_run0 := by decide +kernel

private theorem box27031_13_gram171_run : box27031_13_gram169_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470) = box27031_13_gram171_run0 :=
  box27031_13_gram171_run0_eq

def box27031_13_gram171 : Tree 12 := .close 5 0x429792a4a97442a0a470
private theorem box27031_13_gram171_checked : box27031_13_gram171.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram169_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram171_run (by decide +kernel)

def box27031_13_gram169 : Tree 12 := .split 2 0xa2707320 4 7 (-186300274118918) box27031_13_gram170 box27031_13_gram171
private theorem box27031_13_gram169_checked : box27031_13_gram169.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram165_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram169_run box27031_13_gram169_left_eq box27031_13_gram169_right_eq box27031_13_gram170_checked box27031_13_gram171_checked

def box27031_13_gram165 : Tree 12 := .split 1 0xa430 0 7 (95661427252294) box27031_13_gram166 box27031_13_gram169
private theorem box27031_13_gram165_checked : box27031_13_gram165.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram164_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram165_run box27031_13_gram165_left_eq box27031_13_gram165_right_eq box27031_13_gram166_checked box27031_13_gram169_checked

private def box27031_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram164_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_13_gram172_run0 : Option (Grid 12) := box27031_13_gram172_run0Rows.map Grid.ofRows
private theorem box27031_13_gram172_run0_eq : (box27031_13_gram164_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_13_gram172_run0 := by decide +kernel

private theorem box27031_13_gram172_run : box27031_13_gram164_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_13_gram172_run0 :=
  box27031_13_gram172_run0_eq

private def box27031_13_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram172_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box27031_13_gram172_left : Option (Grid 12) := box27031_13_gram172_leftRows.map Grid.ofRows
private theorem box27031_13_gram172_left_eq : splitChild? row27031Orientation.signs box27031_13_gram172_run0 0 0 0 7 (95661427252294) false = box27031_13_gram172_left := by decide +kernel

private def box27031_13_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram172_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box27031_13_gram172_right : Option (Grid 12) := box27031_13_gram172_rightRows.map Grid.ofRows
private theorem box27031_13_gram172_right_eq : splitChild? row27031Orientation.signs box27031_13_gram172_run0 0 0 0 7 (95661427252294) true = box27031_13_gram172_right := by decide +kernel

private def box27031_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram172_left.bind (run row27031Orientation.signs 3 0x90a7a470a270))).map Grid.toRows)
private def box27031_13_gram173_run0 : Option (Grid 12) := box27031_13_gram173_run0Rows.map Grid.ofRows
private theorem box27031_13_gram173_run0_eq : (box27031_13_gram172_left.bind (run row27031Orientation.signs 3 0x90a7a470a270)) = box27031_13_gram173_run0 := by decide +kernel

private theorem box27031_13_gram173_run : box27031_13_gram172_left.bind (run row27031Orientation.signs 3 0x90a7a470a270) = box27031_13_gram173_run0 :=
  box27031_13_gram173_run0_eq

private def box27031_13_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram173_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram173_left : Option (Grid 12) := box27031_13_gram173_leftRows.map Grid.ofRows
private theorem box27031_13_gram173_left_eq : splitChild? row27031Orientation.signs box27031_13_gram173_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram173_left := by decide +kernel

private def box27031_13_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram173_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram173_right : Option (Grid 12) := box27031_13_gram173_rightRows.map Grid.ofRows
private theorem box27031_13_gram173_right_eq : splitChild? row27031Orientation.signs box27031_13_gram173_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram173_right := by decide +kernel

private def box27031_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram173_left.bind (run row27031Orientation.signs 6 0x429792a4a97442a0a4974270))).map Grid.toRows)
private def box27031_13_gram174_run0 : Option (Grid 12) := box27031_13_gram174_run0Rows.map Grid.ofRows
private theorem box27031_13_gram174_run0_eq : (box27031_13_gram173_left.bind (run row27031Orientation.signs 6 0x429792a4a97442a0a4974270)) = box27031_13_gram174_run0 := by decide +kernel

private theorem box27031_13_gram174_run : box27031_13_gram173_left.bind (run row27031Orientation.signs 6 0x429792a4a97442a0a4974270) = box27031_13_gram174_run0 :=
  box27031_13_gram174_run0_eq

def box27031_13_gram174 : Tree 12 := .close 6 0x429792a4a97442a0a4974270
private theorem box27031_13_gram174_checked : box27031_13_gram174.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram173_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram174_run (by decide +kernel)

private def box27031_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram173_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_13_gram175_run0 : Option (Grid 12) := box27031_13_gram175_run0Rows.map Grid.ofRows
private theorem box27031_13_gram175_run0_eq : (box27031_13_gram173_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_13_gram175_run0 := by decide +kernel

private theorem box27031_13_gram175_run : box27031_13_gram173_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_13_gram175_run0 :=
  box27031_13_gram175_run0_eq

def box27031_13_gram175 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_13_gram175_checked : box27031_13_gram175.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram173_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram175_run (by decide +kernel)

def box27031_13_gram173 : Tree 12 := .split 3 0x90a7a470a270 4 7 (-186300274118918) box27031_13_gram174 box27031_13_gram175
private theorem box27031_13_gram173_checked : box27031_13_gram173.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram172_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram173_run box27031_13_gram173_left_eq box27031_13_gram173_right_eq box27031_13_gram174_checked box27031_13_gram175_checked

private def box27031_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram172_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_13_gram176_run0 : Option (Grid 12) := box27031_13_gram176_run0Rows.map Grid.ofRows
private theorem box27031_13_gram176_run0_eq : (box27031_13_gram172_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_13_gram176_run0 := by decide +kernel

private theorem box27031_13_gram176_run : box27031_13_gram172_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_13_gram176_run0 :=
  box27031_13_gram176_run0_eq

private def box27031_13_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram176_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram176_left : Option (Grid 12) := box27031_13_gram176_leftRows.map Grid.ofRows
private theorem box27031_13_gram176_left_eq : splitChild? row27031Orientation.signs box27031_13_gram176_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram176_left := by decide +kernel

private def box27031_13_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram176_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram176_right : Option (Grid 12) := box27031_13_gram176_rightRows.map Grid.ofRows
private theorem box27031_13_gram176_right_eq : splitChild? row27031Orientation.signs box27031_13_gram176_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram176_right := by decide +kernel

private def box27031_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram176_left.bind (run row27031Orientation.signs 18 0x90439072934193a092a0a940914090a4a97491749072a34092a7a4977194a974a4707140))).map Grid.toRows)
private def box27031_13_gram177_run0 : Option (Grid 12) := box27031_13_gram177_run0Rows.map Grid.ofRows
private theorem box27031_13_gram177_run0_eq : (box27031_13_gram176_left.bind (run row27031Orientation.signs 18 0x90439072934193a092a0a940914090a4a97491749072a34092a7a4977194a974a4707140)) = box27031_13_gram177_run0 := by decide +kernel

private theorem box27031_13_gram177_run : box27031_13_gram176_left.bind (run row27031Orientation.signs 18 0x90439072934193a092a0a940914090a4a97491749072a34092a7a4977194a974a4707140) = box27031_13_gram177_run0 :=
  box27031_13_gram177_run0_eq

def box27031_13_gram177 : Tree 12 := .close 18 0x90439072934193a092a0a940914090a4a97491749072a34092a7a4977194a974a4707140
private theorem box27031_13_gram177_checked : box27031_13_gram177.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram176_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram177_run (by decide +kernel)

private def box27031_13_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram176_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_13_gram178_run0 : Option (Grid 12) := box27031_13_gram178_run0Rows.map Grid.ofRows
private theorem box27031_13_gram178_run0_eq : (box27031_13_gram176_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_13_gram178_run0 := by decide +kernel

private theorem box27031_13_gram178_run : box27031_13_gram176_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_13_gram178_run0 :=
  box27031_13_gram178_run0_eq

def box27031_13_gram178 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_13_gram178_checked : box27031_13_gram178.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram176_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram178_run (by decide +kernel)

def box27031_13_gram176 : Tree 12 := .split 2 0x90a7a270 4 7 (-186300274118918) box27031_13_gram177 box27031_13_gram178
private theorem box27031_13_gram176_checked : box27031_13_gram176.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram172_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram176_run box27031_13_gram176_left_eq box27031_13_gram176_right_eq box27031_13_gram177_checked box27031_13_gram178_checked

def box27031_13_gram172 : Tree 12 := .split 1 0xa430 0 7 (95661427252294) box27031_13_gram173 box27031_13_gram176
private theorem box27031_13_gram172_checked : box27031_13_gram172.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram164_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram172_run box27031_13_gram172_left_eq box27031_13_gram172_right_eq box27031_13_gram173_checked box27031_13_gram176_checked

def box27031_13_gram164 : Tree 12 := .split 1 0xa497 0 10 (-45965854063985) box27031_13_gram165 box27031_13_gram172
private theorem box27031_13_gram164_checked : box27031_13_gram164.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram163_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram164_run box27031_13_gram164_left_eq box27031_13_gram164_right_eq box27031_13_gram165_checked box27031_13_gram172_checked

private theorem box27031_13_gram179_run : box27031_13_gram163_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram163_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram163_right

private def box27031_13_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram163_right 0 0 0 10 (-45965854063985) false).map Grid.toRows)
private def box27031_13_gram179_left : Option (Grid 12) := box27031_13_gram179_leftRows.map Grid.ofRows
private theorem box27031_13_gram179_left_eq : splitChild? row27031Orientation.signs box27031_13_gram163_right 0 0 0 10 (-45965854063985) false = box27031_13_gram179_left := by decide +kernel

private def box27031_13_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram163_right 0 0 0 10 (-45965854063985) true).map Grid.toRows)
private def box27031_13_gram179_right : Option (Grid 12) := box27031_13_gram179_rightRows.map Grid.ofRows
private theorem box27031_13_gram179_right_eq : splitChild? row27031Orientation.signs box27031_13_gram163_right 0 0 0 10 (-45965854063985) true = box27031_13_gram179_right := by decide +kernel

private def box27031_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram179_left.bind (run row27031Orientation.signs 10 0x917471407180804387a084a080a3a340a140a470))).map Grid.toRows)
private def box27031_13_gram180_run0 : Option (Grid 12) := box27031_13_gram180_run0Rows.map Grid.ofRows
private theorem box27031_13_gram180_run0_eq : (box27031_13_gram179_left.bind (run row27031Orientation.signs 10 0x917471407180804387a084a080a3a340a140a470)) = box27031_13_gram180_run0 := by decide +kernel

private theorem box27031_13_gram180_run : box27031_13_gram179_left.bind (run row27031Orientation.signs 10 0x917471407180804387a084a080a3a340a140a470) = box27031_13_gram180_run0 :=
  box27031_13_gram180_run0_eq

private def box27031_13_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram180_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box27031_13_gram180_left : Option (Grid 12) := box27031_13_gram180_leftRows.map Grid.ofRows
private theorem box27031_13_gram180_left_eq : splitChild? row27031Orientation.signs box27031_13_gram180_run0 0 0 0 7 (95661427252294) false = box27031_13_gram180_left := by decide +kernel

private def box27031_13_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram180_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box27031_13_gram180_right : Option (Grid 12) := box27031_13_gram180_rightRows.map Grid.ofRows
private theorem box27031_13_gram180_right_eq : splitChild? row27031Orientation.signs box27031_13_gram180_run0 0 0 0 7 (95661427252294) true = box27031_13_gram180_right := by decide +kernel

private def box27031_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram180_left.bind (run row27031Orientation.signs 8 0x429792a1a97174a042a021a0a470a270))).map Grid.toRows)
private def box27031_13_gram181_run0 : Option (Grid 12) := box27031_13_gram181_run0Rows.map Grid.ofRows
private theorem box27031_13_gram181_run0_eq : (box27031_13_gram180_left.bind (run row27031Orientation.signs 8 0x429792a1a97174a042a021a0a470a270)) = box27031_13_gram181_run0 := by decide +kernel

private theorem box27031_13_gram181_run : box27031_13_gram180_left.bind (run row27031Orientation.signs 8 0x429792a1a97174a042a021a0a470a270) = box27031_13_gram181_run0 :=
  box27031_13_gram181_run0_eq

def box27031_13_gram181 : Tree 12 := .close 8 0x429792a1a97174a042a021a0a470a270
private theorem box27031_13_gram181_checked : box27031_13_gram181.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram180_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram181_run (by decide +kernel)

private def box27031_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram180_right.bind (run row27031Orientation.signs 6 0x429792a1a97142a021a0a270))).map Grid.toRows)
private def box27031_13_gram182_run0 : Option (Grid 12) := box27031_13_gram182_run0Rows.map Grid.ofRows
private theorem box27031_13_gram182_run0_eq : (box27031_13_gram180_right.bind (run row27031Orientation.signs 6 0x429792a1a97142a021a0a270)) = box27031_13_gram182_run0 := by decide +kernel

private theorem box27031_13_gram182_run : box27031_13_gram180_right.bind (run row27031Orientation.signs 6 0x429792a1a97142a021a0a270) = box27031_13_gram182_run0 :=
  box27031_13_gram182_run0_eq

def box27031_13_gram182 : Tree 12 := .close 6 0x429792a1a97142a021a0a270
private theorem box27031_13_gram182_checked : box27031_13_gram182.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram180_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram182_run (by decide +kernel)

def box27031_13_gram180 : Tree 12 := .split 10 0x917471407180804387a084a080a3a340a140a470 0 7 (95661427252294) box27031_13_gram181 box27031_13_gram182
private theorem box27031_13_gram180_checked : box27031_13_gram180.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram179_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram180_run box27031_13_gram180_left_eq box27031_13_gram180_right_eq box27031_13_gram181_checked box27031_13_gram182_checked

private def box27031_13_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram179_right.bind (run row27031Orientation.signs 17 0x804384a09041917471407180804387a084a0804384a0804384a080a3a340a140a470))).map Grid.toRows)
private def box27031_13_gram183_run0 : Option (Grid 12) := box27031_13_gram183_run0Rows.map Grid.ofRows
private theorem box27031_13_gram183_run0_eq : (box27031_13_gram179_right.bind (run row27031Orientation.signs 17 0x804384a09041917471407180804387a084a0804384a0804384a080a3a340a140a470)) = box27031_13_gram183_run0 := by decide +kernel

private theorem box27031_13_gram183_run : box27031_13_gram179_right.bind (run row27031Orientation.signs 17 0x804384a09041917471407180804387a084a0804384a0804384a080a3a340a140a470) = box27031_13_gram183_run0 :=
  box27031_13_gram183_run0_eq

private def box27031_13_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram183_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box27031_13_gram183_left : Option (Grid 12) := box27031_13_gram183_leftRows.map Grid.ofRows
private theorem box27031_13_gram183_left_eq : splitChild? row27031Orientation.signs box27031_13_gram183_run0 0 0 0 7 (95661427252294) false = box27031_13_gram183_left := by decide +kernel

private def box27031_13_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram183_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box27031_13_gram183_right : Option (Grid 12) := box27031_13_gram183_rightRows.map Grid.ofRows
private theorem box27031_13_gram183_right_eq : splitChild? row27031Orientation.signs box27031_13_gram183_run0 0 0 0 7 (95661427252294) true = box27031_13_gram183_right := by decide +kernel

private def box27031_13_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram183_left.bind (run row27031Orientation.signs 24 0x90749072928190819871907198a087a0a94071407420429791748043907292a1a97184a082a042a021a0a470a2707140))).map Grid.toRows)
private def box27031_13_gram184_run0 : Option (Grid 12) := box27031_13_gram184_run0Rows.map Grid.ofRows
private theorem box27031_13_gram184_run0_eq : (box27031_13_gram183_left.bind (run row27031Orientation.signs 24 0x90749072928190819871907198a087a0a94071407420429791748043907292a1a97184a082a042a021a0a470a2707140)) = box27031_13_gram184_run0 := by decide +kernel

private theorem box27031_13_gram184_run : box27031_13_gram183_left.bind (run row27031Orientation.signs 24 0x90749072928190819871907198a087a0a94071407420429791748043907292a1a97184a082a042a021a0a470a2707140) = box27031_13_gram184_run0 :=
  box27031_13_gram184_run0_eq

def box27031_13_gram184 : Tree 12 := .close 24 0x90749072928190819871907198a087a0a94071407420429791748043907292a1a97184a082a042a021a0a470a2707140
private theorem box27031_13_gram184_checked : box27031_13_gram184.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram183_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram184_run (by decide +kernel)

private def box27031_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram183_right.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a2707140))).map Grid.toRows)
private def box27031_13_gram185_run0 : Option (Grid 12) := box27031_13_gram185_run0Rows.map Grid.ofRows
private theorem box27031_13_gram185_run0_eq : (box27031_13_gram183_right.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a2707140)) = box27031_13_gram185_run0 := by decide +kernel

private theorem box27031_13_gram185_run : box27031_13_gram183_right.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a2707140) = box27031_13_gram185_run0 :=
  box27031_13_gram185_run0_eq

def box27031_13_gram185 : Tree 12 := .close 8 0x7420429792a1a97142a021a0a2707140
private theorem box27031_13_gram185_checked : box27031_13_gram185.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram183_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram185_run (by decide +kernel)

def box27031_13_gram183 : Tree 12 := .split 17 0x804384a09041917471407180804387a084a0804384a0804384a080a3a340a140a470 0 7 (95661427252294) box27031_13_gram184 box27031_13_gram185
private theorem box27031_13_gram183_checked : box27031_13_gram183.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram179_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram183_run box27031_13_gram183_left_eq box27031_13_gram183_right_eq box27031_13_gram184_checked box27031_13_gram185_checked

def box27031_13_gram179 : Tree 12 := .split 0 0x0 0 10 (-45965854063985) box27031_13_gram180 box27031_13_gram183
private theorem box27031_13_gram179_checked : box27031_13_gram179.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram163_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram179_run box27031_13_gram179_left_eq box27031_13_gram179_right_eq box27031_13_gram180_checked box27031_13_gram183_checked

def box27031_13_gram163 : Tree 12 := .split 0 0x0 4 7 (-163640562402262) box27031_13_gram164 box27031_13_gram179
private theorem box27031_13_gram163_checked : box27031_13_gram163.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram159_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram163_run box27031_13_gram163_left_eq box27031_13_gram163_right_eq box27031_13_gram164_checked box27031_13_gram179_checked

def box27031_13_gram159 : Tree 12 := .split 1 0xa430 0 7 (73001715535639) box27031_13_gram160 box27031_13_gram163
private theorem box27031_13_gram159_checked : box27031_13_gram159.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram107_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram159_run box27031_13_gram159_left_eq box27031_13_gram159_right_eq box27031_13_gram160_checked box27031_13_gram163_checked

def box27031_13_gram107 : Tree 12 := .split 2 0xa4977194 0 10 (-69250730031355) box27031_13_gram108 box27031_13_gram159
private theorem box27031_13_gram107_checked : box27031_13_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram106_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram107_run box27031_13_gram107_left_eq box27031_13_gram107_right_eq box27031_13_gram108_checked box27031_13_gram159_checked

private def box27031_13_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram106_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_13_gram186_run0 : Option (Grid 12) := box27031_13_gram186_run0Rows.map Grid.ofRows
private theorem box27031_13_gram186_run0_eq : (box27031_13_gram106_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_13_gram186_run0 := by decide +kernel

private theorem box27031_13_gram186_run : box27031_13_gram106_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_13_gram186_run0 :=
  box27031_13_gram186_run0_eq

private def box27031_13_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram186_run0 0 0 0 10 (-69250730031355) false).map Grid.toRows)
private def box27031_13_gram186_left : Option (Grid 12) := box27031_13_gram186_leftRows.map Grid.ofRows
private theorem box27031_13_gram186_left_eq : splitChild? row27031Orientation.signs box27031_13_gram186_run0 0 0 0 10 (-69250730031355) false = box27031_13_gram186_left := by decide +kernel

private def box27031_13_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram186_run0 0 0 0 10 (-69250730031355) true).map Grid.toRows)
private def box27031_13_gram186_right : Option (Grid 12) := box27031_13_gram186_rightRows.map Grid.ofRows
private theorem box27031_13_gram186_right_eq : splitChild? row27031Orientation.signs box27031_13_gram186_run0 0 0 0 10 (-69250730031355) true = box27031_13_gram186_right := by decide +kernel

private def box27031_13_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram186_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_13_gram187_run0 : Option (Grid 12) := box27031_13_gram187_run0Rows.map Grid.ofRows
private theorem box27031_13_gram187_run0_eq : (box27031_13_gram186_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_13_gram187_run0 := by decide +kernel

private theorem box27031_13_gram187_run : box27031_13_gram186_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_13_gram187_run0 :=
  box27031_13_gram187_run0_eq

private def box27031_13_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram187_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27031_13_gram187_left : Option (Grid 12) := box27031_13_gram187_leftRows.map Grid.ofRows
private theorem box27031_13_gram187_left_eq : splitChild? row27031Orientation.signs box27031_13_gram187_run0 0 0 4 7 (-73001715535640) false = box27031_13_gram187_left := by decide +kernel

private def box27031_13_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram187_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27031_13_gram187_right : Option (Grid 12) := box27031_13_gram187_rightRows.map Grid.ofRows
private theorem box27031_13_gram187_right_eq : splitChild? row27031Orientation.signs box27031_13_gram187_run0 0 0 4 7 (-73001715535640) true = box27031_13_gram187_right := by decide +kernel

private theorem box27031_13_gram188_run : box27031_13_gram187_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram187_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram187_left

private def box27031_13_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram187_left 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box27031_13_gram188_left : Option (Grid 12) := box27031_13_gram188_leftRows.map Grid.ofRows
private theorem box27031_13_gram188_left_eq : splitChild? row27031Orientation.signs box27031_13_gram187_left 0 0 0 7 (73001715535639) false = box27031_13_gram188_left := by decide +kernel

private def box27031_13_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram187_left 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box27031_13_gram188_right : Option (Grid 12) := box27031_13_gram188_rightRows.map Grid.ofRows
private theorem box27031_13_gram188_right_eq : splitChild? row27031Orientation.signs box27031_13_gram187_left 0 0 0 7 (73001715535639) true = box27031_13_gram188_right := by decide +kernel

private def box27031_13_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram188_left.bind (run row27031Orientation.signs 9 0xa074a470a471714071307341734071407120))).map Grid.toRows)
private def box27031_13_gram189_run0 : Option (Grid 12) := box27031_13_gram189_run0Rows.map Grid.ofRows
private theorem box27031_13_gram189_run0_eq : (box27031_13_gram188_left.bind (run row27031Orientation.signs 9 0xa074a470a471714071307341734071407120)) = box27031_13_gram189_run0 := by decide +kernel

private theorem box27031_13_gram189_run : box27031_13_gram188_left.bind (run row27031Orientation.signs 9 0xa074a470a471714071307341734071407120) = box27031_13_gram189_run0 :=
  box27031_13_gram189_run0_eq

def box27031_13_gram189 : Tree 12 := .close 9 0xa074a470a471714071307341734071407120
private theorem box27031_13_gram189_checked : box27031_13_gram189.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram188_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram189_run (by decide +kernel)

private theorem box27031_13_gram190_run : box27031_13_gram188_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram188_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram188_right

private def box27031_13_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram188_right 0 0 0 10 (-92535605998725) false).map Grid.toRows)
private def box27031_13_gram190_left : Option (Grid 12) := box27031_13_gram190_leftRows.map Grid.ofRows
private theorem box27031_13_gram190_left_eq : splitChild? row27031Orientation.signs box27031_13_gram188_right 0 0 0 10 (-92535605998725) false = box27031_13_gram190_left := by decide +kernel

private def box27031_13_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram188_right 0 0 0 10 (-92535605998725) true).map Grid.toRows)
private def box27031_13_gram190_right : Option (Grid 12) := box27031_13_gram190_rightRows.map Grid.ofRows
private theorem box27031_13_gram190_right_eq : splitChild? row27031Orientation.signs box27031_13_gram188_right 0 0 0 10 (-92535605998725) true = box27031_13_gram190_right := by decide +kernel

private def box27031_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram190_left.bind (run row27031Orientation.signs 4 0x74a0a470a430a410))).map Grid.toRows)
private def box27031_13_gram191_run0 : Option (Grid 12) := box27031_13_gram191_run0Rows.map Grid.ofRows
private theorem box27031_13_gram191_run0_eq : (box27031_13_gram190_left.bind (run row27031Orientation.signs 4 0x74a0a470a430a410)) = box27031_13_gram191_run0 := by decide +kernel

private theorem box27031_13_gram191_run : box27031_13_gram190_left.bind (run row27031Orientation.signs 4 0x74a0a470a430a410) = box27031_13_gram191_run0 :=
  box27031_13_gram191_run0_eq

def box27031_13_gram191 : Tree 12 := .close 4 0x74a0a470a430a410
private theorem box27031_13_gram191_checked : box27031_13_gram191.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram190_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram191_run (by decide +kernel)

private def box27031_13_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram190_right.bind (run row27031Orientation.signs 2 0xa430a410))).map Grid.toRows)
private def box27031_13_gram192_run0 : Option (Grid 12) := box27031_13_gram192_run0Rows.map Grid.ofRows
private theorem box27031_13_gram192_run0_eq : (box27031_13_gram190_right.bind (run row27031Orientation.signs 2 0xa430a410)) = box27031_13_gram192_run0 := by decide +kernel

private theorem box27031_13_gram192_run : box27031_13_gram190_right.bind (run row27031Orientation.signs 2 0xa430a410) = box27031_13_gram192_run0 :=
  box27031_13_gram192_run0_eq

private def box27031_13_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram192_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box27031_13_gram192_left : Option (Grid 12) := box27031_13_gram192_leftRows.map Grid.ofRows
private theorem box27031_13_gram192_left_eq : splitChild? row27031Orientation.signs box27031_13_gram192_run0 0 0 0 7 (95661427252294) false = box27031_13_gram192_left := by decide +kernel

private def box27031_13_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram192_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box27031_13_gram192_right : Option (Grid 12) := box27031_13_gram192_rightRows.map Grid.ofRows
private theorem box27031_13_gram192_right_eq : splitChild? row27031Orientation.signs box27031_13_gram192_run0 0 0 0 7 (95661427252294) true = box27031_13_gram192_right := by decide +kernel

private def box27031_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram192_left.bind (run row27031Orientation.signs 2 0xa041a470))).map Grid.toRows)
private def box27031_13_gram193_run0 : Option (Grid 12) := box27031_13_gram193_run0Rows.map Grid.ofRows
private theorem box27031_13_gram193_run0_eq : (box27031_13_gram192_left.bind (run row27031Orientation.signs 2 0xa041a470)) = box27031_13_gram193_run0 := by decide +kernel

private theorem box27031_13_gram193_run : box27031_13_gram192_left.bind (run row27031Orientation.signs 2 0xa041a470) = box27031_13_gram193_run0 :=
  box27031_13_gram193_run0_eq

def box27031_13_gram193 : Tree 12 := .close 2 0xa041a470
private theorem box27031_13_gram193_checked : box27031_13_gram193.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram192_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram193_run (by decide +kernel)

private def box27031_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram192_right.bind (run row27031Orientation.signs 8 0xa294a974a274927474a042a0a470a270))).map Grid.toRows)
private def box27031_13_gram194_run0 : Option (Grid 12) := box27031_13_gram194_run0Rows.map Grid.ofRows
private theorem box27031_13_gram194_run0_eq : (box27031_13_gram192_right.bind (run row27031Orientation.signs 8 0xa294a974a274927474a042a0a470a270)) = box27031_13_gram194_run0 := by decide +kernel

private theorem box27031_13_gram194_run : box27031_13_gram192_right.bind (run row27031Orientation.signs 8 0xa294a974a274927474a042a0a470a270) = box27031_13_gram194_run0 :=
  box27031_13_gram194_run0_eq

def box27031_13_gram194 : Tree 12 := .close 8 0xa294a974a274927474a042a0a470a270
private theorem box27031_13_gram194_checked : box27031_13_gram194.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram192_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram194_run (by decide +kernel)

def box27031_13_gram192 : Tree 12 := .split 2 0xa430a410 0 7 (95661427252294) box27031_13_gram193 box27031_13_gram194
private theorem box27031_13_gram192_checked : box27031_13_gram192.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram190_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram192_run box27031_13_gram192_left_eq box27031_13_gram192_right_eq box27031_13_gram193_checked box27031_13_gram194_checked

def box27031_13_gram190 : Tree 12 := .split 0 0x0 0 10 (-92535605998725) box27031_13_gram191 box27031_13_gram192
private theorem box27031_13_gram190_checked : box27031_13_gram190.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram188_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram190_run box27031_13_gram190_left_eq box27031_13_gram190_right_eq box27031_13_gram191_checked box27031_13_gram192_checked

def box27031_13_gram188 : Tree 12 := .split 0 0x0 0 7 (73001715535639) box27031_13_gram189 box27031_13_gram190
private theorem box27031_13_gram188_checked : box27031_13_gram188.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram187_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram188_run box27031_13_gram188_left_eq box27031_13_gram188_right_eq box27031_13_gram189_checked box27031_13_gram190_checked

private def box27031_13_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram187_right.bind (run row27031Orientation.signs 4 0x7341713073417140))).map Grid.toRows)
private def box27031_13_gram195_run0 : Option (Grid 12) := box27031_13_gram195_run0Rows.map Grid.ofRows
private theorem box27031_13_gram195_run0_eq : (box27031_13_gram187_right.bind (run row27031Orientation.signs 4 0x7341713073417140)) = box27031_13_gram195_run0 := by decide +kernel

private theorem box27031_13_gram195_run : box27031_13_gram187_right.bind (run row27031Orientation.signs 4 0x7341713073417140) = box27031_13_gram195_run0 :=
  box27031_13_gram195_run0_eq

private def box27031_13_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram195_run0 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box27031_13_gram195_left : Option (Grid 12) := box27031_13_gram195_leftRows.map Grid.ofRows
private theorem box27031_13_gram195_left_eq : splitChild? row27031Orientation.signs box27031_13_gram195_run0 0 0 0 7 (73001715535639) false = box27031_13_gram195_left := by decide +kernel

private def box27031_13_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram195_run0 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box27031_13_gram195_right : Option (Grid 12) := box27031_13_gram195_rightRows.map Grid.ofRows
private theorem box27031_13_gram195_right_eq : splitChild? row27031Orientation.signs box27031_13_gram195_run0 0 0 0 7 (73001715535639) true = box27031_13_gram195_right := by decide +kernel

private def box27031_13_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram195_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_13_gram196_run0 : Option (Grid 12) := box27031_13_gram196_run0Rows.map Grid.ofRows
private theorem box27031_13_gram196_run0_eq : (box27031_13_gram195_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_13_gram196_run0 := by decide +kernel

private theorem box27031_13_gram196_run : box27031_13_gram195_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_13_gram196_run0 :=
  box27031_13_gram196_run0_eq

def box27031_13_gram196 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_13_gram196_checked : box27031_13_gram196.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram195_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram196_run (by decide +kernel)

private def box27031_13_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram195_right.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_13_gram197_run0 : Option (Grid 12) := box27031_13_gram197_run0Rows.map Grid.ofRows
private theorem box27031_13_gram197_run0_eq : (box27031_13_gram195_right.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_13_gram197_run0 := by decide +kernel

private theorem box27031_13_gram197_run : box27031_13_gram195_right.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_13_gram197_run0 :=
  box27031_13_gram197_run0_eq

def box27031_13_gram197 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_13_gram197_checked : box27031_13_gram197.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram195_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram197_run (by decide +kernel)

def box27031_13_gram195 : Tree 12 := .split 4 0x7341713073417140 0 7 (73001715535639) box27031_13_gram196 box27031_13_gram197
private theorem box27031_13_gram195_checked : box27031_13_gram195.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram187_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram195_run box27031_13_gram195_left_eq box27031_13_gram195_right_eq box27031_13_gram196_checked box27031_13_gram197_checked

def box27031_13_gram187 : Tree 12 := .split 2 0xa130a410 4 7 (-73001715535640) box27031_13_gram188 box27031_13_gram195
private theorem box27031_13_gram187_checked : box27031_13_gram187.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram186_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram187_run box27031_13_gram187_left_eq box27031_13_gram187_right_eq box27031_13_gram188_checked box27031_13_gram195_checked

private def box27031_13_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram186_right.bind (run row27031Orientation.signs 4 0xa430a130a410a310))).map Grid.toRows)
private def box27031_13_gram198_run0 : Option (Grid 12) := box27031_13_gram198_run0Rows.map Grid.ofRows
private theorem box27031_13_gram198_run0_eq : (box27031_13_gram186_right.bind (run row27031Orientation.signs 4 0xa430a130a410a310)) = box27031_13_gram198_run0 := by decide +kernel

private theorem box27031_13_gram198_run : box27031_13_gram186_right.bind (run row27031Orientation.signs 4 0xa430a130a410a310) = box27031_13_gram198_run0 :=
  box27031_13_gram198_run0_eq

private def box27031_13_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram198_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27031_13_gram198_left : Option (Grid 12) := box27031_13_gram198_leftRows.map Grid.ofRows
private theorem box27031_13_gram198_left_eq : splitChild? row27031Orientation.signs box27031_13_gram198_run0 0 0 4 7 (-73001715535640) false = box27031_13_gram198_left := by decide +kernel

private def box27031_13_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram198_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27031_13_gram198_right : Option (Grid 12) := box27031_13_gram198_rightRows.map Grid.ofRows
private theorem box27031_13_gram198_right_eq : splitChild? row27031Orientation.signs box27031_13_gram198_run0 0 0 4 7 (-73001715535640) true = box27031_13_gram198_right := by decide +kernel

private theorem box27031_13_gram199_run : box27031_13_gram198_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram198_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram198_left

private def box27031_13_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram198_left 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box27031_13_gram199_left : Option (Grid 12) := box27031_13_gram199_leftRows.map Grid.ofRows
private theorem box27031_13_gram199_left_eq : splitChild? row27031Orientation.signs box27031_13_gram198_left 0 0 0 7 (73001715535639) false = box27031_13_gram199_left := by decide +kernel

private def box27031_13_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram198_left 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box27031_13_gram199_right : Option (Grid 12) := box27031_13_gram199_rightRows.map Grid.ofRows
private theorem box27031_13_gram199_right_eq : splitChild? row27031Orientation.signs box27031_13_gram198_left 0 0 0 7 (73001715535639) true = box27031_13_gram199_right := by decide +kernel

private def box27031_13_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram199_left.bind (run row27031Orientation.signs 8 0xa074a480a084804384a080a3a340a470))).map Grid.toRows)
private def box27031_13_gram200_run0 : Option (Grid 12) := box27031_13_gram200_run0Rows.map Grid.ofRows
private theorem box27031_13_gram200_run0_eq : (box27031_13_gram199_left.bind (run row27031Orientation.signs 8 0xa074a480a084804384a080a3a340a470)) = box27031_13_gram200_run0 := by decide +kernel

private theorem box27031_13_gram200_run : box27031_13_gram199_left.bind (run row27031Orientation.signs 8 0xa074a480a084804384a080a3a340a470) = box27031_13_gram200_run0 :=
  box27031_13_gram200_run0_eq

def box27031_13_gram200 : Tree 12 := .close 8 0xa074a480a084804384a080a3a340a470
private theorem box27031_13_gram200_checked : box27031_13_gram200.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram199_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram200_run (by decide +kernel)

private def box27031_13_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram199_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_13_gram201_run0 : Option (Grid 12) := box27031_13_gram201_run0Rows.map Grid.ofRows
private theorem box27031_13_gram201_run0_eq : (box27031_13_gram199_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_13_gram201_run0 := by decide +kernel

private theorem box27031_13_gram201_run : box27031_13_gram199_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_13_gram201_run0 :=
  box27031_13_gram201_run0_eq

private def box27031_13_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram201_run0 0 0 0 10 (-45965854063985) false).map Grid.toRows)
private def box27031_13_gram201_left : Option (Grid 12) := box27031_13_gram201_leftRows.map Grid.ofRows
private theorem box27031_13_gram201_left_eq : splitChild? row27031Orientation.signs box27031_13_gram201_run0 0 0 0 10 (-45965854063985) false = box27031_13_gram201_left := by decide +kernel

private def box27031_13_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram201_run0 0 0 0 10 (-45965854063985) true).map Grid.toRows)
private def box27031_13_gram201_right : Option (Grid 12) := box27031_13_gram201_rightRows.map Grid.ofRows
private theorem box27031_13_gram201_right_eq : splitChild? row27031Orientation.signs box27031_13_gram201_run0 0 0 0 10 (-45965854063985) true = box27031_13_gram201_right := by decide +kernel

private def box27031_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram201_left.bind (run row27031Orientation.signs 12 0x7420429792a1917421a0a14071a4a97442a0a470a270a430))).map Grid.toRows)
private def box27031_13_gram202_run0 : Option (Grid 12) := box27031_13_gram202_run0Rows.map Grid.ofRows
private theorem box27031_13_gram202_run0_eq : (box27031_13_gram201_left.bind (run row27031Orientation.signs 12 0x7420429792a1917421a0a14071a4a97442a0a470a270a430)) = box27031_13_gram202_run0 := by decide +kernel

private theorem box27031_13_gram202_run : box27031_13_gram201_left.bind (run row27031Orientation.signs 12 0x7420429792a1917421a0a14071a4a97442a0a470a270a430) = box27031_13_gram202_run0 :=
  box27031_13_gram202_run0_eq

def box27031_13_gram202 : Tree 12 := .close 12 0x7420429792a1917421a0a14071a4a97442a0a470a270a430
private theorem box27031_13_gram202_checked : box27031_13_gram202.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram201_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram202_run (by decide +kernel)

private def box27031_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram201_right.bind (run row27031Orientation.signs 30 0x409790a4a9749072704292a174a042a0a480a180214090a74297804392a184a042a0a4808410917480a321a0a340a14071a4a974a470a270a410a310))).map Grid.toRows)
private def box27031_13_gram203_run0 : Option (Grid 12) := box27031_13_gram203_run0Rows.map Grid.ofRows
private theorem box27031_13_gram203_run0_eq : (box27031_13_gram201_right.bind (run row27031Orientation.signs 30 0x409790a4a9749072704292a174a042a0a480a180214090a74297804392a184a042a0a4808410917480a321a0a340a14071a4a974a470a270a410a310)) = box27031_13_gram203_run0 := by decide +kernel

private theorem box27031_13_gram203_run : box27031_13_gram201_right.bind (run row27031Orientation.signs 30 0x409790a4a9749072704292a174a042a0a480a180214090a74297804392a184a042a0a4808410917480a321a0a340a14071a4a974a470a270a410a310) = box27031_13_gram203_run0 :=
  box27031_13_gram203_run0_eq

def box27031_13_gram203 : Tree 12 := .close 30 0x409790a4a9749072704292a174a042a0a480a180214090a74297804392a184a042a0a4808410917480a321a0a340a14071a4a974a470a270a410a310
private theorem box27031_13_gram203_checked : box27031_13_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram201_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram203_run (by decide +kernel)

def box27031_13_gram201 : Tree 12 := .split 1 0x7140 0 10 (-45965854063985) box27031_13_gram202 box27031_13_gram203
private theorem box27031_13_gram201_checked : box27031_13_gram201.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram199_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram201_run box27031_13_gram201_left_eq box27031_13_gram201_right_eq box27031_13_gram202_checked box27031_13_gram203_checked

def box27031_13_gram199 : Tree 12 := .split 0 0x0 0 7 (73001715535639) box27031_13_gram200 box27031_13_gram201
private theorem box27031_13_gram199_checked : box27031_13_gram199.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram198_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram199_run box27031_13_gram199_left_eq box27031_13_gram199_right_eq box27031_13_gram200_checked box27031_13_gram201_checked

private def box27031_13_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram198_right.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_13_gram204_run0 : Option (Grid 12) := box27031_13_gram204_run0Rows.map Grid.ofRows
private theorem box27031_13_gram204_run0_eq : (box27031_13_gram198_right.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_13_gram204_run0 := by decide +kernel

private theorem box27031_13_gram204_run : box27031_13_gram198_right.bind (run row27031Orientation.signs 2 0x73417140) = box27031_13_gram204_run0 :=
  box27031_13_gram204_run0_eq

private def box27031_13_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram204_run0 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box27031_13_gram204_left : Option (Grid 12) := box27031_13_gram204_leftRows.map Grid.ofRows
private theorem box27031_13_gram204_left_eq : splitChild? row27031Orientation.signs box27031_13_gram204_run0 0 0 0 7 (73001715535639) false = box27031_13_gram204_left := by decide +kernel

private def box27031_13_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram204_run0 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box27031_13_gram204_right : Option (Grid 12) := box27031_13_gram204_rightRows.map Grid.ofRows
private theorem box27031_13_gram204_right_eq : splitChild? row27031Orientation.signs box27031_13_gram204_run0 0 0 0 7 (73001715535639) true = box27031_13_gram204_right := by decide +kernel

private def box27031_13_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram204_left.bind (run row27031Orientation.signs 7 0xa470a41070a4a074a47171407130))).map Grid.toRows)
private def box27031_13_gram205_run0 : Option (Grid 12) := box27031_13_gram205_run0Rows.map Grid.ofRows
private theorem box27031_13_gram205_run0_eq : (box27031_13_gram204_left.bind (run row27031Orientation.signs 7 0xa470a41070a4a074a47171407130)) = box27031_13_gram205_run0 := by decide +kernel

private theorem box27031_13_gram205_run : box27031_13_gram204_left.bind (run row27031Orientation.signs 7 0xa470a41070a4a074a47171407130) = box27031_13_gram205_run0 :=
  box27031_13_gram205_run0_eq

def box27031_13_gram205 : Tree 12 := .close 7 0xa470a41070a4a074a47171407130
private theorem box27031_13_gram205_checked : box27031_13_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram204_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram205_run (by decide +kernel)

private def box27031_13_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram204_right.bind (run row27031Orientation.signs 14 0x807487a1804187a084a0a14080a3a470a3707340a471734171407130))).map Grid.toRows)
private def box27031_13_gram206_run0 : Option (Grid 12) := box27031_13_gram206_run0Rows.map Grid.ofRows
private theorem box27031_13_gram206_run0_eq : (box27031_13_gram204_right.bind (run row27031Orientation.signs 14 0x807487a1804187a084a0a14080a3a470a3707340a471734171407130)) = box27031_13_gram206_run0 := by decide +kernel

private theorem box27031_13_gram206_run : box27031_13_gram204_right.bind (run row27031Orientation.signs 14 0x807487a1804187a084a0a14080a3a470a3707340a471734171407130) = box27031_13_gram206_run0 :=
  box27031_13_gram206_run0_eq

def box27031_13_gram206 : Tree 12 := .close 14 0x807487a1804187a084a0a14080a3a470a3707340a471734171407130
private theorem box27031_13_gram206_checked : box27031_13_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram204_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram206_run (by decide +kernel)

def box27031_13_gram204 : Tree 12 := .split 2 0x73417140 0 7 (73001715535639) box27031_13_gram205 box27031_13_gram206
private theorem box27031_13_gram204_checked : box27031_13_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram198_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram204_run box27031_13_gram204_left_eq box27031_13_gram204_right_eq box27031_13_gram205_checked box27031_13_gram206_checked

def box27031_13_gram198 : Tree 12 := .split 4 0xa430a130a410a310 4 7 (-73001715535640) box27031_13_gram199 box27031_13_gram204
private theorem box27031_13_gram198_checked : box27031_13_gram198.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram186_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram198_run box27031_13_gram198_left_eq box27031_13_gram198_right_eq box27031_13_gram199_checked box27031_13_gram204_checked

def box27031_13_gram186 : Tree 12 := .split 1 0x7340 0 10 (-69250730031355) box27031_13_gram187 box27031_13_gram198
private theorem box27031_13_gram186_checked : box27031_13_gram186.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram106_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram186_run box27031_13_gram186_left_eq box27031_13_gram186_right_eq box27031_13_gram187_checked box27031_13_gram198_checked

def box27031_13_gram106 : Tree 12 := .split 1 0x7120 4 7 (-118321138968951) box27031_13_gram107 box27031_13_gram186
theorem box27031_13_gram106_checked : box27031_13_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram105_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram106_run box27031_13_gram106_left_eq box27031_13_gram106_right_eq box27031_13_gram107_checked box27031_13_gram186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
