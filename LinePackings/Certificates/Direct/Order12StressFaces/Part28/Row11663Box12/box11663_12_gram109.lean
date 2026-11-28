module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box12.Bounds

/-! # Gram checks for row 11663 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram53_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_12_gram109_run0 : Option (Grid 12) := box11663_12_gram109_run0Rows.map Grid.ofRows
private theorem box11663_12_gram109_run0_eq : (box11663_12_gram53_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_12_gram109_run0 := by decide +kernel

private theorem box11663_12_gram109_run : box11663_12_gram53_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_12_gram109_run0 :=
  box11663_12_gram109_run0_eq

private def box11663_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram109_run0 0 0 3 11 (72088758595503) false).map Grid.toRows)
private def box11663_12_gram109_left : Option (Grid 12) := box11663_12_gram109_leftRows.map Grid.ofRows
private theorem box11663_12_gram109_left_eq : splitChild? row11663Orientation.signs box11663_12_gram109_run0 0 0 3 11 (72088758595503) false = box11663_12_gram109_left := by decide +kernel

private def box11663_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram109_run0 0 0 3 11 (72088758595503) true).map Grid.toRows)
private def box11663_12_gram109_right : Option (Grid 12) := box11663_12_gram109_rightRows.map Grid.ofRows
private theorem box11663_12_gram109_right_eq : splitChild? row11663Orientation.signs box11663_12_gram109_run0 0 0 3 11 (72088758595503) true = box11663_12_gram109_right := by decide +kernel

private def box11663_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram109_left.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_12_gram110_run0 : Option (Grid 12) := box11663_12_gram110_run0Rows.map Grid.ofRows
private theorem box11663_12_gram110_run0_eq : (box11663_12_gram109_left.bind (run row11663Orientation.signs 1 0xb230)) = box11663_12_gram110_run0 := by decide +kernel

private theorem box11663_12_gram110_run : box11663_12_gram109_left.bind (run row11663Orientation.signs 1 0xb230) = box11663_12_gram110_run0 :=
  box11663_12_gram110_run0_eq

private def box11663_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram110_run0 0 0 8 11 (-70861200318567) false).map Grid.toRows)
private def box11663_12_gram110_left : Option (Grid 12) := box11663_12_gram110_leftRows.map Grid.ofRows
private theorem box11663_12_gram110_left_eq : splitChild? row11663Orientation.signs box11663_12_gram110_run0 0 0 8 11 (-70861200318567) false = box11663_12_gram110_left := by decide +kernel

private def box11663_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram110_run0 0 0 8 11 (-70861200318567) true).map Grid.toRows)
private def box11663_12_gram110_right : Option (Grid 12) := box11663_12_gram110_rightRows.map Grid.ofRows
private theorem box11663_12_gram110_right_eq : splitChild? row11663Orientation.signs box11663_12_gram110_run0 0 0 8 11 (-70861200318567) true = box11663_12_gram110_right := by decide +kernel

private theorem box11663_12_gram111_run : box11663_12_gram110_left.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram110_left :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram110_left

private def box11663_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram110_left 0 0 0 11 (173693487255781) false).map Grid.toRows)
private def box11663_12_gram111_left : Option (Grid 12) := box11663_12_gram111_leftRows.map Grid.ofRows
private theorem box11663_12_gram111_left_eq : splitChild? row11663Orientation.signs box11663_12_gram110_left 0 0 0 11 (173693487255781) false = box11663_12_gram111_left := by decide +kernel

private def box11663_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram110_left 0 0 0 11 (173693487255781) true).map Grid.toRows)
private def box11663_12_gram111_right : Option (Grid 12) := box11663_12_gram111_rightRows.map Grid.ofRows
private theorem box11663_12_gram111_right_eq : splitChild? row11663Orientation.signs box11663_12_gram110_left 0 0 0 11 (173693487255781) true = box11663_12_gram111_right := by decide +kernel

private def box11663_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram111_left.bind (run row11663Orientation.signs 17 0x312032b621b3b26332b0b230b130b32032b6b26332b0b230b26332b0b230b26332b0))).map Grid.toRows)
private def box11663_12_gram112_run0 : Option (Grid 12) := box11663_12_gram112_run0Rows.map Grid.ofRows
private theorem box11663_12_gram112_run0_eq : (box11663_12_gram111_left.bind (run row11663Orientation.signs 17 0x312032b621b3b26332b0b230b130b32032b6b26332b0b230b26332b0b230b26332b0)) = box11663_12_gram112_run0 := by decide +kernel

private theorem box11663_12_gram112_run : box11663_12_gram111_left.bind (run row11663Orientation.signs 17 0x312032b621b3b26332b0b230b130b32032b6b26332b0b230b26332b0b230b26332b0) = box11663_12_gram112_run0 :=
  box11663_12_gram112_run0_eq

def box11663_12_gram112 : Tree 12 := .close 17 0x312032b621b3b26332b0b230b130b32032b6b26332b0b230b26332b0b230b26332b0
private theorem box11663_12_gram112_checked : box11663_12_gram112.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram111_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram112_run (by decide +kernel)

private def box11663_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram111_right.bind (run row11663Orientation.signs 3 0xb32032b6b230))).map Grid.toRows)
private def box11663_12_gram113_run0 : Option (Grid 12) := box11663_12_gram113_run0Rows.map Grid.ofRows
private theorem box11663_12_gram113_run0_eq : (box11663_12_gram111_right.bind (run row11663Orientation.signs 3 0xb32032b6b230)) = box11663_12_gram113_run0 := by decide +kernel

private theorem box11663_12_gram113_run : box11663_12_gram111_right.bind (run row11663Orientation.signs 3 0xb32032b6b230) = box11663_12_gram113_run0 :=
  box11663_12_gram113_run0_eq

def box11663_12_gram113 : Tree 12 := .close 3 0xb32032b6b230
private theorem box11663_12_gram113_checked : box11663_12_gram113.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram111_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram113_run (by decide +kernel)

def box11663_12_gram111 : Tree 12 := .split 0 0x0 0 11 (173693487255781) box11663_12_gram112 box11663_12_gram113
private theorem box11663_12_gram111_checked : box11663_12_gram111.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram110_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram111_run box11663_12_gram111_left_eq box11663_12_gram111_right_eq box11663_12_gram112_checked box11663_12_gram113_checked

private def box11663_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram110_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8))).map Grid.toRows)
private def box11663_12_gram114_run0 : Option (Grid 12) := box11663_12_gram114_run0Rows.map Grid.ofRows
private theorem box11663_12_gram114_run0_eq : (box11663_12_gram110_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8)) = box11663_12_gram114_run0 := by decide +kernel

private theorem box11663_12_gram114_run : box11663_12_gram110_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8) = box11663_12_gram114_run0 :=
  box11663_12_gram114_run0_eq

def box11663_12_gram114 : Tree 12 := .close 4 0x86b996b8b89696b8
private theorem box11663_12_gram114_checked : box11663_12_gram114.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram110_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram114_run (by decide +kernel)

def box11663_12_gram110 : Tree 12 := .split 1 0xb230 8 11 (-70861200318567) box11663_12_gram111 box11663_12_gram114
private theorem box11663_12_gram110_checked : box11663_12_gram110.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram109_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram110_run box11663_12_gram110_left_eq box11663_12_gram110_right_eq box11663_12_gram111_checked box11663_12_gram114_checked

private theorem box11663_12_gram115_run : box11663_12_gram109_right.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram109_right :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram109_right

private def box11663_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram109_right 0 0 8 11 (-70861200318567) false).map Grid.toRows)
private def box11663_12_gram115_left : Option (Grid 12) := box11663_12_gram115_leftRows.map Grid.ofRows
private theorem box11663_12_gram115_left_eq : splitChild? row11663Orientation.signs box11663_12_gram109_right 0 0 8 11 (-70861200318567) false = box11663_12_gram115_left := by decide +kernel

private def box11663_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram109_right 0 0 8 11 (-70861200318567) true).map Grid.toRows)
private def box11663_12_gram115_right : Option (Grid 12) := box11663_12_gram115_rightRows.map Grid.ofRows
private theorem box11663_12_gram115_right_eq : splitChild? row11663Orientation.signs box11663_12_gram109_right 0 0 8 11 (-70861200318567) true = box11663_12_gram115_right := by decide +kernel

private def box11663_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram115_left.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_12_gram116_run0 : Option (Grid 12) := box11663_12_gram116_run0Rows.map Grid.ofRows
private theorem box11663_12_gram116_run0_eq : (box11663_12_gram115_left.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_12_gram116_run0 := by decide +kernel

private theorem box11663_12_gram116_run : box11663_12_gram115_left.bind (run row11663Orientation.signs 1 0x82b6) = box11663_12_gram116_run0 :=
  box11663_12_gram116_run0_eq

private def box11663_12_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram116_run0 0 0 0 11 (173693487255781) false).map Grid.toRows)
private def box11663_12_gram116_left : Option (Grid 12) := box11663_12_gram116_leftRows.map Grid.ofRows
private theorem box11663_12_gram116_left_eq : splitChild? row11663Orientation.signs box11663_12_gram116_run0 0 0 0 11 (173693487255781) false = box11663_12_gram116_left := by decide +kernel

private def box11663_12_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram116_run0 0 0 0 11 (173693487255781) true).map Grid.toRows)
private def box11663_12_gram116_right : Option (Grid 12) := box11663_12_gram116_rightRows.map Grid.ofRows
private theorem box11663_12_gram116_right_eq : splitChild? row11663Orientation.signs box11663_12_gram116_run0 0 0 0 11 (173693487255781) true = box11663_12_gram116_right := by decide +kernel

private theorem box11663_12_gram117_run : box11663_12_gram116_left.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram116_left :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram116_left

private def box11663_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram116_left 0 0 3 11 (94839057151026) false).map Grid.toRows)
private def box11663_12_gram117_left : Option (Grid 12) := box11663_12_gram117_leftRows.map Grid.ofRows
private theorem box11663_12_gram117_left_eq : splitChild? row11663Orientation.signs box11663_12_gram116_left 0 0 3 11 (94839057151026) false = box11663_12_gram117_left := by decide +kernel

private def box11663_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram116_left 0 0 3 11 (94839057151026) true).map Grid.toRows)
private def box11663_12_gram117_right : Option (Grid 12) := box11663_12_gram117_rightRows.map Grid.ofRows
private theorem box11663_12_gram117_right_eq : splitChild? row11663Orientation.signs box11663_12_gram116_left 0 0 3 11 (94839057151026) true = box11663_12_gram117_right := by decide +kernel

private def box11663_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram117_left.bind (run row11663Orientation.signs 6 0xb26332b0b26332b0b230b130))).map Grid.toRows)
private def box11663_12_gram118_run0 : Option (Grid 12) := box11663_12_gram118_run0Rows.map Grid.ofRows
private theorem box11663_12_gram118_run0_eq : (box11663_12_gram117_left.bind (run row11663Orientation.signs 6 0xb26332b0b26332b0b230b130)) = box11663_12_gram118_run0 := by decide +kernel

private theorem box11663_12_gram118_run : box11663_12_gram117_left.bind (run row11663Orientation.signs 6 0xb26332b0b26332b0b230b130) = box11663_12_gram118_run0 :=
  box11663_12_gram118_run0_eq

private def box11663_12_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram118_run0 0 0 8 11 (-92997719735622) false).map Grid.toRows)
private def box11663_12_gram118_left : Option (Grid 12) := box11663_12_gram118_leftRows.map Grid.ofRows
private theorem box11663_12_gram118_left_eq : splitChild? row11663Orientation.signs box11663_12_gram118_run0 0 0 8 11 (-92997719735622) false = box11663_12_gram118_left := by decide +kernel

private def box11663_12_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram118_run0 0 0 8 11 (-92997719735622) true).map Grid.toRows)
private def box11663_12_gram118_right : Option (Grid 12) := box11663_12_gram118_rightRows.map Grid.ofRows
private theorem box11663_12_gram118_right_eq : splitChild? row11663Orientation.signs box11663_12_gram118_run0 0 0 8 11 (-92997719735622) true = box11663_12_gram118_right := by decide +kernel

private def box11663_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram118_left.bind (run row11663Orientation.signs 12 0x823121303210218332b0b280213082b681b3b26332b0b230))).map Grid.toRows)
private def box11663_12_gram119_run0 : Option (Grid 12) := box11663_12_gram119_run0Rows.map Grid.ofRows
private theorem box11663_12_gram119_run0_eq : (box11663_12_gram118_left.bind (run row11663Orientation.signs 12 0x823121303210218332b0b280213082b681b3b26332b0b230)) = box11663_12_gram119_run0 := by decide +kernel

private theorem box11663_12_gram119_run : box11663_12_gram118_left.bind (run row11663Orientation.signs 12 0x823121303210218332b0b280213082b681b3b26332b0b230) = box11663_12_gram119_run0 :=
  box11663_12_gram119_run0_eq

def box11663_12_gram119 : Tree 12 := .close 12 0x823121303210218332b0b280213082b681b3b26332b0b230
private theorem box11663_12_gram119_checked : box11663_12_gram119.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram118_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram119_run (by decide +kernel)

private def box11663_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram118_right.bind (run row11663Orientation.signs 16 0x82b6b23032b0b280b23082b681b232b0b280b230213082b6b26332b0b23063b8))).map Grid.toRows)
private def box11663_12_gram120_run0 : Option (Grid 12) := box11663_12_gram120_run0Rows.map Grid.ofRows
private theorem box11663_12_gram120_run0_eq : (box11663_12_gram118_right.bind (run row11663Orientation.signs 16 0x82b6b23032b0b280b23082b681b232b0b280b230213082b6b26332b0b23063b8)) = box11663_12_gram120_run0 := by decide +kernel

private theorem box11663_12_gram120_run : box11663_12_gram118_right.bind (run row11663Orientation.signs 16 0x82b6b23032b0b280b23082b681b232b0b280b230213082b6b26332b0b23063b8) = box11663_12_gram120_run0 :=
  box11663_12_gram120_run0_eq

private def box11663_12_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram120_run0 0 0 0 11 (156244955919351) false).map Grid.toRows)
private def box11663_12_gram120_left : Option (Grid 12) := box11663_12_gram120_leftRows.map Grid.ofRows
private theorem box11663_12_gram120_left_eq : splitChild? row11663Orientation.signs box11663_12_gram120_run0 0 0 0 11 (156244955919351) false = box11663_12_gram120_left := by decide +kernel

private def box11663_12_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram120_run0 0 0 0 11 (156244955919351) true).map Grid.toRows)
private def box11663_12_gram120_right : Option (Grid 12) := box11663_12_gram120_rightRows.map Grid.ofRows
private theorem box11663_12_gram120_right_eq : splitChild? row11663Orientation.signs box11663_12_gram120_run0 0 0 0 11 (156244955919351) true = box11663_12_gram120_right := by decide +kernel

private def box11663_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram120_left.bind (run row11663Orientation.signs 9 0x312032b882b6b2832183b83282b032b0b280))).map Grid.toRows)
private def box11663_12_gram121_run0 : Option (Grid 12) := box11663_12_gram121_run0Rows.map Grid.ofRows
private theorem box11663_12_gram121_run0_eq : (box11663_12_gram120_left.bind (run row11663Orientation.signs 9 0x312032b882b6b2832183b83282b032b0b280)) = box11663_12_gram121_run0 := by decide +kernel

private theorem box11663_12_gram121_run : box11663_12_gram120_left.bind (run row11663Orientation.signs 9 0x312032b882b6b2832183b83282b032b0b280) = box11663_12_gram121_run0 :=
  box11663_12_gram121_run0_eq

def box11663_12_gram121 : Tree 12 := .close 9 0x312032b882b6b2832183b83282b032b0b280
private theorem box11663_12_gram121_checked : box11663_12_gram121.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram120_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram121_run (by decide +kernel)

private def box11663_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram120_right.bind (run row11663Orientation.signs 4 0xb28332b0b230b320))).map Grid.toRows)
private def box11663_12_gram122_run0 : Option (Grid 12) := box11663_12_gram122_run0Rows.map Grid.ofRows
private theorem box11663_12_gram122_run0_eq : (box11663_12_gram120_right.bind (run row11663Orientation.signs 4 0xb28332b0b230b320)) = box11663_12_gram122_run0 := by decide +kernel

private theorem box11663_12_gram122_run : box11663_12_gram120_right.bind (run row11663Orientation.signs 4 0xb28332b0b230b320) = box11663_12_gram122_run0 :=
  box11663_12_gram122_run0_eq

def box11663_12_gram122 : Tree 12 := .close 4 0xb28332b0b230b320
private theorem box11663_12_gram122_checked : box11663_12_gram122.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram120_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram122_run (by decide +kernel)

def box11663_12_gram120 : Tree 12 := .split 16 0x82b6b23032b0b280b23082b681b232b0b280b230213082b6b26332b0b23063b8 0 11 (156244955919351) box11663_12_gram121 box11663_12_gram122
private theorem box11663_12_gram120_checked : box11663_12_gram120.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram118_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram120_run box11663_12_gram120_left_eq box11663_12_gram120_right_eq box11663_12_gram121_checked box11663_12_gram122_checked

def box11663_12_gram118 : Tree 12 := .split 6 0xb26332b0b26332b0b230b130 8 11 (-92997719735622) box11663_12_gram119 box11663_12_gram120
private theorem box11663_12_gram118_checked : box11663_12_gram118.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram117_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram118_run box11663_12_gram118_left_eq box11663_12_gram118_right_eq box11663_12_gram119_checked box11663_12_gram120_checked

private def box11663_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram117_right.bind (run row11663Orientation.signs 3 0x63b770b3b130))).map Grid.toRows)
private def box11663_12_gram123_run0 : Option (Grid 12) := box11663_12_gram123_run0Rows.map Grid.ofRows
private theorem box11663_12_gram123_run0_eq : (box11663_12_gram117_right.bind (run row11663Orientation.signs 3 0x63b770b3b130)) = box11663_12_gram123_run0 := by decide +kernel

private theorem box11663_12_gram123_run : box11663_12_gram117_right.bind (run row11663Orientation.signs 3 0x63b770b3b130) = box11663_12_gram123_run0 :=
  box11663_12_gram123_run0_eq

private def box11663_12_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram123_run0 0 0 8 11 (-92997719735622) false).map Grid.toRows)
private def box11663_12_gram123_left : Option (Grid 12) := box11663_12_gram123_leftRows.map Grid.ofRows
private theorem box11663_12_gram123_left_eq : splitChild? row11663Orientation.signs box11663_12_gram123_run0 0 0 8 11 (-92997719735622) false = box11663_12_gram123_left := by decide +kernel

private def box11663_12_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram123_run0 0 0 8 11 (-92997719735622) true).map Grid.toRows)
private def box11663_12_gram123_right : Option (Grid 12) := box11663_12_gram123_rightRows.map Grid.ofRows
private theorem box11663_12_gram123_right_eq : splitChild? row11663Orientation.signs box11663_12_gram123_run0 0 0 8 11 (-92997719735622) true = box11663_12_gram123_right := by decide +kernel

private def box11663_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram123_left.bind (run row11663Orientation.signs 23 0x609892b690b880b6603232b090ba60b86098a07391ba90ba90b6a1837083ba73a07396b8a3b893b882b687b381b3))).map Grid.toRows)
private def box11663_12_gram124_run0 : Option (Grid 12) := box11663_12_gram124_run0Rows.map Grid.ofRows
private theorem box11663_12_gram124_run0_eq : (box11663_12_gram123_left.bind (run row11663Orientation.signs 23 0x609892b690b880b6603232b090ba60b86098a07391ba90ba90b6a1837083ba73a07396b8a3b893b882b687b381b3)) = box11663_12_gram124_run0 := by decide +kernel

private theorem box11663_12_gram124_run : box11663_12_gram123_left.bind (run row11663Orientation.signs 23 0x609892b690b880b6603232b090ba60b86098a07391ba90ba90b6a1837083ba73a07396b8a3b893b882b687b381b3) = box11663_12_gram124_run0 :=
  box11663_12_gram124_run0_eq

private def box11663_12_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram124_run0 0 0 0 11 (156244955919351) false).map Grid.toRows)
private def box11663_12_gram124_left : Option (Grid 12) := box11663_12_gram124_leftRows.map Grid.ofRows
private theorem box11663_12_gram124_left_eq : splitChild? row11663Orientation.signs box11663_12_gram124_run0 0 0 0 11 (156244955919351) false = box11663_12_gram124_left := by decide +kernel

private def box11663_12_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram124_run0 0 0 0 11 (156244955919351) true).map Grid.toRows)
private def box11663_12_gram124_right : Option (Grid 12) := box11663_12_gram124_rightRows.map Grid.ofRows
private theorem box11663_12_gram124_right_eq : splitChild? row11663Orientation.signs box11663_12_gram124_run0 0 0 0 11 (156244955919351) true = box11663_12_gram124_right := by decide +kernel

private def box11663_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram124_left.bind (run row11663Orientation.signs 32 0x204140312130432032104293218392439382823140319321432121802130321092b680b6b28642a54293a28321839263608260324391823132b0b2802130321091b860b880b681b3218332b0b260b1302130))).map Grid.toRows)
private def box11663_12_gram125_run0 : Option (Grid 12) := box11663_12_gram125_run0Rows.map Grid.ofRows
private theorem box11663_12_gram125_run0_eq : (box11663_12_gram124_left.bind (run row11663Orientation.signs 32 0x204140312130432032104293218392439382823140319321432121802130321092b680b6b28642a54293a28321839263608260324391823132b0b2802130321091b860b880b681b3218332b0b260b1302130)) = box11663_12_gram125_run0 := by decide +kernel

private def box11663_12_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram125_run0.bind (run row11663Orientation.signs 9 0x204140312130432032104293218392439382))).map Grid.toRows)
private def box11663_12_gram125_run32 : Option (Grid 12) := box11663_12_gram125_run32Rows.map Grid.ofRows
private theorem box11663_12_gram125_run32_eq : (box11663_12_gram125_run0.bind (run row11663Orientation.signs 9 0x204140312130432032104293218392439382)) = box11663_12_gram125_run32 := by decide +kernel

private theorem box11663_12_gram125_run : box11663_12_gram124_left.bind (run row11663Orientation.signs 41 0x204140312130432032104293218392439382823140319321432121802130321092b680b6b28642a54293a28321839263608260324391823132b0b2802130321091b860b880b681b3218332b0b260b1302130) = box11663_12_gram125_run32 :=
  run_from_eq row11663Orientation.signs 32 9 0x204140312130432032104293218392439382823140319321432121802130321092b680b6b28642a54293a28321839263608260324391823132b0b2802130321091b860b880b681b3218332b0b260b1302130 box11663_12_gram125_run0_eq (box11663_12_gram125_run32_eq)

def box11663_12_gram125 : Tree 12 := .close 41 0x204140312130432032104293218392439382823140319321432121802130321092b680b6b28642a54293a28321839263608260324391823132b0b2802130321091b860b880b681b3218332b0b260b1302130
private theorem box11663_12_gram125_checked : box11663_12_gram125.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram124_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram125_run (by decide +kernel)

private def box11663_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram124_right.bind (run row11663Orientation.signs 12 0x31828132823132b0b280213082b62183b26332b0b260b230))).map Grid.toRows)
private def box11663_12_gram126_run0 : Option (Grid 12) := box11663_12_gram126_run0Rows.map Grid.ofRows
private theorem box11663_12_gram126_run0_eq : (box11663_12_gram124_right.bind (run row11663Orientation.signs 12 0x31828132823132b0b280213082b62183b26332b0b260b230)) = box11663_12_gram126_run0 := by decide +kernel

private theorem box11663_12_gram126_run : box11663_12_gram124_right.bind (run row11663Orientation.signs 12 0x31828132823132b0b280213082b62183b26332b0b260b230) = box11663_12_gram126_run0 :=
  box11663_12_gram126_run0_eq

def box11663_12_gram126 : Tree 12 := .close 12 0x31828132823132b0b280213082b62183b26332b0b260b230
private theorem box11663_12_gram126_checked : box11663_12_gram126.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram124_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram126_run (by decide +kernel)

def box11663_12_gram124 : Tree 12 := .split 23 0x609892b690b880b6603232b090ba60b86098a07391ba90ba90b6a1837083ba73a07396b8a3b893b882b687b381b3 0 11 (156244955919351) box11663_12_gram125 box11663_12_gram126
private theorem box11663_12_gram124_checked : box11663_12_gram124.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram123_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram124_run box11663_12_gram124_left_eq box11663_12_gram124_right_eq box11663_12_gram125_checked box11663_12_gram126_checked

private def box11663_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram123_right.bind (run row11663Orientation.signs 4 0x64b996b8a3b893b8))).map Grid.toRows)
private def box11663_12_gram127_run0 : Option (Grid 12) := box11663_12_gram127_run0Rows.map Grid.ofRows
private theorem box11663_12_gram127_run0_eq : (box11663_12_gram123_right.bind (run row11663Orientation.signs 4 0x64b996b8a3b893b8)) = box11663_12_gram127_run0 := by decide +kernel

private theorem box11663_12_gram127_run : box11663_12_gram123_right.bind (run row11663Orientation.signs 4 0x64b996b8a3b893b8) = box11663_12_gram127_run0 :=
  box11663_12_gram127_run0_eq

private def box11663_12_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram127_run0 0 0 0 11 (156244955919351) false).map Grid.toRows)
private def box11663_12_gram127_left : Option (Grid 12) := box11663_12_gram127_leftRows.map Grid.ofRows
private theorem box11663_12_gram127_left_eq : splitChild? row11663Orientation.signs box11663_12_gram127_run0 0 0 0 11 (156244955919351) false = box11663_12_gram127_left := by decide +kernel

private def box11663_12_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram127_run0 0 0 0 11 (156244955919351) true).map Grid.toRows)
private def box11663_12_gram127_right : Option (Grid 12) := box11663_12_gram127_rightRows.map Grid.ofRows
private theorem box11663_12_gram127_right_eq : splitChild? row11663Orientation.signs box11663_12_gram127_run0 0 0 0 11 (156244955919351) true = box11663_12_gram127_right := by decide +kernel

private def box11663_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram127_left.bind (run row11663Orientation.signs 32 0x4361403164b9b4304361403164b9b430436182b0b26064b9b4304031436161b84391813091b860b8619880b691326132603276b072b032b0b2608130213060b892b680b632b0b26060b881b361b360b3603232b0b130))).map Grid.toRows)
private def box11663_12_gram128_run0 : Option (Grid 12) := box11663_12_gram128_run0Rows.map Grid.ofRows
private theorem box11663_12_gram128_run0_eq : (box11663_12_gram127_left.bind (run row11663Orientation.signs 32 0x4361403164b9b4304361403164b9b430436182b0b26064b9b4304031436161b84391813091b860b8619880b691326132603276b072b032b0b2608130213060b892b680b632b0b26060b881b361b360b3603232b0b130)) = box11663_12_gram128_run0 := by decide +kernel

private def box11663_12_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram128_run0.bind (run row11663Orientation.signs 11 0x4361403164b9b4304361403164b9b430436182b0b260))).map Grid.toRows)
private def box11663_12_gram128_run32 : Option (Grid 12) := box11663_12_gram128_run32Rows.map Grid.ofRows
private theorem box11663_12_gram128_run32_eq : (box11663_12_gram128_run0.bind (run row11663Orientation.signs 11 0x4361403164b9b4304361403164b9b430436182b0b260)) = box11663_12_gram128_run32 := by decide +kernel

private theorem box11663_12_gram128_run : box11663_12_gram127_left.bind (run row11663Orientation.signs 43 0x4361403164b9b4304361403164b9b430436182b0b26064b9b4304031436161b84391813091b860b8619880b691326132603276b072b032b0b2608130213060b892b680b632b0b26060b881b361b360b3603232b0b130) = box11663_12_gram128_run32 :=
  run_from_eq row11663Orientation.signs 32 11 0x4361403164b9b4304361403164b9b430436182b0b26064b9b4304031436161b84391813091b860b8619880b691326132603276b072b032b0b2608130213060b892b680b632b0b26060b881b361b360b3603232b0b130 box11663_12_gram128_run0_eq (box11663_12_gram128_run32_eq)

private def box11663_12_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram128_run32 0 0 3 11 (106214206428787) false).map Grid.toRows)
private def box11663_12_gram128_left : Option (Grid 12) := box11663_12_gram128_leftRows.map Grid.ofRows
private theorem box11663_12_gram128_left_eq : splitChild? row11663Orientation.signs box11663_12_gram128_run32 0 0 3 11 (106214206428787) false = box11663_12_gram128_left := by decide +kernel

private def box11663_12_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram128_run32 0 0 3 11 (106214206428787) true).map Grid.toRows)
private def box11663_12_gram128_right : Option (Grid 12) := box11663_12_gram128_rightRows.map Grid.ofRows
private theorem box11663_12_gram128_right_eq : splitChild? row11663Orientation.signs box11663_12_gram128_run32 0 0 3 11 (106214206428787) true = box11663_12_gram128_right := by decide +kernel

private def box11663_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram128_left.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2839321432132b084b9b49892b6b28642a58231a490b430213021839041843140314321402132b084904210a0b890b680b6b2864293a2839382608281328231403193214321213084b992b642a54293a2832183a073603282b032b0b28092b682b670b3b26332b0b430b230))).map Grid.toRows)
private def box11663_12_gram129_run0 : Option (Grid 12) := box11663_12_gram129_run0Rows.map Grid.ofRows
private theorem box11663_12_gram129_run0_eq : (box11663_12_gram128_left.bind (run row11663Orientation.signs 32 0x42a5a2544293a483a2839321432132b084b9b49892b6b28642a58231a490b430213021839041843140314321402132b084904210a0b890b680b6b2864293a2839382608281328231403193214321213084b992b642a54293a2832183a073603282b032b0b28092b682b670b3b26332b0b430b230)) = box11663_12_gram129_run0 := by decide +kernel

private def box11663_12_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram129_run0.bind (run row11663Orientation.signs 26 0x42a5a2544293a483a2839321432132b084b9b49892b6b28642a58231a490b430213021839041843140314321402132b084904210))).map Grid.toRows)
private def box11663_12_gram129_run32 : Option (Grid 12) := box11663_12_gram129_run32Rows.map Grid.ofRows
private theorem box11663_12_gram129_run32_eq : (box11663_12_gram129_run0.bind (run row11663Orientation.signs 26 0x42a5a2544293a483a2839321432132b084b9b49892b6b28642a58231a490b430213021839041843140314321402132b084904210)) = box11663_12_gram129_run32 := by decide +kernel

private theorem box11663_12_gram129_run : box11663_12_gram128_left.bind (run row11663Orientation.signs 58 0x42a5a2544293a483a2839321432132b084b9b49892b6b28642a58231a490b430213021839041843140314321402132b084904210a0b890b680b6b2864293a2839382608281328231403193214321213084b992b642a54293a2832183a073603282b032b0b28092b682b670b3b26332b0b430b230) = box11663_12_gram129_run32 :=
  run_from_eq row11663Orientation.signs 32 26 0x42a5a2544293a483a2839321432132b084b9b49892b6b28642a58231a490b430213021839041843140314321402132b084904210a0b890b680b6b2864293a2839382608281328231403193214321213084b992b642a54293a2832183a073603282b032b0b28092b682b670b3b26332b0b430b230 box11663_12_gram129_run0_eq (box11663_12_gram129_run32_eq)

def box11663_12_gram129 : Tree 12 := .close 58 0x42a5a2544293a483a2839321432132b084b9b49892b6b28642a58231a490b430213021839041843140314321402132b084904210a0b890b680b6b2864293a2839382608281328231403193214321213084b992b642a54293a2832183a073603282b032b0b28092b682b670b3b26332b0b430b230
private theorem box11663_12_gram129_checked : box11663_12_gram129.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram128_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram129_run (by decide +kernel)

private def box11663_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram128_right.bind (run row11663Orientation.signs 32 0x42a5a254a483a2734263439284b964b992b642a572b3a483a273b463432132b0b430213084b964b942a5a4832183a273b463b26343618431403132b0b43084b961b872b36493b463b263643281326132436182314031402132b0b4302130421061b8649342932183b2636432813261324361823140314321402132b02130421061b842932183b263643281326132436182314031432132b02130421061b892b642932183b26364328132613243618231403132b02130421092b64293b263726321636432436132b0b28061702130421064b9a3b893b861b8a3b763b792b6b27672b381b370b3429376b1403132b0b430b130))).map Grid.toRows)
private def box11663_12_gram130_run0 : Option (Grid 12) := box11663_12_gram130_run0Rows.map Grid.ofRows
private theorem box11663_12_gram130_run0_eq : (box11663_12_gram128_right.bind (run row11663Orientation.signs 32 0x42a5a254a483a2734263439284b964b992b642a572b3a483a273b463432132b0b430213084b964b942a5a4832183a273b463b26343618431403132b0b43084b961b872b36493b463b263643281326132436182314031402132b0b4302130421061b8649342932183b2636432813261324361823140314321402132b02130421061b842932183b263643281326132436182314031432132b02130421061b892b642932183b26364328132613243618231403132b02130421092b64293b263726321636432436132b0b28061702130421064b9a3b893b861b8a3b763b792b6b27672b381b370b3429376b1403132b0b430b130)) = box11663_12_gram130_run0 := by decide +kernel

private def box11663_12_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram130_run0.bind (run row11663Orientation.signs 32 0x42a5a254a483a2734263439284b964b992b642a572b3a483a273b463432132b0b430213084b964b942a5a4832183a273b463b26343618431403132b0b43084b961b872b36493b463b263643281326132436182314031402132b0b4302130421061b8649342932183b2636432813261324361823140314321402132b02130421061b842932183b263643281326132436182314031432132b02130421061b892b642932183b263643281326132436182314031))).map Grid.toRows)
private def box11663_12_gram130_run32 : Option (Grid 12) := box11663_12_gram130_run32Rows.map Grid.ofRows
private theorem box11663_12_gram130_run32_eq : (box11663_12_gram130_run0.bind (run row11663Orientation.signs 32 0x42a5a254a483a2734263439284b964b992b642a572b3a483a273b463432132b0b430213084b964b942a5a4832183a273b463b26343618431403132b0b43084b961b872b36493b463b263643281326132436182314031402132b0b4302130421061b8649342932183b2636432813261324361823140314321402132b02130421061b842932183b263643281326132436182314031432132b02130421061b892b642932183b263643281326132436182314031)) = box11663_12_gram130_run32 := by decide +kernel

private def box11663_12_gram130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram130_run32.bind (run row11663Orientation.signs 32 0x42a5a254a483a2734263439284b964b992b642a572b3a483a273b463432132b0b430213084b964b942a5a4832183a273b463b26343618431403132b0b43084b961b872b36493b463b263643281326132436182314031402132b0b4302130421061b8649342932183b2636432813261324361))).map Grid.toRows)
private def box11663_12_gram130_run64 : Option (Grid 12) := box11663_12_gram130_run64Rows.map Grid.ofRows
private theorem box11663_12_gram130_run64_eq : (box11663_12_gram130_run32.bind (run row11663Orientation.signs 32 0x42a5a254a483a2734263439284b964b992b642a572b3a483a273b463432132b0b430213084b964b942a5a4832183a273b463b26343618431403132b0b43084b961b872b36493b463b263643281326132436182314031402132b0b4302130421061b8649342932183b2636432813261324361)) = box11663_12_gram130_run64 := by decide +kernel

private def box11663_12_gram130_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram130_run64.bind (run row11663Orientation.signs 25 0x42a5a254a483a2734263439284b964b992b642a572b3a483a273b463432132b0b430213084b964b942a5a4832183a273b463))).map Grid.toRows)
private def box11663_12_gram130_run96 : Option (Grid 12) := box11663_12_gram130_run96Rows.map Grid.ofRows
private theorem box11663_12_gram130_run96_eq : (box11663_12_gram130_run64.bind (run row11663Orientation.signs 25 0x42a5a254a483a2734263439284b964b992b642a572b3a483a273b463432132b0b430213084b964b942a5a4832183a273b463)) = box11663_12_gram130_run96 := by decide +kernel

private theorem box11663_12_gram130_run : box11663_12_gram128_right.bind (run row11663Orientation.signs 121 0x42a5a254a483a2734263439284b964b992b642a572b3a483a273b463432132b0b430213084b964b942a5a4832183a273b463b26343618431403132b0b43084b961b872b36493b463b263643281326132436182314031402132b0b4302130421061b8649342932183b2636432813261324361823140314321402132b02130421061b842932183b263643281326132436182314031432132b02130421061b892b642932183b26364328132613243618231403132b02130421092b64293b263726321636432436132b0b28061702130421064b9a3b893b861b8a3b763b792b6b27672b381b370b3429376b1403132b0b430b130) = box11663_12_gram130_run96 :=
  run_from_eq row11663Orientation.signs 32 89 0x42a5a254a483a2734263439284b964b992b642a572b3a483a273b463432132b0b430213084b964b942a5a4832183a273b463b26343618431403132b0b43084b961b872b36493b463b263643281326132436182314031402132b0b4302130421061b8649342932183b2636432813261324361823140314321402132b02130421061b842932183b263643281326132436182314031432132b02130421061b892b642932183b26364328132613243618231403132b02130421092b64293b263726321636432436132b0b28061702130421064b9a3b893b861b8a3b763b792b6b27672b381b370b3429376b1403132b0b430b130 box11663_12_gram130_run0_eq (run_from_eq row11663Orientation.signs 32 57 0x42a5a254a483a2734263439284b964b992b642a572b3a483a273b463432132b0b430213084b964b942a5a4832183a273b463b26343618431403132b0b43084b961b872b36493b463b263643281326132436182314031402132b0b4302130421061b8649342932183b2636432813261324361823140314321402132b02130421061b842932183b263643281326132436182314031432132b02130421061b892b642932183b263643281326132436182314031 box11663_12_gram130_run32_eq (run_from_eq row11663Orientation.signs 32 25 0x42a5a254a483a2734263439284b964b992b642a572b3a483a273b463432132b0b430213084b964b942a5a4832183a273b463b26343618431403132b0b43084b961b872b36493b463b263643281326132436182314031402132b0b4302130421061b8649342932183b2636432813261324361 box11663_12_gram130_run64_eq (box11663_12_gram130_run96_eq)))

def box11663_12_gram130 : Tree 12 := .close 121 0x42a5a254a483a2734263439284b964b992b642a572b3a483a273b463432132b0b430213084b964b942a5a4832183a273b463b26343618431403132b0b43084b961b872b36493b463b263643281326132436182314031402132b0b4302130421061b8649342932183b2636432813261324361823140314321402132b02130421061b842932183b263643281326132436182314031432132b02130421061b892b642932183b26364328132613243618231403132b02130421092b64293b263726321636432436132b0b28061702130421064b9a3b893b861b8a3b763b792b6b27672b381b370b3429376b1403132b0b430b130
private theorem box11663_12_gram130_checked : box11663_12_gram130.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram128_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram130_run (by decide +kernel)

def box11663_12_gram128 : Tree 12 := .split 43 0x4361403164b9b4304361403164b9b430436182b0b26064b9b4304031436161b84391813091b860b8619880b691326132603276b072b032b0b2608130213060b892b680b632b0b26060b881b361b360b3603232b0b130 3 11 (106214206428787) box11663_12_gram129 box11663_12_gram130
private theorem box11663_12_gram128_checked : box11663_12_gram128.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram127_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram128_run box11663_12_gram128_left_eq box11663_12_gram128_right_eq box11663_12_gram129_checked box11663_12_gram130_checked

private def box11663_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram127_right.bind (run row11663Orientation.signs 18 0x318281328231213032102183213032b0b280b26060b882b681b360b3b263603232b0b230))).map Grid.toRows)
private def box11663_12_gram131_run0 : Option (Grid 12) := box11663_12_gram131_run0Rows.map Grid.ofRows
private theorem box11663_12_gram131_run0_eq : (box11663_12_gram127_right.bind (run row11663Orientation.signs 18 0x318281328231213032102183213032b0b280b26060b882b681b360b3b263603232b0b230)) = box11663_12_gram131_run0 := by decide +kernel

private theorem box11663_12_gram131_run : box11663_12_gram127_right.bind (run row11663Orientation.signs 18 0x318281328231213032102183213032b0b280b26060b882b681b360b3b263603232b0b230) = box11663_12_gram131_run0 :=
  box11663_12_gram131_run0_eq

def box11663_12_gram131 : Tree 12 := .close 18 0x318281328231213032102183213032b0b280b26060b882b681b360b3b263603232b0b230
private theorem box11663_12_gram131_checked : box11663_12_gram131.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram127_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram131_run (by decide +kernel)

def box11663_12_gram127 : Tree 12 := .split 4 0x64b996b8a3b893b8 0 11 (156244955919351) box11663_12_gram128 box11663_12_gram131
private theorem box11663_12_gram127_checked : box11663_12_gram127.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram123_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram127_run box11663_12_gram127_left_eq box11663_12_gram127_right_eq box11663_12_gram128_checked box11663_12_gram131_checked

def box11663_12_gram123 : Tree 12 := .split 3 0x63b770b3b130 8 11 (-92997719735622) box11663_12_gram124 box11663_12_gram127
private theorem box11663_12_gram123_checked : box11663_12_gram123.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram117_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram123_run box11663_12_gram123_left_eq box11663_12_gram123_right_eq box11663_12_gram124_checked box11663_12_gram127_checked

def box11663_12_gram117 : Tree 12 := .split 0 0x0 3 11 (94839057151026) box11663_12_gram118 box11663_12_gram123
private theorem box11663_12_gram117_checked : box11663_12_gram117.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram116_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram117_run box11663_12_gram117_left_eq box11663_12_gram117_right_eq box11663_12_gram118_checked box11663_12_gram123_checked

private theorem box11663_12_gram132_run : box11663_12_gram116_right.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram116_right :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram116_right

private def box11663_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram116_right 0 0 3 11 (94839057151026) false).map Grid.toRows)
private def box11663_12_gram132_left : Option (Grid 12) := box11663_12_gram132_leftRows.map Grid.ofRows
private theorem box11663_12_gram132_left_eq : splitChild? row11663Orientation.signs box11663_12_gram116_right 0 0 3 11 (94839057151026) false = box11663_12_gram132_left := by decide +kernel

private def box11663_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram116_right 0 0 3 11 (94839057151026) true).map Grid.toRows)
private def box11663_12_gram132_right : Option (Grid 12) := box11663_12_gram132_rightRows.map Grid.ofRows
private theorem box11663_12_gram132_right_eq : splitChild? row11663Orientation.signs box11663_12_gram116_right 0 0 3 11 (94839057151026) true = box11663_12_gram132_right := by decide +kernel

private def box11663_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram132_left.bind (run row11663Orientation.signs 6 0xb230213072b670b332b0b230))).map Grid.toRows)
private def box11663_12_gram133_run0 : Option (Grid 12) := box11663_12_gram133_run0Rows.map Grid.ofRows
private theorem box11663_12_gram133_run0_eq : (box11663_12_gram132_left.bind (run row11663Orientation.signs 6 0xb230213072b670b332b0b230)) = box11663_12_gram133_run0 := by decide +kernel

private theorem box11663_12_gram133_run : box11663_12_gram132_left.bind (run row11663Orientation.signs 6 0xb230213072b670b332b0b230) = box11663_12_gram133_run0 :=
  box11663_12_gram133_run0_eq

private def box11663_12_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram133_run0 0 0 8 11 (-92997719735622) false).map Grid.toRows)
private def box11663_12_gram133_left : Option (Grid 12) := box11663_12_gram133_leftRows.map Grid.ofRows
private theorem box11663_12_gram133_left_eq : splitChild? row11663Orientation.signs box11663_12_gram133_run0 0 0 8 11 (-92997719735622) false = box11663_12_gram133_left := by decide +kernel

private def box11663_12_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram133_run0 0 0 8 11 (-92997719735622) true).map Grid.toRows)
private def box11663_12_gram133_right : Option (Grid 12) := box11663_12_gram133_rightRows.map Grid.ofRows
private theorem box11663_12_gram133_right_eq : splitChild? row11663Orientation.signs box11663_12_gram133_run0 0 0 8 11 (-92997719735622) true = box11663_12_gram133_right := by decide +kernel

private def box11663_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram133_left.bind (run row11663Orientation.signs 2 0x82b687b3))).map Grid.toRows)
private def box11663_12_gram134_run0 : Option (Grid 12) := box11663_12_gram134_run0Rows.map Grid.ofRows
private theorem box11663_12_gram134_run0_eq : (box11663_12_gram133_left.bind (run row11663Orientation.signs 2 0x82b687b3)) = box11663_12_gram134_run0 := by decide +kernel

private theorem box11663_12_gram134_run : box11663_12_gram133_left.bind (run row11663Orientation.signs 2 0x82b687b3) = box11663_12_gram134_run0 :=
  box11663_12_gram134_run0_eq

private def box11663_12_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram134_run0 0 0 0 11 (191142018592210) false).map Grid.toRows)
private def box11663_12_gram134_left : Option (Grid 12) := box11663_12_gram134_leftRows.map Grid.ofRows
private theorem box11663_12_gram134_left_eq : splitChild? row11663Orientation.signs box11663_12_gram134_run0 0 0 0 11 (191142018592210) false = box11663_12_gram134_left := by decide +kernel

private def box11663_12_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram134_run0 0 0 0 11 (191142018592210) true).map Grid.toRows)
private def box11663_12_gram134_right : Option (Grid 12) := box11663_12_gram134_rightRows.map Grid.ofRows
private theorem box11663_12_gram134_right_eq : splitChild? row11663Orientation.signs box11663_12_gram134_run0 0 0 0 11 (191142018592210) true = box11663_12_gram134_right := by decide +kernel

private def box11663_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram134_left.bind (run row11663Orientation.signs 8 0x312032b62183b2638172873272b032b0))).map Grid.toRows)
private def box11663_12_gram135_run0 : Option (Grid 12) := box11663_12_gram135_run0Rows.map Grid.ofRows
private theorem box11663_12_gram135_run0_eq : (box11663_12_gram134_left.bind (run row11663Orientation.signs 8 0x312032b62183b2638172873272b032b0)) = box11663_12_gram135_run0 := by decide +kernel

private theorem box11663_12_gram135_run : box11663_12_gram134_left.bind (run row11663Orientation.signs 8 0x312032b62183b2638172873272b032b0) = box11663_12_gram135_run0 :=
  box11663_12_gram135_run0_eq

def box11663_12_gram135 : Tree 12 := .close 8 0x312032b62183b2638172873272b032b0
private theorem box11663_12_gram135_checked : box11663_12_gram135.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram134_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram135_run (by decide +kernel)

private def box11663_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram134_right.bind (run row11663Orientation.signs 7 0x312032b62183817272b032b0b230))).map Grid.toRows)
private def box11663_12_gram136_run0 : Option (Grid 12) := box11663_12_gram136_run0Rows.map Grid.ofRows
private theorem box11663_12_gram136_run0_eq : (box11663_12_gram134_right.bind (run row11663Orientation.signs 7 0x312032b62183817272b032b0b230)) = box11663_12_gram136_run0 := by decide +kernel

private theorem box11663_12_gram136_run : box11663_12_gram134_right.bind (run row11663Orientation.signs 7 0x312032b62183817272b032b0b230) = box11663_12_gram136_run0 :=
  box11663_12_gram136_run0_eq

def box11663_12_gram136 : Tree 12 := .close 7 0x312032b62183817272b032b0b230
private theorem box11663_12_gram136_checked : box11663_12_gram136.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram134_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram136_run (by decide +kernel)

def box11663_12_gram134 : Tree 12 := .split 2 0x82b687b3 0 11 (191142018592210) box11663_12_gram135 box11663_12_gram136
private theorem box11663_12_gram134_checked : box11663_12_gram134.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram133_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram134_run box11663_12_gram134_left_eq box11663_12_gram134_right_eq box11663_12_gram135_checked box11663_12_gram136_checked

private def box11663_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram133_right.bind (run row11663Orientation.signs 4 0xb32032b6b26363b8))).map Grid.toRows)
private def box11663_12_gram137_run0 : Option (Grid 12) := box11663_12_gram137_run0Rows.map Grid.ofRows
private theorem box11663_12_gram137_run0_eq : (box11663_12_gram133_right.bind (run row11663Orientation.signs 4 0xb32032b6b26363b8)) = box11663_12_gram137_run0 := by decide +kernel

private theorem box11663_12_gram137_run : box11663_12_gram133_right.bind (run row11663Orientation.signs 4 0xb32032b6b26363b8) = box11663_12_gram137_run0 :=
  box11663_12_gram137_run0_eq

def box11663_12_gram137 : Tree 12 := .close 4 0xb32032b6b26363b8
private theorem box11663_12_gram137_checked : box11663_12_gram137.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram133_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram137_run (by decide +kernel)

def box11663_12_gram133 : Tree 12 := .split 6 0xb230213072b670b332b0b230 8 11 (-92997719735622) box11663_12_gram134 box11663_12_gram137
private theorem box11663_12_gram133_checked : box11663_12_gram133.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram132_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram133_run box11663_12_gram133_left_eq box11663_12_gram133_right_eq box11663_12_gram134_checked box11663_12_gram137_checked

private def box11663_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram132_right.bind (run row11663Orientation.signs 6 0x32b0b230213063b732b0b130))).map Grid.toRows)
private def box11663_12_gram138_run0 : Option (Grid 12) := box11663_12_gram138_run0Rows.map Grid.ofRows
private theorem box11663_12_gram138_run0_eq : (box11663_12_gram132_right.bind (run row11663Orientation.signs 6 0x32b0b230213063b732b0b130)) = box11663_12_gram138_run0 := by decide +kernel

private theorem box11663_12_gram138_run : box11663_12_gram132_right.bind (run row11663Orientation.signs 6 0x32b0b230213063b732b0b130) = box11663_12_gram138_run0 :=
  box11663_12_gram138_run0_eq

private def box11663_12_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram138_run0 0 0 8 11 (-92997719735622) false).map Grid.toRows)
private def box11663_12_gram138_left : Option (Grid 12) := box11663_12_gram138_leftRows.map Grid.ofRows
private theorem box11663_12_gram138_left_eq : splitChild? row11663Orientation.signs box11663_12_gram138_run0 0 0 8 11 (-92997719735622) false = box11663_12_gram138_left := by decide +kernel

private def box11663_12_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram138_run0 0 0 8 11 (-92997719735622) true).map Grid.toRows)
private def box11663_12_gram138_right : Option (Grid 12) := box11663_12_gram138_rightRows.map Grid.ofRows
private theorem box11663_12_gram138_right_eq : splitChild? row11663Orientation.signs box11663_12_gram138_run0 0 0 8 11 (-92997719735622) true = box11663_12_gram138_right := by decide +kernel

private def box11663_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram138_left.bind (run row11663Orientation.signs 12 0x83212130321082b62183b263813221303210218382b681b3))).map Grid.toRows)
private def box11663_12_gram139_run0 : Option (Grid 12) := box11663_12_gram139_run0Rows.map Grid.ofRows
private theorem box11663_12_gram139_run0_eq : (box11663_12_gram138_left.bind (run row11663Orientation.signs 12 0x83212130321082b62183b263813221303210218382b681b3)) = box11663_12_gram139_run0 := by decide +kernel

private theorem box11663_12_gram139_run : box11663_12_gram138_left.bind (run row11663Orientation.signs 12 0x83212130321082b62183b263813221303210218382b681b3) = box11663_12_gram139_run0 :=
  box11663_12_gram139_run0_eq

def box11663_12_gram139 : Tree 12 := .close 12 0x83212130321082b62183b263813221303210218382b681b3
private theorem box11663_12_gram139_checked : box11663_12_gram139.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram138_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram139_run (by decide +kernel)

private theorem box11663_12_gram140_run : box11663_12_gram138_right.bind (run row11663Orientation.signs 0 0x0) = box11663_12_gram138_right :=
  run_from_zero row11663Orientation.signs 0 box11663_12_gram138_right

private def box11663_12_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram138_right 0 0 0 11 (191142018592210) false).map Grid.toRows)
private def box11663_12_gram140_left : Option (Grid 12) := box11663_12_gram140_leftRows.map Grid.ofRows
private theorem box11663_12_gram140_left_eq : splitChild? row11663Orientation.signs box11663_12_gram138_right 0 0 0 11 (191142018592210) false = box11663_12_gram140_left := by decide +kernel

private def box11663_12_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_12_gram138_right 0 0 0 11 (191142018592210) true).map Grid.toRows)
private def box11663_12_gram140_right : Option (Grid 12) := box11663_12_gram140_rightRows.map Grid.ofRows
private theorem box11663_12_gram140_right_eq : splitChild? row11663Orientation.signs box11663_12_gram138_right 0 0 0 11 (191142018592210) true = box11663_12_gram140_right := by decide +kernel

private def box11663_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram140_left.bind (run row11663Orientation.signs 16 0x832182b02130321082b62183813232b0b280b230213082b681b3b26332b0b130))).map Grid.toRows)
private def box11663_12_gram141_run0 : Option (Grid 12) := box11663_12_gram141_run0Rows.map Grid.ofRows
private theorem box11663_12_gram141_run0_eq : (box11663_12_gram140_left.bind (run row11663Orientation.signs 16 0x832182b02130321082b62183813232b0b280b230213082b681b3b26332b0b130)) = box11663_12_gram141_run0 := by decide +kernel

private theorem box11663_12_gram141_run : box11663_12_gram140_left.bind (run row11663Orientation.signs 16 0x832182b02130321082b62183813232b0b280b230213082b681b3b26332b0b130) = box11663_12_gram141_run0 :=
  box11663_12_gram141_run0_eq

def box11663_12_gram141 : Tree 12 := .close 16 0x832182b02130321082b62183813232b0b280b230213082b681b3b26332b0b130
private theorem box11663_12_gram141_checked : box11663_12_gram141.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram140_left = true :=
  Tree.checkToFrom_close_eq box11663_12_gram141_run (by decide +kernel)

private def box11663_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram140_right.bind (run row11663Orientation.signs 17 0x321032b772b621838172873272b132b0b280b230213021b882b6b26332b0b230b130))).map Grid.toRows)
private def box11663_12_gram142_run0 : Option (Grid 12) := box11663_12_gram142_run0Rows.map Grid.ofRows
private theorem box11663_12_gram142_run0_eq : (box11663_12_gram140_right.bind (run row11663Orientation.signs 17 0x321032b772b621838172873272b132b0b280b230213021b882b6b26332b0b230b130)) = box11663_12_gram142_run0 := by decide +kernel

private theorem box11663_12_gram142_run : box11663_12_gram140_right.bind (run row11663Orientation.signs 17 0x321032b772b621838172873272b132b0b280b230213021b882b6b26332b0b230b130) = box11663_12_gram142_run0 :=
  box11663_12_gram142_run0_eq

def box11663_12_gram142 : Tree 12 := .close 17 0x321032b772b621838172873272b132b0b280b230213021b882b6b26332b0b230b130
private theorem box11663_12_gram142_checked : box11663_12_gram142.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram140_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram142_run (by decide +kernel)

def box11663_12_gram140 : Tree 12 := .split 0 0x0 0 11 (191142018592210) box11663_12_gram141 box11663_12_gram142
private theorem box11663_12_gram140_checked : box11663_12_gram140.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram138_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram140_run box11663_12_gram140_left_eq box11663_12_gram140_right_eq box11663_12_gram141_checked box11663_12_gram142_checked

def box11663_12_gram138 : Tree 12 := .split 6 0x32b0b230213063b732b0b130 8 11 (-92997719735622) box11663_12_gram139 box11663_12_gram140
private theorem box11663_12_gram138_checked : box11663_12_gram138.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram132_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram138_run box11663_12_gram138_left_eq box11663_12_gram138_right_eq box11663_12_gram139_checked box11663_12_gram140_checked

def box11663_12_gram132 : Tree 12 := .split 0 0x0 3 11 (94839057151026) box11663_12_gram133 box11663_12_gram138
private theorem box11663_12_gram132_checked : box11663_12_gram132.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram116_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram132_run box11663_12_gram132_left_eq box11663_12_gram132_right_eq box11663_12_gram133_checked box11663_12_gram138_checked

def box11663_12_gram116 : Tree 12 := .split 1 0x82b6 0 11 (173693487255781) box11663_12_gram117 box11663_12_gram132
private theorem box11663_12_gram116_checked : box11663_12_gram116.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram115_left = true :=
  Tree.checkToFrom_split_eq box11663_12_gram116_run box11663_12_gram116_left_eq box11663_12_gram116_right_eq box11663_12_gram117_checked box11663_12_gram132_checked

private def box11663_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_12_gram115_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8))).map Grid.toRows)
private def box11663_12_gram143_run0 : Option (Grid 12) := box11663_12_gram143_run0Rows.map Grid.ofRows
private theorem box11663_12_gram143_run0_eq : (box11663_12_gram115_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8)) = box11663_12_gram143_run0 := by decide +kernel

private theorem box11663_12_gram143_run : box11663_12_gram115_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8) = box11663_12_gram143_run0 :=
  box11663_12_gram143_run0_eq

def box11663_12_gram143 : Tree 12 := .close 4 0x86b996b8b89696b8
private theorem box11663_12_gram143_checked : box11663_12_gram143.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram115_right = true :=
  Tree.checkToFrom_close_eq box11663_12_gram143_run (by decide +kernel)

def box11663_12_gram115 : Tree 12 := .split 0 0x0 8 11 (-70861200318567) box11663_12_gram116 box11663_12_gram143
private theorem box11663_12_gram115_checked : box11663_12_gram115.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram109_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram115_run box11663_12_gram115_left_eq box11663_12_gram115_right_eq box11663_12_gram116_checked box11663_12_gram143_checked

def box11663_12_gram109 : Tree 12 := .split 1 0xb230 3 11 (72088758595503) box11663_12_gram110 box11663_12_gram115
theorem box11663_12_gram109_checked : box11663_12_gram109.checkToFrom row11663Orientation.signs (fun _ => false) box11663_12_gram53_right = true :=
  Tree.checkToFrom_split_eq box11663_12_gram109_run box11663_12_gram109_left_eq box11663_12_gram109_right_eq box11663_12_gram110_checked box11663_12_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
