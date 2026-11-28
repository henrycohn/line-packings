module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box13.Bounds

/-! # Gram checks for row 11663 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram51_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_13_gram115_run0 : Option (Grid 12) := box11663_13_gram115_run0Rows.map Grid.ofRows
private theorem box11663_13_gram115_run0_eq : (box11663_13_gram51_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_13_gram115_run0 := by decide +kernel

private theorem box11663_13_gram115_run : box11663_13_gram51_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_13_gram115_run0 :=
  box11663_13_gram115_run0_eq

private def box11663_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram115_run0 0 0 3 11 (73001715535639) false).map Grid.toRows)
private def box11663_13_gram115_left : Option (Grid 12) := box11663_13_gram115_leftRows.map Grid.ofRows
private theorem box11663_13_gram115_left_eq : splitChild? row11663Orientation.signs box11663_13_gram115_run0 0 0 3 11 (73001715535639) false = box11663_13_gram115_left := by decide +kernel

private def box11663_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram115_run0 0 0 3 11 (73001715535639) true).map Grid.toRows)
private def box11663_13_gram115_right : Option (Grid 12) := box11663_13_gram115_rightRows.map Grid.ofRows
private theorem box11663_13_gram115_right_eq : splitChild? row11663Orientation.signs box11663_13_gram115_run0 0 0 3 11 (73001715535639) true = box11663_13_gram115_right := by decide +kernel

private def box11663_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram115_left.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_13_gram116_run0 : Option (Grid 12) := box11663_13_gram116_run0Rows.map Grid.ofRows
private theorem box11663_13_gram116_run0_eq : (box11663_13_gram115_left.bind (run row11663Orientation.signs 1 0xb230)) = box11663_13_gram116_run0 := by decide +kernel

private theorem box11663_13_gram116_run : box11663_13_gram115_left.bind (run row11663Orientation.signs 1 0xb230) = box11663_13_gram116_run0 :=
  box11663_13_gram116_run0_eq

private def box11663_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram116_run0 0 0 8 11 (-71446237879839) false).map Grid.toRows)
private def box11663_13_gram116_left : Option (Grid 12) := box11663_13_gram116_leftRows.map Grid.ofRows
private theorem box11663_13_gram116_left_eq : splitChild? row11663Orientation.signs box11663_13_gram116_run0 0 0 8 11 (-71446237879839) false = box11663_13_gram116_left := by decide +kernel

private def box11663_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram116_run0 0 0 8 11 (-71446237879839) true).map Grid.toRows)
private def box11663_13_gram116_right : Option (Grid 12) := box11663_13_gram116_rightRows.map Grid.ofRows
private theorem box11663_13_gram116_right_eq : splitChild? row11663Orientation.signs box11663_13_gram116_run0 0 0 8 11 (-71446237879839) true = box11663_13_gram116_right := by decide +kernel

private theorem box11663_13_gram117_run : box11663_13_gram116_left.bind (run row11663Orientation.signs 0 0x0) = box11663_13_gram116_left :=
  run_from_zero row11663Orientation.signs 0 box11663_13_gram116_left

private def box11663_13_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram116_left 0 0 0 11 (174481804124895) false).map Grid.toRows)
private def box11663_13_gram117_left : Option (Grid 12) := box11663_13_gram117_leftRows.map Grid.ofRows
private theorem box11663_13_gram117_left_eq : splitChild? row11663Orientation.signs box11663_13_gram116_left 0 0 0 11 (174481804124895) false = box11663_13_gram117_left := by decide +kernel

private def box11663_13_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram116_left 0 0 0 11 (174481804124895) true).map Grid.toRows)
private def box11663_13_gram117_right : Option (Grid 12) := box11663_13_gram117_rightRows.map Grid.ofRows
private theorem box11663_13_gram117_right_eq : splitChild? row11663Orientation.signs box11663_13_gram116_left 0 0 0 11 (174481804124895) true = box11663_13_gram117_right := by decide +kernel

private def box11663_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram117_left.bind (run row11663Orientation.signs 25 0xb32032b6b26332b0b230b32032b6b263b23032b0b230b26332b0b230b26332b0b230b26332b0b230b26332b0b230b26332b0))).map Grid.toRows)
private def box11663_13_gram118_run0 : Option (Grid 12) := box11663_13_gram118_run0Rows.map Grid.ofRows
private theorem box11663_13_gram118_run0_eq : (box11663_13_gram117_left.bind (run row11663Orientation.signs 25 0xb32032b6b26332b0b230b32032b6b263b23032b0b230b26332b0b230b26332b0b230b26332b0b230b26332b0b230b26332b0)) = box11663_13_gram118_run0 := by decide +kernel

private theorem box11663_13_gram118_run : box11663_13_gram117_left.bind (run row11663Orientation.signs 25 0xb32032b6b26332b0b230b32032b6b263b23032b0b230b26332b0b230b26332b0b230b26332b0b230b26332b0b230b26332b0) = box11663_13_gram118_run0 :=
  box11663_13_gram118_run0_eq

def box11663_13_gram118 : Tree 12 := .close 25 0xb32032b6b26332b0b230b32032b6b263b23032b0b230b26332b0b230b26332b0b230b26332b0b230b26332b0b230b26332b0
private theorem box11663_13_gram118_checked : box11663_13_gram118.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram117_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram118_run (by decide +kernel)

private def box11663_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram117_right.bind (run row11663Orientation.signs 3 0xb32032b6b230))).map Grid.toRows)
private def box11663_13_gram119_run0 : Option (Grid 12) := box11663_13_gram119_run0Rows.map Grid.ofRows
private theorem box11663_13_gram119_run0_eq : (box11663_13_gram117_right.bind (run row11663Orientation.signs 3 0xb32032b6b230)) = box11663_13_gram119_run0 := by decide +kernel

private theorem box11663_13_gram119_run : box11663_13_gram117_right.bind (run row11663Orientation.signs 3 0xb32032b6b230) = box11663_13_gram119_run0 :=
  box11663_13_gram119_run0_eq

def box11663_13_gram119 : Tree 12 := .close 3 0xb32032b6b230
private theorem box11663_13_gram119_checked : box11663_13_gram119.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram117_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram119_run (by decide +kernel)

def box11663_13_gram117 : Tree 12 := .split 0 0x0 0 11 (174481804124895) box11663_13_gram118 box11663_13_gram119
private theorem box11663_13_gram117_checked : box11663_13_gram117.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram116_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram117_run box11663_13_gram117_left_eq box11663_13_gram117_right_eq box11663_13_gram118_checked box11663_13_gram119_checked

private def box11663_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram116_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8))).map Grid.toRows)
private def box11663_13_gram120_run0 : Option (Grid 12) := box11663_13_gram120_run0Rows.map Grid.ofRows
private theorem box11663_13_gram120_run0_eq : (box11663_13_gram116_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8)) = box11663_13_gram120_run0 := by decide +kernel

private theorem box11663_13_gram120_run : box11663_13_gram116_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8) = box11663_13_gram120_run0 :=
  box11663_13_gram120_run0_eq

def box11663_13_gram120 : Tree 12 := .close 4 0x86b996b8b89696b8
private theorem box11663_13_gram120_checked : box11663_13_gram120.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram116_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram120_run (by decide +kernel)

def box11663_13_gram116 : Tree 12 := .split 1 0xb230 8 11 (-71446237879839) box11663_13_gram117 box11663_13_gram120
private theorem box11663_13_gram116_checked : box11663_13_gram116.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram115_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram116_run box11663_13_gram116_left_eq box11663_13_gram116_right_eq box11663_13_gram117_checked box11663_13_gram120_checked

private theorem box11663_13_gram121_run : box11663_13_gram115_right.bind (run row11663Orientation.signs 0 0x0) = box11663_13_gram115_right :=
  run_from_zero row11663Orientation.signs 0 box11663_13_gram115_right

private def box11663_13_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram115_right 0 0 8 11 (-71446237879839) false).map Grid.toRows)
private def box11663_13_gram121_left : Option (Grid 12) := box11663_13_gram121_leftRows.map Grid.ofRows
private theorem box11663_13_gram121_left_eq : splitChild? row11663Orientation.signs box11663_13_gram115_right 0 0 8 11 (-71446237879839) false = box11663_13_gram121_left := by decide +kernel

private def box11663_13_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram115_right 0 0 8 11 (-71446237879839) true).map Grid.toRows)
private def box11663_13_gram121_right : Option (Grid 12) := box11663_13_gram121_rightRows.map Grid.ofRows
private theorem box11663_13_gram121_right_eq : splitChild? row11663Orientation.signs box11663_13_gram115_right 0 0 8 11 (-71446237879839) true = box11663_13_gram121_right := by decide +kernel

private theorem box11663_13_gram122_run : box11663_13_gram121_left.bind (run row11663Orientation.signs 0 0x0) = box11663_13_gram121_left :=
  run_from_zero row11663Orientation.signs 0 box11663_13_gram121_left

private def box11663_13_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram121_left 0 0 0 11 (174481804124895) false).map Grid.toRows)
private def box11663_13_gram122_left : Option (Grid 12) := box11663_13_gram122_leftRows.map Grid.ofRows
private theorem box11663_13_gram122_left_eq : splitChild? row11663Orientation.signs box11663_13_gram121_left 0 0 0 11 (174481804124895) false = box11663_13_gram122_left := by decide +kernel

private def box11663_13_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram121_left 0 0 0 11 (174481804124895) true).map Grid.toRows)
private def box11663_13_gram122_right : Option (Grid 12) := box11663_13_gram122_rightRows.map Grid.ofRows
private theorem box11663_13_gram122_right_eq : splitChild? row11663Orientation.signs box11663_13_gram121_left 0 0 0 11 (174481804124895) true = box11663_13_gram122_right := by decide +kernel

private theorem box11663_13_gram123_run : box11663_13_gram122_left.bind (run row11663Orientation.signs 0 0x0) = box11663_13_gram122_left :=
  run_from_zero row11663Orientation.signs 0 box11663_13_gram122_left

private def box11663_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram122_left 0 0 3 11 (95661427252294) false).map Grid.toRows)
private def box11663_13_gram123_left : Option (Grid 12) := box11663_13_gram123_leftRows.map Grid.ofRows
private theorem box11663_13_gram123_left_eq : splitChild? row11663Orientation.signs box11663_13_gram122_left 0 0 3 11 (95661427252294) false = box11663_13_gram123_left := by decide +kernel

private def box11663_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram122_left 0 0 3 11 (95661427252294) true).map Grid.toRows)
private def box11663_13_gram123_right : Option (Grid 12) := box11663_13_gram123_rightRows.map Grid.ofRows
private theorem box11663_13_gram123_right_eq : splitChild? row11663Orientation.signs box11663_13_gram122_left 0 0 3 11 (95661427252294) true = box11663_13_gram123_right := by decide +kernel

private def box11663_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram123_left.bind (run row11663Orientation.signs 6 0xb26332b0b26332b0b230b130))).map Grid.toRows)
private def box11663_13_gram124_run0 : Option (Grid 12) := box11663_13_gram124_run0Rows.map Grid.ofRows
private theorem box11663_13_gram124_run0_eq : (box11663_13_gram123_left.bind (run row11663Orientation.signs 6 0xb26332b0b26332b0b230b130)) = box11663_13_gram124_run0 := by decide +kernel

private theorem box11663_13_gram124_run : box11663_13_gram123_left.bind (run row11663Orientation.signs 6 0xb26332b0b26332b0b230b130) = box11663_13_gram124_run0 :=
  box11663_13_gram124_run0_eq

private def box11663_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram124_run0 0 0 8 11 (-93328210768595) false).map Grid.toRows)
private def box11663_13_gram124_left : Option (Grid 12) := box11663_13_gram124_leftRows.map Grid.ofRows
private theorem box11663_13_gram124_left_eq : splitChild? row11663Orientation.signs box11663_13_gram124_run0 0 0 8 11 (-93328210768595) false = box11663_13_gram124_left := by decide +kernel

private def box11663_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram124_run0 0 0 8 11 (-93328210768595) true).map Grid.toRows)
private def box11663_13_gram124_right : Option (Grid 12) := box11663_13_gram124_rightRows.map Grid.ofRows
private theorem box11663_13_gram124_right_eq : splitChild? row11663Orientation.signs box11663_13_gram124_run0 0 0 8 11 (-93328210768595) true = box11663_13_gram124_right := by decide +kernel

private def box11663_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram124_left.bind (run row11663Orientation.signs 14 0x823121303210218321303210218332b0213082b681b3b26332b0b230))).map Grid.toRows)
private def box11663_13_gram125_run0 : Option (Grid 12) := box11663_13_gram125_run0Rows.map Grid.ofRows
private theorem box11663_13_gram125_run0_eq : (box11663_13_gram124_left.bind (run row11663Orientation.signs 14 0x823121303210218321303210218332b0213082b681b3b26332b0b230)) = box11663_13_gram125_run0 := by decide +kernel

private theorem box11663_13_gram125_run : box11663_13_gram124_left.bind (run row11663Orientation.signs 14 0x823121303210218321303210218332b0213082b681b3b26332b0b230) = box11663_13_gram125_run0 :=
  box11663_13_gram125_run0_eq

def box11663_13_gram125 : Tree 12 := .close 14 0x823121303210218321303210218332b0213082b681b3b26332b0b230
private theorem box11663_13_gram125_checked : box11663_13_gram125.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram124_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram125_run (by decide +kernel)

private def box11663_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram124_right.bind (run row11663Orientation.signs 2 0x82b6b230))).map Grid.toRows)
private def box11663_13_gram126_run0 : Option (Grid 12) := box11663_13_gram126_run0Rows.map Grid.ofRows
private theorem box11663_13_gram126_run0_eq : (box11663_13_gram124_right.bind (run row11663Orientation.signs 2 0x82b6b230)) = box11663_13_gram126_run0 := by decide +kernel

private theorem box11663_13_gram126_run : box11663_13_gram124_right.bind (run row11663Orientation.signs 2 0x82b6b230) = box11663_13_gram126_run0 :=
  box11663_13_gram126_run0_eq

private def box11663_13_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram126_run0 0 0 0 11 (157242713269556) false).map Grid.toRows)
private def box11663_13_gram126_left : Option (Grid 12) := box11663_13_gram126_leftRows.map Grid.ofRows
private theorem box11663_13_gram126_left_eq : splitChild? row11663Orientation.signs box11663_13_gram126_run0 0 0 0 11 (157242713269556) false = box11663_13_gram126_left := by decide +kernel

private def box11663_13_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram126_run0 0 0 0 11 (157242713269556) true).map Grid.toRows)
private def box11663_13_gram126_right : Option (Grid 12) := box11663_13_gram126_rightRows.map Grid.ofRows
private theorem box11663_13_gram126_right_eq : splitChild? row11663Orientation.signs box11663_13_gram126_run0 0 0 0 11 (157242713269556) true = box11663_13_gram126_right := by decide +kernel

private def box11663_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram126_left.bind (run row11663Orientation.signs 21 0x312032b882b6b2832183b832813282b032b0b2302130b32082b6b28382b032b0b280b23081b3b26332b0))).map Grid.toRows)
private def box11663_13_gram127_run0 : Option (Grid 12) := box11663_13_gram127_run0Rows.map Grid.ofRows
private theorem box11663_13_gram127_run0_eq : (box11663_13_gram126_left.bind (run row11663Orientation.signs 21 0x312032b882b6b2832183b832813282b032b0b2302130b32082b6b28382b032b0b280b23081b3b26332b0)) = box11663_13_gram127_run0 := by decide +kernel

private theorem box11663_13_gram127_run : box11663_13_gram126_left.bind (run row11663Orientation.signs 21 0x312032b882b6b2832183b832813282b032b0b2302130b32082b6b28382b032b0b280b23081b3b26332b0) = box11663_13_gram127_run0 :=
  box11663_13_gram127_run0_eq

def box11663_13_gram127 : Tree 12 := .close 21 0x312032b882b6b2832183b832813282b032b0b2302130b32082b6b28382b032b0b280b23081b3b26332b0
private theorem box11663_13_gram127_checked : box11663_13_gram127.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram126_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram127_run (by decide +kernel)

private def box11663_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram126_right.bind (run row11663Orientation.signs 12 0x312032b821b882b6b28682b381b3b26382b032b0b230b130))).map Grid.toRows)
private def box11663_13_gram128_run0 : Option (Grid 12) := box11663_13_gram128_run0Rows.map Grid.ofRows
private theorem box11663_13_gram128_run0_eq : (box11663_13_gram126_right.bind (run row11663Orientation.signs 12 0x312032b821b882b6b28682b381b3b26382b032b0b230b130)) = box11663_13_gram128_run0 := by decide +kernel

private theorem box11663_13_gram128_run : box11663_13_gram126_right.bind (run row11663Orientation.signs 12 0x312032b821b882b6b28682b381b3b26382b032b0b230b130) = box11663_13_gram128_run0 :=
  box11663_13_gram128_run0_eq

def box11663_13_gram128 : Tree 12 := .close 12 0x312032b821b882b6b28682b381b3b26382b032b0b230b130
private theorem box11663_13_gram128_checked : box11663_13_gram128.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram126_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram128_run (by decide +kernel)

def box11663_13_gram126 : Tree 12 := .split 2 0x82b6b230 0 11 (157242713269556) box11663_13_gram127 box11663_13_gram128
private theorem box11663_13_gram126_checked : box11663_13_gram126.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram124_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram126_run box11663_13_gram126_left_eq box11663_13_gram126_right_eq box11663_13_gram127_checked box11663_13_gram128_checked

def box11663_13_gram124 : Tree 12 := .split 6 0xb26332b0b26332b0b230b130 8 11 (-93328210768595) box11663_13_gram125 box11663_13_gram126
private theorem box11663_13_gram124_checked : box11663_13_gram124.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram123_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram124_run box11663_13_gram124_left_eq box11663_13_gram124_right_eq box11663_13_gram125_checked box11663_13_gram126_checked

private def box11663_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram123_right.bind (run row11663Orientation.signs 6 0x63b776b370b3603232b0b130))).map Grid.toRows)
private def box11663_13_gram129_run0 : Option (Grid 12) := box11663_13_gram129_run0Rows.map Grid.ofRows
private theorem box11663_13_gram129_run0_eq : (box11663_13_gram123_right.bind (run row11663Orientation.signs 6 0x63b776b370b3603232b0b130)) = box11663_13_gram129_run0 := by decide +kernel

private theorem box11663_13_gram129_run : box11663_13_gram123_right.bind (run row11663Orientation.signs 6 0x63b776b370b3603232b0b130) = box11663_13_gram129_run0 :=
  box11663_13_gram129_run0_eq

private def box11663_13_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram129_run0 0 0 8 11 (-93328210768595) false).map Grid.toRows)
private def box11663_13_gram129_left : Option (Grid 12) := box11663_13_gram129_leftRows.map Grid.ofRows
private theorem box11663_13_gram129_left_eq : splitChild? row11663Orientation.signs box11663_13_gram129_run0 0 0 8 11 (-93328210768595) false = box11663_13_gram129_left := by decide +kernel

private def box11663_13_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram129_run0 0 0 8 11 (-93328210768595) true).map Grid.toRows)
private def box11663_13_gram129_right : Option (Grid 12) := box11663_13_gram129_rightRows.map Grid.ofRows
private theorem box11663_13_gram129_right_eq : splitChild? row11663Orientation.signs box11663_13_gram129_run0 0 0 8 11 (-93328210768595) true = box11663_13_gram129_right := by decide +kernel

private def box11663_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram129_left.bind (run row11663Orientation.signs 16 0x60b8609891ba90ba92b690b6a183ba73a073807396b8a3b893b882b687b381b3))).map Grid.toRows)
private def box11663_13_gram130_run0 : Option (Grid 12) := box11663_13_gram130_run0Rows.map Grid.ofRows
private theorem box11663_13_gram130_run0_eq : (box11663_13_gram129_left.bind (run row11663Orientation.signs 16 0x60b8609891ba90ba92b690b6a183ba73a073807396b8a3b893b882b687b381b3)) = box11663_13_gram130_run0 := by decide +kernel

private theorem box11663_13_gram130_run : box11663_13_gram129_left.bind (run row11663Orientation.signs 16 0x60b8609891ba90ba92b690b6a183ba73a073807396b8a3b893b882b687b381b3) = box11663_13_gram130_run0 :=
  box11663_13_gram130_run0_eq

private def box11663_13_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram130_run0 0 0 0 11 (157242713269556) false).map Grid.toRows)
private def box11663_13_gram130_left : Option (Grid 12) := box11663_13_gram130_leftRows.map Grid.ofRows
private theorem box11663_13_gram130_left_eq : splitChild? row11663Orientation.signs box11663_13_gram130_run0 0 0 0 11 (157242713269556) false = box11663_13_gram130_left := by decide +kernel

private def box11663_13_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram130_run0 0 0 0 11 (157242713269556) true).map Grid.toRows)
private def box11663_13_gram130_right : Option (Grid 12) := box11663_13_gram130_rightRows.map Grid.ofRows
private theorem box11663_13_gram130_right_eq : splitChild? row11663Orientation.signs box11663_13_gram130_run0 0 0 0 11 (157242713269556) true = box11663_13_gram130_right := by decide +kernel

private def box11663_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram130_left.bind (run row11663Orientation.signs 32 0xa254a2934293a48343929382a4529241823193214321849021304210321090b892b680b6b2864293a283218390439382608282314031932143212130321092b642a54293a2832183926360324391823132b0b280b260213091b860b881b3218332b0b260b130))).map Grid.toRows)
private def box11663_13_gram131_run0 : Option (Grid 12) := box11663_13_gram131_run0Rows.map Grid.ofRows
private theorem box11663_13_gram131_run0_eq : (box11663_13_gram130_left.bind (run row11663Orientation.signs 32 0xa254a2934293a48343929382a4529241823193214321849021304210321090b892b680b6b2864293a283218390439382608282314031932143212130321092b642a54293a2832183926360324391823132b0b280b260213091b860b881b3218332b0b260b130)) = box11663_13_gram131_run0 := by decide +kernel

private def box11663_13_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram131_run0.bind (run row11663Orientation.signs 19 0xa254a2934293a48343929382a4529241823193214321849021304210321090b892b680b6b286))).map Grid.toRows)
private def box11663_13_gram131_run32 : Option (Grid 12) := box11663_13_gram131_run32Rows.map Grid.ofRows
private theorem box11663_13_gram131_run32_eq : (box11663_13_gram131_run0.bind (run row11663Orientation.signs 19 0xa254a2934293a48343929382a4529241823193214321849021304210321090b892b680b6b286)) = box11663_13_gram131_run32 := by decide +kernel

private theorem box11663_13_gram131_run : box11663_13_gram130_left.bind (run row11663Orientation.signs 51 0xa254a2934293a48343929382a4529241823193214321849021304210321090b892b680b6b2864293a283218390439382608282314031932143212130321092b642a54293a2832183926360324391823132b0b280b260213091b860b881b3218332b0b260b130) = box11663_13_gram131_run32 :=
  run_from_eq row11663Orientation.signs 32 19 0xa254a2934293a48343929382a4529241823193214321849021304210321090b892b680b6b2864293a283218390439382608282314031932143212130321092b642a54293a2832183926360324391823132b0b280b260213091b860b881b3218332b0b260b130 box11663_13_gram131_run0_eq (box11663_13_gram131_run32_eq)

def box11663_13_gram131 : Tree 12 := .close 51 0xa254a2934293a48343929382a4529241823193214321849021304210321090b892b680b6b2864293a283218390439382608282314031932143212130321092b642a54293a2832183926360324391823132b0b280b260213091b860b881b3218332b0b260b130
private theorem box11663_13_gram131_checked : box11663_13_gram131.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram130_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram131_run (by decide +kernel)

private def box11663_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram130_right.bind (run row11663Orientation.signs 8 0x3120218332b0b28082b6b26332b0b230))).map Grid.toRows)
private def box11663_13_gram132_run0 : Option (Grid 12) := box11663_13_gram132_run0Rows.map Grid.ofRows
private theorem box11663_13_gram132_run0_eq : (box11663_13_gram130_right.bind (run row11663Orientation.signs 8 0x3120218332b0b28082b6b26332b0b230)) = box11663_13_gram132_run0 := by decide +kernel

private theorem box11663_13_gram132_run : box11663_13_gram130_right.bind (run row11663Orientation.signs 8 0x3120218332b0b28082b6b26332b0b230) = box11663_13_gram132_run0 :=
  box11663_13_gram132_run0_eq

def box11663_13_gram132 : Tree 12 := .close 8 0x3120218332b0b28082b6b26332b0b230
private theorem box11663_13_gram132_checked : box11663_13_gram132.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram130_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram132_run (by decide +kernel)

def box11663_13_gram130 : Tree 12 := .split 16 0x60b8609891ba90ba92b690b6a183ba73a073807396b8a3b893b882b687b381b3 0 11 (157242713269556) box11663_13_gram131 box11663_13_gram132
private theorem box11663_13_gram130_checked : box11663_13_gram130.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram129_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram130_run box11663_13_gram130_left_eq box11663_13_gram130_right_eq box11663_13_gram131_checked box11663_13_gram132_checked

private def box11663_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram129_right.bind (run row11663Orientation.signs 4 0x64b996b8a3b893b8))).map Grid.toRows)
private def box11663_13_gram133_run0 : Option (Grid 12) := box11663_13_gram133_run0Rows.map Grid.ofRows
private theorem box11663_13_gram133_run0_eq : (box11663_13_gram129_right.bind (run row11663Orientation.signs 4 0x64b996b8a3b893b8)) = box11663_13_gram133_run0 := by decide +kernel

private theorem box11663_13_gram133_run : box11663_13_gram129_right.bind (run row11663Orientation.signs 4 0x64b996b8a3b893b8) = box11663_13_gram133_run0 :=
  box11663_13_gram133_run0_eq

private def box11663_13_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram133_run0 0 0 0 11 (157242713269556) false).map Grid.toRows)
private def box11663_13_gram133_left : Option (Grid 12) := box11663_13_gram133_leftRows.map Grid.ofRows
private theorem box11663_13_gram133_left_eq : splitChild? row11663Orientation.signs box11663_13_gram133_run0 0 0 0 11 (157242713269556) false = box11663_13_gram133_left := by decide +kernel

private def box11663_13_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram133_run0 0 0 0 11 (157242713269556) true).map Grid.toRows)
private def box11663_13_gram133_right : Option (Grid 12) := box11663_13_gram133_rightRows.map Grid.ofRows
private theorem box11663_13_gram133_right_eq : splitChild? row11663Orientation.signs box11663_13_gram133_run0 0 0 0 11 (157242713269556) true = box11663_13_gram133_right := by decide +kernel

private def box11663_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram133_left.bind (run row11663Orientation.signs 32 0x4361403164b94361b43064b94361b43064b94031b430436164b9b4304031436161b861984391b260813091b880b691326132603272b032b0b2608130213060b892b680b6603232b06170b26060b8619860b781b3603232b0b130))).map Grid.toRows)
private def box11663_13_gram134_run0 : Option (Grid 12) := box11663_13_gram134_run0Rows.map Grid.ofRows
private theorem box11663_13_gram134_run0_eq : (box11663_13_gram133_left.bind (run row11663Orientation.signs 32 0x4361403164b94361b43064b94361b43064b94031b430436164b9b4304031436161b861984391b260813091b880b691326132603272b032b0b2608130213060b892b680b6603232b06170b26060b8619860b781b3603232b0b130)) = box11663_13_gram134_run0 := by decide +kernel

private def box11663_13_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram134_run0.bind (run row11663Orientation.signs 13 0x4361403164b94361b43064b94361b43064b94031b430436164b9))).map Grid.toRows)
private def box11663_13_gram134_run32 : Option (Grid 12) := box11663_13_gram134_run32Rows.map Grid.ofRows
private theorem box11663_13_gram134_run32_eq : (box11663_13_gram134_run0.bind (run row11663Orientation.signs 13 0x4361403164b94361b43064b94361b43064b94031b430436164b9)) = box11663_13_gram134_run32 := by decide +kernel

private theorem box11663_13_gram134_run : box11663_13_gram133_left.bind (run row11663Orientation.signs 45 0x4361403164b94361b43064b94361b43064b94031b430436164b9b4304031436161b861984391b260813091b880b691326132603272b032b0b2608130213060b892b680b6603232b06170b26060b8619860b781b3603232b0b130) = box11663_13_gram134_run32 :=
  run_from_eq row11663Orientation.signs 32 13 0x4361403164b94361b43064b94361b43064b94031b430436164b9b4304031436161b861984391b260813091b880b691326132603272b032b0b2608130213060b892b680b6603232b06170b26060b8619860b781b3603232b0b130 box11663_13_gram134_run0_eq (box11663_13_gram134_run32_eq)

private def box11663_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram134_run32 0 0 3 11 (106991283110622) false).map Grid.toRows)
private def box11663_13_gram134_left : Option (Grid 12) := box11663_13_gram134_leftRows.map Grid.ofRows
private theorem box11663_13_gram134_left_eq : splitChild? row11663Orientation.signs box11663_13_gram134_run32 0 0 3 11 (106991283110622) false = box11663_13_gram134_left := by decide +kernel

private def box11663_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram134_run32 0 0 3 11 (106991283110622) true).map Grid.toRows)
private def box11663_13_gram134_right : Option (Grid 12) := box11663_13_gram134_rightRows.map Grid.ofRows
private theorem box11663_13_gram134_right_eq : splitChild? row11663Orientation.signs box11663_13_gram134_run32 0 0 3 11 (106991283110622) true = box11663_13_gram134_right := by decide +kernel

private def box11663_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram134_left.bind (run row11663Orientation.signs 32 0x6432432132b064b9b498b28642a56384a2544293a483a2832183824381439342843264324321213084b964b9b49842a54293a4832183a2738143436132b0b43084b9b498619892b6b28672b3643281326132823140314321b4302130421084b964b94293218384314031432132b0b4304210b2864293813282314031932143212130421092b642932183436132b0b2807230213064b961b892b682b670b3b263403132b0b430b230b130))).map Grid.toRows)
private def box11663_13_gram135_run0 : Option (Grid 12) := box11663_13_gram135_run0Rows.map Grid.ofRows
private theorem box11663_13_gram135_run0_eq : (box11663_13_gram134_left.bind (run row11663Orientation.signs 32 0x6432432132b064b9b498b28642a56384a2544293a483a2832183824381439342843264324321213084b964b9b49842a54293a4832183a2738143436132b0b43084b9b498619892b6b28672b3643281326132823140314321b4302130421084b964b94293218384314031432132b0b4304210b2864293813282314031932143212130421092b642932183436132b0b2807230213064b961b892b682b670b3b263403132b0b430b230b130)) = box11663_13_gram135_run0 := by decide +kernel

private def box11663_13_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram135_run0.bind (run row11663Orientation.signs 32 0x6432432132b064b9b498b28642a56384a2544293a483a2832183824381439342843264324321213084b964b9b49842a54293a4832183a2738143436132b0b43084b9b498619892b6b28672b3643281326132823140314321b4302130421084b964b94293218384314031))).map Grid.toRows)
private def box11663_13_gram135_run32 : Option (Grid 12) := box11663_13_gram135_run32Rows.map Grid.ofRows
private theorem box11663_13_gram135_run32_eq : (box11663_13_gram135_run0.bind (run row11663Orientation.signs 32 0x6432432132b064b9b498b28642a56384a2544293a483a2832183824381439342843264324321213084b964b9b49842a54293a4832183a2738143436132b0b43084b9b498619892b6b28672b3643281326132823140314321b4302130421084b964b94293218384314031)) = box11663_13_gram135_run32 := by decide +kernel

private def box11663_13_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram135_run32.bind (run row11663Orientation.signs 21 0x6432432132b064b9b498b28642a56384a2544293a483a2832183824381439342843264324321213084b9))).map Grid.toRows)
private def box11663_13_gram135_run64 : Option (Grid 12) := box11663_13_gram135_run64Rows.map Grid.ofRows
private theorem box11663_13_gram135_run64_eq : (box11663_13_gram135_run32.bind (run row11663Orientation.signs 21 0x6432432132b064b9b498b28642a56384a2544293a483a2832183824381439342843264324321213084b9)) = box11663_13_gram135_run64 := by decide +kernel

private theorem box11663_13_gram135_run : box11663_13_gram134_left.bind (run row11663Orientation.signs 85 0x6432432132b064b9b498b28642a56384a2544293a483a2832183824381439342843264324321213084b964b9b49842a54293a4832183a2738143436132b0b43084b9b498619892b6b28672b3643281326132823140314321b4302130421084b964b94293218384314031432132b0b4304210b2864293813282314031932143212130421092b642932183436132b0b2807230213064b961b892b682b670b3b263403132b0b430b230b130) = box11663_13_gram135_run64 :=
  run_from_eq row11663Orientation.signs 32 53 0x6432432132b064b9b498b28642a56384a2544293a483a2832183824381439342843264324321213084b964b9b49842a54293a4832183a2738143436132b0b43084b9b498619892b6b28672b3643281326132823140314321b4302130421084b964b94293218384314031432132b0b4304210b2864293813282314031932143212130421092b642932183436132b0b2807230213064b961b892b682b670b3b263403132b0b430b230b130 box11663_13_gram135_run0_eq (run_from_eq row11663Orientation.signs 32 21 0x6432432132b064b9b498b28642a56384a2544293a483a2832183824381439342843264324321213084b964b9b49842a54293a4832183a2738143436132b0b43084b9b498619892b6b28672b3643281326132823140314321b4302130421084b964b94293218384314031 box11663_13_gram135_run32_eq (box11663_13_gram135_run64_eq))

def box11663_13_gram135 : Tree 12 := .close 85 0x6432432132b064b9b498b28642a56384a2544293a483a2832183824381439342843264324321213084b964b9b49842a54293a4832183a2738143436132b0b43084b9b498619892b6b28672b3643281326132823140314321b4302130421084b964b94293218384314031432132b0b4304210b2864293813282314031932143212130421092b642932183436132b0b2807230213064b961b892b682b670b3b263403132b0b430b230b130
private theorem box11663_13_gram135_checked : box11663_13_gram135.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram134_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram135_run (by decide +kernel)

private def box11663_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram134_right.bind (run row11663Orientation.signs 32 0x6432436132b064b961b8b28642a5a254a483a273b4634263824381436432436132b0b43084b964b961b842a572b3a483a273b463b2638143643261324361403132b0b43084b964b942a5a483a273b463b26342636432613243618431403132b0b4302130421084b964b972b34293b463b263643261324361403132b0b4302130421064934293b26364326132436140314321402132b0213042104293b26321636432613243614031432132b02130421092b64293b2632163643261324361403132b02130421092b64293b2639263726364326132436132b061702130421064b9a3b893b861b8a3b763b7b27676b372b381b370b34293403132b0b430b130))).map Grid.toRows)
private def box11663_13_gram136_run0 : Option (Grid 12) := box11663_13_gram136_run0Rows.map Grid.ofRows
private theorem box11663_13_gram136_run0_eq : (box11663_13_gram134_right.bind (run row11663Orientation.signs 32 0x6432436132b064b961b8b28642a5a254a483a273b4634263824381436432436132b0b43084b964b961b842a572b3a483a273b463b2638143643261324361403132b0b43084b964b942a5a483a273b463b26342636432613243618431403132b0b4302130421084b964b972b34293b463b263643261324361403132b0b4302130421064934293b26364326132436140314321402132b0213042104293b26321636432613243614031432132b02130421092b64293b2632163643261324361403132b02130421092b64293b2639263726364326132436132b061702130421064b9a3b893b861b8a3b763b7b27676b372b381b370b34293403132b0b430b130)) = box11663_13_gram136_run0 := by decide +kernel

private def box11663_13_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram136_run0.bind (run row11663Orientation.signs 32 0x6432436132b064b961b8b28642a5a254a483a273b4634263824381436432436132b0b43084b964b961b842a572b3a483a273b463b2638143643261324361403132b0b43084b964b942a5a483a273b463b26342636432613243618431403132b0b4302130421084b964b972b34293b463b263643261324361403132b0b4302130421064934293b26364326132436140314321402132b0213042104293b26321636432613243614031432132b02130421092b64293b2632163643261324361))).map Grid.toRows)
private def box11663_13_gram136_run32 : Option (Grid 12) := box11663_13_gram136_run32Rows.map Grid.ofRows
private theorem box11663_13_gram136_run32_eq : (box11663_13_gram136_run0.bind (run row11663Orientation.signs 32 0x6432436132b064b961b8b28642a5a254a483a273b4634263824381436432436132b0b43084b964b961b842a572b3a483a273b463b2638143643261324361403132b0b43084b964b942a5a483a273b463b26342636432613243618431403132b0b4302130421084b964b972b34293b463b263643261324361403132b0b4302130421064934293b26364326132436140314321402132b0213042104293b26321636432613243614031432132b02130421092b64293b2632163643261324361)) = box11663_13_gram136_run32 := by decide +kernel

private def box11663_13_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram136_run32.bind (run row11663Orientation.signs 32 0x6432436132b064b961b8b28642a5a254a483a273b4634263824381436432436132b0b43084b964b961b842a572b3a483a273b463b2638143643261324361403132b0b43084b964b942a5a483a273b463b26342636432613243618431403132b0b4302130421084b964b972b34293b463b263643261324361403132b0b430))).map Grid.toRows)
private def box11663_13_gram136_run64 : Option (Grid 12) := box11663_13_gram136_run64Rows.map Grid.ofRows
private theorem box11663_13_gram136_run64_eq : (box11663_13_gram136_run32.bind (run row11663Orientation.signs 32 0x6432436132b064b961b8b28642a5a254a483a273b4634263824381436432436132b0b43084b964b961b842a572b3a483a273b463b2638143643261324361403132b0b43084b964b942a5a483a273b463b26342636432613243618431403132b0b4302130421084b964b972b34293b463b263643261324361403132b0b430)) = box11663_13_gram136_run64 := by decide +kernel

private def box11663_13_gram136_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram136_run64.bind (run row11663Orientation.signs 31 0x6432436132b064b961b8b28642a5a254a483a273b4634263824381436432436132b0b43084b964b961b842a572b3a483a273b463b2638143643261324361))).map Grid.toRows)
private def box11663_13_gram136_run96 : Option (Grid 12) := box11663_13_gram136_run96Rows.map Grid.ofRows
private theorem box11663_13_gram136_run96_eq : (box11663_13_gram136_run64.bind (run row11663Orientation.signs 31 0x6432436132b064b961b8b28642a5a254a483a273b4634263824381436432436132b0b43084b964b961b842a572b3a483a273b463b2638143643261324361)) = box11663_13_gram136_run96 := by decide +kernel

private theorem box11663_13_gram136_run : box11663_13_gram134_right.bind (run row11663Orientation.signs 127 0x6432436132b064b961b8b28642a5a254a483a273b4634263824381436432436132b0b43084b964b961b842a572b3a483a273b463b2638143643261324361403132b0b43084b964b942a5a483a273b463b26342636432613243618431403132b0b4302130421084b964b972b34293b463b263643261324361403132b0b4302130421064934293b26364326132436140314321402132b0213042104293b26321636432613243614031432132b02130421092b64293b2632163643261324361403132b02130421092b64293b2639263726364326132436132b061702130421064b9a3b893b861b8a3b763b7b27676b372b381b370b34293403132b0b430b130) = box11663_13_gram136_run96 :=
  run_from_eq row11663Orientation.signs 32 95 0x6432436132b064b961b8b28642a5a254a483a273b4634263824381436432436132b0b43084b964b961b842a572b3a483a273b463b2638143643261324361403132b0b43084b964b942a5a483a273b463b26342636432613243618431403132b0b4302130421084b964b972b34293b463b263643261324361403132b0b4302130421064934293b26364326132436140314321402132b0213042104293b26321636432613243614031432132b02130421092b64293b2632163643261324361403132b02130421092b64293b2639263726364326132436132b061702130421064b9a3b893b861b8a3b763b7b27676b372b381b370b34293403132b0b430b130 box11663_13_gram136_run0_eq (run_from_eq row11663Orientation.signs 32 63 0x6432436132b064b961b8b28642a5a254a483a273b4634263824381436432436132b0b43084b964b961b842a572b3a483a273b463b2638143643261324361403132b0b43084b964b942a5a483a273b463b26342636432613243618431403132b0b4302130421084b964b972b34293b463b263643261324361403132b0b4302130421064934293b26364326132436140314321402132b0213042104293b26321636432613243614031432132b02130421092b64293b2632163643261324361 box11663_13_gram136_run32_eq (run_from_eq row11663Orientation.signs 32 31 0x6432436132b064b961b8b28642a5a254a483a273b4634263824381436432436132b0b43084b964b961b842a572b3a483a273b463b2638143643261324361403132b0b43084b964b942a5a483a273b463b26342636432613243618431403132b0b4302130421084b964b972b34293b463b263643261324361403132b0b430 box11663_13_gram136_run64_eq (box11663_13_gram136_run96_eq)))

def box11663_13_gram136 : Tree 12 := .close 127 0x6432436132b064b961b8b28642a5a254a483a273b4634263824381436432436132b0b43084b964b961b842a572b3a483a273b463b2638143643261324361403132b0b43084b964b942a5a483a273b463b26342636432613243618431403132b0b4302130421084b964b972b34293b463b263643261324361403132b0b4302130421064934293b26364326132436140314321402132b0213042104293b26321636432613243614031432132b02130421092b64293b2632163643261324361403132b02130421092b64293b2639263726364326132436132b061702130421064b9a3b893b861b8a3b763b7b27676b372b381b370b34293403132b0b430b130
private theorem box11663_13_gram136_checked : box11663_13_gram136.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram134_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram136_run (by decide +kernel)

def box11663_13_gram134 : Tree 12 := .split 45 0x4361403164b94361b43064b94361b43064b94031b430436164b9b4304031436161b861984391b260813091b880b691326132603272b032b0b2608130213060b892b680b6603232b06170b26060b8619860b781b3603232b0b130 3 11 (106991283110622) box11663_13_gram135 box11663_13_gram136
private theorem box11663_13_gram134_checked : box11663_13_gram134.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram133_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram134_run box11663_13_gram134_left_eq box11663_13_gram134_right_eq box11663_13_gram135_checked box11663_13_gram136_checked

private def box11663_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram133_right.bind (run row11663Orientation.signs 22 0x318281328231213032102183213032102183213082b632b0b280b26060b860b782b681b3b263603232b0b230))).map Grid.toRows)
private def box11663_13_gram137_run0 : Option (Grid 12) := box11663_13_gram137_run0Rows.map Grid.ofRows
private theorem box11663_13_gram137_run0_eq : (box11663_13_gram133_right.bind (run row11663Orientation.signs 22 0x318281328231213032102183213032102183213082b632b0b280b26060b860b782b681b3b263603232b0b230)) = box11663_13_gram137_run0 := by decide +kernel

private theorem box11663_13_gram137_run : box11663_13_gram133_right.bind (run row11663Orientation.signs 22 0x318281328231213032102183213032102183213082b632b0b280b26060b860b782b681b3b263603232b0b230) = box11663_13_gram137_run0 :=
  box11663_13_gram137_run0_eq

def box11663_13_gram137 : Tree 12 := .close 22 0x318281328231213032102183213032102183213082b632b0b280b26060b860b782b681b3b263603232b0b230
private theorem box11663_13_gram137_checked : box11663_13_gram137.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram133_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram137_run (by decide +kernel)

def box11663_13_gram133 : Tree 12 := .split 4 0x64b996b8a3b893b8 0 11 (157242713269556) box11663_13_gram134 box11663_13_gram137
private theorem box11663_13_gram133_checked : box11663_13_gram133.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram129_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram133_run box11663_13_gram133_left_eq box11663_13_gram133_right_eq box11663_13_gram134_checked box11663_13_gram137_checked

def box11663_13_gram129 : Tree 12 := .split 6 0x63b776b370b3603232b0b130 8 11 (-93328210768595) box11663_13_gram130 box11663_13_gram133
private theorem box11663_13_gram129_checked : box11663_13_gram129.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram123_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram129_run box11663_13_gram129_left_eq box11663_13_gram129_right_eq box11663_13_gram130_checked box11663_13_gram133_checked

def box11663_13_gram123 : Tree 12 := .split 0 0x0 3 11 (95661427252294) box11663_13_gram124 box11663_13_gram129
private theorem box11663_13_gram123_checked : box11663_13_gram123.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram122_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram123_run box11663_13_gram123_left_eq box11663_13_gram123_right_eq box11663_13_gram124_checked box11663_13_gram129_checked

private theorem box11663_13_gram138_run : box11663_13_gram122_right.bind (run row11663Orientation.signs 0 0x0) = box11663_13_gram122_right :=
  run_from_zero row11663Orientation.signs 0 box11663_13_gram122_right

private def box11663_13_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram122_right 0 0 3 11 (95661427252294) false).map Grid.toRows)
private def box11663_13_gram138_left : Option (Grid 12) := box11663_13_gram138_leftRows.map Grid.ofRows
private theorem box11663_13_gram138_left_eq : splitChild? row11663Orientation.signs box11663_13_gram122_right 0 0 3 11 (95661427252294) false = box11663_13_gram138_left := by decide +kernel

private def box11663_13_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram122_right 0 0 3 11 (95661427252294) true).map Grid.toRows)
private def box11663_13_gram138_right : Option (Grid 12) := box11663_13_gram138_rightRows.map Grid.ofRows
private theorem box11663_13_gram138_right_eq : splitChild? row11663Orientation.signs box11663_13_gram122_right 0 0 3 11 (95661427252294) true = box11663_13_gram138_right := by decide +kernel

private def box11663_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram138_left.bind (run row11663Orientation.signs 7 0x72b6b230213032b0b23070b332b0))).map Grid.toRows)
private def box11663_13_gram139_run0 : Option (Grid 12) := box11663_13_gram139_run0Rows.map Grid.ofRows
private theorem box11663_13_gram139_run0_eq : (box11663_13_gram138_left.bind (run row11663Orientation.signs 7 0x72b6b230213032b0b23070b332b0)) = box11663_13_gram139_run0 := by decide +kernel

private theorem box11663_13_gram139_run : box11663_13_gram138_left.bind (run row11663Orientation.signs 7 0x72b6b230213032b0b23070b332b0) = box11663_13_gram139_run0 :=
  box11663_13_gram139_run0_eq

private def box11663_13_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram139_run0 0 0 8 11 (-93328210768595) false).map Grid.toRows)
private def box11663_13_gram139_left : Option (Grid 12) := box11663_13_gram139_leftRows.map Grid.ofRows
private theorem box11663_13_gram139_left_eq : splitChild? row11663Orientation.signs box11663_13_gram139_run0 0 0 8 11 (-93328210768595) false = box11663_13_gram139_left := by decide +kernel

private def box11663_13_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram139_run0 0 0 8 11 (-93328210768595) true).map Grid.toRows)
private def box11663_13_gram139_right : Option (Grid 12) := box11663_13_gram139_rightRows.map Grid.ofRows
private theorem box11663_13_gram139_right_eq : splitChild? row11663Orientation.signs box11663_13_gram139_run0 0 0 8 11 (-93328210768595) true = box11663_13_gram139_right := by decide +kernel

private def box11663_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram139_left.bind (run row11663Orientation.signs 4 0xa2b8a38782b687b3))).map Grid.toRows)
private def box11663_13_gram140_run0 : Option (Grid 12) := box11663_13_gram140_run0Rows.map Grid.ofRows
private theorem box11663_13_gram140_run0_eq : (box11663_13_gram139_left.bind (run row11663Orientation.signs 4 0xa2b8a38782b687b3)) = box11663_13_gram140_run0 := by decide +kernel

private theorem box11663_13_gram140_run : box11663_13_gram139_left.bind (run row11663Orientation.signs 4 0xa2b8a38782b687b3) = box11663_13_gram140_run0 :=
  box11663_13_gram140_run0_eq

private def box11663_13_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram140_run0 0 0 0 11 (191720894980234) false).map Grid.toRows)
private def box11663_13_gram140_left : Option (Grid 12) := box11663_13_gram140_leftRows.map Grid.ofRows
private theorem box11663_13_gram140_left_eq : splitChild? row11663Orientation.signs box11663_13_gram140_run0 0 0 0 11 (191720894980234) false = box11663_13_gram140_left := by decide +kernel

private def box11663_13_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram140_run0 0 0 0 11 (191720894980234) true).map Grid.toRows)
private def box11663_13_gram140_right : Option (Grid 12) := box11663_13_gram140_rightRows.map Grid.ofRows
private theorem box11663_13_gram140_right_eq : splitChild? row11663Orientation.signs box11663_13_gram140_run0 0 0 0 11 (191720894980234) true = box11663_13_gram140_right := by decide +kernel

private def box11663_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram140_left.bind (run row11663Orientation.signs 9 0x312032a882b621838173b263873272b032b0))).map Grid.toRows)
private def box11663_13_gram141_run0 : Option (Grid 12) := box11663_13_gram141_run0Rows.map Grid.ofRows
private theorem box11663_13_gram141_run0_eq : (box11663_13_gram140_left.bind (run row11663Orientation.signs 9 0x312032a882b621838173b263873272b032b0)) = box11663_13_gram141_run0 := by decide +kernel

private theorem box11663_13_gram141_run : box11663_13_gram140_left.bind (run row11663Orientation.signs 9 0x312032a882b621838173b263873272b032b0) = box11663_13_gram141_run0 :=
  box11663_13_gram141_run0_eq

def box11663_13_gram141 : Tree 12 := .close 9 0x312032a882b621838173b263873272b032b0
private theorem box11663_13_gram141_checked : box11663_13_gram141.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram140_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram141_run (by decide +kernel)

private def box11663_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram140_right.bind (run row11663Orientation.signs 7 0x312032b62183817272b032b0b230))).map Grid.toRows)
private def box11663_13_gram142_run0 : Option (Grid 12) := box11663_13_gram142_run0Rows.map Grid.ofRows
private theorem box11663_13_gram142_run0_eq : (box11663_13_gram140_right.bind (run row11663Orientation.signs 7 0x312032b62183817272b032b0b230)) = box11663_13_gram142_run0 := by decide +kernel

private theorem box11663_13_gram142_run : box11663_13_gram140_right.bind (run row11663Orientation.signs 7 0x312032b62183817272b032b0b230) = box11663_13_gram142_run0 :=
  box11663_13_gram142_run0_eq

def box11663_13_gram142 : Tree 12 := .close 7 0x312032b62183817272b032b0b230
private theorem box11663_13_gram142_checked : box11663_13_gram142.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram140_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram142_run (by decide +kernel)

def box11663_13_gram140 : Tree 12 := .split 4 0xa2b8a38782b687b3 0 11 (191720894980234) box11663_13_gram141 box11663_13_gram142
private theorem box11663_13_gram140_checked : box11663_13_gram140.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram139_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram140_run box11663_13_gram140_left_eq box11663_13_gram140_right_eq box11663_13_gram141_checked box11663_13_gram142_checked

private theorem box11663_13_gram143_run : box11663_13_gram139_right.bind (run row11663Orientation.signs 0 0x0) = box11663_13_gram139_right :=
  run_from_zero row11663Orientation.signs 0 box11663_13_gram139_right

private def box11663_13_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram139_right 0 0 0 11 (191720894980234) false).map Grid.toRows)
private def box11663_13_gram143_left : Option (Grid 12) := box11663_13_gram143_leftRows.map Grid.ofRows
private theorem box11663_13_gram143_left_eq : splitChild? row11663Orientation.signs box11663_13_gram139_right 0 0 0 11 (191720894980234) false = box11663_13_gram143_left := by decide +kernel

private def box11663_13_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram139_right 0 0 0 11 (191720894980234) true).map Grid.toRows)
private def box11663_13_gram143_right : Option (Grid 12) := box11663_13_gram143_rightRows.map Grid.ofRows
private theorem box11663_13_gram143_right_eq : splitChild? row11663Orientation.signs box11663_13_gram139_right 0 0 0 11 (191720894980234) true = box11663_13_gram143_right := by decide +kernel

private def box11663_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram143_left.bind (run row11663Orientation.signs 5 0xb280b23082b6b26332b0))).map Grid.toRows)
private def box11663_13_gram144_run0 : Option (Grid 12) := box11663_13_gram144_run0Rows.map Grid.ofRows
private theorem box11663_13_gram144_run0_eq : (box11663_13_gram143_left.bind (run row11663Orientation.signs 5 0xb280b23082b6b26332b0)) = box11663_13_gram144_run0 := by decide +kernel

private theorem box11663_13_gram144_run : box11663_13_gram143_left.bind (run row11663Orientation.signs 5 0xb280b23082b6b26332b0) = box11663_13_gram144_run0 :=
  box11663_13_gram144_run0_eq

def box11663_13_gram144 : Tree 12 := .close 5 0xb280b23082b6b26332b0
private theorem box11663_13_gram144_checked : box11663_13_gram144.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram143_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram144_run (by decide +kernel)

private def box11663_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram143_right.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130))).map Grid.toRows)
private def box11663_13_gram145_run0 : Option (Grid 12) := box11663_13_gram145_run0Rows.map Grid.ofRows
private theorem box11663_13_gram145_run0_eq : (box11663_13_gram143_right.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130)) = box11663_13_gram145_run0 := by decide +kernel

private theorem box11663_13_gram145_run : box11663_13_gram143_right.bind (run row11663Orientation.signs 7 0x312032b621b3b26332b0b230b130) = box11663_13_gram145_run0 :=
  box11663_13_gram145_run0_eq

def box11663_13_gram145 : Tree 12 := .close 7 0x312032b621b3b26332b0b230b130
private theorem box11663_13_gram145_checked : box11663_13_gram145.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram143_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram145_run (by decide +kernel)

def box11663_13_gram143 : Tree 12 := .split 0 0x0 0 11 (191720894980234) box11663_13_gram144 box11663_13_gram145
private theorem box11663_13_gram143_checked : box11663_13_gram143.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram139_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram143_run box11663_13_gram143_left_eq box11663_13_gram143_right_eq box11663_13_gram144_checked box11663_13_gram145_checked

def box11663_13_gram139 : Tree 12 := .split 7 0x72b6b230213032b0b23070b332b0 8 11 (-93328210768595) box11663_13_gram140 box11663_13_gram143
private theorem box11663_13_gram139_checked : box11663_13_gram139.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram138_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram139_run box11663_13_gram139_left_eq box11663_13_gram139_right_eq box11663_13_gram140_checked box11663_13_gram143_checked

private def box11663_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram138_right.bind (run row11663Orientation.signs 6 0x32b0b230213063b732b0b130))).map Grid.toRows)
private def box11663_13_gram146_run0 : Option (Grid 12) := box11663_13_gram146_run0Rows.map Grid.ofRows
private theorem box11663_13_gram146_run0_eq : (box11663_13_gram138_right.bind (run row11663Orientation.signs 6 0x32b0b230213063b732b0b130)) = box11663_13_gram146_run0 := by decide +kernel

private theorem box11663_13_gram146_run : box11663_13_gram138_right.bind (run row11663Orientation.signs 6 0x32b0b230213063b732b0b130) = box11663_13_gram146_run0 :=
  box11663_13_gram146_run0_eq

private def box11663_13_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram146_run0 0 0 8 11 (-93328210768595) false).map Grid.toRows)
private def box11663_13_gram146_left : Option (Grid 12) := box11663_13_gram146_leftRows.map Grid.ofRows
private theorem box11663_13_gram146_left_eq : splitChild? row11663Orientation.signs box11663_13_gram146_run0 0 0 8 11 (-93328210768595) false = box11663_13_gram146_left := by decide +kernel

private def box11663_13_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram146_run0 0 0 8 11 (-93328210768595) true).map Grid.toRows)
private def box11663_13_gram146_right : Option (Grid 12) := box11663_13_gram146_rightRows.map Grid.ofRows
private theorem box11663_13_gram146_right_eq : splitChild? row11663Orientation.signs box11663_13_gram146_run0 0 0 8 11 (-93328210768595) true = box11663_13_gram146_right := by decide +kernel

private def box11663_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram146_left.bind (run row11663Orientation.signs 10 0x82312130321082b62183b2633210218382b681b3))).map Grid.toRows)
private def box11663_13_gram147_run0 : Option (Grid 12) := box11663_13_gram147_run0Rows.map Grid.ofRows
private theorem box11663_13_gram147_run0_eq : (box11663_13_gram146_left.bind (run row11663Orientation.signs 10 0x82312130321082b62183b2633210218382b681b3)) = box11663_13_gram147_run0 := by decide +kernel

private theorem box11663_13_gram147_run : box11663_13_gram146_left.bind (run row11663Orientation.signs 10 0x82312130321082b62183b2633210218382b681b3) = box11663_13_gram147_run0 :=
  box11663_13_gram147_run0_eq

def box11663_13_gram147 : Tree 12 := .close 10 0x82312130321082b62183b2633210218382b681b3
private theorem box11663_13_gram147_checked : box11663_13_gram147.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram146_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram147_run (by decide +kernel)

private theorem box11663_13_gram148_run : box11663_13_gram146_right.bind (run row11663Orientation.signs 0 0x0) = box11663_13_gram146_right :=
  run_from_zero row11663Orientation.signs 0 box11663_13_gram146_right

private def box11663_13_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram146_right 0 0 0 11 (191720894980234) false).map Grid.toRows)
private def box11663_13_gram148_left : Option (Grid 12) := box11663_13_gram148_leftRows.map Grid.ofRows
private theorem box11663_13_gram148_left_eq : splitChild? row11663Orientation.signs box11663_13_gram146_right 0 0 0 11 (191720894980234) false = box11663_13_gram148_left := by decide +kernel

private def box11663_13_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_13_gram146_right 0 0 0 11 (191720894980234) true).map Grid.toRows)
private def box11663_13_gram148_right : Option (Grid 12) := box11663_13_gram148_rightRows.map Grid.ofRows
private theorem box11663_13_gram148_right_eq : splitChild? row11663Orientation.signs box11663_13_gram146_right 0 0 0 11 (191720894980234) true = box11663_13_gram148_right := by decide +kernel

private def box11663_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram148_left.bind (run row11663Orientation.signs 16 0xb82182b0b280b230213082b62183813232b0b280b23082b681b3b26332b0b130))).map Grid.toRows)
private def box11663_13_gram149_run0 : Option (Grid 12) := box11663_13_gram149_run0Rows.map Grid.ofRows
private theorem box11663_13_gram149_run0_eq : (box11663_13_gram148_left.bind (run row11663Orientation.signs 16 0xb82182b0b280b230213082b62183813232b0b280b23082b681b3b26332b0b130)) = box11663_13_gram149_run0 := by decide +kernel

private theorem box11663_13_gram149_run : box11663_13_gram148_left.bind (run row11663Orientation.signs 16 0xb82182b0b280b230213082b62183813232b0b280b23082b681b3b26332b0b130) = box11663_13_gram149_run0 :=
  box11663_13_gram149_run0_eq

def box11663_13_gram149 : Tree 12 := .close 16 0xb82182b0b280b230213082b62183813232b0b280b23082b681b3b26332b0b130
private theorem box11663_13_gram149_checked : box11663_13_gram149.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram148_left = true :=
  Tree.checkToFrom_close_eq box11663_13_gram149_run (by decide +kernel)

private def box11663_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram148_right.bind (run row11663Orientation.signs 12 0x312032b772b6218332b0b280b23082b681b3b26332b0b230))).map Grid.toRows)
private def box11663_13_gram150_run0 : Option (Grid 12) := box11663_13_gram150_run0Rows.map Grid.ofRows
private theorem box11663_13_gram150_run0_eq : (box11663_13_gram148_right.bind (run row11663Orientation.signs 12 0x312032b772b6218332b0b280b23082b681b3b26332b0b230)) = box11663_13_gram150_run0 := by decide +kernel

private theorem box11663_13_gram150_run : box11663_13_gram148_right.bind (run row11663Orientation.signs 12 0x312032b772b6218332b0b280b23082b681b3b26332b0b230) = box11663_13_gram150_run0 :=
  box11663_13_gram150_run0_eq

def box11663_13_gram150 : Tree 12 := .close 12 0x312032b772b6218332b0b280b23082b681b3b26332b0b230
private theorem box11663_13_gram150_checked : box11663_13_gram150.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram148_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram150_run (by decide +kernel)

def box11663_13_gram148 : Tree 12 := .split 0 0x0 0 11 (191720894980234) box11663_13_gram149 box11663_13_gram150
private theorem box11663_13_gram148_checked : box11663_13_gram148.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram146_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram148_run box11663_13_gram148_left_eq box11663_13_gram148_right_eq box11663_13_gram149_checked box11663_13_gram150_checked

def box11663_13_gram146 : Tree 12 := .split 6 0x32b0b230213063b732b0b130 8 11 (-93328210768595) box11663_13_gram147 box11663_13_gram148
private theorem box11663_13_gram146_checked : box11663_13_gram146.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram138_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram146_run box11663_13_gram146_left_eq box11663_13_gram146_right_eq box11663_13_gram147_checked box11663_13_gram148_checked

def box11663_13_gram138 : Tree 12 := .split 0 0x0 3 11 (95661427252294) box11663_13_gram139 box11663_13_gram146
private theorem box11663_13_gram138_checked : box11663_13_gram138.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram122_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram138_run box11663_13_gram138_left_eq box11663_13_gram138_right_eq box11663_13_gram139_checked box11663_13_gram146_checked

def box11663_13_gram122 : Tree 12 := .split 0 0x0 0 11 (174481804124895) box11663_13_gram123 box11663_13_gram138
private theorem box11663_13_gram122_checked : box11663_13_gram122.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram121_left = true :=
  Tree.checkToFrom_split_eq box11663_13_gram122_run box11663_13_gram122_left_eq box11663_13_gram122_right_eq box11663_13_gram123_checked box11663_13_gram138_checked

private def box11663_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_13_gram121_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8))).map Grid.toRows)
private def box11663_13_gram151_run0 : Option (Grid 12) := box11663_13_gram151_run0Rows.map Grid.ofRows
private theorem box11663_13_gram151_run0_eq : (box11663_13_gram121_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8)) = box11663_13_gram151_run0 := by decide +kernel

private theorem box11663_13_gram151_run : box11663_13_gram121_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8) = box11663_13_gram151_run0 :=
  box11663_13_gram151_run0_eq

def box11663_13_gram151 : Tree 12 := .close 4 0x86b996b8b89696b8
private theorem box11663_13_gram151_checked : box11663_13_gram151.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram121_right = true :=
  Tree.checkToFrom_close_eq box11663_13_gram151_run (by decide +kernel)

def box11663_13_gram121 : Tree 12 := .split 0 0x0 8 11 (-71446237879839) box11663_13_gram122 box11663_13_gram151
private theorem box11663_13_gram121_checked : box11663_13_gram121.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram115_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram121_run box11663_13_gram121_left_eq box11663_13_gram121_right_eq box11663_13_gram122_checked box11663_13_gram151_checked

def box11663_13_gram115 : Tree 12 := .split 1 0xb230 3 11 (73001715535639) box11663_13_gram116 box11663_13_gram121
theorem box11663_13_gram115_checked : box11663_13_gram115.checkToFrom row11663Orientation.signs (fun _ => false) box11663_13_gram51_right = true :=
  Tree.checkToFrom_split_eq box11663_13_gram115_run box11663_13_gram115_left_eq box11663_13_gram115_right_eq box11663_13_gram116_checked box11663_13_gram121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
