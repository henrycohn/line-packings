module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.Bounds

/-! # Gram checks for row 27031 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram111_left.bind (run row27031Orientation.signs 2 0x90727120))).map Grid.toRows)
private def box27031_11_gram112_run0 : Option (Grid 12) := box27031_11_gram112_run0Rows.map Grid.ofRows
private theorem box27031_11_gram112_run0_eq : (box27031_11_gram111_left.bind (run row27031Orientation.signs 2 0x90727120)) = box27031_11_gram112_run0 := by decide +kernel

private theorem box27031_11_gram112_run : box27031_11_gram111_left.bind (run row27031Orientation.signs 2 0x90727120) = box27031_11_gram112_run0 :=
  box27031_11_gram112_run0_eq

private def box27031_11_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram112_run0 0 0 4 7 (-116858542213403) false).map Grid.toRows)
private def box27031_11_gram112_left : Option (Grid 12) := box27031_11_gram112_leftRows.map Grid.ofRows
private theorem box27031_11_gram112_left_eq : splitChild? row27031Orientation.signs box27031_11_gram112_run0 0 0 4 7 (-116858542213403) false = box27031_11_gram112_left := by decide +kernel

private def box27031_11_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram112_run0 0 0 4 7 (-116858542213403) true).map Grid.toRows)
private def box27031_11_gram112_right : Option (Grid 12) := box27031_11_gram112_rightRows.map Grid.ofRows
private theorem box27031_11_gram112_right_eq : splitChild? row27031Orientation.signs box27031_11_gram112_run0 0 0 4 7 (-116858542213403) true = box27031_11_gram112_right := by decide +kernel

private def box27031_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram112_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_11_gram113_run0 : Option (Grid 12) := box27031_11_gram113_run0Rows.map Grid.ofRows
private theorem box27031_11_gram113_run0_eq : (box27031_11_gram112_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_11_gram113_run0 := by decide +kernel

private theorem box27031_11_gram113_run : box27031_11_gram112_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_11_gram113_run0 :=
  box27031_11_gram113_run0_eq

private def box27031_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram113_run0 0 0 0 10 (-67867550951036) false).map Grid.toRows)
private def box27031_11_gram113_left : Option (Grid 12) := box27031_11_gram113_leftRows.map Grid.ofRows
private theorem box27031_11_gram113_left_eq : splitChild? row27031Orientation.signs box27031_11_gram113_run0 0 0 0 10 (-67867550951036) false = box27031_11_gram113_left := by decide +kernel

private def box27031_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram113_run0 0 0 0 10 (-67867550951036) true).map Grid.toRows)
private def box27031_11_gram113_right : Option (Grid 12) := box27031_11_gram113_rightRows.map Grid.ofRows
private theorem box27031_11_gram113_right_eq : splitChild? row27031Orientation.signs box27031_11_gram113_run0 0 0 0 10 (-67867550951036) true = box27031_11_gram113_right := by decide +kernel

private theorem box27031_11_gram114_run : box27031_11_gram113_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram113_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram113_left

private def box27031_11_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram113_left 0 0 0 7 (71177256309250) false).map Grid.toRows)
private def box27031_11_gram114_left : Option (Grid 12) := box27031_11_gram114_leftRows.map Grid.ofRows
private theorem box27031_11_gram114_left_eq : splitChild? row27031Orientation.signs box27031_11_gram113_left 0 0 0 7 (71177256309250) false = box27031_11_gram114_left := by decide +kernel

private def box27031_11_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram113_left 0 0 0 7 (71177256309250) true).map Grid.toRows)
private def box27031_11_gram114_right : Option (Grid 12) := box27031_11_gram114_rightRows.map Grid.ofRows
private theorem box27031_11_gram114_right_eq : splitChild? row27031Orientation.signs box27031_11_gram113_left 0 0 0 7 (71177256309250) true = box27031_11_gram114_right := by decide +kernel

private theorem box27031_11_gram115_run : box27031_11_gram114_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram114_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram114_left

private def box27031_11_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram114_left 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27031_11_gram115_left : Option (Grid 12) := box27031_11_gram115_leftRows.map Grid.ofRows
private theorem box27031_11_gram115_left_eq : splitChild? row27031Orientation.signs box27031_11_gram114_left 0 0 4 7 (-162539828117555) false = box27031_11_gram115_left := by decide +kernel

private def box27031_11_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram114_left 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27031_11_gram115_right : Option (Grid 12) := box27031_11_gram115_rightRows.map Grid.ofRows
private theorem box27031_11_gram115_right_eq : splitChild? row27031Orientation.signs box27031_11_gram114_left 0 0 4 7 (-162539828117555) true = box27031_11_gram115_right := by decide +kernel

private def box27031_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram115_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_11_gram116_run0 : Option (Grid 12) := box27031_11_gram116_run0Rows.map Grid.ofRows
private theorem box27031_11_gram116_run0_eq : (box27031_11_gram115_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_11_gram116_run0 := by decide +kernel

private theorem box27031_11_gram116_run : box27031_11_gram115_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_11_gram116_run0 :=
  box27031_11_gram116_run0_eq

private def box27031_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram116_run0 0 0 0 10 (-91259811462815) false).map Grid.toRows)
private def box27031_11_gram116_left : Option (Grid 12) := box27031_11_gram116_leftRows.map Grid.ofRows
private theorem box27031_11_gram116_left_eq : splitChild? row27031Orientation.signs box27031_11_gram116_run0 0 0 0 10 (-91259811462815) false = box27031_11_gram116_left := by decide +kernel

private def box27031_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram116_run0 0 0 0 10 (-91259811462815) true).map Grid.toRows)
private def box27031_11_gram116_right : Option (Grid 12) := box27031_11_gram116_rightRows.map Grid.ofRows
private theorem box27031_11_gram116_right_eq : splitChild? row27031Orientation.signs box27031_11_gram116_run0 0 0 0 10 (-91259811462815) true = box27031_11_gram116_right := by decide +kernel

private def box27031_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram116_left.bind (run row27031Orientation.signs 2 0xa430a130))).map Grid.toRows)
private def box27031_11_gram117_run0 : Option (Grid 12) := box27031_11_gram117_run0Rows.map Grid.ofRows
private theorem box27031_11_gram117_run0_eq : (box27031_11_gram116_left.bind (run row27031Orientation.signs 2 0xa430a130)) = box27031_11_gram117_run0 := by decide +kernel

private theorem box27031_11_gram117_run : box27031_11_gram116_left.bind (run row27031Orientation.signs 2 0xa430a130) = box27031_11_gram117_run0 :=
  box27031_11_gram117_run0_eq

private def box27031_11_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram117_run0 0 0 0 7 (48336613357174) false).map Grid.toRows)
private def box27031_11_gram117_left : Option (Grid 12) := box27031_11_gram117_leftRows.map Grid.ofRows
private theorem box27031_11_gram117_left_eq : splitChild? row27031Orientation.signs box27031_11_gram117_run0 0 0 0 7 (48336613357174) false = box27031_11_gram117_left := by decide +kernel

private def box27031_11_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram117_run0 0 0 0 7 (48336613357174) true).map Grid.toRows)
private def box27031_11_gram117_right : Option (Grid 12) := box27031_11_gram117_rightRows.map Grid.ofRows
private theorem box27031_11_gram117_right_eq : splitChild? row27031Orientation.signs box27031_11_gram117_run0 0 0 0 7 (48336613357174) true = box27031_11_gram117_right := by decide +kernel

private theorem box27031_11_gram118_run : box27031_11_gram117_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram117_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram117_left

private def box27031_11_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram117_left 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram118_left : Option (Grid 12) := box27031_11_gram118_leftRows.map Grid.ofRows
private theorem box27031_11_gram118_left_eq : splitChild? row27031Orientation.signs box27031_11_gram117_left 0 0 4 7 (-185380471069631) false = box27031_11_gram118_left := by decide +kernel

private def box27031_11_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram117_left 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram118_right : Option (Grid 12) := box27031_11_gram118_rightRows.map Grid.ofRows
private theorem box27031_11_gram118_right_eq : splitChild? row27031Orientation.signs box27031_11_gram117_left 0 0 4 7 (-185380471069631) true = box27031_11_gram118_right := by decide +kernel

private def box27031_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram118_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_11_gram119_run0 : Option (Grid 12) := box27031_11_gram119_run0Rows.map Grid.ofRows
private theorem box27031_11_gram119_run0_eq : (box27031_11_gram118_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_11_gram119_run0 := by decide +kernel

private theorem box27031_11_gram119_run : box27031_11_gram118_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_11_gram119_run0 :=
  box27031_11_gram119_run0_eq

def box27031_11_gram119 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_11_gram119_checked : box27031_11_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram118_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram119_run (by decide +kernel)

private def box27031_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram118_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_11_gram120_run0 : Option (Grid 12) := box27031_11_gram120_run0Rows.map Grid.ofRows
private theorem box27031_11_gram120_run0_eq : (box27031_11_gram118_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_11_gram120_run0 := by decide +kernel

private theorem box27031_11_gram120_run : box27031_11_gram118_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_11_gram120_run0 :=
  box27031_11_gram120_run0_eq

def box27031_11_gram120 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_11_gram120_checked : box27031_11_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram118_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram120_run (by decide +kernel)

def box27031_11_gram118 : Tree 12 := .split 0 0x0 4 7 (-185380471069631) box27031_11_gram119 box27031_11_gram120
private theorem box27031_11_gram118_checked : box27031_11_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram117_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram118_run box27031_11_gram118_left_eq box27031_11_gram118_right_eq box27031_11_gram119_checked box27031_11_gram120_checked

private theorem box27031_11_gram121_run : box27031_11_gram117_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram117_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram117_right

private def box27031_11_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram117_right 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram121_left : Option (Grid 12) := box27031_11_gram121_leftRows.map Grid.ofRows
private theorem box27031_11_gram121_left_eq : splitChild? row27031Orientation.signs box27031_11_gram117_right 0 0 4 7 (-185380471069631) false = box27031_11_gram121_left := by decide +kernel

private def box27031_11_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram117_right 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram121_right : Option (Grid 12) := box27031_11_gram121_rightRows.map Grid.ofRows
private theorem box27031_11_gram121_right_eq : splitChild? row27031Orientation.signs box27031_11_gram117_right 0 0 4 7 (-185380471069631) true = box27031_11_gram121_right := by decide +kernel

private def box27031_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram121_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_11_gram122_run0 : Option (Grid 12) := box27031_11_gram122_run0Rows.map Grid.ofRows
private theorem box27031_11_gram122_run0_eq : (box27031_11_gram121_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_11_gram122_run0 := by decide +kernel

private theorem box27031_11_gram122_run : box27031_11_gram121_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_11_gram122_run0 :=
  box27031_11_gram122_run0_eq

def box27031_11_gram122 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_11_gram122_checked : box27031_11_gram122.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram121_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram122_run (by decide +kernel)

private def box27031_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram121_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_11_gram123_run0 : Option (Grid 12) := box27031_11_gram123_run0Rows.map Grid.ofRows
private theorem box27031_11_gram123_run0_eq : (box27031_11_gram121_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_11_gram123_run0 := by decide +kernel

private theorem box27031_11_gram123_run : box27031_11_gram121_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_11_gram123_run0 :=
  box27031_11_gram123_run0_eq

def box27031_11_gram123 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_11_gram123_checked : box27031_11_gram123.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram121_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram123_run (by decide +kernel)

def box27031_11_gram121 : Tree 12 := .split 0 0x0 4 7 (-185380471069631) box27031_11_gram122 box27031_11_gram123
private theorem box27031_11_gram121_checked : box27031_11_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram117_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram121_run box27031_11_gram121_left_eq box27031_11_gram121_right_eq box27031_11_gram122_checked box27031_11_gram123_checked

def box27031_11_gram117 : Tree 12 := .split 2 0xa430a130 0 7 (48336613357174) box27031_11_gram118 box27031_11_gram121
private theorem box27031_11_gram117_checked : box27031_11_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram116_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram117_run box27031_11_gram117_left_eq box27031_11_gram117_right_eq box27031_11_gram118_checked box27031_11_gram121_checked

private def box27031_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram116_right.bind (run row27031Orientation.signs 3 0xa13090a7a430))).map Grid.toRows)
private def box27031_11_gram124_run0 : Option (Grid 12) := box27031_11_gram124_run0Rows.map Grid.ofRows
private theorem box27031_11_gram124_run0_eq : (box27031_11_gram116_right.bind (run row27031Orientation.signs 3 0xa13090a7a430)) = box27031_11_gram124_run0 := by decide +kernel

private theorem box27031_11_gram124_run : box27031_11_gram116_right.bind (run row27031Orientation.signs 3 0xa13090a7a430) = box27031_11_gram124_run0 :=
  box27031_11_gram124_run0_eq

private def box27031_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram124_run0 0 0 0 7 (48336613357174) false).map Grid.toRows)
private def box27031_11_gram124_left : Option (Grid 12) := box27031_11_gram124_leftRows.map Grid.ofRows
private theorem box27031_11_gram124_left_eq : splitChild? row27031Orientation.signs box27031_11_gram124_run0 0 0 0 7 (48336613357174) false = box27031_11_gram124_left := by decide +kernel

private def box27031_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram124_run0 0 0 0 7 (48336613357174) true).map Grid.toRows)
private def box27031_11_gram124_right : Option (Grid 12) := box27031_11_gram124_rightRows.map Grid.ofRows
private theorem box27031_11_gram124_right_eq : splitChild? row27031Orientation.signs box27031_11_gram124_run0 0 0 0 7 (48336613357174) true = box27031_11_gram124_right := by decide +kernel

private def box27031_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram124_left.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470))).map Grid.toRows)
private def box27031_11_gram125_run0 : Option (Grid 12) := box27031_11_gram125_run0Rows.map Grid.ofRows
private theorem box27031_11_gram125_run0_eq : (box27031_11_gram124_left.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470)) = box27031_11_gram125_run0 := by decide +kernel

private theorem box27031_11_gram125_run : box27031_11_gram124_left.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470) = box27031_11_gram125_run0 :=
  box27031_11_gram125_run0_eq

def box27031_11_gram125 : Tree 12 := .close 7 0x109791a490a47194a97474a0a470
private theorem box27031_11_gram125_checked : box27031_11_gram125.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram124_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram125_run (by decide +kernel)

private def box27031_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram124_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470))).map Grid.toRows)
private def box27031_11_gram126_run0 : Option (Grid 12) := box27031_11_gram126_run0Rows.map Grid.ofRows
private theorem box27031_11_gram126_run0_eq : (box27031_11_gram124_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470)) = box27031_11_gram126_run0 := by decide +kernel

private theorem box27031_11_gram126_run : box27031_11_gram124_right.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470) = box27031_11_gram126_run0 :=
  box27031_11_gram126_run0_eq

def box27031_11_gram126 : Tree 12 := .close 6 0xa47074a9a497a97474a0a470
private theorem box27031_11_gram126_checked : box27031_11_gram126.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram124_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram126_run (by decide +kernel)

def box27031_11_gram124 : Tree 12 := .split 3 0xa13090a7a430 0 7 (48336613357174) box27031_11_gram125 box27031_11_gram126
private theorem box27031_11_gram124_checked : box27031_11_gram124.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram116_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram124_run box27031_11_gram124_left_eq box27031_11_gram124_right_eq box27031_11_gram125_checked box27031_11_gram126_checked

def box27031_11_gram116 : Tree 12 := .split 1 0xa497 0 10 (-91259811462815) box27031_11_gram117 box27031_11_gram124
private theorem box27031_11_gram116_checked : box27031_11_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram115_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram116_run box27031_11_gram116_left_eq box27031_11_gram116_right_eq box27031_11_gram117_checked box27031_11_gram124_checked

private theorem box27031_11_gram127_run : box27031_11_gram115_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram115_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram115_right

private def box27031_11_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram115_right 0 0 0 10 (-91259811462815) false).map Grid.toRows)
private def box27031_11_gram127_left : Option (Grid 12) := box27031_11_gram127_leftRows.map Grid.ofRows
private theorem box27031_11_gram127_left_eq : splitChild? row27031Orientation.signs box27031_11_gram115_right 0 0 0 10 (-91259811462815) false = box27031_11_gram127_left := by decide +kernel

private def box27031_11_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram115_right 0 0 0 10 (-91259811462815) true).map Grid.toRows)
private def box27031_11_gram127_right : Option (Grid 12) := box27031_11_gram127_rightRows.map Grid.ofRows
private theorem box27031_11_gram127_right_eq : splitChild? row27031Orientation.signs box27031_11_gram115_right 0 0 0 10 (-91259811462815) true = box27031_11_gram127_right := by decide +kernel

private def box27031_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram127_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_11_gram128_run0 : Option (Grid 12) := box27031_11_gram128_run0Rows.map Grid.ofRows
private theorem box27031_11_gram128_run0_eq : (box27031_11_gram127_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_11_gram128_run0 := by decide +kernel

private theorem box27031_11_gram128_run : box27031_11_gram127_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_11_gram128_run0 :=
  box27031_11_gram128_run0_eq

private def box27031_11_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram128_run0 0 0 0 7 (48336613357174) false).map Grid.toRows)
private def box27031_11_gram128_left : Option (Grid 12) := box27031_11_gram128_leftRows.map Grid.ofRows
private theorem box27031_11_gram128_left_eq : splitChild? row27031Orientation.signs box27031_11_gram128_run0 0 0 0 7 (48336613357174) false = box27031_11_gram128_left := by decide +kernel

private def box27031_11_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram128_run0 0 0 0 7 (48336613357174) true).map Grid.toRows)
private def box27031_11_gram128_right : Option (Grid 12) := box27031_11_gram128_rightRows.map Grid.ofRows
private theorem box27031_11_gram128_right_eq : splitChild? row27031Orientation.signs box27031_11_gram128_run0 0 0 0 7 (48336613357174) true = box27031_11_gram128_right := by decide +kernel

private theorem box27031_11_gram129_run : box27031_11_gram128_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram128_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram128_left

private def box27031_11_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram128_left 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram129_left : Option (Grid 12) := box27031_11_gram129_leftRows.map Grid.ofRows
private theorem box27031_11_gram129_left_eq : splitChild? row27031Orientation.signs box27031_11_gram128_left 0 0 4 7 (-139699185165479) false = box27031_11_gram129_left := by decide +kernel

private def box27031_11_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram128_left 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram129_right : Option (Grid 12) := box27031_11_gram129_rightRows.map Grid.ofRows
private theorem box27031_11_gram129_right_eq : splitChild? row27031Orientation.signs box27031_11_gram128_left 0 0 4 7 (-139699185165479) true = box27031_11_gram129_right := by decide +kernel

private def box27031_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram129_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_11_gram130_run0 : Option (Grid 12) := box27031_11_gram130_run0Rows.map Grid.ofRows
private theorem box27031_11_gram130_run0_eq : (box27031_11_gram129_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_11_gram130_run0 := by decide +kernel

private theorem box27031_11_gram130_run : box27031_11_gram129_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_11_gram130_run0 :=
  box27031_11_gram130_run0_eq

def box27031_11_gram130 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_11_gram130_checked : box27031_11_gram130.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram129_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram130_run (by decide +kernel)

private def box27031_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram129_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_11_gram131_run0 : Option (Grid 12) := box27031_11_gram131_run0Rows.map Grid.ofRows
private theorem box27031_11_gram131_run0_eq : (box27031_11_gram129_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_11_gram131_run0 := by decide +kernel

private theorem box27031_11_gram131_run : box27031_11_gram129_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_11_gram131_run0 :=
  box27031_11_gram131_run0_eq

def box27031_11_gram131 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_11_gram131_checked : box27031_11_gram131.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram129_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram131_run (by decide +kernel)

def box27031_11_gram129 : Tree 12 := .split 0 0x0 4 7 (-139699185165479) box27031_11_gram130 box27031_11_gram131
private theorem box27031_11_gram129_checked : box27031_11_gram129.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram128_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram129_run box27031_11_gram129_left_eq box27031_11_gram129_right_eq box27031_11_gram130_checked box27031_11_gram131_checked

private theorem box27031_11_gram132_run : box27031_11_gram128_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram128_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram128_right

private def box27031_11_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram128_right 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram132_left : Option (Grid 12) := box27031_11_gram132_leftRows.map Grid.ofRows
private theorem box27031_11_gram132_left_eq : splitChild? row27031Orientation.signs box27031_11_gram128_right 0 0 4 7 (-139699185165479) false = box27031_11_gram132_left := by decide +kernel

private def box27031_11_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram128_right 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram132_right : Option (Grid 12) := box27031_11_gram132_rightRows.map Grid.ofRows
private theorem box27031_11_gram132_right_eq : splitChild? row27031Orientation.signs box27031_11_gram128_right 0 0 4 7 (-139699185165479) true = box27031_11_gram132_right := by decide +kernel

private def box27031_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram132_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_11_gram133_run0 : Option (Grid 12) := box27031_11_gram133_run0Rows.map Grid.ofRows
private theorem box27031_11_gram133_run0_eq : (box27031_11_gram132_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_11_gram133_run0 := by decide +kernel

private theorem box27031_11_gram133_run : box27031_11_gram132_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_11_gram133_run0 :=
  box27031_11_gram133_run0_eq

def box27031_11_gram133 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_11_gram133_checked : box27031_11_gram133.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram132_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram133_run (by decide +kernel)

private def box27031_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram132_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_11_gram134_run0 : Option (Grid 12) := box27031_11_gram134_run0Rows.map Grid.ofRows
private theorem box27031_11_gram134_run0_eq : (box27031_11_gram132_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_11_gram134_run0 := by decide +kernel

private theorem box27031_11_gram134_run : box27031_11_gram132_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_11_gram134_run0 :=
  box27031_11_gram134_run0_eq

def box27031_11_gram134 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_11_gram134_checked : box27031_11_gram134.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram132_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram134_run (by decide +kernel)

def box27031_11_gram132 : Tree 12 := .split 0 0x0 4 7 (-139699185165479) box27031_11_gram133 box27031_11_gram134
private theorem box27031_11_gram132_checked : box27031_11_gram132.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram128_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram132_run box27031_11_gram132_left_eq box27031_11_gram132_right_eq box27031_11_gram133_checked box27031_11_gram134_checked

def box27031_11_gram128 : Tree 12 := .split 1 0xa430 0 7 (48336613357174) box27031_11_gram129 box27031_11_gram132
private theorem box27031_11_gram128_checked : box27031_11_gram128.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram127_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram128_run box27031_11_gram128_left_eq box27031_11_gram128_right_eq box27031_11_gram129_checked box27031_11_gram132_checked

private def box27031_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram127_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_11_gram135_run0 : Option (Grid 12) := box27031_11_gram135_run0Rows.map Grid.ofRows
private theorem box27031_11_gram135_run0_eq : (box27031_11_gram127_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_11_gram135_run0 := by decide +kernel

private theorem box27031_11_gram135_run : box27031_11_gram127_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_11_gram135_run0 :=
  box27031_11_gram135_run0_eq

private def box27031_11_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram135_run0 0 0 0 7 (48336613357174) false).map Grid.toRows)
private def box27031_11_gram135_left : Option (Grid 12) := box27031_11_gram135_leftRows.map Grid.ofRows
private theorem box27031_11_gram135_left_eq : splitChild? row27031Orientation.signs box27031_11_gram135_run0 0 0 0 7 (48336613357174) false = box27031_11_gram135_left := by decide +kernel

private def box27031_11_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram135_run0 0 0 0 7 (48336613357174) true).map Grid.toRows)
private def box27031_11_gram135_right : Option (Grid 12) := box27031_11_gram135_rightRows.map Grid.ofRows
private theorem box27031_11_gram135_right_eq : splitChild? row27031Orientation.signs box27031_11_gram135_run0 0 0 0 7 (48336613357174) true = box27031_11_gram135_right := by decide +kernel

private def box27031_11_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram135_left.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_11_gram136_run0 : Option (Grid 12) := box27031_11_gram136_run0Rows.map Grid.ofRows
private theorem box27031_11_gram136_run0_eq : (box27031_11_gram135_left.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_11_gram136_run0 := by decide +kernel

private theorem box27031_11_gram136_run : box27031_11_gram135_left.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_11_gram136_run0 :=
  box27031_11_gram136_run0_eq

def box27031_11_gram136 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_11_gram136_checked : box27031_11_gram136.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram135_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram136_run (by decide +kernel)

private def box27031_11_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram135_right.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_11_gram137_run0 : Option (Grid 12) := box27031_11_gram137_run0Rows.map Grid.ofRows
private theorem box27031_11_gram137_run0_eq : (box27031_11_gram135_right.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_11_gram137_run0 := by decide +kernel

private theorem box27031_11_gram137_run : box27031_11_gram135_right.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_11_gram137_run0 :=
  box27031_11_gram137_run0_eq

def box27031_11_gram137 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_11_gram137_checked : box27031_11_gram137.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram135_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram137_run (by decide +kernel)

def box27031_11_gram135 : Tree 12 := .split 1 0xa430 0 7 (48336613357174) box27031_11_gram136 box27031_11_gram137
private theorem box27031_11_gram135_checked : box27031_11_gram135.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram127_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram135_run box27031_11_gram135_left_eq box27031_11_gram135_right_eq box27031_11_gram136_checked box27031_11_gram137_checked

def box27031_11_gram127 : Tree 12 := .split 0 0x0 0 10 (-91259811462815) box27031_11_gram128 box27031_11_gram135
private theorem box27031_11_gram127_checked : box27031_11_gram127.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram115_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram127_run box27031_11_gram127_left_eq box27031_11_gram127_right_eq box27031_11_gram128_checked box27031_11_gram135_checked

def box27031_11_gram115 : Tree 12 := .split 0 0x0 4 7 (-162539828117555) box27031_11_gram116 box27031_11_gram127
private theorem box27031_11_gram115_checked : box27031_11_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram114_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram115_run box27031_11_gram115_left_eq box27031_11_gram115_right_eq box27031_11_gram116_checked box27031_11_gram127_checked

private def box27031_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram114_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_11_gram138_run0 : Option (Grid 12) := box27031_11_gram138_run0Rows.map Grid.ofRows
private theorem box27031_11_gram138_run0_eq : (box27031_11_gram114_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_11_gram138_run0 := by decide +kernel

private theorem box27031_11_gram138_run : box27031_11_gram114_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_11_gram138_run0 :=
  box27031_11_gram138_run0_eq

private def box27031_11_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram138_run0 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27031_11_gram138_left : Option (Grid 12) := box27031_11_gram138_leftRows.map Grid.ofRows
private theorem box27031_11_gram138_left_eq : splitChild? row27031Orientation.signs box27031_11_gram138_run0 0 0 4 7 (-162539828117555) false = box27031_11_gram138_left := by decide +kernel

private def box27031_11_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram138_run0 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27031_11_gram138_right : Option (Grid 12) := box27031_11_gram138_rightRows.map Grid.ofRows
private theorem box27031_11_gram138_right_eq : splitChild? row27031Orientation.signs box27031_11_gram138_run0 0 0 4 7 (-162539828117555) true = box27031_11_gram138_right := by decide +kernel

private def box27031_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram138_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_11_gram139_run0 : Option (Grid 12) := box27031_11_gram139_run0Rows.map Grid.ofRows
private theorem box27031_11_gram139_run0_eq : (box27031_11_gram138_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_11_gram139_run0 := by decide +kernel

private theorem box27031_11_gram139_run : box27031_11_gram138_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_11_gram139_run0 :=
  box27031_11_gram139_run0_eq

private def box27031_11_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram139_run0 0 0 0 10 (-91259811462815) false).map Grid.toRows)
private def box27031_11_gram139_left : Option (Grid 12) := box27031_11_gram139_leftRows.map Grid.ofRows
private theorem box27031_11_gram139_left_eq : splitChild? row27031Orientation.signs box27031_11_gram139_run0 0 0 0 10 (-91259811462815) false = box27031_11_gram139_left := by decide +kernel

private def box27031_11_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram139_run0 0 0 0 10 (-91259811462815) true).map Grid.toRows)
private def box27031_11_gram139_right : Option (Grid 12) := box27031_11_gram139_rightRows.map Grid.ofRows
private theorem box27031_11_gram139_right_eq : splitChild? row27031Orientation.signs box27031_11_gram139_run0 0 0 0 10 (-91259811462815) true = box27031_11_gram139_right := by decide +kernel

private def box27031_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram139_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_11_gram140_run0 : Option (Grid 12) := box27031_11_gram140_run0Rows.map Grid.ofRows
private theorem box27031_11_gram140_run0_eq : (box27031_11_gram139_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_11_gram140_run0 := by decide +kernel

private theorem box27031_11_gram140_run : box27031_11_gram139_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_11_gram140_run0 :=
  box27031_11_gram140_run0_eq

private def box27031_11_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram140_run0 0 0 0 7 (94017899261326) false).map Grid.toRows)
private def box27031_11_gram140_left : Option (Grid 12) := box27031_11_gram140_leftRows.map Grid.ofRows
private theorem box27031_11_gram140_left_eq : splitChild? row27031Orientation.signs box27031_11_gram140_run0 0 0 0 7 (94017899261326) false = box27031_11_gram140_left := by decide +kernel

private def box27031_11_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram140_run0 0 0 0 7 (94017899261326) true).map Grid.toRows)
private def box27031_11_gram140_right : Option (Grid 12) := box27031_11_gram140_rightRows.map Grid.ofRows
private theorem box27031_11_gram140_right_eq : splitChild? row27031Orientation.signs box27031_11_gram140_run0 0 0 0 7 (94017899261326) true = box27031_11_gram140_right := by decide +kernel

private theorem box27031_11_gram141_run : box27031_11_gram140_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram140_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram140_left

private def box27031_11_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram140_left 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram141_left : Option (Grid 12) := box27031_11_gram141_leftRows.map Grid.ofRows
private theorem box27031_11_gram141_left_eq : splitChild? row27031Orientation.signs box27031_11_gram140_left 0 0 4 7 (-185380471069631) false = box27031_11_gram141_left := by decide +kernel

private def box27031_11_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram140_left 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram141_right : Option (Grid 12) := box27031_11_gram141_rightRows.map Grid.ofRows
private theorem box27031_11_gram141_right_eq : splitChild? row27031Orientation.signs box27031_11_gram140_left 0 0 4 7 (-185380471069631) true = box27031_11_gram141_right := by decide +kernel

private def box27031_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram141_left.bind (run row27031Orientation.signs 9 0x70949074904190a7a97491747140a4977194))).map Grid.toRows)
private def box27031_11_gram142_run0 : Option (Grid 12) := box27031_11_gram142_run0Rows.map Grid.ofRows
private theorem box27031_11_gram142_run0_eq : (box27031_11_gram141_left.bind (run row27031Orientation.signs 9 0x70949074904190a7a97491747140a4977194)) = box27031_11_gram142_run0 := by decide +kernel

private theorem box27031_11_gram142_run : box27031_11_gram141_left.bind (run row27031Orientation.signs 9 0x70949074904190a7a97491747140a4977194) = box27031_11_gram142_run0 :=
  box27031_11_gram142_run0_eq

def box27031_11_gram142 : Tree 12 := .close 9 0x70949074904190a7a97491747140a4977194
private theorem box27031_11_gram142_checked : box27031_11_gram142.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram141_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram142_run (by decide +kernel)

private def box27031_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram141_right.bind (run row27031Orientation.signs 3 0xa074a4717140))).map Grid.toRows)
private def box27031_11_gram143_run0 : Option (Grid 12) := box27031_11_gram143_run0Rows.map Grid.ofRows
private theorem box27031_11_gram143_run0_eq : (box27031_11_gram141_right.bind (run row27031Orientation.signs 3 0xa074a4717140)) = box27031_11_gram143_run0 := by decide +kernel

private theorem box27031_11_gram143_run : box27031_11_gram141_right.bind (run row27031Orientation.signs 3 0xa074a4717140) = box27031_11_gram143_run0 :=
  box27031_11_gram143_run0_eq

def box27031_11_gram143 : Tree 12 := .close 3 0xa074a4717140
private theorem box27031_11_gram143_checked : box27031_11_gram143.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram141_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram143_run (by decide +kernel)

def box27031_11_gram141 : Tree 12 := .split 0 0x0 4 7 (-185380471069631) box27031_11_gram142 box27031_11_gram143
private theorem box27031_11_gram141_checked : box27031_11_gram141.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram140_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram141_run box27031_11_gram141_left_eq box27031_11_gram141_right_eq box27031_11_gram142_checked box27031_11_gram143_checked

private def box27031_11_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram140_right.bind (run row27031Orientation.signs 4 0x213032a0a2707320))).map Grid.toRows)
private def box27031_11_gram144_run0 : Option (Grid 12) := box27031_11_gram144_run0Rows.map Grid.ofRows
private theorem box27031_11_gram144_run0_eq : (box27031_11_gram140_right.bind (run row27031Orientation.signs 4 0x213032a0a2707320)) = box27031_11_gram144_run0 := by decide +kernel

private theorem box27031_11_gram144_run : box27031_11_gram140_right.bind (run row27031Orientation.signs 4 0x213032a0a2707320) = box27031_11_gram144_run0 :=
  box27031_11_gram144_run0_eq

private def box27031_11_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram144_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram144_left : Option (Grid 12) := box27031_11_gram144_leftRows.map Grid.ofRows
private theorem box27031_11_gram144_left_eq : splitChild? row27031Orientation.signs box27031_11_gram144_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram144_left := by decide +kernel

private def box27031_11_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram144_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram144_right : Option (Grid 12) := box27031_11_gram144_rightRows.map Grid.ofRows
private theorem box27031_11_gram144_right_eq : splitChild? row27031Orientation.signs box27031_11_gram144_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram144_right := by decide +kernel

private def box27031_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram144_left.bind (run row27031Orientation.signs 22 0x904393729072934192319031739491439372907292a1a9719341a1302130917432a0a340a497719473407140))).map Grid.toRows)
private def box27031_11_gram145_run0 : Option (Grid 12) := box27031_11_gram145_run0Rows.map Grid.ofRows
private theorem box27031_11_gram145_run0_eq : (box27031_11_gram144_left.bind (run row27031Orientation.signs 22 0x904393729072934192319031739491439372907292a1a9719341a1302130917432a0a340a497719473407140)) = box27031_11_gram145_run0 := by decide +kernel

private theorem box27031_11_gram145_run : box27031_11_gram144_left.bind (run row27031Orientation.signs 22 0x904393729072934192319031739491439372907292a1a9719341a1302130917432a0a340a497719473407140) = box27031_11_gram145_run0 :=
  box27031_11_gram145_run0_eq

def box27031_11_gram145 : Tree 12 := .close 22 0x904393729072934192319031739491439372907292a1a9719341a1302130917432a0a340a497719473407140
private theorem box27031_11_gram145_checked : box27031_11_gram145.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram144_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram145_run (by decide +kernel)

private def box27031_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram144_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140))).map Grid.toRows)
private def box27031_11_gram146_run0 : Option (Grid 12) := box27031_11_gram146_run0Rows.map Grid.ofRows
private theorem box27031_11_gram146_run0_eq : (box27031_11_gram144_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140)) = box27031_11_gram146_run0 := by decide +kernel

private theorem box27031_11_gram146_run : box27031_11_gram144_right.bind (run row27031Orientation.signs 8 0x70949074907292a1a971907191747140) = box27031_11_gram146_run0 :=
  box27031_11_gram146_run0_eq

def box27031_11_gram146 : Tree 12 := .close 8 0x70949074907292a1a971907191747140
private theorem box27031_11_gram146_checked : box27031_11_gram146.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram144_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram146_run (by decide +kernel)

def box27031_11_gram144 : Tree 12 := .split 4 0x213032a0a2707320 4 7 (-185380471069631) box27031_11_gram145 box27031_11_gram146
private theorem box27031_11_gram144_checked : box27031_11_gram144.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram140_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram144_run box27031_11_gram144_left_eq box27031_11_gram144_right_eq box27031_11_gram145_checked box27031_11_gram146_checked

def box27031_11_gram140 : Tree 12 := .split 1 0xa130 0 7 (94017899261326) box27031_11_gram141 box27031_11_gram144
private theorem box27031_11_gram140_checked : box27031_11_gram140.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram139_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram140_run box27031_11_gram140_left_eq box27031_11_gram140_right_eq box27031_11_gram141_checked box27031_11_gram144_checked

private def box27031_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram139_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_11_gram147_run0 : Option (Grid 12) := box27031_11_gram147_run0Rows.map Grid.ofRows
private theorem box27031_11_gram147_run0_eq : (box27031_11_gram139_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_11_gram147_run0 := by decide +kernel

private theorem box27031_11_gram147_run : box27031_11_gram139_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_11_gram147_run0 :=
  box27031_11_gram147_run0_eq

private def box27031_11_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram147_run0 0 0 0 7 (94017899261326) false).map Grid.toRows)
private def box27031_11_gram147_left : Option (Grid 12) := box27031_11_gram147_leftRows.map Grid.ofRows
private theorem box27031_11_gram147_left_eq : splitChild? row27031Orientation.signs box27031_11_gram147_run0 0 0 0 7 (94017899261326) false = box27031_11_gram147_left := by decide +kernel

private def box27031_11_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram147_run0 0 0 0 7 (94017899261326) true).map Grid.toRows)
private def box27031_11_gram147_right : Option (Grid 12) := box27031_11_gram147_rightRows.map Grid.ofRows
private theorem box27031_11_gram147_right_eq : splitChild? row27031Orientation.signs box27031_11_gram147_run0 0 0 0 7 (94017899261326) true = box27031_11_gram147_right := by decide +kernel

private def box27031_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram147_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_11_gram148_run0 : Option (Grid 12) := box27031_11_gram148_run0Rows.map Grid.ofRows
private theorem box27031_11_gram148_run0_eq : (box27031_11_gram147_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_11_gram148_run0 := by decide +kernel

private theorem box27031_11_gram148_run : box27031_11_gram147_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_11_gram148_run0 :=
  box27031_11_gram148_run0_eq

private def box27031_11_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram148_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram148_left : Option (Grid 12) := box27031_11_gram148_leftRows.map Grid.ofRows
private theorem box27031_11_gram148_left_eq : splitChild? row27031Orientation.signs box27031_11_gram148_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram148_left := by decide +kernel

private def box27031_11_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram148_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram148_right : Option (Grid 12) := box27031_11_gram148_rightRows.map Grid.ofRows
private theorem box27031_11_gram148_right_eq : splitChild? row27031Orientation.signs box27031_11_gram148_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram148_right := by decide +kernel

private def box27031_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram148_left.bind (run row27031Orientation.signs 4 0xa974a940a497a470))).map Grid.toRows)
private def box27031_11_gram149_run0 : Option (Grid 12) := box27031_11_gram149_run0Rows.map Grid.ofRows
private theorem box27031_11_gram149_run0_eq : (box27031_11_gram148_left.bind (run row27031Orientation.signs 4 0xa974a940a497a470)) = box27031_11_gram149_run0 := by decide +kernel

private theorem box27031_11_gram149_run : box27031_11_gram148_left.bind (run row27031Orientation.signs 4 0xa974a940a497a470) = box27031_11_gram149_run0 :=
  box27031_11_gram149_run0_eq

def box27031_11_gram149 : Tree 12 := .close 4 0xa974a940a497a470
private theorem box27031_11_gram149_checked : box27031_11_gram149.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram148_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram149_run (by decide +kernel)

private def box27031_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram148_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140))).map Grid.toRows)
private def box27031_11_gram150_run0 : Option (Grid 12) := box27031_11_gram150_run0Rows.map Grid.ofRows
private theorem box27031_11_gram150_run0_eq : (box27031_11_gram148_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140)) = box27031_11_gram150_run0 := by decide +kernel

private theorem box27031_11_gram150_run : box27031_11_gram148_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140) = box27031_11_gram150_run0 :=
  box27031_11_gram150_run0_eq

def box27031_11_gram150 : Tree 12 := .close 6 0x10949174907474a0a4707140
private theorem box27031_11_gram150_checked : box27031_11_gram150.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram148_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram150_run (by decide +kernel)

def box27031_11_gram148 : Tree 12 := .split 1 0x90a7 4 7 (-185380471069631) box27031_11_gram149 box27031_11_gram150
private theorem box27031_11_gram148_checked : box27031_11_gram148.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram147_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram148_run box27031_11_gram148_left_eq box27031_11_gram148_right_eq box27031_11_gram149_checked box27031_11_gram150_checked

private def box27031_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram147_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_11_gram151_run0 : Option (Grid 12) := box27031_11_gram151_run0Rows.map Grid.ofRows
private theorem box27031_11_gram151_run0_eq : (box27031_11_gram147_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_11_gram151_run0 := by decide +kernel

private theorem box27031_11_gram151_run : box27031_11_gram147_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_11_gram151_run0 :=
  box27031_11_gram151_run0_eq

private def box27031_11_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram151_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram151_left : Option (Grid 12) := box27031_11_gram151_leftRows.map Grid.ofRows
private theorem box27031_11_gram151_left_eq : splitChild? row27031Orientation.signs box27031_11_gram151_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram151_left := by decide +kernel

private def box27031_11_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram151_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram151_right : Option (Grid 12) := box27031_11_gram151_rightRows.map Grid.ofRows
private theorem box27031_11_gram151_right_eq : splitChild? row27031Orientation.signs box27031_11_gram151_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram151_right := by decide +kernel

private def box27031_11_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram151_left.bind (run row27031Orientation.signs 22 0x9043907293a092a0a940a340a420429790a4907292a1a97190719341a1302130917432a0a340a49771947140))).map Grid.toRows)
private def box27031_11_gram152_run0 : Option (Grid 12) := box27031_11_gram152_run0Rows.map Grid.ofRows
private theorem box27031_11_gram152_run0_eq : (box27031_11_gram151_left.bind (run row27031Orientation.signs 22 0x9043907293a092a0a940a340a420429790a4907292a1a97190719341a1302130917432a0a340a49771947140)) = box27031_11_gram152_run0 := by decide +kernel

private theorem box27031_11_gram152_run : box27031_11_gram151_left.bind (run row27031Orientation.signs 22 0x9043907293a092a0a940a340a420429790a4907292a1a97190719341a1302130917432a0a340a49771947140) = box27031_11_gram152_run0 :=
  box27031_11_gram152_run0_eq

def box27031_11_gram152 : Tree 12 := .close 22 0x9043907293a092a0a940a340a420429790a4907292a1a97190719341a1302130917432a0a340a49771947140
private theorem box27031_11_gram152_checked : box27031_11_gram152.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram151_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram152_run (by decide +kernel)

private def box27031_11_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram151_right.bind (run row27031Orientation.signs 8 0x209792a490a4a974907142a0a4707140))).map Grid.toRows)
private def box27031_11_gram153_run0 : Option (Grid 12) := box27031_11_gram153_run0Rows.map Grid.ofRows
private theorem box27031_11_gram153_run0_eq : (box27031_11_gram151_right.bind (run row27031Orientation.signs 8 0x209792a490a4a974907142a0a4707140)) = box27031_11_gram153_run0 := by decide +kernel

private theorem box27031_11_gram153_run : box27031_11_gram151_right.bind (run row27031Orientation.signs 8 0x209792a490a4a974907142a0a4707140) = box27031_11_gram153_run0 :=
  box27031_11_gram153_run0_eq

def box27031_11_gram153 : Tree 12 := .close 8 0x209792a490a4a974907142a0a4707140
private theorem box27031_11_gram153_checked : box27031_11_gram153.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram151_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram153_run (by decide +kernel)

def box27031_11_gram151 : Tree 12 := .split 1 0xa270 4 7 (-185380471069631) box27031_11_gram152 box27031_11_gram153
private theorem box27031_11_gram151_checked : box27031_11_gram151.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram147_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram151_run box27031_11_gram151_left_eq box27031_11_gram151_right_eq box27031_11_gram152_checked box27031_11_gram153_checked

def box27031_11_gram147 : Tree 12 := .split 1 0xa430 0 7 (94017899261326) box27031_11_gram148 box27031_11_gram151
private theorem box27031_11_gram147_checked : box27031_11_gram147.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram139_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram147_run box27031_11_gram147_left_eq box27031_11_gram147_right_eq box27031_11_gram148_checked box27031_11_gram151_checked

def box27031_11_gram139 : Tree 12 := .split 2 0xa4977194 0 10 (-91259811462815) box27031_11_gram140 box27031_11_gram147
private theorem box27031_11_gram139_checked : box27031_11_gram139.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram138_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram139_run box27031_11_gram139_left_eq box27031_11_gram139_right_eq box27031_11_gram140_checked box27031_11_gram147_checked

private theorem box27031_11_gram154_run : box27031_11_gram138_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram138_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram138_right

private def box27031_11_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram138_right 0 0 0 10 (-91259811462815) false).map Grid.toRows)
private def box27031_11_gram154_left : Option (Grid 12) := box27031_11_gram154_leftRows.map Grid.ofRows
private theorem box27031_11_gram154_left_eq : splitChild? row27031Orientation.signs box27031_11_gram138_right 0 0 0 10 (-91259811462815) false = box27031_11_gram154_left := by decide +kernel

private def box27031_11_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram138_right 0 0 0 10 (-91259811462815) true).map Grid.toRows)
private def box27031_11_gram154_right : Option (Grid 12) := box27031_11_gram154_rightRows.map Grid.ofRows
private theorem box27031_11_gram154_right_eq : splitChild? row27031Orientation.signs box27031_11_gram138_right 0 0 0 10 (-91259811462815) true = box27031_11_gram154_right := by decide +kernel

private def box27031_11_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram154_left.bind (run row27031Orientation.signs 2 0xa130a310))).map Grid.toRows)
private def box27031_11_gram155_run0 : Option (Grid 12) := box27031_11_gram155_run0Rows.map Grid.ofRows
private theorem box27031_11_gram155_run0_eq : (box27031_11_gram154_left.bind (run row27031Orientation.signs 2 0xa130a310)) = box27031_11_gram155_run0 := by decide +kernel

private theorem box27031_11_gram155_run : box27031_11_gram154_left.bind (run row27031Orientation.signs 2 0xa130a310) = box27031_11_gram155_run0 :=
  box27031_11_gram155_run0_eq

private def box27031_11_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram155_run0 0 0 0 7 (94017899261326) false).map Grid.toRows)
private def box27031_11_gram155_left : Option (Grid 12) := box27031_11_gram155_leftRows.map Grid.ofRows
private theorem box27031_11_gram155_left_eq : splitChild? row27031Orientation.signs box27031_11_gram155_run0 0 0 0 7 (94017899261326) false = box27031_11_gram155_left := by decide +kernel

private def box27031_11_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram155_run0 0 0 0 7 (94017899261326) true).map Grid.toRows)
private def box27031_11_gram155_right : Option (Grid 12) := box27031_11_gram155_rightRows.map Grid.ofRows
private theorem box27031_11_gram155_right_eq : splitChild? row27031Orientation.signs box27031_11_gram155_run0 0 0 0 7 (94017899261326) true = box27031_11_gram155_right := by decide +kernel

private theorem box27031_11_gram156_run : box27031_11_gram155_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram155_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram155_left

private def box27031_11_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram155_left 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram156_left : Option (Grid 12) := box27031_11_gram156_leftRows.map Grid.ofRows
private theorem box27031_11_gram156_left_eq : splitChild? row27031Orientation.signs box27031_11_gram155_left 0 0 4 7 (-139699185165479) false = box27031_11_gram156_left := by decide +kernel

private def box27031_11_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram155_left 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram156_right : Option (Grid 12) := box27031_11_gram156_rightRows.map Grid.ofRows
private theorem box27031_11_gram156_right_eq : splitChild? row27031Orientation.signs box27031_11_gram155_left 0 0 4 7 (-139699185165479) true = box27031_11_gram156_right := by decide +kernel

private def box27031_11_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram156_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_11_gram157_run0 : Option (Grid 12) := box27031_11_gram157_run0Rows.map Grid.ofRows
private theorem box27031_11_gram157_run0_eq : (box27031_11_gram156_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_11_gram157_run0 := by decide +kernel

private theorem box27031_11_gram157_run : box27031_11_gram156_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_11_gram157_run0 :=
  box27031_11_gram157_run0_eq

def box27031_11_gram157 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_11_gram157_checked : box27031_11_gram157.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram156_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram157_run (by decide +kernel)

private def box27031_11_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram156_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140))).map Grid.toRows)
private def box27031_11_gram158_run0 : Option (Grid 12) := box27031_11_gram158_run0Rows.map Grid.ofRows
private theorem box27031_11_gram158_run0_eq : (box27031_11_gram156_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140)) = box27031_11_gram158_run0 := by decide +kernel

private theorem box27031_11_gram158_run : box27031_11_gram156_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140) = box27031_11_gram158_run0 :=
  box27031_11_gram158_run0_eq

def box27031_11_gram158 : Tree 12 := .close 6 0xa074a4717140713073417140
private theorem box27031_11_gram158_checked : box27031_11_gram158.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram156_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram158_run (by decide +kernel)

def box27031_11_gram156 : Tree 12 := .split 0 0x0 4 7 (-139699185165479) box27031_11_gram157 box27031_11_gram158
private theorem box27031_11_gram156_checked : box27031_11_gram156.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram155_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram156_run box27031_11_gram156_left_eq box27031_11_gram156_right_eq box27031_11_gram157_checked box27031_11_gram158_checked

private def box27031_11_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram155_right.bind (run row27031Orientation.signs 7 0x42317130213032a0a27042707320))).map Grid.toRows)
private def box27031_11_gram159_run0 : Option (Grid 12) := box27031_11_gram159_run0Rows.map Grid.ofRows
private theorem box27031_11_gram159_run0_eq : (box27031_11_gram155_right.bind (run row27031Orientation.signs 7 0x42317130213032a0a27042707320)) = box27031_11_gram159_run0 := by decide +kernel

private theorem box27031_11_gram159_run : box27031_11_gram155_right.bind (run row27031Orientation.signs 7 0x42317130213032a0a27042707320) = box27031_11_gram159_run0 :=
  box27031_11_gram159_run0_eq

private def box27031_11_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram159_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram159_left : Option (Grid 12) := box27031_11_gram159_leftRows.map Grid.ofRows
private theorem box27031_11_gram159_left_eq : splitChild? row27031Orientation.signs box27031_11_gram159_run0 0 0 4 7 (-139699185165479) false = box27031_11_gram159_left := by decide +kernel

private def box27031_11_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram159_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram159_right : Option (Grid 12) := box27031_11_gram159_rightRows.map Grid.ofRows
private theorem box27031_11_gram159_right_eq : splitChild? row27031Orientation.signs box27031_11_gram159_run0 0 0 4 7 (-139699185165479) true = box27031_11_gram159_right := by decide +kernel

private def box27031_11_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram159_left.bind (run row27031Orientation.signs 22 0x109390439372907292a1a971934173a032a0a270a3407340a1409174a074a471734171402140a49771944270))).map Grid.toRows)
private def box27031_11_gram160_run0 : Option (Grid 12) := box27031_11_gram160_run0Rows.map Grid.ofRows
private theorem box27031_11_gram160_run0_eq : (box27031_11_gram159_left.bind (run row27031Orientation.signs 22 0x109390439372907292a1a971934173a032a0a270a3407340a1409174a074a471734171402140a49771944270)) = box27031_11_gram160_run0 := by decide +kernel

private theorem box27031_11_gram160_run : box27031_11_gram159_left.bind (run row27031Orientation.signs 22 0x109390439372907292a1a971934173a032a0a270a3407340a1409174a074a471734171402140a49771944270) = box27031_11_gram160_run0 :=
  box27031_11_gram160_run0_eq

def box27031_11_gram160 : Tree 12 := .close 22 0x109390439372907292a1a971934173a032a0a270a3407340a1409174a074a471734171402140a49771944270
private theorem box27031_11_gram160_checked : box27031_11_gram160.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram159_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram160_run (by decide +kernel)

private def box27031_11_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram159_right.bind (run row27031Orientation.signs 14 0x947292a1a97174a042a0a470a270a14091742174a074a47142707140))).map Grid.toRows)
private def box27031_11_gram161_run0 : Option (Grid 12) := box27031_11_gram161_run0Rows.map Grid.ofRows
private theorem box27031_11_gram161_run0_eq : (box27031_11_gram159_right.bind (run row27031Orientation.signs 14 0x947292a1a97174a042a0a470a270a14091742174a074a47142707140)) = box27031_11_gram161_run0 := by decide +kernel

private theorem box27031_11_gram161_run : box27031_11_gram159_right.bind (run row27031Orientation.signs 14 0x947292a1a97174a042a0a470a270a14091742174a074a47142707140) = box27031_11_gram161_run0 :=
  box27031_11_gram161_run0_eq

def box27031_11_gram161 : Tree 12 := .close 14 0x947292a1a97174a042a0a470a270a14091742174a074a47142707140
private theorem box27031_11_gram161_checked : box27031_11_gram161.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram159_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram161_run (by decide +kernel)

def box27031_11_gram159 : Tree 12 := .split 7 0x42317130213032a0a27042707320 4 7 (-139699185165479) box27031_11_gram160 box27031_11_gram161
private theorem box27031_11_gram159_checked : box27031_11_gram159.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram155_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram159_run box27031_11_gram159_left_eq box27031_11_gram159_right_eq box27031_11_gram160_checked box27031_11_gram161_checked

def box27031_11_gram155 : Tree 12 := .split 2 0xa130a310 0 7 (94017899261326) box27031_11_gram156 box27031_11_gram159
private theorem box27031_11_gram155_checked : box27031_11_gram155.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram154_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram155_run box27031_11_gram155_left_eq box27031_11_gram155_right_eq box27031_11_gram156_checked box27031_11_gram159_checked

private def box27031_11_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram154_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_11_gram162_run0 : Option (Grid 12) := box27031_11_gram162_run0Rows.map Grid.ofRows
private theorem box27031_11_gram162_run0_eq : (box27031_11_gram154_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_11_gram162_run0 := by decide +kernel

private theorem box27031_11_gram162_run : box27031_11_gram154_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_11_gram162_run0 :=
  box27031_11_gram162_run0_eq

private def box27031_11_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram162_run0 0 0 0 7 (94017899261326) false).map Grid.toRows)
private def box27031_11_gram162_left : Option (Grid 12) := box27031_11_gram162_leftRows.map Grid.ofRows
private theorem box27031_11_gram162_left_eq : splitChild? row27031Orientation.signs box27031_11_gram162_run0 0 0 0 7 (94017899261326) false = box27031_11_gram162_left := by decide +kernel

private def box27031_11_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram162_run0 0 0 0 7 (94017899261326) true).map Grid.toRows)
private def box27031_11_gram162_right : Option (Grid 12) := box27031_11_gram162_rightRows.map Grid.ofRows
private theorem box27031_11_gram162_right_eq : splitChild? row27031Orientation.signs box27031_11_gram162_run0 0 0 0 7 (94017899261326) true = box27031_11_gram162_right := by decide +kernel

private def box27031_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram162_left.bind (run row27031Orientation.signs 5 0xa07474a9a49774a0a470))).map Grid.toRows)
private def box27031_11_gram163_run0 : Option (Grid 12) := box27031_11_gram163_run0Rows.map Grid.ofRows
private theorem box27031_11_gram163_run0_eq : (box27031_11_gram162_left.bind (run row27031Orientation.signs 5 0xa07474a9a49774a0a470)) = box27031_11_gram163_run0 := by decide +kernel

private theorem box27031_11_gram163_run : box27031_11_gram162_left.bind (run row27031Orientation.signs 5 0xa07474a9a49774a0a470) = box27031_11_gram163_run0 :=
  box27031_11_gram163_run0_eq

def box27031_11_gram163 : Tree 12 := .close 5 0xa07474a9a49774a0a470
private theorem box27031_11_gram163_checked : box27031_11_gram163.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram162_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram163_run (by decide +kernel)

private def box27031_11_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram162_right.bind (run row27031Orientation.signs 13 0x7420429792a1a1402140a974917442a0a470a270714071307320))).map Grid.toRows)
private def box27031_11_gram164_run0 : Option (Grid 12) := box27031_11_gram164_run0Rows.map Grid.ofRows
private theorem box27031_11_gram164_run0_eq : (box27031_11_gram162_right.bind (run row27031Orientation.signs 13 0x7420429792a1a1402140a974917442a0a470a270714071307320)) = box27031_11_gram164_run0 := by decide +kernel

private theorem box27031_11_gram164_run : box27031_11_gram162_right.bind (run row27031Orientation.signs 13 0x7420429792a1a1402140a974917442a0a470a270714071307320) = box27031_11_gram164_run0 :=
  box27031_11_gram164_run0_eq

def box27031_11_gram164 : Tree 12 := .close 13 0x7420429792a1a1402140a974917442a0a470a270714071307320
private theorem box27031_11_gram164_checked : box27031_11_gram164.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram162_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram164_run (by decide +kernel)

def box27031_11_gram162 : Tree 12 := .split 1 0xa430 0 7 (94017899261326) box27031_11_gram163 box27031_11_gram164
private theorem box27031_11_gram162_checked : box27031_11_gram162.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram154_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram162_run box27031_11_gram162_left_eq box27031_11_gram162_right_eq box27031_11_gram163_checked box27031_11_gram164_checked

def box27031_11_gram154 : Tree 12 := .split 0 0x0 0 10 (-91259811462815) box27031_11_gram155 box27031_11_gram162
private theorem box27031_11_gram154_checked : box27031_11_gram154.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram138_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram154_run box27031_11_gram154_left_eq box27031_11_gram154_right_eq box27031_11_gram155_checked box27031_11_gram162_checked

def box27031_11_gram138 : Tree 12 := .split 1 0x7340 4 7 (-162539828117555) box27031_11_gram139 box27031_11_gram154
private theorem box27031_11_gram138_checked : box27031_11_gram138.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram114_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram138_run box27031_11_gram138_left_eq box27031_11_gram138_right_eq box27031_11_gram139_checked box27031_11_gram154_checked

def box27031_11_gram114 : Tree 12 := .split 0 0x0 0 7 (71177256309250) box27031_11_gram115 box27031_11_gram138
private theorem box27031_11_gram114_checked : box27031_11_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram113_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram114_run box27031_11_gram114_left_eq box27031_11_gram114_right_eq box27031_11_gram115_checked box27031_11_gram138_checked

private def box27031_11_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram113_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_11_gram165_run0 : Option (Grid 12) := box27031_11_gram165_run0Rows.map Grid.ofRows
private theorem box27031_11_gram165_run0_eq : (box27031_11_gram113_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_11_gram165_run0 := by decide +kernel

private theorem box27031_11_gram165_run : box27031_11_gram113_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_11_gram165_run0 :=
  box27031_11_gram165_run0_eq

private def box27031_11_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram165_run0 0 0 0 7 (71177256309250) false).map Grid.toRows)
private def box27031_11_gram165_left : Option (Grid 12) := box27031_11_gram165_leftRows.map Grid.ofRows
private theorem box27031_11_gram165_left_eq : splitChild? row27031Orientation.signs box27031_11_gram165_run0 0 0 0 7 (71177256309250) false = box27031_11_gram165_left := by decide +kernel

private def box27031_11_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram165_run0 0 0 0 7 (71177256309250) true).map Grid.toRows)
private def box27031_11_gram165_right : Option (Grid 12) := box27031_11_gram165_rightRows.map Grid.ofRows
private theorem box27031_11_gram165_right_eq : splitChild? row27031Orientation.signs box27031_11_gram165_run0 0 0 0 7 (71177256309250) true = box27031_11_gram165_right := by decide +kernel

private def box27031_11_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram165_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_11_gram166_run0 : Option (Grid 12) := box27031_11_gram166_run0Rows.map Grid.ofRows
private theorem box27031_11_gram166_run0_eq : (box27031_11_gram165_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_11_gram166_run0 := by decide +kernel

private theorem box27031_11_gram166_run : box27031_11_gram165_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_11_gram166_run0 :=
  box27031_11_gram166_run0_eq

private def box27031_11_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram166_run0 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27031_11_gram166_left : Option (Grid 12) := box27031_11_gram166_leftRows.map Grid.ofRows
private theorem box27031_11_gram166_left_eq : splitChild? row27031Orientation.signs box27031_11_gram166_run0 0 0 4 7 (-162539828117555) false = box27031_11_gram166_left := by decide +kernel

private def box27031_11_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram166_run0 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27031_11_gram166_right : Option (Grid 12) := box27031_11_gram166_rightRows.map Grid.ofRows
private theorem box27031_11_gram166_right_eq : splitChild? row27031Orientation.signs box27031_11_gram166_run0 0 0 4 7 (-162539828117555) true = box27031_11_gram166_right := by decide +kernel

private def box27031_11_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram166_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470))).map Grid.toRows)
private def box27031_11_gram167_run0 : Option (Grid 12) := box27031_11_gram167_run0Rows.map Grid.ofRows
private theorem box27031_11_gram167_run0_eq : (box27031_11_gram166_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470)) = box27031_11_gram167_run0 := by decide +kernel

private theorem box27031_11_gram167_run : box27031_11_gram166_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470) = box27031_11_gram167_run0 :=
  box27031_11_gram167_run0_eq

def box27031_11_gram167 : Tree 12 := .close 4 0xa497a940a497a470
private theorem box27031_11_gram167_checked : box27031_11_gram167.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram166_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram167_run (by decide +kernel)

private def box27031_11_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram166_right.bind (run row27031Orientation.signs 11 0xa094a974a074907474a0a47074a9a497a97474a0a470))).map Grid.toRows)
private def box27031_11_gram168_run0 : Option (Grid 12) := box27031_11_gram168_run0Rows.map Grid.ofRows
private theorem box27031_11_gram168_run0_eq : (box27031_11_gram166_right.bind (run row27031Orientation.signs 11 0xa094a974a074907474a0a47074a9a497a97474a0a470)) = box27031_11_gram168_run0 := by decide +kernel

private theorem box27031_11_gram168_run : box27031_11_gram166_right.bind (run row27031Orientation.signs 11 0xa094a974a074907474a0a47074a9a497a97474a0a470) = box27031_11_gram168_run0 :=
  box27031_11_gram168_run0_eq

def box27031_11_gram168 : Tree 12 := .close 11 0xa094a974a074907474a0a47074a9a497a97474a0a470
private theorem box27031_11_gram168_checked : box27031_11_gram168.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram166_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram168_run (by decide +kernel)

def box27031_11_gram166 : Tree 12 := .split 1 0x90a7 4 7 (-162539828117555) box27031_11_gram167 box27031_11_gram168
private theorem box27031_11_gram166_checked : box27031_11_gram166.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram165_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram166_run box27031_11_gram166_left_eq box27031_11_gram166_right_eq box27031_11_gram167_checked box27031_11_gram168_checked

private theorem box27031_11_gram169_run : box27031_11_gram165_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram165_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram165_right

private def box27031_11_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram165_right 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27031_11_gram169_left : Option (Grid 12) := box27031_11_gram169_leftRows.map Grid.ofRows
private theorem box27031_11_gram169_left_eq : splitChild? row27031Orientation.signs box27031_11_gram165_right 0 0 4 7 (-162539828117555) false = box27031_11_gram169_left := by decide +kernel

private def box27031_11_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram165_right 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27031_11_gram169_right : Option (Grid 12) := box27031_11_gram169_rightRows.map Grid.ofRows
private theorem box27031_11_gram169_right_eq : splitChild? row27031Orientation.signs box27031_11_gram165_right 0 0 4 7 (-162539828117555) true = box27031_11_gram169_right := by decide +kernel

private def box27031_11_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram169_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_11_gram170_run0 : Option (Grid 12) := box27031_11_gram170_run0Rows.map Grid.ofRows
private theorem box27031_11_gram170_run0_eq : (box27031_11_gram169_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_11_gram170_run0 := by decide +kernel

private theorem box27031_11_gram170_run : box27031_11_gram169_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_11_gram170_run0 :=
  box27031_11_gram170_run0_eq

private def box27031_11_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram170_run0 0 0 0 10 (-44475290439258) false).map Grid.toRows)
private def box27031_11_gram170_left : Option (Grid 12) := box27031_11_gram170_leftRows.map Grid.ofRows
private theorem box27031_11_gram170_left_eq : splitChild? row27031Orientation.signs box27031_11_gram170_run0 0 0 0 10 (-44475290439258) false = box27031_11_gram170_left := by decide +kernel

private def box27031_11_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram170_run0 0 0 0 10 (-44475290439258) true).map Grid.toRows)
private def box27031_11_gram170_right : Option (Grid 12) := box27031_11_gram170_rightRows.map Grid.ofRows
private theorem box27031_11_gram170_right_eq : splitChild? row27031Orientation.signs box27031_11_gram170_run0 0 0 0 10 (-44475290439258) true = box27031_11_gram170_right := by decide +kernel

private theorem box27031_11_gram171_run : box27031_11_gram170_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram170_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram170_left

private def box27031_11_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram170_left 0 0 0 7 (94017899261326) false).map Grid.toRows)
private def box27031_11_gram171_left : Option (Grid 12) := box27031_11_gram171_leftRows.map Grid.ofRows
private theorem box27031_11_gram171_left_eq : splitChild? row27031Orientation.signs box27031_11_gram170_left 0 0 0 7 (94017899261326) false = box27031_11_gram171_left := by decide +kernel

private def box27031_11_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram170_left 0 0 0 7 (94017899261326) true).map Grid.toRows)
private def box27031_11_gram171_right : Option (Grid 12) := box27031_11_gram171_rightRows.map Grid.ofRows
private theorem box27031_11_gram171_right_eq : splitChild? row27031Orientation.signs box27031_11_gram170_left 0 0 0 7 (94017899261326) true = box27031_11_gram171_right := by decide +kernel

private def box27031_11_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram171_left.bind (run row27031Orientation.signs 3 0x90a7a470a270))).map Grid.toRows)
private def box27031_11_gram172_run0 : Option (Grid 12) := box27031_11_gram172_run0Rows.map Grid.ofRows
private theorem box27031_11_gram172_run0_eq : (box27031_11_gram171_left.bind (run row27031Orientation.signs 3 0x90a7a470a270)) = box27031_11_gram172_run0 := by decide +kernel

private theorem box27031_11_gram172_run : box27031_11_gram171_left.bind (run row27031Orientation.signs 3 0x90a7a470a270) = box27031_11_gram172_run0 :=
  box27031_11_gram172_run0_eq

private def box27031_11_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram172_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram172_left : Option (Grid 12) := box27031_11_gram172_leftRows.map Grid.ofRows
private theorem box27031_11_gram172_left_eq : splitChild? row27031Orientation.signs box27031_11_gram172_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram172_left := by decide +kernel

private def box27031_11_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram172_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram172_right : Option (Grid 12) := box27031_11_gram172_rightRows.map Grid.ofRows
private theorem box27031_11_gram172_right_eq : splitChild? row27031Orientation.signs box27031_11_gram172_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram172_right := by decide +kernel

private def box27031_11_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram172_left.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a497))).map Grid.toRows)
private def box27031_11_gram173_run0 : Option (Grid 12) := box27031_11_gram173_run0Rows.map Grid.ofRows
private theorem box27031_11_gram173_run0_eq : (box27031_11_gram172_left.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a497)) = box27031_11_gram173_run0 := by decide +kernel

private theorem box27031_11_gram173_run : box27031_11_gram172_left.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a497) = box27031_11_gram173_run0 :=
  box27031_11_gram173_run0_eq

def box27031_11_gram173 : Tree 12 := .close 6 0x209792a490a4a97442a0a497
private theorem box27031_11_gram173_checked : box27031_11_gram173.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram172_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram173_run (by decide +kernel)

private def box27031_11_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram172_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_11_gram174_run0 : Option (Grid 12) := box27031_11_gram174_run0Rows.map Grid.ofRows
private theorem box27031_11_gram174_run0_eq : (box27031_11_gram172_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_11_gram174_run0 := by decide +kernel

private theorem box27031_11_gram174_run : box27031_11_gram172_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_11_gram174_run0 :=
  box27031_11_gram174_run0_eq

def box27031_11_gram174 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_11_gram174_checked : box27031_11_gram174.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram172_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram174_run (by decide +kernel)

def box27031_11_gram172 : Tree 12 := .split 3 0x90a7a470a270 4 7 (-185380471069631) box27031_11_gram173 box27031_11_gram174
private theorem box27031_11_gram172_checked : box27031_11_gram172.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram171_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram172_run box27031_11_gram172_left_eq box27031_11_gram172_right_eq box27031_11_gram173_checked box27031_11_gram174_checked

private def box27031_11_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram171_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_11_gram175_run0 : Option (Grid 12) := box27031_11_gram175_run0Rows.map Grid.ofRows
private theorem box27031_11_gram175_run0_eq : (box27031_11_gram171_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_11_gram175_run0 := by decide +kernel

private theorem box27031_11_gram175_run : box27031_11_gram171_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_11_gram175_run0 :=
  box27031_11_gram175_run0_eq

private def box27031_11_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram175_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram175_left : Option (Grid 12) := box27031_11_gram175_leftRows.map Grid.ofRows
private theorem box27031_11_gram175_left_eq : splitChild? row27031Orientation.signs box27031_11_gram175_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram175_left := by decide +kernel

private def box27031_11_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram175_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram175_right : Option (Grid 12) := box27031_11_gram175_rightRows.map Grid.ofRows
private theorem box27031_11_gram175_right_eq : splitChild? row27031Orientation.signs box27031_11_gram175_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram175_right := by decide +kernel

private def box27031_11_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram175_left.bind (run row27031Orientation.signs 7 0x9074907292a090a4a974a497a470))).map Grid.toRows)
private def box27031_11_gram176_run0 : Option (Grid 12) := box27031_11_gram176_run0Rows.map Grid.ofRows
private theorem box27031_11_gram176_run0_eq : (box27031_11_gram175_left.bind (run row27031Orientation.signs 7 0x9074907292a090a4a974a497a470)) = box27031_11_gram176_run0 := by decide +kernel

private theorem box27031_11_gram176_run : box27031_11_gram175_left.bind (run row27031Orientation.signs 7 0x9074907292a090a4a974a497a470) = box27031_11_gram176_run0 :=
  box27031_11_gram176_run0_eq

def box27031_11_gram176 : Tree 12 := .close 7 0x9074907292a090a4a974a497a470
private theorem box27031_11_gram176_checked : box27031_11_gram176.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram175_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram176_run (by decide +kernel)

private def box27031_11_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram175_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_11_gram177_run0 : Option (Grid 12) := box27031_11_gram177_run0Rows.map Grid.ofRows
private theorem box27031_11_gram177_run0_eq : (box27031_11_gram175_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_11_gram177_run0 := by decide +kernel

private theorem box27031_11_gram177_run : box27031_11_gram175_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_11_gram177_run0 :=
  box27031_11_gram177_run0_eq

def box27031_11_gram177 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_11_gram177_checked : box27031_11_gram177.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram175_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram177_run (by decide +kernel)

def box27031_11_gram175 : Tree 12 := .split 2 0x90a7a270 4 7 (-185380471069631) box27031_11_gram176 box27031_11_gram177
private theorem box27031_11_gram175_checked : box27031_11_gram175.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram171_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram175_run box27031_11_gram175_left_eq box27031_11_gram175_right_eq box27031_11_gram176_checked box27031_11_gram177_checked

def box27031_11_gram171 : Tree 12 := .split 0 0x0 0 7 (94017899261326) box27031_11_gram172 box27031_11_gram175
private theorem box27031_11_gram171_checked : box27031_11_gram171.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram170_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram171_run box27031_11_gram171_left_eq box27031_11_gram171_right_eq box27031_11_gram172_checked box27031_11_gram175_checked

private def box27031_11_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram170_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_11_gram178_run0 : Option (Grid 12) := box27031_11_gram178_run0Rows.map Grid.ofRows
private theorem box27031_11_gram178_run0_eq : (box27031_11_gram170_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_11_gram178_run0 := by decide +kernel

private theorem box27031_11_gram178_run : box27031_11_gram170_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_11_gram178_run0 :=
  box27031_11_gram178_run0_eq

private def box27031_11_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram178_run0 0 0 0 7 (94017899261326) false).map Grid.toRows)
private def box27031_11_gram178_left : Option (Grid 12) := box27031_11_gram178_leftRows.map Grid.ofRows
private theorem box27031_11_gram178_left_eq : splitChild? row27031Orientation.signs box27031_11_gram178_run0 0 0 0 7 (94017899261326) false = box27031_11_gram178_left := by decide +kernel

private def box27031_11_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram178_run0 0 0 0 7 (94017899261326) true).map Grid.toRows)
private def box27031_11_gram178_right : Option (Grid 12) := box27031_11_gram178_rightRows.map Grid.ofRows
private theorem box27031_11_gram178_right_eq : splitChild? row27031Orientation.signs box27031_11_gram178_run0 0 0 0 7 (94017899261326) true = box27031_11_gram178_right := by decide +kernel

private def box27031_11_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram178_left.bind (run row27031Orientation.signs 7 0x91747130734073a0a340a470a270))).map Grid.toRows)
private def box27031_11_gram179_run0 : Option (Grid 12) := box27031_11_gram179_run0Rows.map Grid.ofRows
private theorem box27031_11_gram179_run0_eq : (box27031_11_gram178_left.bind (run row27031Orientation.signs 7 0x91747130734073a0a340a470a270)) = box27031_11_gram179_run0 := by decide +kernel

private theorem box27031_11_gram179_run : box27031_11_gram178_left.bind (run row27031Orientation.signs 7 0x91747130734073a0a340a470a270) = box27031_11_gram179_run0 :=
  box27031_11_gram179_run0_eq

private def box27031_11_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram179_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram179_left : Option (Grid 12) := box27031_11_gram179_leftRows.map Grid.ofRows
private theorem box27031_11_gram179_left_eq : splitChild? row27031Orientation.signs box27031_11_gram179_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram179_left := by decide +kernel

private def box27031_11_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram179_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram179_right : Option (Grid 12) := box27031_11_gram179_rightRows.map Grid.ofRows
private theorem box27031_11_gram179_right_eq : splitChild? row27031Orientation.signs box27031_11_gram179_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram179_right := by decide +kernel

private def box27031_11_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram179_left.bind (run row27031Orientation.signs 8 0x9074907292a0a97090a4a97490717140))).map Grid.toRows)
private def box27031_11_gram180_run0 : Option (Grid 12) := box27031_11_gram180_run0Rows.map Grid.ofRows
private theorem box27031_11_gram180_run0_eq : (box27031_11_gram179_left.bind (run row27031Orientation.signs 8 0x9074907292a0a97090a4a97490717140)) = box27031_11_gram180_run0 := by decide +kernel

private theorem box27031_11_gram180_run : box27031_11_gram179_left.bind (run row27031Orientation.signs 8 0x9074907292a0a97090a4a97490717140) = box27031_11_gram180_run0 :=
  box27031_11_gram180_run0_eq

def box27031_11_gram180 : Tree 12 := .close 8 0x9074907292a0a97090a4a97490717140
private theorem box27031_11_gram180_checked : box27031_11_gram180.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram179_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram180_run (by decide +kernel)

private def box27031_11_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram179_right.bind (run row27031Orientation.signs 7 0x209792a490a4a974907142a0a470))).map Grid.toRows)
private def box27031_11_gram181_run0 : Option (Grid 12) := box27031_11_gram181_run0Rows.map Grid.ofRows
private theorem box27031_11_gram181_run0_eq : (box27031_11_gram179_right.bind (run row27031Orientation.signs 7 0x209792a490a4a974907142a0a470)) = box27031_11_gram181_run0 := by decide +kernel

private theorem box27031_11_gram181_run : box27031_11_gram179_right.bind (run row27031Orientation.signs 7 0x209792a490a4a974907142a0a470) = box27031_11_gram181_run0 :=
  box27031_11_gram181_run0_eq

def box27031_11_gram181 : Tree 12 := .close 7 0x209792a490a4a974907142a0a470
private theorem box27031_11_gram181_checked : box27031_11_gram181.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram179_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram181_run (by decide +kernel)

def box27031_11_gram179 : Tree 12 := .split 7 0x91747130734073a0a340a470a270 4 7 (-185380471069631) box27031_11_gram180 box27031_11_gram181
private theorem box27031_11_gram179_checked : box27031_11_gram179.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram178_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram179_run box27031_11_gram179_left_eq box27031_11_gram179_right_eq box27031_11_gram180_checked box27031_11_gram181_checked

private def box27031_11_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram178_right.bind (run row27031Orientation.signs 3 0x90a773a0a270))).map Grid.toRows)
private def box27031_11_gram182_run0 : Option (Grid 12) := box27031_11_gram182_run0Rows.map Grid.ofRows
private theorem box27031_11_gram182_run0_eq : (box27031_11_gram178_right.bind (run row27031Orientation.signs 3 0x90a773a0a270)) = box27031_11_gram182_run0 := by decide +kernel

private theorem box27031_11_gram182_run : box27031_11_gram178_right.bind (run row27031Orientation.signs 3 0x90a773a0a270) = box27031_11_gram182_run0 :=
  box27031_11_gram182_run0_eq

private def box27031_11_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram182_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram182_left : Option (Grid 12) := box27031_11_gram182_leftRows.map Grid.ofRows
private theorem box27031_11_gram182_left_eq : splitChild? row27031Orientation.signs box27031_11_gram182_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram182_left := by decide +kernel

private def box27031_11_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram182_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram182_right : Option (Grid 12) := box27031_11_gram182_rightRows.map Grid.ofRows
private theorem box27031_11_gram182_right_eq : splitChild? row27031Orientation.signs box27031_11_gram182_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram182_right := by decide +kernel

private def box27031_11_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram182_left.bind (run row27031Orientation.signs 20 0x904393729072934192a0914090a4a9749174907232a0a34092a790a7a4977194a974a47073407140))).map Grid.toRows)
private def box27031_11_gram183_run0 : Option (Grid 12) := box27031_11_gram183_run0Rows.map Grid.ofRows
private theorem box27031_11_gram183_run0_eq : (box27031_11_gram182_left.bind (run row27031Orientation.signs 20 0x904393729072934192a0914090a4a9749174907232a0a34092a790a7a4977194a974a47073407140)) = box27031_11_gram183_run0 := by decide +kernel

private theorem box27031_11_gram183_run : box27031_11_gram182_left.bind (run row27031Orientation.signs 20 0x904393729072934192a0914090a4a9749174907232a0a34092a790a7a4977194a974a47073407140) = box27031_11_gram183_run0 :=
  box27031_11_gram183_run0_eq

def box27031_11_gram183 : Tree 12 := .close 20 0x904393729072934192a0914090a4a9749174907232a0a34092a790a7a4977194a974a47073407140
private theorem box27031_11_gram183_checked : box27031_11_gram183.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram182_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram183_run (by decide +kernel)

private def box27031_11_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram182_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470))).map Grid.toRows)
private def box27031_11_gram184_run0 : Option (Grid 12) := box27031_11_gram184_run0Rows.map Grid.ofRows
private theorem box27031_11_gram184_run0_eq : (box27031_11_gram182_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470)) = box27031_11_gram184_run0 := by decide +kernel

private theorem box27031_11_gram184_run : box27031_11_gram182_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470) = box27031_11_gram184_run0 :=
  box27031_11_gram184_run0_eq

def box27031_11_gram184 : Tree 12 := .close 5 0xa92092a790a4a974a470
private theorem box27031_11_gram184_checked : box27031_11_gram184.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram182_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram184_run (by decide +kernel)

def box27031_11_gram182 : Tree 12 := .split 3 0x90a773a0a270 4 7 (-185380471069631) box27031_11_gram183 box27031_11_gram184
private theorem box27031_11_gram182_checked : box27031_11_gram182.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram178_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram182_run box27031_11_gram182_left_eq box27031_11_gram182_right_eq box27031_11_gram183_checked box27031_11_gram184_checked

def box27031_11_gram178 : Tree 12 := .split 1 0xa430 0 7 (94017899261326) box27031_11_gram179 box27031_11_gram182
private theorem box27031_11_gram178_checked : box27031_11_gram178.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram170_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram178_run box27031_11_gram178_left_eq box27031_11_gram178_right_eq box27031_11_gram179_checked box27031_11_gram182_checked

def box27031_11_gram170 : Tree 12 := .split 1 0xa497 0 10 (-44475290439258) box27031_11_gram171 box27031_11_gram178
private theorem box27031_11_gram170_checked : box27031_11_gram170.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram169_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram170_run box27031_11_gram170_left_eq box27031_11_gram170_right_eq box27031_11_gram171_checked box27031_11_gram178_checked

private theorem box27031_11_gram185_run : box27031_11_gram169_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram169_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram169_right

private def box27031_11_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram169_right 0 0 0 10 (-44475290439258) false).map Grid.toRows)
private def box27031_11_gram185_left : Option (Grid 12) := box27031_11_gram185_leftRows.map Grid.ofRows
private theorem box27031_11_gram185_left_eq : splitChild? row27031Orientation.signs box27031_11_gram169_right 0 0 0 10 (-44475290439258) false = box27031_11_gram185_left := by decide +kernel

private def box27031_11_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram169_right 0 0 0 10 (-44475290439258) true).map Grid.toRows)
private def box27031_11_gram185_right : Option (Grid 12) := box27031_11_gram185_rightRows.map Grid.ofRows
private theorem box27031_11_gram185_right_eq : splitChild? row27031Orientation.signs box27031_11_gram169_right 0 0 0 10 (-44475290439258) true = box27031_11_gram185_right := by decide +kernel

private def box27031_11_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram185_left.bind (run row27031Orientation.signs 29 0x209792a490a4907470a2a972907292a121a0a940a240a140a4204297907292a1a9719041917471407130734073a021a0a340a14042a0a470a270))).map Grid.toRows)
private def box27031_11_gram186_run0 : Option (Grid 12) := box27031_11_gram186_run0Rows.map Grid.ofRows
private theorem box27031_11_gram186_run0_eq : (box27031_11_gram185_left.bind (run row27031Orientation.signs 29 0x209792a490a4907470a2a972907292a121a0a940a240a140a4204297907292a1a9719041917471407130734073a021a0a340a14042a0a470a270)) = box27031_11_gram186_run0 := by decide +kernel

private theorem box27031_11_gram186_run : box27031_11_gram185_left.bind (run row27031Orientation.signs 29 0x209792a490a4907470a2a972907292a121a0a940a240a140a4204297907292a1a9719041917471407130734073a021a0a340a14042a0a470a270) = box27031_11_gram186_run0 :=
  box27031_11_gram186_run0_eq

def box27031_11_gram186 : Tree 12 := .close 29 0x209792a490a4907470a2a972907292a121a0a940a240a140a4204297907292a1a9719041917471407130734073a021a0a340a14042a0a470a270
private theorem box27031_11_gram186_checked : box27031_11_gram186.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram185_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram186_run (by decide +kernel)

private def box27031_11_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram185_right.bind (run row27031Orientation.signs 8 0x917471407130734073a0a340a140a470))).map Grid.toRows)
private def box27031_11_gram187_run0 : Option (Grid 12) := box27031_11_gram187_run0Rows.map Grid.ofRows
private theorem box27031_11_gram187_run0_eq : (box27031_11_gram185_right.bind (run row27031Orientation.signs 8 0x917471407130734073a0a340a140a470)) = box27031_11_gram187_run0 := by decide +kernel

private theorem box27031_11_gram187_run : box27031_11_gram185_right.bind (run row27031Orientation.signs 8 0x917471407130734073a0a340a140a470) = box27031_11_gram187_run0 :=
  box27031_11_gram187_run0_eq

private def box27031_11_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram187_run0 0 0 0 7 (94017899261326) false).map Grid.toRows)
private def box27031_11_gram187_left : Option (Grid 12) := box27031_11_gram187_leftRows.map Grid.ofRows
private theorem box27031_11_gram187_left_eq : splitChild? row27031Orientation.signs box27031_11_gram187_run0 0 0 0 7 (94017899261326) false = box27031_11_gram187_left := by decide +kernel

private def box27031_11_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram187_run0 0 0 0 7 (94017899261326) true).map Grid.toRows)
private def box27031_11_gram187_right : Option (Grid 12) := box27031_11_gram187_rightRows.map Grid.ofRows
private theorem box27031_11_gram187_right_eq : splitChild? row27031Orientation.signs box27031_11_gram187_run0 0 0 0 7 (94017899261326) true = box27031_11_gram187_right := by decide +kernel

private def box27031_11_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram187_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a2707140))).map Grid.toRows)
private def box27031_11_gram188_run0 : Option (Grid 12) := box27031_11_gram188_run0Rows.map Grid.ofRows
private theorem box27031_11_gram188_run0_eq : (box27031_11_gram187_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a2707140)) = box27031_11_gram188_run0 := by decide +kernel

private theorem box27031_11_gram188_run : box27031_11_gram187_left.bind (run row27031Orientation.signs 8 0x7420429792a1a97142a021a0a2707140) = box27031_11_gram188_run0 :=
  box27031_11_gram188_run0_eq

def box27031_11_gram188 : Tree 12 := .close 8 0x7420429792a1a97142a021a0a2707140
private theorem box27031_11_gram188_checked : box27031_11_gram188.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram187_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram188_run (by decide +kernel)

private def box27031_11_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram187_right.bind (run row27031Orientation.signs 7 0x429792a1a97142a021a0a2707140))).map Grid.toRows)
private def box27031_11_gram189_run0 : Option (Grid 12) := box27031_11_gram189_run0Rows.map Grid.ofRows
private theorem box27031_11_gram189_run0_eq : (box27031_11_gram187_right.bind (run row27031Orientation.signs 7 0x429792a1a97142a021a0a2707140)) = box27031_11_gram189_run0 := by decide +kernel

private theorem box27031_11_gram189_run : box27031_11_gram187_right.bind (run row27031Orientation.signs 7 0x429792a1a97142a021a0a2707140) = box27031_11_gram189_run0 :=
  box27031_11_gram189_run0_eq

def box27031_11_gram189 : Tree 12 := .close 7 0x429792a1a97142a021a0a2707140
private theorem box27031_11_gram189_checked : box27031_11_gram189.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram187_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram189_run (by decide +kernel)

def box27031_11_gram187 : Tree 12 := .split 8 0x917471407130734073a0a340a140a470 0 7 (94017899261326) box27031_11_gram188 box27031_11_gram189
private theorem box27031_11_gram187_checked : box27031_11_gram187.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram185_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram187_run box27031_11_gram187_left_eq box27031_11_gram187_right_eq box27031_11_gram188_checked box27031_11_gram189_checked

def box27031_11_gram185 : Tree 12 := .split 0 0x0 0 10 (-44475290439258) box27031_11_gram186 box27031_11_gram187
private theorem box27031_11_gram185_checked : box27031_11_gram185.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram169_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram185_run box27031_11_gram185_left_eq box27031_11_gram185_right_eq box27031_11_gram186_checked box27031_11_gram187_checked

def box27031_11_gram169 : Tree 12 := .split 0 0x0 4 7 (-162539828117555) box27031_11_gram170 box27031_11_gram185
private theorem box27031_11_gram169_checked : box27031_11_gram169.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram165_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram169_run box27031_11_gram169_left_eq box27031_11_gram169_right_eq box27031_11_gram170_checked box27031_11_gram185_checked

def box27031_11_gram165 : Tree 12 := .split 1 0xa430 0 7 (71177256309250) box27031_11_gram166 box27031_11_gram169
private theorem box27031_11_gram165_checked : box27031_11_gram165.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram113_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram165_run box27031_11_gram165_left_eq box27031_11_gram165_right_eq box27031_11_gram166_checked box27031_11_gram169_checked

def box27031_11_gram113 : Tree 12 := .split 2 0xa4977194 0 10 (-67867550951036) box27031_11_gram114 box27031_11_gram165
private theorem box27031_11_gram113_checked : box27031_11_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram112_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram113_run box27031_11_gram113_left_eq box27031_11_gram113_right_eq box27031_11_gram114_checked box27031_11_gram165_checked

private def box27031_11_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram112_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_11_gram190_run0 : Option (Grid 12) := box27031_11_gram190_run0Rows.map Grid.ofRows
private theorem box27031_11_gram190_run0_eq : (box27031_11_gram112_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_11_gram190_run0 := by decide +kernel

private theorem box27031_11_gram190_run : box27031_11_gram112_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_11_gram190_run0 :=
  box27031_11_gram190_run0_eq

private def box27031_11_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram190_run0 0 0 0 10 (-67867550951036) false).map Grid.toRows)
private def box27031_11_gram190_left : Option (Grid 12) := box27031_11_gram190_leftRows.map Grid.ofRows
private theorem box27031_11_gram190_left_eq : splitChild? row27031Orientation.signs box27031_11_gram190_run0 0 0 0 10 (-67867550951036) false = box27031_11_gram190_left := by decide +kernel

private def box27031_11_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram190_run0 0 0 0 10 (-67867550951036) true).map Grid.toRows)
private def box27031_11_gram190_right : Option (Grid 12) := box27031_11_gram190_rightRows.map Grid.ofRows
private theorem box27031_11_gram190_right_eq : splitChild? row27031Orientation.signs box27031_11_gram190_run0 0 0 0 10 (-67867550951036) true = box27031_11_gram190_right := by decide +kernel

private def box27031_11_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram190_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_11_gram191_run0 : Option (Grid 12) := box27031_11_gram191_run0Rows.map Grid.ofRows
private theorem box27031_11_gram191_run0_eq : (box27031_11_gram190_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_11_gram191_run0 := by decide +kernel

private theorem box27031_11_gram191_run : box27031_11_gram190_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_11_gram191_run0 :=
  box27031_11_gram191_run0_eq

private def box27031_11_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram191_run0 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box27031_11_gram191_left : Option (Grid 12) := box27031_11_gram191_leftRows.map Grid.ofRows
private theorem box27031_11_gram191_left_eq : splitChild? row27031Orientation.signs box27031_11_gram191_run0 0 0 4 7 (-71177256309251) false = box27031_11_gram191_left := by decide +kernel

private def box27031_11_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram191_run0 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box27031_11_gram191_right : Option (Grid 12) := box27031_11_gram191_rightRows.map Grid.ofRows
private theorem box27031_11_gram191_right_eq : splitChild? row27031Orientation.signs box27031_11_gram191_run0 0 0 4 7 (-71177256309251) true = box27031_11_gram191_right := by decide +kernel

private theorem box27031_11_gram192_run : box27031_11_gram191_left.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram191_left :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram191_left

private def box27031_11_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram191_left 0 0 0 7 (71177256309250) false).map Grid.toRows)
private def box27031_11_gram192_left : Option (Grid 12) := box27031_11_gram192_leftRows.map Grid.ofRows
private theorem box27031_11_gram192_left_eq : splitChild? row27031Orientation.signs box27031_11_gram191_left 0 0 0 7 (71177256309250) false = box27031_11_gram192_left := by decide +kernel

private def box27031_11_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram191_left 0 0 0 7 (71177256309250) true).map Grid.toRows)
private def box27031_11_gram192_right : Option (Grid 12) := box27031_11_gram192_rightRows.map Grid.ofRows
private theorem box27031_11_gram192_right_eq : splitChild? row27031Orientation.signs box27031_11_gram191_left 0 0 0 7 (71177256309250) true = box27031_11_gram192_right := by decide +kernel

private def box27031_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram192_left.bind (run row27031Orientation.signs 10 0xa074a041a470a471714071307341734071407120))).map Grid.toRows)
private def box27031_11_gram193_run0 : Option (Grid 12) := box27031_11_gram193_run0Rows.map Grid.ofRows
private theorem box27031_11_gram193_run0_eq : (box27031_11_gram192_left.bind (run row27031Orientation.signs 10 0xa074a041a470a471714071307341734071407120)) = box27031_11_gram193_run0 := by decide +kernel

private theorem box27031_11_gram193_run : box27031_11_gram192_left.bind (run row27031Orientation.signs 10 0xa074a041a470a471714071307341734071407120) = box27031_11_gram193_run0 :=
  box27031_11_gram193_run0_eq

def box27031_11_gram193 : Tree 12 := .close 10 0xa074a041a470a471714071307341734071407120
private theorem box27031_11_gram193_checked : box27031_11_gram193.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram192_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram193_run (by decide +kernel)

private theorem box27031_11_gram194_run : box27031_11_gram192_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram192_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram192_right

private def box27031_11_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram192_right 0 0 0 10 (-91259811462815) false).map Grid.toRows)
private def box27031_11_gram194_left : Option (Grid 12) := box27031_11_gram194_leftRows.map Grid.ofRows
private theorem box27031_11_gram194_left_eq : splitChild? row27031Orientation.signs box27031_11_gram192_right 0 0 0 10 (-91259811462815) false = box27031_11_gram194_left := by decide +kernel

private def box27031_11_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram192_right 0 0 0 10 (-91259811462815) true).map Grid.toRows)
private def box27031_11_gram194_right : Option (Grid 12) := box27031_11_gram194_rightRows.map Grid.ofRows
private theorem box27031_11_gram194_right_eq : splitChild? row27031Orientation.signs box27031_11_gram192_right 0 0 0 10 (-91259811462815) true = box27031_11_gram194_right := by decide +kernel

private def box27031_11_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram194_left.bind (run row27031Orientation.signs 4 0x74a0a470a430a410))).map Grid.toRows)
private def box27031_11_gram195_run0 : Option (Grid 12) := box27031_11_gram195_run0Rows.map Grid.ofRows
private theorem box27031_11_gram195_run0_eq : (box27031_11_gram194_left.bind (run row27031Orientation.signs 4 0x74a0a470a430a410)) = box27031_11_gram195_run0 := by decide +kernel

private theorem box27031_11_gram195_run : box27031_11_gram194_left.bind (run row27031Orientation.signs 4 0x74a0a470a430a410) = box27031_11_gram195_run0 :=
  box27031_11_gram195_run0_eq

def box27031_11_gram195 : Tree 12 := .close 4 0x74a0a470a430a410
private theorem box27031_11_gram195_checked : box27031_11_gram195.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram194_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram195_run (by decide +kernel)

private def box27031_11_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram194_right.bind (run row27031Orientation.signs 4 0x73a0a430a410a310))).map Grid.toRows)
private def box27031_11_gram196_run0 : Option (Grid 12) := box27031_11_gram196_run0Rows.map Grid.ofRows
private theorem box27031_11_gram196_run0_eq : (box27031_11_gram194_right.bind (run row27031Orientation.signs 4 0x73a0a430a410a310)) = box27031_11_gram196_run0 := by decide +kernel

private theorem box27031_11_gram196_run : box27031_11_gram194_right.bind (run row27031Orientation.signs 4 0x73a0a430a410a310) = box27031_11_gram196_run0 :=
  box27031_11_gram196_run0_eq

private def box27031_11_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram196_run0 0 0 0 7 (94017899261326) false).map Grid.toRows)
private def box27031_11_gram196_left : Option (Grid 12) := box27031_11_gram196_leftRows.map Grid.ofRows
private theorem box27031_11_gram196_left_eq : splitChild? row27031Orientation.signs box27031_11_gram196_run0 0 0 0 7 (94017899261326) false = box27031_11_gram196_left := by decide +kernel

private def box27031_11_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram196_run0 0 0 0 7 (94017899261326) true).map Grid.toRows)
private def box27031_11_gram196_right : Option (Grid 12) := box27031_11_gram196_rightRows.map Grid.ofRows
private theorem box27031_11_gram196_right_eq : splitChild? row27031Orientation.signs box27031_11_gram196_run0 0 0 0 7 (94017899261326) true = box27031_11_gram196_right := by decide +kernel

private def box27031_11_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram196_left.bind (run row27031Orientation.signs 2 0xa074a470))).map Grid.toRows)
private def box27031_11_gram197_run0 : Option (Grid 12) := box27031_11_gram197_run0Rows.map Grid.ofRows
private theorem box27031_11_gram197_run0_eq : (box27031_11_gram196_left.bind (run row27031Orientation.signs 2 0xa074a470)) = box27031_11_gram197_run0 := by decide +kernel

private theorem box27031_11_gram197_run : box27031_11_gram196_left.bind (run row27031Orientation.signs 2 0xa074a470) = box27031_11_gram197_run0 :=
  box27031_11_gram197_run0_eq

def box27031_11_gram197 : Tree 12 := .close 2 0xa074a470
private theorem box27031_11_gram197_checked : box27031_11_gram197.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram196_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram197_run (by decide +kernel)

private def box27031_11_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram196_right.bind (run row27031Orientation.signs 14 0x209792a490a4a9749274907474a042a0a470a270a471714071307320))).map Grid.toRows)
private def box27031_11_gram198_run0 : Option (Grid 12) := box27031_11_gram198_run0Rows.map Grid.ofRows
private theorem box27031_11_gram198_run0_eq : (box27031_11_gram196_right.bind (run row27031Orientation.signs 14 0x209792a490a4a9749274907474a042a0a470a270a471714071307320)) = box27031_11_gram198_run0 := by decide +kernel

private theorem box27031_11_gram198_run : box27031_11_gram196_right.bind (run row27031Orientation.signs 14 0x209792a490a4a9749274907474a042a0a470a270a471714071307320) = box27031_11_gram198_run0 :=
  box27031_11_gram198_run0_eq

def box27031_11_gram198 : Tree 12 := .close 14 0x209792a490a4a9749274907474a042a0a470a270a471714071307320
private theorem box27031_11_gram198_checked : box27031_11_gram198.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram196_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram198_run (by decide +kernel)

def box27031_11_gram196 : Tree 12 := .split 4 0x73a0a430a410a310 0 7 (94017899261326) box27031_11_gram197 box27031_11_gram198
private theorem box27031_11_gram196_checked : box27031_11_gram196.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram194_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram196_run box27031_11_gram196_left_eq box27031_11_gram196_right_eq box27031_11_gram197_checked box27031_11_gram198_checked

def box27031_11_gram194 : Tree 12 := .split 0 0x0 0 10 (-91259811462815) box27031_11_gram195 box27031_11_gram196
private theorem box27031_11_gram194_checked : box27031_11_gram194.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram192_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram194_run box27031_11_gram194_left_eq box27031_11_gram194_right_eq box27031_11_gram195_checked box27031_11_gram196_checked

def box27031_11_gram192 : Tree 12 := .split 0 0x0 0 7 (71177256309250) box27031_11_gram193 box27031_11_gram194
private theorem box27031_11_gram192_checked : box27031_11_gram192.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram191_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram192_run box27031_11_gram192_left_eq box27031_11_gram192_right_eq box27031_11_gram193_checked box27031_11_gram194_checked

private def box27031_11_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram191_right.bind (run row27031Orientation.signs 4 0x7341713073417140))).map Grid.toRows)
private def box27031_11_gram199_run0 : Option (Grid 12) := box27031_11_gram199_run0Rows.map Grid.ofRows
private theorem box27031_11_gram199_run0_eq : (box27031_11_gram191_right.bind (run row27031Orientation.signs 4 0x7341713073417140)) = box27031_11_gram199_run0 := by decide +kernel

private theorem box27031_11_gram199_run : box27031_11_gram191_right.bind (run row27031Orientation.signs 4 0x7341713073417140) = box27031_11_gram199_run0 :=
  box27031_11_gram199_run0_eq

private def box27031_11_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram199_run0 0 0 0 7 (71177256309250) false).map Grid.toRows)
private def box27031_11_gram199_left : Option (Grid 12) := box27031_11_gram199_leftRows.map Grid.ofRows
private theorem box27031_11_gram199_left_eq : splitChild? row27031Orientation.signs box27031_11_gram199_run0 0 0 0 7 (71177256309250) false = box27031_11_gram199_left := by decide +kernel

private def box27031_11_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram199_run0 0 0 0 7 (71177256309250) true).map Grid.toRows)
private def box27031_11_gram199_right : Option (Grid 12) := box27031_11_gram199_rightRows.map Grid.ofRows
private theorem box27031_11_gram199_right_eq : splitChild? row27031Orientation.signs box27031_11_gram199_run0 0 0 0 7 (71177256309250) true = box27031_11_gram199_right := by decide +kernel

private def box27031_11_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram199_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_11_gram200_run0 : Option (Grid 12) := box27031_11_gram200_run0Rows.map Grid.ofRows
private theorem box27031_11_gram200_run0_eq : (box27031_11_gram199_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_11_gram200_run0 := by decide +kernel

private theorem box27031_11_gram200_run : box27031_11_gram199_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_11_gram200_run0 :=
  box27031_11_gram200_run0_eq

def box27031_11_gram200 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_11_gram200_checked : box27031_11_gram200.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram199_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram200_run (by decide +kernel)

private def box27031_11_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram199_right.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_11_gram201_run0 : Option (Grid 12) := box27031_11_gram201_run0Rows.map Grid.ofRows
private theorem box27031_11_gram201_run0_eq : (box27031_11_gram199_right.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_11_gram201_run0 := by decide +kernel

private theorem box27031_11_gram201_run : box27031_11_gram199_right.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_11_gram201_run0 :=
  box27031_11_gram201_run0_eq

def box27031_11_gram201 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_11_gram201_checked : box27031_11_gram201.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram199_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram201_run (by decide +kernel)

def box27031_11_gram199 : Tree 12 := .split 4 0x7341713073417140 0 7 (71177256309250) box27031_11_gram200 box27031_11_gram201
private theorem box27031_11_gram199_checked : box27031_11_gram199.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram191_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram199_run box27031_11_gram199_left_eq box27031_11_gram199_right_eq box27031_11_gram200_checked box27031_11_gram201_checked

def box27031_11_gram191 : Tree 12 := .split 2 0xa130a410 4 7 (-71177256309251) box27031_11_gram192 box27031_11_gram199
private theorem box27031_11_gram191_checked : box27031_11_gram191.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram190_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram191_run box27031_11_gram191_left_eq box27031_11_gram191_right_eq box27031_11_gram192_checked box27031_11_gram199_checked

private def box27031_11_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram190_right.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_11_gram202_run0 : Option (Grid 12) := box27031_11_gram202_run0Rows.map Grid.ofRows
private theorem box27031_11_gram202_run0_eq : (box27031_11_gram190_right.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_11_gram202_run0 := by decide +kernel

private theorem box27031_11_gram202_run : box27031_11_gram190_right.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_11_gram202_run0 :=
  box27031_11_gram202_run0_eq

private def box27031_11_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram202_run0 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box27031_11_gram202_left : Option (Grid 12) := box27031_11_gram202_leftRows.map Grid.ofRows
private theorem box27031_11_gram202_left_eq : splitChild? row27031Orientation.signs box27031_11_gram202_run0 0 0 4 7 (-71177256309251) false = box27031_11_gram202_left := by decide +kernel

private def box27031_11_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram202_run0 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box27031_11_gram202_right : Option (Grid 12) := box27031_11_gram202_rightRows.map Grid.ofRows
private theorem box27031_11_gram202_right_eq : splitChild? row27031Orientation.signs box27031_11_gram202_run0 0 0 4 7 (-71177256309251) true = box27031_11_gram202_right := by decide +kernel

private def box27031_11_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram202_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_11_gram203_run0 : Option (Grid 12) := box27031_11_gram203_run0Rows.map Grid.ofRows
private theorem box27031_11_gram203_run0_eq : (box27031_11_gram202_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_11_gram203_run0 := by decide +kernel

private theorem box27031_11_gram203_run : box27031_11_gram202_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_11_gram203_run0 :=
  box27031_11_gram203_run0_eq

private def box27031_11_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram203_run0 0 0 0 7 (71177256309250) false).map Grid.toRows)
private def box27031_11_gram203_left : Option (Grid 12) := box27031_11_gram203_leftRows.map Grid.ofRows
private theorem box27031_11_gram203_left_eq : splitChild? row27031Orientation.signs box27031_11_gram203_run0 0 0 0 7 (71177256309250) false = box27031_11_gram203_left := by decide +kernel

private def box27031_11_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram203_run0 0 0 0 7 (71177256309250) true).map Grid.toRows)
private def box27031_11_gram203_right : Option (Grid 12) := box27031_11_gram203_rightRows.map Grid.ofRows
private theorem box27031_11_gram203_right_eq : splitChild? row27031Orientation.signs box27031_11_gram203_run0 0 0 0 7 (71177256309250) true = box27031_11_gram203_right := by decide +kernel

private def box27031_11_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram203_left.bind (run row27031Orientation.signs 6 0x40a8804384a080a3a340a470))).map Grid.toRows)
private def box27031_11_gram204_run0 : Option (Grid 12) := box27031_11_gram204_run0Rows.map Grid.ofRows
private theorem box27031_11_gram204_run0_eq : (box27031_11_gram203_left.bind (run row27031Orientation.signs 6 0x40a8804384a080a3a340a470)) = box27031_11_gram204_run0 := by decide +kernel

private theorem box27031_11_gram204_run : box27031_11_gram203_left.bind (run row27031Orientation.signs 6 0x40a8804384a080a3a340a470) = box27031_11_gram204_run0 :=
  box27031_11_gram204_run0_eq

def box27031_11_gram204 : Tree 12 := .close 6 0x40a8804384a080a3a340a470
private theorem box27031_11_gram204_checked : box27031_11_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram203_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram204_run (by decide +kernel)

private def box27031_11_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram203_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_11_gram205_run0 : Option (Grid 12) := box27031_11_gram205_run0Rows.map Grid.ofRows
private theorem box27031_11_gram205_run0_eq : (box27031_11_gram203_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_11_gram205_run0 := by decide +kernel

private theorem box27031_11_gram205_run : box27031_11_gram203_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_11_gram205_run0 :=
  box27031_11_gram205_run0_eq

private def box27031_11_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram205_run0 0 0 0 10 (-44475290439258) false).map Grid.toRows)
private def box27031_11_gram205_left : Option (Grid 12) := box27031_11_gram205_leftRows.map Grid.ofRows
private theorem box27031_11_gram205_left_eq : splitChild? row27031Orientation.signs box27031_11_gram205_run0 0 0 0 10 (-44475290439258) false = box27031_11_gram205_left := by decide +kernel

private def box27031_11_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram205_run0 0 0 0 10 (-44475290439258) true).map Grid.toRows)
private def box27031_11_gram205_right : Option (Grid 12) := box27031_11_gram205_rightRows.map Grid.ofRows
private theorem box27031_11_gram205_right_eq : splitChild? row27031Orientation.signs box27031_11_gram205_run0 0 0 0 10 (-44475290439258) true = box27031_11_gram205_right := by decide +kernel

private def box27031_11_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram205_left.bind (run row27031Orientation.signs 17 0x429792a174a042a0a4808430917480a321a0a340a14071a4a974a470a270a430a410))).map Grid.toRows)
private def box27031_11_gram206_run0 : Option (Grid 12) := box27031_11_gram206_run0Rows.map Grid.ofRows
private theorem box27031_11_gram206_run0_eq : (box27031_11_gram205_left.bind (run row27031Orientation.signs 17 0x429792a174a042a0a4808430917480a321a0a340a14071a4a974a470a270a430a410)) = box27031_11_gram206_run0 := by decide +kernel

private theorem box27031_11_gram206_run : box27031_11_gram205_left.bind (run row27031Orientation.signs 17 0x429792a174a042a0a4808430917480a321a0a340a14071a4a974a470a270a430a410) = box27031_11_gram206_run0 :=
  box27031_11_gram206_run0_eq

def box27031_11_gram206 : Tree 12 := .close 17 0x429792a174a042a0a4808430917480a321a0a340a14071a4a974a470a270a430a410
private theorem box27031_11_gram206_checked : box27031_11_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram205_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram206_run (by decide +kernel)

private def box27031_11_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram205_right.bind (run row27031Orientation.signs 20 0x74a0a48074204297804392a184a042a0a4808430917480a321a0a340a14071a4a974a470a270a310))).map Grid.toRows)
private def box27031_11_gram207_run0 : Option (Grid 12) := box27031_11_gram207_run0Rows.map Grid.ofRows
private theorem box27031_11_gram207_run0_eq : (box27031_11_gram205_right.bind (run row27031Orientation.signs 20 0x74a0a48074204297804392a184a042a0a4808430917480a321a0a340a14071a4a974a470a270a310)) = box27031_11_gram207_run0 := by decide +kernel

private theorem box27031_11_gram207_run : box27031_11_gram205_right.bind (run row27031Orientation.signs 20 0x74a0a48074204297804392a184a042a0a4808430917480a321a0a340a14071a4a974a470a270a310) = box27031_11_gram207_run0 :=
  box27031_11_gram207_run0_eq

def box27031_11_gram207 : Tree 12 := .close 20 0x74a0a48074204297804392a184a042a0a4808430917480a321a0a340a14071a4a974a470a270a310
private theorem box27031_11_gram207_checked : box27031_11_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram205_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram207_run (by decide +kernel)

def box27031_11_gram205 : Tree 12 := .split 1 0x7140 0 10 (-44475290439258) box27031_11_gram206 box27031_11_gram207
private theorem box27031_11_gram205_checked : box27031_11_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram203_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram205_run box27031_11_gram205_left_eq box27031_11_gram205_right_eq box27031_11_gram206_checked box27031_11_gram207_checked

def box27031_11_gram203 : Tree 12 := .split 1 0xa497 0 7 (71177256309250) box27031_11_gram204 box27031_11_gram205
private theorem box27031_11_gram203_checked : box27031_11_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram202_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram203_run box27031_11_gram203_left_eq box27031_11_gram203_right_eq box27031_11_gram204_checked box27031_11_gram205_checked

private def box27031_11_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram202_right.bind (run row27031Orientation.signs 2 0x73417140))).map Grid.toRows)
private def box27031_11_gram208_run0 : Option (Grid 12) := box27031_11_gram208_run0Rows.map Grid.ofRows
private theorem box27031_11_gram208_run0_eq : (box27031_11_gram202_right.bind (run row27031Orientation.signs 2 0x73417140)) = box27031_11_gram208_run0 := by decide +kernel

private theorem box27031_11_gram208_run : box27031_11_gram202_right.bind (run row27031Orientation.signs 2 0x73417140) = box27031_11_gram208_run0 :=
  box27031_11_gram208_run0_eq

private def box27031_11_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram208_run0 0 0 0 7 (71177256309250) false).map Grid.toRows)
private def box27031_11_gram208_left : Option (Grid 12) := box27031_11_gram208_leftRows.map Grid.ofRows
private theorem box27031_11_gram208_left_eq : splitChild? row27031Orientation.signs box27031_11_gram208_run0 0 0 0 7 (71177256309250) false = box27031_11_gram208_left := by decide +kernel

private def box27031_11_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram208_run0 0 0 0 7 (71177256309250) true).map Grid.toRows)
private def box27031_11_gram208_right : Option (Grid 12) := box27031_11_gram208_rightRows.map Grid.ofRows
private theorem box27031_11_gram208_right_eq : splitChild? row27031Orientation.signs box27031_11_gram208_run0 0 0 0 7 (71177256309250) true = box27031_11_gram208_right := by decide +kernel

private def box27031_11_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram208_left.bind (run row27031Orientation.signs 6 0x74a0a410a074a47171407130))).map Grid.toRows)
private def box27031_11_gram209_run0 : Option (Grid 12) := box27031_11_gram209_run0Rows.map Grid.ofRows
private theorem box27031_11_gram209_run0_eq : (box27031_11_gram208_left.bind (run row27031Orientation.signs 6 0x74a0a410a074a47171407130)) = box27031_11_gram209_run0 := by decide +kernel

private theorem box27031_11_gram209_run : box27031_11_gram208_left.bind (run row27031Orientation.signs 6 0x74a0a410a074a47171407130) = box27031_11_gram209_run0 :=
  box27031_11_gram209_run0_eq

def box27031_11_gram209 : Tree 12 := .close 6 0x74a0a410a074a47171407130
private theorem box27031_11_gram209_checked : box27031_11_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram208_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram209_run (by decide +kernel)

private def box27031_11_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram208_right.bind (run row27031Orientation.signs 14 0x80a1804184a0a14080a480a3a041a470a3707340a471734171407130))).map Grid.toRows)
private def box27031_11_gram210_run0 : Option (Grid 12) := box27031_11_gram210_run0Rows.map Grid.ofRows
private theorem box27031_11_gram210_run0_eq : (box27031_11_gram208_right.bind (run row27031Orientation.signs 14 0x80a1804184a0a14080a480a3a041a470a3707340a471734171407130)) = box27031_11_gram210_run0 := by decide +kernel

private theorem box27031_11_gram210_run : box27031_11_gram208_right.bind (run row27031Orientation.signs 14 0x80a1804184a0a14080a480a3a041a470a3707340a471734171407130) = box27031_11_gram210_run0 :=
  box27031_11_gram210_run0_eq

def box27031_11_gram210 : Tree 12 := .close 14 0x80a1804184a0a14080a480a3a041a470a3707340a471734171407130
private theorem box27031_11_gram210_checked : box27031_11_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram208_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram210_run (by decide +kernel)

def box27031_11_gram208 : Tree 12 := .split 2 0x73417140 0 7 (71177256309250) box27031_11_gram209 box27031_11_gram210
private theorem box27031_11_gram208_checked : box27031_11_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram202_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram208_run box27031_11_gram208_left_eq box27031_11_gram208_right_eq box27031_11_gram209_checked box27031_11_gram210_checked

def box27031_11_gram202 : Tree 12 := .split 3 0xa430a130a410 4 7 (-71177256309251) box27031_11_gram203 box27031_11_gram208
private theorem box27031_11_gram202_checked : box27031_11_gram202.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram190_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram202_run box27031_11_gram202_left_eq box27031_11_gram202_right_eq box27031_11_gram203_checked box27031_11_gram208_checked

def box27031_11_gram190 : Tree 12 := .split 1 0x7340 0 10 (-67867550951036) box27031_11_gram191 box27031_11_gram202
private theorem box27031_11_gram190_checked : box27031_11_gram190.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram112_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram190_run box27031_11_gram190_left_eq box27031_11_gram190_right_eq box27031_11_gram191_checked box27031_11_gram202_checked

def box27031_11_gram112 : Tree 12 := .split 2 0x90727120 4 7 (-116858542213403) box27031_11_gram113 box27031_11_gram190
theorem box27031_11_gram112_checked : box27031_11_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram111_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram112_run box27031_11_gram112_left_eq box27031_11_gram112_right_eq box27031_11_gram113_checked box27031_11_gram190_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
