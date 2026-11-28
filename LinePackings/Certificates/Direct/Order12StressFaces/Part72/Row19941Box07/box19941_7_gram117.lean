module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

/-! # Gram checks for row 19941 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_7_gram117_run0 : Option (Grid 12) := box19941_7_gram117_run0Rows.map Grid.ofRows
private theorem box19941_7_gram117_run0_eq : (box19941_7_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_7_gram117_run0 := by decide +kernel

private theorem box19941_7_gram117_run : box19941_7_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_7_gram117_run0 :=
  box19941_7_gram117_run0_eq

private def box19941_7_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram117_run0 0 0 4 11 (111315993433102) false).map Grid.toRows)
private def box19941_7_gram117_left : Option (Grid 12) := box19941_7_gram117_leftRows.map Grid.ofRows
private theorem box19941_7_gram117_left_eq : splitChild? row19941Orientation.signs box19941_7_gram117_run0 0 0 4 11 (111315993433102) false = box19941_7_gram117_left := by decide +kernel

private def box19941_7_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram117_run0 0 0 4 11 (111315993433102) true).map Grid.toRows)
private def box19941_7_gram117_right : Option (Grid 12) := box19941_7_gram117_rightRows.map Grid.ofRows
private theorem box19941_7_gram117_right_eq : splitChild? row19941Orientation.signs box19941_7_gram117_run0 0 0 4 11 (111315993433102) true = box19941_7_gram117_right := by decide +kernel

private theorem box19941_7_gram118_run : box19941_7_gram117_left.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram117_left :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram117_left

private def box19941_7_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram117_left 0 0 3 11 (-64341176766532) false).map Grid.toRows)
private def box19941_7_gram118_left : Option (Grid 12) := box19941_7_gram118_leftRows.map Grid.ofRows
private theorem box19941_7_gram118_left_eq : splitChild? row19941Orientation.signs box19941_7_gram117_left 0 0 3 11 (-64341176766532) false = box19941_7_gram118_left := by decide +kernel

private def box19941_7_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram117_left 0 0 3 11 (-64341176766532) true).map Grid.toRows)
private def box19941_7_gram118_right : Option (Grid 12) := box19941_7_gram118_rightRows.map Grid.ofRows
private theorem box19941_7_gram118_right_eq : splitChild? row19941Orientation.signs box19941_7_gram117_left 0 0 3 11 (-64341176766532) true = box19941_7_gram118_right := by decide +kernel

private theorem box19941_7_gram119_run : box19941_7_gram118_left.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram118_left :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram118_left

private def box19941_7_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram118_left 0 0 1 11 (64341176766531) false).map Grid.toRows)
private def box19941_7_gram119_left : Option (Grid 12) := box19941_7_gram119_leftRows.map Grid.ofRows
private theorem box19941_7_gram119_left_eq : splitChild? row19941Orientation.signs box19941_7_gram118_left 0 0 1 11 (64341176766531) false = box19941_7_gram119_left := by decide +kernel

private def box19941_7_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram118_left 0 0 1 11 (64341176766531) true).map Grid.toRows)
private def box19941_7_gram119_right : Option (Grid 12) := box19941_7_gram119_rightRows.map Grid.ofRows
private theorem box19941_7_gram119_right_eq : splitChild? row19941Orientation.signs box19941_7_gram118_left 0 0 1 11 (64341176766531) true = box19941_7_gram119_right := by decide +kernel

private theorem box19941_7_gram120_run : box19941_7_gram119_left.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram119_left :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram119_left

private def box19941_7_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram119_left 0 0 4 11 (64341176766531) false).map Grid.toRows)
private def box19941_7_gram120_left : Option (Grid 12) := box19941_7_gram120_leftRows.map Grid.ofRows
private theorem box19941_7_gram120_left_eq : splitChild? row19941Orientation.signs box19941_7_gram119_left 0 0 4 11 (64341176766531) false = box19941_7_gram120_left := by decide +kernel

private def box19941_7_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram119_left 0 0 4 11 (64341176766531) true).map Grid.toRows)
private def box19941_7_gram120_right : Option (Grid 12) := box19941_7_gram120_rightRows.map Grid.ofRows
private theorem box19941_7_gram120_right_eq : splitChild? row19941Orientation.signs box19941_7_gram119_left 0 0 4 11 (64341176766531) true = box19941_7_gram120_right := by decide +kernel

private theorem box19941_7_gram121_run : box19941_7_gram120_left.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram120_left :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram120_left

private def box19941_7_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram120_left 0 0 1 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram121_left : Option (Grid 12) := box19941_7_gram121_leftRows.map Grid.ofRows
private theorem box19941_7_gram121_left_eq : splitChild? row19941Orientation.signs box19941_7_gram120_left 0 0 1 11 (40853768433245) false = box19941_7_gram121_left := by decide +kernel

private def box19941_7_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram120_left 0 0 1 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram121_right : Option (Grid 12) := box19941_7_gram121_rightRows.map Grid.ofRows
private theorem box19941_7_gram121_right_eq : splitChild? row19941Orientation.signs box19941_7_gram120_left 0 0 1 11 (40853768433245) true = box19941_7_gram121_right := by decide +kernel

private def box19941_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram121_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_7_gram122_run0 : Option (Grid 12) := box19941_7_gram122_run0Rows.map Grid.ofRows
private theorem box19941_7_gram122_run0_eq : (box19941_7_gram121_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_7_gram122_run0 := by decide +kernel

private theorem box19941_7_gram122_run : box19941_7_gram121_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_7_gram122_run0 :=
  box19941_7_gram122_run0_eq

def box19941_7_gram122 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_7_gram122_checked : box19941_7_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram121_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram122_run (by decide +kernel)

private def box19941_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram121_right.bind (run row19941Orientation.signs 7 0x52b3b25353b1b34143b554b1b231))).map Grid.toRows)
private def box19941_7_gram123_run0 : Option (Grid 12) := box19941_7_gram123_run0Rows.map Grid.ofRows
private theorem box19941_7_gram123_run0_eq : (box19941_7_gram121_right.bind (run row19941Orientation.signs 7 0x52b3b25353b1b34143b554b1b231)) = box19941_7_gram123_run0 := by decide +kernel

private theorem box19941_7_gram123_run : box19941_7_gram121_right.bind (run row19941Orientation.signs 7 0x52b3b25353b1b34143b554b1b231) = box19941_7_gram123_run0 :=
  box19941_7_gram123_run0_eq

def box19941_7_gram123 : Tree 12 := .close 7 0x52b3b25353b1b34143b554b1b231
private theorem box19941_7_gram123_checked : box19941_7_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram121_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram123_run (by decide +kernel)

def box19941_7_gram121 : Tree 12 := .split 0 0x0 1 11 (40853768433245) box19941_7_gram122 box19941_7_gram123
private theorem box19941_7_gram121_checked : box19941_7_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram120_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram121_run box19941_7_gram121_left_eq box19941_7_gram121_right_eq box19941_7_gram122_checked box19941_7_gram123_checked

private theorem box19941_7_gram124_run : box19941_7_gram120_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram120_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram120_right

private def box19941_7_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram120_right 0 0 1 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram124_left : Option (Grid 12) := box19941_7_gram124_leftRows.map Grid.ofRows
private theorem box19941_7_gram124_left_eq : splitChild? row19941Orientation.signs box19941_7_gram120_right 0 0 1 11 (40853768433245) false = box19941_7_gram124_left := by decide +kernel

private def box19941_7_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram120_right 0 0 1 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram124_right : Option (Grid 12) := box19941_7_gram124_rightRows.map Grid.ofRows
private theorem box19941_7_gram124_right_eq : splitChild? row19941Orientation.signs box19941_7_gram120_right 0 0 1 11 (40853768433245) true = box19941_7_gram124_right := by decide +kernel

private def box19941_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram124_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_7_gram125_run0 : Option (Grid 12) := box19941_7_gram125_run0Rows.map Grid.ofRows
private theorem box19941_7_gram125_run0_eq : (box19941_7_gram124_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_7_gram125_run0 := by decide +kernel

private theorem box19941_7_gram125_run : box19941_7_gram124_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_7_gram125_run0 :=
  box19941_7_gram125_run0_eq

def box19941_7_gram125 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_7_gram125_checked : box19941_7_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram124_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram125_run (by decide +kernel)

private def box19941_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram124_right.bind (run row19941Orientation.signs 3 0xb052b051b231))).map Grid.toRows)
private def box19941_7_gram126_run0 : Option (Grid 12) := box19941_7_gram126_run0Rows.map Grid.ofRows
private theorem box19941_7_gram126_run0_eq : (box19941_7_gram124_right.bind (run row19941Orientation.signs 3 0xb052b051b231)) = box19941_7_gram126_run0 := by decide +kernel

private theorem box19941_7_gram126_run : box19941_7_gram124_right.bind (run row19941Orientation.signs 3 0xb052b051b231) = box19941_7_gram126_run0 :=
  box19941_7_gram126_run0_eq

private def box19941_7_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram126_run0 0 0 3 11 (-87828585099818) false).map Grid.toRows)
private def box19941_7_gram126_left : Option (Grid 12) := box19941_7_gram126_leftRows.map Grid.ofRows
private theorem box19941_7_gram126_left_eq : splitChild? row19941Orientation.signs box19941_7_gram126_run0 0 0 3 11 (-87828585099818) false = box19941_7_gram126_left := by decide +kernel

private def box19941_7_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram126_run0 0 0 3 11 (-87828585099818) true).map Grid.toRows)
private def box19941_7_gram126_right : Option (Grid 12) := box19941_7_gram126_rightRows.map Grid.ofRows
private theorem box19941_7_gram126_right_eq : splitChild? row19941Orientation.signs box19941_7_gram126_run0 0 0 3 11 (-87828585099818) true = box19941_7_gram126_right := by decide +kernel

private def box19941_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram126_left.bind (run row19941Orientation.signs 2 0x10b3b031))).map Grid.toRows)
private def box19941_7_gram127_run0 : Option (Grid 12) := box19941_7_gram127_run0Rows.map Grid.ofRows
private theorem box19941_7_gram127_run0_eq : (box19941_7_gram126_left.bind (run row19941Orientation.signs 2 0x10b3b031)) = box19941_7_gram127_run0 := by decide +kernel

private theorem box19941_7_gram127_run : box19941_7_gram126_left.bind (run row19941Orientation.signs 2 0x10b3b031) = box19941_7_gram127_run0 :=
  box19941_7_gram127_run0_eq

def box19941_7_gram127 : Tree 12 := .close 2 0x10b3b031
private theorem box19941_7_gram127_checked : box19941_7_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram126_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram127_run (by decide +kernel)

private def box19941_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram126_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_7_gram128_run0 : Option (Grid 12) := box19941_7_gram128_run0Rows.map Grid.ofRows
private theorem box19941_7_gram128_run0_eq : (box19941_7_gram126_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_7_gram128_run0 := by decide +kernel

private theorem box19941_7_gram128_run : box19941_7_gram126_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_7_gram128_run0 :=
  box19941_7_gram128_run0_eq

def box19941_7_gram128 : Tree 12 := .close 1 0xb031
private theorem box19941_7_gram128_checked : box19941_7_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram126_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram128_run (by decide +kernel)

def box19941_7_gram126 : Tree 12 := .split 3 0xb052b051b231 3 11 (-87828585099818) box19941_7_gram127 box19941_7_gram128
private theorem box19941_7_gram126_checked : box19941_7_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram124_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram126_run box19941_7_gram126_left_eq box19941_7_gram126_right_eq box19941_7_gram127_checked box19941_7_gram128_checked

def box19941_7_gram124 : Tree 12 := .split 0 0x0 1 11 (40853768433245) box19941_7_gram125 box19941_7_gram126
private theorem box19941_7_gram124_checked : box19941_7_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram120_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram124_run box19941_7_gram124_left_eq box19941_7_gram124_right_eq box19941_7_gram125_checked box19941_7_gram126_checked

def box19941_7_gram120 : Tree 12 := .split 0 0x0 4 11 (64341176766531) box19941_7_gram121 box19941_7_gram124
private theorem box19941_7_gram120_checked : box19941_7_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram119_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram120_run box19941_7_gram120_left_eq box19941_7_gram120_right_eq box19941_7_gram121_checked box19941_7_gram124_checked

private theorem box19941_7_gram129_run : box19941_7_gram119_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram119_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram119_right

private def box19941_7_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram119_right 0 0 4 11 (64341176766531) false).map Grid.toRows)
private def box19941_7_gram129_left : Option (Grid 12) := box19941_7_gram129_leftRows.map Grid.ofRows
private theorem box19941_7_gram129_left_eq : splitChild? row19941Orientation.signs box19941_7_gram119_right 0 0 4 11 (64341176766531) false = box19941_7_gram129_left := by decide +kernel

private def box19941_7_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram119_right 0 0 4 11 (64341176766531) true).map Grid.toRows)
private def box19941_7_gram129_right : Option (Grid 12) := box19941_7_gram129_rightRows.map Grid.ofRows
private theorem box19941_7_gram129_right_eq : splitChild? row19941Orientation.signs box19941_7_gram119_right 0 0 4 11 (64341176766531) true = box19941_7_gram129_right := by decide +kernel

private theorem box19941_7_gram130_run : box19941_7_gram129_left.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram129_left :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram129_left

private def box19941_7_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram129_left 0 0 1 11 (87828585099816) false).map Grid.toRows)
private def box19941_7_gram130_left : Option (Grid 12) := box19941_7_gram130_leftRows.map Grid.ofRows
private theorem box19941_7_gram130_left_eq : splitChild? row19941Orientation.signs box19941_7_gram129_left 0 0 1 11 (87828585099816) false = box19941_7_gram130_left := by decide +kernel

private def box19941_7_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram129_left 0 0 1 11 (87828585099816) true).map Grid.toRows)
private def box19941_7_gram130_right : Option (Grid 12) := box19941_7_gram130_rightRows.map Grid.ofRows
private theorem box19941_7_gram130_right_eq : splitChild? row19941Orientation.signs box19941_7_gram129_left 0 0 1 11 (87828585099816) true = box19941_7_gram130_right := by decide +kernel

private def box19941_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram130_left.bind (run row19941Orientation.signs 3 0x435154b1b051))).map Grid.toRows)
private def box19941_7_gram131_run0 : Option (Grid 12) := box19941_7_gram131_run0Rows.map Grid.ofRows
private theorem box19941_7_gram131_run0_eq : (box19941_7_gram130_left.bind (run row19941Orientation.signs 3 0x435154b1b051)) = box19941_7_gram131_run0 := by decide +kernel

private theorem box19941_7_gram131_run : box19941_7_gram130_left.bind (run row19941Orientation.signs 3 0x435154b1b051) = box19941_7_gram131_run0 :=
  box19941_7_gram131_run0_eq

private def box19941_7_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram131_run0 0 0 4 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram131_left : Option (Grid 12) := box19941_7_gram131_leftRows.map Grid.ofRows
private theorem box19941_7_gram131_left_eq : splitChild? row19941Orientation.signs box19941_7_gram131_run0 0 0 4 11 (40853768433245) false = box19941_7_gram131_left := by decide +kernel

private def box19941_7_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram131_run0 0 0 4 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram131_right : Option (Grid 12) := box19941_7_gram131_rightRows.map Grid.ofRows
private theorem box19941_7_gram131_right_eq : splitChild? row19941Orientation.signs box19941_7_gram131_run0 0 0 4 11 (40853768433245) true = box19941_7_gram131_right := by decide +kernel

private def box19941_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram131_left.bind (run row19941Orientation.signs 24 0x10b3b051b130b031b07370b170b4b073b341743070b4b754b0734031743043ba70b47541b3417431403143ba43b554b1))).map Grid.toRows)
private def box19941_7_gram132_run0 : Option (Grid 12) := box19941_7_gram132_run0Rows.map Grid.ofRows
private theorem box19941_7_gram132_run0_eq : (box19941_7_gram131_left.bind (run row19941Orientation.signs 24 0x10b3b051b130b031b07370b170b4b073b341743070b4b754b0734031743043ba70b47541b3417431403143ba43b554b1)) = box19941_7_gram132_run0 := by decide +kernel

private theorem box19941_7_gram132_run : box19941_7_gram131_left.bind (run row19941Orientation.signs 24 0x10b3b051b130b031b07370b170b4b073b341743070b4b754b0734031743043ba70b47541b3417431403143ba43b554b1) = box19941_7_gram132_run0 :=
  box19941_7_gram132_run0_eq

def box19941_7_gram132 : Tree 12 := .close 24 0x10b3b051b130b031b07370b170b4b073b341743070b4b754b0734031743043ba70b47541b3417431403143ba43b554b1
private theorem box19941_7_gram132_checked : box19941_7_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram131_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram132_run (by decide +kernel)

private def box19941_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram131_right.bind (run row19941Orientation.signs 19 0x10b3b051b130b031b073705175bab754743075baa5b3b341a341b73143b5a5b4a1b454b1b341))).map Grid.toRows)
private def box19941_7_gram133_run0 : Option (Grid 12) := box19941_7_gram133_run0Rows.map Grid.ofRows
private theorem box19941_7_gram133_run0_eq : (box19941_7_gram131_right.bind (run row19941Orientation.signs 19 0x10b3b051b130b031b073705175bab754743075baa5b3b341a341b73143b5a5b4a1b454b1b341)) = box19941_7_gram133_run0 := by decide +kernel

private theorem box19941_7_gram133_run : box19941_7_gram131_right.bind (run row19941Orientation.signs 19 0x10b3b051b130b031b073705175bab754743075baa5b3b341a341b73143b5a5b4a1b454b1b341) = box19941_7_gram133_run0 :=
  box19941_7_gram133_run0_eq

def box19941_7_gram133 : Tree 12 := .close 19 0x10b3b051b130b031b073705175bab754743075baa5b3b341a341b73143b5a5b4a1b454b1b341
private theorem box19941_7_gram133_checked : box19941_7_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram131_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram133_run (by decide +kernel)

def box19941_7_gram131 : Tree 12 := .split 3 0x435154b1b051 4 11 (40853768433245) box19941_7_gram132 box19941_7_gram133
private theorem box19941_7_gram131_checked : box19941_7_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram130_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram131_run box19941_7_gram131_left_eq box19941_7_gram131_right_eq box19941_7_gram132_checked box19941_7_gram133_checked

private def box19941_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram130_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_7_gram134_run0 : Option (Grid 12) := box19941_7_gram134_run0Rows.map Grid.ofRows
private theorem box19941_7_gram134_run0_eq : (box19941_7_gram130_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051)) = box19941_7_gram134_run0 := by decide +kernel

private theorem box19941_7_gram134_run : box19941_7_gram130_right.bind (run row19941Orientation.signs 8 0xa3414351a2b5a1b4b25354b1b251b051) = box19941_7_gram134_run0 :=
  box19941_7_gram134_run0_eq

private def box19941_7_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram134_run0 0 0 3 11 (-87828585099818) false).map Grid.toRows)
private def box19941_7_gram134_left : Option (Grid 12) := box19941_7_gram134_leftRows.map Grid.ofRows
private theorem box19941_7_gram134_left_eq : splitChild? row19941Orientation.signs box19941_7_gram134_run0 0 0 3 11 (-87828585099818) false = box19941_7_gram134_left := by decide +kernel

private def box19941_7_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram134_run0 0 0 3 11 (-87828585099818) true).map Grid.toRows)
private def box19941_7_gram134_right : Option (Grid 12) := box19941_7_gram134_rightRows.map Grid.ofRows
private theorem box19941_7_gram134_right_eq : splitChild? row19941Orientation.signs box19941_7_gram134_run0 0 0 3 11 (-87828585099818) true = box19941_7_gram134_right := by decide +kernel

private def box19941_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram134_left.bind (run row19941Orientation.signs 4 0xa2b372b3b253b731))).map Grid.toRows)
private def box19941_7_gram135_run0 : Option (Grid 12) := box19941_7_gram135_run0Rows.map Grid.ofRows
private theorem box19941_7_gram135_run0_eq : (box19941_7_gram134_left.bind (run row19941Orientation.signs 4 0xa2b372b3b253b731)) = box19941_7_gram135_run0 := by decide +kernel

private theorem box19941_7_gram135_run : box19941_7_gram134_left.bind (run row19941Orientation.signs 4 0xa2b372b3b253b731) = box19941_7_gram135_run0 :=
  box19941_7_gram135_run0_eq

private def box19941_7_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram135_run0 0 0 4 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram135_left : Option (Grid 12) := box19941_7_gram135_leftRows.map Grid.ofRows
private theorem box19941_7_gram135_left_eq : splitChild? row19941Orientation.signs box19941_7_gram135_run0 0 0 4 11 (40853768433245) false = box19941_7_gram135_left := by decide +kernel

private def box19941_7_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram135_run0 0 0 4 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram135_right : Option (Grid 12) := box19941_7_gram135_rightRows.map Grid.ofRows
private theorem box19941_7_gram135_right_eq : splitChild? row19941Orientation.signs box19941_7_gram135_run0 0 0 4 11 (40853768433245) true = box19941_7_gram135_right := by decide +kernel

private def box19941_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram135_left.bind (run row19941Orientation.signs 32 0x206560b450b465a4b064b654a654b054a5b354b353626052653264b0b6a765a7637550b4b754b073a6537453605265327051632075bab754a5b374536052a3415041403175ba43baa5b4a1b454b1))).map Grid.toRows)
private def box19941_7_gram136_run0 : Option (Grid 12) := box19941_7_gram136_run0Rows.map Grid.ofRows
private theorem box19941_7_gram136_run0_eq : (box19941_7_gram135_left.bind (run row19941Orientation.signs 32 0x206560b450b465a4b064b654a654b054a5b354b353626052653264b0b6a765a7637550b4b754b073a6537453605265327051632075bab754a5b374536052a3415041403175ba43baa5b4a1b454b1)) = box19941_7_gram136_run0 := by decide +kernel

private def box19941_7_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram136_run0.bind (run row19941Orientation.signs 7 0x206560b450b465a4b064b654a654))).map Grid.toRows)
private def box19941_7_gram136_run32 : Option (Grid 12) := box19941_7_gram136_run32Rows.map Grid.ofRows
private theorem box19941_7_gram136_run32_eq : (box19941_7_gram136_run0.bind (run row19941Orientation.signs 7 0x206560b450b465a4b064b654a654)) = box19941_7_gram136_run32 := by decide +kernel

private theorem box19941_7_gram136_run : box19941_7_gram135_left.bind (run row19941Orientation.signs 39 0x206560b450b465a4b064b654a654b054a5b354b353626052653264b0b6a765a7637550b4b754b073a6537453605265327051632075bab754a5b374536052a3415041403175ba43baa5b4a1b454b1) = box19941_7_gram136_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x206560b450b465a4b064b654a654b054a5b354b353626052653264b0b6a765a7637550b4b754b073a6537453605265327051632075bab754a5b374536052a3415041403175ba43baa5b4a1b454b1 box19941_7_gram136_run0_eq (box19941_7_gram136_run32_eq)

def box19941_7_gram136 : Tree 12 := .close 39 0x206560b450b465a4b064b654a654b054a5b354b353626052653264b0b6a765a7637550b4b754b073a6537453605265327051632075bab754a5b374536052a3415041403175ba43baa5b4a1b454b1
private theorem box19941_7_gram136_checked : box19941_7_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram135_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram136_run (by decide +kernel)

private def box19941_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram135_right.bind (run row19941Orientation.signs 32 0x60b4b632b62060b4b62060b4b62060b4b680b6a78694a63264b0b6a7a276a6326320a2766052a63250b184b0b7306320a276b073a6536052653250b1632070b4b073605274ba70b450b4b754b0737051a34175ba74a5b754a5b34351a05175ba74baa5b4a1b454b1))).map Grid.toRows)
private def box19941_7_gram137_run0 : Option (Grid 12) := box19941_7_gram137_run0Rows.map Grid.ofRows
private theorem box19941_7_gram137_run0_eq : (box19941_7_gram135_right.bind (run row19941Orientation.signs 32 0x60b4b632b62060b4b62060b4b62060b4b680b6a78694a63264b0b6a7a276a6326320a2766052a63250b184b0b7306320a276b073a6536052653250b1632070b4b073605274ba70b450b4b754b0737051a34175ba74a5b754a5b34351a05175ba74baa5b4a1b454b1)) = box19941_7_gram137_run0 := by decide +kernel

private def box19941_7_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram137_run0.bind (run row19941Orientation.signs 20 0x60b4b632b62060b4b62060b4b62060b4b680b6a78694a63264b0b6a7a276a6326320a2766052a632))).map Grid.toRows)
private def box19941_7_gram137_run32 : Option (Grid 12) := box19941_7_gram137_run32Rows.map Grid.ofRows
private theorem box19941_7_gram137_run32_eq : (box19941_7_gram137_run0.bind (run row19941Orientation.signs 20 0x60b4b632b62060b4b62060b4b62060b4b680b6a78694a63264b0b6a7a276a6326320a2766052a632)) = box19941_7_gram137_run32 := by decide +kernel

private theorem box19941_7_gram137_run : box19941_7_gram135_right.bind (run row19941Orientation.signs 52 0x60b4b632b62060b4b62060b4b62060b4b680b6a78694a63264b0b6a7a276a6326320a2766052a63250b184b0b7306320a276b073a6536052653250b1632070b4b073605274ba70b450b4b754b0737051a34175ba74a5b754a5b34351a05175ba74baa5b4a1b454b1) = box19941_7_gram137_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x60b4b632b62060b4b62060b4b62060b4b680b6a78694a63264b0b6a7a276a6326320a2766052a63250b184b0b7306320a276b073a6536052653250b1632070b4b073605274ba70b450b4b754b0737051a34175ba74a5b754a5b34351a05175ba74baa5b4a1b454b1 box19941_7_gram137_run0_eq (box19941_7_gram137_run32_eq)

private def box19941_7_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram137_run32 0 0 1 11 (99572289266459) false).map Grid.toRows)
private def box19941_7_gram137_left : Option (Grid 12) := box19941_7_gram137_leftRows.map Grid.ofRows
private theorem box19941_7_gram137_left_eq : splitChild? row19941Orientation.signs box19941_7_gram137_run32 0 0 1 11 (99572289266459) false = box19941_7_gram137_left := by decide +kernel

private def box19941_7_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram137_run32 0 0 1 11 (99572289266459) true).map Grid.toRows)
private def box19941_7_gram137_right : Option (Grid 12) := box19941_7_gram137_rightRows.map Grid.ofRows
private theorem box19941_7_gram137_right_eq : splitChild? row19941Orientation.signs box19941_7_gram137_run32 0 0 1 11 (99572289266459) true = box19941_7_gram137_right := by decide +kernel

private def box19941_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram137_left.bind (run row19941Orientation.signs 4 0xa0b3a073a36263b0))).map Grid.toRows)
private def box19941_7_gram138_run0 : Option (Grid 12) := box19941_7_gram138_run0Rows.map Grid.ofRows
private theorem box19941_7_gram138_run0_eq : (box19941_7_gram137_left.bind (run row19941Orientation.signs 4 0xa0b3a073a36263b0)) = box19941_7_gram138_run0 := by decide +kernel

private theorem box19941_7_gram138_run : box19941_7_gram137_left.bind (run row19941Orientation.signs 4 0xa0b3a073a36263b0) = box19941_7_gram138_run0 :=
  box19941_7_gram138_run0_eq

def box19941_7_gram138 : Tree 12 := .close 4 0xa0b3a073a36263b0
private theorem box19941_7_gram138_checked : box19941_7_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram137_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram138_run (by decide +kernel)

private def box19941_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram137_right.bind (run row19941Orientation.signs 4 0xa0b3a073a36263b0))).map Grid.toRows)
private def box19941_7_gram139_run0 : Option (Grid 12) := box19941_7_gram139_run0Rows.map Grid.ofRows
private theorem box19941_7_gram139_run0_eq : (box19941_7_gram137_right.bind (run row19941Orientation.signs 4 0xa0b3a073a36263b0)) = box19941_7_gram139_run0 := by decide +kernel

private theorem box19941_7_gram139_run : box19941_7_gram137_right.bind (run row19941Orientation.signs 4 0xa0b3a073a36263b0) = box19941_7_gram139_run0 :=
  box19941_7_gram139_run0_eq

def box19941_7_gram139 : Tree 12 := .close 4 0xa0b3a073a36263b0
private theorem box19941_7_gram139_checked : box19941_7_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram137_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram139_run (by decide +kernel)

def box19941_7_gram137 : Tree 12 := .split 52 0x60b4b632b62060b4b62060b4b62060b4b680b6a78694a63264b0b6a7a276a6326320a2766052a63250b184b0b7306320a276b073a6536052653250b1632070b4b073605274ba70b450b4b754b0737051a34175ba74a5b754a5b34351a05175ba74baa5b4a1b454b1 1 11 (99572289266459) box19941_7_gram138 box19941_7_gram139
private theorem box19941_7_gram137_checked : box19941_7_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram135_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram137_run box19941_7_gram137_left_eq box19941_7_gram137_right_eq box19941_7_gram138_checked box19941_7_gram139_checked

def box19941_7_gram135 : Tree 12 := .split 4 0xa2b372b3b253b731 4 11 (40853768433245) box19941_7_gram136 box19941_7_gram137
private theorem box19941_7_gram135_checked : box19941_7_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram134_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram135_run box19941_7_gram135_left_eq box19941_7_gram135_right_eq box19941_7_gram136_checked box19941_7_gram137_checked

private def box19941_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram134_right.bind (run row19941Orientation.signs 28 0x63a5a6756375a365a5b475b4a5b354b3a6535362a5327532653272b132b1b251a3417431b23143b021306320321021b5a2b3b083b253b031))).map Grid.toRows)
private def box19941_7_gram140_run0 : Option (Grid 12) := box19941_7_gram140_run0Rows.map Grid.ofRows
private theorem box19941_7_gram140_run0_eq : (box19941_7_gram134_right.bind (run row19941Orientation.signs 28 0x63a5a6756375a365a5b475b4a5b354b3a6535362a5327532653272b132b1b251a3417431b23143b021306320321021b5a2b3b083b253b031)) = box19941_7_gram140_run0 := by decide +kernel

private theorem box19941_7_gram140_run : box19941_7_gram134_right.bind (run row19941Orientation.signs 28 0x63a5a6756375a365a5b475b4a5b354b3a6535362a5327532653272b132b1b251a3417431b23143b021306320321021b5a2b3b083b253b031) = box19941_7_gram140_run0 :=
  box19941_7_gram140_run0_eq

def box19941_7_gram140 : Tree 12 := .close 28 0x63a5a6756375a365a5b475b4a5b354b3a6535362a5327532653272b132b1b251a3417431b23143b021306320321021b5a2b3b083b253b031
private theorem box19941_7_gram140_checked : box19941_7_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram134_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram140_run (by decide +kernel)

def box19941_7_gram134 : Tree 12 := .split 8 0xa3414351a2b5a1b4b25354b1b251b051 3 11 (-87828585099818) box19941_7_gram135 box19941_7_gram140
private theorem box19941_7_gram134_checked : box19941_7_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram130_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram134_run box19941_7_gram134_left_eq box19941_7_gram134_right_eq box19941_7_gram135_checked box19941_7_gram140_checked

def box19941_7_gram130 : Tree 12 := .split 0 0x0 1 11 (87828585099816) box19941_7_gram131 box19941_7_gram134
private theorem box19941_7_gram130_checked : box19941_7_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram129_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram130_run box19941_7_gram130_left_eq box19941_7_gram130_right_eq box19941_7_gram131_checked box19941_7_gram134_checked

private def box19941_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram129_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_7_gram141_run0 : Option (Grid 12) := box19941_7_gram141_run0Rows.map Grid.ofRows
private theorem box19941_7_gram141_run0_eq : (box19941_7_gram129_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_7_gram141_run0 := by decide +kernel

private theorem box19941_7_gram141_run : box19941_7_gram129_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_7_gram141_run0 :=
  box19941_7_gram141_run0_eq

private def box19941_7_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram141_run0 0 0 1 11 (87828585099816) false).map Grid.toRows)
private def box19941_7_gram141_left : Option (Grid 12) := box19941_7_gram141_leftRows.map Grid.ofRows
private theorem box19941_7_gram141_left_eq : splitChild? row19941Orientation.signs box19941_7_gram141_run0 0 0 1 11 (87828585099816) false = box19941_7_gram141_left := by decide +kernel

private def box19941_7_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram141_run0 0 0 1 11 (87828585099816) true).map Grid.toRows)
private def box19941_7_gram141_right : Option (Grid 12) := box19941_7_gram141_rightRows.map Grid.ofRows
private theorem box19941_7_gram141_right_eq : splitChild? row19941Orientation.signs box19941_7_gram141_run0 0 0 1 11 (87828585099816) true = box19941_7_gram141_right := by decide +kernel

private def box19941_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram141_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_7_gram142_run0 : Option (Grid 12) := box19941_7_gram142_run0Rows.map Grid.ofRows
private theorem box19941_7_gram142_run0_eq : (box19941_7_gram141_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_7_gram142_run0 := by decide +kernel

private theorem box19941_7_gram142_run : box19941_7_gram141_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_7_gram142_run0 :=
  box19941_7_gram142_run0_eq

private def box19941_7_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram142_run0 0 0 3 11 (-87828585099818) false).map Grid.toRows)
private def box19941_7_gram142_left : Option (Grid 12) := box19941_7_gram142_leftRows.map Grid.ofRows
private theorem box19941_7_gram142_left_eq : splitChild? row19941Orientation.signs box19941_7_gram142_run0 0 0 3 11 (-87828585099818) false = box19941_7_gram142_left := by decide +kernel

private def box19941_7_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram142_run0 0 0 3 11 (-87828585099818) true).map Grid.toRows)
private def box19941_7_gram142_right : Option (Grid 12) := box19941_7_gram142_rightRows.map Grid.ofRows
private theorem box19941_7_gram142_right_eq : splitChild? row19941Orientation.signs box19941_7_gram142_run0 0 0 3 11 (-87828585099818) true = box19941_7_gram142_right := by decide +kernel

private def box19941_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram142_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_7_gram143_run0 : Option (Grid 12) := box19941_7_gram143_run0Rows.map Grid.ofRows
private theorem box19941_7_gram143_run0_eq : (box19941_7_gram142_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_7_gram143_run0 := by decide +kernel

private theorem box19941_7_gram143_run : box19941_7_gram142_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_7_gram143_run0 :=
  box19941_7_gram143_run0_eq

private def box19941_7_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram143_run0 0 0 4 11 (87828585099816) false).map Grid.toRows)
private def box19941_7_gram143_left : Option (Grid 12) := box19941_7_gram143_leftRows.map Grid.ofRows
private theorem box19941_7_gram143_left_eq : splitChild? row19941Orientation.signs box19941_7_gram143_run0 0 0 4 11 (87828585099816) false = box19941_7_gram143_left := by decide +kernel

private def box19941_7_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram143_run0 0 0 4 11 (87828585099816) true).map Grid.toRows)
private def box19941_7_gram143_right : Option (Grid 12) := box19941_7_gram143_rightRows.map Grid.ofRows
private theorem box19941_7_gram143_right_eq : splitChild? row19941Orientation.signs box19941_7_gram143_run0 0 0 4 11 (87828585099816) true = box19941_7_gram143_right := by decide +kernel

private def box19941_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram143_left.bind (run row19941Orientation.signs 16 0xb1a7b7a474b1b74174ba71bab7a4b75474ba75a4b75475baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_7_gram144_run0 : Option (Grid 12) := box19941_7_gram144_run0Rows.map Grid.ofRows
private theorem box19941_7_gram144_run0_eq : (box19941_7_gram143_left.bind (run row19941Orientation.signs 16 0xb1a7b7a474b1b74174ba71bab7a4b75474ba75a4b75475baa5b4a1b474b154b1)) = box19941_7_gram144_run0 := by decide +kernel

private theorem box19941_7_gram144_run : box19941_7_gram143_left.bind (run row19941Orientation.signs 16 0xb1a7b7a474b1b74174ba71bab7a4b75474ba75a4b75475baa5b4a1b474b154b1) = box19941_7_gram144_run0 :=
  box19941_7_gram144_run0_eq

def box19941_7_gram144 : Tree 12 := .close 16 0xb1a7b7a474b1b74174ba71bab7a4b75474ba75a4b75475baa5b4a1b474b154b1
private theorem box19941_7_gram144_checked : box19941_7_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram143_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram144_run (by decide +kernel)

private def box19941_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram143_right.bind (run row19941Orientation.signs 7 0xb07370b1b7a1a1b470b4b7a474b1))).map Grid.toRows)
private def box19941_7_gram145_run0 : Option (Grid 12) := box19941_7_gram145_run0Rows.map Grid.ofRows
private theorem box19941_7_gram145_run0_eq : (box19941_7_gram143_right.bind (run row19941Orientation.signs 7 0xb07370b1b7a1a1b470b4b7a474b1)) = box19941_7_gram145_run0 := by decide +kernel

private theorem box19941_7_gram145_run : box19941_7_gram143_right.bind (run row19941Orientation.signs 7 0xb07370b1b7a1a1b470b4b7a474b1) = box19941_7_gram145_run0 :=
  box19941_7_gram145_run0_eq

def box19941_7_gram145 : Tree 12 := .close 7 0xb07370b1b7a1a1b470b4b7a474b1
private theorem box19941_7_gram145_checked : box19941_7_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram143_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram145_run (by decide +kernel)

def box19941_7_gram143 : Tree 12 := .split 2 0x74bab731 4 11 (87828585099816) box19941_7_gram144 box19941_7_gram145
private theorem box19941_7_gram143_checked : box19941_7_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram142_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram143_run box19941_7_gram143_left_eq box19941_7_gram143_right_eq box19941_7_gram144_checked box19941_7_gram145_checked

private def box19941_7_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram142_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_7_gram146_run0 : Option (Grid 12) := box19941_7_gram146_run0Rows.map Grid.ofRows
private theorem box19941_7_gram146_run0_eq : (box19941_7_gram142_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_7_gram146_run0 := by decide +kernel

private theorem box19941_7_gram146_run : box19941_7_gram142_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_7_gram146_run0 :=
  box19941_7_gram146_run0_eq

def box19941_7_gram146 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_7_gram146_checked : box19941_7_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram142_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram146_run (by decide +kernel)

def box19941_7_gram142 : Tree 12 := .split 1 0xb051 3 11 (-87828585099818) box19941_7_gram143 box19941_7_gram146
private theorem box19941_7_gram142_checked : box19941_7_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram141_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram142_run box19941_7_gram142_left_eq box19941_7_gram142_right_eq box19941_7_gram143_checked box19941_7_gram146_checked

private def box19941_7_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram141_right.bind (run row19941Orientation.signs 6 0xa051a2b5a1b4a5b1b251b051))).map Grid.toRows)
private def box19941_7_gram147_run0 : Option (Grid 12) := box19941_7_gram147_run0Rows.map Grid.ofRows
private theorem box19941_7_gram147_run0_eq : (box19941_7_gram141_right.bind (run row19941Orientation.signs 6 0xa051a2b5a1b4a5b1b251b051)) = box19941_7_gram147_run0 := by decide +kernel

private theorem box19941_7_gram147_run : box19941_7_gram141_right.bind (run row19941Orientation.signs 6 0xa051a2b5a1b4a5b1b251b051) = box19941_7_gram147_run0 :=
  box19941_7_gram147_run0_eq

private def box19941_7_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram147_run0 0 0 3 11 (-87828585099818) false).map Grid.toRows)
private def box19941_7_gram147_left : Option (Grid 12) := box19941_7_gram147_leftRows.map Grid.ofRows
private theorem box19941_7_gram147_left_eq : splitChild? row19941Orientation.signs box19941_7_gram147_run0 0 0 3 11 (-87828585099818) false = box19941_7_gram147_left := by decide +kernel

private def box19941_7_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram147_run0 0 0 3 11 (-87828585099818) true).map Grid.toRows)
private def box19941_7_gram147_right : Option (Grid 12) := box19941_7_gram147_rightRows.map Grid.ofRows
private theorem box19941_7_gram147_right_eq : splitChild? row19941Orientation.signs box19941_7_gram147_run0 0 0 3 11 (-87828585099818) true = box19941_7_gram147_right := by decide +kernel

private def box19941_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram147_left.bind (run row19941Orientation.signs 32 0xb0a3a073a36263b0a3b7b6a760b3b632635161b2b632b671b74174ba61b2b671b741632074bab6a7a276a65361526052653250b1b741632074baa3b7a5b3a2b3b0736052653250b1b741652074baa3b770b3b07350b1b74174baa0b470b4b073b73074ba70b4b0737081b74174ba87b372b381b3b253b731))).map Grid.toRows)
private def box19941_7_gram148_run0 : Option (Grid 12) := box19941_7_gram148_run0Rows.map Grid.ofRows
private theorem box19941_7_gram148_run0_eq : (box19941_7_gram147_left.bind (run row19941Orientation.signs 32 0xb0a3a073a36263b0a3b7b6a760b3b632635161b2b632b671b74174ba61b2b671b741632074bab6a7a276a65361526052653250b1b741632074baa3b7a5b3a2b3b0736052653250b1b741652074baa3b770b3b07350b1b74174baa0b470b4b073b73074ba70b4b0737081b74174ba87b372b381b3b253b731)) = box19941_7_gram148_run0 := by decide +kernel

private def box19941_7_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram148_run0.bind (run row19941Orientation.signs 28 0xb0a3a073a36263b0a3b7b6a760b3b632635161b2b632b671b74174ba61b2b671b741632074bab6a7a276a65361526052653250b1b7416320))).map Grid.toRows)
private def box19941_7_gram148_run32 : Option (Grid 12) := box19941_7_gram148_run32Rows.map Grid.ofRows
private theorem box19941_7_gram148_run32_eq : (box19941_7_gram148_run0.bind (run row19941Orientation.signs 28 0xb0a3a073a36263b0a3b7b6a760b3b632635161b2b632b671b74174ba61b2b671b741632074bab6a7a276a65361526052653250b1b7416320)) = box19941_7_gram148_run32 := by decide +kernel

private theorem box19941_7_gram148_run : box19941_7_gram147_left.bind (run row19941Orientation.signs 60 0xb0a3a073a36263b0a3b7b6a760b3b632635161b2b632b671b74174ba61b2b671b741632074bab6a7a276a65361526052653250b1b741632074baa3b7a5b3a2b3b0736052653250b1b741652074baa3b770b3b07350b1b74174baa0b470b4b073b73074ba70b4b0737081b74174ba87b372b381b3b253b731) = box19941_7_gram148_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0xb0a3a073a36263b0a3b7b6a760b3b632635161b2b632b671b74174ba61b2b671b741632074bab6a7a276a65361526052653250b1b741632074baa3b7a5b3a2b3b0736052653250b1b741652074baa3b770b3b07350b1b74174baa0b470b4b073b73074ba70b4b0737081b74174ba87b372b381b3b253b731 box19941_7_gram148_run0_eq (box19941_7_gram148_run32_eq)

def box19941_7_gram148 : Tree 12 := .close 60 0xb0a3a073a36263b0a3b7b6a760b3b632635161b2b632b671b74174ba61b2b671b741632074bab6a7a276a65361526052653250b1b741632074baa3b7a5b3a2b3b0736052653250b1b741652074baa3b770b3b07350b1b74174baa0b470b4b073b73074ba70b4b0737081b74174ba87b372b381b3b253b731
private theorem box19941_7_gram148_checked : box19941_7_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram147_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram148_run (by decide +kernel)

private def box19941_7_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram147_right.bind (run row19941Orientation.signs 16 0xa276a2b3a653653272b1a341b231723143b021306320321021b5b083b253b031))).map Grid.toRows)
private def box19941_7_gram149_run0 : Option (Grid 12) := box19941_7_gram149_run0Rows.map Grid.ofRows
private theorem box19941_7_gram149_run0_eq : (box19941_7_gram147_right.bind (run row19941Orientation.signs 16 0xa276a2b3a653653272b1a341b231723143b021306320321021b5b083b253b031)) = box19941_7_gram149_run0 := by decide +kernel

private theorem box19941_7_gram149_run : box19941_7_gram147_right.bind (run row19941Orientation.signs 16 0xa276a2b3a653653272b1a341b231723143b021306320321021b5b083b253b031) = box19941_7_gram149_run0 :=
  box19941_7_gram149_run0_eq

def box19941_7_gram149 : Tree 12 := .close 16 0xa276a2b3a653653272b1a341b231723143b021306320321021b5b083b253b031
private theorem box19941_7_gram149_checked : box19941_7_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram147_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram149_run (by decide +kernel)

def box19941_7_gram147 : Tree 12 := .split 6 0xa051a2b5a1b4a5b1b251b051 3 11 (-87828585099818) box19941_7_gram148 box19941_7_gram149
private theorem box19941_7_gram147_checked : box19941_7_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram141_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram147_run box19941_7_gram147_left_eq box19941_7_gram147_right_eq box19941_7_gram148_checked box19941_7_gram149_checked

def box19941_7_gram141 : Tree 12 := .split 1 0xa1b4 1 11 (87828585099816) box19941_7_gram142 box19941_7_gram147
private theorem box19941_7_gram141_checked : box19941_7_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram129_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram141_run box19941_7_gram141_left_eq box19941_7_gram141_right_eq box19941_7_gram142_checked box19941_7_gram147_checked

def box19941_7_gram129 : Tree 12 := .split 0 0x0 4 11 (64341176766531) box19941_7_gram130 box19941_7_gram141
private theorem box19941_7_gram129_checked : box19941_7_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram119_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram129_run box19941_7_gram129_left_eq box19941_7_gram129_right_eq box19941_7_gram130_checked box19941_7_gram141_checked

def box19941_7_gram119 : Tree 12 := .split 0 0x0 1 11 (64341176766531) box19941_7_gram120 box19941_7_gram129
private theorem box19941_7_gram119_checked : box19941_7_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram118_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram119_run box19941_7_gram119_left_eq box19941_7_gram119_right_eq box19941_7_gram120_checked box19941_7_gram129_checked

private def box19941_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram118_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_7_gram150_run0 : Option (Grid 12) := box19941_7_gram150_run0Rows.map Grid.ofRows
private theorem box19941_7_gram150_run0_eq : (box19941_7_gram118_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_7_gram150_run0 := by decide +kernel

private theorem box19941_7_gram150_run : box19941_7_gram118_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_7_gram150_run0 :=
  box19941_7_gram150_run0_eq

def box19941_7_gram150 : Tree 12 := .close 2 0xb253b231
private theorem box19941_7_gram150_checked : box19941_7_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram118_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram150_run (by decide +kernel)

def box19941_7_gram118 : Tree 12 := .split 0 0x0 3 11 (-64341176766532) box19941_7_gram119 box19941_7_gram150
private theorem box19941_7_gram118_checked : box19941_7_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram117_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram118_run box19941_7_gram118_left_eq box19941_7_gram118_right_eq box19941_7_gram119_checked box19941_7_gram150_checked

private theorem box19941_7_gram151_run : box19941_7_gram117_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram117_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram117_right

private def box19941_7_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram117_right 0 0 3 11 (-64341176766532) false).map Grid.toRows)
private def box19941_7_gram151_left : Option (Grid 12) := box19941_7_gram151_leftRows.map Grid.ofRows
private theorem box19941_7_gram151_left_eq : splitChild? row19941Orientation.signs box19941_7_gram117_right 0 0 3 11 (-64341176766532) false = box19941_7_gram151_left := by decide +kernel

private def box19941_7_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram117_right 0 0 3 11 (-64341176766532) true).map Grid.toRows)
private def box19941_7_gram151_right : Option (Grid 12) := box19941_7_gram151_rightRows.map Grid.ofRows
private theorem box19941_7_gram151_right_eq : splitChild? row19941Orientation.signs box19941_7_gram117_right 0 0 3 11 (-64341176766532) true = box19941_7_gram151_right := by decide +kernel

private theorem box19941_7_gram152_run : box19941_7_gram151_left.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram151_left :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram151_left

private def box19941_7_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram151_left 0 0 4 11 (158290810099673) false).map Grid.toRows)
private def box19941_7_gram152_left : Option (Grid 12) := box19941_7_gram152_leftRows.map Grid.ofRows
private theorem box19941_7_gram152_left_eq : splitChild? row19941Orientation.signs box19941_7_gram151_left 0 0 4 11 (158290810099673) false = box19941_7_gram152_left := by decide +kernel

private def box19941_7_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram151_left 0 0 4 11 (158290810099673) true).map Grid.toRows)
private def box19941_7_gram152_right : Option (Grid 12) := box19941_7_gram152_rightRows.map Grid.ofRows
private theorem box19941_7_gram152_right_eq : splitChild? row19941Orientation.signs box19941_7_gram151_left 0 0 4 11 (158290810099673) true = box19941_7_gram152_right := by decide +kernel

private theorem box19941_7_gram153_run : box19941_7_gram152_left.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram152_left :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram152_left

private def box19941_7_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram152_left 0 0 1 11 (64341176766531) false).map Grid.toRows)
private def box19941_7_gram153_left : Option (Grid 12) := box19941_7_gram153_leftRows.map Grid.ofRows
private theorem box19941_7_gram153_left_eq : splitChild? row19941Orientation.signs box19941_7_gram152_left 0 0 1 11 (64341176766531) false = box19941_7_gram153_left := by decide +kernel

private def box19941_7_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram152_left 0 0 1 11 (64341176766531) true).map Grid.toRows)
private def box19941_7_gram153_right : Option (Grid 12) := box19941_7_gram153_rightRows.map Grid.ofRows
private theorem box19941_7_gram153_right_eq : splitChild? row19941Orientation.signs box19941_7_gram152_left 0 0 1 11 (64341176766531) true = box19941_7_gram153_right := by decide +kernel

private theorem box19941_7_gram154_run : box19941_7_gram153_left.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram153_left :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram153_left

private def box19941_7_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram153_left 0 0 1 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram154_left : Option (Grid 12) := box19941_7_gram154_leftRows.map Grid.ofRows
private theorem box19941_7_gram154_left_eq : splitChild? row19941Orientation.signs box19941_7_gram153_left 0 0 1 11 (40853768433245) false = box19941_7_gram154_left := by decide +kernel

private def box19941_7_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram153_left 0 0 1 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram154_right : Option (Grid 12) := box19941_7_gram154_rightRows.map Grid.ofRows
private theorem box19941_7_gram154_right_eq : splitChild? row19941Orientation.signs box19941_7_gram153_left 0 0 1 11 (40853768433245) true = box19941_7_gram154_right := by decide +kernel

private def box19941_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram154_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_7_gram155_run0 : Option (Grid 12) := box19941_7_gram155_run0Rows.map Grid.ofRows
private theorem box19941_7_gram155_run0_eq : (box19941_7_gram154_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_7_gram155_run0 := by decide +kernel

private theorem box19941_7_gram155_run : box19941_7_gram154_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_7_gram155_run0 :=
  box19941_7_gram155_run0_eq

def box19941_7_gram155 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_7_gram155_checked : box19941_7_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram154_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram155_run (by decide +kernel)

private def box19941_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram154_right.bind (run row19941Orientation.signs 6 0x10b3b07370b1b7a1a1b4b051))).map Grid.toRows)
private def box19941_7_gram156_run0 : Option (Grid 12) := box19941_7_gram156_run0Rows.map Grid.ofRows
private theorem box19941_7_gram156_run0_eq : (box19941_7_gram154_right.bind (run row19941Orientation.signs 6 0x10b3b07370b1b7a1a1b4b051)) = box19941_7_gram156_run0 := by decide +kernel

private theorem box19941_7_gram156_run : box19941_7_gram154_right.bind (run row19941Orientation.signs 6 0x10b3b07370b1b7a1a1b4b051) = box19941_7_gram156_run0 :=
  box19941_7_gram156_run0_eq

def box19941_7_gram156 : Tree 12 := .close 6 0x10b3b07370b1b7a1a1b4b051
private theorem box19941_7_gram156_checked : box19941_7_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram154_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram156_run (by decide +kernel)

def box19941_7_gram154 : Tree 12 := .split 0 0x0 1 11 (40853768433245) box19941_7_gram155 box19941_7_gram156
private theorem box19941_7_gram154_checked : box19941_7_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram153_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram154_run box19941_7_gram154_left_eq box19941_7_gram154_right_eq box19941_7_gram155_checked box19941_7_gram156_checked

private theorem box19941_7_gram157_run : box19941_7_gram153_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram153_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram153_right

private def box19941_7_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram153_right 0 0 1 11 (87828585099816) false).map Grid.toRows)
private def box19941_7_gram157_left : Option (Grid 12) := box19941_7_gram157_leftRows.map Grid.ofRows
private theorem box19941_7_gram157_left_eq : splitChild? row19941Orientation.signs box19941_7_gram153_right 0 0 1 11 (87828585099816) false = box19941_7_gram157_left := by decide +kernel

private def box19941_7_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram153_right 0 0 1 11 (87828585099816) true).map Grid.toRows)
private def box19941_7_gram157_right : Option (Grid 12) := box19941_7_gram157_rightRows.map Grid.ofRows
private theorem box19941_7_gram157_right_eq : splitChild? row19941Orientation.signs box19941_7_gram153_right 0 0 1 11 (87828585099816) true = box19941_7_gram157_right := by decide +kernel

private def box19941_7_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram157_left.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_7_gram158_run0 : Option (Grid 12) := box19941_7_gram158_run0Rows.map Grid.ofRows
private theorem box19941_7_gram158_run0_eq : (box19941_7_gram157_left.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_7_gram158_run0 := by decide +kernel

private theorem box19941_7_gram158_run : box19941_7_gram157_left.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_7_gram158_run0 :=
  box19941_7_gram158_run0_eq

private def box19941_7_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram158_run0 0 0 3 11 (-87828585099818) false).map Grid.toRows)
private def box19941_7_gram158_left : Option (Grid 12) := box19941_7_gram158_leftRows.map Grid.ofRows
private theorem box19941_7_gram158_left_eq : splitChild? row19941Orientation.signs box19941_7_gram158_run0 0 0 3 11 (-87828585099818) false = box19941_7_gram158_left := by decide +kernel

private def box19941_7_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram158_run0 0 0 3 11 (-87828585099818) true).map Grid.toRows)
private def box19941_7_gram158_right : Option (Grid 12) := box19941_7_gram158_rightRows.map Grid.ofRows
private theorem box19941_7_gram158_right_eq : splitChild? row19941Orientation.signs box19941_7_gram158_run0 0 0 3 11 (-87828585099818) true = box19941_7_gram158_right := by decide +kernel

private def box19941_7_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram158_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_7_gram159_run0 : Option (Grid 12) := box19941_7_gram159_run0Rows.map Grid.ofRows
private theorem box19941_7_gram159_run0_eq : (box19941_7_gram158_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_7_gram159_run0 := by decide +kernel

private theorem box19941_7_gram159_run : box19941_7_gram158_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_7_gram159_run0 :=
  box19941_7_gram159_run0_eq

def box19941_7_gram159 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_7_gram159_checked : box19941_7_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram158_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram159_run (by decide +kernel)

private def box19941_7_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram158_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_7_gram160_run0 : Option (Grid 12) := box19941_7_gram160_run0Rows.map Grid.ofRows
private theorem box19941_7_gram160_run0_eq : (box19941_7_gram158_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_7_gram160_run0 := by decide +kernel

private theorem box19941_7_gram160_run : box19941_7_gram158_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_7_gram160_run0 :=
  box19941_7_gram160_run0_eq

def box19941_7_gram160 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_7_gram160_checked : box19941_7_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram158_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram160_run (by decide +kernel)

def box19941_7_gram158 : Tree 12 := .split 2 0xa1b4b051 3 11 (-87828585099818) box19941_7_gram159 box19941_7_gram160
private theorem box19941_7_gram158_checked : box19941_7_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram157_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram158_run box19941_7_gram158_left_eq box19941_7_gram158_right_eq box19941_7_gram159_checked box19941_7_gram160_checked

private def box19941_7_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram157_right.bind (run row19941Orientation.signs 12 0xa1b7b1a771b4b7a474b1b7a1b74174bab721a1b4b253b251))).map Grid.toRows)
private def box19941_7_gram161_run0 : Option (Grid 12) := box19941_7_gram161_run0Rows.map Grid.ofRows
private theorem box19941_7_gram161_run0_eq : (box19941_7_gram157_right.bind (run row19941Orientation.signs 12 0xa1b7b1a771b4b7a474b1b7a1b74174bab721a1b4b253b251)) = box19941_7_gram161_run0 := by decide +kernel

private theorem box19941_7_gram161_run : box19941_7_gram157_right.bind (run row19941Orientation.signs 12 0xa1b7b1a771b4b7a474b1b7a1b74174bab721a1b4b253b251) = box19941_7_gram161_run0 :=
  box19941_7_gram161_run0_eq

def box19941_7_gram161 : Tree 12 := .close 12 0xa1b7b1a771b4b7a474b1b7a1b74174bab721a1b4b253b251
private theorem box19941_7_gram161_checked : box19941_7_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram157_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram161_run (by decide +kernel)

def box19941_7_gram157 : Tree 12 := .split 0 0x0 1 11 (87828585099816) box19941_7_gram158 box19941_7_gram161
private theorem box19941_7_gram157_checked : box19941_7_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram153_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram157_run box19941_7_gram157_left_eq box19941_7_gram157_right_eq box19941_7_gram158_checked box19941_7_gram161_checked

def box19941_7_gram153 : Tree 12 := .split 0 0x0 1 11 (64341176766531) box19941_7_gram154 box19941_7_gram157
private theorem box19941_7_gram153_checked : box19941_7_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram152_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram153_run box19941_7_gram153_left_eq box19941_7_gram153_right_eq box19941_7_gram154_checked box19941_7_gram157_checked

private def box19941_7_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram152_right.bind (run row19941Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box19941_7_gram162_run0 : Option (Grid 12) := box19941_7_gram162_run0Rows.map Grid.ofRows
private theorem box19941_7_gram162_run0_eq : (box19941_7_gram152_right.bind (run row19941Orientation.signs 1 0xb1a4)) = box19941_7_gram162_run0 := by decide +kernel

private theorem box19941_7_gram162_run : box19941_7_gram152_right.bind (run row19941Orientation.signs 1 0xb1a4) = box19941_7_gram162_run0 :=
  box19941_7_gram162_run0_eq

private def box19941_7_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram162_run0 0 0 1 11 (68171102893328) false).map Grid.toRows)
private def box19941_7_gram162_left : Option (Grid 12) := box19941_7_gram162_leftRows.map Grid.ofRows
private theorem box19941_7_gram162_left_eq : splitChild? row19941Orientation.signs box19941_7_gram162_run0 0 0 1 11 (68171102893328) false = box19941_7_gram162_left := by decide +kernel

private def box19941_7_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram162_run0 0 0 1 11 (68171102893328) true).map Grid.toRows)
private def box19941_7_gram162_right : Option (Grid 12) := box19941_7_gram162_rightRows.map Grid.ofRows
private theorem box19941_7_gram162_right_eq : splitChild? row19941Orientation.signs box19941_7_gram162_run0 0 0 1 11 (68171102893328) true = box19941_7_gram162_right := by decide +kernel

private def box19941_7_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram162_left.bind (run row19941Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box19941_7_gram163_run0 : Option (Grid 12) := box19941_7_gram163_run0Rows.map Grid.ofRows
private theorem box19941_7_gram163_run0_eq : (box19941_7_gram162_left.bind (run row19941Orientation.signs 1 0x54b1)) = box19941_7_gram163_run0 := by decide +kernel

private theorem box19941_7_gram163_run : box19941_7_gram162_left.bind (run row19941Orientation.signs 1 0x54b1) = box19941_7_gram163_run0 :=
  box19941_7_gram163_run0_eq

private def box19941_7_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram163_run0 0 0 4 11 (181778218432959) false).map Grid.toRows)
private def box19941_7_gram163_left : Option (Grid 12) := box19941_7_gram163_leftRows.map Grid.ofRows
private theorem box19941_7_gram163_left_eq : splitChild? row19941Orientation.signs box19941_7_gram163_run0 0 0 4 11 (181778218432959) false = box19941_7_gram163_left := by decide +kernel

private def box19941_7_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram163_run0 0 0 4 11 (181778218432959) true).map Grid.toRows)
private def box19941_7_gram163_right : Option (Grid 12) := box19941_7_gram163_rightRows.map Grid.ofRows
private theorem box19941_7_gram163_right_eq : splitChild? row19941Orientation.signs box19941_7_gram163_run0 0 0 4 11 (181778218432959) true = box19941_7_gram163_right := by decide +kernel

private def box19941_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram163_left.bind (run row19941Orientation.signs 10 0x71a5a175715375a1a57175baa5b1b7a1a5b4a1b4))).map Grid.toRows)
private def box19941_7_gram164_run0 : Option (Grid 12) := box19941_7_gram164_run0Rows.map Grid.ofRows
private theorem box19941_7_gram164_run0_eq : (box19941_7_gram163_left.bind (run row19941Orientation.signs 10 0x71a5a175715375a1a57175baa5b1b7a1a5b4a1b4)) = box19941_7_gram164_run0 := by decide +kernel

private theorem box19941_7_gram164_run : box19941_7_gram163_left.bind (run row19941Orientation.signs 10 0x71a5a175715375a1a57175baa5b1b7a1a5b4a1b4) = box19941_7_gram164_run0 :=
  box19941_7_gram164_run0_eq

def box19941_7_gram164 : Tree 12 := .close 10 0x71a5a175715375a1a57175baa5b1b7a1a5b4a1b4
private theorem box19941_7_gram164_checked : box19941_7_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram163_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram164_run (by decide +kernel)

private def box19941_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram163_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_7_gram165_run0 : Option (Grid 12) := box19941_7_gram165_run0Rows.map Grid.ofRows
private theorem box19941_7_gram165_run0_eq : (box19941_7_gram163_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_7_gram165_run0 := by decide +kernel

private theorem box19941_7_gram165_run : box19941_7_gram163_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_7_gram165_run0 :=
  box19941_7_gram165_run0_eq

def box19941_7_gram165 : Tree 12 := .close 1 0xb084
private theorem box19941_7_gram165_checked : box19941_7_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram163_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram165_run (by decide +kernel)

def box19941_7_gram163 : Tree 12 := .split 1 0x54b1 4 11 (181778218432959) box19941_7_gram164 box19941_7_gram165
private theorem box19941_7_gram163_checked : box19941_7_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram162_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram163_run box19941_7_gram163_left_eq box19941_7_gram163_right_eq box19941_7_gram164_checked box19941_7_gram165_checked

private theorem box19941_7_gram166_run : box19941_7_gram162_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram162_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram162_right

private def box19941_7_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram162_right 0 0 4 11 (181778218432959) false).map Grid.toRows)
private def box19941_7_gram166_left : Option (Grid 12) := box19941_7_gram166_leftRows.map Grid.ofRows
private theorem box19941_7_gram166_left_eq : splitChild? row19941Orientation.signs box19941_7_gram162_right 0 0 4 11 (181778218432959) false = box19941_7_gram166_left := by decide +kernel

private def box19941_7_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram162_right 0 0 4 11 (181778218432959) true).map Grid.toRows)
private def box19941_7_gram166_right : Option (Grid 12) := box19941_7_gram166_rightRows.map Grid.ofRows
private theorem box19941_7_gram166_right_eq : splitChild? row19941Orientation.signs box19941_7_gram162_right 0 0 4 11 (181778218432959) true = box19941_7_gram166_right := by decide +kernel

private def box19941_7_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram166_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_7_gram167_run0 : Option (Grid 12) := box19941_7_gram167_run0Rows.map Grid.ofRows
private theorem box19941_7_gram167_run0_eq : (box19941_7_gram166_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_7_gram167_run0 := by decide +kernel

private theorem box19941_7_gram167_run : box19941_7_gram166_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_7_gram167_run0 :=
  box19941_7_gram167_run0_eq

private def box19941_7_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram167_run0 0 0 3 11 (-87828585099818) false).map Grid.toRows)
private def box19941_7_gram167_left : Option (Grid 12) := box19941_7_gram167_leftRows.map Grid.ofRows
private theorem box19941_7_gram167_left_eq : splitChild? row19941Orientation.signs box19941_7_gram167_run0 0 0 3 11 (-87828585099818) false = box19941_7_gram167_left := by decide +kernel

private def box19941_7_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram167_run0 0 0 3 11 (-87828585099818) true).map Grid.toRows)
private def box19941_7_gram167_right : Option (Grid 12) := box19941_7_gram167_rightRows.map Grid.ofRows
private theorem box19941_7_gram167_right_eq : splitChild? row19941Orientation.signs box19941_7_gram167_run0 0 0 3 11 (-87828585099818) true = box19941_7_gram167_right := by decide +kernel

private def box19941_7_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram167_left.bind (run row19941Orientation.signs 5 0xb1a7b7a4b74174bab731))).map Grid.toRows)
private def box19941_7_gram168_run0 : Option (Grid 12) := box19941_7_gram168_run0Rows.map Grid.ofRows
private theorem box19941_7_gram168_run0_eq : (box19941_7_gram167_left.bind (run row19941Orientation.signs 5 0xb1a7b7a4b74174bab731)) = box19941_7_gram168_run0 := by decide +kernel

private theorem box19941_7_gram168_run : box19941_7_gram167_left.bind (run row19941Orientation.signs 5 0xb1a7b7a4b74174bab731) = box19941_7_gram168_run0 :=
  box19941_7_gram168_run0_eq

def box19941_7_gram168 : Tree 12 := .close 5 0xb1a7b7a4b74174bab731
private theorem box19941_7_gram168_checked : box19941_7_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram167_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram168_run (by decide +kernel)

private def box19941_7_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram167_right.bind (run row19941Orientation.signs 6 0x41baa1b7b7a1b72121b5b253))).map Grid.toRows)
private def box19941_7_gram169_run0 : Option (Grid 12) := box19941_7_gram169_run0Rows.map Grid.ofRows
private theorem box19941_7_gram169_run0_eq : (box19941_7_gram167_right.bind (run row19941Orientation.signs 6 0x41baa1b7b7a1b72121b5b253)) = box19941_7_gram169_run0 := by decide +kernel

private theorem box19941_7_gram169_run : box19941_7_gram167_right.bind (run row19941Orientation.signs 6 0x41baa1b7b7a1b72121b5b253) = box19941_7_gram169_run0 :=
  box19941_7_gram169_run0_eq

def box19941_7_gram169 : Tree 12 := .close 6 0x41baa1b7b7a1b72121b5b253
private theorem box19941_7_gram169_checked : box19941_7_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram167_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram169_run (by decide +kernel)

def box19941_7_gram167 : Tree 12 := .split 1 0xa1b4 3 11 (-87828585099818) box19941_7_gram168 box19941_7_gram169
private theorem box19941_7_gram167_checked : box19941_7_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram166_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram167_run box19941_7_gram167_left_eq box19941_7_gram167_right_eq box19941_7_gram168_checked box19941_7_gram169_checked

private def box19941_7_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram166_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_7_gram170_run0 : Option (Grid 12) := box19941_7_gram170_run0Rows.map Grid.ofRows
private theorem box19941_7_gram170_run0_eq : (box19941_7_gram166_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_7_gram170_run0 := by decide +kernel

private theorem box19941_7_gram170_run : box19941_7_gram166_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_7_gram170_run0 :=
  box19941_7_gram170_run0_eq

def box19941_7_gram170 : Tree 12 := .close 1 0xb084
private theorem box19941_7_gram170_checked : box19941_7_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram166_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram170_run (by decide +kernel)

def box19941_7_gram166 : Tree 12 := .split 0 0x0 4 11 (181778218432959) box19941_7_gram167 box19941_7_gram170
private theorem box19941_7_gram166_checked : box19941_7_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram162_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram166_run box19941_7_gram166_left_eq box19941_7_gram166_right_eq box19941_7_gram167_checked box19941_7_gram170_checked

def box19941_7_gram162 : Tree 12 := .split 1 0xb1a4 1 11 (68171102893328) box19941_7_gram163 box19941_7_gram166
private theorem box19941_7_gram162_checked : box19941_7_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram152_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram162_run box19941_7_gram162_left_eq box19941_7_gram162_right_eq box19941_7_gram163_checked box19941_7_gram166_checked

def box19941_7_gram152 : Tree 12 := .split 0 0x0 4 11 (158290810099673) box19941_7_gram153 box19941_7_gram162
private theorem box19941_7_gram152_checked : box19941_7_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram151_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram152_run box19941_7_gram152_left_eq box19941_7_gram152_right_eq box19941_7_gram153_checked box19941_7_gram162_checked

private def box19941_7_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram151_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_7_gram171_run0 : Option (Grid 12) := box19941_7_gram171_run0Rows.map Grid.ofRows
private theorem box19941_7_gram171_run0_eq : (box19941_7_gram151_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_7_gram171_run0 := by decide +kernel

private theorem box19941_7_gram171_run : box19941_7_gram151_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_7_gram171_run0 :=
  box19941_7_gram171_run0_eq

def box19941_7_gram171 : Tree 12 := .close 2 0xb253b231
private theorem box19941_7_gram171_checked : box19941_7_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram151_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram171_run (by decide +kernel)

def box19941_7_gram151 : Tree 12 := .split 0 0x0 3 11 (-64341176766532) box19941_7_gram152 box19941_7_gram171
private theorem box19941_7_gram151_checked : box19941_7_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram117_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram151_run box19941_7_gram151_left_eq box19941_7_gram151_right_eq box19941_7_gram152_checked box19941_7_gram171_checked

def box19941_7_gram117 : Tree 12 := .split 1 0xb083 4 11 (111315993433102) box19941_7_gram118 box19941_7_gram151
theorem box19941_7_gram117_checked : box19941_7_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram117_run box19941_7_gram117_left_eq box19941_7_gram117_right_eq box19941_7_gram118_checked box19941_7_gram151_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
