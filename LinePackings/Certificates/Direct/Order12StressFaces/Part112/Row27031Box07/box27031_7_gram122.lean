module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds

/-! # Gram checks for row 27031 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_7_gram122_run : box27031_7_gram121_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram121_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram121_left

private def box27031_7_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram121_left 0 0 4 7 (-113944985933378) false).map Grid.toRows)
private def box27031_7_gram122_left : Option (Grid 12) := box27031_7_gram122_leftRows.map Grid.ofRows
private theorem box27031_7_gram122_left_eq : splitChild? row27031Orientation.signs box27031_7_gram121_left 0 0 4 7 (-113944985933378) false = box27031_7_gram122_left := by decide +kernel

private def box27031_7_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram121_left 0 0 4 7 (-113944985933378) true).map Grid.toRows)
private def box27031_7_gram122_right : Option (Grid 12) := box27031_7_gram122_rightRows.map Grid.ofRows
private theorem box27031_7_gram122_right_eq : splitChild? row27031Orientation.signs box27031_7_gram121_left 0 0 4 7 (-113944985933378) true = box27031_7_gram122_right := by decide +kernel

private def box27031_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram122_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_7_gram123_run0 : Option (Grid 12) := box27031_7_gram123_run0Rows.map Grid.ofRows
private theorem box27031_7_gram123_run0_eq : (box27031_7_gram122_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_7_gram123_run0 := by decide +kernel

private theorem box27031_7_gram123_run : box27031_7_gram122_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_7_gram123_run0 :=
  box27031_7_gram123_run0_eq

private def box27031_7_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram123_run0 0 0 0 10 (-65142783726486) false).map Grid.toRows)
private def box27031_7_gram123_left : Option (Grid 12) := box27031_7_gram123_leftRows.map Grid.ofRows
private theorem box27031_7_gram123_left_eq : splitChild? row27031Orientation.signs box27031_7_gram123_run0 0 0 0 10 (-65142783726486) false = box27031_7_gram123_left := by decide +kernel

private def box27031_7_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram123_run0 0 0 0 10 (-65142783726486) true).map Grid.toRows)
private def box27031_7_gram123_right : Option (Grid 12) := box27031_7_gram123_rightRows.map Grid.ofRows
private theorem box27031_7_gram123_right_eq : splitChild? row27031Orientation.signs box27031_7_gram123_run0 0 0 0 10 (-65142783726486) true = box27031_7_gram123_right := by decide +kernel

private theorem box27031_7_gram124_run : box27031_7_gram123_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram123_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram123_left

private def box27031_7_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram123_left 0 0 0 7 (67545793703079) false).map Grid.toRows)
private def box27031_7_gram124_left : Option (Grid 12) := box27031_7_gram124_leftRows.map Grid.ofRows
private theorem box27031_7_gram124_left_eq : splitChild? row27031Orientation.signs box27031_7_gram123_left 0 0 0 7 (67545793703079) false = box27031_7_gram124_left := by decide +kernel

private def box27031_7_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram123_left 0 0 0 7 (67545793703079) true).map Grid.toRows)
private def box27031_7_gram124_right : Option (Grid 12) := box27031_7_gram124_rightRows.map Grid.ofRows
private theorem box27031_7_gram124_right_eq : splitChild? row27031Orientation.signs box27031_7_gram123_left 0 0 0 7 (67545793703079) true = box27031_7_gram124_right := by decide +kernel

private theorem box27031_7_gram125_run : box27031_7_gram124_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram124_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram124_left

private def box27031_7_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram124_left 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram125_left : Option (Grid 12) := box27031_7_gram125_leftRows.map Grid.ofRows
private theorem box27031_7_gram125_left_eq : splitChild? row27031Orientation.signs box27031_7_gram124_left 0 0 4 7 (-160344178163677) false = box27031_7_gram125_left := by decide +kernel

private def box27031_7_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram124_left 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram125_right : Option (Grid 12) := box27031_7_gram125_rightRows.map Grid.ofRows
private theorem box27031_7_gram125_right_eq : splitChild? row27031Orientation.signs box27031_7_gram124_left 0 0 4 7 (-160344178163677) true = box27031_7_gram125_right := by decide +kernel

private def box27031_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram125_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_7_gram126_run0 : Option (Grid 12) := box27031_7_gram126_run0Rows.map Grid.ofRows
private theorem box27031_7_gram126_run0_eq : (box27031_7_gram125_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_7_gram126_run0 := by decide +kernel

private theorem box27031_7_gram126_run : box27031_7_gram125_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_7_gram126_run0 :=
  box27031_7_gram126_run0_eq

private def box27031_7_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram126_run0 0 0 0 10 (-88742881504401) false).map Grid.toRows)
private def box27031_7_gram126_left : Option (Grid 12) := box27031_7_gram126_leftRows.map Grid.ofRows
private theorem box27031_7_gram126_left_eq : splitChild? row27031Orientation.signs box27031_7_gram126_run0 0 0 0 10 (-88742881504401) false = box27031_7_gram126_left := by decide +kernel

private def box27031_7_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram126_run0 0 0 0 10 (-88742881504401) true).map Grid.toRows)
private def box27031_7_gram126_right : Option (Grid 12) := box27031_7_gram126_rightRows.map Grid.ofRows
private theorem box27031_7_gram126_right_eq : splitChild? row27031Orientation.signs box27031_7_gram126_run0 0 0 0 10 (-88742881504401) true = box27031_7_gram126_right := by decide +kernel

private def box27031_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram126_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_7_gram127_run0 : Option (Grid 12) := box27031_7_gram127_run0Rows.map Grid.ofRows
private theorem box27031_7_gram127_run0_eq : (box27031_7_gram126_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_7_gram127_run0 := by decide +kernel

private theorem box27031_7_gram127_run : box27031_7_gram126_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_7_gram127_run0 :=
  box27031_7_gram127_run0_eq

private def box27031_7_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram127_run0 0 0 0 7 (44346197587929) false).map Grid.toRows)
private def box27031_7_gram127_left : Option (Grid 12) := box27031_7_gram127_leftRows.map Grid.ofRows
private theorem box27031_7_gram127_left_eq : splitChild? row27031Orientation.signs box27031_7_gram127_run0 0 0 0 7 (44346197587929) false = box27031_7_gram127_left := by decide +kernel

private def box27031_7_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram127_run0 0 0 0 7 (44346197587929) true).map Grid.toRows)
private def box27031_7_gram127_right : Option (Grid 12) := box27031_7_gram127_rightRows.map Grid.ofRows
private theorem box27031_7_gram127_right_eq : splitChild? row27031Orientation.signs box27031_7_gram127_run0 0 0 0 7 (44346197587929) true = box27031_7_gram127_right := by decide +kernel

private theorem box27031_7_gram128_run : box27031_7_gram127_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram127_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram127_left

private def box27031_7_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram127_left 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram128_left : Option (Grid 12) := box27031_7_gram128_leftRows.map Grid.ofRows
private theorem box27031_7_gram128_left_eq : splitChild? row27031Orientation.signs box27031_7_gram127_left 0 0 4 7 (-183543774278827) false = box27031_7_gram128_left := by decide +kernel

private def box27031_7_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram127_left 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram128_right : Option (Grid 12) := box27031_7_gram128_rightRows.map Grid.ofRows
private theorem box27031_7_gram128_right_eq : splitChild? row27031Orientation.signs box27031_7_gram127_left 0 0 4 7 (-183543774278827) true = box27031_7_gram128_right := by decide +kernel

private def box27031_7_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram128_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_7_gram129_run0 : Option (Grid 12) := box27031_7_gram129_run0Rows.map Grid.ofRows
private theorem box27031_7_gram129_run0_eq : (box27031_7_gram128_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_7_gram129_run0 := by decide +kernel

private theorem box27031_7_gram129_run : box27031_7_gram128_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_7_gram129_run0 :=
  box27031_7_gram129_run0_eq

def box27031_7_gram129 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_7_gram129_checked : box27031_7_gram129.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram128_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram129_run (by decide +kernel)

private def box27031_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram128_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_7_gram130_run0 : Option (Grid 12) := box27031_7_gram130_run0Rows.map Grid.ofRows
private theorem box27031_7_gram130_run0_eq : (box27031_7_gram128_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_7_gram130_run0 := by decide +kernel

private theorem box27031_7_gram130_run : box27031_7_gram128_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_7_gram130_run0 :=
  box27031_7_gram130_run0_eq

def box27031_7_gram130 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_7_gram130_checked : box27031_7_gram130.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram128_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram130_run (by decide +kernel)

def box27031_7_gram128 : Tree 12 := .split 0 0x0 4 7 (-183543774278827) box27031_7_gram129 box27031_7_gram130
private theorem box27031_7_gram128_checked : box27031_7_gram128.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram127_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram128_run box27031_7_gram128_left_eq box27031_7_gram128_right_eq box27031_7_gram129_checked box27031_7_gram130_checked

private theorem box27031_7_gram131_run : box27031_7_gram127_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram127_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram127_right

private def box27031_7_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram127_right 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram131_left : Option (Grid 12) := box27031_7_gram131_leftRows.map Grid.ofRows
private theorem box27031_7_gram131_left_eq : splitChild? row27031Orientation.signs box27031_7_gram127_right 0 0 4 7 (-183543774278827) false = box27031_7_gram131_left := by decide +kernel

private def box27031_7_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram127_right 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram131_right : Option (Grid 12) := box27031_7_gram131_rightRows.map Grid.ofRows
private theorem box27031_7_gram131_right_eq : splitChild? row27031Orientation.signs box27031_7_gram127_right 0 0 4 7 (-183543774278827) true = box27031_7_gram131_right := by decide +kernel

private def box27031_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram131_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_7_gram132_run0 : Option (Grid 12) := box27031_7_gram132_run0Rows.map Grid.ofRows
private theorem box27031_7_gram132_run0_eq : (box27031_7_gram131_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_7_gram132_run0 := by decide +kernel

private theorem box27031_7_gram132_run : box27031_7_gram131_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_7_gram132_run0 :=
  box27031_7_gram132_run0_eq

def box27031_7_gram132 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_7_gram132_checked : box27031_7_gram132.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram131_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram132_run (by decide +kernel)

private def box27031_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram131_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_7_gram133_run0 : Option (Grid 12) := box27031_7_gram133_run0Rows.map Grid.ofRows
private theorem box27031_7_gram133_run0_eq : (box27031_7_gram131_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_7_gram133_run0 := by decide +kernel

private theorem box27031_7_gram133_run : box27031_7_gram131_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_7_gram133_run0 :=
  box27031_7_gram133_run0_eq

def box27031_7_gram133 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_7_gram133_checked : box27031_7_gram133.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram131_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram133_run (by decide +kernel)

def box27031_7_gram131 : Tree 12 := .split 0 0x0 4 7 (-183543774278827) box27031_7_gram132 box27031_7_gram133
private theorem box27031_7_gram131_checked : box27031_7_gram131.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram127_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram131_run box27031_7_gram131_left_eq box27031_7_gram131_right_eq box27031_7_gram132_checked box27031_7_gram133_checked

def box27031_7_gram127 : Tree 12 := .split 1 0xa430 0 7 (44346197587929) box27031_7_gram128 box27031_7_gram131
private theorem box27031_7_gram127_checked : box27031_7_gram127.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram126_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram127_run box27031_7_gram127_left_eq box27031_7_gram127_right_eq box27031_7_gram128_checked box27031_7_gram131_checked

private def box27031_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram126_right.bind (run row27031Orientation.signs 3 0xa13090a7a430))).map Grid.toRows)
private def box27031_7_gram134_run0 : Option (Grid 12) := box27031_7_gram134_run0Rows.map Grid.ofRows
private theorem box27031_7_gram134_run0_eq : (box27031_7_gram126_right.bind (run row27031Orientation.signs 3 0xa13090a7a430)) = box27031_7_gram134_run0 := by decide +kernel

private theorem box27031_7_gram134_run : box27031_7_gram126_right.bind (run row27031Orientation.signs 3 0xa13090a7a430) = box27031_7_gram134_run0 :=
  box27031_7_gram134_run0_eq

private def box27031_7_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram134_run0 0 0 0 7 (44346197587929) false).map Grid.toRows)
private def box27031_7_gram134_left : Option (Grid 12) := box27031_7_gram134_leftRows.map Grid.ofRows
private theorem box27031_7_gram134_left_eq : splitChild? row27031Orientation.signs box27031_7_gram134_run0 0 0 0 7 (44346197587929) false = box27031_7_gram134_left := by decide +kernel

private def box27031_7_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram134_run0 0 0 0 7 (44346197587929) true).map Grid.toRows)
private def box27031_7_gram134_right : Option (Grid 12) := box27031_7_gram134_rightRows.map Grid.ofRows
private theorem box27031_7_gram134_right_eq : splitChild? row27031Orientation.signs box27031_7_gram134_run0 0 0 0 7 (44346197587929) true = box27031_7_gram134_right := by decide +kernel

private def box27031_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram134_left.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470))).map Grid.toRows)
private def box27031_7_gram135_run0 : Option (Grid 12) := box27031_7_gram135_run0Rows.map Grid.ofRows
private theorem box27031_7_gram135_run0_eq : (box27031_7_gram134_left.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470)) = box27031_7_gram135_run0 := by decide +kernel

private theorem box27031_7_gram135_run : box27031_7_gram134_left.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470) = box27031_7_gram135_run0 :=
  box27031_7_gram135_run0_eq

def box27031_7_gram135 : Tree 12 := .close 7 0x109791a490a47194a97474a0a470
private theorem box27031_7_gram135_checked : box27031_7_gram135.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram134_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram135_run (by decide +kernel)

private def box27031_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram134_right.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470))).map Grid.toRows)
private def box27031_7_gram136_run0 : Option (Grid 12) := box27031_7_gram136_run0Rows.map Grid.ofRows
private theorem box27031_7_gram136_run0_eq : (box27031_7_gram134_right.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470)) = box27031_7_gram136_run0 := by decide +kernel

private theorem box27031_7_gram136_run : box27031_7_gram134_right.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470) = box27031_7_gram136_run0 :=
  box27031_7_gram136_run0_eq

def box27031_7_gram136 : Tree 12 := .close 7 0x109791a490a47194a97474a0a470
private theorem box27031_7_gram136_checked : box27031_7_gram136.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram134_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram136_run (by decide +kernel)

def box27031_7_gram134 : Tree 12 := .split 3 0xa13090a7a430 0 7 (44346197587929) box27031_7_gram135 box27031_7_gram136
private theorem box27031_7_gram134_checked : box27031_7_gram134.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram126_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram134_run box27031_7_gram134_left_eq box27031_7_gram134_right_eq box27031_7_gram135_checked box27031_7_gram136_checked

def box27031_7_gram126 : Tree 12 := .split 1 0xa497 0 10 (-88742881504401) box27031_7_gram127 box27031_7_gram134
private theorem box27031_7_gram126_checked : box27031_7_gram126.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram125_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram126_run box27031_7_gram126_left_eq box27031_7_gram126_right_eq box27031_7_gram127_checked box27031_7_gram134_checked

private theorem box27031_7_gram137_run : box27031_7_gram125_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram125_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram125_right

private def box27031_7_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram125_right 0 0 0 10 (-88742881504401) false).map Grid.toRows)
private def box27031_7_gram137_left : Option (Grid 12) := box27031_7_gram137_leftRows.map Grid.ofRows
private theorem box27031_7_gram137_left_eq : splitChild? row27031Orientation.signs box27031_7_gram125_right 0 0 0 10 (-88742881504401) false = box27031_7_gram137_left := by decide +kernel

private def box27031_7_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram125_right 0 0 0 10 (-88742881504401) true).map Grid.toRows)
private def box27031_7_gram137_right : Option (Grid 12) := box27031_7_gram137_rightRows.map Grid.ofRows
private theorem box27031_7_gram137_right_eq : splitChild? row27031Orientation.signs box27031_7_gram125_right 0 0 0 10 (-88742881504401) true = box27031_7_gram137_right := by decide +kernel

private def box27031_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram137_left.bind (run row27031Orientation.signs 3 0x80a787a0a430))).map Grid.toRows)
private def box27031_7_gram138_run0 : Option (Grid 12) := box27031_7_gram138_run0Rows.map Grid.ofRows
private theorem box27031_7_gram138_run0_eq : (box27031_7_gram137_left.bind (run row27031Orientation.signs 3 0x80a787a0a430)) = box27031_7_gram138_run0 := by decide +kernel

private theorem box27031_7_gram138_run : box27031_7_gram137_left.bind (run row27031Orientation.signs 3 0x80a787a0a430) = box27031_7_gram138_run0 :=
  box27031_7_gram138_run0_eq

private def box27031_7_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram138_run0 0 0 0 7 (44346197587929) false).map Grid.toRows)
private def box27031_7_gram138_left : Option (Grid 12) := box27031_7_gram138_leftRows.map Grid.ofRows
private theorem box27031_7_gram138_left_eq : splitChild? row27031Orientation.signs box27031_7_gram138_run0 0 0 0 7 (44346197587929) false = box27031_7_gram138_left := by decide +kernel

private def box27031_7_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram138_run0 0 0 0 7 (44346197587929) true).map Grid.toRows)
private def box27031_7_gram138_right : Option (Grid 12) := box27031_7_gram138_rightRows.map Grid.ofRows
private theorem box27031_7_gram138_right_eq : splitChild? row27031Orientation.signs box27031_7_gram138_run0 0 0 0 7 (44346197587929) true = box27031_7_gram138_right := by decide +kernel

private def box27031_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram138_left.bind (run row27031Orientation.signs 19 0x8074804387a08470843080a78043804187a0847080a7804187a08470804187a0847080a787a0))).map Grid.toRows)
private def box27031_7_gram139_run0 : Option (Grid 12) := box27031_7_gram139_run0Rows.map Grid.ofRows
private theorem box27031_7_gram139_run0_eq : (box27031_7_gram138_left.bind (run row27031Orientation.signs 19 0x8074804387a08470843080a78043804187a0847080a7804187a08470804187a0847080a787a0)) = box27031_7_gram139_run0 := by decide +kernel

private theorem box27031_7_gram139_run : box27031_7_gram138_left.bind (run row27031Orientation.signs 19 0x8074804387a08470843080a78043804187a0847080a7804187a08470804187a0847080a787a0) = box27031_7_gram139_run0 :=
  box27031_7_gram139_run0_eq

def box27031_7_gram139 : Tree 12 := .close 19 0x8074804387a08470843080a78043804187a0847080a7804187a08470804187a0847080a787a0
private theorem box27031_7_gram139_checked : box27031_7_gram139.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram138_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram139_run (by decide +kernel)

private theorem box27031_7_gram140_run : box27031_7_gram138_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram138_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram138_right

private def box27031_7_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram138_right 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram140_left : Option (Grid 12) := box27031_7_gram140_leftRows.map Grid.ofRows
private theorem box27031_7_gram140_left_eq : splitChild? row27031Orientation.signs box27031_7_gram138_right 0 0 4 7 (-137144582048528) false = box27031_7_gram140_left := by decide +kernel

private def box27031_7_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram138_right 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram140_right : Option (Grid 12) := box27031_7_gram140_rightRows.map Grid.ofRows
private theorem box27031_7_gram140_right_eq : splitChild? row27031Orientation.signs box27031_7_gram138_right 0 0 4 7 (-137144582048528) true = box27031_7_gram140_right := by decide +kernel

private def box27031_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram140_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_7_gram141_run0 : Option (Grid 12) := box27031_7_gram141_run0Rows.map Grid.ofRows
private theorem box27031_7_gram141_run0_eq : (box27031_7_gram140_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_7_gram141_run0 := by decide +kernel

private theorem box27031_7_gram141_run : box27031_7_gram140_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_7_gram141_run0 :=
  box27031_7_gram141_run0_eq

def box27031_7_gram141 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_7_gram141_checked : box27031_7_gram141.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram140_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram141_run (by decide +kernel)

private def box27031_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram140_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_7_gram142_run0 : Option (Grid 12) := box27031_7_gram142_run0Rows.map Grid.ofRows
private theorem box27031_7_gram142_run0_eq : (box27031_7_gram140_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_7_gram142_run0 := by decide +kernel

private theorem box27031_7_gram142_run : box27031_7_gram140_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_7_gram142_run0 :=
  box27031_7_gram142_run0_eq

def box27031_7_gram142 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_7_gram142_checked : box27031_7_gram142.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram140_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram142_run (by decide +kernel)

def box27031_7_gram140 : Tree 12 := .split 0 0x0 4 7 (-137144582048528) box27031_7_gram141 box27031_7_gram142
private theorem box27031_7_gram140_checked : box27031_7_gram140.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram138_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram140_run box27031_7_gram140_left_eq box27031_7_gram140_right_eq box27031_7_gram141_checked box27031_7_gram142_checked

def box27031_7_gram138 : Tree 12 := .split 3 0x80a787a0a430 0 7 (44346197587929) box27031_7_gram139 box27031_7_gram140
private theorem box27031_7_gram138_checked : box27031_7_gram138.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram137_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram138_run box27031_7_gram138_left_eq box27031_7_gram138_right_eq box27031_7_gram139_checked box27031_7_gram140_checked

private def box27031_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram137_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_7_gram143_run0 : Option (Grid 12) := box27031_7_gram143_run0Rows.map Grid.ofRows
private theorem box27031_7_gram143_run0_eq : (box27031_7_gram137_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_7_gram143_run0 := by decide +kernel

private theorem box27031_7_gram143_run : box27031_7_gram137_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_7_gram143_run0 :=
  box27031_7_gram143_run0_eq

private def box27031_7_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram143_run0 0 0 0 7 (44346197587929) false).map Grid.toRows)
private def box27031_7_gram143_left : Option (Grid 12) := box27031_7_gram143_leftRows.map Grid.ofRows
private theorem box27031_7_gram143_left_eq : splitChild? row27031Orientation.signs box27031_7_gram143_run0 0 0 0 7 (44346197587929) false = box27031_7_gram143_left := by decide +kernel

private def box27031_7_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram143_run0 0 0 0 7 (44346197587929) true).map Grid.toRows)
private def box27031_7_gram143_right : Option (Grid 12) := box27031_7_gram143_rightRows.map Grid.ofRows
private theorem box27031_7_gram143_right_eq : splitChild? row27031Orientation.signs box27031_7_gram143_run0 0 0 0 7 (44346197587929) true = box27031_7_gram143_right := by decide +kernel

private def box27031_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram143_left.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_7_gram144_run0 : Option (Grid 12) := box27031_7_gram144_run0Rows.map Grid.ofRows
private theorem box27031_7_gram144_run0_eq : (box27031_7_gram143_left.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_7_gram144_run0 := by decide +kernel

private theorem box27031_7_gram144_run : box27031_7_gram143_left.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_7_gram144_run0 :=
  box27031_7_gram144_run0_eq

def box27031_7_gram144 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_7_gram144_checked : box27031_7_gram144.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram143_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram144_run (by decide +kernel)

private def box27031_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram143_right.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_7_gram145_run0 : Option (Grid 12) := box27031_7_gram145_run0Rows.map Grid.ofRows
private theorem box27031_7_gram145_run0_eq : (box27031_7_gram143_right.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_7_gram145_run0 := by decide +kernel

private theorem box27031_7_gram145_run : box27031_7_gram143_right.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_7_gram145_run0 :=
  box27031_7_gram145_run0_eq

def box27031_7_gram145 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_7_gram145_checked : box27031_7_gram145.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram143_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram145_run (by decide +kernel)

def box27031_7_gram143 : Tree 12 := .split 1 0xa430 0 7 (44346197587929) box27031_7_gram144 box27031_7_gram145
private theorem box27031_7_gram143_checked : box27031_7_gram143.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram137_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram143_run box27031_7_gram143_left_eq box27031_7_gram143_right_eq box27031_7_gram144_checked box27031_7_gram145_checked

def box27031_7_gram137 : Tree 12 := .split 0 0x0 0 10 (-88742881504401) box27031_7_gram138 box27031_7_gram143
private theorem box27031_7_gram137_checked : box27031_7_gram137.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram125_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram137_run box27031_7_gram137_left_eq box27031_7_gram137_right_eq box27031_7_gram138_checked box27031_7_gram143_checked

def box27031_7_gram125 : Tree 12 := .split 0 0x0 4 7 (-160344178163677) box27031_7_gram126 box27031_7_gram137
private theorem box27031_7_gram125_checked : box27031_7_gram125.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram124_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram125_run box27031_7_gram125_left_eq box27031_7_gram125_right_eq box27031_7_gram126_checked box27031_7_gram137_checked

private def box27031_7_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram124_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_7_gram146_run0 : Option (Grid 12) := box27031_7_gram146_run0Rows.map Grid.ofRows
private theorem box27031_7_gram146_run0_eq : (box27031_7_gram124_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_7_gram146_run0 := by decide +kernel

private theorem box27031_7_gram146_run : box27031_7_gram124_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_7_gram146_run0 :=
  box27031_7_gram146_run0_eq

private def box27031_7_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram146_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram146_left : Option (Grid 12) := box27031_7_gram146_leftRows.map Grid.ofRows
private theorem box27031_7_gram146_left_eq : splitChild? row27031Orientation.signs box27031_7_gram146_run0 0 0 4 7 (-160344178163677) false = box27031_7_gram146_left := by decide +kernel

private def box27031_7_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram146_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram146_right : Option (Grid 12) := box27031_7_gram146_rightRows.map Grid.ofRows
private theorem box27031_7_gram146_right_eq : splitChild? row27031Orientation.signs box27031_7_gram146_run0 0 0 4 7 (-160344178163677) true = box27031_7_gram146_right := by decide +kernel

private def box27031_7_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram146_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_7_gram147_run0 : Option (Grid 12) := box27031_7_gram147_run0Rows.map Grid.ofRows
private theorem box27031_7_gram147_run0_eq : (box27031_7_gram146_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_7_gram147_run0 := by decide +kernel

private theorem box27031_7_gram147_run : box27031_7_gram146_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_7_gram147_run0 :=
  box27031_7_gram147_run0_eq

private def box27031_7_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram147_run0 0 0 0 10 (-88742881504401) false).map Grid.toRows)
private def box27031_7_gram147_left : Option (Grid 12) := box27031_7_gram147_leftRows.map Grid.ofRows
private theorem box27031_7_gram147_left_eq : splitChild? row27031Orientation.signs box27031_7_gram147_run0 0 0 0 10 (-88742881504401) false = box27031_7_gram147_left := by decide +kernel

private def box27031_7_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram147_run0 0 0 0 10 (-88742881504401) true).map Grid.toRows)
private def box27031_7_gram147_right : Option (Grid 12) := box27031_7_gram147_rightRows.map Grid.ofRows
private theorem box27031_7_gram147_right_eq : splitChild? row27031Orientation.signs box27031_7_gram147_run0 0 0 0 10 (-88742881504401) true = box27031_7_gram147_right := by decide +kernel

private def box27031_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram147_left.bind (run row27031Orientation.signs 2 0xa430a130))).map Grid.toRows)
private def box27031_7_gram148_run0 : Option (Grid 12) := box27031_7_gram148_run0Rows.map Grid.ofRows
private theorem box27031_7_gram148_run0_eq : (box27031_7_gram147_left.bind (run row27031Orientation.signs 2 0xa430a130)) = box27031_7_gram148_run0 := by decide +kernel

private theorem box27031_7_gram148_run : box27031_7_gram147_left.bind (run row27031Orientation.signs 2 0xa430a130) = box27031_7_gram148_run0 :=
  box27031_7_gram148_run0_eq

private def box27031_7_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram148_run0 0 0 0 7 (90745389818228) false).map Grid.toRows)
private def box27031_7_gram148_left : Option (Grid 12) := box27031_7_gram148_leftRows.map Grid.ofRows
private theorem box27031_7_gram148_left_eq : splitChild? row27031Orientation.signs box27031_7_gram148_run0 0 0 0 7 (90745389818228) false = box27031_7_gram148_left := by decide +kernel

private def box27031_7_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram148_run0 0 0 0 7 (90745389818228) true).map Grid.toRows)
private def box27031_7_gram148_right : Option (Grid 12) := box27031_7_gram148_rightRows.map Grid.ofRows
private theorem box27031_7_gram148_right_eq : splitChild? row27031Orientation.signs box27031_7_gram148_run0 0 0 0 7 (90745389818228) true = box27031_7_gram148_right := by decide +kernel

private theorem box27031_7_gram149_run : box27031_7_gram148_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram148_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram148_left

private def box27031_7_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram148_left 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram149_left : Option (Grid 12) := box27031_7_gram149_leftRows.map Grid.ofRows
private theorem box27031_7_gram149_left_eq : splitChild? row27031Orientation.signs box27031_7_gram148_left 0 0 4 7 (-183543774278827) false = box27031_7_gram149_left := by decide +kernel

private def box27031_7_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram148_left 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram149_right : Option (Grid 12) := box27031_7_gram149_rightRows.map Grid.ofRows
private theorem box27031_7_gram149_right_eq : splitChild? row27031Orientation.signs box27031_7_gram148_left 0 0 4 7 (-183543774278827) true = box27031_7_gram149_right := by decide +kernel

private def box27031_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram149_left.bind (run row27031Orientation.signs 9 0x9074904190a7a9749174a4717140a4977194))).map Grid.toRows)
private def box27031_7_gram150_run0 : Option (Grid 12) := box27031_7_gram150_run0Rows.map Grid.ofRows
private theorem box27031_7_gram150_run0_eq : (box27031_7_gram149_left.bind (run row27031Orientation.signs 9 0x9074904190a7a9749174a4717140a4977194)) = box27031_7_gram150_run0 := by decide +kernel

private theorem box27031_7_gram150_run : box27031_7_gram149_left.bind (run row27031Orientation.signs 9 0x9074904190a7a9749174a4717140a4977194) = box27031_7_gram150_run0 :=
  box27031_7_gram150_run0_eq

def box27031_7_gram150 : Tree 12 := .close 9 0x9074904190a7a9749174a4717140a4977194
private theorem box27031_7_gram150_checked : box27031_7_gram150.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram149_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram150_run (by decide +kernel)

private def box27031_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram149_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_7_gram151_run0 : Option (Grid 12) := box27031_7_gram151_run0Rows.map Grid.ofRows
private theorem box27031_7_gram151_run0_eq : (box27031_7_gram149_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_7_gram151_run0 := by decide +kernel

private theorem box27031_7_gram151_run : box27031_7_gram149_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_7_gram151_run0 :=
  box27031_7_gram151_run0_eq

def box27031_7_gram151 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_7_gram151_checked : box27031_7_gram151.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram149_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram151_run (by decide +kernel)

def box27031_7_gram149 : Tree 12 := .split 0 0x0 4 7 (-183543774278827) box27031_7_gram150 box27031_7_gram151
private theorem box27031_7_gram149_checked : box27031_7_gram149.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram148_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram149_run box27031_7_gram149_left_eq box27031_7_gram149_right_eq box27031_7_gram150_checked box27031_7_gram151_checked

private def box27031_7_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram148_right.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_7_gram152_run0 : Option (Grid 12) := box27031_7_gram152_run0Rows.map Grid.ofRows
private theorem box27031_7_gram152_run0_eq : (box27031_7_gram148_right.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_7_gram152_run0 := by decide +kernel

private theorem box27031_7_gram152_run : box27031_7_gram148_right.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_7_gram152_run0 :=
  box27031_7_gram152_run0_eq

private def box27031_7_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram152_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram152_left : Option (Grid 12) := box27031_7_gram152_leftRows.map Grid.ofRows
private theorem box27031_7_gram152_left_eq : splitChild? row27031Orientation.signs box27031_7_gram152_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram152_left := by decide +kernel

private def box27031_7_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram152_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram152_right : Option (Grid 12) := box27031_7_gram152_rightRows.map Grid.ofRows
private theorem box27031_7_gram152_right_eq : splitChild? row27031Orientation.signs box27031_7_gram152_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram152_right := by decide +kernel

private def box27031_7_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram152_left.bind (run row27031Orientation.signs 19 0x10977094907491439372907292a1a9719341904121309174734173a032a0a3407140a4977194))).map Grid.toRows)
private def box27031_7_gram153_run0 : Option (Grid 12) := box27031_7_gram153_run0Rows.map Grid.ofRows
private theorem box27031_7_gram153_run0_eq : (box27031_7_gram152_left.bind (run row27031Orientation.signs 19 0x10977094907491439372907292a1a9719341904121309174734173a032a0a3407140a4977194)) = box27031_7_gram153_run0 := by decide +kernel

private theorem box27031_7_gram153_run : box27031_7_gram152_left.bind (run row27031Orientation.signs 19 0x10977094907491439372907292a1a9719341904121309174734173a032a0a3407140a4977194) = box27031_7_gram153_run0 :=
  box27031_7_gram153_run0_eq

def box27031_7_gram153 : Tree 12 := .close 19 0x10977094907491439372907292a1a9719341904121309174734173a032a0a3407140a4977194
private theorem box27031_7_gram153_checked : box27031_7_gram153.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram152_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram153_run (by decide +kernel)

private def box27031_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram152_right.bind (run row27031Orientation.signs 18 0x90439372907292a1a9719071934173a032a0a270a3407340a1309174a074a47173417140))).map Grid.toRows)
private def box27031_7_gram154_run0 : Option (Grid 12) := box27031_7_gram154_run0Rows.map Grid.ofRows
private theorem box27031_7_gram154_run0_eq : (box27031_7_gram152_right.bind (run row27031Orientation.signs 18 0x90439372907292a1a9719071934173a032a0a270a3407340a1309174a074a47173417140)) = box27031_7_gram154_run0 := by decide +kernel

private theorem box27031_7_gram154_run : box27031_7_gram152_right.bind (run row27031Orientation.signs 18 0x90439372907292a1a9719071934173a032a0a270a3407340a1309174a074a47173417140) = box27031_7_gram154_run0 :=
  box27031_7_gram154_run0_eq

def box27031_7_gram154 : Tree 12 := .close 18 0x90439372907292a1a9719071934173a032a0a270a3407340a1309174a074a47173417140
private theorem box27031_7_gram154_checked : box27031_7_gram154.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram152_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram154_run (by decide +kernel)

def box27031_7_gram152 : Tree 12 := .split 3 0x213032a0a270 4 7 (-183543774278827) box27031_7_gram153 box27031_7_gram154
private theorem box27031_7_gram152_checked : box27031_7_gram152.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram148_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram152_run box27031_7_gram152_left_eq box27031_7_gram152_right_eq box27031_7_gram153_checked box27031_7_gram154_checked

def box27031_7_gram148 : Tree 12 := .split 2 0xa430a130 0 7 (90745389818228) box27031_7_gram149 box27031_7_gram152
private theorem box27031_7_gram148_checked : box27031_7_gram148.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram147_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram148_run box27031_7_gram148_left_eq box27031_7_gram148_right_eq box27031_7_gram149_checked box27031_7_gram152_checked

private def box27031_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram147_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_7_gram155_run0 : Option (Grid 12) := box27031_7_gram155_run0Rows.map Grid.ofRows
private theorem box27031_7_gram155_run0_eq : (box27031_7_gram147_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_7_gram155_run0 := by decide +kernel

private theorem box27031_7_gram155_run : box27031_7_gram147_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_7_gram155_run0 :=
  box27031_7_gram155_run0_eq

private def box27031_7_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram155_run0 0 0 0 7 (90745389818228) false).map Grid.toRows)
private def box27031_7_gram155_left : Option (Grid 12) := box27031_7_gram155_leftRows.map Grid.ofRows
private theorem box27031_7_gram155_left_eq : splitChild? row27031Orientation.signs box27031_7_gram155_run0 0 0 0 7 (90745389818228) false = box27031_7_gram155_left := by decide +kernel

private def box27031_7_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram155_run0 0 0 0 7 (90745389818228) true).map Grid.toRows)
private def box27031_7_gram155_right : Option (Grid 12) := box27031_7_gram155_rightRows.map Grid.ofRows
private theorem box27031_7_gram155_right_eq : splitChild? row27031Orientation.signs box27031_7_gram155_run0 0 0 0 7 (90745389818228) true = box27031_7_gram155_right := by decide +kernel

private def box27031_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram155_left.bind (run row27031Orientation.signs 3 0x904191747140))).map Grid.toRows)
private def box27031_7_gram156_run0 : Option (Grid 12) := box27031_7_gram156_run0Rows.map Grid.ofRows
private theorem box27031_7_gram156_run0_eq : (box27031_7_gram155_left.bind (run row27031Orientation.signs 3 0x904191747140)) = box27031_7_gram156_run0 := by decide +kernel

private theorem box27031_7_gram156_run : box27031_7_gram155_left.bind (run row27031Orientation.signs 3 0x904191747140) = box27031_7_gram156_run0 :=
  box27031_7_gram156_run0_eq

private def box27031_7_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram156_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram156_left : Option (Grid 12) := box27031_7_gram156_leftRows.map Grid.ofRows
private theorem box27031_7_gram156_left_eq : splitChild? row27031Orientation.signs box27031_7_gram156_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram156_left := by decide +kernel

private def box27031_7_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram156_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram156_right : Option (Grid 12) := box27031_7_gram156_rightRows.map Grid.ofRows
private theorem box27031_7_gram156_right_eq : splitChild? row27031Orientation.signs box27031_7_gram156_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram156_right := by decide +kernel

private def box27031_7_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram156_left.bind (run row27031Orientation.signs 5 0xa94090a7a497a974a470))).map Grid.toRows)
private def box27031_7_gram157_run0 : Option (Grid 12) := box27031_7_gram157_run0Rows.map Grid.ofRows
private theorem box27031_7_gram157_run0_eq : (box27031_7_gram156_left.bind (run row27031Orientation.signs 5 0xa94090a7a497a974a470)) = box27031_7_gram157_run0 := by decide +kernel

private theorem box27031_7_gram157_run : box27031_7_gram156_left.bind (run row27031Orientation.signs 5 0xa94090a7a497a974a470) = box27031_7_gram157_run0 :=
  box27031_7_gram157_run0_eq

def box27031_7_gram157 : Tree 12 := .close 5 0xa94090a7a497a974a470
private theorem box27031_7_gram157_checked : box27031_7_gram157.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram156_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram157_run (by decide +kernel)

private def box27031_7_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram156_right.bind (run row27031Orientation.signs 2 0xa074a470))).map Grid.toRows)
private def box27031_7_gram158_run0 : Option (Grid 12) := box27031_7_gram158_run0Rows.map Grid.ofRows
private theorem box27031_7_gram158_run0_eq : (box27031_7_gram156_right.bind (run row27031Orientation.signs 2 0xa074a470)) = box27031_7_gram158_run0 := by decide +kernel

private theorem box27031_7_gram158_run : box27031_7_gram156_right.bind (run row27031Orientation.signs 2 0xa074a470) = box27031_7_gram158_run0 :=
  box27031_7_gram158_run0_eq

def box27031_7_gram158 : Tree 12 := .close 2 0xa074a470
private theorem box27031_7_gram158_checked : box27031_7_gram158.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram156_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram158_run (by decide +kernel)

def box27031_7_gram156 : Tree 12 := .split 3 0x904191747140 4 7 (-183543774278827) box27031_7_gram157 box27031_7_gram158
private theorem box27031_7_gram156_checked : box27031_7_gram156.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram155_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram156_run box27031_7_gram156_left_eq box27031_7_gram156_right_eq box27031_7_gram157_checked box27031_7_gram158_checked

private def box27031_7_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram155_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_7_gram159_run0 : Option (Grid 12) := box27031_7_gram159_run0Rows.map Grid.ofRows
private theorem box27031_7_gram159_run0_eq : (box27031_7_gram155_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_7_gram159_run0 := by decide +kernel

private theorem box27031_7_gram159_run : box27031_7_gram155_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_7_gram159_run0 :=
  box27031_7_gram159_run0_eq

private def box27031_7_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram159_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram159_left : Option (Grid 12) := box27031_7_gram159_leftRows.map Grid.ofRows
private theorem box27031_7_gram159_left_eq : splitChild? row27031Orientation.signs box27031_7_gram159_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram159_left := by decide +kernel

private def box27031_7_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram159_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram159_right : Option (Grid 12) := box27031_7_gram159_rightRows.map Grid.ofRows
private theorem box27031_7_gram159_right_eq : splitChild? row27031Orientation.signs box27031_7_gram159_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram159_right := by decide +kernel

private def box27031_7_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram159_left.bind (run row27031Orientation.signs 19 0x7094907490a39372907292a1a97193419041a13021309174734132a0a3407140a49771947340))).map Grid.toRows)
private def box27031_7_gram160_run0 : Option (Grid 12) := box27031_7_gram160_run0Rows.map Grid.ofRows
private theorem box27031_7_gram160_run0_eq : (box27031_7_gram159_left.bind (run row27031Orientation.signs 19 0x7094907490a39372907292a1a97193419041a13021309174734132a0a3407140a49771947340)) = box27031_7_gram160_run0 := by decide +kernel

private theorem box27031_7_gram160_run : box27031_7_gram159_left.bind (run row27031Orientation.signs 19 0x7094907490a39372907292a1a97193419041a13021309174734132a0a3407140a49771947340) = box27031_7_gram160_run0 :=
  box27031_7_gram160_run0_eq

def box27031_7_gram160 : Tree 12 := .close 19 0x7094907490a39372907292a1a97193419041a13021309174734132a0a3407140a49771947340
private theorem box27031_7_gram160_checked : box27031_7_gram160.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram159_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram160_run (by decide +kernel)

private def box27031_7_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram159_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_7_gram161_run0 : Option (Grid 12) := box27031_7_gram161_run0Rows.map Grid.ofRows
private theorem box27031_7_gram161_run0_eq : (box27031_7_gram159_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_7_gram161_run0 := by decide +kernel

private theorem box27031_7_gram161_run : box27031_7_gram159_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_7_gram161_run0 :=
  box27031_7_gram161_run0_eq

def box27031_7_gram161 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_7_gram161_checked : box27031_7_gram161.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram159_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram161_run (by decide +kernel)

def box27031_7_gram159 : Tree 12 := .split 2 0x90a7a270 4 7 (-183543774278827) box27031_7_gram160 box27031_7_gram161
private theorem box27031_7_gram159_checked : box27031_7_gram159.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram155_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram159_run box27031_7_gram159_left_eq box27031_7_gram159_right_eq box27031_7_gram160_checked box27031_7_gram161_checked

def box27031_7_gram155 : Tree 12 := .split 1 0xa430 0 7 (90745389818228) box27031_7_gram156 box27031_7_gram159
private theorem box27031_7_gram155_checked : box27031_7_gram155.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram147_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram155_run box27031_7_gram155_left_eq box27031_7_gram155_right_eq box27031_7_gram156_checked box27031_7_gram159_checked

def box27031_7_gram147 : Tree 12 := .split 2 0xa4977194 0 10 (-88742881504401) box27031_7_gram148 box27031_7_gram155
private theorem box27031_7_gram147_checked : box27031_7_gram147.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram146_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram147_run box27031_7_gram147_left_eq box27031_7_gram147_right_eq box27031_7_gram148_checked box27031_7_gram155_checked

private theorem box27031_7_gram162_run : box27031_7_gram146_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram146_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram146_right

private def box27031_7_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram146_right 0 0 0 10 (-88742881504401) false).map Grid.toRows)
private def box27031_7_gram162_left : Option (Grid 12) := box27031_7_gram162_leftRows.map Grid.ofRows
private theorem box27031_7_gram162_left_eq : splitChild? row27031Orientation.signs box27031_7_gram146_right 0 0 0 10 (-88742881504401) false = box27031_7_gram162_left := by decide +kernel

private def box27031_7_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram146_right 0 0 0 10 (-88742881504401) true).map Grid.toRows)
private def box27031_7_gram162_right : Option (Grid 12) := box27031_7_gram162_rightRows.map Grid.ofRows
private theorem box27031_7_gram162_right_eq : splitChild? row27031Orientation.signs box27031_7_gram146_right 0 0 0 10 (-88742881504401) true = box27031_7_gram162_right := by decide +kernel

private def box27031_7_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram162_left.bind (run row27031Orientation.signs 3 0xa430a130a310))).map Grid.toRows)
private def box27031_7_gram163_run0 : Option (Grid 12) := box27031_7_gram163_run0Rows.map Grid.ofRows
private theorem box27031_7_gram163_run0_eq : (box27031_7_gram162_left.bind (run row27031Orientation.signs 3 0xa430a130a310)) = box27031_7_gram163_run0 := by decide +kernel

private theorem box27031_7_gram163_run : box27031_7_gram162_left.bind (run row27031Orientation.signs 3 0xa430a130a310) = box27031_7_gram163_run0 :=
  box27031_7_gram163_run0_eq

private def box27031_7_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram163_run0 0 0 0 7 (90745389818228) false).map Grid.toRows)
private def box27031_7_gram163_left : Option (Grid 12) := box27031_7_gram163_leftRows.map Grid.ofRows
private theorem box27031_7_gram163_left_eq : splitChild? row27031Orientation.signs box27031_7_gram163_run0 0 0 0 7 (90745389818228) false = box27031_7_gram163_left := by decide +kernel

private def box27031_7_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram163_run0 0 0 0 7 (90745389818228) true).map Grid.toRows)
private def box27031_7_gram163_right : Option (Grid 12) := box27031_7_gram163_rightRows.map Grid.ofRows
private theorem box27031_7_gram163_right_eq : splitChild? row27031Orientation.signs box27031_7_gram163_run0 0 0 0 7 (90745389818228) true = box27031_7_gram163_right := by decide +kernel

private def box27031_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram163_left.bind (run row27031Orientation.signs 7 0x42a07130423173a032a0a2704270))).map Grid.toRows)
private def box27031_7_gram164_run0 : Option (Grid 12) := box27031_7_gram164_run0Rows.map Grid.ofRows
private theorem box27031_7_gram164_run0_eq : (box27031_7_gram163_left.bind (run row27031Orientation.signs 7 0x42a07130423173a032a0a2704270)) = box27031_7_gram164_run0 := by decide +kernel

private theorem box27031_7_gram164_run : box27031_7_gram163_left.bind (run row27031Orientation.signs 7 0x42a07130423173a032a0a2704270) = box27031_7_gram164_run0 :=
  box27031_7_gram164_run0_eq

private def box27031_7_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram164_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram164_left : Option (Grid 12) := box27031_7_gram164_leftRows.map Grid.ofRows
private theorem box27031_7_gram164_left_eq : splitChild? row27031Orientation.signs box27031_7_gram164_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram164_left := by decide +kernel

private def box27031_7_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram164_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram164_right : Option (Grid 12) := box27031_7_gram164_rightRows.map Grid.ofRows
private theorem box27031_7_gram164_right_eq : splitChild? row27031Orientation.signs box27031_7_gram164_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram164_right := by decide +kernel

private def box27031_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram164_left.bind (run row27031Orientation.signs 5 0xa470742042a7a4974270))).map Grid.toRows)
private def box27031_7_gram165_run0 : Option (Grid 12) := box27031_7_gram165_run0Rows.map Grid.ofRows
private theorem box27031_7_gram165_run0_eq : (box27031_7_gram164_left.bind (run row27031Orientation.signs 5 0xa470742042a7a4974270)) = box27031_7_gram165_run0 := by decide +kernel

private theorem box27031_7_gram165_run : box27031_7_gram164_left.bind (run row27031Orientation.signs 5 0xa470742042a7a4974270) = box27031_7_gram165_run0 :=
  box27031_7_gram165_run0_eq

def box27031_7_gram165 : Tree 12 := .close 5 0xa470742042a7a4974270
private theorem box27031_7_gram165_checked : box27031_7_gram165.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram164_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram165_run (by decide +kernel)

private def box27031_7_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram164_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140))).map Grid.toRows)
private def box27031_7_gram166_run0 : Option (Grid 12) := box27031_7_gram166_run0Rows.map Grid.ofRows
private theorem box27031_7_gram166_run0_eq : (box27031_7_gram164_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140)) = box27031_7_gram166_run0 := by decide +kernel

private theorem box27031_7_gram166_run : box27031_7_gram164_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140) = box27031_7_gram166_run0 :=
  box27031_7_gram166_run0_eq

def box27031_7_gram166 : Tree 12 := .close 6 0xa074a4717140713073417140
private theorem box27031_7_gram166_checked : box27031_7_gram166.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram164_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram166_run (by decide +kernel)

def box27031_7_gram164 : Tree 12 := .split 7 0x42a07130423173a032a0a2704270 4 7 (-137144582048528) box27031_7_gram165 box27031_7_gram166
private theorem box27031_7_gram164_checked : box27031_7_gram164.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram163_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram164_run box27031_7_gram164_left_eq box27031_7_gram164_right_eq box27031_7_gram165_checked box27031_7_gram166_checked

private def box27031_7_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram163_right.bind (run row27031Orientation.signs 3 0x713073407320))).map Grid.toRows)
private def box27031_7_gram167_run0 : Option (Grid 12) := box27031_7_gram167_run0Rows.map Grid.ofRows
private theorem box27031_7_gram167_run0_eq : (box27031_7_gram163_right.bind (run row27031Orientation.signs 3 0x713073407320)) = box27031_7_gram167_run0 := by decide +kernel

private theorem box27031_7_gram167_run : box27031_7_gram163_right.bind (run row27031Orientation.signs 3 0x713073407320) = box27031_7_gram167_run0 :=
  box27031_7_gram167_run0_eq

private def box27031_7_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram167_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram167_left : Option (Grid 12) := box27031_7_gram167_leftRows.map Grid.ofRows
private theorem box27031_7_gram167_left_eq : splitChild? row27031Orientation.signs box27031_7_gram167_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram167_left := by decide +kernel

private def box27031_7_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram167_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram167_right : Option (Grid 12) := box27031_7_gram167_rightRows.map Grid.ofRows
private theorem box27031_7_gram167_right_eq : splitChild? row27031Orientation.signs box27031_7_gram167_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram167_right := by decide +kernel

private def box27031_7_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram167_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_7_gram168_run0 : Option (Grid 12) := box27031_7_gram168_run0Rows.map Grid.ofRows
private theorem box27031_7_gram168_run0_eq : (box27031_7_gram167_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_7_gram168_run0 := by decide +kernel

private theorem box27031_7_gram168_run : box27031_7_gram167_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_7_gram168_run0 :=
  box27031_7_gram168_run0_eq

def box27031_7_gram168 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_7_gram168_checked : box27031_7_gram168.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram167_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram168_run (by decide +kernel)

private def box27031_7_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram167_right.bind (run row27031Orientation.signs 3 0xa074a4717140))).map Grid.toRows)
private def box27031_7_gram169_run0 : Option (Grid 12) := box27031_7_gram169_run0Rows.map Grid.ofRows
private theorem box27031_7_gram169_run0_eq : (box27031_7_gram167_right.bind (run row27031Orientation.signs 3 0xa074a4717140)) = box27031_7_gram169_run0 := by decide +kernel

private theorem box27031_7_gram169_run : box27031_7_gram167_right.bind (run row27031Orientation.signs 3 0xa074a4717140) = box27031_7_gram169_run0 :=
  box27031_7_gram169_run0_eq

def box27031_7_gram169 : Tree 12 := .close 3 0xa074a4717140
private theorem box27031_7_gram169_checked : box27031_7_gram169.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram167_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram169_run (by decide +kernel)

def box27031_7_gram167 : Tree 12 := .split 3 0x713073407320 4 7 (-137144582048528) box27031_7_gram168 box27031_7_gram169
private theorem box27031_7_gram167_checked : box27031_7_gram167.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram163_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram167_run box27031_7_gram167_left_eq box27031_7_gram167_right_eq box27031_7_gram168_checked box27031_7_gram169_checked

def box27031_7_gram163 : Tree 12 := .split 3 0xa430a130a310 0 7 (90745389818228) box27031_7_gram164 box27031_7_gram167
private theorem box27031_7_gram163_checked : box27031_7_gram163.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram162_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram163_run box27031_7_gram163_left_eq box27031_7_gram163_right_eq box27031_7_gram164_checked box27031_7_gram167_checked

private def box27031_7_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram162_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_7_gram170_run0 : Option (Grid 12) := box27031_7_gram170_run0Rows.map Grid.ofRows
private theorem box27031_7_gram170_run0_eq : (box27031_7_gram162_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_7_gram170_run0 := by decide +kernel

private theorem box27031_7_gram170_run : box27031_7_gram162_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_7_gram170_run0 :=
  box27031_7_gram170_run0_eq

private def box27031_7_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram170_run0 0 0 0 7 (90745389818228) false).map Grid.toRows)
private def box27031_7_gram170_left : Option (Grid 12) := box27031_7_gram170_leftRows.map Grid.ofRows
private theorem box27031_7_gram170_left_eq : splitChild? row27031Orientation.signs box27031_7_gram170_run0 0 0 0 7 (90745389818228) false = box27031_7_gram170_left := by decide +kernel

private def box27031_7_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram170_run0 0 0 0 7 (90745389818228) true).map Grid.toRows)
private def box27031_7_gram170_right : Option (Grid 12) := box27031_7_gram170_rightRows.map Grid.ofRows
private theorem box27031_7_gram170_right_eq : splitChild? row27031Orientation.signs box27031_7_gram170_run0 0 0 0 7 (90745389818228) true = box27031_7_gram170_right := by decide +kernel

private def box27031_7_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram170_left.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470))).map Grid.toRows)
private def box27031_7_gram171_run0 : Option (Grid 12) := box27031_7_gram171_run0Rows.map Grid.ofRows
private theorem box27031_7_gram171_run0_eq : (box27031_7_gram170_left.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470)) = box27031_7_gram171_run0 := by decide +kernel

private theorem box27031_7_gram171_run : box27031_7_gram170_left.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470) = box27031_7_gram171_run0 :=
  box27031_7_gram171_run0_eq

def box27031_7_gram171 : Tree 12 := .close 6 0xa74074a9a497a97474a0a470
private theorem box27031_7_gram171_checked : box27031_7_gram171.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram170_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram171_run (by decide +kernel)

private def box27031_7_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram170_right.bind (run row27031Orientation.signs 20 0xa094a9749074907292a1a971a470a1407140214074a990a7a49771a4917474a042a0a470a2707140))).map Grid.toRows)
private def box27031_7_gram172_run0 : Option (Grid 12) := box27031_7_gram172_run0Rows.map Grid.ofRows
private theorem box27031_7_gram172_run0_eq : (box27031_7_gram170_right.bind (run row27031Orientation.signs 20 0xa094a9749074907292a1a971a470a1407140214074a990a7a49771a4917474a042a0a470a2707140)) = box27031_7_gram172_run0 := by decide +kernel

private theorem box27031_7_gram172_run : box27031_7_gram170_right.bind (run row27031Orientation.signs 20 0xa094a9749074907292a1a971a470a1407140214074a990a7a49771a4917474a042a0a470a2707140) = box27031_7_gram172_run0 :=
  box27031_7_gram172_run0_eq

def box27031_7_gram172 : Tree 12 := .close 20 0xa094a9749074907292a1a971a470a1407140214074a990a7a49771a4917474a042a0a470a2707140
private theorem box27031_7_gram172_checked : box27031_7_gram172.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram170_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram172_run (by decide +kernel)

def box27031_7_gram170 : Tree 12 := .split 1 0xa430 0 7 (90745389818228) box27031_7_gram171 box27031_7_gram172
private theorem box27031_7_gram170_checked : box27031_7_gram170.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram162_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram170_run box27031_7_gram170_left_eq box27031_7_gram170_right_eq box27031_7_gram171_checked box27031_7_gram172_checked

def box27031_7_gram162 : Tree 12 := .split 0 0x0 0 10 (-88742881504401) box27031_7_gram163 box27031_7_gram170
private theorem box27031_7_gram162_checked : box27031_7_gram162.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram146_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram162_run box27031_7_gram162_left_eq box27031_7_gram162_right_eq box27031_7_gram163_checked box27031_7_gram170_checked

def box27031_7_gram146 : Tree 12 := .split 1 0x7320 4 7 (-160344178163677) box27031_7_gram147 box27031_7_gram162
private theorem box27031_7_gram146_checked : box27031_7_gram146.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram124_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram146_run box27031_7_gram146_left_eq box27031_7_gram146_right_eq box27031_7_gram147_checked box27031_7_gram162_checked

def box27031_7_gram124 : Tree 12 := .split 0 0x0 0 7 (67545793703079) box27031_7_gram125 box27031_7_gram146
private theorem box27031_7_gram124_checked : box27031_7_gram124.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram123_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram124_run box27031_7_gram124_left_eq box27031_7_gram124_right_eq box27031_7_gram125_checked box27031_7_gram146_checked

private def box27031_7_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram123_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_7_gram173_run0 : Option (Grid 12) := box27031_7_gram173_run0Rows.map Grid.ofRows
private theorem box27031_7_gram173_run0_eq : (box27031_7_gram123_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_7_gram173_run0 := by decide +kernel

private theorem box27031_7_gram173_run : box27031_7_gram123_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_7_gram173_run0 :=
  box27031_7_gram173_run0_eq

private def box27031_7_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram173_run0 0 0 0 7 (67545793703079) false).map Grid.toRows)
private def box27031_7_gram173_left : Option (Grid 12) := box27031_7_gram173_leftRows.map Grid.ofRows
private theorem box27031_7_gram173_left_eq : splitChild? row27031Orientation.signs box27031_7_gram173_run0 0 0 0 7 (67545793703079) false = box27031_7_gram173_left := by decide +kernel

private def box27031_7_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram173_run0 0 0 0 7 (67545793703079) true).map Grid.toRows)
private def box27031_7_gram173_right : Option (Grid 12) := box27031_7_gram173_rightRows.map Grid.ofRows
private theorem box27031_7_gram173_right_eq : splitChild? row27031Orientation.signs box27031_7_gram173_run0 0 0 0 7 (67545793703079) true = box27031_7_gram173_right := by decide +kernel

private def box27031_7_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram173_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_7_gram174_run0 : Option (Grid 12) := box27031_7_gram174_run0Rows.map Grid.ofRows
private theorem box27031_7_gram174_run0_eq : (box27031_7_gram173_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_7_gram174_run0 := by decide +kernel

private theorem box27031_7_gram174_run : box27031_7_gram173_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_7_gram174_run0 :=
  box27031_7_gram174_run0_eq

private def box27031_7_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram174_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram174_left : Option (Grid 12) := box27031_7_gram174_leftRows.map Grid.ofRows
private theorem box27031_7_gram174_left_eq : splitChild? row27031Orientation.signs box27031_7_gram174_run0 0 0 4 7 (-160344178163677) false = box27031_7_gram174_left := by decide +kernel

private def box27031_7_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram174_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram174_right : Option (Grid 12) := box27031_7_gram174_rightRows.map Grid.ofRows
private theorem box27031_7_gram174_right_eq : splitChild? row27031Orientation.signs box27031_7_gram174_run0 0 0 4 7 (-160344178163677) true = box27031_7_gram174_right := by decide +kernel

private def box27031_7_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram174_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470))).map Grid.toRows)
private def box27031_7_gram175_run0 : Option (Grid 12) := box27031_7_gram175_run0Rows.map Grid.ofRows
private theorem box27031_7_gram175_run0_eq : (box27031_7_gram174_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470)) = box27031_7_gram175_run0 := by decide +kernel

private theorem box27031_7_gram175_run : box27031_7_gram174_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470) = box27031_7_gram175_run0 :=
  box27031_7_gram175_run0_eq

def box27031_7_gram175 : Tree 12 := .close 4 0xa497a940a497a470
private theorem box27031_7_gram175_checked : box27031_7_gram175.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram174_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram175_run (by decide +kernel)

private def box27031_7_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram174_right.bind (run row27031Orientation.signs 10 0x10949174907474a0714074a9a49771a474a0a470))).map Grid.toRows)
private def box27031_7_gram176_run0 : Option (Grid 12) := box27031_7_gram176_run0Rows.map Grid.ofRows
private theorem box27031_7_gram176_run0_eq : (box27031_7_gram174_right.bind (run row27031Orientation.signs 10 0x10949174907474a0714074a9a49771a474a0a470)) = box27031_7_gram176_run0 := by decide +kernel

private theorem box27031_7_gram176_run : box27031_7_gram174_right.bind (run row27031Orientation.signs 10 0x10949174907474a0714074a9a49771a474a0a470) = box27031_7_gram176_run0 :=
  box27031_7_gram176_run0_eq

def box27031_7_gram176 : Tree 12 := .close 10 0x10949174907474a0714074a9a49771a474a0a470
private theorem box27031_7_gram176_checked : box27031_7_gram176.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram174_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram176_run (by decide +kernel)

def box27031_7_gram174 : Tree 12 := .split 1 0x90a7 4 7 (-160344178163677) box27031_7_gram175 box27031_7_gram176
private theorem box27031_7_gram174_checked : box27031_7_gram174.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram173_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram174_run box27031_7_gram174_left_eq box27031_7_gram174_right_eq box27031_7_gram175_checked box27031_7_gram176_checked

private def box27031_7_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram173_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_7_gram177_run0 : Option (Grid 12) := box27031_7_gram177_run0Rows.map Grid.ofRows
private theorem box27031_7_gram177_run0_eq : (box27031_7_gram173_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_7_gram177_run0 := by decide +kernel

private theorem box27031_7_gram177_run : box27031_7_gram173_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_7_gram177_run0 :=
  box27031_7_gram177_run0_eq

private def box27031_7_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram177_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram177_left : Option (Grid 12) := box27031_7_gram177_leftRows.map Grid.ofRows
private theorem box27031_7_gram177_left_eq : splitChild? row27031Orientation.signs box27031_7_gram177_run0 0 0 4 7 (-160344178163677) false = box27031_7_gram177_left := by decide +kernel

private def box27031_7_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram177_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram177_right : Option (Grid 12) := box27031_7_gram177_rightRows.map Grid.ofRows
private theorem box27031_7_gram177_right_eq : splitChild? row27031Orientation.signs box27031_7_gram177_run0 0 0 4 7 (-160344178163677) true = box27031_7_gram177_right := by decide +kernel

private def box27031_7_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram177_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_7_gram178_run0 : Option (Grid 12) := box27031_7_gram178_run0Rows.map Grid.ofRows
private theorem box27031_7_gram178_run0_eq : (box27031_7_gram177_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_7_gram178_run0 := by decide +kernel

private theorem box27031_7_gram178_run : box27031_7_gram177_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_7_gram178_run0 :=
  box27031_7_gram178_run0_eq

private def box27031_7_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram178_run0 0 0 0 10 (-41542685948571) false).map Grid.toRows)
private def box27031_7_gram178_left : Option (Grid 12) := box27031_7_gram178_leftRows.map Grid.ofRows
private theorem box27031_7_gram178_left_eq : splitChild? row27031Orientation.signs box27031_7_gram178_run0 0 0 0 10 (-41542685948571) false = box27031_7_gram178_left := by decide +kernel

private def box27031_7_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram178_run0 0 0 0 10 (-41542685948571) true).map Grid.toRows)
private def box27031_7_gram178_right : Option (Grid 12) := box27031_7_gram178_rightRows.map Grid.ofRows
private theorem box27031_7_gram178_right_eq : splitChild? row27031Orientation.signs box27031_7_gram178_run0 0 0 0 10 (-41542685948571) true = box27031_7_gram178_right := by decide +kernel

private def box27031_7_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram178_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_7_gram179_run0 : Option (Grid 12) := box27031_7_gram179_run0Rows.map Grid.ofRows
private theorem box27031_7_gram179_run0_eq : (box27031_7_gram178_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_7_gram179_run0 := by decide +kernel

private theorem box27031_7_gram179_run : box27031_7_gram178_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_7_gram179_run0 :=
  box27031_7_gram179_run0_eq

private def box27031_7_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram179_run0 0 0 0 7 (90745389818228) false).map Grid.toRows)
private def box27031_7_gram179_left : Option (Grid 12) := box27031_7_gram179_leftRows.map Grid.ofRows
private theorem box27031_7_gram179_left_eq : splitChild? row27031Orientation.signs box27031_7_gram179_run0 0 0 0 7 (90745389818228) false = box27031_7_gram179_left := by decide +kernel

private def box27031_7_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram179_run0 0 0 0 7 (90745389818228) true).map Grid.toRows)
private def box27031_7_gram179_right : Option (Grid 12) := box27031_7_gram179_rightRows.map Grid.ofRows
private theorem box27031_7_gram179_right_eq : splitChild? row27031Orientation.signs box27031_7_gram179_run0 0 0 0 7 (90745389818228) true = box27031_7_gram179_right := by decide +kernel

private def box27031_7_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram179_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470))).map Grid.toRows)
private def box27031_7_gram180_run0 : Option (Grid 12) := box27031_7_gram180_run0Rows.map Grid.ofRows
private theorem box27031_7_gram180_run0_eq : (box27031_7_gram179_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470)) = box27031_7_gram180_run0 := by decide +kernel

private theorem box27031_7_gram180_run : box27031_7_gram179_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470) = box27031_7_gram180_run0 :=
  box27031_7_gram180_run0_eq

def box27031_7_gram180 : Tree 12 := .close 4 0xa497a94090a7a470
private theorem box27031_7_gram180_checked : box27031_7_gram180.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram179_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram180_run (by decide +kernel)

private def box27031_7_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram179_right.bind (run row27031Orientation.signs 3 0x90a7a470a270))).map Grid.toRows)
private def box27031_7_gram181_run0 : Option (Grid 12) := box27031_7_gram181_run0Rows.map Grid.ofRows
private theorem box27031_7_gram181_run0_eq : (box27031_7_gram179_right.bind (run row27031Orientation.signs 3 0x90a7a470a270)) = box27031_7_gram181_run0 := by decide +kernel

private theorem box27031_7_gram181_run : box27031_7_gram179_right.bind (run row27031Orientation.signs 3 0x90a7a470a270) = box27031_7_gram181_run0 :=
  box27031_7_gram181_run0_eq

private def box27031_7_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram181_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram181_left : Option (Grid 12) := box27031_7_gram181_leftRows.map Grid.ofRows
private theorem box27031_7_gram181_left_eq : splitChild? row27031Orientation.signs box27031_7_gram181_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram181_left := by decide +kernel

private def box27031_7_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram181_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram181_right : Option (Grid 12) := box27031_7_gram181_rightRows.map Grid.ofRows
private theorem box27031_7_gram181_right_eq : splitChild? row27031Orientation.signs box27031_7_gram181_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram181_right := by decide +kernel

private def box27031_7_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram181_left.bind (run row27031Orientation.signs 9 0x209792a490a4a974907242a092a7a497a974))).map Grid.toRows)
private def box27031_7_gram182_run0 : Option (Grid 12) := box27031_7_gram182_run0Rows.map Grid.ofRows
private theorem box27031_7_gram182_run0_eq : (box27031_7_gram181_left.bind (run row27031Orientation.signs 9 0x209792a490a4a974907242a092a7a497a974)) = box27031_7_gram182_run0 := by decide +kernel

private theorem box27031_7_gram182_run : box27031_7_gram181_left.bind (run row27031Orientation.signs 9 0x209792a490a4a974907242a092a7a497a974) = box27031_7_gram182_run0 :=
  box27031_7_gram182_run0_eq

def box27031_7_gram182 : Tree 12 := .close 9 0x209792a490a4a974907242a092a7a497a974
private theorem box27031_7_gram182_checked : box27031_7_gram182.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram181_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram182_run (by decide +kernel)

private def box27031_7_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram181_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_7_gram183_run0 : Option (Grid 12) := box27031_7_gram183_run0Rows.map Grid.ofRows
private theorem box27031_7_gram183_run0_eq : (box27031_7_gram181_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_7_gram183_run0 := by decide +kernel

private theorem box27031_7_gram183_run : box27031_7_gram181_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_7_gram183_run0 :=
  box27031_7_gram183_run0_eq

def box27031_7_gram183 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_7_gram183_checked : box27031_7_gram183.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram181_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram183_run (by decide +kernel)

def box27031_7_gram181 : Tree 12 := .split 3 0x90a7a470a270 4 7 (-183543774278827) box27031_7_gram182 box27031_7_gram183
private theorem box27031_7_gram181_checked : box27031_7_gram181.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram179_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram181_run box27031_7_gram181_left_eq box27031_7_gram181_right_eq box27031_7_gram182_checked box27031_7_gram183_checked

def box27031_7_gram179 : Tree 12 := .split 1 0xa430 0 7 (90745389818228) box27031_7_gram180 box27031_7_gram181
private theorem box27031_7_gram179_checked : box27031_7_gram179.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram178_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram179_run box27031_7_gram179_left_eq box27031_7_gram179_right_eq box27031_7_gram180_checked box27031_7_gram181_checked

private theorem box27031_7_gram184_run : box27031_7_gram178_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram178_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram178_right

private def box27031_7_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram178_right 0 0 0 7 (90745389818228) false).map Grid.toRows)
private def box27031_7_gram184_left : Option (Grid 12) := box27031_7_gram184_leftRows.map Grid.ofRows
private theorem box27031_7_gram184_left_eq : splitChild? row27031Orientation.signs box27031_7_gram178_right 0 0 0 7 (90745389818228) false = box27031_7_gram184_left := by decide +kernel

private def box27031_7_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram178_right 0 0 0 7 (90745389818228) true).map Grid.toRows)
private def box27031_7_gram184_right : Option (Grid 12) := box27031_7_gram184_rightRows.map Grid.ofRows
private theorem box27031_7_gram184_right_eq : splitChild? row27031Orientation.signs box27031_7_gram178_right 0 0 0 7 (90745389818228) true = box27031_7_gram184_right := by decide +kernel

private def box27031_7_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram184_left.bind (run row27031Orientation.signs 7 0x9174713073a0a34090a7a4707340))).map Grid.toRows)
private def box27031_7_gram185_run0 : Option (Grid 12) := box27031_7_gram185_run0Rows.map Grid.ofRows
private theorem box27031_7_gram185_run0_eq : (box27031_7_gram184_left.bind (run row27031Orientation.signs 7 0x9174713073a0a34090a7a4707340)) = box27031_7_gram185_run0 := by decide +kernel

private theorem box27031_7_gram185_run : box27031_7_gram184_left.bind (run row27031Orientation.signs 7 0x9174713073a0a34090a7a4707340) = box27031_7_gram185_run0 :=
  box27031_7_gram185_run0_eq

private def box27031_7_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram185_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram185_left : Option (Grid 12) := box27031_7_gram185_leftRows.map Grid.ofRows
private theorem box27031_7_gram185_left_eq : splitChild? row27031Orientation.signs box27031_7_gram185_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram185_left := by decide +kernel

private def box27031_7_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram185_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram185_right : Option (Grid 12) := box27031_7_gram185_rightRows.map Grid.ofRows
private theorem box27031_7_gram185_right_eq : splitChild? row27031Orientation.signs box27031_7_gram185_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram185_right := by decide +kernel

private def box27031_7_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram185_left.bind (run row27031Orientation.signs 5 0x974090a4a97490717140))).map Grid.toRows)
private def box27031_7_gram186_run0 : Option (Grid 12) := box27031_7_gram186_run0Rows.map Grid.ofRows
private theorem box27031_7_gram186_run0_eq : (box27031_7_gram185_left.bind (run row27031Orientation.signs 5 0x974090a4a97490717140)) = box27031_7_gram186_run0 := by decide +kernel

private theorem box27031_7_gram186_run : box27031_7_gram185_left.bind (run row27031Orientation.signs 5 0x974090a4a97490717140) = box27031_7_gram186_run0 :=
  box27031_7_gram186_run0_eq

def box27031_7_gram186 : Tree 12 := .close 5 0x974090a4a97490717140
private theorem box27031_7_gram186_checked : box27031_7_gram186.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram185_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram186_run (by decide +kernel)

private def box27031_7_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram185_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_7_gram187_run0 : Option (Grid 12) := box27031_7_gram187_run0Rows.map Grid.ofRows
private theorem box27031_7_gram187_run0_eq : (box27031_7_gram185_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_7_gram187_run0 := by decide +kernel

private theorem box27031_7_gram187_run : box27031_7_gram185_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_7_gram187_run0 :=
  box27031_7_gram187_run0_eq

def box27031_7_gram187 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_7_gram187_checked : box27031_7_gram187.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram185_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram187_run (by decide +kernel)

def box27031_7_gram185 : Tree 12 := .split 7 0x9174713073a0a34090a7a4707340 4 7 (-183543774278827) box27031_7_gram186 box27031_7_gram187
private theorem box27031_7_gram185_checked : box27031_7_gram185.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram184_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram185_run box27031_7_gram185_left_eq box27031_7_gram185_right_eq box27031_7_gram186_checked box27031_7_gram187_checked

private def box27031_7_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram184_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_7_gram188_run0 : Option (Grid 12) := box27031_7_gram188_run0Rows.map Grid.ofRows
private theorem box27031_7_gram188_run0_eq : (box27031_7_gram184_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_7_gram188_run0 := by decide +kernel

private theorem box27031_7_gram188_run : box27031_7_gram184_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_7_gram188_run0 :=
  box27031_7_gram188_run0_eq

private def box27031_7_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram188_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram188_left : Option (Grid 12) := box27031_7_gram188_leftRows.map Grid.ofRows
private theorem box27031_7_gram188_left_eq : splitChild? row27031Orientation.signs box27031_7_gram188_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram188_left := by decide +kernel

private def box27031_7_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram188_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram188_right : Option (Grid 12) := box27031_7_gram188_rightRows.map Grid.ofRows
private theorem box27031_7_gram188_right_eq : splitChild? row27031Orientation.signs box27031_7_gram188_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram188_right := by decide +kernel

private def box27031_7_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram188_left.bind (run row27031Orientation.signs 8 0x974090a4a974907292a7a497a974a470))).map Grid.toRows)
private def box27031_7_gram189_run0 : Option (Grid 12) := box27031_7_gram189_run0Rows.map Grid.ofRows
private theorem box27031_7_gram189_run0_eq : (box27031_7_gram188_left.bind (run row27031Orientation.signs 8 0x974090a4a974907292a7a497a974a470)) = box27031_7_gram189_run0 := by decide +kernel

private theorem box27031_7_gram189_run : box27031_7_gram188_left.bind (run row27031Orientation.signs 8 0x974090a4a974907292a7a497a974a470) = box27031_7_gram189_run0 :=
  box27031_7_gram189_run0_eq

def box27031_7_gram189 : Tree 12 := .close 8 0x974090a4a974907292a7a497a974a470
private theorem box27031_7_gram189_checked : box27031_7_gram189.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram188_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram189_run (by decide +kernel)

private def box27031_7_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram188_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_7_gram190_run0 : Option (Grid 12) := box27031_7_gram190_run0Rows.map Grid.ofRows
private theorem box27031_7_gram190_run0_eq : (box27031_7_gram188_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_7_gram190_run0 := by decide +kernel

private theorem box27031_7_gram190_run : box27031_7_gram188_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_7_gram190_run0 :=
  box27031_7_gram190_run0_eq

def box27031_7_gram190 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_7_gram190_checked : box27031_7_gram190.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram188_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram190_run (by decide +kernel)

def box27031_7_gram188 : Tree 12 := .split 2 0x90a7a270 4 7 (-183543774278827) box27031_7_gram189 box27031_7_gram190
private theorem box27031_7_gram188_checked : box27031_7_gram188.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram184_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram188_run box27031_7_gram188_left_eq box27031_7_gram188_right_eq box27031_7_gram189_checked box27031_7_gram190_checked

def box27031_7_gram184 : Tree 12 := .split 0 0x0 0 7 (90745389818228) box27031_7_gram185 box27031_7_gram188
private theorem box27031_7_gram184_checked : box27031_7_gram184.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram178_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram184_run box27031_7_gram184_left_eq box27031_7_gram184_right_eq box27031_7_gram185_checked box27031_7_gram188_checked

def box27031_7_gram178 : Tree 12 := .split 1 0xa497 0 10 (-41542685948571) box27031_7_gram179 box27031_7_gram184
private theorem box27031_7_gram178_checked : box27031_7_gram178.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram177_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram178_run box27031_7_gram178_left_eq box27031_7_gram178_right_eq box27031_7_gram179_checked box27031_7_gram184_checked

private theorem box27031_7_gram191_run : box27031_7_gram177_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram177_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram177_right

private def box27031_7_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram177_right 0 0 0 10 (-41542685948571) false).map Grid.toRows)
private def box27031_7_gram191_left : Option (Grid 12) := box27031_7_gram191_leftRows.map Grid.ofRows
private theorem box27031_7_gram191_left_eq : splitChild? row27031Orientation.signs box27031_7_gram177_right 0 0 0 10 (-41542685948571) false = box27031_7_gram191_left := by decide +kernel

private def box27031_7_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram177_right 0 0 0 10 (-41542685948571) true).map Grid.toRows)
private def box27031_7_gram191_right : Option (Grid 12) := box27031_7_gram191_rightRows.map Grid.ofRows
private theorem box27031_7_gram191_right_eq : splitChild? row27031Orientation.signs box27031_7_gram177_right 0 0 0 10 (-41542685948571) true = box27031_7_gram191_right := by decide +kernel

private def box27031_7_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram191_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270))).map Grid.toRows)
private def box27031_7_gram192_run0 : Option (Grid 12) := box27031_7_gram192_run0Rows.map Grid.ofRows
private theorem box27031_7_gram192_run0_eq : (box27031_7_gram191_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270)) = box27031_7_gram192_run0 := by decide +kernel

private theorem box27031_7_gram192_run : box27031_7_gram191_left.bind (run row27031Orientation.signs 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270) = box27031_7_gram192_run0 :=
  box27031_7_gram192_run0_eq

def box27031_7_gram192 : Tree 12 := .close 13 0x429792a1a97191747140713073a021a0a340a14042a0a470a270
private theorem box27031_7_gram192_checked : box27031_7_gram192.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram191_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram192_run (by decide +kernel)

private def box27031_7_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram191_right.bind (run row27031Orientation.signs 14 0x7420429792a1a97191747140713073a021a0a340a14042a0a470a270))).map Grid.toRows)
private def box27031_7_gram193_run0 : Option (Grid 12) := box27031_7_gram193_run0Rows.map Grid.ofRows
private theorem box27031_7_gram193_run0_eq : (box27031_7_gram191_right.bind (run row27031Orientation.signs 14 0x7420429792a1a97191747140713073a021a0a340a14042a0a470a270)) = box27031_7_gram193_run0 := by decide +kernel

private theorem box27031_7_gram193_run : box27031_7_gram191_right.bind (run row27031Orientation.signs 14 0x7420429792a1a97191747140713073a021a0a340a14042a0a470a270) = box27031_7_gram193_run0 :=
  box27031_7_gram193_run0_eq

def box27031_7_gram193 : Tree 12 := .close 14 0x7420429792a1a97191747140713073a021a0a340a14042a0a470a270
private theorem box27031_7_gram193_checked : box27031_7_gram193.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram191_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram193_run (by decide +kernel)

def box27031_7_gram191 : Tree 12 := .split 0 0x0 0 10 (-41542685948571) box27031_7_gram192 box27031_7_gram193
private theorem box27031_7_gram191_checked : box27031_7_gram191.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram177_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram191_run box27031_7_gram191_left_eq box27031_7_gram191_right_eq box27031_7_gram192_checked box27031_7_gram193_checked

def box27031_7_gram177 : Tree 12 := .split 1 0x7340 4 7 (-160344178163677) box27031_7_gram178 box27031_7_gram191
private theorem box27031_7_gram177_checked : box27031_7_gram177.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram173_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram177_run box27031_7_gram177_left_eq box27031_7_gram177_right_eq box27031_7_gram178_checked box27031_7_gram191_checked

def box27031_7_gram173 : Tree 12 := .split 1 0xa430 0 7 (67545793703079) box27031_7_gram174 box27031_7_gram177
private theorem box27031_7_gram173_checked : box27031_7_gram173.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram123_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram173_run box27031_7_gram173_left_eq box27031_7_gram173_right_eq box27031_7_gram174_checked box27031_7_gram177_checked

def box27031_7_gram123 : Tree 12 := .split 1 0xa497 0 10 (-65142783726486) box27031_7_gram124 box27031_7_gram173
private theorem box27031_7_gram123_checked : box27031_7_gram123.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram122_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram123_run box27031_7_gram123_left_eq box27031_7_gram123_right_eq box27031_7_gram124_checked box27031_7_gram173_checked

private theorem box27031_7_gram194_run : box27031_7_gram122_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram122_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram122_right

private def box27031_7_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram122_right 0 0 0 10 (-65142783726486) false).map Grid.toRows)
private def box27031_7_gram194_left : Option (Grid 12) := box27031_7_gram194_leftRows.map Grid.ofRows
private theorem box27031_7_gram194_left_eq : splitChild? row27031Orientation.signs box27031_7_gram122_right 0 0 0 10 (-65142783726486) false = box27031_7_gram194_left := by decide +kernel

private def box27031_7_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram122_right 0 0 0 10 (-65142783726486) true).map Grid.toRows)
private def box27031_7_gram194_right : Option (Grid 12) := box27031_7_gram194_rightRows.map Grid.ofRows
private theorem box27031_7_gram194_right_eq : splitChild? row27031Orientation.signs box27031_7_gram122_right 0 0 0 10 (-65142783726486) true = box27031_7_gram194_right := by decide +kernel

private def box27031_7_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram194_left.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_7_gram195_run0 : Option (Grid 12) := box27031_7_gram195_run0Rows.map Grid.ofRows
private theorem box27031_7_gram195_run0_eq : (box27031_7_gram194_left.bind (run row27031Orientation.signs 1 0xa410)) = box27031_7_gram195_run0 := by decide +kernel

private theorem box27031_7_gram195_run : box27031_7_gram194_left.bind (run row27031Orientation.signs 1 0xa410) = box27031_7_gram195_run0 :=
  box27031_7_gram195_run0_eq

private def box27031_7_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram195_run0 0 0 0 7 (67545793703079) false).map Grid.toRows)
private def box27031_7_gram195_left : Option (Grid 12) := box27031_7_gram195_leftRows.map Grid.ofRows
private theorem box27031_7_gram195_left_eq : splitChild? row27031Orientation.signs box27031_7_gram195_run0 0 0 0 7 (67545793703079) false = box27031_7_gram195_left := by decide +kernel

private def box27031_7_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram195_run0 0 0 0 7 (67545793703079) true).map Grid.toRows)
private def box27031_7_gram195_right : Option (Grid 12) := box27031_7_gram195_rightRows.map Grid.ofRows
private theorem box27031_7_gram195_right_eq : splitChild? row27031Orientation.signs box27031_7_gram195_run0 0 0 0 7 (67545793703079) true = box27031_7_gram195_right := by decide +kernel

private def box27031_7_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram195_left.bind (run row27031Orientation.signs 13 0xa074a041a470a430a3707340734171407130734173a071407120))).map Grid.toRows)
private def box27031_7_gram196_run0 : Option (Grid 12) := box27031_7_gram196_run0Rows.map Grid.ofRows
private theorem box27031_7_gram196_run0_eq : (box27031_7_gram195_left.bind (run row27031Orientation.signs 13 0xa074a041a470a430a3707340734171407130734173a071407120)) = box27031_7_gram196_run0 := by decide +kernel

private theorem box27031_7_gram196_run : box27031_7_gram195_left.bind (run row27031Orientation.signs 13 0xa074a041a470a430a3707340734171407130734173a071407120) = box27031_7_gram196_run0 :=
  box27031_7_gram196_run0_eq

def box27031_7_gram196 : Tree 12 := .close 13 0xa074a041a470a430a3707340734171407130734173a071407120
private theorem box27031_7_gram196_checked : box27031_7_gram196.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram195_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram196_run (by decide +kernel)

private def box27031_7_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram195_right.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_7_gram197_run0 : Option (Grid 12) := box27031_7_gram197_run0Rows.map Grid.ofRows
private theorem box27031_7_gram197_run0_eq : (box27031_7_gram195_right.bind (run row27031Orientation.signs 1 0x7120)) = box27031_7_gram197_run0 := by decide +kernel

private theorem box27031_7_gram197_run : box27031_7_gram195_right.bind (run row27031Orientation.signs 1 0x7120) = box27031_7_gram197_run0 :=
  box27031_7_gram197_run0_eq

private def box27031_7_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram197_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27031_7_gram197_left : Option (Grid 12) := box27031_7_gram197_leftRows.map Grid.ofRows
private theorem box27031_7_gram197_left_eq : splitChild? row27031Orientation.signs box27031_7_gram197_run0 0 0 4 7 (-67545793703079) false = box27031_7_gram197_left := by decide +kernel

private def box27031_7_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram197_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27031_7_gram197_right : Option (Grid 12) := box27031_7_gram197_rightRows.map Grid.ofRows
private theorem box27031_7_gram197_right_eq : splitChild? row27031Orientation.signs box27031_7_gram197_run0 0 0 4 7 (-67545793703079) true = box27031_7_gram197_right := by decide +kernel

private theorem box27031_7_gram198_run : box27031_7_gram197_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram197_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram197_left

private def box27031_7_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram197_left 0 0 0 10 (-88742881504401) false).map Grid.toRows)
private def box27031_7_gram198_left : Option (Grid 12) := box27031_7_gram198_leftRows.map Grid.ofRows
private theorem box27031_7_gram198_left_eq : splitChild? row27031Orientation.signs box27031_7_gram197_left 0 0 0 10 (-88742881504401) false = box27031_7_gram198_left := by decide +kernel

private def box27031_7_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram197_left 0 0 0 10 (-88742881504401) true).map Grid.toRows)
private def box27031_7_gram198_right : Option (Grid 12) := box27031_7_gram198_rightRows.map Grid.ofRows
private theorem box27031_7_gram198_right_eq : splitChild? row27031Orientation.signs box27031_7_gram197_left 0 0 0 10 (-88742881504401) true = box27031_7_gram198_right := by decide +kernel

private def box27031_7_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram198_left.bind (run row27031Orientation.signs 9 0x70a47084807487a084a074a0a470a430a410))).map Grid.toRows)
private def box27031_7_gram199_run0 : Option (Grid 12) := box27031_7_gram199_run0Rows.map Grid.ofRows
private theorem box27031_7_gram199_run0_eq : (box27031_7_gram198_left.bind (run row27031Orientation.signs 9 0x70a47084807487a084a074a0a470a430a410)) = box27031_7_gram199_run0 := by decide +kernel

private theorem box27031_7_gram199_run : box27031_7_gram198_left.bind (run row27031Orientation.signs 9 0x70a47084807487a084a074a0a470a430a410) = box27031_7_gram199_run0 :=
  box27031_7_gram199_run0_eq

def box27031_7_gram199 : Tree 12 := .close 9 0x70a47084807487a084a074a0a470a430a410
private theorem box27031_7_gram199_checked : box27031_7_gram199.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram198_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram199_run (by decide +kernel)

private def box27031_7_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram198_right.bind (run row27031Orientation.signs 3 0x73a0a130a410))).map Grid.toRows)
private def box27031_7_gram200_run0 : Option (Grid 12) := box27031_7_gram200_run0Rows.map Grid.ofRows
private theorem box27031_7_gram200_run0_eq : (box27031_7_gram198_right.bind (run row27031Orientation.signs 3 0x73a0a130a410)) = box27031_7_gram200_run0 := by decide +kernel

private theorem box27031_7_gram200_run : box27031_7_gram198_right.bind (run row27031Orientation.signs 3 0x73a0a130a410) = box27031_7_gram200_run0 :=
  box27031_7_gram200_run0_eq

private def box27031_7_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram200_run0 0 0 0 7 (90745389818228) false).map Grid.toRows)
private def box27031_7_gram200_left : Option (Grid 12) := box27031_7_gram200_leftRows.map Grid.ofRows
private theorem box27031_7_gram200_left_eq : splitChild? row27031Orientation.signs box27031_7_gram200_run0 0 0 0 7 (90745389818228) false = box27031_7_gram200_left := by decide +kernel

private def box27031_7_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram200_run0 0 0 0 7 (90745389818228) true).map Grid.toRows)
private def box27031_7_gram200_right : Option (Grid 12) := box27031_7_gram200_rightRows.map Grid.ofRows
private theorem box27031_7_gram200_right_eq : splitChild? row27031Orientation.signs box27031_7_gram200_run0 0 0 0 7 (90745389818228) true = box27031_7_gram200_right := by decide +kernel

private def box27031_7_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram200_left.bind (run row27031Orientation.signs 7 0xa074a47171407130734171407120))).map Grid.toRows)
private def box27031_7_gram201_run0 : Option (Grid 12) := box27031_7_gram201_run0Rows.map Grid.ofRows
private theorem box27031_7_gram201_run0_eq : (box27031_7_gram200_left.bind (run row27031Orientation.signs 7 0xa074a47171407130734171407120)) = box27031_7_gram201_run0 := by decide +kernel

private theorem box27031_7_gram201_run : box27031_7_gram200_left.bind (run row27031Orientation.signs 7 0xa074a47171407130734171407120) = box27031_7_gram201_run0 :=
  box27031_7_gram201_run0_eq

def box27031_7_gram201 : Tree 12 := .close 7 0xa074a47171407130734171407120
private theorem box27031_7_gram201_checked : box27031_7_gram201.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram200_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram201_run (by decide +kernel)

private def box27031_7_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram200_right.bind (run row27031Orientation.signs 12 0x80a4a041804184a0a4708073a471734187a0714071307320))).map Grid.toRows)
private def box27031_7_gram202_run0 : Option (Grid 12) := box27031_7_gram202_run0Rows.map Grid.ofRows
private theorem box27031_7_gram202_run0_eq : (box27031_7_gram200_right.bind (run row27031Orientation.signs 12 0x80a4a041804184a0a4708073a471734187a0714071307320)) = box27031_7_gram202_run0 := by decide +kernel

private theorem box27031_7_gram202_run : box27031_7_gram200_right.bind (run row27031Orientation.signs 12 0x80a4a041804184a0a4708073a471734187a0714071307320) = box27031_7_gram202_run0 :=
  box27031_7_gram202_run0_eq

def box27031_7_gram202 : Tree 12 := .close 12 0x80a4a041804184a0a4708073a471734187a0714071307320
private theorem box27031_7_gram202_checked : box27031_7_gram202.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram200_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram202_run (by decide +kernel)

def box27031_7_gram200 : Tree 12 := .split 3 0x73a0a130a410 0 7 (90745389818228) box27031_7_gram201 box27031_7_gram202
private theorem box27031_7_gram200_checked : box27031_7_gram200.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram198_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram200_run box27031_7_gram200_left_eq box27031_7_gram200_right_eq box27031_7_gram201_checked box27031_7_gram202_checked

def box27031_7_gram198 : Tree 12 := .split 0 0x0 0 10 (-88742881504401) box27031_7_gram199 box27031_7_gram200
private theorem box27031_7_gram198_checked : box27031_7_gram198.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram197_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram198_run box27031_7_gram198_left_eq box27031_7_gram198_right_eq box27031_7_gram199_checked box27031_7_gram200_checked

private def box27031_7_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram197_right.bind (run row27031Orientation.signs 6 0xa370a34073407341a4707140))).map Grid.toRows)
private def box27031_7_gram203_run0 : Option (Grid 12) := box27031_7_gram203_run0Rows.map Grid.ofRows
private theorem box27031_7_gram203_run0_eq : (box27031_7_gram197_right.bind (run row27031Orientation.signs 6 0xa370a34073407341a4707140)) = box27031_7_gram203_run0 := by decide +kernel

private theorem box27031_7_gram203_run : box27031_7_gram197_right.bind (run row27031Orientation.signs 6 0xa370a34073407341a4707140) = box27031_7_gram203_run0 :=
  box27031_7_gram203_run0_eq

def box27031_7_gram203 : Tree 12 := .close 6 0xa370a34073407341a4707140
private theorem box27031_7_gram203_checked : box27031_7_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram197_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram203_run (by decide +kernel)

def box27031_7_gram197 : Tree 12 := .split 1 0x7120 4 7 (-67545793703079) box27031_7_gram198 box27031_7_gram203
private theorem box27031_7_gram197_checked : box27031_7_gram197.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram195_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram197_run box27031_7_gram197_left_eq box27031_7_gram197_right_eq box27031_7_gram198_checked box27031_7_gram203_checked

def box27031_7_gram195 : Tree 12 := .split 1 0xa410 0 7 (67545793703079) box27031_7_gram196 box27031_7_gram197
private theorem box27031_7_gram195_checked : box27031_7_gram195.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram194_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram195_run box27031_7_gram195_left_eq box27031_7_gram195_right_eq box27031_7_gram196_checked box27031_7_gram197_checked

private def box27031_7_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram194_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_7_gram204_run0 : Option (Grid 12) := box27031_7_gram204_run0Rows.map Grid.ofRows
private theorem box27031_7_gram204_run0_eq : (box27031_7_gram194_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_7_gram204_run0 := by decide +kernel

private theorem box27031_7_gram204_run : box27031_7_gram194_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_7_gram204_run0 :=
  box27031_7_gram204_run0_eq

private def box27031_7_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram204_run0 0 0 0 7 (67545793703079) false).map Grid.toRows)
private def box27031_7_gram204_left : Option (Grid 12) := box27031_7_gram204_leftRows.map Grid.ofRows
private theorem box27031_7_gram204_left_eq : splitChild? row27031Orientation.signs box27031_7_gram204_run0 0 0 0 7 (67545793703079) false = box27031_7_gram204_left := by decide +kernel

private def box27031_7_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram204_run0 0 0 0 7 (67545793703079) true).map Grid.toRows)
private def box27031_7_gram204_right : Option (Grid 12) := box27031_7_gram204_rightRows.map Grid.ofRows
private theorem box27031_7_gram204_right_eq : splitChild? row27031Orientation.signs box27031_7_gram204_run0 0 0 0 7 (67545793703079) true = box27031_7_gram204_right := by decide +kernel

private def box27031_7_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram204_left.bind (run row27031Orientation.signs 15 0x40a8804184a0a470a43080a3a37073407341714071307341734071407120))).map Grid.toRows)
private def box27031_7_gram205_run0 : Option (Grid 12) := box27031_7_gram205_run0Rows.map Grid.ofRows
private theorem box27031_7_gram205_run0_eq : (box27031_7_gram204_left.bind (run row27031Orientation.signs 15 0x40a8804184a0a470a43080a3a37073407341714071307341734071407120)) = box27031_7_gram205_run0 := by decide +kernel

private theorem box27031_7_gram205_run : box27031_7_gram204_left.bind (run row27031Orientation.signs 15 0x40a8804184a0a470a43080a3a37073407341714071307341734071407120) = box27031_7_gram205_run0 :=
  box27031_7_gram205_run0_eq

def box27031_7_gram205 : Tree 12 := .close 15 0x40a8804184a0a470a43080a3a37073407341714071307341734071407120
private theorem box27031_7_gram205_checked : box27031_7_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram204_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram205_run (by decide +kernel)

private def box27031_7_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram204_right.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_7_gram206_run0 : Option (Grid 12) := box27031_7_gram206_run0Rows.map Grid.ofRows
private theorem box27031_7_gram206_run0_eq : (box27031_7_gram204_right.bind (run row27031Orientation.signs 1 0x7120)) = box27031_7_gram206_run0 := by decide +kernel

private theorem box27031_7_gram206_run : box27031_7_gram204_right.bind (run row27031Orientation.signs 1 0x7120) = box27031_7_gram206_run0 :=
  box27031_7_gram206_run0_eq

private def box27031_7_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram206_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27031_7_gram206_left : Option (Grid 12) := box27031_7_gram206_leftRows.map Grid.ofRows
private theorem box27031_7_gram206_left_eq : splitChild? row27031Orientation.signs box27031_7_gram206_run0 0 0 4 7 (-67545793703079) false = box27031_7_gram206_left := by decide +kernel

private def box27031_7_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram206_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27031_7_gram206_right : Option (Grid 12) := box27031_7_gram206_rightRows.map Grid.ofRows
private theorem box27031_7_gram206_right_eq : splitChild? row27031Orientation.signs box27031_7_gram206_run0 0 0 4 7 (-67545793703079) true = box27031_7_gram206_right := by decide +kernel

private def box27031_7_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram206_left.bind (run row27031Orientation.signs 3 0xa49791747140))).map Grid.toRows)
private def box27031_7_gram207_run0 : Option (Grid 12) := box27031_7_gram207_run0Rows.map Grid.ofRows
private theorem box27031_7_gram207_run0_eq : (box27031_7_gram206_left.bind (run row27031Orientation.signs 3 0xa49791747140)) = box27031_7_gram207_run0 := by decide +kernel

private theorem box27031_7_gram207_run : box27031_7_gram206_left.bind (run row27031Orientation.signs 3 0xa49791747140) = box27031_7_gram207_run0 :=
  box27031_7_gram207_run0_eq

private def box27031_7_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram207_run0 0 0 0 10 (-41542685948571) false).map Grid.toRows)
private def box27031_7_gram207_left : Option (Grid 12) := box27031_7_gram207_leftRows.map Grid.ofRows
private theorem box27031_7_gram207_left_eq : splitChild? row27031Orientation.signs box27031_7_gram207_run0 0 0 0 10 (-41542685948571) false = box27031_7_gram207_left := by decide +kernel

private def box27031_7_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram207_run0 0 0 0 10 (-41542685948571) true).map Grid.toRows)
private def box27031_7_gram207_right : Option (Grid 12) := box27031_7_gram207_rightRows.map Grid.ofRows
private theorem box27031_7_gram207_right_eq : splitChild? row27031Orientation.signs box27031_7_gram207_run0 0 0 0 10 (-41542685948571) true = box27031_7_gram207_right := by decide +kernel

private def box27031_7_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram207_left.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430))).map Grid.toRows)
private def box27031_7_gram208_run0 : Option (Grid 12) := box27031_7_gram208_run0Rows.map Grid.ofRows
private theorem box27031_7_gram208_run0_eq : (box27031_7_gram207_left.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430)) = box27031_7_gram208_run0 := by decide +kernel

private theorem box27031_7_gram208_run : box27031_7_gram207_left.bind (run row27031Orientation.signs 10 0x7420429792a121a0a140a97442a0a470a270a430) = box27031_7_gram208_run0 :=
  box27031_7_gram208_run0_eq

def box27031_7_gram208 : Tree 12 := .close 10 0x7420429792a121a0a140a97442a0a470a270a430
private theorem box27031_7_gram208_checked : box27031_7_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram207_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram208_run (by decide +kernel)

private def box27031_7_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram207_right.bind (run row27031Orientation.signs 16 0xa084804384a0a4707420429780a392a121a0a340a140a97442a0a470a270a430))).map Grid.toRows)
private def box27031_7_gram209_run0 : Option (Grid 12) := box27031_7_gram209_run0Rows.map Grid.ofRows
private theorem box27031_7_gram209_run0_eq : (box27031_7_gram207_right.bind (run row27031Orientation.signs 16 0xa084804384a0a4707420429780a392a121a0a340a140a97442a0a470a270a430)) = box27031_7_gram209_run0 := by decide +kernel

private theorem box27031_7_gram209_run : box27031_7_gram207_right.bind (run row27031Orientation.signs 16 0xa084804384a0a4707420429780a392a121a0a340a140a97442a0a470a270a430) = box27031_7_gram209_run0 :=
  box27031_7_gram209_run0_eq

def box27031_7_gram209 : Tree 12 := .close 16 0xa084804384a0a4707420429780a392a121a0a340a140a97442a0a470a270a430
private theorem box27031_7_gram209_checked : box27031_7_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram207_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram209_run (by decide +kernel)

def box27031_7_gram207 : Tree 12 := .split 3 0xa49791747140 0 10 (-41542685948571) box27031_7_gram208 box27031_7_gram209
private theorem box27031_7_gram207_checked : box27031_7_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram206_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram207_run box27031_7_gram207_left_eq box27031_7_gram207_right_eq box27031_7_gram208_checked box27031_7_gram209_checked

private def box27031_7_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram206_right.bind (run row27031Orientation.signs 10 0xa084804384a0a470a43080a3a370734073417140))).map Grid.toRows)
private def box27031_7_gram210_run0 : Option (Grid 12) := box27031_7_gram210_run0Rows.map Grid.ofRows
private theorem box27031_7_gram210_run0_eq : (box27031_7_gram206_right.bind (run row27031Orientation.signs 10 0xa084804384a0a470a43080a3a370734073417140)) = box27031_7_gram210_run0 := by decide +kernel

private theorem box27031_7_gram210_run : box27031_7_gram206_right.bind (run row27031Orientation.signs 10 0xa084804384a0a470a43080a3a370734073417140) = box27031_7_gram210_run0 :=
  box27031_7_gram210_run0_eq

def box27031_7_gram210 : Tree 12 := .close 10 0xa084804384a0a470a43080a3a370734073417140
private theorem box27031_7_gram210_checked : box27031_7_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram206_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram210_run (by decide +kernel)

def box27031_7_gram206 : Tree 12 := .split 1 0x7120 4 7 (-67545793703079) box27031_7_gram207 box27031_7_gram210
private theorem box27031_7_gram206_checked : box27031_7_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram204_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram206_run box27031_7_gram206_left_eq box27031_7_gram206_right_eq box27031_7_gram207_checked box27031_7_gram210_checked

def box27031_7_gram204 : Tree 12 := .split 1 0xa410 0 7 (67545793703079) box27031_7_gram205 box27031_7_gram206
private theorem box27031_7_gram204_checked : box27031_7_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram194_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram204_run box27031_7_gram204_left_eq box27031_7_gram204_right_eq box27031_7_gram205_checked box27031_7_gram206_checked

def box27031_7_gram194 : Tree 12 := .split 0 0x0 0 10 (-65142783726486) box27031_7_gram195 box27031_7_gram204
private theorem box27031_7_gram194_checked : box27031_7_gram194.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram122_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram194_run box27031_7_gram194_left_eq box27031_7_gram194_right_eq box27031_7_gram195_checked box27031_7_gram204_checked

def box27031_7_gram122 : Tree 12 := .split 0 0x0 4 7 (-113944985933378) box27031_7_gram123 box27031_7_gram194
theorem box27031_7_gram122_checked : box27031_7_gram122.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram121_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram122_run box27031_7_gram122_left_eq box27031_7_gram122_right_eq box27031_7_gram123_checked box27031_7_gram194_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
