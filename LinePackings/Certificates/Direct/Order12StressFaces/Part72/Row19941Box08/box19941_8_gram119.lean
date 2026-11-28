module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds

/-! # Gram checks for row 19941 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_8_gram119_run : box19941_8_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram1_right

private def box19941_8_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram1_right 0 0 4 11 (111677642323810) false).map Grid.toRows)
private def box19941_8_gram119_left : Option (Grid 12) := box19941_8_gram119_leftRows.map Grid.ofRows
private theorem box19941_8_gram119_left_eq : splitChild? row19941Orientation.signs box19941_8_gram1_right 0 0 4 11 (111677642323810) false = box19941_8_gram119_left := by decide +kernel

private def box19941_8_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram1_right 0 0 4 11 (111677642323810) true).map Grid.toRows)
private def box19941_8_gram119_right : Option (Grid 12) := box19941_8_gram119_rightRows.map Grid.ofRows
private theorem box19941_8_gram119_right_eq : splitChild? row19941Orientation.signs box19941_8_gram1_right 0 0 4 11 (111677642323810) true = box19941_8_gram119_right := by decide +kernel

private theorem box19941_8_gram120_run : box19941_8_gram119_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram119_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram119_left

private def box19941_8_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram119_left 0 0 3 11 (-64791291125861) false).map Grid.toRows)
private def box19941_8_gram120_left : Option (Grid 12) := box19941_8_gram120_leftRows.map Grid.ofRows
private theorem box19941_8_gram120_left_eq : splitChild? row19941Orientation.signs box19941_8_gram119_left 0 0 3 11 (-64791291125861) false = box19941_8_gram120_left := by decide +kernel

private def box19941_8_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram119_left 0 0 3 11 (-64791291125861) true).map Grid.toRows)
private def box19941_8_gram120_right : Option (Grid 12) := box19941_8_gram120_rightRows.map Grid.ofRows
private theorem box19941_8_gram120_right_eq : splitChild? row19941Orientation.signs box19941_8_gram119_left 0 0 3 11 (-64791291125861) true = box19941_8_gram120_right := by decide +kernel

private theorem box19941_8_gram121_run : box19941_8_gram120_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram120_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram120_left

private def box19941_8_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram120_left 0 0 1 11 (64791291125860) false).map Grid.toRows)
private def box19941_8_gram121_left : Option (Grid 12) := box19941_8_gram121_leftRows.map Grid.ofRows
private theorem box19941_8_gram121_left_eq : splitChild? row19941Orientation.signs box19941_8_gram120_left 0 0 1 11 (64791291125860) false = box19941_8_gram121_left := by decide +kernel

private def box19941_8_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram120_left 0 0 1 11 (64791291125860) true).map Grid.toRows)
private def box19941_8_gram121_right : Option (Grid 12) := box19941_8_gram121_rightRows.map Grid.ofRows
private theorem box19941_8_gram121_right_eq : splitChild? row19941Orientation.signs box19941_8_gram120_left 0 0 1 11 (64791291125860) true = box19941_8_gram121_right := by decide +kernel

private theorem box19941_8_gram122_run : box19941_8_gram121_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram121_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram121_left

private def box19941_8_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram121_left 0 0 4 11 (64791291125860) false).map Grid.toRows)
private def box19941_8_gram122_left : Option (Grid 12) := box19941_8_gram122_leftRows.map Grid.ofRows
private theorem box19941_8_gram122_left_eq : splitChild? row19941Orientation.signs box19941_8_gram121_left 0 0 4 11 (64791291125860) false = box19941_8_gram122_left := by decide +kernel

private def box19941_8_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram121_left 0 0 4 11 (64791291125860) true).map Grid.toRows)
private def box19941_8_gram122_right : Option (Grid 12) := box19941_8_gram122_rightRows.map Grid.ofRows
private theorem box19941_8_gram122_right_eq : splitChild? row19941Orientation.signs box19941_8_gram121_left 0 0 4 11 (64791291125860) true = box19941_8_gram122_right := by decide +kernel

private theorem box19941_8_gram123_run : box19941_8_gram122_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram122_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram122_left

private def box19941_8_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram122_left 0 0 1 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram123_left : Option (Grid 12) := box19941_8_gram123_leftRows.map Grid.ofRows
private theorem box19941_8_gram123_left_eq : splitChild? row19941Orientation.signs box19941_8_gram122_left 0 0 1 11 (41348115526885) false = box19941_8_gram123_left := by decide +kernel

private def box19941_8_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram122_left 0 0 1 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram123_right : Option (Grid 12) := box19941_8_gram123_rightRows.map Grid.ofRows
private theorem box19941_8_gram123_right_eq : splitChild? row19941Orientation.signs box19941_8_gram122_left 0 0 1 11 (41348115526885) true = box19941_8_gram123_right := by decide +kernel

private def box19941_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram123_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_8_gram124_run0 : Option (Grid 12) := box19941_8_gram124_run0Rows.map Grid.ofRows
private theorem box19941_8_gram124_run0_eq : (box19941_8_gram123_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_8_gram124_run0 := by decide +kernel

private theorem box19941_8_gram124_run : box19941_8_gram123_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_8_gram124_run0 :=
  box19941_8_gram124_run0_eq

def box19941_8_gram124 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_8_gram124_checked : box19941_8_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram123_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram124_run (by decide +kernel)

private def box19941_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram123_right.bind (run row19941Orientation.signs 7 0x52b3b25353b1b34143b554b1b231))).map Grid.toRows)
private def box19941_8_gram125_run0 : Option (Grid 12) := box19941_8_gram125_run0Rows.map Grid.ofRows
private theorem box19941_8_gram125_run0_eq : (box19941_8_gram123_right.bind (run row19941Orientation.signs 7 0x52b3b25353b1b34143b554b1b231)) = box19941_8_gram125_run0 := by decide +kernel

private theorem box19941_8_gram125_run : box19941_8_gram123_right.bind (run row19941Orientation.signs 7 0x52b3b25353b1b34143b554b1b231) = box19941_8_gram125_run0 :=
  box19941_8_gram125_run0_eq

def box19941_8_gram125 : Tree 12 := .close 7 0x52b3b25353b1b34143b554b1b231
private theorem box19941_8_gram125_checked : box19941_8_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram123_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram125_run (by decide +kernel)

def box19941_8_gram123 : Tree 12 := .split 0 0x0 1 11 (41348115526885) box19941_8_gram124 box19941_8_gram125
private theorem box19941_8_gram123_checked : box19941_8_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram122_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram123_run box19941_8_gram123_left_eq box19941_8_gram123_right_eq box19941_8_gram124_checked box19941_8_gram125_checked

private theorem box19941_8_gram126_run : box19941_8_gram122_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram122_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram122_right

private def box19941_8_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram122_right 0 0 1 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram126_left : Option (Grid 12) := box19941_8_gram126_leftRows.map Grid.ofRows
private theorem box19941_8_gram126_left_eq : splitChild? row19941Orientation.signs box19941_8_gram122_right 0 0 1 11 (41348115526885) false = box19941_8_gram126_left := by decide +kernel

private def box19941_8_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram122_right 0 0 1 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram126_right : Option (Grid 12) := box19941_8_gram126_rightRows.map Grid.ofRows
private theorem box19941_8_gram126_right_eq : splitChild? row19941Orientation.signs box19941_8_gram122_right 0 0 1 11 (41348115526885) true = box19941_8_gram126_right := by decide +kernel

private def box19941_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram126_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_8_gram127_run0 : Option (Grid 12) := box19941_8_gram127_run0Rows.map Grid.ofRows
private theorem box19941_8_gram127_run0_eq : (box19941_8_gram126_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_8_gram127_run0 := by decide +kernel

private theorem box19941_8_gram127_run : box19941_8_gram126_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_8_gram127_run0 :=
  box19941_8_gram127_run0_eq

def box19941_8_gram127 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_8_gram127_checked : box19941_8_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram126_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram127_run (by decide +kernel)

private def box19941_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram126_right.bind (run row19941Orientation.signs 2 0xb051b231))).map Grid.toRows)
private def box19941_8_gram128_run0 : Option (Grid 12) := box19941_8_gram128_run0Rows.map Grid.ofRows
private theorem box19941_8_gram128_run0_eq : (box19941_8_gram126_right.bind (run row19941Orientation.signs 2 0xb051b231)) = box19941_8_gram128_run0 := by decide +kernel

private theorem box19941_8_gram128_run : box19941_8_gram126_right.bind (run row19941Orientation.signs 2 0xb051b231) = box19941_8_gram128_run0 :=
  box19941_8_gram128_run0_eq

private def box19941_8_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram128_run0 0 0 3 11 (-88234466724836) false).map Grid.toRows)
private def box19941_8_gram128_left : Option (Grid 12) := box19941_8_gram128_leftRows.map Grid.ofRows
private theorem box19941_8_gram128_left_eq : splitChild? row19941Orientation.signs box19941_8_gram128_run0 0 0 3 11 (-88234466724836) false = box19941_8_gram128_left := by decide +kernel

private def box19941_8_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram128_run0 0 0 3 11 (-88234466724836) true).map Grid.toRows)
private def box19941_8_gram128_right : Option (Grid 12) := box19941_8_gram128_rightRows.map Grid.ofRows
private theorem box19941_8_gram128_right_eq : splitChild? row19941Orientation.signs box19941_8_gram128_run0 0 0 3 11 (-88234466724836) true = box19941_8_gram128_right := by decide +kernel

private def box19941_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram128_left.bind (run row19941Orientation.signs 3 0x312032b553b1))).map Grid.toRows)
private def box19941_8_gram129_run0 : Option (Grid 12) := box19941_8_gram129_run0Rows.map Grid.ofRows
private theorem box19941_8_gram129_run0_eq : (box19941_8_gram128_left.bind (run row19941Orientation.signs 3 0x312032b553b1)) = box19941_8_gram129_run0 := by decide +kernel

private theorem box19941_8_gram129_run : box19941_8_gram128_left.bind (run row19941Orientation.signs 3 0x312032b553b1) = box19941_8_gram129_run0 :=
  box19941_8_gram129_run0_eq

def box19941_8_gram129 : Tree 12 := .close 3 0x312032b553b1
private theorem box19941_8_gram129_checked : box19941_8_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram128_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram129_run (by decide +kernel)

private def box19941_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram128_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_8_gram130_run0 : Option (Grid 12) := box19941_8_gram130_run0Rows.map Grid.ofRows
private theorem box19941_8_gram130_run0_eq : (box19941_8_gram128_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_8_gram130_run0 := by decide +kernel

private theorem box19941_8_gram130_run : box19941_8_gram128_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_8_gram130_run0 :=
  box19941_8_gram130_run0_eq

def box19941_8_gram130 : Tree 12 := .close 1 0xb031
private theorem box19941_8_gram130_checked : box19941_8_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram128_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram130_run (by decide +kernel)

def box19941_8_gram128 : Tree 12 := .split 2 0xb051b231 3 11 (-88234466724836) box19941_8_gram129 box19941_8_gram130
private theorem box19941_8_gram128_checked : box19941_8_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram126_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram128_run box19941_8_gram128_left_eq box19941_8_gram128_right_eq box19941_8_gram129_checked box19941_8_gram130_checked

def box19941_8_gram126 : Tree 12 := .split 0 0x0 1 11 (41348115526885) box19941_8_gram127 box19941_8_gram128
private theorem box19941_8_gram126_checked : box19941_8_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram122_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram126_run box19941_8_gram126_left_eq box19941_8_gram126_right_eq box19941_8_gram127_checked box19941_8_gram128_checked

def box19941_8_gram122 : Tree 12 := .split 0 0x0 4 11 (64791291125860) box19941_8_gram123 box19941_8_gram126
private theorem box19941_8_gram122_checked : box19941_8_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram121_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram122_run box19941_8_gram122_left_eq box19941_8_gram122_right_eq box19941_8_gram123_checked box19941_8_gram126_checked

private theorem box19941_8_gram131_run : box19941_8_gram121_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram121_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram121_right

private def box19941_8_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram121_right 0 0 4 11 (64791291125860) false).map Grid.toRows)
private def box19941_8_gram131_left : Option (Grid 12) := box19941_8_gram131_leftRows.map Grid.ofRows
private theorem box19941_8_gram131_left_eq : splitChild? row19941Orientation.signs box19941_8_gram121_right 0 0 4 11 (64791291125860) false = box19941_8_gram131_left := by decide +kernel

private def box19941_8_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram121_right 0 0 4 11 (64791291125860) true).map Grid.toRows)
private def box19941_8_gram131_right : Option (Grid 12) := box19941_8_gram131_rightRows.map Grid.ofRows
private theorem box19941_8_gram131_right_eq : splitChild? row19941Orientation.signs box19941_8_gram121_right 0 0 4 11 (64791291125860) true = box19941_8_gram131_right := by decide +kernel

private theorem box19941_8_gram132_run : box19941_8_gram131_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram131_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram131_left

private def box19941_8_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram131_left 0 0 1 11 (88234466724835) false).map Grid.toRows)
private def box19941_8_gram132_left : Option (Grid 12) := box19941_8_gram132_leftRows.map Grid.ofRows
private theorem box19941_8_gram132_left_eq : splitChild? row19941Orientation.signs box19941_8_gram131_left 0 0 1 11 (88234466724835) false = box19941_8_gram132_left := by decide +kernel

private def box19941_8_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram131_left 0 0 1 11 (88234466724835) true).map Grid.toRows)
private def box19941_8_gram132_right : Option (Grid 12) := box19941_8_gram132_rightRows.map Grid.ofRows
private theorem box19941_8_gram132_right_eq : splitChild? row19941Orientation.signs box19941_8_gram131_left 0 0 1 11 (88234466724835) true = box19941_8_gram132_right := by decide +kernel

private def box19941_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram132_left.bind (run row19941Orientation.signs 3 0x435154b1b051))).map Grid.toRows)
private def box19941_8_gram133_run0 : Option (Grid 12) := box19941_8_gram133_run0Rows.map Grid.ofRows
private theorem box19941_8_gram133_run0_eq : (box19941_8_gram132_left.bind (run row19941Orientation.signs 3 0x435154b1b051)) = box19941_8_gram133_run0 := by decide +kernel

private theorem box19941_8_gram133_run : box19941_8_gram132_left.bind (run row19941Orientation.signs 3 0x435154b1b051) = box19941_8_gram133_run0 :=
  box19941_8_gram133_run0_eq

private def box19941_8_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram133_run0 0 0 4 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram133_left : Option (Grid 12) := box19941_8_gram133_leftRows.map Grid.ofRows
private theorem box19941_8_gram133_left_eq : splitChild? row19941Orientation.signs box19941_8_gram133_run0 0 0 4 11 (41348115526885) false = box19941_8_gram133_left := by decide +kernel

private def box19941_8_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram133_run0 0 0 4 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram133_right : Option (Grid 12) := box19941_8_gram133_rightRows.map Grid.ofRows
private theorem box19941_8_gram133_right_eq : splitChild? row19941Orientation.signs box19941_8_gram133_run0 0 0 4 11 (41348115526885) true = box19941_8_gram133_right := by decide +kernel

private def box19941_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram133_left.bind (run row19941Orientation.signs 11 0xb073b34143ba70b4b3414031743043ba43b554b1b041))).map Grid.toRows)
private def box19941_8_gram134_run0 : Option (Grid 12) := box19941_8_gram134_run0Rows.map Grid.ofRows
private theorem box19941_8_gram134_run0_eq : (box19941_8_gram133_left.bind (run row19941Orientation.signs 11 0xb073b34143ba70b4b3414031743043ba43b554b1b041)) = box19941_8_gram134_run0 := by decide +kernel

private theorem box19941_8_gram134_run : box19941_8_gram133_left.bind (run row19941Orientation.signs 11 0xb073b34143ba70b4b3414031743043ba43b554b1b041) = box19941_8_gram134_run0 :=
  box19941_8_gram134_run0_eq

private def box19941_8_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram134_run0 0 0 1 11 (76512878925347) false).map Grid.toRows)
private def box19941_8_gram134_left : Option (Grid 12) := box19941_8_gram134_leftRows.map Grid.ofRows
private theorem box19941_8_gram134_left_eq : splitChild? row19941Orientation.signs box19941_8_gram134_run0 0 0 1 11 (76512878925347) false = box19941_8_gram134_left := by decide +kernel

private def box19941_8_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram134_run0 0 0 1 11 (76512878925347) true).map Grid.toRows)
private def box19941_8_gram134_right : Option (Grid 12) := box19941_8_gram134_rightRows.map Grid.ofRows
private theorem box19941_8_gram134_right_eq : splitChild? row19941Orientation.signs box19941_8_gram134_run0 0 0 1 11 (76512878925347) true = box19941_8_gram134_right := by decide +kernel

private def box19941_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram134_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_8_gram135_run0 : Option (Grid 12) := box19941_8_gram135_run0Rows.map Grid.ofRows
private theorem box19941_8_gram135_run0_eq : (box19941_8_gram134_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_8_gram135_run0 := by decide +kernel

private theorem box19941_8_gram135_run : box19941_8_gram134_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_8_gram135_run0 :=
  box19941_8_gram135_run0_eq

def box19941_8_gram135 : Tree 12 := .close 1 0xb031
private theorem box19941_8_gram135_checked : box19941_8_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram134_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram135_run (by decide +kernel)

private def box19941_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram134_right.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051))).map Grid.toRows)
private def box19941_8_gram136_run0 : Option (Grid 12) := box19941_8_gram136_run0Rows.map Grid.ofRows
private theorem box19941_8_gram136_run0_eq : (box19941_8_gram134_right.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051)) = box19941_8_gram136_run0 := by decide +kernel

private theorem box19941_8_gram136_run : box19941_8_gram134_right.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051) = box19941_8_gram136_run0 :=
  box19941_8_gram136_run0_eq

def box19941_8_gram136 : Tree 12 := .close 4 0x10b3b04343b1b051
private theorem box19941_8_gram136_checked : box19941_8_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram134_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram136_run (by decide +kernel)

def box19941_8_gram134 : Tree 12 := .split 11 0xb073b34143ba70b4b3414031743043ba43b554b1b041 1 11 (76512878925347) box19941_8_gram135 box19941_8_gram136
private theorem box19941_8_gram134_checked : box19941_8_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram133_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram134_run box19941_8_gram134_left_eq box19941_8_gram134_right_eq box19941_8_gram135_checked box19941_8_gram136_checked

private def box19941_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram133_right.bind (run row19941Orientation.signs 32 0xb064b654b05454b36052653243b1b67164b061b0b73063204310b6a7a6536052653250b140b1b031b7306320a375b073605250b16571705175bab754b073705175ba74a5b75475baa5b3b341a341b731743043b5a5b4a1b454b1b341))).map Grid.toRows)
private def box19941_8_gram137_run0 : Option (Grid 12) := box19941_8_gram137_run0Rows.map Grid.ofRows
private theorem box19941_8_gram137_run0_eq : (box19941_8_gram133_right.bind (run row19941Orientation.signs 32 0xb064b654b05454b36052653243b1b67164b061b0b73063204310b6a7a6536052653250b140b1b031b7306320a375b073605250b16571705175bab754b073705175ba74a5b75475baa5b3b341a341b731743043b5a5b4a1b454b1b341)) = box19941_8_gram137_run0 := by decide +kernel

private def box19941_8_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram137_run0.bind (run row19941Orientation.signs 14 0xb064b654b05454b36052653243b1b67164b061b0b73063204310b6a7))).map Grid.toRows)
private def box19941_8_gram137_run32 : Option (Grid 12) := box19941_8_gram137_run32Rows.map Grid.ofRows
private theorem box19941_8_gram137_run32_eq : (box19941_8_gram137_run0.bind (run row19941Orientation.signs 14 0xb064b654b05454b36052653243b1b67164b061b0b73063204310b6a7)) = box19941_8_gram137_run32 := by decide +kernel

private theorem box19941_8_gram137_run : box19941_8_gram133_right.bind (run row19941Orientation.signs 46 0xb064b654b05454b36052653243b1b67164b061b0b73063204310b6a7a6536052653250b140b1b031b7306320a375b073605250b16571705175bab754b073705175ba74a5b75475baa5b3b341a341b731743043b5a5b4a1b454b1b341) = box19941_8_gram137_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0xb064b654b05454b36052653243b1b67164b061b0b73063204310b6a7a6536052653250b140b1b031b7306320a375b073605250b16571705175bab754b073705175ba74a5b75475baa5b3b341a341b731743043b5a5b4a1b454b1b341 box19941_8_gram137_run0_eq (box19941_8_gram137_run32_eq)

def box19941_8_gram137 : Tree 12 := .close 46 0xb064b654b05454b36052653243b1b67164b061b0b73063204310b6a7a6536052653250b140b1b031b7306320a375b073605250b16571705175bab754b073705175ba74a5b75475baa5b3b341a341b731743043b5a5b4a1b454b1b341
private theorem box19941_8_gram137_checked : box19941_8_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram133_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram137_run (by decide +kernel)

def box19941_8_gram133 : Tree 12 := .split 3 0x435154b1b051 4 11 (41348115526885) box19941_8_gram134 box19941_8_gram137
private theorem box19941_8_gram133_checked : box19941_8_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram132_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram133_run box19941_8_gram133_left_eq box19941_8_gram133_right_eq box19941_8_gram134_checked box19941_8_gram137_checked

private def box19941_8_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram132_right.bind (run row19941Orientation.signs 5 0x43b0a1b4b251b051b041))).map Grid.toRows)
private def box19941_8_gram138_run0 : Option (Grid 12) := box19941_8_gram138_run0Rows.map Grid.ofRows
private theorem box19941_8_gram138_run0_eq : (box19941_8_gram132_right.bind (run row19941Orientation.signs 5 0x43b0a1b4b251b051b041)) = box19941_8_gram138_run0 := by decide +kernel

private theorem box19941_8_gram138_run : box19941_8_gram132_right.bind (run row19941Orientation.signs 5 0x43b0a1b4b251b051b041) = box19941_8_gram138_run0 :=
  box19941_8_gram138_run0_eq

private def box19941_8_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram138_run0 0 0 3 11 (-88234466724836) false).map Grid.toRows)
private def box19941_8_gram138_left : Option (Grid 12) := box19941_8_gram138_leftRows.map Grid.ofRows
private theorem box19941_8_gram138_left_eq : splitChild? row19941Orientation.signs box19941_8_gram138_run0 0 0 3 11 (-88234466724836) false = box19941_8_gram138_left := by decide +kernel

private def box19941_8_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram138_run0 0 0 3 11 (-88234466724836) true).map Grid.toRows)
private def box19941_8_gram138_right : Option (Grid 12) := box19941_8_gram138_rightRows.map Grid.ofRows
private theorem box19941_8_gram138_right_eq : splitChild? row19941Orientation.signs box19941_8_gram138_run0 0 0 3 11 (-88234466724836) true = box19941_8_gram138_right := by decide +kernel

private def box19941_8_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram138_left.bind (run row19941Orientation.signs 3 0x72b3b253b731))).map Grid.toRows)
private def box19941_8_gram139_run0 : Option (Grid 12) := box19941_8_gram139_run0Rows.map Grid.ofRows
private theorem box19941_8_gram139_run0_eq : (box19941_8_gram138_left.bind (run row19941Orientation.signs 3 0x72b3b253b731)) = box19941_8_gram139_run0 := by decide +kernel

private theorem box19941_8_gram139_run : box19941_8_gram138_left.bind (run row19941Orientation.signs 3 0x72b3b253b731) = box19941_8_gram139_run0 :=
  box19941_8_gram139_run0_eq

private def box19941_8_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram139_run0 0 0 4 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram139_left : Option (Grid 12) := box19941_8_gram139_leftRows.map Grid.ofRows
private theorem box19941_8_gram139_left_eq : splitChild? row19941Orientation.signs box19941_8_gram139_run0 0 0 4 11 (41348115526885) false = box19941_8_gram139_left := by decide +kernel

private def box19941_8_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram139_run0 0 0 4 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram139_right : Option (Grid 12) := box19941_8_gram139_rightRows.map Grid.ofRows
private theorem box19941_8_gram139_right_eq : splitChild? row19941Orientation.signs box19941_8_gram139_run0 0 0 4 11 (41348115526885) true = box19941_8_gram139_right := by decide +kernel

private def box19941_8_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram139_left.bind (run row19941Orientation.signs 32 0xa36263b0b6a7a675637560b4b754b6a36052a6326532b6a7a27674a5637550b4b073a653a253725365327051a3416520632075bab754a5b360524351a34150414031743075ba43ba43b5a2b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_8_gram140_run0 : Option (Grid 12) := box19941_8_gram140_run0Rows.map Grid.ofRows
private theorem box19941_8_gram140_run0_eq : (box19941_8_gram139_left.bind (run row19941Orientation.signs 32 0xa36263b0b6a7a675637560b4b754b6a36052a6326532b6a7a27674a5637550b4b073a653a253725365327051a3416520632075bab754a5b360524351a34150414031743075ba43ba43b5a2b5a5b4a1b454b1)) = box19941_8_gram140_run0 := by decide +kernel

private def box19941_8_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram140_run0.bind (run row19941Orientation.signs 9 0xa36263b0b6a7a675637560b4b754b6a36052))).map Grid.toRows)
private def box19941_8_gram140_run32 : Option (Grid 12) := box19941_8_gram140_run32Rows.map Grid.ofRows
private theorem box19941_8_gram140_run32_eq : (box19941_8_gram140_run0.bind (run row19941Orientation.signs 9 0xa36263b0b6a7a675637560b4b754b6a36052)) = box19941_8_gram140_run32 := by decide +kernel

private theorem box19941_8_gram140_run : box19941_8_gram139_left.bind (run row19941Orientation.signs 41 0xa36263b0b6a7a675637560b4b754b6a36052a6326532b6a7a27674a5637550b4b073a653a253725365327051a3416520632075bab754a5b360524351a34150414031743075ba43ba43b5a2b5a5b4a1b454b1) = box19941_8_gram140_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xa36263b0b6a7a675637560b4b754b6a36052a6326532b6a7a27674a5637550b4b073a653a253725365327051a3416520632075bab754a5b360524351a34150414031743075ba43ba43b5a2b5a5b4a1b454b1 box19941_8_gram140_run0_eq (box19941_8_gram140_run32_eq)

def box19941_8_gram140 : Tree 12 := .close 41 0xa36263b0b6a7a675637560b4b754b6a36052a6326532b6a7a27674a5637550b4b073a653a253725365327051a3416520632075bab754a5b360524351a34150414031743075ba43ba43b5a2b5a5b4a1b454b1
private theorem box19941_8_gram140_checked : box19941_8_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram139_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram140_run (by decide +kernel)

private def box19941_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram139_right.bind (run row19941Orientation.signs 32 0xb6a7a632a27675b46052a63250b184b0b730632074baa276b073a6536052653250b1b730632070b4b073605250b1657174ba70b4b073b73074ba70b4b754b0737051a34175ba74a5b754a5b3a2b34351a34175ba74baa2b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_8_gram141_run0 : Option (Grid 12) := box19941_8_gram141_run0Rows.map Grid.ofRows
private theorem box19941_8_gram141_run0_eq : (box19941_8_gram139_right.bind (run row19941Orientation.signs 32 0xb6a7a632a27675b46052a63250b184b0b730632074baa276b073a6536052653250b1b730632070b4b073605250b1657174ba70b4b073b73074ba70b4b754b0737051a34175ba74a5b754a5b3a2b34351a34175ba74baa2b5a5b4a1b454b1)) = box19941_8_gram141_run0 := by decide +kernel

private def box19941_8_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram141_run0.bind (run row19941Orientation.signs 15 0xb6a7a632a27675b46052a63250b184b0b730632074baa276b073a6536052))).map Grid.toRows)
private def box19941_8_gram141_run32 : Option (Grid 12) := box19941_8_gram141_run32Rows.map Grid.ofRows
private theorem box19941_8_gram141_run32_eq : (box19941_8_gram141_run0.bind (run row19941Orientation.signs 15 0xb6a7a632a27675b46052a63250b184b0b730632074baa276b073a6536052)) = box19941_8_gram141_run32 := by decide +kernel

private theorem box19941_8_gram141_run : box19941_8_gram139_right.bind (run row19941Orientation.signs 47 0xb6a7a632a27675b46052a63250b184b0b730632074baa276b073a6536052653250b1b730632070b4b073605250b1657174ba70b4b073b73074ba70b4b754b0737051a34175ba74a5b754a5b3a2b34351a34175ba74baa2b5a5b4a1b454b1) = box19941_8_gram141_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0xb6a7a632a27675b46052a63250b184b0b730632074baa276b073a6536052653250b1b730632070b4b073605250b1657174ba70b4b073b73074ba70b4b754b0737051a34175ba74a5b754a5b3a2b34351a34175ba74baa2b5a5b4a1b454b1 box19941_8_gram141_run0_eq (box19941_8_gram141_run32_eq)

private def box19941_8_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram141_run32 0 0 1 11 (99956054524322) false).map Grid.toRows)
private def box19941_8_gram141_left : Option (Grid 12) := box19941_8_gram141_leftRows.map Grid.ofRows
private theorem box19941_8_gram141_left_eq : splitChild? row19941Orientation.signs box19941_8_gram141_run32 0 0 1 11 (99956054524322) false = box19941_8_gram141_left := by decide +kernel

private def box19941_8_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram141_run32 0 0 1 11 (99956054524322) true).map Grid.toRows)
private def box19941_8_gram141_right : Option (Grid 12) := box19941_8_gram141_rightRows.map Grid.ofRows
private theorem box19941_8_gram141_right_eq : splitChild? row19941Orientation.signs box19941_8_gram141_run32 0 0 1 11 (99956054524322) true = box19941_8_gram141_right := by decide +kernel

private def box19941_8_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram141_left.bind (run row19941Orientation.signs 31 0xa263a653a243a362653242b1435163b0b63021303210b6a721b5a6756375a2b3b2535362a6326532603275b1b73021306320321021b5605254b150b1b051))).map Grid.toRows)
private def box19941_8_gram142_run0 : Option (Grid 12) := box19941_8_gram142_run0Rows.map Grid.ofRows
private theorem box19941_8_gram142_run0_eq : (box19941_8_gram141_left.bind (run row19941Orientation.signs 31 0xa263a653a243a362653242b1435163b0b63021303210b6a721b5a6756375a2b3b2535362a6326532603275b1b73021306320321021b5605254b150b1b051)) = box19941_8_gram142_run0 := by decide +kernel

private theorem box19941_8_gram142_run : box19941_8_gram141_left.bind (run row19941Orientation.signs 31 0xa263a653a243a362653242b1435163b0b63021303210b6a721b5a6756375a2b3b2535362a6326532603275b1b73021306320321021b5605254b150b1b051) = box19941_8_gram142_run0 :=
  box19941_8_gram142_run0_eq

def box19941_8_gram142 : Tree 12 := .close 31 0xa263a653a243a362653242b1435163b0b63021303210b6a721b5a6756375a2b3b2535362a6326532603275b1b73021306320321021b5605254b150b1b051
private theorem box19941_8_gram142_checked : box19941_8_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram141_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram142_run (by decide +kernel)

private def box19941_8_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram141_right.bind (run row19941Orientation.signs 29 0xb0a3a073a362a34163b0b680b6a7637575b460b4869465324351a05184b064b0b680b730632074bab6a7a1b48694b754605254b150b1b05164b0))).map Grid.toRows)
private def box19941_8_gram143_run0 : Option (Grid 12) := box19941_8_gram143_run0Rows.map Grid.ofRows
private theorem box19941_8_gram143_run0_eq : (box19941_8_gram141_right.bind (run row19941Orientation.signs 29 0xb0a3a073a362a34163b0b680b6a7637575b460b4869465324351a05184b064b0b680b730632074bab6a7a1b48694b754605254b150b1b05164b0)) = box19941_8_gram143_run0 := by decide +kernel

private theorem box19941_8_gram143_run : box19941_8_gram141_right.bind (run row19941Orientation.signs 29 0xb0a3a073a362a34163b0b680b6a7637575b460b4869465324351a05184b064b0b680b730632074bab6a7a1b48694b754605254b150b1b05164b0) = box19941_8_gram143_run0 :=
  box19941_8_gram143_run0_eq

def box19941_8_gram143 : Tree 12 := .close 29 0xb0a3a073a362a34163b0b680b6a7637575b460b4869465324351a05184b064b0b680b730632074bab6a7a1b48694b754605254b150b1b05164b0
private theorem box19941_8_gram143_checked : box19941_8_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram141_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram143_run (by decide +kernel)

def box19941_8_gram141 : Tree 12 := .split 47 0xb6a7a632a27675b46052a63250b184b0b730632074baa276b073a6536052653250b1b730632070b4b073605250b1657174ba70b4b073b73074ba70b4b754b0737051a34175ba74a5b754a5b3a2b34351a34175ba74baa2b5a5b4a1b454b1 1 11 (99956054524322) box19941_8_gram142 box19941_8_gram143
private theorem box19941_8_gram141_checked : box19941_8_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram139_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram141_run box19941_8_gram141_left_eq box19941_8_gram141_right_eq box19941_8_gram142_checked box19941_8_gram143_checked

def box19941_8_gram139 : Tree 12 := .split 3 0x72b3b253b731 4 11 (41348115526885) box19941_8_gram140 box19941_8_gram141
private theorem box19941_8_gram139_checked : box19941_8_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram138_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram139_run box19941_8_gram139_left_eq box19941_8_gram139_right_eq box19941_8_gram140_checked box19941_8_gram141_checked

private def box19941_8_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram138_right.bind (run row19941Orientation.signs 15 0x327663a5a5b372b3a653b25353626532a34143b06320321021b5b083b253))).map Grid.toRows)
private def box19941_8_gram144_run0 : Option (Grid 12) := box19941_8_gram144_run0Rows.map Grid.ofRows
private theorem box19941_8_gram144_run0_eq : (box19941_8_gram138_right.bind (run row19941Orientation.signs 15 0x327663a5a5b372b3a653b25353626532a34143b06320321021b5b083b253)) = box19941_8_gram144_run0 := by decide +kernel

private theorem box19941_8_gram144_run : box19941_8_gram138_right.bind (run row19941Orientation.signs 15 0x327663a5a5b372b3a653b25353626532a34143b06320321021b5b083b253) = box19941_8_gram144_run0 :=
  box19941_8_gram144_run0_eq

def box19941_8_gram144 : Tree 12 := .close 15 0x327663a5a5b372b3a653b25353626532a34143b06320321021b5b083b253
private theorem box19941_8_gram144_checked : box19941_8_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram138_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram144_run (by decide +kernel)

def box19941_8_gram138 : Tree 12 := .split 5 0x43b0a1b4b251b051b041 3 11 (-88234466724836) box19941_8_gram139 box19941_8_gram144
private theorem box19941_8_gram138_checked : box19941_8_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram132_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram138_run box19941_8_gram138_left_eq box19941_8_gram138_right_eq box19941_8_gram139_checked box19941_8_gram144_checked

def box19941_8_gram132 : Tree 12 := .split 0 0x0 1 11 (88234466724835) box19941_8_gram133 box19941_8_gram138
private theorem box19941_8_gram132_checked : box19941_8_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram131_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram132_run box19941_8_gram132_left_eq box19941_8_gram132_right_eq box19941_8_gram133_checked box19941_8_gram138_checked

private def box19941_8_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram131_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_8_gram145_run0 : Option (Grid 12) := box19941_8_gram145_run0Rows.map Grid.ofRows
private theorem box19941_8_gram145_run0_eq : (box19941_8_gram131_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_8_gram145_run0 := by decide +kernel

private theorem box19941_8_gram145_run : box19941_8_gram131_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_8_gram145_run0 :=
  box19941_8_gram145_run0_eq

private def box19941_8_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram145_run0 0 0 1 11 (88234466724835) false).map Grid.toRows)
private def box19941_8_gram145_left : Option (Grid 12) := box19941_8_gram145_leftRows.map Grid.ofRows
private theorem box19941_8_gram145_left_eq : splitChild? row19941Orientation.signs box19941_8_gram145_run0 0 0 1 11 (88234466724835) false = box19941_8_gram145_left := by decide +kernel

private def box19941_8_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram145_run0 0 0 1 11 (88234466724835) true).map Grid.toRows)
private def box19941_8_gram145_right : Option (Grid 12) := box19941_8_gram145_rightRows.map Grid.ofRows
private theorem box19941_8_gram145_right_eq : splitChild? row19941Orientation.signs box19941_8_gram145_run0 0 0 1 11 (88234466724835) true = box19941_8_gram145_right := by decide +kernel

private def box19941_8_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram145_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_8_gram146_run0 : Option (Grid 12) := box19941_8_gram146_run0Rows.map Grid.ofRows
private theorem box19941_8_gram146_run0_eq : (box19941_8_gram145_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_8_gram146_run0 := by decide +kernel

private theorem box19941_8_gram146_run : box19941_8_gram145_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_8_gram146_run0 :=
  box19941_8_gram146_run0_eq

private def box19941_8_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram146_run0 0 0 3 11 (-88234466724836) false).map Grid.toRows)
private def box19941_8_gram146_left : Option (Grid 12) := box19941_8_gram146_leftRows.map Grid.ofRows
private theorem box19941_8_gram146_left_eq : splitChild? row19941Orientation.signs box19941_8_gram146_run0 0 0 3 11 (-88234466724836) false = box19941_8_gram146_left := by decide +kernel

private def box19941_8_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram146_run0 0 0 3 11 (-88234466724836) true).map Grid.toRows)
private def box19941_8_gram146_right : Option (Grid 12) := box19941_8_gram146_rightRows.map Grid.ofRows
private theorem box19941_8_gram146_right_eq : splitChild? row19941Orientation.signs box19941_8_gram146_run0 0 0 3 11 (-88234466724836) true = box19941_8_gram146_right := by decide +kernel

private def box19941_8_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram146_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_8_gram147_run0 : Option (Grid 12) := box19941_8_gram147_run0Rows.map Grid.ofRows
private theorem box19941_8_gram147_run0_eq : (box19941_8_gram146_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_8_gram147_run0 := by decide +kernel

private theorem box19941_8_gram147_run : box19941_8_gram146_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_8_gram147_run0 :=
  box19941_8_gram147_run0_eq

private def box19941_8_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram147_run0 0 0 4 11 (88234466724835) false).map Grid.toRows)
private def box19941_8_gram147_left : Option (Grid 12) := box19941_8_gram147_leftRows.map Grid.ofRows
private theorem box19941_8_gram147_left_eq : splitChild? row19941Orientation.signs box19941_8_gram147_run0 0 0 4 11 (88234466724835) false = box19941_8_gram147_left := by decide +kernel

private def box19941_8_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram147_run0 0 0 4 11 (88234466724835) true).map Grid.toRows)
private def box19941_8_gram147_right : Option (Grid 12) := box19941_8_gram147_rightRows.map Grid.ofRows
private theorem box19941_8_gram147_right_eq : splitChild? row19941Orientation.signs box19941_8_gram147_run0 0 0 4 11 (88234466724835) true = box19941_8_gram147_right := by decide +kernel

private def box19941_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram147_left.bind (run row19941Orientation.signs 16 0xb1a7b7a4b74174ba71bab74174bab75474ba75a4b75475baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_8_gram148_run0 : Option (Grid 12) := box19941_8_gram148_run0Rows.map Grid.ofRows
private theorem box19941_8_gram148_run0_eq : (box19941_8_gram147_left.bind (run row19941Orientation.signs 16 0xb1a7b7a4b74174ba71bab74174bab75474ba75a4b75475baa5b4a1b474b154b1)) = box19941_8_gram148_run0 := by decide +kernel

private theorem box19941_8_gram148_run : box19941_8_gram147_left.bind (run row19941Orientation.signs 16 0xb1a7b7a4b74174ba71bab74174bab75474ba75a4b75475baa5b4a1b474b154b1) = box19941_8_gram148_run0 :=
  box19941_8_gram148_run0_eq

def box19941_8_gram148 : Tree 12 := .close 16 0xb1a7b7a4b74174ba71bab74174bab75474ba75a4b75475baa5b4a1b474b154b1
private theorem box19941_8_gram148_checked : box19941_8_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram147_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram148_run (by decide +kernel)

private def box19941_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram147_right.bind (run row19941Orientation.signs 11 0xb1a7b7a4b75474b175ba74baa5b4a1b4b7a474b154b1))).map Grid.toRows)
private def box19941_8_gram149_run0 : Option (Grid 12) := box19941_8_gram149_run0Rows.map Grid.ofRows
private theorem box19941_8_gram149_run0_eq : (box19941_8_gram147_right.bind (run row19941Orientation.signs 11 0xb1a7b7a4b75474b175ba74baa5b4a1b4b7a474b154b1)) = box19941_8_gram149_run0 := by decide +kernel

private theorem box19941_8_gram149_run : box19941_8_gram147_right.bind (run row19941Orientation.signs 11 0xb1a7b7a4b75474b175ba74baa5b4a1b4b7a474b154b1) = box19941_8_gram149_run0 :=
  box19941_8_gram149_run0_eq

def box19941_8_gram149 : Tree 12 := .close 11 0xb1a7b7a4b75474b175ba74baa5b4a1b4b7a474b154b1
private theorem box19941_8_gram149_checked : box19941_8_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram147_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram149_run (by decide +kernel)

def box19941_8_gram147 : Tree 12 := .split 2 0x74bab731 4 11 (88234466724835) box19941_8_gram148 box19941_8_gram149
private theorem box19941_8_gram147_checked : box19941_8_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram146_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram147_run box19941_8_gram147_left_eq box19941_8_gram147_right_eq box19941_8_gram148_checked box19941_8_gram149_checked

private def box19941_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram146_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_8_gram150_run0 : Option (Grid 12) := box19941_8_gram150_run0Rows.map Grid.ofRows
private theorem box19941_8_gram150_run0_eq : (box19941_8_gram146_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_8_gram150_run0 := by decide +kernel

private theorem box19941_8_gram150_run : box19941_8_gram146_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_8_gram150_run0 :=
  box19941_8_gram150_run0_eq

def box19941_8_gram150 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_8_gram150_checked : box19941_8_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram146_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram150_run (by decide +kernel)

def box19941_8_gram146 : Tree 12 := .split 1 0xb051 3 11 (-88234466724836) box19941_8_gram147 box19941_8_gram150
private theorem box19941_8_gram146_checked : box19941_8_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram145_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram146_run box19941_8_gram146_left_eq box19941_8_gram146_right_eq box19941_8_gram147_checked box19941_8_gram150_checked

private def box19941_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram145_right.bind (run row19941Orientation.signs 8 0x74bab721a2b5a1b4b253a5b1b251b051))).map Grid.toRows)
private def box19941_8_gram151_run0 : Option (Grid 12) := box19941_8_gram151_run0Rows.map Grid.ofRows
private theorem box19941_8_gram151_run0_eq : (box19941_8_gram145_right.bind (run row19941Orientation.signs 8 0x74bab721a2b5a1b4b253a5b1b251b051)) = box19941_8_gram151_run0 := by decide +kernel

private theorem box19941_8_gram151_run : box19941_8_gram145_right.bind (run row19941Orientation.signs 8 0x74bab721a2b5a1b4b253a5b1b251b051) = box19941_8_gram151_run0 :=
  box19941_8_gram151_run0_eq

private def box19941_8_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram151_run0 0 0 3 11 (-88234466724836) false).map Grid.toRows)
private def box19941_8_gram151_left : Option (Grid 12) := box19941_8_gram151_leftRows.map Grid.ofRows
private theorem box19941_8_gram151_left_eq : splitChild? row19941Orientation.signs box19941_8_gram151_run0 0 0 3 11 (-88234466724836) false = box19941_8_gram151_left := by decide +kernel

private def box19941_8_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram151_run0 0 0 3 11 (-88234466724836) true).map Grid.toRows)
private def box19941_8_gram151_right : Option (Grid 12) := box19941_8_gram151_rightRows.map Grid.ofRows
private theorem box19941_8_gram151_right_eq : splitChild? row19941Orientation.signs box19941_8_gram151_run0 0 0 3 11 (-88234466724836) true = box19941_8_gram151_right := by decide +kernel

private def box19941_8_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram151_left.bind (run row19941Orientation.signs 32 0x74bab674b74164b074bab6a7a674b74164b074bab6a76532b671b741632074ba61526052653250b1b741632074baa2b3b073a65360526532b7416520632074baa3b770b3605250b1b74174ba70b4b073b73074ba70b4b0737081b74174ba87b372b381b3b253b731))).map Grid.toRows)
private def box19941_8_gram152_run0 : Option (Grid 12) := box19941_8_gram152_run0Rows.map Grid.ofRows
private theorem box19941_8_gram152_run0_eq : (box19941_8_gram151_left.bind (run row19941Orientation.signs 32 0x74bab674b74164b074bab6a7a674b74164b074bab6a76532b671b741632074ba61526052653250b1b741632074baa2b3b073a65360526532b7416520632074baa3b770b3605250b1b74174ba70b4b073b73074ba70b4b0737081b74174ba87b372b381b3b253b731)) = box19941_8_gram152_run0 := by decide +kernel

private def box19941_8_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram152_run0.bind (run row19941Orientation.signs 20 0x74bab674b74164b074bab6a7a674b74164b074bab6a76532b671b741632074ba61526052653250b1))).map Grid.toRows)
private def box19941_8_gram152_run32 : Option (Grid 12) := box19941_8_gram152_run32Rows.map Grid.ofRows
private theorem box19941_8_gram152_run32_eq : (box19941_8_gram152_run0.bind (run row19941Orientation.signs 20 0x74bab674b74164b074bab6a7a674b74164b074bab6a76532b671b741632074ba61526052653250b1)) = box19941_8_gram152_run32 := by decide +kernel

private theorem box19941_8_gram152_run : box19941_8_gram151_left.bind (run row19941Orientation.signs 52 0x74bab674b74164b074bab6a7a674b74164b074bab6a76532b671b741632074ba61526052653250b1b741632074baa2b3b073a65360526532b7416520632074baa3b770b3605250b1b74174ba70b4b073b73074ba70b4b0737081b74174ba87b372b381b3b253b731) = box19941_8_gram152_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x74bab674b74164b074bab6a7a674b74164b074bab6a76532b671b741632074ba61526052653250b1b741632074baa2b3b073a65360526532b7416520632074baa3b770b3605250b1b74174ba70b4b073b73074ba70b4b0737081b74174ba87b372b381b3b253b731 box19941_8_gram152_run0_eq (box19941_8_gram152_run32_eq)

private def box19941_8_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram152_run32 0 0 4 11 (88234466724835) false).map Grid.toRows)
private def box19941_8_gram152_left : Option (Grid 12) := box19941_8_gram152_leftRows.map Grid.ofRows
private theorem box19941_8_gram152_left_eq : splitChild? row19941Orientation.signs box19941_8_gram152_run32 0 0 4 11 (88234466724835) false = box19941_8_gram152_left := by decide +kernel

private def box19941_8_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram152_run32 0 0 4 11 (88234466724835) true).map Grid.toRows)
private def box19941_8_gram152_right : Option (Grid 12) := box19941_8_gram152_rightRows.map Grid.ofRows
private theorem box19941_8_gram152_right_eq : splitChild? row19941Orientation.signs box19941_8_gram152_run32 0 0 4 11 (88234466724835) true = box19941_8_gram152_right := by decide +kernel

private def box19941_8_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram152_left.bind (run row19941Orientation.signs 19 0xb2a3a263b25363b2a362536263b0a3b7b6a765a7a2766375a5b475b460b4b674a67454b1b741))).map Grid.toRows)
private def box19941_8_gram153_run0 : Option (Grid 12) := box19941_8_gram153_run0Rows.map Grid.ofRows
private theorem box19941_8_gram153_run0_eq : (box19941_8_gram152_left.bind (run row19941Orientation.signs 19 0xb2a3a263b25363b2a362536263b0a3b7b6a765a7a2766375a5b475b460b4b674a67454b1b741)) = box19941_8_gram153_run0 := by decide +kernel

private theorem box19941_8_gram153_run : box19941_8_gram152_left.bind (run row19941Orientation.signs 19 0xb2a3a263b25363b2a362536263b0a3b7b6a765a7a2766375a5b475b460b4b674a67454b1b741) = box19941_8_gram153_run0 :=
  box19941_8_gram153_run0_eq

def box19941_8_gram153 : Tree 12 := .close 19 0xb2a3a263b25363b2a362536263b0a3b7b6a765a7a2766375a5b475b460b4b674a67454b1b741
private theorem box19941_8_gram153_checked : box19941_8_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram152_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram153_run (by decide +kernel)

private def box19941_8_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram152_right.bind (run row19941Orientation.signs 15 0x61a7a675a5b475b4a1b471b461b4b7a4a674b63274b154b1b671b74164b0))).map Grid.toRows)
private def box19941_8_gram154_run0 : Option (Grid 12) := box19941_8_gram154_run0Rows.map Grid.ofRows
private theorem box19941_8_gram154_run0_eq : (box19941_8_gram152_right.bind (run row19941Orientation.signs 15 0x61a7a675a5b475b4a1b471b461b4b7a4a674b63274b154b1b671b74164b0)) = box19941_8_gram154_run0 := by decide +kernel

private theorem box19941_8_gram154_run : box19941_8_gram152_right.bind (run row19941Orientation.signs 15 0x61a7a675a5b475b4a1b471b461b4b7a4a674b63274b154b1b671b74164b0) = box19941_8_gram154_run0 :=
  box19941_8_gram154_run0_eq

def box19941_8_gram154 : Tree 12 := .close 15 0x61a7a675a5b475b4a1b471b461b4b7a4a674b63274b154b1b671b74164b0
private theorem box19941_8_gram154_checked : box19941_8_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram152_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram154_run (by decide +kernel)

def box19941_8_gram152 : Tree 12 := .split 52 0x74bab674b74164b074bab6a7a674b74164b074bab6a76532b671b741632074ba61526052653250b1b741632074baa2b3b073a65360526532b7416520632074baa3b770b3605250b1b74174ba70b4b073b73074ba70b4b0737081b74174ba87b372b381b3b253b731 4 11 (88234466724835) box19941_8_gram153 box19941_8_gram154
private theorem box19941_8_gram152_checked : box19941_8_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram151_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram152_run box19941_8_gram152_left_eq box19941_8_gram152_right_eq box19941_8_gram153_checked box19941_8_gram154_checked

private def box19941_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram151_right.bind (run row19941Orientation.signs 20 0x32baa3b7a276a2b372b3a653b25353626532a341723143b0b7306320321021b570b4b083b253b031))).map Grid.toRows)
private def box19941_8_gram155_run0 : Option (Grid 12) := box19941_8_gram155_run0Rows.map Grid.ofRows
private theorem box19941_8_gram155_run0_eq : (box19941_8_gram151_right.bind (run row19941Orientation.signs 20 0x32baa3b7a276a2b372b3a653b25353626532a341723143b0b7306320321021b570b4b083b253b031)) = box19941_8_gram155_run0 := by decide +kernel

private theorem box19941_8_gram155_run : box19941_8_gram151_right.bind (run row19941Orientation.signs 20 0x32baa3b7a276a2b372b3a653b25353626532a341723143b0b7306320321021b570b4b083b253b031) = box19941_8_gram155_run0 :=
  box19941_8_gram155_run0_eq

def box19941_8_gram155 : Tree 12 := .close 20 0x32baa3b7a276a2b372b3a653b25353626532a341723143b0b7306320321021b570b4b083b253b031
private theorem box19941_8_gram155_checked : box19941_8_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram151_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram155_run (by decide +kernel)

def box19941_8_gram151 : Tree 12 := .split 8 0x74bab721a2b5a1b4b253a5b1b251b051 3 11 (-88234466724836) box19941_8_gram152 box19941_8_gram155
private theorem box19941_8_gram151_checked : box19941_8_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram145_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram151_run box19941_8_gram151_left_eq box19941_8_gram151_right_eq box19941_8_gram152_checked box19941_8_gram155_checked

def box19941_8_gram145 : Tree 12 := .split 1 0xa1b4 1 11 (88234466724835) box19941_8_gram146 box19941_8_gram151
private theorem box19941_8_gram145_checked : box19941_8_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram131_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram145_run box19941_8_gram145_left_eq box19941_8_gram145_right_eq box19941_8_gram146_checked box19941_8_gram151_checked

def box19941_8_gram131 : Tree 12 := .split 0 0x0 4 11 (64791291125860) box19941_8_gram132 box19941_8_gram145
private theorem box19941_8_gram131_checked : box19941_8_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram121_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram131_run box19941_8_gram131_left_eq box19941_8_gram131_right_eq box19941_8_gram132_checked box19941_8_gram145_checked

def box19941_8_gram121 : Tree 12 := .split 0 0x0 1 11 (64791291125860) box19941_8_gram122 box19941_8_gram131
private theorem box19941_8_gram121_checked : box19941_8_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram120_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram121_run box19941_8_gram121_left_eq box19941_8_gram121_right_eq box19941_8_gram122_checked box19941_8_gram131_checked

private def box19941_8_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram120_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_8_gram156_run0 : Option (Grid 12) := box19941_8_gram156_run0Rows.map Grid.ofRows
private theorem box19941_8_gram156_run0_eq : (box19941_8_gram120_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_8_gram156_run0 := by decide +kernel

private theorem box19941_8_gram156_run : box19941_8_gram120_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_8_gram156_run0 :=
  box19941_8_gram156_run0_eq

def box19941_8_gram156 : Tree 12 := .close 2 0xb253b231
private theorem box19941_8_gram156_checked : box19941_8_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram120_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram156_run (by decide +kernel)

def box19941_8_gram120 : Tree 12 := .split 0 0x0 3 11 (-64791291125861) box19941_8_gram121 box19941_8_gram156
private theorem box19941_8_gram120_checked : box19941_8_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram119_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram120_run box19941_8_gram120_left_eq box19941_8_gram120_right_eq box19941_8_gram121_checked box19941_8_gram156_checked

private theorem box19941_8_gram157_run : box19941_8_gram119_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram119_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram119_right

private def box19941_8_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram119_right 0 0 3 11 (-64791291125861) false).map Grid.toRows)
private def box19941_8_gram157_left : Option (Grid 12) := box19941_8_gram157_leftRows.map Grid.ofRows
private theorem box19941_8_gram157_left_eq : splitChild? row19941Orientation.signs box19941_8_gram119_right 0 0 3 11 (-64791291125861) false = box19941_8_gram157_left := by decide +kernel

private def box19941_8_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram119_right 0 0 3 11 (-64791291125861) true).map Grid.toRows)
private def box19941_8_gram157_right : Option (Grid 12) := box19941_8_gram157_rightRows.map Grid.ofRows
private theorem box19941_8_gram157_right_eq : splitChild? row19941Orientation.signs box19941_8_gram119_right 0 0 3 11 (-64791291125861) true = box19941_8_gram157_right := by decide +kernel

private theorem box19941_8_gram158_run : box19941_8_gram157_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram157_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram157_left

private def box19941_8_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram157_left 0 0 4 11 (158563993521760) false).map Grid.toRows)
private def box19941_8_gram158_left : Option (Grid 12) := box19941_8_gram158_leftRows.map Grid.ofRows
private theorem box19941_8_gram158_left_eq : splitChild? row19941Orientation.signs box19941_8_gram157_left 0 0 4 11 (158563993521760) false = box19941_8_gram158_left := by decide +kernel

private def box19941_8_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram157_left 0 0 4 11 (158563993521760) true).map Grid.toRows)
private def box19941_8_gram158_right : Option (Grid 12) := box19941_8_gram158_rightRows.map Grid.ofRows
private theorem box19941_8_gram158_right_eq : splitChild? row19941Orientation.signs box19941_8_gram157_left 0 0 4 11 (158563993521760) true = box19941_8_gram158_right := by decide +kernel

private theorem box19941_8_gram159_run : box19941_8_gram158_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram158_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram158_left

private def box19941_8_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram158_left 0 0 1 11 (64791291125860) false).map Grid.toRows)
private def box19941_8_gram159_left : Option (Grid 12) := box19941_8_gram159_leftRows.map Grid.ofRows
private theorem box19941_8_gram159_left_eq : splitChild? row19941Orientation.signs box19941_8_gram158_left 0 0 1 11 (64791291125860) false = box19941_8_gram159_left := by decide +kernel

private def box19941_8_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram158_left 0 0 1 11 (64791291125860) true).map Grid.toRows)
private def box19941_8_gram159_right : Option (Grid 12) := box19941_8_gram159_rightRows.map Grid.ofRows
private theorem box19941_8_gram159_right_eq : splitChild? row19941Orientation.signs box19941_8_gram158_left 0 0 1 11 (64791291125860) true = box19941_8_gram159_right := by decide +kernel

private theorem box19941_8_gram160_run : box19941_8_gram159_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram159_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram159_left

private def box19941_8_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram159_left 0 0 1 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram160_left : Option (Grid 12) := box19941_8_gram160_leftRows.map Grid.ofRows
private theorem box19941_8_gram160_left_eq : splitChild? row19941Orientation.signs box19941_8_gram159_left 0 0 1 11 (41348115526885) false = box19941_8_gram160_left := by decide +kernel

private def box19941_8_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram159_left 0 0 1 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram160_right : Option (Grid 12) := box19941_8_gram160_rightRows.map Grid.ofRows
private theorem box19941_8_gram160_right_eq : splitChild? row19941Orientation.signs box19941_8_gram159_left 0 0 1 11 (41348115526885) true = box19941_8_gram160_right := by decide +kernel

private def box19941_8_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram160_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_8_gram161_run0 : Option (Grid 12) := box19941_8_gram161_run0Rows.map Grid.ofRows
private theorem box19941_8_gram161_run0_eq : (box19941_8_gram160_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_8_gram161_run0 := by decide +kernel

private theorem box19941_8_gram161_run : box19941_8_gram160_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_8_gram161_run0 :=
  box19941_8_gram161_run0_eq

def box19941_8_gram161 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_8_gram161_checked : box19941_8_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram160_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram161_run (by decide +kernel)

private def box19941_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram160_right.bind (run row19941Orientation.signs 2 0xb051b231))).map Grid.toRows)
private def box19941_8_gram162_run0 : Option (Grid 12) := box19941_8_gram162_run0Rows.map Grid.ofRows
private theorem box19941_8_gram162_run0_eq : (box19941_8_gram160_right.bind (run row19941Orientation.signs 2 0xb051b231)) = box19941_8_gram162_run0 := by decide +kernel

private theorem box19941_8_gram162_run : box19941_8_gram160_right.bind (run row19941Orientation.signs 2 0xb051b231) = box19941_8_gram162_run0 :=
  box19941_8_gram162_run0_eq

private def box19941_8_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram162_run0 0 0 3 11 (-88234466724836) false).map Grid.toRows)
private def box19941_8_gram162_left : Option (Grid 12) := box19941_8_gram162_leftRows.map Grid.ofRows
private theorem box19941_8_gram162_left_eq : splitChild? row19941Orientation.signs box19941_8_gram162_run0 0 0 3 11 (-88234466724836) false = box19941_8_gram162_left := by decide +kernel

private def box19941_8_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram162_run0 0 0 3 11 (-88234466724836) true).map Grid.toRows)
private def box19941_8_gram162_right : Option (Grid 12) := box19941_8_gram162_rightRows.map Grid.ofRows
private theorem box19941_8_gram162_right_eq : splitChild? row19941Orientation.signs box19941_8_gram162_run0 0 0 3 11 (-88234466724836) true = box19941_8_gram162_right := by decide +kernel

private def box19941_8_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram162_left.bind (run row19941Orientation.signs 3 0x312032b553b1))).map Grid.toRows)
private def box19941_8_gram163_run0 : Option (Grid 12) := box19941_8_gram163_run0Rows.map Grid.ofRows
private theorem box19941_8_gram163_run0_eq : (box19941_8_gram162_left.bind (run row19941Orientation.signs 3 0x312032b553b1)) = box19941_8_gram163_run0 := by decide +kernel

private theorem box19941_8_gram163_run : box19941_8_gram162_left.bind (run row19941Orientation.signs 3 0x312032b553b1) = box19941_8_gram163_run0 :=
  box19941_8_gram163_run0_eq

def box19941_8_gram163 : Tree 12 := .close 3 0x312032b553b1
private theorem box19941_8_gram163_checked : box19941_8_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram162_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram163_run (by decide +kernel)

private def box19941_8_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram162_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_8_gram164_run0 : Option (Grid 12) := box19941_8_gram164_run0Rows.map Grid.ofRows
private theorem box19941_8_gram164_run0_eq : (box19941_8_gram162_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_8_gram164_run0 := by decide +kernel

private theorem box19941_8_gram164_run : box19941_8_gram162_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_8_gram164_run0 :=
  box19941_8_gram164_run0_eq

def box19941_8_gram164 : Tree 12 := .close 1 0xb031
private theorem box19941_8_gram164_checked : box19941_8_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram162_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram164_run (by decide +kernel)

def box19941_8_gram162 : Tree 12 := .split 2 0xb051b231 3 11 (-88234466724836) box19941_8_gram163 box19941_8_gram164
private theorem box19941_8_gram162_checked : box19941_8_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram160_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram162_run box19941_8_gram162_left_eq box19941_8_gram162_right_eq box19941_8_gram163_checked box19941_8_gram164_checked

def box19941_8_gram160 : Tree 12 := .split 0 0x0 1 11 (41348115526885) box19941_8_gram161 box19941_8_gram162
private theorem box19941_8_gram160_checked : box19941_8_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram159_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram160_run box19941_8_gram160_left_eq box19941_8_gram160_right_eq box19941_8_gram161_checked box19941_8_gram162_checked

private theorem box19941_8_gram165_run : box19941_8_gram159_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram159_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram159_right

private def box19941_8_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram159_right 0 0 1 11 (88234466724835) false).map Grid.toRows)
private def box19941_8_gram165_left : Option (Grid 12) := box19941_8_gram165_leftRows.map Grid.ofRows
private theorem box19941_8_gram165_left_eq : splitChild? row19941Orientation.signs box19941_8_gram159_right 0 0 1 11 (88234466724835) false = box19941_8_gram165_left := by decide +kernel

private def box19941_8_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram159_right 0 0 1 11 (88234466724835) true).map Grid.toRows)
private def box19941_8_gram165_right : Option (Grid 12) := box19941_8_gram165_rightRows.map Grid.ofRows
private theorem box19941_8_gram165_right_eq : splitChild? row19941Orientation.signs box19941_8_gram159_right 0 0 1 11 (88234466724835) true = box19941_8_gram165_right := by decide +kernel

private def box19941_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram165_left.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_8_gram166_run0 : Option (Grid 12) := box19941_8_gram166_run0Rows.map Grid.ofRows
private theorem box19941_8_gram166_run0_eq : (box19941_8_gram165_left.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_8_gram166_run0 := by decide +kernel

private theorem box19941_8_gram166_run : box19941_8_gram165_left.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_8_gram166_run0 :=
  box19941_8_gram166_run0_eq

private def box19941_8_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram166_run0 0 0 3 11 (-88234466724836) false).map Grid.toRows)
private def box19941_8_gram166_left : Option (Grid 12) := box19941_8_gram166_leftRows.map Grid.ofRows
private theorem box19941_8_gram166_left_eq : splitChild? row19941Orientation.signs box19941_8_gram166_run0 0 0 3 11 (-88234466724836) false = box19941_8_gram166_left := by decide +kernel

private def box19941_8_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram166_run0 0 0 3 11 (-88234466724836) true).map Grid.toRows)
private def box19941_8_gram166_right : Option (Grid 12) := box19941_8_gram166_rightRows.map Grid.ofRows
private theorem box19941_8_gram166_right_eq : splitChild? row19941Orientation.signs box19941_8_gram166_run0 0 0 3 11 (-88234466724836) true = box19941_8_gram166_right := by decide +kernel

private def box19941_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram166_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_8_gram167_run0 : Option (Grid 12) := box19941_8_gram167_run0Rows.map Grid.ofRows
private theorem box19941_8_gram167_run0_eq : (box19941_8_gram166_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_8_gram167_run0 := by decide +kernel

private theorem box19941_8_gram167_run : box19941_8_gram166_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_8_gram167_run0 :=
  box19941_8_gram167_run0_eq

def box19941_8_gram167 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_8_gram167_checked : box19941_8_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram166_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram167_run (by decide +kernel)

private def box19941_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram166_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_8_gram168_run0 : Option (Grid 12) := box19941_8_gram168_run0Rows.map Grid.ofRows
private theorem box19941_8_gram168_run0_eq : (box19941_8_gram166_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_8_gram168_run0 := by decide +kernel

private theorem box19941_8_gram168_run : box19941_8_gram166_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_8_gram168_run0 :=
  box19941_8_gram168_run0_eq

def box19941_8_gram168 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_8_gram168_checked : box19941_8_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram166_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram168_run (by decide +kernel)

def box19941_8_gram166 : Tree 12 := .split 2 0xa1b4b051 3 11 (-88234466724836) box19941_8_gram167 box19941_8_gram168
private theorem box19941_8_gram166_checked : box19941_8_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram165_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram166_run box19941_8_gram166_left_eq box19941_8_gram166_right_eq box19941_8_gram167_checked box19941_8_gram168_checked

private def box19941_8_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram165_right.bind (run row19941Orientation.signs 11 0x41baa1b7b7a474b1b7a1b74174bab721a1b4b253b251))).map Grid.toRows)
private def box19941_8_gram169_run0 : Option (Grid 12) := box19941_8_gram169_run0Rows.map Grid.ofRows
private theorem box19941_8_gram169_run0_eq : (box19941_8_gram165_right.bind (run row19941Orientation.signs 11 0x41baa1b7b7a474b1b7a1b74174bab721a1b4b253b251)) = box19941_8_gram169_run0 := by decide +kernel

private theorem box19941_8_gram169_run : box19941_8_gram165_right.bind (run row19941Orientation.signs 11 0x41baa1b7b7a474b1b7a1b74174bab721a1b4b253b251) = box19941_8_gram169_run0 :=
  box19941_8_gram169_run0_eq

def box19941_8_gram169 : Tree 12 := .close 11 0x41baa1b7b7a474b1b7a1b74174bab721a1b4b253b251
private theorem box19941_8_gram169_checked : box19941_8_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram165_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram169_run (by decide +kernel)

def box19941_8_gram165 : Tree 12 := .split 0 0x0 1 11 (88234466724835) box19941_8_gram166 box19941_8_gram169
private theorem box19941_8_gram165_checked : box19941_8_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram159_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram165_run box19941_8_gram165_left_eq box19941_8_gram165_right_eq box19941_8_gram166_checked box19941_8_gram169_checked

def box19941_8_gram159 : Tree 12 := .split 0 0x0 1 11 (64791291125860) box19941_8_gram160 box19941_8_gram165
private theorem box19941_8_gram159_checked : box19941_8_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram158_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram159_run box19941_8_gram159_left_eq box19941_8_gram159_right_eq box19941_8_gram160_checked box19941_8_gram165_checked

private theorem box19941_8_gram170_run : box19941_8_gram158_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram158_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram158_right

private def box19941_8_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram158_right 0 0 1 11 (68562365899452) false).map Grid.toRows)
private def box19941_8_gram170_left : Option (Grid 12) := box19941_8_gram170_leftRows.map Grid.ofRows
private theorem box19941_8_gram170_left_eq : splitChild? row19941Orientation.signs box19941_8_gram158_right 0 0 1 11 (68562365899452) false = box19941_8_gram170_left := by decide +kernel

private def box19941_8_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram158_right 0 0 1 11 (68562365899452) true).map Grid.toRows)
private def box19941_8_gram170_right : Option (Grid 12) := box19941_8_gram170_rightRows.map Grid.ofRows
private theorem box19941_8_gram170_right_eq : splitChild? row19941Orientation.signs box19941_8_gram158_right 0 0 1 11 (68562365899452) true = box19941_8_gram170_right := by decide +kernel

private def box19941_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram170_left.bind (run row19941Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box19941_8_gram171_run0 : Option (Grid 12) := box19941_8_gram171_run0Rows.map Grid.ofRows
private theorem box19941_8_gram171_run0_eq : (box19941_8_gram170_left.bind (run row19941Orientation.signs 1 0x54b1)) = box19941_8_gram171_run0 := by decide +kernel

private theorem box19941_8_gram171_run : box19941_8_gram170_left.bind (run row19941Orientation.signs 1 0x54b1) = box19941_8_gram171_run0 :=
  box19941_8_gram171_run0_eq

private def box19941_8_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram171_run0 0 0 4 11 (182007169120735) false).map Grid.toRows)
private def box19941_8_gram171_left : Option (Grid 12) := box19941_8_gram171_leftRows.map Grid.ofRows
private theorem box19941_8_gram171_left_eq : splitChild? row19941Orientation.signs box19941_8_gram171_run0 0 0 4 11 (182007169120735) false = box19941_8_gram171_left := by decide +kernel

private def box19941_8_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram171_run0 0 0 4 11 (182007169120735) true).map Grid.toRows)
private def box19941_8_gram171_right : Option (Grid 12) := box19941_8_gram171_rightRows.map Grid.ofRows
private theorem box19941_8_gram171_right_eq : splitChild? row19941Orientation.signs box19941_8_gram171_run0 0 0 4 11 (182007169120735) true = box19941_8_gram171_right := by decide +kernel

private def box19941_8_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram171_left.bind (run row19941Orientation.signs 11 0x74ba74b5b47575b4b7a4745175ba74bab7a1a5b4a1b4))).map Grid.toRows)
private def box19941_8_gram172_run0 : Option (Grid 12) := box19941_8_gram172_run0Rows.map Grid.ofRows
private theorem box19941_8_gram172_run0_eq : (box19941_8_gram171_left.bind (run row19941Orientation.signs 11 0x74ba74b5b47575b4b7a4745175ba74bab7a1a5b4a1b4)) = box19941_8_gram172_run0 := by decide +kernel

private theorem box19941_8_gram172_run : box19941_8_gram171_left.bind (run row19941Orientation.signs 11 0x74ba74b5b47575b4b7a4745175ba74bab7a1a5b4a1b4) = box19941_8_gram172_run0 :=
  box19941_8_gram172_run0_eq

def box19941_8_gram172 : Tree 12 := .close 11 0x74ba74b5b47575b4b7a4745175ba74bab7a1a5b4a1b4
private theorem box19941_8_gram172_checked : box19941_8_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram171_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram172_run (by decide +kernel)

private def box19941_8_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram171_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_8_gram173_run0 : Option (Grid 12) := box19941_8_gram173_run0Rows.map Grid.ofRows
private theorem box19941_8_gram173_run0_eq : (box19941_8_gram171_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_8_gram173_run0 := by decide +kernel

private theorem box19941_8_gram173_run : box19941_8_gram171_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_8_gram173_run0 :=
  box19941_8_gram173_run0_eq

def box19941_8_gram173 : Tree 12 := .close 1 0xb084
private theorem box19941_8_gram173_checked : box19941_8_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram171_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram173_run (by decide +kernel)

def box19941_8_gram171 : Tree 12 := .split 1 0x54b1 4 11 (182007169120735) box19941_8_gram172 box19941_8_gram173
private theorem box19941_8_gram171_checked : box19941_8_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram170_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram171_run box19941_8_gram171_left_eq box19941_8_gram171_right_eq box19941_8_gram172_checked box19941_8_gram173_checked

private def box19941_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram170_right.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_8_gram174_run0 : Option (Grid 12) := box19941_8_gram174_run0Rows.map Grid.ofRows
private theorem box19941_8_gram174_run0_eq : (box19941_8_gram170_right.bind (run row19941Orientation.signs 1 0xb251)) = box19941_8_gram174_run0 := by decide +kernel

private theorem box19941_8_gram174_run : box19941_8_gram170_right.bind (run row19941Orientation.signs 1 0xb251) = box19941_8_gram174_run0 :=
  box19941_8_gram174_run0_eq

private def box19941_8_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram174_run0 0 0 4 11 (182007169120735) false).map Grid.toRows)
private def box19941_8_gram174_left : Option (Grid 12) := box19941_8_gram174_leftRows.map Grid.ofRows
private theorem box19941_8_gram174_left_eq : splitChild? row19941Orientation.signs box19941_8_gram174_run0 0 0 4 11 (182007169120735) false = box19941_8_gram174_left := by decide +kernel

private def box19941_8_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram174_run0 0 0 4 11 (182007169120735) true).map Grid.toRows)
private def box19941_8_gram174_right : Option (Grid 12) := box19941_8_gram174_rightRows.map Grid.ofRows
private theorem box19941_8_gram174_right_eq : splitChild? row19941Orientation.signs box19941_8_gram174_run0 0 0 4 11 (182007169120735) true = box19941_8_gram174_right := by decide +kernel

private def box19941_8_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram174_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_8_gram175_run0 : Option (Grid 12) := box19941_8_gram175_run0Rows.map Grid.ofRows
private theorem box19941_8_gram175_run0_eq : (box19941_8_gram174_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_8_gram175_run0 := by decide +kernel

private theorem box19941_8_gram175_run : box19941_8_gram174_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_8_gram175_run0 :=
  box19941_8_gram175_run0_eq

private def box19941_8_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram175_run0 0 0 3 11 (-88234466724836) false).map Grid.toRows)
private def box19941_8_gram175_left : Option (Grid 12) := box19941_8_gram175_leftRows.map Grid.ofRows
private theorem box19941_8_gram175_left_eq : splitChild? row19941Orientation.signs box19941_8_gram175_run0 0 0 3 11 (-88234466724836) false = box19941_8_gram175_left := by decide +kernel

private def box19941_8_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram175_run0 0 0 3 11 (-88234466724836) true).map Grid.toRows)
private def box19941_8_gram175_right : Option (Grid 12) := box19941_8_gram175_rightRows.map Grid.ofRows
private theorem box19941_8_gram175_right_eq : splitChild? row19941Orientation.signs box19941_8_gram175_run0 0 0 3 11 (-88234466724836) true = box19941_8_gram175_right := by decide +kernel

private def box19941_8_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram175_left.bind (run row19941Orientation.signs 6 0xb1a7b7a471a4b74174bab731))).map Grid.toRows)
private def box19941_8_gram176_run0 : Option (Grid 12) := box19941_8_gram176_run0Rows.map Grid.ofRows
private theorem box19941_8_gram176_run0_eq : (box19941_8_gram175_left.bind (run row19941Orientation.signs 6 0xb1a7b7a471a4b74174bab731)) = box19941_8_gram176_run0 := by decide +kernel

private theorem box19941_8_gram176_run : box19941_8_gram175_left.bind (run row19941Orientation.signs 6 0xb1a7b7a471a4b74174bab731) = box19941_8_gram176_run0 :=
  box19941_8_gram176_run0_eq

def box19941_8_gram176 : Tree 12 := .close 6 0xb1a7b7a471a4b74174bab731
private theorem box19941_8_gram176_checked : box19941_8_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram175_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram176_run (by decide +kernel)

private def box19941_8_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram175_right.bind (run row19941Orientation.signs 8 0x41baa1b7b7a1b7217230321021b5b253))).map Grid.toRows)
private def box19941_8_gram177_run0 : Option (Grid 12) := box19941_8_gram177_run0Rows.map Grid.ofRows
private theorem box19941_8_gram177_run0_eq : (box19941_8_gram175_right.bind (run row19941Orientation.signs 8 0x41baa1b7b7a1b7217230321021b5b253)) = box19941_8_gram177_run0 := by decide +kernel

private theorem box19941_8_gram177_run : box19941_8_gram175_right.bind (run row19941Orientation.signs 8 0x41baa1b7b7a1b7217230321021b5b253) = box19941_8_gram177_run0 :=
  box19941_8_gram177_run0_eq

def box19941_8_gram177 : Tree 12 := .close 8 0x41baa1b7b7a1b7217230321021b5b253
private theorem box19941_8_gram177_checked : box19941_8_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram175_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram177_run (by decide +kernel)

def box19941_8_gram175 : Tree 12 := .split 1 0xa1b4 3 11 (-88234466724836) box19941_8_gram176 box19941_8_gram177
private theorem box19941_8_gram175_checked : box19941_8_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram174_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram175_run box19941_8_gram175_left_eq box19941_8_gram175_right_eq box19941_8_gram176_checked box19941_8_gram177_checked

private def box19941_8_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram174_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_8_gram178_run0 : Option (Grid 12) := box19941_8_gram178_run0Rows.map Grid.ofRows
private theorem box19941_8_gram178_run0_eq : (box19941_8_gram174_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_8_gram178_run0 := by decide +kernel

private theorem box19941_8_gram178_run : box19941_8_gram174_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_8_gram178_run0 :=
  box19941_8_gram178_run0_eq

def box19941_8_gram178 : Tree 12 := .close 1 0xb084
private theorem box19941_8_gram178_checked : box19941_8_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram174_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram178_run (by decide +kernel)

def box19941_8_gram174 : Tree 12 := .split 1 0xb251 4 11 (182007169120735) box19941_8_gram175 box19941_8_gram178
private theorem box19941_8_gram174_checked : box19941_8_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram170_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram174_run box19941_8_gram174_left_eq box19941_8_gram174_right_eq box19941_8_gram175_checked box19941_8_gram178_checked

def box19941_8_gram170 : Tree 12 := .split 0 0x0 1 11 (68562365899452) box19941_8_gram171 box19941_8_gram174
private theorem box19941_8_gram170_checked : box19941_8_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram158_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram170_run box19941_8_gram170_left_eq box19941_8_gram170_right_eq box19941_8_gram171_checked box19941_8_gram174_checked

def box19941_8_gram158 : Tree 12 := .split 0 0x0 4 11 (158563993521760) box19941_8_gram159 box19941_8_gram170
private theorem box19941_8_gram158_checked : box19941_8_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram157_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram158_run box19941_8_gram158_left_eq box19941_8_gram158_right_eq box19941_8_gram159_checked box19941_8_gram170_checked

private def box19941_8_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram157_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_8_gram179_run0 : Option (Grid 12) := box19941_8_gram179_run0Rows.map Grid.ofRows
private theorem box19941_8_gram179_run0_eq : (box19941_8_gram157_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_8_gram179_run0 := by decide +kernel

private theorem box19941_8_gram179_run : box19941_8_gram157_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_8_gram179_run0 :=
  box19941_8_gram179_run0_eq

def box19941_8_gram179 : Tree 12 := .close 2 0xb253b231
private theorem box19941_8_gram179_checked : box19941_8_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram157_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram179_run (by decide +kernel)

def box19941_8_gram157 : Tree 12 := .split 0 0x0 3 11 (-64791291125861) box19941_8_gram158 box19941_8_gram179
private theorem box19941_8_gram157_checked : box19941_8_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram119_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram157_run box19941_8_gram157_left_eq box19941_8_gram157_right_eq box19941_8_gram158_checked box19941_8_gram179_checked

def box19941_8_gram119 : Tree 12 := .split 0 0x0 4 11 (111677642323810) box19941_8_gram120 box19941_8_gram157
theorem box19941_8_gram119_checked : box19941_8_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram119_run box19941_8_gram119_left_eq box19941_8_gram119_right_eq box19941_8_gram120_checked box19941_8_gram157_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
