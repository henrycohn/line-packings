module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

/-! # Gram checks for row 30129 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041))).map Grid.toRows)
private def box30129_13_gram119_run0 : Option (Grid 12) := box30129_13_gram119_run0Rows.map Grid.ofRows
private theorem box30129_13_gram119_run0_eq : (box30129_13_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041)) = box30129_13_gram119_run0 := by decide +kernel

private theorem box30129_13_gram119_run : box30129_13_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041) = box30129_13_gram119_run0 :=
  box30129_13_gram119_run0_eq

private def box30129_13_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram119_run0 0 0 2 8 (-140003622414219) false).map Grid.toRows)
private def box30129_13_gram119_left : Option (Grid 12) := box30129_13_gram119_leftRows.map Grid.ofRows
private theorem box30129_13_gram119_left_eq : splitChild? row30129Orientation.signs box30129_13_gram119_run0 0 0 2 8 (-140003622414219) false = box30129_13_gram119_left := by decide +kernel

private def box30129_13_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram119_run0 0 0 2 8 (-140003622414219) true).map Grid.toRows)
private def box30129_13_gram119_right : Option (Grid 12) := box30129_13_gram119_rightRows.map Grid.ofRows
private theorem box30129_13_gram119_right_eq : splitChild? row30129Orientation.signs box30129_13_gram119_run0 0 0 2 8 (-140003622414219) true = box30129_13_gram119_right := by decide +kernel

private theorem box30129_13_gram120_run : box30129_13_gram119_left.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram119_left :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram119_left

private def box30129_13_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram119_left 0 0 5 8 (-86565624506368) false).map Grid.toRows)
private def box30129_13_gram120_left : Option (Grid 12) := box30129_13_gram120_leftRows.map Grid.ofRows
private theorem box30129_13_gram120_left_eq : splitChild? row30129Orientation.signs box30129_13_gram119_left 0 0 5 8 (-86565624506368) false = box30129_13_gram120_left := by decide +kernel

private def box30129_13_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram119_left 0 0 5 8 (-86565624506368) true).map Grid.toRows)
private def box30129_13_gram120_right : Option (Grid 12) := box30129_13_gram120_rightRows.map Grid.ofRows
private theorem box30129_13_gram120_right_eq : splitChild? row30129Orientation.signs box30129_13_gram119_left 0 0 5 8 (-86565624506368) true = box30129_13_gram120_right := by decide +kernel

private def box30129_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram120_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_13_gram121_run0 : Option (Grid 12) := box30129_13_gram121_run0Rows.map Grid.ofRows
private theorem box30129_13_gram121_run0_eq : (box30129_13_gram120_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_13_gram121_run0 := by decide +kernel

private theorem box30129_13_gram121_run : box30129_13_gram120_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_13_gram121_run0 :=
  box30129_13_gram121_run0_eq

def box30129_13_gram121 : Tree 12 := .close 1 0x8054
private theorem box30129_13_gram121_checked : box30129_13_gram121.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram120_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram121_run (by decide +kernel)

private theorem box30129_13_gram122_run : box30129_13_gram120_right.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram120_right :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram120_right

private def box30129_13_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram120_right 0 0 4 5 (159974496944795) false).map Grid.toRows)
private def box30129_13_gram122_left : Option (Grid 12) := box30129_13_gram122_leftRows.map Grid.ofRows
private theorem box30129_13_gram122_left_eq : splitChild? row30129Orientation.signs box30129_13_gram120_right 0 0 4 5 (159974496944795) false = box30129_13_gram122_left := by decide +kernel

private def box30129_13_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram120_right 0 0 4 5 (159974496944795) true).map Grid.toRows)
private def box30129_13_gram122_right : Option (Grid 12) := box30129_13_gram122_rightRows.map Grid.ofRows
private theorem box30129_13_gram122_right_eq : splitChild? row30129Orientation.signs box30129_13_gram120_right 0 0 4 5 (159974496944795) true = box30129_13_gram122_right := by decide +kernel

private theorem box30129_13_gram123_run : box30129_13_gram122_left.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram122_left :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram122_left

private def box30129_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram122_left 0 0 2 8 (-174481804124896) false).map Grid.toRows)
private def box30129_13_gram123_left : Option (Grid 12) := box30129_13_gram123_leftRows.map Grid.ofRows
private theorem box30129_13_gram123_left_eq : splitChild? row30129Orientation.signs box30129_13_gram122_left 0 0 2 8 (-174481804124896) false = box30129_13_gram123_left := by decide +kernel

private def box30129_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram122_left 0 0 2 8 (-174481804124896) true).map Grid.toRows)
private def box30129_13_gram123_right : Option (Grid 12) := box30129_13_gram123_rightRows.map Grid.ofRows
private theorem box30129_13_gram123_right_eq : splitChild? row30129Orientation.signs box30129_13_gram122_left 0 0 2 8 (-174481804124896) true = box30129_13_gram123_right := by decide +kernel

private def box30129_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram123_left.bind (run row30129Orientation.signs 1 0x8562))).map Grid.toRows)
private def box30129_13_gram124_run0 : Option (Grid 12) := box30129_13_gram124_run0Rows.map Grid.ofRows
private theorem box30129_13_gram124_run0_eq : (box30129_13_gram123_left.bind (run row30129Orientation.signs 1 0x8562)) = box30129_13_gram124_run0 := by decide +kernel

private theorem box30129_13_gram124_run : box30129_13_gram123_left.bind (run row30129Orientation.signs 1 0x8562) = box30129_13_gram124_run0 :=
  box30129_13_gram124_run0_eq

private def box30129_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram124_run0 0 0 4 5 (138592707811007) false).map Grid.toRows)
private def box30129_13_gram124_left : Option (Grid 12) := box30129_13_gram124_leftRows.map Grid.ofRows
private theorem box30129_13_gram124_left_eq : splitChild? row30129Orientation.signs box30129_13_gram124_run0 0 0 4 5 (138592707811007) false = box30129_13_gram124_left := by decide +kernel

private def box30129_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram124_run0 0 0 4 5 (138592707811007) true).map Grid.toRows)
private def box30129_13_gram124_right : Option (Grid 12) := box30129_13_gram124_rightRows.map Grid.ofRows
private theorem box30129_13_gram124_right_eq : splitChild? row30129Orientation.signs box30129_13_gram124_run0 0 0 4 5 (138592707811007) true = box30129_13_gram124_right := by decide +kernel

private theorem box30129_13_gram125_run : box30129_13_gram124_left.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram124_left :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram124_left

private def box30129_13_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram124_left 0 0 5 8 (-67759224896781) false).map Grid.toRows)
private def box30129_13_gram125_left : Option (Grid 12) := box30129_13_gram125_leftRows.map Grid.ofRows
private theorem box30129_13_gram125_left_eq : splitChild? row30129Orientation.signs box30129_13_gram124_left 0 0 5 8 (-67759224896781) false = box30129_13_gram125_left := by decide +kernel

private def box30129_13_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram124_left 0 0 5 8 (-67759224896781) true).map Grid.toRows)
private def box30129_13_gram125_right : Option (Grid 12) := box30129_13_gram125_rightRows.map Grid.ofRows
private theorem box30129_13_gram125_right_eq : splitChild? row30129Orientation.signs box30129_13_gram124_left 0 0 5 8 (-67759224896781) true = box30129_13_gram125_right := by decide +kernel

private def box30129_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram125_left.bind (run row30129Orientation.signs 3 0x865265828652))).map Grid.toRows)
private def box30129_13_gram126_run0 : Option (Grid 12) := box30129_13_gram126_run0Rows.map Grid.ofRows
private theorem box30129_13_gram126_run0_eq : (box30129_13_gram125_left.bind (run row30129Orientation.signs 3 0x865265828652)) = box30129_13_gram126_run0 := by decide +kernel

private theorem box30129_13_gram126_run : box30129_13_gram125_left.bind (run row30129Orientation.signs 3 0x865265828652) = box30129_13_gram126_run0 :=
  box30129_13_gram126_run0_eq

private def box30129_13_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram126_run0 0 0 2 8 (-191720894980235) false).map Grid.toRows)
private def box30129_13_gram126_left : Option (Grid 12) := box30129_13_gram126_leftRows.map Grid.ofRows
private theorem box30129_13_gram126_left_eq : splitChild? row30129Orientation.signs box30129_13_gram126_run0 0 0 2 8 (-191720894980235) false = box30129_13_gram126_left := by decide +kernel

private def box30129_13_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram126_run0 0 0 2 8 (-191720894980235) true).map Grid.toRows)
private def box30129_13_gram126_right : Option (Grid 12) := box30129_13_gram126_rightRows.map Grid.ofRows
private theorem box30129_13_gram126_right_eq : splitChild? row30129Orientation.signs box30129_13_gram126_run0 0 0 2 8 (-191720894980235) true = box30129_13_gram126_right := by decide +kernel

private def box30129_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram126_left.bind (run row30129Orientation.signs 5 0x865265b886b565828562))).map Grid.toRows)
private def box30129_13_gram127_run0 : Option (Grid 12) := box30129_13_gram127_run0Rows.map Grid.ofRows
private theorem box30129_13_gram127_run0_eq : (box30129_13_gram126_left.bind (run row30129Orientation.signs 5 0x865265b886b565828562)) = box30129_13_gram127_run0 := by decide +kernel

private theorem box30129_13_gram127_run : box30129_13_gram126_left.bind (run row30129Orientation.signs 5 0x865265b886b565828562) = box30129_13_gram127_run0 :=
  box30129_13_gram127_run0_eq

def box30129_13_gram127 : Tree 12 := .close 5 0x865265b886b565828562
private theorem box30129_13_gram127_checked : box30129_13_gram127.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram126_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram127_run (by decide +kernel)

private def box30129_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram126_right.bind (run row30129Orientation.signs 4 0x865265b886b56582))).map Grid.toRows)
private def box30129_13_gram128_run0 : Option (Grid 12) := box30129_13_gram128_run0Rows.map Grid.ofRows
private theorem box30129_13_gram128_run0_eq : (box30129_13_gram126_right.bind (run row30129Orientation.signs 4 0x865265b886b56582)) = box30129_13_gram128_run0 := by decide +kernel

private theorem box30129_13_gram128_run : box30129_13_gram126_right.bind (run row30129Orientation.signs 4 0x865265b886b56582) = box30129_13_gram128_run0 :=
  box30129_13_gram128_run0_eq

def box30129_13_gram128 : Tree 12 := .close 4 0x865265b886b56582
private theorem box30129_13_gram128_checked : box30129_13_gram128.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram126_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram128_run (by decide +kernel)

def box30129_13_gram126 : Tree 12 := .split 3 0x865265828652 2 8 (-191720894980235) box30129_13_gram127 box30129_13_gram128
private theorem box30129_13_gram126_checked : box30129_13_gram126.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram125_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram126_run box30129_13_gram126_left_eq box30129_13_gram126_right_eq box30129_13_gram127_checked box30129_13_gram128_checked

private def box30129_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram125_right.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_13_gram129_run0 : Option (Grid 12) := box30129_13_gram129_run0Rows.map Grid.ofRows
private theorem box30129_13_gram129_run0_eq : (box30129_13_gram125_right.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_13_gram129_run0 := by decide +kernel

private theorem box30129_13_gram129_run : box30129_13_gram125_right.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_13_gram129_run0 :=
  box30129_13_gram129_run0_eq

def box30129_13_gram129 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_13_gram129_checked : box30129_13_gram129.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram125_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram129_run (by decide +kernel)

def box30129_13_gram125 : Tree 12 := .split 0 0x0 5 8 (-67759224896781) box30129_13_gram126 box30129_13_gram129
private theorem box30129_13_gram125_checked : box30129_13_gram125.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram124_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram125_run box30129_13_gram125_left_eq box30129_13_gram125_right_eq box30129_13_gram126_checked box30129_13_gram129_checked

private theorem box30129_13_gram130_run : box30129_13_gram124_right.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram124_right :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram124_right

private def box30129_13_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram124_right 0 0 5 8 (-67759224896781) false).map Grid.toRows)
private def box30129_13_gram130_left : Option (Grid 12) := box30129_13_gram130_leftRows.map Grid.ofRows
private theorem box30129_13_gram130_left_eq : splitChild? row30129Orientation.signs box30129_13_gram124_right 0 0 5 8 (-67759224896781) false = box30129_13_gram130_left := by decide +kernel

private def box30129_13_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram124_right 0 0 5 8 (-67759224896781) true).map Grid.toRows)
private def box30129_13_gram130_right : Option (Grid 12) := box30129_13_gram130_rightRows.map Grid.ofRows
private theorem box30129_13_gram130_right_eq : splitChild? row30129Orientation.signs box30129_13_gram124_right 0 0 5 8 (-67759224896781) true = box30129_13_gram130_right := by decide +kernel

private def box30129_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram130_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_13_gram131_run0 : Option (Grid 12) := box30129_13_gram131_run0Rows.map Grid.ofRows
private theorem box30129_13_gram131_run0_eq : (box30129_13_gram130_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_13_gram131_run0 := by decide +kernel

private theorem box30129_13_gram131_run : box30129_13_gram130_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_13_gram131_run0 :=
  box30129_13_gram131_run0_eq

def box30129_13_gram131 : Tree 12 := .close 1 0x8054
private theorem box30129_13_gram131_checked : box30129_13_gram131.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram130_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram131_run (by decide +kernel)

private def box30129_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram130_right.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_13_gram132_run0 : Option (Grid 12) := box30129_13_gram132_run0Rows.map Grid.ofRows
private theorem box30129_13_gram132_run0_eq : (box30129_13_gram130_right.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_13_gram132_run0 := by decide +kernel

private theorem box30129_13_gram132_run : box30129_13_gram130_right.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_13_gram132_run0 :=
  box30129_13_gram132_run0_eq

def box30129_13_gram132 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_13_gram132_checked : box30129_13_gram132.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram130_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram132_run (by decide +kernel)

def box30129_13_gram130 : Tree 12 := .split 0 0x0 5 8 (-67759224896781) box30129_13_gram131 box30129_13_gram132
private theorem box30129_13_gram130_checked : box30129_13_gram130.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram124_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram130_run box30129_13_gram130_left_eq box30129_13_gram130_right_eq box30129_13_gram131_checked box30129_13_gram132_checked

def box30129_13_gram124 : Tree 12 := .split 1 0x8562 4 5 (138592707811007) box30129_13_gram125 box30129_13_gram130
private theorem box30129_13_gram124_checked : box30129_13_gram124.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram123_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram124_run box30129_13_gram124_left_eq box30129_13_gram124_right_eq box30129_13_gram125_checked box30129_13_gram130_checked

private def box30129_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram123_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_13_gram133_run0 : Option (Grid 12) := box30129_13_gram133_run0Rows.map Grid.ofRows
private theorem box30129_13_gram133_run0_eq : (box30129_13_gram123_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_13_gram133_run0 := by decide +kernel

private theorem box30129_13_gram133_run : box30129_13_gram123_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_13_gram133_run0 :=
  box30129_13_gram133_run0_eq

private def box30129_13_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram133_run0 0 0 5 8 (-57123958304348) false).map Grid.toRows)
private def box30129_13_gram133_left : Option (Grid 12) := box30129_13_gram133_leftRows.map Grid.ofRows
private theorem box30129_13_gram133_left_eq : splitChild? row30129Orientation.signs box30129_13_gram133_run0 0 0 5 8 (-57123958304348) false = box30129_13_gram133_left := by decide +kernel

private def box30129_13_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram133_run0 0 0 5 8 (-57123958304348) true).map Grid.toRows)
private def box30129_13_gram133_right : Option (Grid 12) := box30129_13_gram133_rightRows.map Grid.ofRows
private theorem box30129_13_gram133_right_eq : splitChild? row30129Orientation.signs box30129_13_gram133_run0 0 0 5 8 (-57123958304348) true = box30129_13_gram133_right := by decide +kernel

private def box30129_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram133_left.bind (run row30129Orientation.signs 4 0x86b5b485b2856582))).map Grid.toRows)
private def box30129_13_gram134_run0 : Option (Grid 12) := box30129_13_gram134_run0Rows.map Grid.ofRows
private theorem box30129_13_gram134_run0_eq : (box30129_13_gram133_left.bind (run row30129Orientation.signs 4 0x86b5b485b2856582)) = box30129_13_gram134_run0 := by decide +kernel

private theorem box30129_13_gram134_run : box30129_13_gram133_left.bind (run row30129Orientation.signs 4 0x86b5b485b2856582) = box30129_13_gram134_run0 :=
  box30129_13_gram134_run0_eq

private def box30129_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram134_run0 0 0 4 5 (138592707811007) false).map Grid.toRows)
private def box30129_13_gram134_left : Option (Grid 12) := box30129_13_gram134_leftRows.map Grid.ofRows
private theorem box30129_13_gram134_left_eq : splitChild? row30129Orientation.signs box30129_13_gram134_run0 0 0 4 5 (138592707811007) false = box30129_13_gram134_left := by decide +kernel

private def box30129_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram134_run0 0 0 4 5 (138592707811007) true).map Grid.toRows)
private def box30129_13_gram134_right : Option (Grid 12) := box30129_13_gram134_rightRows.map Grid.ofRows
private theorem box30129_13_gram134_right_eq : splitChild? row30129Orientation.signs box30129_13_gram134_run0 0 0 4 5 (138592707811007) true = box30129_13_gram134_right := by decide +kernel

private def box30129_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram134_left.bind (run row30129Orientation.signs 26 0x40515042425164b886b52194658242b886b5b2656582865286b56582865286b5658286b56582865286b56582865286b591546582))).map Grid.toRows)
private def box30129_13_gram135_run0 : Option (Grid 12) := box30129_13_gram135_run0Rows.map Grid.ofRows
private theorem box30129_13_gram135_run0_eq : (box30129_13_gram134_left.bind (run row30129Orientation.signs 26 0x40515042425164b886b52194658242b886b5b2656582865286b56582865286b5658286b56582865286b56582865286b591546582)) = box30129_13_gram135_run0 := by decide +kernel

private theorem box30129_13_gram135_run : box30129_13_gram134_left.bind (run row30129Orientation.signs 26 0x40515042425164b886b52194658242b886b5b2656582865286b56582865286b5658286b56582865286b56582865286b591546582) = box30129_13_gram135_run0 :=
  box30129_13_gram135_run0_eq

private def box30129_13_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram135_run0 0 0 2 8 (-157242713269558) false).map Grid.toRows)
private def box30129_13_gram135_left : Option (Grid 12) := box30129_13_gram135_leftRows.map Grid.ofRows
private theorem box30129_13_gram135_left_eq : splitChild? row30129Orientation.signs box30129_13_gram135_run0 0 0 2 8 (-157242713269558) false = box30129_13_gram135_left := by decide +kernel

private def box30129_13_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram135_run0 0 0 2 8 (-157242713269558) true).map Grid.toRows)
private def box30129_13_gram135_right : Option (Grid 12) := box30129_13_gram135_rightRows.map Grid.ofRows
private theorem box30129_13_gram135_right_eq : splitChild? row30129Orientation.signs box30129_13_gram135_run0 0 0 2 8 (-157242713269558) true = box30129_13_gram135_right := by decide +kernel

private def box30129_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram135_left.bind (run row30129Orientation.signs 9 0x54b9b58686b5b4856582856286b565828652))).map Grid.toRows)
private def box30129_13_gram136_run0 : Option (Grid 12) := box30129_13_gram136_run0Rows.map Grid.ofRows
private theorem box30129_13_gram136_run0_eq : (box30129_13_gram135_left.bind (run row30129Orientation.signs 9 0x54b9b58686b5b4856582856286b565828652)) = box30129_13_gram136_run0 := by decide +kernel

private theorem box30129_13_gram136_run : box30129_13_gram135_left.bind (run row30129Orientation.signs 9 0x54b9b58686b5b4856582856286b565828652) = box30129_13_gram136_run0 :=
  box30129_13_gram136_run0_eq

def box30129_13_gram136 : Tree 12 := .close 9 0x54b9b58686b5b4856582856286b565828652
private theorem box30129_13_gram136_checked : box30129_13_gram136.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram135_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram136_run (by decide +kernel)

private def box30129_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram135_right.bind (run row30129Orientation.signs 27 0xb195b165b194b564915461546582865254616451612064b886b521546054658240628652504264b842b886b56485b285b26560546582))).map Grid.toRows)
private def box30129_13_gram137_run0 : Option (Grid 12) := box30129_13_gram137_run0Rows.map Grid.ofRows
private theorem box30129_13_gram137_run0_eq : (box30129_13_gram135_right.bind (run row30129Orientation.signs 27 0xb195b165b194b564915461546582865254616451612064b886b521546054658240628652504264b842b886b56485b285b26560546582)) = box30129_13_gram137_run0 := by decide +kernel

private theorem box30129_13_gram137_run : box30129_13_gram135_right.bind (run row30129Orientation.signs 27 0xb195b165b194b564915461546582865254616451612064b886b521546054658240628652504264b842b886b56485b285b26560546582) = box30129_13_gram137_run0 :=
  box30129_13_gram137_run0_eq

def box30129_13_gram137 : Tree 12 := .close 27 0xb195b165b194b564915461546582865254616451612064b886b521546054658240628652504264b842b886b56485b285b26560546582
private theorem box30129_13_gram137_checked : box30129_13_gram137.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram135_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram137_run (by decide +kernel)

def box30129_13_gram135 : Tree 12 := .split 26 0x40515042425164b886b52194658242b886b5b2656582865286b56582865286b5658286b56582865286b56582865286b591546582 2 8 (-157242713269558) box30129_13_gram136 box30129_13_gram137
private theorem box30129_13_gram135_checked : box30129_13_gram135.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram134_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram135_run box30129_13_gram135_left_eq box30129_13_gram135_right_eq box30129_13_gram136_checked box30129_13_gram137_checked

private def box30129_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram134_right.bind (run row30129Orientation.signs 19 0x64b886b56582865286b56582865286b5658286b581b5b594b485b19481949854915465828652))).map Grid.toRows)
private def box30129_13_gram138_run0 : Option (Grid 12) := box30129_13_gram138_run0Rows.map Grid.ofRows
private theorem box30129_13_gram138_run0_eq : (box30129_13_gram134_right.bind (run row30129Orientation.signs 19 0x64b886b56582865286b56582865286b5658286b581b5b594b485b19481949854915465828652)) = box30129_13_gram138_run0 := by decide +kernel

private theorem box30129_13_gram138_run : box30129_13_gram134_right.bind (run row30129Orientation.signs 19 0x64b886b56582865286b56582865286b5658286b581b5b594b485b19481949854915465828652) = box30129_13_gram138_run0 :=
  box30129_13_gram138_run0_eq

private def box30129_13_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram138_run0 0 0 2 8 (-157242713269558) false).map Grid.toRows)
private def box30129_13_gram138_left : Option (Grid 12) := box30129_13_gram138_leftRows.map Grid.ofRows
private theorem box30129_13_gram138_left_eq : splitChild? row30129Orientation.signs box30129_13_gram138_run0 0 0 2 8 (-157242713269558) false = box30129_13_gram138_left := by decide +kernel

private def box30129_13_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram138_run0 0 0 2 8 (-157242713269558) true).map Grid.toRows)
private def box30129_13_gram138_right : Option (Grid 12) := box30129_13_gram138_rightRows.map Grid.ofRows
private theorem box30129_13_gram138_right_eq : splitChild? row30129Orientation.signs box30129_13_gram138_run0 0 0 2 8 (-157242713269558) true = box30129_13_gram138_right := by decide +kernel

private def box30129_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram138_left.bind (run row30129Orientation.signs 2 0x80548562))).map Grid.toRows)
private def box30129_13_gram139_run0 : Option (Grid 12) := box30129_13_gram139_run0Rows.map Grid.ofRows
private theorem box30129_13_gram139_run0_eq : (box30129_13_gram138_left.bind (run row30129Orientation.signs 2 0x80548562)) = box30129_13_gram139_run0 := by decide +kernel

private theorem box30129_13_gram139_run : box30129_13_gram138_left.bind (run row30129Orientation.signs 2 0x80548562) = box30129_13_gram139_run0 :=
  box30129_13_gram139_run0_eq

def box30129_13_gram139 : Tree 12 := .close 2 0x80548562
private theorem box30129_13_gram139_checked : box30129_13_gram139.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram138_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram139_run (by decide +kernel)

private def box30129_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram138_right.bind (run row30129Orientation.signs 16 0x81b661b5b165b1948164615461526451619886b561b496849682658286526152))).map Grid.toRows)
private def box30129_13_gram140_run0 : Option (Grid 12) := box30129_13_gram140_run0Rows.map Grid.ofRows
private theorem box30129_13_gram140_run0_eq : (box30129_13_gram138_right.bind (run row30129Orientation.signs 16 0x81b661b5b165b1948164615461526451619886b561b496849682658286526152)) = box30129_13_gram140_run0 := by decide +kernel

private theorem box30129_13_gram140_run : box30129_13_gram138_right.bind (run row30129Orientation.signs 16 0x81b661b5b165b1948164615461526451619886b561b496849682658286526152) = box30129_13_gram140_run0 :=
  box30129_13_gram140_run0_eq

def box30129_13_gram140 : Tree 12 := .close 16 0x81b661b5b165b1948164615461526451619886b561b496849682658286526152
private theorem box30129_13_gram140_checked : box30129_13_gram140.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram138_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram140_run (by decide +kernel)

def box30129_13_gram138 : Tree 12 := .split 19 0x64b886b56582865286b56582865286b5658286b581b5b594b485b19481949854915465828652 2 8 (-157242713269558) box30129_13_gram139 box30129_13_gram140
private theorem box30129_13_gram138_checked : box30129_13_gram138.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram134_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram138_run box30129_13_gram138_left_eq box30129_13_gram138_right_eq box30129_13_gram139_checked box30129_13_gram140_checked

def box30129_13_gram134 : Tree 12 := .split 4 0x86b5b485b2856582 4 5 (138592707811007) box30129_13_gram135 box30129_13_gram138
private theorem box30129_13_gram134_checked : box30129_13_gram134.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram133_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram134_run box30129_13_gram134_left_eq box30129_13_gram134_right_eq box30129_13_gram135_checked box30129_13_gram138_checked

private def box30129_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram133_right.bind (run row30129Orientation.signs 4 0x856265b886b58652))).map Grid.toRows)
private def box30129_13_gram141_run0 : Option (Grid 12) := box30129_13_gram141_run0Rows.map Grid.ofRows
private theorem box30129_13_gram141_run0_eq : (box30129_13_gram133_right.bind (run row30129Orientation.signs 4 0x856265b886b58652)) = box30129_13_gram141_run0 := by decide +kernel

private theorem box30129_13_gram141_run : box30129_13_gram133_right.bind (run row30129Orientation.signs 4 0x856265b886b58652) = box30129_13_gram141_run0 :=
  box30129_13_gram141_run0_eq

def box30129_13_gram141 : Tree 12 := .close 4 0x856265b886b58652
private theorem box30129_13_gram141_checked : box30129_13_gram141.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram133_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram141_run (by decide +kernel)

def box30129_13_gram133 : Tree 12 := .split 2 0x65828652 5 8 (-57123958304348) box30129_13_gram134 box30129_13_gram141
private theorem box30129_13_gram133_checked : box30129_13_gram133.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram123_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram133_run box30129_13_gram133_left_eq box30129_13_gram133_right_eq box30129_13_gram134_checked box30129_13_gram141_checked

def box30129_13_gram123 : Tree 12 := .split 0 0x0 2 8 (-174481804124896) box30129_13_gram124 box30129_13_gram133
private theorem box30129_13_gram123_checked : box30129_13_gram123.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram122_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram123_run box30129_13_gram123_left_eq box30129_13_gram123_right_eq box30129_13_gram124_checked box30129_13_gram133_checked

private theorem box30129_13_gram142_run : box30129_13_gram122_right.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram122_right :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram122_right

private def box30129_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram122_right 0 0 2 8 (-174481804124896) false).map Grid.toRows)
private def box30129_13_gram142_left : Option (Grid 12) := box30129_13_gram142_leftRows.map Grid.ofRows
private theorem box30129_13_gram142_left_eq : splitChild? row30129Orientation.signs box30129_13_gram122_right 0 0 2 8 (-174481804124896) false = box30129_13_gram142_left := by decide +kernel

private def box30129_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram122_right 0 0 2 8 (-174481804124896) true).map Grid.toRows)
private def box30129_13_gram142_right : Option (Grid 12) := box30129_13_gram142_rightRows.map Grid.ofRows
private theorem box30129_13_gram142_right_eq : splitChild? row30129Orientation.signs box30129_13_gram122_right 0 0 2 8 (-174481804124896) true = box30129_13_gram142_right := by decide +kernel

private def box30129_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram142_left.bind (run row30129Orientation.signs 2 0x80548562))).map Grid.toRows)
private def box30129_13_gram143_run0 : Option (Grid 12) := box30129_13_gram143_run0Rows.map Grid.ofRows
private theorem box30129_13_gram143_run0_eq : (box30129_13_gram142_left.bind (run row30129Orientation.signs 2 0x80548562)) = box30129_13_gram143_run0 := by decide +kernel

private theorem box30129_13_gram143_run : box30129_13_gram142_left.bind (run row30129Orientation.signs 2 0x80548562) = box30129_13_gram143_run0 :=
  box30129_13_gram143_run0_eq

def box30129_13_gram143 : Tree 12 := .close 2 0x80548562
private theorem box30129_13_gram143_checked : box30129_13_gram143.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram142_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram143_run (by decide +kernel)

private def box30129_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram142_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_13_gram144_run0 : Option (Grid 12) := box30129_13_gram144_run0Rows.map Grid.ofRows
private theorem box30129_13_gram144_run0_eq : (box30129_13_gram142_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_13_gram144_run0 := by decide +kernel

private theorem box30129_13_gram144_run : box30129_13_gram142_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_13_gram144_run0 :=
  box30129_13_gram144_run0_eq

private def box30129_13_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram144_run0 0 0 5 8 (-57123958304348) false).map Grid.toRows)
private def box30129_13_gram144_left : Option (Grid 12) := box30129_13_gram144_leftRows.map Grid.ofRows
private theorem box30129_13_gram144_left_eq : splitChild? row30129Orientation.signs box30129_13_gram144_run0 0 0 5 8 (-57123958304348) false = box30129_13_gram144_left := by decide +kernel

private def box30129_13_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram144_run0 0 0 5 8 (-57123958304348) true).map Grid.toRows)
private def box30129_13_gram144_right : Option (Grid 12) := box30129_13_gram144_rightRows.map Grid.ofRows
private theorem box30129_13_gram144_right_eq : splitChild? row30129Orientation.signs box30129_13_gram144_run0 0 0 5 8 (-57123958304348) true = box30129_13_gram144_right := by decide +kernel

private def box30129_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram144_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_13_gram145_run0 : Option (Grid 12) := box30129_13_gram145_run0Rows.map Grid.ofRows
private theorem box30129_13_gram145_run0_eq : (box30129_13_gram144_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_13_gram145_run0 := by decide +kernel

private theorem box30129_13_gram145_run : box30129_13_gram144_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_13_gram145_run0 :=
  box30129_13_gram145_run0_eq

def box30129_13_gram145 : Tree 12 := .close 1 0x8054
private theorem box30129_13_gram145_checked : box30129_13_gram145.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram144_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram145_run (by decide +kernel)

private def box30129_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram144_right.bind (run row30129Orientation.signs 4 0x856265b886b58652))).map Grid.toRows)
private def box30129_13_gram146_run0 : Option (Grid 12) := box30129_13_gram146_run0Rows.map Grid.ofRows
private theorem box30129_13_gram146_run0_eq : (box30129_13_gram144_right.bind (run row30129Orientation.signs 4 0x856265b886b58652)) = box30129_13_gram146_run0 := by decide +kernel

private theorem box30129_13_gram146_run : box30129_13_gram144_right.bind (run row30129Orientation.signs 4 0x856265b886b58652) = box30129_13_gram146_run0 :=
  box30129_13_gram146_run0_eq

def box30129_13_gram146 : Tree 12 := .close 4 0x856265b886b58652
private theorem box30129_13_gram146_checked : box30129_13_gram146.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram144_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram146_run (by decide +kernel)

def box30129_13_gram144 : Tree 12 := .split 2 0x65828652 5 8 (-57123958304348) box30129_13_gram145 box30129_13_gram146
private theorem box30129_13_gram144_checked : box30129_13_gram144.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram142_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram144_run box30129_13_gram144_left_eq box30129_13_gram144_right_eq box30129_13_gram145_checked box30129_13_gram146_checked

def box30129_13_gram142 : Tree 12 := .split 0 0x0 2 8 (-174481804124896) box30129_13_gram143 box30129_13_gram144
private theorem box30129_13_gram142_checked : box30129_13_gram142.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram122_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram142_run box30129_13_gram142_left_eq box30129_13_gram142_right_eq box30129_13_gram143_checked box30129_13_gram144_checked

def box30129_13_gram122 : Tree 12 := .split 0 0x0 4 5 (159974496944795) box30129_13_gram123 box30129_13_gram142
private theorem box30129_13_gram122_checked : box30129_13_gram122.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram120_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram122_run box30129_13_gram122_left_eq box30129_13_gram122_right_eq box30129_13_gram123_checked box30129_13_gram142_checked

def box30129_13_gram120 : Tree 12 := .split 0 0x0 5 8 (-86565624506368) box30129_13_gram121 box30129_13_gram122
private theorem box30129_13_gram120_checked : box30129_13_gram120.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram119_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram120_run box30129_13_gram120_left_eq box30129_13_gram120_right_eq box30129_13_gram121_checked box30129_13_gram122_checked

private theorem box30129_13_gram147_run : box30129_13_gram119_right.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram119_right :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram119_right

private def box30129_13_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram119_right 0 0 5 8 (-86565624506368) false).map Grid.toRows)
private def box30129_13_gram147_left : Option (Grid 12) := box30129_13_gram147_leftRows.map Grid.ofRows
private theorem box30129_13_gram147_left_eq : splitChild? row30129Orientation.signs box30129_13_gram119_right 0 0 5 8 (-86565624506368) false = box30129_13_gram147_left := by decide +kernel

private def box30129_13_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram119_right 0 0 5 8 (-86565624506368) true).map Grid.toRows)
private def box30129_13_gram147_right : Option (Grid 12) := box30129_13_gram147_rightRows.map Grid.ofRows
private theorem box30129_13_gram147_right_eq : splitChild? row30129Orientation.signs box30129_13_gram119_right 0 0 5 8 (-86565624506368) true = box30129_13_gram147_right := by decide +kernel

private def box30129_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram147_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_13_gram148_run0 : Option (Grid 12) := box30129_13_gram148_run0Rows.map Grid.ofRows
private theorem box30129_13_gram148_run0_eq : (box30129_13_gram147_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_13_gram148_run0 := by decide +kernel

private theorem box30129_13_gram148_run : box30129_13_gram147_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_13_gram148_run0 :=
  box30129_13_gram148_run0_eq

def box30129_13_gram148 : Tree 12 := .close 1 0x8054
private theorem box30129_13_gram148_checked : box30129_13_gram148.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram147_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram148_run (by decide +kernel)

private theorem box30129_13_gram149_run : box30129_13_gram147_right.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram147_right :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram147_right

private def box30129_13_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram147_right 0 0 4 5 (159974496944795) false).map Grid.toRows)
private def box30129_13_gram149_left : Option (Grid 12) := box30129_13_gram149_leftRows.map Grid.ofRows
private theorem box30129_13_gram149_left_eq : splitChild? row30129Orientation.signs box30129_13_gram147_right 0 0 4 5 (159974496944795) false = box30129_13_gram149_left := by decide +kernel

private def box30129_13_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram147_right 0 0 4 5 (159974496944795) true).map Grid.toRows)
private def box30129_13_gram149_right : Option (Grid 12) := box30129_13_gram149_rightRows.map Grid.ofRows
private theorem box30129_13_gram149_right_eq : splitChild? row30129Orientation.signs box30129_13_gram147_right 0 0 4 5 (159974496944795) true = box30129_13_gram149_right := by decide +kernel

private def box30129_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram149_left.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_13_gram150_run0 : Option (Grid 12) := box30129_13_gram150_run0Rows.map Grid.ofRows
private theorem box30129_13_gram150_run0_eq : (box30129_13_gram149_left.bind (run row30129Orientation.signs 1 0x9154)) = box30129_13_gram150_run0 := by decide +kernel

private theorem box30129_13_gram150_run : box30129_13_gram149_left.bind (run row30129Orientation.signs 1 0x9154) = box30129_13_gram150_run0 :=
  box30129_13_gram150_run0_eq

private def box30129_13_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram150_run0 0 0 2 8 (-105525440703542) false).map Grid.toRows)
private def box30129_13_gram150_left : Option (Grid 12) := box30129_13_gram150_leftRows.map Grid.ofRows
private theorem box30129_13_gram150_left_eq : splitChild? row30129Orientation.signs box30129_13_gram150_run0 0 0 2 8 (-105525440703542) false = box30129_13_gram150_left := by decide +kernel

private def box30129_13_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram150_run0 0 0 2 8 (-105525440703542) true).map Grid.toRows)
private def box30129_13_gram150_right : Option (Grid 12) := box30129_13_gram150_rightRows.map Grid.ofRows
private theorem box30129_13_gram150_right_eq : splitChild? row30129Orientation.signs box30129_13_gram150_run0 0 0 2 8 (-105525440703542) true = box30129_13_gram150_right := by decide +kernel

private def box30129_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram150_left.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_13_gram151_run0 : Option (Grid 12) := box30129_13_gram151_run0Rows.map Grid.ofRows
private theorem box30129_13_gram151_run0_eq : (box30129_13_gram150_left.bind (run row30129Orientation.signs 1 0x8652)) = box30129_13_gram151_run0 := by decide +kernel

private theorem box30129_13_gram151_run : box30129_13_gram150_left.bind (run row30129Orientation.signs 1 0x8652) = box30129_13_gram151_run0 :=
  box30129_13_gram151_run0_eq

private def box30129_13_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram151_run0 0 0 5 8 (-57123958304348) false).map Grid.toRows)
private def box30129_13_gram151_left : Option (Grid 12) := box30129_13_gram151_leftRows.map Grid.ofRows
private theorem box30129_13_gram151_left_eq : splitChild? row30129Orientation.signs box30129_13_gram151_run0 0 0 5 8 (-57123958304348) false = box30129_13_gram151_left := by decide +kernel

private def box30129_13_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram151_run0 0 0 5 8 (-57123958304348) true).map Grid.toRows)
private def box30129_13_gram151_right : Option (Grid 12) := box30129_13_gram151_rightRows.map Grid.ofRows
private theorem box30129_13_gram151_right_eq : splitChild? row30129Orientation.signs box30129_13_gram151_run0 0 0 5 8 (-57123958304348) true = box30129_13_gram151_right := by decide +kernel

private def box30129_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram151_left.bind (run row30129Orientation.signs 24 0x64b842b886b5b2652194658242b886b5b265b2946582425142b886b5b2652194658242b886b5b265658286b56582b485))).map Grid.toRows)
private def box30129_13_gram152_run0 : Option (Grid 12) := box30129_13_gram152_run0Rows.map Grid.ofRows
private theorem box30129_13_gram152_run0_eq : (box30129_13_gram151_left.bind (run row30129Orientation.signs 24 0x64b842b886b5b2652194658242b886b5b265b2946582425142b886b5b2652194658242b886b5b265658286b56582b485)) = box30129_13_gram152_run0 := by decide +kernel

private theorem box30129_13_gram152_run : box30129_13_gram151_left.bind (run row30129Orientation.signs 24 0x64b842b886b5b2652194658242b886b5b265b2946582425142b886b5b2652194658242b886b5b265658286b56582b485) = box30129_13_gram152_run0 :=
  box30129_13_gram152_run0_eq

private def box30129_13_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram152_run0 0 0 4 5 (138592707811007) false).map Grid.toRows)
private def box30129_13_gram152_left : Option (Grid 12) := box30129_13_gram152_leftRows.map Grid.ofRows
private theorem box30129_13_gram152_left_eq : splitChild? row30129Orientation.signs box30129_13_gram152_run0 0 0 4 5 (138592707811007) false = box30129_13_gram152_left := by decide +kernel

private def box30129_13_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram152_run0 0 0 4 5 (138592707811007) true).map Grid.toRows)
private def box30129_13_gram152_right : Option (Grid 12) := box30129_13_gram152_rightRows.map Grid.ofRows
private theorem box30129_13_gram152_right_eq : splitChild? row30129Orientation.signs box30129_13_gram152_run0 0 0 4 5 (138592707811007) true = box30129_13_gram152_right := by decide +kernel

private def box30129_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram152_left.bind (run row30129Orientation.signs 5 0x4051b294915450424251))).map Grid.toRows)
private def box30129_13_gram153_run0 : Option (Grid 12) := box30129_13_gram153_run0Rows.map Grid.ofRows
private theorem box30129_13_gram153_run0_eq : (box30129_13_gram152_left.bind (run row30129Orientation.signs 5 0x4051b294915450424251)) = box30129_13_gram153_run0 := by decide +kernel

private theorem box30129_13_gram153_run : box30129_13_gram152_left.bind (run row30129Orientation.signs 5 0x4051b294915450424251) = box30129_13_gram153_run0 :=
  box30129_13_gram153_run0_eq

private def box30129_13_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram153_run0 0 0 2 8 (-122764531558881) false).map Grid.toRows)
private def box30129_13_gram153_left : Option (Grid 12) := box30129_13_gram153_leftRows.map Grid.ofRows
private theorem box30129_13_gram153_left_eq : splitChild? row30129Orientation.signs box30129_13_gram153_run0 0 0 2 8 (-122764531558881) false = box30129_13_gram153_left := by decide +kernel

private def box30129_13_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram153_run0 0 0 2 8 (-122764531558881) true).map Grid.toRows)
private def box30129_13_gram153_right : Option (Grid 12) := box30129_13_gram153_rightRows.map Grid.ofRows
private theorem box30129_13_gram153_right_eq : splitChild? row30129Orientation.signs box30129_13_gram153_run0 0 0 2 8 (-122764531558881) true = box30129_13_gram153_right := by decide +kernel

private def box30129_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram153_left.bind (run row30129Orientation.signs 13 0x406260524052504140626052504264b842b886b5b26565828652))).map Grid.toRows)
private def box30129_13_gram154_run0 : Option (Grid 12) := box30129_13_gram154_run0Rows.map Grid.ofRows
private theorem box30129_13_gram154_run0_eq : (box30129_13_gram153_left.bind (run row30129Orientation.signs 13 0x406260524052504140626052504264b842b886b5b26565828652)) = box30129_13_gram154_run0 := by decide +kernel

private theorem box30129_13_gram154_run : box30129_13_gram153_left.bind (run row30129Orientation.signs 13 0x406260524052504140626052504264b842b886b5b26565828652) = box30129_13_gram154_run0 :=
  box30129_13_gram154_run0_eq

def box30129_13_gram154 : Tree 12 := .close 13 0x406260524052504140626052504264b842b886b5b26565828652
private theorem box30129_13_gram154_checked : box30129_13_gram154.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram153_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram154_run (by decide +kernel)

private def box30129_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram153_right.bind (run row30129Orientation.signs 14 0xb510b194b05450b2b482b562b06240626052504242b8b265b2846582))).map Grid.toRows)
private def box30129_13_gram155_run0 : Option (Grid 12) := box30129_13_gram155_run0Rows.map Grid.ofRows
private theorem box30129_13_gram155_run0_eq : (box30129_13_gram153_right.bind (run row30129Orientation.signs 14 0xb510b194b05450b2b482b562b06240626052504242b8b265b2846582)) = box30129_13_gram155_run0 := by decide +kernel

private theorem box30129_13_gram155_run : box30129_13_gram153_right.bind (run row30129Orientation.signs 14 0xb510b194b05450b2b482b562b06240626052504242b8b265b2846582) = box30129_13_gram155_run0 :=
  box30129_13_gram155_run0_eq

def box30129_13_gram155 : Tree 12 := .close 14 0xb510b194b05450b2b482b562b06240626052504242b8b265b2846582
private theorem box30129_13_gram155_checked : box30129_13_gram155.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram153_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram155_run (by decide +kernel)

def box30129_13_gram153 : Tree 12 := .split 5 0x4051b294915450424251 2 8 (-122764531558881) box30129_13_gram154 box30129_13_gram155
private theorem box30129_13_gram153_checked : box30129_13_gram153.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram152_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram153_run box30129_13_gram153_left_eq box30129_13_gram153_right_eq box30129_13_gram154_checked box30129_13_gram155_checked

private def box30129_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram152_right.bind (run row30129Orientation.signs 32 0xb054b062406240526042504250b1425121b06420b120b21042b864b5b265b0546582b06240626052504250b1405142b886b564b5b265b294b0846582b0628062805250424251405142b886b5b265b594b29421546054658250424251405142b886b564b5b485b185b265b294b1948194985491542154658250424251))).map Grid.toRows)
private def box30129_13_gram156_run0 : Option (Grid 12) := box30129_13_gram156_run0Rows.map Grid.ofRows
private theorem box30129_13_gram156_run0_eq : (box30129_13_gram152_right.bind (run row30129Orientation.signs 32 0xb054b062406240526042504250b1425121b06420b120b21042b864b5b265b0546582b06240626052504250b1405142b886b564b5b265b294b0846582b0628062805250424251405142b886b5b265b594b29421546054658250424251405142b886b564b5b485b185b265b294b1948194985491542154658250424251)) = box30129_13_gram156_run0 := by decide +kernel

private def box30129_13_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram156_run0.bind (run row30129Orientation.signs 30 0xb054b062406240526042504250b1425121b06420b120b21042b864b5b265b0546582b06240626052504250b1405142b886b564b5b265b294b0846582))).map Grid.toRows)
private def box30129_13_gram156_run32 : Option (Grid 12) := box30129_13_gram156_run32Rows.map Grid.ofRows
private theorem box30129_13_gram156_run32_eq : (box30129_13_gram156_run0.bind (run row30129Orientation.signs 30 0xb054b062406240526042504250b1425121b06420b120b21042b864b5b265b0546582b06240626052504250b1405142b886b564b5b265b294b0846582)) = box30129_13_gram156_run32 := by decide +kernel

private theorem box30129_13_gram156_run : box30129_13_gram152_right.bind (run row30129Orientation.signs 62 0xb054b062406240526042504250b1425121b06420b120b21042b864b5b265b0546582b06240626052504250b1405142b886b564b5b265b294b0846582b0628062805250424251405142b886b5b265b594b29421546054658250424251405142b886b564b5b485b185b265b294b1948194985491542154658250424251) = box30129_13_gram156_run32 :=
  run_from_eq row30129Orientation.signs 32 30 0xb054b062406240526042504250b1425121b06420b120b21042b864b5b265b0546582b06240626052504250b1405142b886b564b5b265b294b0846582b0628062805250424251405142b886b5b265b594b29421546054658250424251405142b886b564b5b485b185b265b294b1948194985491542154658250424251 box30129_13_gram156_run0_eq (box30129_13_gram156_run32_eq)

def box30129_13_gram156 : Tree 12 := .close 62 0xb054b062406240526042504250b1425121b06420b120b21042b864b5b265b0546582b06240626052504250b1405142b886b564b5b265b294b0846582b0628062805250424251405142b886b5b265b594b29421546054658250424251405142b886b564b5b485b185b265b294b1948194985491542154658250424251
private theorem box30129_13_gram156_checked : box30129_13_gram156.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram152_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram156_run (by decide +kernel)

def box30129_13_gram152 : Tree 12 := .split 24 0x64b842b886b5b2652194658242b886b5b265b2946582425142b886b5b2652194658242b886b5b265658286b56582b485 4 5 (138592707811007) box30129_13_gram153 box30129_13_gram156
private theorem box30129_13_gram152_checked : box30129_13_gram152.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram151_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram152_run box30129_13_gram152_left_eq box30129_13_gram152_right_eq box30129_13_gram153_checked box30129_13_gram156_checked

private def box30129_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram151_right.bind (run row30129Orientation.signs 19 0x86b5219465828652425142b886b5b26521946582865242b886b5b2656582865286b5b2856582))).map Grid.toRows)
private def box30129_13_gram157_run0 : Option (Grid 12) := box30129_13_gram157_run0Rows.map Grid.ofRows
private theorem box30129_13_gram157_run0_eq : (box30129_13_gram151_right.bind (run row30129Orientation.signs 19 0x86b5219465828652425142b886b5b26521946582865242b886b5b2656582865286b5b2856582)) = box30129_13_gram157_run0 := by decide +kernel

private theorem box30129_13_gram157_run : box30129_13_gram151_right.bind (run row30129Orientation.signs 19 0x86b5219465828652425142b886b5b26521946582865242b886b5b2656582865286b5b2856582) = box30129_13_gram157_run0 :=
  box30129_13_gram157_run0_eq

private def box30129_13_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram157_run0 0 0 4 5 (138592707811007) false).map Grid.toRows)
private def box30129_13_gram157_left : Option (Grid 12) := box30129_13_gram157_leftRows.map Grid.ofRows
private theorem box30129_13_gram157_left_eq : splitChild? row30129Orientation.signs box30129_13_gram157_run0 0 0 4 5 (138592707811007) false = box30129_13_gram157_left := by decide +kernel

private def box30129_13_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram157_run0 0 0 4 5 (138592707811007) true).map Grid.toRows)
private def box30129_13_gram157_right : Option (Grid 12) := box30129_13_gram157_rightRows.map Grid.ofRows
private theorem box30129_13_gram157_right_eq : splitChild? row30129Orientation.signs box30129_13_gram157_run0 0 0 4 5 (138592707811007) true = box30129_13_gram157_right := by decide +kernel

private def box30129_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram157_left.bind (run row30129Orientation.signs 15 0x205150414062605464525042405164b842b886b5b2656582865250424251))).map Grid.toRows)
private def box30129_13_gram158_run0 : Option (Grid 12) := box30129_13_gram158_run0Rows.map Grid.ofRows
private theorem box30129_13_gram158_run0_eq : (box30129_13_gram157_left.bind (run row30129Orientation.signs 15 0x205150414062605464525042405164b842b886b5b2656582865250424251)) = box30129_13_gram158_run0 := by decide +kernel

private theorem box30129_13_gram158_run : box30129_13_gram157_left.bind (run row30129Orientation.signs 15 0x205150414062605464525042405164b842b886b5b2656582865250424251) = box30129_13_gram158_run0 :=
  box30129_13_gram158_run0_eq

def box30129_13_gram158 : Tree 12 := .close 15 0x205150414062605464525042405164b842b886b5b2656582865250424251
private theorem box30129_13_gram158_checked : box30129_13_gram158.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram157_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram158_run (by decide +kernel)

private def box30129_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram157_right.bind (run row30129Orientation.signs 12 0x20515041406264b842b8b485648560858052504242515041))).map Grid.toRows)
private def box30129_13_gram159_run0 : Option (Grid 12) := box30129_13_gram159_run0Rows.map Grid.ofRows
private theorem box30129_13_gram159_run0_eq : (box30129_13_gram157_right.bind (run row30129Orientation.signs 12 0x20515041406264b842b8b485648560858052504242515041)) = box30129_13_gram159_run0 := by decide +kernel

private theorem box30129_13_gram159_run : box30129_13_gram157_right.bind (run row30129Orientation.signs 12 0x20515041406264b842b8b485648560858052504242515041) = box30129_13_gram159_run0 :=
  box30129_13_gram159_run0_eq

def box30129_13_gram159 : Tree 12 := .close 12 0x20515041406264b842b8b485648560858052504242515041
private theorem box30129_13_gram159_checked : box30129_13_gram159.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram157_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram159_run (by decide +kernel)

def box30129_13_gram157 : Tree 12 := .split 19 0x86b5219465828652425142b886b5b26521946582865242b886b5b2656582865286b5b2856582 4 5 (138592707811007) box30129_13_gram158 box30129_13_gram159
private theorem box30129_13_gram157_checked : box30129_13_gram157.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram151_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram157_run box30129_13_gram157_left_eq box30129_13_gram157_right_eq box30129_13_gram158_checked box30129_13_gram159_checked

def box30129_13_gram151 : Tree 12 := .split 1 0x8652 5 8 (-57123958304348) box30129_13_gram152 box30129_13_gram157
private theorem box30129_13_gram151_checked : box30129_13_gram151.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram150_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram151_run box30129_13_gram151_left_eq box30129_13_gram151_right_eq box30129_13_gram152_checked box30129_13_gram157_checked

private def box30129_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram150_right.bind (run row30129Orientation.signs 1 0x4251))).map Grid.toRows)
private def box30129_13_gram160_run0 : Option (Grid 12) := box30129_13_gram160_run0Rows.map Grid.ofRows
private theorem box30129_13_gram160_run0_eq : (box30129_13_gram150_right.bind (run row30129Orientation.signs 1 0x4251)) = box30129_13_gram160_run0 := by decide +kernel

private theorem box30129_13_gram160_run : box30129_13_gram150_right.bind (run row30129Orientation.signs 1 0x4251) = box30129_13_gram160_run0 :=
  box30129_13_gram160_run0_eq

private def box30129_13_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram160_run0 0 0 5 8 (-57123958304348) false).map Grid.toRows)
private def box30129_13_gram160_left : Option (Grid 12) := box30129_13_gram160_leftRows.map Grid.ofRows
private theorem box30129_13_gram160_left_eq : splitChild? row30129Orientation.signs box30129_13_gram160_run0 0 0 5 8 (-57123958304348) false = box30129_13_gram160_left := by decide +kernel

private def box30129_13_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram160_run0 0 0 5 8 (-57123958304348) true).map Grid.toRows)
private def box30129_13_gram160_right : Option (Grid 12) := box30129_13_gram160_rightRows.map Grid.ofRows
private theorem box30129_13_gram160_right_eq : splitChild? row30129Orientation.signs box30129_13_gram160_run0 0 0 5 8 (-57123958304348) true = box30129_13_gram160_right := by decide +kernel

private def box30129_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram160_left.bind (run row30129Orientation.signs 32 0x504150b2b0624062605250b1425142b864b521b5b265b194b28421546582b482b562b062b052605250424251405164b842b8b185b265b284215486b265825042425142b8b265b284215486b26582b562815242b8b265b284215486b26582425142b8b26586b26582b5622194b28486b2425142b82194b28442512194425142b886b521a5b485b285a285))).map Grid.toRows)
private def box30129_13_gram161_run0 : Option (Grid 12) := box30129_13_gram161_run0Rows.map Grid.ofRows
private theorem box30129_13_gram161_run0_eq : (box30129_13_gram160_left.bind (run row30129Orientation.signs 32 0x504150b2b0624062605250b1425142b864b521b5b265b194b28421546582b482b562b062b052605250424251405164b842b8b185b265b284215486b265825042425142b8b265b284215486b26582b562815242b8b265b284215486b26582425142b8b26586b26582b5622194b28486b2425142b82194b28442512194425142b886b521a5b485b285a285)) = box30129_13_gram161_run0 := by decide +kernel

private def box30129_13_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram161_run0.bind (run row30129Orientation.signs 32 0x504150b2b0624062605250b1425142b864b521b5b265b194b28421546582b482b562b062b052605250424251405164b842b8b185b265b284215486b265825042425142b8b265b2842154))).map Grid.toRows)
private def box30129_13_gram161_run32 : Option (Grid 12) := box30129_13_gram161_run32Rows.map Grid.ofRows
private theorem box30129_13_gram161_run32_eq : (box30129_13_gram161_run0.bind (run row30129Orientation.signs 32 0x504150b2b0624062605250b1425142b864b521b5b265b194b28421546582b482b562b062b052605250424251405164b842b8b185b265b284215486b265825042425142b8b265b2842154)) = box30129_13_gram161_run32 := by decide +kernel

private def box30129_13_gram161_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram161_run32.bind (run row30129Orientation.signs 5 0x504150b2b06240626052))).map Grid.toRows)
private def box30129_13_gram161_run64 : Option (Grid 12) := box30129_13_gram161_run64Rows.map Grid.ofRows
private theorem box30129_13_gram161_run64_eq : (box30129_13_gram161_run32.bind (run row30129Orientation.signs 5 0x504150b2b06240626052)) = box30129_13_gram161_run64 := by decide +kernel

private theorem box30129_13_gram161_run : box30129_13_gram160_left.bind (run row30129Orientation.signs 69 0x504150b2b0624062605250b1425142b864b521b5b265b194b28421546582b482b562b062b052605250424251405164b842b8b185b265b284215486b265825042425142b8b265b284215486b26582b562815242b8b265b284215486b26582425142b8b26586b26582b5622194b28486b2425142b82194b28442512194425142b886b521a5b485b285a285) = box30129_13_gram161_run64 :=
  run_from_eq row30129Orientation.signs 32 37 0x504150b2b0624062605250b1425142b864b521b5b265b194b28421546582b482b562b062b052605250424251405164b842b8b185b265b284215486b265825042425142b8b265b284215486b26582b562815242b8b265b284215486b26582425142b8b26586b26582b5622194b28486b2425142b82194b28442512194425142b886b521a5b485b285a285 box30129_13_gram161_run0_eq (run_from_eq row30129Orientation.signs 32 5 0x504150b2b0624062605250b1425142b864b521b5b265b194b28421546582b482b562b062b052605250424251405164b842b8b185b265b284215486b265825042425142b8b265b2842154 box30129_13_gram161_run32_eq (box30129_13_gram161_run64_eq))

def box30129_13_gram161 : Tree 12 := .close 69 0x504150b2b0624062605250b1425142b864b521b5b265b194b28421546582b482b562b062b052605250424251405164b842b8b185b265b284215486b265825042425142b8b265b284215486b26582b562815242b8b265b284215486b26582425142b8b26586b26582b5622194b28486b2425142b82194b28442512194425142b886b521a5b485b285a285
private theorem box30129_13_gram161_checked : box30129_13_gram161.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram160_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram161_run (by decide +kernel)

private def box30129_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram160_right.bind (run row30129Orientation.signs 32 0xb510b165b1846184816464b250b2b06281526152b052605250b16451502142b8b498619898b596b586b564b521b5b265b284b18421546582b482b562b062b15281526152b052605298425042405142b886b5b265b2846582b56242b886b5b26598b4b2846582b4825042b451425142b886b5b1852185b2652194b1846582815242b886b5b26521946582425164b842b886b5b26581a42194658242b886b5a485b285b26565828652))).map Grid.toRows)
private def box30129_13_gram162_run0 : Option (Grid 12) := box30129_13_gram162_run0Rows.map Grid.ofRows
private theorem box30129_13_gram162_run0_eq : (box30129_13_gram160_right.bind (run row30129Orientation.signs 32 0xb510b165b1846184816464b250b2b06281526152b052605250b16451502142b8b498619898b596b586b564b521b5b265b284b18421546582b482b562b062b15281526152b052605298425042405142b886b5b265b2846582b56242b886b5b26598b4b2846582b4825042b451425142b886b5b1852185b2652194b1846582815242b886b5b26521946582425164b842b886b5b26581a42194658242b886b5a485b285b26565828652)) = box30129_13_gram162_run0 := by decide +kernel

private def box30129_13_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram162_run0.bind (run row30129Orientation.signs 32 0xb510b165b1846184816464b250b2b06281526152b052605250b16451502142b8b498619898b596b586b564b521b5b265b284b18421546582b482b562b062b15281526152b052605298425042405142b886b5b265b2846582b56242b886b5b26598b4b2846582b482))).map Grid.toRows)
private def box30129_13_gram162_run32 : Option (Grid 12) := box30129_13_gram162_run32Rows.map Grid.ofRows
private theorem box30129_13_gram162_run32_eq : (box30129_13_gram162_run0.bind (run row30129Orientation.signs 32 0xb510b165b1846184816464b250b2b06281526152b052605250b16451502142b8b498619898b596b586b564b521b5b265b284b18421546582b482b562b062b15281526152b052605298425042405142b886b5b265b2846582b56242b886b5b26598b4b2846582b482)) = box30129_13_gram162_run32 := by decide +kernel

private def box30129_13_gram162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram162_run32.bind (run row30129Orientation.signs 20 0xb510b165b1846184816464b250b2b06281526152b052605250b16451502142b8b498619898b596b5))).map Grid.toRows)
private def box30129_13_gram162_run64 : Option (Grid 12) := box30129_13_gram162_run64Rows.map Grid.ofRows
private theorem box30129_13_gram162_run64_eq : (box30129_13_gram162_run32.bind (run row30129Orientation.signs 20 0xb510b165b1846184816464b250b2b06281526152b052605250b16451502142b8b498619898b596b5)) = box30129_13_gram162_run64 := by decide +kernel

private theorem box30129_13_gram162_run : box30129_13_gram160_right.bind (run row30129Orientation.signs 84 0xb510b165b1846184816464b250b2b06281526152b052605250b16451502142b8b498619898b596b586b564b521b5b265b284b18421546582b482b562b062b15281526152b052605298425042405142b886b5b265b2846582b56242b886b5b26598b4b2846582b4825042b451425142b886b5b1852185b2652194b1846582815242b886b5b26521946582425164b842b886b5b26581a42194658242b886b5a485b285b26565828652) = box30129_13_gram162_run64 :=
  run_from_eq row30129Orientation.signs 32 52 0xb510b165b1846184816464b250b2b06281526152b052605250b16451502142b8b498619898b596b586b564b521b5b265b284b18421546582b482b562b062b15281526152b052605298425042405142b886b5b265b2846582b56242b886b5b26598b4b2846582b4825042b451425142b886b5b1852185b2652194b1846582815242b886b5b26521946582425164b842b886b5b26581a42194658242b886b5a485b285b26565828652 box30129_13_gram162_run0_eq (run_from_eq row30129Orientation.signs 32 20 0xb510b165b1846184816464b250b2b06281526152b052605250b16451502142b8b498619898b596b586b564b521b5b265b284b18421546582b482b562b062b15281526152b052605298425042405142b886b5b265b2846582b56242b886b5b26598b4b2846582b482 box30129_13_gram162_run32_eq (box30129_13_gram162_run64_eq))

def box30129_13_gram162 : Tree 12 := .close 84 0xb510b165b1846184816464b250b2b06281526152b052605250b16451502142b8b498619898b596b586b564b521b5b265b284b18421546582b482b562b062b15281526152b052605298425042405142b886b5b265b2846582b56242b886b5b26598b4b2846582b4825042b451425142b886b5b1852185b2652194b1846582815242b886b5b26521946582425164b842b886b5b26581a42194658242b886b5a485b285b26565828652
private theorem box30129_13_gram162_checked : box30129_13_gram162.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram160_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram162_run (by decide +kernel)

def box30129_13_gram160 : Tree 12 := .split 1 0x4251 5 8 (-57123958304348) box30129_13_gram161 box30129_13_gram162
private theorem box30129_13_gram160_checked : box30129_13_gram160.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram150_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram160_run box30129_13_gram160_left_eq box30129_13_gram160_right_eq box30129_13_gram161_checked box30129_13_gram162_checked

def box30129_13_gram150 : Tree 12 := .split 1 0x9154 2 8 (-105525440703542) box30129_13_gram151 box30129_13_gram160
private theorem box30129_13_gram150_checked : box30129_13_gram150.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram149_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram150_run box30129_13_gram150_left_eq box30129_13_gram150_right_eq box30129_13_gram151_checked box30129_13_gram160_checked

private def box30129_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram149_right.bind (run row30129Orientation.signs 7 0x2195b48575a481a471a49154a451))).map Grid.toRows)
private def box30129_13_gram163_run0 : Option (Grid 12) := box30129_13_gram163_run0Rows.map Grid.ofRows
private theorem box30129_13_gram163_run0_eq : (box30129_13_gram149_right.bind (run row30129Orientation.signs 7 0x2195b48575a481a471a49154a451)) = box30129_13_gram163_run0 := by decide +kernel

private theorem box30129_13_gram163_run : box30129_13_gram149_right.bind (run row30129Orientation.signs 7 0x2195b48575a481a471a49154a451) = box30129_13_gram163_run0 :=
  box30129_13_gram163_run0_eq

private def box30129_13_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram163_run0 0 0 2 8 (-105525440703542) false).map Grid.toRows)
private def box30129_13_gram163_left : Option (Grid 12) := box30129_13_gram163_leftRows.map Grid.ofRows
private theorem box30129_13_gram163_left_eq : splitChild? row30129Orientation.signs box30129_13_gram163_run0 0 0 2 8 (-105525440703542) false = box30129_13_gram163_left := by decide +kernel

private def box30129_13_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram163_run0 0 0 2 8 (-105525440703542) true).map Grid.toRows)
private def box30129_13_gram163_right : Option (Grid 12) := box30129_13_gram163_rightRows.map Grid.ofRows
private theorem box30129_13_gram163_right_eq : splitChild? row30129Orientation.signs box30129_13_gram163_run0 0 0 2 8 (-105525440703542) true = box30129_13_gram163_right := by decide +kernel

private theorem box30129_13_gram164_run : box30129_13_gram163_left.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram163_left :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram163_left

private def box30129_13_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram163_left 0 0 5 8 (-57123958304348) false).map Grid.toRows)
private def box30129_13_gram164_left : Option (Grid 12) := box30129_13_gram164_leftRows.map Grid.ofRows
private theorem box30129_13_gram164_left_eq : splitChild? row30129Orientation.signs box30129_13_gram163_left 0 0 5 8 (-57123958304348) false = box30129_13_gram164_left := by decide +kernel

private def box30129_13_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram163_left 0 0 5 8 (-57123958304348) true).map Grid.toRows)
private def box30129_13_gram164_right : Option (Grid 12) := box30129_13_gram164_rightRows.map Grid.ofRows
private theorem box30129_13_gram164_right_eq : splitChild? row30129Orientation.signs box30129_13_gram163_left 0 0 5 8 (-57123958304348) true = box30129_13_gram164_right := by decide +kernel

private def box30129_13_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram164_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_13_gram165_run0 : Option (Grid 12) := box30129_13_gram165_run0Rows.map Grid.ofRows
private theorem box30129_13_gram165_run0_eq : (box30129_13_gram164_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_13_gram165_run0 := by decide +kernel

private theorem box30129_13_gram165_run : box30129_13_gram164_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_13_gram165_run0 :=
  box30129_13_gram165_run0_eq

def box30129_13_gram165 : Tree 12 := .close 1 0x8054
private theorem box30129_13_gram165_checked : box30129_13_gram165.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram164_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram165_run (by decide +kernel)

private def box30129_13_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram164_right.bind (run row30129Orientation.signs 31 0x64b886b56085217465825082806286528052504142b886b56085b26565828062865280524051504186b56582405186b5658286b56582865272a5b285a285))).map Grid.toRows)
private def box30129_13_gram166_run0 : Option (Grid 12) := box30129_13_gram166_run0Rows.map Grid.ofRows
private theorem box30129_13_gram166_run0_eq : (box30129_13_gram164_right.bind (run row30129Orientation.signs 31 0x64b886b56085217465825082806286528052504142b886b56085b26565828062865280524051504186b56582405186b5658286b56582865272a5b285a285)) = box30129_13_gram166_run0 := by decide +kernel

private theorem box30129_13_gram166_run : box30129_13_gram164_right.bind (run row30129Orientation.signs 31 0x64b886b56085217465825082806286528052504142b886b56085b26565828062865280524051504186b56582405186b5658286b56582865272a5b285a285) = box30129_13_gram166_run0 :=
  box30129_13_gram166_run0_eq

private def box30129_13_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram166_run0 0 0 4 5 (181356286078583) false).map Grid.toRows)
private def box30129_13_gram166_left : Option (Grid 12) := box30129_13_gram166_leftRows.map Grid.ofRows
private theorem box30129_13_gram166_left_eq : splitChild? row30129Orientation.signs box30129_13_gram166_run0 0 0 4 5 (181356286078583) false = box30129_13_gram166_left := by decide +kernel

private def box30129_13_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram166_run0 0 0 4 5 (181356286078583) true).map Grid.toRows)
private def box30129_13_gram166_right : Option (Grid 12) := box30129_13_gram166_rightRows.map Grid.ofRows
private theorem box30129_13_gram166_right_eq : splitChild? row30129Orientation.signs box30129_13_gram166_run0 0 0 4 5 (181356286078583) true = box30129_13_gram166_right := by decide +kernel

private def box30129_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram166_left.bind (run row30129Orientation.signs 20 0x20b66085b065b084406280524251405150412194915465825082b062806240628652425140515041))).map Grid.toRows)
private def box30129_13_gram167_run0 : Option (Grid 12) := box30129_13_gram167_run0Rows.map Grid.ofRows
private theorem box30129_13_gram167_run0_eq : (box30129_13_gram166_left.bind (run row30129Orientation.signs 20 0x20b66085b065b084406280524251405150412194915465825082b062806240628652425140515041)) = box30129_13_gram167_run0 := by decide +kernel

private theorem box30129_13_gram167_run : box30129_13_gram166_left.bind (run row30129Orientation.signs 20 0x20b66085b065b084406280524251405150412194915465825082b062806240628652425140515041) = box30129_13_gram167_run0 :=
  box30129_13_gram167_run0_eq

def box30129_13_gram167 : Tree 12 := .close 20 0x20b66085b065b084406280524251405150412194915465825082b062806240628652425140515041
private theorem box30129_13_gram167_checked : box30129_13_gram167.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram166_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram167_run (by decide +kernel)

private def box30129_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram166_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_13_gram168_run0 : Option (Grid 12) := box30129_13_gram168_run0Rows.map Grid.ofRows
private theorem box30129_13_gram168_run0_eq : (box30129_13_gram166_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_13_gram168_run0 := by decide +kernel

private theorem box30129_13_gram168_run : box30129_13_gram166_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_13_gram168_run0 :=
  box30129_13_gram168_run0_eq

def box30129_13_gram168 : Tree 12 := .close 1 0x8054
private theorem box30129_13_gram168_checked : box30129_13_gram168.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram166_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram168_run (by decide +kernel)

def box30129_13_gram166 : Tree 12 := .split 31 0x64b886b56085217465825082806286528052504142b886b56085b26565828062865280524051504186b56582405186b5658286b56582865272a5b285a285 4 5 (181356286078583) box30129_13_gram167 box30129_13_gram168
private theorem box30129_13_gram166_checked : box30129_13_gram166.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram164_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram166_run box30129_13_gram166_left_eq box30129_13_gram166_right_eq box30129_13_gram167_checked box30129_13_gram168_checked

def box30129_13_gram164 : Tree 12 := .split 0 0x0 5 8 (-57123958304348) box30129_13_gram165 box30129_13_gram166
private theorem box30129_13_gram164_checked : box30129_13_gram164.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram163_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram164_run box30129_13_gram164_left_eq box30129_13_gram164_right_eq box30129_13_gram165_checked box30129_13_gram166_checked

private theorem box30129_13_gram169_run : box30129_13_gram163_right.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram163_right :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram163_right

private def box30129_13_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram163_right 0 0 5 8 (-57123958304348) false).map Grid.toRows)
private def box30129_13_gram169_left : Option (Grid 12) := box30129_13_gram169_leftRows.map Grid.ofRows
private theorem box30129_13_gram169_left_eq : splitChild? row30129Orientation.signs box30129_13_gram163_right 0 0 5 8 (-57123958304348) false = box30129_13_gram169_left := by decide +kernel

private def box30129_13_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram163_right 0 0 5 8 (-57123958304348) true).map Grid.toRows)
private def box30129_13_gram169_right : Option (Grid 12) := box30129_13_gram169_rightRows.map Grid.ofRows
private theorem box30129_13_gram169_right_eq : splitChild? row30129Orientation.signs box30129_13_gram163_right 0 0 5 8 (-57123958304348) true = box30129_13_gram169_right := by decide +kernel

private def box30129_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram169_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_13_gram170_run0 : Option (Grid 12) := box30129_13_gram170_run0Rows.map Grid.ofRows
private theorem box30129_13_gram170_run0_eq : (box30129_13_gram169_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_13_gram170_run0 := by decide +kernel

private theorem box30129_13_gram170_run : box30129_13_gram169_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_13_gram170_run0 :=
  box30129_13_gram170_run0_eq

def box30129_13_gram170 : Tree 12 := .close 1 0x8054
private theorem box30129_13_gram170_checked : box30129_13_gram170.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram169_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram170_run (by decide +kernel)

private def box30129_13_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram169_right.bind (run row30129Orientation.signs 21 0x42b886b5b26521746582425142b886b5b2652174658242b886b5b265658286b572a5ba85a28565828652))).map Grid.toRows)
private def box30129_13_gram171_run0 : Option (Grid 12) := box30129_13_gram171_run0Rows.map Grid.ofRows
private theorem box30129_13_gram171_run0_eq : (box30129_13_gram169_right.bind (run row30129Orientation.signs 21 0x42b886b5b26521746582425142b886b5b2652174658242b886b5b265658286b572a5ba85a28565828652)) = box30129_13_gram171_run0 := by decide +kernel

private theorem box30129_13_gram171_run : box30129_13_gram169_right.bind (run row30129Orientation.signs 21 0x42b886b5b26521746582425142b886b5b2652174658242b886b5b265658286b572a5ba85a28565828652) = box30129_13_gram171_run0 :=
  box30129_13_gram171_run0_eq

private def box30129_13_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram171_run0 0 0 4 5 (181356286078583) false).map Grid.toRows)
private def box30129_13_gram171_left : Option (Grid 12) := box30129_13_gram171_leftRows.map Grid.ofRows
private theorem box30129_13_gram171_left_eq : splitChild? row30129Orientation.signs box30129_13_gram171_run0 0 0 4 5 (181356286078583) false = box30129_13_gram171_left := by decide +kernel

private def box30129_13_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram171_run0 0 0 4 5 (181356286078583) true).map Grid.toRows)
private def box30129_13_gram171_right : Option (Grid 12) := box30129_13_gram171_rightRows.map Grid.ofRows
private theorem box30129_13_gram171_right_eq : splitChild? row30129Orientation.signs box30129_13_gram171_run0 0 0 4 5 (181356286078583) true = box30129_13_gram171_right := by decide +kernel

private def box30129_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram171_left.bind (run row30129Orientation.signs 32 0xb651b120612061b5b0846154b482b0624062805240526042504250b164514251405121506120b284b054b062806240626052504250b14051504164b842b886b5b185b265b0a4b284b0926582b482b062a042504290814251405142b8218581a4b284a25480628152a052805260529842504242519041504142b886b5a4852185b265b19421949854915465828152425140515041))).map Grid.toRows)
private def box30129_13_gram172_run0 : Option (Grid 12) := box30129_13_gram172_run0Rows.map Grid.ofRows
private theorem box30129_13_gram172_run0_eq : (box30129_13_gram171_left.bind (run row30129Orientation.signs 32 0xb651b120612061b5b0846154b482b0624062805240526042504250b164514251405121506120b284b054b062806240626052504250b14051504164b842b886b5b185b265b0a4b284b0926582b482b062a042504290814251405142b8218581a4b284a25480628152a052805260529842504242519041504142b886b5a4852185b265b19421949854915465828152425140515041)) = box30129_13_gram172_run0 := by decide +kernel

private def box30129_13_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram172_run0.bind (run row30129Orientation.signs 32 0xb651b120612061b5b0846154b482b0624062805240526042504250b164514251405121506120b284b054b062806240626052504250b14051504164b842b886b5b185b265b0a4b284b0926582b482b062a0425042))).map Grid.toRows)
private def box30129_13_gram172_run32 : Option (Grid 12) := box30129_13_gram172_run32Rows.map Grid.ofRows
private theorem box30129_13_gram172_run32_eq : (box30129_13_gram172_run0.bind (run row30129Orientation.signs 32 0xb651b120612061b5b0846154b482b0624062805240526042504250b164514251405121506120b284b054b062806240626052504250b14051504164b842b886b5b185b265b0a4b284b0926582b482b062a0425042)) = box30129_13_gram172_run32 := by decide +kernel

private def box30129_13_gram172_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram172_run32.bind (run row30129Orientation.signs 10 0xb651b120612061b5b0846154b482b06240628052))).map Grid.toRows)
private def box30129_13_gram172_run64 : Option (Grid 12) := box30129_13_gram172_run64Rows.map Grid.ofRows
private theorem box30129_13_gram172_run64_eq : (box30129_13_gram172_run32.bind (run row30129Orientation.signs 10 0xb651b120612061b5b0846154b482b06240628052)) = box30129_13_gram172_run64 := by decide +kernel

private theorem box30129_13_gram172_run : box30129_13_gram171_left.bind (run row30129Orientation.signs 74 0xb651b120612061b5b0846154b482b0624062805240526042504250b164514251405121506120b284b054b062806240626052504250b14051504164b842b886b5b185b265b0a4b284b0926582b482b062a042504290814251405142b8218581a4b284a25480628152a052805260529842504242519041504142b886b5a4852185b265b19421949854915465828152425140515041) = box30129_13_gram172_run64 :=
  run_from_eq row30129Orientation.signs 32 42 0xb651b120612061b5b0846154b482b0624062805240526042504250b164514251405121506120b284b054b062806240626052504250b14051504164b842b886b5b185b265b0a4b284b0926582b482b062a042504290814251405142b8218581a4b284a25480628152a052805260529842504242519041504142b886b5a4852185b265b19421949854915465828152425140515041 box30129_13_gram172_run0_eq (run_from_eq row30129Orientation.signs 32 10 0xb651b120612061b5b0846154b482b0624062805240526042504250b164514251405121506120b284b054b062806240626052504250b14051504164b842b886b5b185b265b0a4b284b0926582b482b062a0425042 box30129_13_gram172_run32_eq (box30129_13_gram172_run64_eq))

def box30129_13_gram172 : Tree 12 := .close 74 0xb651b120612061b5b0846154b482b0624062805240526042504250b164514251405121506120b284b054b062806240626052504250b14051504164b842b886b5b185b265b0a4b284b0926582b482b062a042504290814251405142b8218581a4b284a25480628152a052805260529842504242519041504142b886b5a4852185b265b19421949854915465828152425140515041
private theorem box30129_13_gram172_checked : box30129_13_gram172.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram171_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram172_run (by decide +kernel)

private def box30129_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram171_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_13_gram173_run0 : Option (Grid 12) := box30129_13_gram173_run0Rows.map Grid.ofRows
private theorem box30129_13_gram173_run0_eq : (box30129_13_gram171_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_13_gram173_run0 := by decide +kernel

private theorem box30129_13_gram173_run : box30129_13_gram171_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_13_gram173_run0 :=
  box30129_13_gram173_run0_eq

def box30129_13_gram173 : Tree 12 := .close 1 0x8054
private theorem box30129_13_gram173_checked : box30129_13_gram173.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram171_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram173_run (by decide +kernel)

def box30129_13_gram171 : Tree 12 := .split 21 0x42b886b5b26521746582425142b886b5b2652174658242b886b5b265658286b572a5ba85a28565828652 4 5 (181356286078583) box30129_13_gram172 box30129_13_gram173
private theorem box30129_13_gram171_checked : box30129_13_gram171.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram169_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram171_run box30129_13_gram171_left_eq box30129_13_gram171_right_eq box30129_13_gram172_checked box30129_13_gram173_checked

def box30129_13_gram169 : Tree 12 := .split 0 0x0 5 8 (-57123958304348) box30129_13_gram170 box30129_13_gram171
private theorem box30129_13_gram169_checked : box30129_13_gram169.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram163_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram169_run box30129_13_gram169_left_eq box30129_13_gram169_right_eq box30129_13_gram170_checked box30129_13_gram171_checked

def box30129_13_gram163 : Tree 12 := .split 7 0x2195b48575a481a471a49154a451 2 8 (-105525440703542) box30129_13_gram164 box30129_13_gram169
private theorem box30129_13_gram163_checked : box30129_13_gram163.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram149_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram163_run box30129_13_gram163_left_eq box30129_13_gram163_right_eq box30129_13_gram164_checked box30129_13_gram169_checked

def box30129_13_gram149 : Tree 12 := .split 0 0x0 4 5 (159974496944795) box30129_13_gram150 box30129_13_gram163
private theorem box30129_13_gram149_checked : box30129_13_gram149.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram147_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram149_run box30129_13_gram149_left_eq box30129_13_gram149_right_eq box30129_13_gram150_checked box30129_13_gram163_checked

def box30129_13_gram147 : Tree 12 := .split 0 0x0 5 8 (-86565624506368) box30129_13_gram148 box30129_13_gram149
private theorem box30129_13_gram147_checked : box30129_13_gram147.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram119_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram147_run box30129_13_gram147_left_eq box30129_13_gram147_right_eq box30129_13_gram148_checked box30129_13_gram149_checked

def box30129_13_gram119 : Tree 12 := .split 2 0xb4855041 2 8 (-140003622414219) box30129_13_gram120 box30129_13_gram147
theorem box30129_13_gram119_checked : box30129_13_gram119.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram119_run box30129_13_gram119_left_eq box30129_13_gram119_right_eq box30129_13_gram120_checked box30129_13_gram147_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
