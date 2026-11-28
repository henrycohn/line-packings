module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds

/-! # Gram checks for row 27031 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_10_gram118_run : box27031_10_gram117_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram117_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram117_left

private def box27031_10_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram117_left 0 0 4 7 (-116128698489512) false).map Grid.toRows)
private def box27031_10_gram118_left : Option (Grid 12) := box27031_10_gram118_leftRows.map Grid.ofRows
private theorem box27031_10_gram118_left_eq : splitChild? row27031Orientation.signs box27031_10_gram117_left 0 0 4 7 (-116128698489512) false = box27031_10_gram118_left := by decide +kernel

private def box27031_10_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram117_left 0 0 4 7 (-116128698489512) true).map Grid.toRows)
private def box27031_10_gram118_right : Option (Grid 12) := box27031_10_gram118_rightRows.map Grid.ofRows
private theorem box27031_10_gram118_right_eq : splitChild? row27031Orientation.signs box27031_10_gram117_left 0 0 4 7 (-116128698489512) true = box27031_10_gram118_right := by decide +kernel

private def box27031_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram118_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_10_gram119_run0 : Option (Grid 12) := box27031_10_gram119_run0Rows.map Grid.ofRows
private theorem box27031_10_gram119_run0_eq : (box27031_10_gram118_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_10_gram119_run0 := by decide +kernel

private theorem box27031_10_gram119_run : box27031_10_gram118_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_10_gram119_run0 :=
  box27031_10_gram119_run0_eq

private def box27031_10_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram119_run0 0 0 0 10 (-67181168561776) false).map Grid.toRows)
private def box27031_10_gram119_left : Option (Grid 12) := box27031_10_gram119_leftRows.map Grid.ofRows
private theorem box27031_10_gram119_left_eq : splitChild? row27031Orientation.signs box27031_10_gram119_run0 0 0 0 10 (-67181168561776) false = box27031_10_gram119_left := by decide +kernel

private def box27031_10_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram119_run0 0 0 0 10 (-67181168561776) true).map Grid.toRows)
private def box27031_10_gram119_right : Option (Grid 12) := box27031_10_gram119_rightRows.map Grid.ofRows
private theorem box27031_10_gram119_right_eq : splitChild? row27031Orientation.signs box27031_10_gram119_run0 0 0 0 10 (-67181168561776) true = box27031_10_gram119_right := by decide +kernel

private theorem box27031_10_gram120_run : box27031_10_gram119_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram119_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram119_left

private def box27031_10_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram119_left 0 0 0 7 (70267208676881) false).map Grid.toRows)
private def box27031_10_gram120_left : Option (Grid 12) := box27031_10_gram120_leftRows.map Grid.ofRows
private theorem box27031_10_gram120_left_eq : splitChild? row27031Orientation.signs box27031_10_gram119_left 0 0 0 7 (70267208676881) false = box27031_10_gram120_left := by decide +kernel

private def box27031_10_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram119_left 0 0 0 7 (70267208676881) true).map Grid.toRows)
private def box27031_10_gram120_right : Option (Grid 12) := box27031_10_gram120_rightRows.map Grid.ofRows
private theorem box27031_10_gram120_right_eq : splitChild? row27031Orientation.signs box27031_10_gram119_left 0 0 0 7 (70267208676881) true = box27031_10_gram120_right := by decide +kernel

private theorem box27031_10_gram121_run : box27031_10_gram120_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram120_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram120_left

private def box27031_10_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram120_left 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram121_left : Option (Grid 12) := box27031_10_gram121_leftRows.map Grid.ofRows
private theorem box27031_10_gram121_left_eq : splitChild? row27031Orientation.signs box27031_10_gram120_left 0 0 4 7 (-161990188302143) false = box27031_10_gram121_left := by decide +kernel

private def box27031_10_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram120_left 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram121_right : Option (Grid 12) := box27031_10_gram121_rightRows.map Grid.ofRows
private theorem box27031_10_gram121_right_eq : splitChild? row27031Orientation.signs box27031_10_gram120_left 0 0 4 7 (-161990188302143) true = box27031_10_gram121_right := by decide +kernel

private def box27031_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram121_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_10_gram122_run0 : Option (Grid 12) := box27031_10_gram122_run0Rows.map Grid.ofRows
private theorem box27031_10_gram122_run0_eq : (box27031_10_gram121_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_10_gram122_run0 := by decide +kernel

private theorem box27031_10_gram122_run : box27031_10_gram121_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_10_gram122_run0 :=
  box27031_10_gram122_run0_eq

private def box27031_10_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram122_run0 0 0 0 10 (-90626253487276) false).map Grid.toRows)
private def box27031_10_gram122_left : Option (Grid 12) := box27031_10_gram122_leftRows.map Grid.ofRows
private theorem box27031_10_gram122_left_eq : splitChild? row27031Orientation.signs box27031_10_gram122_run0 0 0 0 10 (-90626253487276) false = box27031_10_gram122_left := by decide +kernel

private def box27031_10_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram122_run0 0 0 0 10 (-90626253487276) true).map Grid.toRows)
private def box27031_10_gram122_right : Option (Grid 12) := box27031_10_gram122_rightRows.map Grid.ofRows
private theorem box27031_10_gram122_right_eq : splitChild? row27031Orientation.signs box27031_10_gram122_run0 0 0 0 10 (-90626253487276) true = box27031_10_gram122_right := by decide +kernel

private def box27031_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram122_left.bind (run row27031Orientation.signs 2 0xa430a130))).map Grid.toRows)
private def box27031_10_gram123_run0 : Option (Grid 12) := box27031_10_gram123_run0Rows.map Grid.ofRows
private theorem box27031_10_gram123_run0_eq : (box27031_10_gram122_left.bind (run row27031Orientation.signs 2 0xa430a130)) = box27031_10_gram123_run0 := by decide +kernel

private theorem box27031_10_gram123_run : box27031_10_gram122_left.bind (run row27031Orientation.signs 2 0xa430a130) = box27031_10_gram123_run0 :=
  box27031_10_gram123_run0_eq

private def box27031_10_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram123_run0 0 0 0 7 (47336463770565) false).map Grid.toRows)
private def box27031_10_gram123_left : Option (Grid 12) := box27031_10_gram123_leftRows.map Grid.ofRows
private theorem box27031_10_gram123_left_eq : splitChild? row27031Orientation.signs box27031_10_gram123_run0 0 0 0 7 (47336463770565) false = box27031_10_gram123_left := by decide +kernel

private def box27031_10_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram123_run0 0 0 0 7 (47336463770565) true).map Grid.toRows)
private def box27031_10_gram123_right : Option (Grid 12) := box27031_10_gram123_rightRows.map Grid.ofRows
private theorem box27031_10_gram123_right_eq : splitChild? row27031Orientation.signs box27031_10_gram123_run0 0 0 0 7 (47336463770565) true = box27031_10_gram123_right := by decide +kernel

private theorem box27031_10_gram124_run : box27031_10_gram123_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram123_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram123_left

private def box27031_10_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram123_left 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram124_left : Option (Grid 12) := box27031_10_gram124_leftRows.map Grid.ofRows
private theorem box27031_10_gram124_left_eq : splitChild? row27031Orientation.signs box27031_10_gram123_left 0 0 4 7 (-184920933208459) false = box27031_10_gram124_left := by decide +kernel

private def box27031_10_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram123_left 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram124_right : Option (Grid 12) := box27031_10_gram124_rightRows.map Grid.ofRows
private theorem box27031_10_gram124_right_eq : splitChild? row27031Orientation.signs box27031_10_gram123_left 0 0 4 7 (-184920933208459) true = box27031_10_gram124_right := by decide +kernel

private def box27031_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram124_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_10_gram125_run0 : Option (Grid 12) := box27031_10_gram125_run0Rows.map Grid.ofRows
private theorem box27031_10_gram125_run0_eq : (box27031_10_gram124_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_10_gram125_run0 := by decide +kernel

private theorem box27031_10_gram125_run : box27031_10_gram124_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_10_gram125_run0 :=
  box27031_10_gram125_run0_eq

def box27031_10_gram125 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_10_gram125_checked : box27031_10_gram125.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram124_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram125_run (by decide +kernel)

private def box27031_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram124_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_10_gram126_run0 : Option (Grid 12) := box27031_10_gram126_run0Rows.map Grid.ofRows
private theorem box27031_10_gram126_run0_eq : (box27031_10_gram124_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_10_gram126_run0 := by decide +kernel

private theorem box27031_10_gram126_run : box27031_10_gram124_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_10_gram126_run0 :=
  box27031_10_gram126_run0_eq

def box27031_10_gram126 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_10_gram126_checked : box27031_10_gram126.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram124_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram126_run (by decide +kernel)

def box27031_10_gram124 : Tree 12 := .split 0 0x0 4 7 (-184920933208459) box27031_10_gram125 box27031_10_gram126
private theorem box27031_10_gram124_checked : box27031_10_gram124.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram123_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram124_run box27031_10_gram124_left_eq box27031_10_gram124_right_eq box27031_10_gram125_checked box27031_10_gram126_checked

private theorem box27031_10_gram127_run : box27031_10_gram123_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram123_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram123_right

private def box27031_10_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram123_right 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram127_left : Option (Grid 12) := box27031_10_gram127_leftRows.map Grid.ofRows
private theorem box27031_10_gram127_left_eq : splitChild? row27031Orientation.signs box27031_10_gram123_right 0 0 4 7 (-184920933208459) false = box27031_10_gram127_left := by decide +kernel

private def box27031_10_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram123_right 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram127_right : Option (Grid 12) := box27031_10_gram127_rightRows.map Grid.ofRows
private theorem box27031_10_gram127_right_eq : splitChild? row27031Orientation.signs box27031_10_gram123_right 0 0 4 7 (-184920933208459) true = box27031_10_gram127_right := by decide +kernel

private def box27031_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram127_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_10_gram128_run0 : Option (Grid 12) := box27031_10_gram128_run0Rows.map Grid.ofRows
private theorem box27031_10_gram128_run0_eq : (box27031_10_gram127_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_10_gram128_run0 := by decide +kernel

private theorem box27031_10_gram128_run : box27031_10_gram127_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_10_gram128_run0 :=
  box27031_10_gram128_run0_eq

def box27031_10_gram128 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_10_gram128_checked : box27031_10_gram128.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram127_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram128_run (by decide +kernel)

private def box27031_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram127_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_10_gram129_run0 : Option (Grid 12) := box27031_10_gram129_run0Rows.map Grid.ofRows
private theorem box27031_10_gram129_run0_eq : (box27031_10_gram127_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_10_gram129_run0 := by decide +kernel

private theorem box27031_10_gram129_run : box27031_10_gram127_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_10_gram129_run0 :=
  box27031_10_gram129_run0_eq

def box27031_10_gram129 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_10_gram129_checked : box27031_10_gram129.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram127_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram129_run (by decide +kernel)

def box27031_10_gram127 : Tree 12 := .split 0 0x0 4 7 (-184920933208459) box27031_10_gram128 box27031_10_gram129
private theorem box27031_10_gram127_checked : box27031_10_gram127.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram123_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram127_run box27031_10_gram127_left_eq box27031_10_gram127_right_eq box27031_10_gram128_checked box27031_10_gram129_checked

def box27031_10_gram123 : Tree 12 := .split 2 0xa430a130 0 7 (47336463770565) box27031_10_gram124 box27031_10_gram127
private theorem box27031_10_gram123_checked : box27031_10_gram123.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram122_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram123_run box27031_10_gram123_left_eq box27031_10_gram123_right_eq box27031_10_gram124_checked box27031_10_gram127_checked

private def box27031_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram122_right.bind (run row27031Orientation.signs 3 0xa13090a7a430))).map Grid.toRows)
private def box27031_10_gram130_run0 : Option (Grid 12) := box27031_10_gram130_run0Rows.map Grid.ofRows
private theorem box27031_10_gram130_run0_eq : (box27031_10_gram122_right.bind (run row27031Orientation.signs 3 0xa13090a7a430)) = box27031_10_gram130_run0 := by decide +kernel

private theorem box27031_10_gram130_run : box27031_10_gram122_right.bind (run row27031Orientation.signs 3 0xa13090a7a430) = box27031_10_gram130_run0 :=
  box27031_10_gram130_run0_eq

private def box27031_10_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram130_run0 0 0 0 7 (47336463770565) false).map Grid.toRows)
private def box27031_10_gram130_left : Option (Grid 12) := box27031_10_gram130_leftRows.map Grid.ofRows
private theorem box27031_10_gram130_left_eq : splitChild? row27031Orientation.signs box27031_10_gram130_run0 0 0 0 7 (47336463770565) false = box27031_10_gram130_left := by decide +kernel

private def box27031_10_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram130_run0 0 0 0 7 (47336463770565) true).map Grid.toRows)
private def box27031_10_gram130_right : Option (Grid 12) := box27031_10_gram130_rightRows.map Grid.ofRows
private theorem box27031_10_gram130_right_eq : splitChild? row27031Orientation.signs box27031_10_gram130_run0 0 0 0 7 (47336463770565) true = box27031_10_gram130_right := by decide +kernel

private def box27031_10_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram130_left.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470))).map Grid.toRows)
private def box27031_10_gram131_run0 : Option (Grid 12) := box27031_10_gram131_run0Rows.map Grid.ofRows
private theorem box27031_10_gram131_run0_eq : (box27031_10_gram130_left.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470)) = box27031_10_gram131_run0 := by decide +kernel

private theorem box27031_10_gram131_run : box27031_10_gram130_left.bind (run row27031Orientation.signs 7 0x109791a490a47194a97474a0a470) = box27031_10_gram131_run0 :=
  box27031_10_gram131_run0_eq

def box27031_10_gram131 : Tree 12 := .close 7 0x109791a490a47194a97474a0a470
private theorem box27031_10_gram131_checked : box27031_10_gram131.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram130_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram131_run (by decide +kernel)

private def box27031_10_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram130_right.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470))).map Grid.toRows)
private def box27031_10_gram132_run0 : Option (Grid 12) := box27031_10_gram132_run0Rows.map Grid.ofRows
private theorem box27031_10_gram132_run0_eq : (box27031_10_gram130_right.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470)) = box27031_10_gram132_run0 := by decide +kernel

private theorem box27031_10_gram132_run : box27031_10_gram130_right.bind (run row27031Orientation.signs 6 0xa74074a9a497a97474a0a470) = box27031_10_gram132_run0 :=
  box27031_10_gram132_run0_eq

def box27031_10_gram132 : Tree 12 := .close 6 0xa74074a9a497a97474a0a470
private theorem box27031_10_gram132_checked : box27031_10_gram132.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram130_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram132_run (by decide +kernel)

def box27031_10_gram130 : Tree 12 := .split 3 0xa13090a7a430 0 7 (47336463770565) box27031_10_gram131 box27031_10_gram132
private theorem box27031_10_gram130_checked : box27031_10_gram130.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram122_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram130_run box27031_10_gram130_left_eq box27031_10_gram130_right_eq box27031_10_gram131_checked box27031_10_gram132_checked

def box27031_10_gram122 : Tree 12 := .split 1 0xa497 0 10 (-90626253487276) box27031_10_gram123 box27031_10_gram130
private theorem box27031_10_gram122_checked : box27031_10_gram122.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram121_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram122_run box27031_10_gram122_left_eq box27031_10_gram122_right_eq box27031_10_gram123_checked box27031_10_gram130_checked

private theorem box27031_10_gram133_run : box27031_10_gram121_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram121_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram121_right

private def box27031_10_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram121_right 0 0 0 10 (-90626253487276) false).map Grid.toRows)
private def box27031_10_gram133_left : Option (Grid 12) := box27031_10_gram133_leftRows.map Grid.ofRows
private theorem box27031_10_gram133_left_eq : splitChild? row27031Orientation.signs box27031_10_gram121_right 0 0 0 10 (-90626253487276) false = box27031_10_gram133_left := by decide +kernel

private def box27031_10_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram121_right 0 0 0 10 (-90626253487276) true).map Grid.toRows)
private def box27031_10_gram133_right : Option (Grid 12) := box27031_10_gram133_rightRows.map Grid.ofRows
private theorem box27031_10_gram133_right_eq : splitChild? row27031Orientation.signs box27031_10_gram121_right 0 0 0 10 (-90626253487276) true = box27031_10_gram133_right := by decide +kernel

private def box27031_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram133_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_10_gram134_run0 : Option (Grid 12) := box27031_10_gram134_run0Rows.map Grid.ofRows
private theorem box27031_10_gram134_run0_eq : (box27031_10_gram133_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_10_gram134_run0 := by decide +kernel

private theorem box27031_10_gram134_run : box27031_10_gram133_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_10_gram134_run0 :=
  box27031_10_gram134_run0_eq

private def box27031_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram134_run0 0 0 0 7 (47336463770565) false).map Grid.toRows)
private def box27031_10_gram134_left : Option (Grid 12) := box27031_10_gram134_leftRows.map Grid.ofRows
private theorem box27031_10_gram134_left_eq : splitChild? row27031Orientation.signs box27031_10_gram134_run0 0 0 0 7 (47336463770565) false = box27031_10_gram134_left := by decide +kernel

private def box27031_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram134_run0 0 0 0 7 (47336463770565) true).map Grid.toRows)
private def box27031_10_gram134_right : Option (Grid 12) := box27031_10_gram134_rightRows.map Grid.ofRows
private theorem box27031_10_gram134_right_eq : splitChild? row27031Orientation.signs box27031_10_gram134_run0 0 0 0 7 (47336463770565) true = box27031_10_gram134_right := by decide +kernel

private theorem box27031_10_gram135_run : box27031_10_gram134_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram134_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram134_left

private def box27031_10_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram134_left 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram135_left : Option (Grid 12) := box27031_10_gram135_leftRows.map Grid.ofRows
private theorem box27031_10_gram135_left_eq : splitChild? row27031Orientation.signs box27031_10_gram134_left 0 0 4 7 (-139059443395828) false = box27031_10_gram135_left := by decide +kernel

private def box27031_10_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram134_left 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram135_right : Option (Grid 12) := box27031_10_gram135_rightRows.map Grid.ofRows
private theorem box27031_10_gram135_right_eq : splitChild? row27031Orientation.signs box27031_10_gram134_left 0 0 4 7 (-139059443395828) true = box27031_10_gram135_right := by decide +kernel

private def box27031_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram135_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_10_gram136_run0 : Option (Grid 12) := box27031_10_gram136_run0Rows.map Grid.ofRows
private theorem box27031_10_gram136_run0_eq : (box27031_10_gram135_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_10_gram136_run0 := by decide +kernel

private theorem box27031_10_gram136_run : box27031_10_gram135_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_10_gram136_run0 :=
  box27031_10_gram136_run0_eq

def box27031_10_gram136 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_10_gram136_checked : box27031_10_gram136.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram135_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram136_run (by decide +kernel)

private def box27031_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram135_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_10_gram137_run0 : Option (Grid 12) := box27031_10_gram137_run0Rows.map Grid.ofRows
private theorem box27031_10_gram137_run0_eq : (box27031_10_gram135_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_10_gram137_run0 := by decide +kernel

private theorem box27031_10_gram137_run : box27031_10_gram135_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_10_gram137_run0 :=
  box27031_10_gram137_run0_eq

def box27031_10_gram137 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_10_gram137_checked : box27031_10_gram137.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram135_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram137_run (by decide +kernel)

def box27031_10_gram135 : Tree 12 := .split 0 0x0 4 7 (-139059443395828) box27031_10_gram136 box27031_10_gram137
private theorem box27031_10_gram135_checked : box27031_10_gram135.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram134_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram135_run box27031_10_gram135_left_eq box27031_10_gram135_right_eq box27031_10_gram136_checked box27031_10_gram137_checked

private theorem box27031_10_gram138_run : box27031_10_gram134_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram134_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram134_right

private def box27031_10_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram134_right 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram138_left : Option (Grid 12) := box27031_10_gram138_leftRows.map Grid.ofRows
private theorem box27031_10_gram138_left_eq : splitChild? row27031Orientation.signs box27031_10_gram134_right 0 0 4 7 (-139059443395828) false = box27031_10_gram138_left := by decide +kernel

private def box27031_10_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram134_right 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram138_right : Option (Grid 12) := box27031_10_gram138_rightRows.map Grid.ofRows
private theorem box27031_10_gram138_right_eq : splitChild? row27031Orientation.signs box27031_10_gram134_right 0 0 4 7 (-139059443395828) true = box27031_10_gram138_right := by decide +kernel

private def box27031_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram138_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_10_gram139_run0 : Option (Grid 12) := box27031_10_gram139_run0Rows.map Grid.ofRows
private theorem box27031_10_gram139_run0_eq : (box27031_10_gram138_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_10_gram139_run0 := by decide +kernel

private theorem box27031_10_gram139_run : box27031_10_gram138_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_10_gram139_run0 :=
  box27031_10_gram139_run0_eq

def box27031_10_gram139 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_10_gram139_checked : box27031_10_gram139.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram138_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram139_run (by decide +kernel)

private def box27031_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram138_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_10_gram140_run0 : Option (Grid 12) := box27031_10_gram140_run0Rows.map Grid.ofRows
private theorem box27031_10_gram140_run0_eq : (box27031_10_gram138_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_10_gram140_run0 := by decide +kernel

private theorem box27031_10_gram140_run : box27031_10_gram138_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_10_gram140_run0 :=
  box27031_10_gram140_run0_eq

def box27031_10_gram140 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_10_gram140_checked : box27031_10_gram140.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram138_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram140_run (by decide +kernel)

def box27031_10_gram138 : Tree 12 := .split 0 0x0 4 7 (-139059443395828) box27031_10_gram139 box27031_10_gram140
private theorem box27031_10_gram138_checked : box27031_10_gram138.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram134_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram138_run box27031_10_gram138_left_eq box27031_10_gram138_right_eq box27031_10_gram139_checked box27031_10_gram140_checked

def box27031_10_gram134 : Tree 12 := .split 1 0xa430 0 7 (47336463770565) box27031_10_gram135 box27031_10_gram138
private theorem box27031_10_gram134_checked : box27031_10_gram134.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram133_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram134_run box27031_10_gram134_left_eq box27031_10_gram134_right_eq box27031_10_gram135_checked box27031_10_gram138_checked

private def box27031_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram133_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_10_gram141_run0 : Option (Grid 12) := box27031_10_gram141_run0Rows.map Grid.ofRows
private theorem box27031_10_gram141_run0_eq : (box27031_10_gram133_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_10_gram141_run0 := by decide +kernel

private theorem box27031_10_gram141_run : box27031_10_gram133_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_10_gram141_run0 :=
  box27031_10_gram141_run0_eq

private def box27031_10_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram141_run0 0 0 0 7 (47336463770565) false).map Grid.toRows)
private def box27031_10_gram141_left : Option (Grid 12) := box27031_10_gram141_leftRows.map Grid.ofRows
private theorem box27031_10_gram141_left_eq : splitChild? row27031Orientation.signs box27031_10_gram141_run0 0 0 0 7 (47336463770565) false = box27031_10_gram141_left := by decide +kernel

private def box27031_10_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram141_run0 0 0 0 7 (47336463770565) true).map Grid.toRows)
private def box27031_10_gram141_right : Option (Grid 12) := box27031_10_gram141_rightRows.map Grid.ofRows
private theorem box27031_10_gram141_right_eq : splitChild? row27031Orientation.signs box27031_10_gram141_run0 0 0 0 7 (47336463770565) true = box27031_10_gram141_right := by decide +kernel

private def box27031_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram141_left.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_10_gram142_run0 : Option (Grid 12) := box27031_10_gram142_run0Rows.map Grid.ofRows
private theorem box27031_10_gram142_run0_eq : (box27031_10_gram141_left.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_10_gram142_run0 := by decide +kernel

private theorem box27031_10_gram142_run : box27031_10_gram141_left.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_10_gram142_run0 :=
  box27031_10_gram142_run0_eq

def box27031_10_gram142 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_10_gram142_checked : box27031_10_gram142.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram141_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram142_run (by decide +kernel)

private def box27031_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram141_right.bind (run row27031Orientation.signs 3 0xa49774a0a470))).map Grid.toRows)
private def box27031_10_gram143_run0 : Option (Grid 12) := box27031_10_gram143_run0Rows.map Grid.ofRows
private theorem box27031_10_gram143_run0_eq : (box27031_10_gram141_right.bind (run row27031Orientation.signs 3 0xa49774a0a470)) = box27031_10_gram143_run0 := by decide +kernel

private theorem box27031_10_gram143_run : box27031_10_gram141_right.bind (run row27031Orientation.signs 3 0xa49774a0a470) = box27031_10_gram143_run0 :=
  box27031_10_gram143_run0_eq

def box27031_10_gram143 : Tree 12 := .close 3 0xa49774a0a470
private theorem box27031_10_gram143_checked : box27031_10_gram143.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram141_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram143_run (by decide +kernel)

def box27031_10_gram141 : Tree 12 := .split 1 0xa430 0 7 (47336463770565) box27031_10_gram142 box27031_10_gram143
private theorem box27031_10_gram141_checked : box27031_10_gram141.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram133_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram141_run box27031_10_gram141_left_eq box27031_10_gram141_right_eq box27031_10_gram142_checked box27031_10_gram143_checked

def box27031_10_gram133 : Tree 12 := .split 0 0x0 0 10 (-90626253487276) box27031_10_gram134 box27031_10_gram141
private theorem box27031_10_gram133_checked : box27031_10_gram133.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram121_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram133_run box27031_10_gram133_left_eq box27031_10_gram133_right_eq box27031_10_gram134_checked box27031_10_gram141_checked

def box27031_10_gram121 : Tree 12 := .split 0 0x0 4 7 (-161990188302143) box27031_10_gram122 box27031_10_gram133
private theorem box27031_10_gram121_checked : box27031_10_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram120_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram121_run box27031_10_gram121_left_eq box27031_10_gram121_right_eq box27031_10_gram122_checked box27031_10_gram133_checked

private def box27031_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram120_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_10_gram144_run0 : Option (Grid 12) := box27031_10_gram144_run0Rows.map Grid.ofRows
private theorem box27031_10_gram144_run0_eq : (box27031_10_gram120_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_10_gram144_run0 := by decide +kernel

private theorem box27031_10_gram144_run : box27031_10_gram120_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_10_gram144_run0 :=
  box27031_10_gram144_run0_eq

private def box27031_10_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram144_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram144_left : Option (Grid 12) := box27031_10_gram144_leftRows.map Grid.ofRows
private theorem box27031_10_gram144_left_eq : splitChild? row27031Orientation.signs box27031_10_gram144_run0 0 0 4 7 (-161990188302143) false = box27031_10_gram144_left := by decide +kernel

private def box27031_10_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram144_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram144_right : Option (Grid 12) := box27031_10_gram144_rightRows.map Grid.ofRows
private theorem box27031_10_gram144_right_eq : splitChild? row27031Orientation.signs box27031_10_gram144_run0 0 0 4 7 (-161990188302143) true = box27031_10_gram144_right := by decide +kernel

private def box27031_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram144_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_10_gram145_run0 : Option (Grid 12) := box27031_10_gram145_run0Rows.map Grid.ofRows
private theorem box27031_10_gram145_run0_eq : (box27031_10_gram144_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_10_gram145_run0 := by decide +kernel

private theorem box27031_10_gram145_run : box27031_10_gram144_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_10_gram145_run0 :=
  box27031_10_gram145_run0_eq

private def box27031_10_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram145_run0 0 0 0 10 (-90626253487276) false).map Grid.toRows)
private def box27031_10_gram145_left : Option (Grid 12) := box27031_10_gram145_leftRows.map Grid.ofRows
private theorem box27031_10_gram145_left_eq : splitChild? row27031Orientation.signs box27031_10_gram145_run0 0 0 0 10 (-90626253487276) false = box27031_10_gram145_left := by decide +kernel

private def box27031_10_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram145_run0 0 0 0 10 (-90626253487276) true).map Grid.toRows)
private def box27031_10_gram145_right : Option (Grid 12) := box27031_10_gram145_rightRows.map Grid.ofRows
private theorem box27031_10_gram145_right_eq : splitChild? row27031Orientation.signs box27031_10_gram145_run0 0 0 0 10 (-90626253487276) true = box27031_10_gram145_right := by decide +kernel

private def box27031_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram145_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_10_gram146_run0 : Option (Grid 12) := box27031_10_gram146_run0Rows.map Grid.ofRows
private theorem box27031_10_gram146_run0_eq : (box27031_10_gram145_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_10_gram146_run0 := by decide +kernel

private theorem box27031_10_gram146_run : box27031_10_gram145_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_10_gram146_run0 :=
  box27031_10_gram146_run0_eq

private def box27031_10_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram146_run0 0 0 0 7 (93197953583196) false).map Grid.toRows)
private def box27031_10_gram146_left : Option (Grid 12) := box27031_10_gram146_leftRows.map Grid.ofRows
private theorem box27031_10_gram146_left_eq : splitChild? row27031Orientation.signs box27031_10_gram146_run0 0 0 0 7 (93197953583196) false = box27031_10_gram146_left := by decide +kernel

private def box27031_10_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram146_run0 0 0 0 7 (93197953583196) true).map Grid.toRows)
private def box27031_10_gram146_right : Option (Grid 12) := box27031_10_gram146_rightRows.map Grid.ofRows
private theorem box27031_10_gram146_right_eq : splitChild? row27031Orientation.signs box27031_10_gram146_run0 0 0 0 7 (93197953583196) true = box27031_10_gram146_right := by decide +kernel

private theorem box27031_10_gram147_run : box27031_10_gram146_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram146_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram146_left

private def box27031_10_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram146_left 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram147_left : Option (Grid 12) := box27031_10_gram147_leftRows.map Grid.ofRows
private theorem box27031_10_gram147_left_eq : splitChild? row27031Orientation.signs box27031_10_gram146_left 0 0 4 7 (-184920933208459) false = box27031_10_gram147_left := by decide +kernel

private def box27031_10_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram146_left 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram147_right : Option (Grid 12) := box27031_10_gram147_rightRows.map Grid.ofRows
private theorem box27031_10_gram147_right_eq : splitChild? row27031Orientation.signs box27031_10_gram146_left 0 0 4 7 (-184920933208459) true = box27031_10_gram147_right := by decide +kernel

private def box27031_10_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram147_left.bind (run row27031Orientation.signs 9 0x70949074904190a7a97491747140a4977194))).map Grid.toRows)
private def box27031_10_gram148_run0 : Option (Grid 12) := box27031_10_gram148_run0Rows.map Grid.ofRows
private theorem box27031_10_gram148_run0_eq : (box27031_10_gram147_left.bind (run row27031Orientation.signs 9 0x70949074904190a7a97491747140a4977194)) = box27031_10_gram148_run0 := by decide +kernel

private theorem box27031_10_gram148_run : box27031_10_gram147_left.bind (run row27031Orientation.signs 9 0x70949074904190a7a97491747140a4977194) = box27031_10_gram148_run0 :=
  box27031_10_gram148_run0_eq

def box27031_10_gram148 : Tree 12 := .close 9 0x70949074904190a7a97491747140a4977194
private theorem box27031_10_gram148_checked : box27031_10_gram148.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram147_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram148_run (by decide +kernel)

private def box27031_10_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram147_right.bind (run row27031Orientation.signs 3 0xa074a4717140))).map Grid.toRows)
private def box27031_10_gram149_run0 : Option (Grid 12) := box27031_10_gram149_run0Rows.map Grid.ofRows
private theorem box27031_10_gram149_run0_eq : (box27031_10_gram147_right.bind (run row27031Orientation.signs 3 0xa074a4717140)) = box27031_10_gram149_run0 := by decide +kernel

private theorem box27031_10_gram149_run : box27031_10_gram147_right.bind (run row27031Orientation.signs 3 0xa074a4717140) = box27031_10_gram149_run0 :=
  box27031_10_gram149_run0_eq

def box27031_10_gram149 : Tree 12 := .close 3 0xa074a4717140
private theorem box27031_10_gram149_checked : box27031_10_gram149.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram147_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram149_run (by decide +kernel)

def box27031_10_gram147 : Tree 12 := .split 0 0x0 4 7 (-184920933208459) box27031_10_gram148 box27031_10_gram149
private theorem box27031_10_gram147_checked : box27031_10_gram147.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram146_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram147_run box27031_10_gram147_left_eq box27031_10_gram147_right_eq box27031_10_gram148_checked box27031_10_gram149_checked

private def box27031_10_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram146_right.bind (run row27031Orientation.signs 4 0x213032a0a2707320))).map Grid.toRows)
private def box27031_10_gram150_run0 : Option (Grid 12) := box27031_10_gram150_run0Rows.map Grid.ofRows
private theorem box27031_10_gram150_run0_eq : (box27031_10_gram146_right.bind (run row27031Orientation.signs 4 0x213032a0a2707320)) = box27031_10_gram150_run0 := by decide +kernel

private theorem box27031_10_gram150_run : box27031_10_gram146_right.bind (run row27031Orientation.signs 4 0x213032a0a2707320) = box27031_10_gram150_run0 :=
  box27031_10_gram150_run0_eq

private def box27031_10_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram150_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram150_left : Option (Grid 12) := box27031_10_gram150_leftRows.map Grid.ofRows
private theorem box27031_10_gram150_left_eq : splitChild? row27031Orientation.signs box27031_10_gram150_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram150_left := by decide +kernel

private def box27031_10_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram150_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram150_right : Option (Grid 12) := box27031_10_gram150_rightRows.map Grid.ofRows
private theorem box27031_10_gram150_right_eq : splitChild? row27031Orientation.signs box27031_10_gram150_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram150_right := by decide +kernel

private def box27031_10_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram150_left.bind (run row27031Orientation.signs 18 0x90439372907292317394937292a1a971907193412130917473a032a0a340a49771947140))).map Grid.toRows)
private def box27031_10_gram151_run0 : Option (Grid 12) := box27031_10_gram151_run0Rows.map Grid.ofRows
private theorem box27031_10_gram151_run0_eq : (box27031_10_gram150_left.bind (run row27031Orientation.signs 18 0x90439372907292317394937292a1a971907193412130917473a032a0a340a49771947140)) = box27031_10_gram151_run0 := by decide +kernel

private theorem box27031_10_gram151_run : box27031_10_gram150_left.bind (run row27031Orientation.signs 18 0x90439372907292317394937292a1a971907193412130917473a032a0a340a49771947140) = box27031_10_gram151_run0 :=
  box27031_10_gram151_run0_eq

def box27031_10_gram151 : Tree 12 := .close 18 0x90439372907292317394937292a1a971907193412130917473a032a0a340a49771947140
private theorem box27031_10_gram151_checked : box27031_10_gram151.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram150_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram151_run (by decide +kernel)

private def box27031_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram150_right.bind (run row27031Orientation.signs 7 0x9074907292a1a971907191747140))).map Grid.toRows)
private def box27031_10_gram152_run0 : Option (Grid 12) := box27031_10_gram152_run0Rows.map Grid.ofRows
private theorem box27031_10_gram152_run0_eq : (box27031_10_gram150_right.bind (run row27031Orientation.signs 7 0x9074907292a1a971907191747140)) = box27031_10_gram152_run0 := by decide +kernel

private theorem box27031_10_gram152_run : box27031_10_gram150_right.bind (run row27031Orientation.signs 7 0x9074907292a1a971907191747140) = box27031_10_gram152_run0 :=
  box27031_10_gram152_run0_eq

def box27031_10_gram152 : Tree 12 := .close 7 0x9074907292a1a971907191747140
private theorem box27031_10_gram152_checked : box27031_10_gram152.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram150_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram152_run (by decide +kernel)

def box27031_10_gram150 : Tree 12 := .split 4 0x213032a0a2707320 4 7 (-184920933208459) box27031_10_gram151 box27031_10_gram152
private theorem box27031_10_gram150_checked : box27031_10_gram150.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram146_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram150_run box27031_10_gram150_left_eq box27031_10_gram150_right_eq box27031_10_gram151_checked box27031_10_gram152_checked

def box27031_10_gram146 : Tree 12 := .split 1 0xa130 0 7 (93197953583196) box27031_10_gram147 box27031_10_gram150
private theorem box27031_10_gram146_checked : box27031_10_gram146.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram145_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram146_run box27031_10_gram146_left_eq box27031_10_gram146_right_eq box27031_10_gram147_checked box27031_10_gram150_checked

private def box27031_10_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram145_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_10_gram153_run0 : Option (Grid 12) := box27031_10_gram153_run0Rows.map Grid.ofRows
private theorem box27031_10_gram153_run0_eq : (box27031_10_gram145_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_10_gram153_run0 := by decide +kernel

private theorem box27031_10_gram153_run : box27031_10_gram145_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_10_gram153_run0 :=
  box27031_10_gram153_run0_eq

private def box27031_10_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram153_run0 0 0 0 7 (93197953583196) false).map Grid.toRows)
private def box27031_10_gram153_left : Option (Grid 12) := box27031_10_gram153_leftRows.map Grid.ofRows
private theorem box27031_10_gram153_left_eq : splitChild? row27031Orientation.signs box27031_10_gram153_run0 0 0 0 7 (93197953583196) false = box27031_10_gram153_left := by decide +kernel

private def box27031_10_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram153_run0 0 0 0 7 (93197953583196) true).map Grid.toRows)
private def box27031_10_gram153_right : Option (Grid 12) := box27031_10_gram153_rightRows.map Grid.ofRows
private theorem box27031_10_gram153_right_eq : splitChild? row27031Orientation.signs box27031_10_gram153_run0 0 0 0 7 (93197953583196) true = box27031_10_gram153_right := by decide +kernel

private def box27031_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram153_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_10_gram154_run0 : Option (Grid 12) := box27031_10_gram154_run0Rows.map Grid.ofRows
private theorem box27031_10_gram154_run0_eq : (box27031_10_gram153_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_10_gram154_run0 := by decide +kernel

private theorem box27031_10_gram154_run : box27031_10_gram153_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_10_gram154_run0 :=
  box27031_10_gram154_run0_eq

private def box27031_10_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram154_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram154_left : Option (Grid 12) := box27031_10_gram154_leftRows.map Grid.ofRows
private theorem box27031_10_gram154_left_eq : splitChild? row27031Orientation.signs box27031_10_gram154_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram154_left := by decide +kernel

private def box27031_10_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram154_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram154_right : Option (Grid 12) := box27031_10_gram154_rightRows.map Grid.ofRows
private theorem box27031_10_gram154_right_eq : splitChild? row27031Orientation.signs box27031_10_gram154_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram154_right := by decide +kernel

private def box27031_10_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram154_left.bind (run row27031Orientation.signs 4 0xa974a940a497a470))).map Grid.toRows)
private def box27031_10_gram155_run0 : Option (Grid 12) := box27031_10_gram155_run0Rows.map Grid.ofRows
private theorem box27031_10_gram155_run0_eq : (box27031_10_gram154_left.bind (run row27031Orientation.signs 4 0xa974a940a497a470)) = box27031_10_gram155_run0 := by decide +kernel

private theorem box27031_10_gram155_run : box27031_10_gram154_left.bind (run row27031Orientation.signs 4 0xa974a940a497a470) = box27031_10_gram155_run0 :=
  box27031_10_gram155_run0_eq

def box27031_10_gram155 : Tree 12 := .close 4 0xa974a940a497a470
private theorem box27031_10_gram155_checked : box27031_10_gram155.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram154_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram155_run (by decide +kernel)

private def box27031_10_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram154_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140))).map Grid.toRows)
private def box27031_10_gram156_run0 : Option (Grid 12) := box27031_10_gram156_run0Rows.map Grid.ofRows
private theorem box27031_10_gram156_run0_eq : (box27031_10_gram154_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140)) = box27031_10_gram156_run0 := by decide +kernel

private theorem box27031_10_gram156_run : box27031_10_gram154_right.bind (run row27031Orientation.signs 6 0x10949174907474a0a4707140) = box27031_10_gram156_run0 :=
  box27031_10_gram156_run0_eq

def box27031_10_gram156 : Tree 12 := .close 6 0x10949174907474a0a4707140
private theorem box27031_10_gram156_checked : box27031_10_gram156.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram154_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram156_run (by decide +kernel)

def box27031_10_gram154 : Tree 12 := .split 1 0x90a7 4 7 (-184920933208459) box27031_10_gram155 box27031_10_gram156
private theorem box27031_10_gram154_checked : box27031_10_gram154.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram153_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram154_run box27031_10_gram154_left_eq box27031_10_gram154_right_eq box27031_10_gram155_checked box27031_10_gram156_checked

private def box27031_10_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram153_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_10_gram157_run0 : Option (Grid 12) := box27031_10_gram157_run0Rows.map Grid.ofRows
private theorem box27031_10_gram157_run0_eq : (box27031_10_gram153_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_10_gram157_run0 := by decide +kernel

private theorem box27031_10_gram157_run : box27031_10_gram153_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_10_gram157_run0 :=
  box27031_10_gram157_run0_eq

private def box27031_10_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram157_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram157_left : Option (Grid 12) := box27031_10_gram157_leftRows.map Grid.ofRows
private theorem box27031_10_gram157_left_eq : splitChild? row27031Orientation.signs box27031_10_gram157_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram157_left := by decide +kernel

private def box27031_10_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram157_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram157_right : Option (Grid 12) := box27031_10_gram157_rightRows.map Grid.ofRows
private theorem box27031_10_gram157_right_eq : splitChild? row27031Orientation.signs box27031_10_gram157_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram157_right := by decide +kernel

private def box27031_10_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram157_left.bind (run row27031Orientation.signs 22 0x9043907293a092a0a940a340a420429790a4907292a1a97190719341a1302130917432a0a340a49771947140))).map Grid.toRows)
private def box27031_10_gram158_run0 : Option (Grid 12) := box27031_10_gram158_run0Rows.map Grid.ofRows
private theorem box27031_10_gram158_run0_eq : (box27031_10_gram157_left.bind (run row27031Orientation.signs 22 0x9043907293a092a0a940a340a420429790a4907292a1a97190719341a1302130917432a0a340a49771947140)) = box27031_10_gram158_run0 := by decide +kernel

private theorem box27031_10_gram158_run : box27031_10_gram157_left.bind (run row27031Orientation.signs 22 0x9043907293a092a0a940a340a420429790a4907292a1a97190719341a1302130917432a0a340a49771947140) = box27031_10_gram158_run0 :=
  box27031_10_gram158_run0_eq

def box27031_10_gram158 : Tree 12 := .close 22 0x9043907293a092a0a940a340a420429790a4907292a1a97190719341a1302130917432a0a340a49771947140
private theorem box27031_10_gram158_checked : box27031_10_gram158.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram157_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram158_run (by decide +kernel)

private def box27031_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram157_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_10_gram159_run0 : Option (Grid 12) := box27031_10_gram159_run0Rows.map Grid.ofRows
private theorem box27031_10_gram159_run0_eq : (box27031_10_gram157_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_10_gram159_run0 := by decide +kernel

private theorem box27031_10_gram159_run : box27031_10_gram157_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_10_gram159_run0 :=
  box27031_10_gram159_run0_eq

def box27031_10_gram159 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_10_gram159_checked : box27031_10_gram159.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram157_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram159_run (by decide +kernel)

def box27031_10_gram157 : Tree 12 := .split 2 0x90a7a270 4 7 (-184920933208459) box27031_10_gram158 box27031_10_gram159
private theorem box27031_10_gram157_checked : box27031_10_gram157.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram153_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram157_run box27031_10_gram157_left_eq box27031_10_gram157_right_eq box27031_10_gram158_checked box27031_10_gram159_checked

def box27031_10_gram153 : Tree 12 := .split 1 0xa430 0 7 (93197953583196) box27031_10_gram154 box27031_10_gram157
private theorem box27031_10_gram153_checked : box27031_10_gram153.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram145_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram153_run box27031_10_gram153_left_eq box27031_10_gram153_right_eq box27031_10_gram154_checked box27031_10_gram157_checked

def box27031_10_gram145 : Tree 12 := .split 2 0xa4977194 0 10 (-90626253487276) box27031_10_gram146 box27031_10_gram153
private theorem box27031_10_gram145_checked : box27031_10_gram145.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram144_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram145_run box27031_10_gram145_left_eq box27031_10_gram145_right_eq box27031_10_gram146_checked box27031_10_gram153_checked

private theorem box27031_10_gram160_run : box27031_10_gram144_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram144_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram144_right

private def box27031_10_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram144_right 0 0 0 10 (-90626253487276) false).map Grid.toRows)
private def box27031_10_gram160_left : Option (Grid 12) := box27031_10_gram160_leftRows.map Grid.ofRows
private theorem box27031_10_gram160_left_eq : splitChild? row27031Orientation.signs box27031_10_gram144_right 0 0 0 10 (-90626253487276) false = box27031_10_gram160_left := by decide +kernel

private def box27031_10_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram144_right 0 0 0 10 (-90626253487276) true).map Grid.toRows)
private def box27031_10_gram160_right : Option (Grid 12) := box27031_10_gram160_rightRows.map Grid.ofRows
private theorem box27031_10_gram160_right_eq : splitChild? row27031Orientation.signs box27031_10_gram144_right 0 0 0 10 (-90626253487276) true = box27031_10_gram160_right := by decide +kernel

private def box27031_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram160_left.bind (run row27031Orientation.signs 2 0xa130a310))).map Grid.toRows)
private def box27031_10_gram161_run0 : Option (Grid 12) := box27031_10_gram161_run0Rows.map Grid.ofRows
private theorem box27031_10_gram161_run0_eq : (box27031_10_gram160_left.bind (run row27031Orientation.signs 2 0xa130a310)) = box27031_10_gram161_run0 := by decide +kernel

private theorem box27031_10_gram161_run : box27031_10_gram160_left.bind (run row27031Orientation.signs 2 0xa130a310) = box27031_10_gram161_run0 :=
  box27031_10_gram161_run0_eq

private def box27031_10_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram161_run0 0 0 0 7 (93197953583196) false).map Grid.toRows)
private def box27031_10_gram161_left : Option (Grid 12) := box27031_10_gram161_leftRows.map Grid.ofRows
private theorem box27031_10_gram161_left_eq : splitChild? row27031Orientation.signs box27031_10_gram161_run0 0 0 0 7 (93197953583196) false = box27031_10_gram161_left := by decide +kernel

private def box27031_10_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram161_run0 0 0 0 7 (93197953583196) true).map Grid.toRows)
private def box27031_10_gram161_right : Option (Grid 12) := box27031_10_gram161_rightRows.map Grid.ofRows
private theorem box27031_10_gram161_right_eq : splitChild? row27031Orientation.signs box27031_10_gram161_run0 0 0 0 7 (93197953583196) true = box27031_10_gram161_right := by decide +kernel

private theorem box27031_10_gram162_run : box27031_10_gram161_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram161_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram161_left

private def box27031_10_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram161_left 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram162_left : Option (Grid 12) := box27031_10_gram162_leftRows.map Grid.ofRows
private theorem box27031_10_gram162_left_eq : splitChild? row27031Orientation.signs box27031_10_gram161_left 0 0 4 7 (-139059443395828) false = box27031_10_gram162_left := by decide +kernel

private def box27031_10_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram161_left 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram162_right : Option (Grid 12) := box27031_10_gram162_rightRows.map Grid.ofRows
private theorem box27031_10_gram162_right_eq : splitChild? row27031Orientation.signs box27031_10_gram161_left 0 0 4 7 (-139059443395828) true = box27031_10_gram162_right := by decide +kernel

private def box27031_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram162_left.bind (run row27031Orientation.signs 3 0x74a0a470a497))).map Grid.toRows)
private def box27031_10_gram163_run0 : Option (Grid 12) := box27031_10_gram163_run0Rows.map Grid.ofRows
private theorem box27031_10_gram163_run0_eq : (box27031_10_gram162_left.bind (run row27031Orientation.signs 3 0x74a0a470a497)) = box27031_10_gram163_run0 := by decide +kernel

private theorem box27031_10_gram163_run : box27031_10_gram162_left.bind (run row27031Orientation.signs 3 0x74a0a470a497) = box27031_10_gram163_run0 :=
  box27031_10_gram163_run0_eq

def box27031_10_gram163 : Tree 12 := .close 3 0x74a0a470a497
private theorem box27031_10_gram163_checked : box27031_10_gram163.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram162_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram163_run (by decide +kernel)

private def box27031_10_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram162_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140))).map Grid.toRows)
private def box27031_10_gram164_run0 : Option (Grid 12) := box27031_10_gram164_run0Rows.map Grid.ofRows
private theorem box27031_10_gram164_run0_eq : (box27031_10_gram162_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140)) = box27031_10_gram164_run0 := by decide +kernel

private theorem box27031_10_gram164_run : box27031_10_gram162_right.bind (run row27031Orientation.signs 6 0xa074a4717140713073417140) = box27031_10_gram164_run0 :=
  box27031_10_gram164_run0_eq

def box27031_10_gram164 : Tree 12 := .close 6 0xa074a4717140713073417140
private theorem box27031_10_gram164_checked : box27031_10_gram164.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram162_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram164_run (by decide +kernel)

def box27031_10_gram162 : Tree 12 := .split 0 0x0 4 7 (-139059443395828) box27031_10_gram163 box27031_10_gram164
private theorem box27031_10_gram162_checked : box27031_10_gram162.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram161_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram162_run box27031_10_gram162_left_eq box27031_10_gram162_right_eq box27031_10_gram163_checked box27031_10_gram164_checked

private def box27031_10_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram161_right.bind (run row27031Orientation.signs 7 0x42317130213032a0a27042707320))).map Grid.toRows)
private def box27031_10_gram165_run0 : Option (Grid 12) := box27031_10_gram165_run0Rows.map Grid.ofRows
private theorem box27031_10_gram165_run0_eq : (box27031_10_gram161_right.bind (run row27031Orientation.signs 7 0x42317130213032a0a27042707320)) = box27031_10_gram165_run0 := by decide +kernel

private theorem box27031_10_gram165_run : box27031_10_gram161_right.bind (run row27031Orientation.signs 7 0x42317130213032a0a27042707320) = box27031_10_gram165_run0 :=
  box27031_10_gram165_run0_eq

private def box27031_10_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram165_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram165_left : Option (Grid 12) := box27031_10_gram165_leftRows.map Grid.ofRows
private theorem box27031_10_gram165_left_eq : splitChild? row27031Orientation.signs box27031_10_gram165_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram165_left := by decide +kernel

private def box27031_10_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram165_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram165_right : Option (Grid 12) := box27031_10_gram165_rightRows.map Grid.ofRows
private theorem box27031_10_gram165_right_eq : splitChild? row27031Orientation.signs box27031_10_gram165_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram165_right := by decide +kernel

private def box27031_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram165_left.bind (run row27031Orientation.signs 16 0x947292a1a97174a042a0a470a270a1409174a074a47171402140a49771944270))).map Grid.toRows)
private def box27031_10_gram166_run0 : Option (Grid 12) := box27031_10_gram166_run0Rows.map Grid.ofRows
private theorem box27031_10_gram166_run0_eq : (box27031_10_gram165_left.bind (run row27031Orientation.signs 16 0x947292a1a97174a042a0a470a270a1409174a074a47171402140a49771944270)) = box27031_10_gram166_run0 := by decide +kernel

private theorem box27031_10_gram166_run : box27031_10_gram165_left.bind (run row27031Orientation.signs 16 0x947292a1a97174a042a0a470a270a1409174a074a47171402140a49771944270) = box27031_10_gram166_run0 :=
  box27031_10_gram166_run0_eq

def box27031_10_gram166 : Tree 12 := .close 16 0x947292a1a97174a042a0a470a270a1409174a074a47171402140a49771944270
private theorem box27031_10_gram166_checked : box27031_10_gram166.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram165_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram166_run (by decide +kernel)

private def box27031_10_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram165_right.bind (run row27031Orientation.signs 13 0x947292a1a97142a0a470a270a14091742174a074a47142707140))).map Grid.toRows)
private def box27031_10_gram167_run0 : Option (Grid 12) := box27031_10_gram167_run0Rows.map Grid.ofRows
private theorem box27031_10_gram167_run0_eq : (box27031_10_gram165_right.bind (run row27031Orientation.signs 13 0x947292a1a97142a0a470a270a14091742174a074a47142707140)) = box27031_10_gram167_run0 := by decide +kernel

private theorem box27031_10_gram167_run : box27031_10_gram165_right.bind (run row27031Orientation.signs 13 0x947292a1a97142a0a470a270a14091742174a074a47142707140) = box27031_10_gram167_run0 :=
  box27031_10_gram167_run0_eq

def box27031_10_gram167 : Tree 12 := .close 13 0x947292a1a97142a0a470a270a14091742174a074a47142707140
private theorem box27031_10_gram167_checked : box27031_10_gram167.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram165_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram167_run (by decide +kernel)

def box27031_10_gram165 : Tree 12 := .split 7 0x42317130213032a0a27042707320 4 7 (-139059443395828) box27031_10_gram166 box27031_10_gram167
private theorem box27031_10_gram165_checked : box27031_10_gram165.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram161_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram165_run box27031_10_gram165_left_eq box27031_10_gram165_right_eq box27031_10_gram166_checked box27031_10_gram167_checked

def box27031_10_gram161 : Tree 12 := .split 2 0xa130a310 0 7 (93197953583196) box27031_10_gram162 box27031_10_gram165
private theorem box27031_10_gram161_checked : box27031_10_gram161.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram160_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram161_run box27031_10_gram161_left_eq box27031_10_gram161_right_eq box27031_10_gram162_checked box27031_10_gram165_checked

private def box27031_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram160_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_10_gram168_run0 : Option (Grid 12) := box27031_10_gram168_run0Rows.map Grid.ofRows
private theorem box27031_10_gram168_run0_eq : (box27031_10_gram160_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_10_gram168_run0 := by decide +kernel

private theorem box27031_10_gram168_run : box27031_10_gram160_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_10_gram168_run0 :=
  box27031_10_gram168_run0_eq

private def box27031_10_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram168_run0 0 0 0 7 (93197953583196) false).map Grid.toRows)
private def box27031_10_gram168_left : Option (Grid 12) := box27031_10_gram168_leftRows.map Grid.ofRows
private theorem box27031_10_gram168_left_eq : splitChild? row27031Orientation.signs box27031_10_gram168_run0 0 0 0 7 (93197953583196) false = box27031_10_gram168_left := by decide +kernel

private def box27031_10_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram168_run0 0 0 0 7 (93197953583196) true).map Grid.toRows)
private def box27031_10_gram168_right : Option (Grid 12) := box27031_10_gram168_rightRows.map Grid.ofRows
private theorem box27031_10_gram168_right_eq : splitChild? row27031Orientation.signs box27031_10_gram168_run0 0 0 0 7 (93197953583196) true = box27031_10_gram168_right := by decide +kernel

private def box27031_10_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram168_left.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470))).map Grid.toRows)
private def box27031_10_gram169_run0 : Option (Grid 12) := box27031_10_gram169_run0Rows.map Grid.ofRows
private theorem box27031_10_gram169_run0_eq : (box27031_10_gram168_left.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470)) = box27031_10_gram169_run0 := by decide +kernel

private theorem box27031_10_gram169_run : box27031_10_gram168_left.bind (run row27031Orientation.signs 6 0xa47074a9a497a97474a0a470) = box27031_10_gram169_run0 :=
  box27031_10_gram169_run0_eq

def box27031_10_gram169 : Tree 12 := .close 6 0xa47074a9a497a97474a0a470
private theorem box27031_10_gram169_checked : box27031_10_gram169.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram168_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram169_run (by decide +kernel)

private def box27031_10_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram168_right.bind (run row27031Orientation.signs 22 0x109790a4a97491749074907292a1a971a470a1407140214074a971a4a974917442a0a470a270714071307320))).map Grid.toRows)
private def box27031_10_gram170_run0 : Option (Grid 12) := box27031_10_gram170_run0Rows.map Grid.ofRows
private theorem box27031_10_gram170_run0_eq : (box27031_10_gram168_right.bind (run row27031Orientation.signs 22 0x109790a4a97491749074907292a1a971a470a1407140214074a971a4a974917442a0a470a270714071307320)) = box27031_10_gram170_run0 := by decide +kernel

private theorem box27031_10_gram170_run : box27031_10_gram168_right.bind (run row27031Orientation.signs 22 0x109790a4a97491749074907292a1a971a470a1407140214074a971a4a974917442a0a470a270714071307320) = box27031_10_gram170_run0 :=
  box27031_10_gram170_run0_eq

def box27031_10_gram170 : Tree 12 := .close 22 0x109790a4a97491749074907292a1a971a470a1407140214074a971a4a974917442a0a470a270714071307320
private theorem box27031_10_gram170_checked : box27031_10_gram170.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram168_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram170_run (by decide +kernel)

def box27031_10_gram168 : Tree 12 := .split 1 0xa430 0 7 (93197953583196) box27031_10_gram169 box27031_10_gram170
private theorem box27031_10_gram168_checked : box27031_10_gram168.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram160_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram168_run box27031_10_gram168_left_eq box27031_10_gram168_right_eq box27031_10_gram169_checked box27031_10_gram170_checked

def box27031_10_gram160 : Tree 12 := .split 0 0x0 0 10 (-90626253487276) box27031_10_gram161 box27031_10_gram168
private theorem box27031_10_gram160_checked : box27031_10_gram160.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram144_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram160_run box27031_10_gram160_left_eq box27031_10_gram160_right_eq box27031_10_gram161_checked box27031_10_gram168_checked

def box27031_10_gram144 : Tree 12 := .split 1 0x7340 4 7 (-161990188302143) box27031_10_gram145 box27031_10_gram160
private theorem box27031_10_gram144_checked : box27031_10_gram144.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram120_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram144_run box27031_10_gram144_left_eq box27031_10_gram144_right_eq box27031_10_gram145_checked box27031_10_gram160_checked

def box27031_10_gram120 : Tree 12 := .split 0 0x0 0 7 (70267208676881) box27031_10_gram121 box27031_10_gram144
private theorem box27031_10_gram120_checked : box27031_10_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram119_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram120_run box27031_10_gram120_left_eq box27031_10_gram120_right_eq box27031_10_gram121_checked box27031_10_gram144_checked

private def box27031_10_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram119_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_10_gram171_run0 : Option (Grid 12) := box27031_10_gram171_run0Rows.map Grid.ofRows
private theorem box27031_10_gram171_run0_eq : (box27031_10_gram119_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_10_gram171_run0 := by decide +kernel

private theorem box27031_10_gram171_run : box27031_10_gram119_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_10_gram171_run0 :=
  box27031_10_gram171_run0_eq

private def box27031_10_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram171_run0 0 0 0 7 (70267208676881) false).map Grid.toRows)
private def box27031_10_gram171_left : Option (Grid 12) := box27031_10_gram171_leftRows.map Grid.ofRows
private theorem box27031_10_gram171_left_eq : splitChild? row27031Orientation.signs box27031_10_gram171_run0 0 0 0 7 (70267208676881) false = box27031_10_gram171_left := by decide +kernel

private def box27031_10_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram171_run0 0 0 0 7 (70267208676881) true).map Grid.toRows)
private def box27031_10_gram171_right : Option (Grid 12) := box27031_10_gram171_rightRows.map Grid.ofRows
private theorem box27031_10_gram171_right_eq : splitChild? row27031Orientation.signs box27031_10_gram171_run0 0 0 0 7 (70267208676881) true = box27031_10_gram171_right := by decide +kernel

private def box27031_10_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram171_left.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_10_gram172_run0 : Option (Grid 12) := box27031_10_gram172_run0Rows.map Grid.ofRows
private theorem box27031_10_gram172_run0_eq : (box27031_10_gram171_left.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_10_gram172_run0 := by decide +kernel

private theorem box27031_10_gram172_run : box27031_10_gram171_left.bind (run row27031Orientation.signs 1 0x90a7) = box27031_10_gram172_run0 :=
  box27031_10_gram172_run0_eq

private def box27031_10_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram172_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram172_left : Option (Grid 12) := box27031_10_gram172_leftRows.map Grid.ofRows
private theorem box27031_10_gram172_left_eq : splitChild? row27031Orientation.signs box27031_10_gram172_run0 0 0 4 7 (-161990188302143) false = box27031_10_gram172_left := by decide +kernel

private def box27031_10_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram172_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram172_right : Option (Grid 12) := box27031_10_gram172_rightRows.map Grid.ofRows
private theorem box27031_10_gram172_right_eq : splitChild? row27031Orientation.signs box27031_10_gram172_run0 0 0 4 7 (-161990188302143) true = box27031_10_gram172_right := by decide +kernel

private def box27031_10_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram172_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470))).map Grid.toRows)
private def box27031_10_gram173_run0 : Option (Grid 12) := box27031_10_gram173_run0Rows.map Grid.ofRows
private theorem box27031_10_gram173_run0_eq : (box27031_10_gram172_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470)) = box27031_10_gram173_run0 := by decide +kernel

private theorem box27031_10_gram173_run : box27031_10_gram172_left.bind (run row27031Orientation.signs 4 0xa497a940a497a470) = box27031_10_gram173_run0 :=
  box27031_10_gram173_run0_eq

def box27031_10_gram173 : Tree 12 := .close 4 0xa497a940a497a470
private theorem box27031_10_gram173_checked : box27031_10_gram173.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram172_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram173_run (by decide +kernel)

private def box27031_10_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram172_right.bind (run row27031Orientation.signs 10 0xa094a974a074907474a0a47074a9a49774a0a470))).map Grid.toRows)
private def box27031_10_gram174_run0 : Option (Grid 12) := box27031_10_gram174_run0Rows.map Grid.ofRows
private theorem box27031_10_gram174_run0_eq : (box27031_10_gram172_right.bind (run row27031Orientation.signs 10 0xa094a974a074907474a0a47074a9a49774a0a470)) = box27031_10_gram174_run0 := by decide +kernel

private theorem box27031_10_gram174_run : box27031_10_gram172_right.bind (run row27031Orientation.signs 10 0xa094a974a074907474a0a47074a9a49774a0a470) = box27031_10_gram174_run0 :=
  box27031_10_gram174_run0_eq

def box27031_10_gram174 : Tree 12 := .close 10 0xa094a974a074907474a0a47074a9a49774a0a470
private theorem box27031_10_gram174_checked : box27031_10_gram174.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram172_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram174_run (by decide +kernel)

def box27031_10_gram172 : Tree 12 := .split 1 0x90a7 4 7 (-161990188302143) box27031_10_gram173 box27031_10_gram174
private theorem box27031_10_gram172_checked : box27031_10_gram172.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram171_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram172_run box27031_10_gram172_left_eq box27031_10_gram172_right_eq box27031_10_gram173_checked box27031_10_gram174_checked

private def box27031_10_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram171_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_10_gram175_run0 : Option (Grid 12) := box27031_10_gram175_run0Rows.map Grid.ofRows
private theorem box27031_10_gram175_run0_eq : (box27031_10_gram171_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_10_gram175_run0 := by decide +kernel

private theorem box27031_10_gram175_run : box27031_10_gram171_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_10_gram175_run0 :=
  box27031_10_gram175_run0_eq

private def box27031_10_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram175_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram175_left : Option (Grid 12) := box27031_10_gram175_leftRows.map Grid.ofRows
private theorem box27031_10_gram175_left_eq : splitChild? row27031Orientation.signs box27031_10_gram175_run0 0 0 4 7 (-161990188302143) false = box27031_10_gram175_left := by decide +kernel

private def box27031_10_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram175_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram175_right : Option (Grid 12) := box27031_10_gram175_rightRows.map Grid.ofRows
private theorem box27031_10_gram175_right_eq : splitChild? row27031Orientation.signs box27031_10_gram175_run0 0 0 4 7 (-161990188302143) true = box27031_10_gram175_right := by decide +kernel

private def box27031_10_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram175_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_10_gram176_run0 : Option (Grid 12) := box27031_10_gram176_run0Rows.map Grid.ofRows
private theorem box27031_10_gram176_run0_eq : (box27031_10_gram175_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_10_gram176_run0 := by decide +kernel

private theorem box27031_10_gram176_run : box27031_10_gram175_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_10_gram176_run0 :=
  box27031_10_gram176_run0_eq

private def box27031_10_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram176_run0 0 0 0 10 (-43736083636276) false).map Grid.toRows)
private def box27031_10_gram176_left : Option (Grid 12) := box27031_10_gram176_leftRows.map Grid.ofRows
private theorem box27031_10_gram176_left_eq : splitChild? row27031Orientation.signs box27031_10_gram176_run0 0 0 0 10 (-43736083636276) false = box27031_10_gram176_left := by decide +kernel

private def box27031_10_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram176_run0 0 0 0 10 (-43736083636276) true).map Grid.toRows)
private def box27031_10_gram176_right : Option (Grid 12) := box27031_10_gram176_rightRows.map Grid.ofRows
private theorem box27031_10_gram176_right_eq : splitChild? row27031Orientation.signs box27031_10_gram176_run0 0 0 0 10 (-43736083636276) true = box27031_10_gram176_right := by decide +kernel

private theorem box27031_10_gram177_run : box27031_10_gram176_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram176_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram176_left

private def box27031_10_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram176_left 0 0 0 7 (93197953583196) false).map Grid.toRows)
private def box27031_10_gram177_left : Option (Grid 12) := box27031_10_gram177_leftRows.map Grid.ofRows
private theorem box27031_10_gram177_left_eq : splitChild? row27031Orientation.signs box27031_10_gram176_left 0 0 0 7 (93197953583196) false = box27031_10_gram177_left := by decide +kernel

private def box27031_10_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram176_left 0 0 0 7 (93197953583196) true).map Grid.toRows)
private def box27031_10_gram177_right : Option (Grid 12) := box27031_10_gram177_rightRows.map Grid.ofRows
private theorem box27031_10_gram177_right_eq : splitChild? row27031Orientation.signs box27031_10_gram176_left 0 0 0 7 (93197953583196) true = box27031_10_gram177_right := by decide +kernel

private def box27031_10_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram177_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470))).map Grid.toRows)
private def box27031_10_gram178_run0 : Option (Grid 12) := box27031_10_gram178_run0Rows.map Grid.ofRows
private theorem box27031_10_gram178_run0_eq : (box27031_10_gram177_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470)) = box27031_10_gram178_run0 := by decide +kernel

private theorem box27031_10_gram178_run : box27031_10_gram177_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470) = box27031_10_gram178_run0 :=
  box27031_10_gram178_run0_eq

def box27031_10_gram178 : Tree 12 := .close 4 0xa497a94090a7a470
private theorem box27031_10_gram178_checked : box27031_10_gram178.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram177_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram178_run (by decide +kernel)

private def box27031_10_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram177_right.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_10_gram179_run0 : Option (Grid 12) := box27031_10_gram179_run0Rows.map Grid.ofRows
private theorem box27031_10_gram179_run0_eq : (box27031_10_gram177_right.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_10_gram179_run0 := by decide +kernel

private theorem box27031_10_gram179_run : box27031_10_gram177_right.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_10_gram179_run0 :=
  box27031_10_gram179_run0_eq

private def box27031_10_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram179_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram179_left : Option (Grid 12) := box27031_10_gram179_leftRows.map Grid.ofRows
private theorem box27031_10_gram179_left_eq : splitChild? row27031Orientation.signs box27031_10_gram179_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram179_left := by decide +kernel

private def box27031_10_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram179_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram179_right : Option (Grid 12) := box27031_10_gram179_rightRows.map Grid.ofRows
private theorem box27031_10_gram179_right_eq : splitChild? row27031Orientation.signs box27031_10_gram179_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram179_right := by decide +kernel

private def box27031_10_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram179_left.bind (run row27031Orientation.signs 6 0x907292a090a4a974a497a470))).map Grid.toRows)
private def box27031_10_gram180_run0 : Option (Grid 12) := box27031_10_gram180_run0Rows.map Grid.ofRows
private theorem box27031_10_gram180_run0_eq : (box27031_10_gram179_left.bind (run row27031Orientation.signs 6 0x907292a090a4a974a497a470)) = box27031_10_gram180_run0 := by decide +kernel

private theorem box27031_10_gram180_run : box27031_10_gram179_left.bind (run row27031Orientation.signs 6 0x907292a090a4a974a497a470) = box27031_10_gram180_run0 :=
  box27031_10_gram180_run0_eq

def box27031_10_gram180 : Tree 12 := .close 6 0x907292a090a4a974a497a470
private theorem box27031_10_gram180_checked : box27031_10_gram180.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram179_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram180_run (by decide +kernel)

private def box27031_10_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram179_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470))).map Grid.toRows)
private def box27031_10_gram181_run0 : Option (Grid 12) := box27031_10_gram181_run0Rows.map Grid.ofRows
private theorem box27031_10_gram181_run0_eq : (box27031_10_gram179_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470)) = box27031_10_gram181_run0 := by decide +kernel

private theorem box27031_10_gram181_run : box27031_10_gram179_right.bind (run row27031Orientation.signs 6 0x209792a490a4a97442a0a470) = box27031_10_gram181_run0 :=
  box27031_10_gram181_run0_eq

def box27031_10_gram181 : Tree 12 := .close 6 0x209792a490a4a97442a0a470
private theorem box27031_10_gram181_checked : box27031_10_gram181.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram179_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram181_run (by decide +kernel)

def box27031_10_gram179 : Tree 12 := .split 2 0x90a7a270 4 7 (-184920933208459) box27031_10_gram180 box27031_10_gram181
private theorem box27031_10_gram179_checked : box27031_10_gram179.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram177_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram179_run box27031_10_gram179_left_eq box27031_10_gram179_right_eq box27031_10_gram180_checked box27031_10_gram181_checked

def box27031_10_gram177 : Tree 12 := .split 0 0x0 0 7 (93197953583196) box27031_10_gram178 box27031_10_gram179
private theorem box27031_10_gram177_checked : box27031_10_gram177.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram176_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram177_run box27031_10_gram177_left_eq box27031_10_gram177_right_eq box27031_10_gram178_checked box27031_10_gram179_checked

private theorem box27031_10_gram182_run : box27031_10_gram176_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram176_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram176_right

private def box27031_10_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram176_right 0 0 0 7 (93197953583196) false).map Grid.toRows)
private def box27031_10_gram182_left : Option (Grid 12) := box27031_10_gram182_leftRows.map Grid.ofRows
private theorem box27031_10_gram182_left_eq : splitChild? row27031Orientation.signs box27031_10_gram176_right 0 0 0 7 (93197953583196) false = box27031_10_gram182_left := by decide +kernel

private def box27031_10_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram176_right 0 0 0 7 (93197953583196) true).map Grid.toRows)
private def box27031_10_gram182_right : Option (Grid 12) := box27031_10_gram182_rightRows.map Grid.ofRows
private theorem box27031_10_gram182_right_eq : splitChild? row27031Orientation.signs box27031_10_gram176_right 0 0 0 7 (93197953583196) true = box27031_10_gram182_right := by decide +kernel

private def box27031_10_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram182_left.bind (run row27031Orientation.signs 8 0x91747130734073a0a34090a7a470a270))).map Grid.toRows)
private def box27031_10_gram183_run0 : Option (Grid 12) := box27031_10_gram183_run0Rows.map Grid.ofRows
private theorem box27031_10_gram183_run0_eq : (box27031_10_gram182_left.bind (run row27031Orientation.signs 8 0x91747130734073a0a34090a7a470a270)) = box27031_10_gram183_run0 := by decide +kernel

private theorem box27031_10_gram183_run : box27031_10_gram182_left.bind (run row27031Orientation.signs 8 0x91747130734073a0a34090a7a470a270) = box27031_10_gram183_run0 :=
  box27031_10_gram183_run0_eq

private def box27031_10_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram183_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram183_left : Option (Grid 12) := box27031_10_gram183_leftRows.map Grid.ofRows
private theorem box27031_10_gram183_left_eq : splitChild? row27031Orientation.signs box27031_10_gram183_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram183_left := by decide +kernel

private def box27031_10_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram183_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram183_right : Option (Grid 12) := box27031_10_gram183_rightRows.map Grid.ofRows
private theorem box27031_10_gram183_right_eq : splitChild? row27031Orientation.signs box27031_10_gram183_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram183_right := by decide +kernel

private def box27031_10_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram183_left.bind (run row27031Orientation.signs 7 0x9074907292a090a4a97490717140))).map Grid.toRows)
private def box27031_10_gram184_run0 : Option (Grid 12) := box27031_10_gram184_run0Rows.map Grid.ofRows
private theorem box27031_10_gram184_run0_eq : (box27031_10_gram183_left.bind (run row27031Orientation.signs 7 0x9074907292a090a4a97490717140)) = box27031_10_gram184_run0 := by decide +kernel

private theorem box27031_10_gram184_run : box27031_10_gram183_left.bind (run row27031Orientation.signs 7 0x9074907292a090a4a97490717140) = box27031_10_gram184_run0 :=
  box27031_10_gram184_run0_eq

def box27031_10_gram184 : Tree 12 := .close 7 0x9074907292a090a4a97490717140
private theorem box27031_10_gram184_checked : box27031_10_gram184.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram183_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram184_run (by decide +kernel)

private def box27031_10_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram183_right.bind (run row27031Orientation.signs 5 0xa094a9749071a4707140))).map Grid.toRows)
private def box27031_10_gram185_run0 : Option (Grid 12) := box27031_10_gram185_run0Rows.map Grid.ofRows
private theorem box27031_10_gram185_run0_eq : (box27031_10_gram183_right.bind (run row27031Orientation.signs 5 0xa094a9749071a4707140)) = box27031_10_gram185_run0 := by decide +kernel

private theorem box27031_10_gram185_run : box27031_10_gram183_right.bind (run row27031Orientation.signs 5 0xa094a9749071a4707140) = box27031_10_gram185_run0 :=
  box27031_10_gram185_run0_eq

def box27031_10_gram185 : Tree 12 := .close 5 0xa094a9749071a4707140
private theorem box27031_10_gram185_checked : box27031_10_gram185.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram183_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram185_run (by decide +kernel)

def box27031_10_gram183 : Tree 12 := .split 8 0x91747130734073a0a34090a7a470a270 4 7 (-184920933208459) box27031_10_gram184 box27031_10_gram185
private theorem box27031_10_gram183_checked : box27031_10_gram183.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram182_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram183_run box27031_10_gram183_left_eq box27031_10_gram183_right_eq box27031_10_gram184_checked box27031_10_gram185_checked

private def box27031_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram182_right.bind (run row27031Orientation.signs 2 0xa2707320))).map Grid.toRows)
private def box27031_10_gram186_run0 : Option (Grid 12) := box27031_10_gram186_run0Rows.map Grid.ofRows
private theorem box27031_10_gram186_run0_eq : (box27031_10_gram182_right.bind (run row27031Orientation.signs 2 0xa2707320)) = box27031_10_gram186_run0 := by decide +kernel

private theorem box27031_10_gram186_run : box27031_10_gram182_right.bind (run row27031Orientation.signs 2 0xa2707320) = box27031_10_gram186_run0 :=
  box27031_10_gram186_run0_eq

private def box27031_10_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram186_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram186_left : Option (Grid 12) := box27031_10_gram186_leftRows.map Grid.ofRows
private theorem box27031_10_gram186_left_eq : splitChild? row27031Orientation.signs box27031_10_gram186_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram186_left := by decide +kernel

private def box27031_10_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram186_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram186_right : Option (Grid 12) := box27031_10_gram186_rightRows.map Grid.ofRows
private theorem box27031_10_gram186_right_eq : splitChild? row27031Orientation.signs box27031_10_gram186_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram186_right := by decide +kernel

private def box27031_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram186_left.bind (run row27031Orientation.signs 20 0x904393729072934192a0914090a4a9749174907232a0a34092a790a7a4977194a974a47073407140))).map Grid.toRows)
private def box27031_10_gram187_run0 : Option (Grid 12) := box27031_10_gram187_run0Rows.map Grid.ofRows
private theorem box27031_10_gram187_run0_eq : (box27031_10_gram186_left.bind (run row27031Orientation.signs 20 0x904393729072934192a0914090a4a9749174907232a0a34092a790a7a4977194a974a47073407140)) = box27031_10_gram187_run0 := by decide +kernel

private theorem box27031_10_gram187_run : box27031_10_gram186_left.bind (run row27031Orientation.signs 20 0x904393729072934192a0914090a4a9749174907232a0a34092a790a7a4977194a974a47073407140) = box27031_10_gram187_run0 :=
  box27031_10_gram187_run0_eq

def box27031_10_gram187 : Tree 12 := .close 20 0x904393729072934192a0914090a4a9749174907232a0a34092a790a7a4977194a974a47073407140
private theorem box27031_10_gram187_checked : box27031_10_gram187.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram186_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram187_run (by decide +kernel)

private def box27031_10_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram186_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470))).map Grid.toRows)
private def box27031_10_gram188_run0 : Option (Grid 12) := box27031_10_gram188_run0Rows.map Grid.ofRows
private theorem box27031_10_gram188_run0_eq : (box27031_10_gram186_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470)) = box27031_10_gram188_run0 := by decide +kernel

private theorem box27031_10_gram188_run : box27031_10_gram186_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470) = box27031_10_gram188_run0 :=
  box27031_10_gram188_run0_eq

def box27031_10_gram188 : Tree 12 := .close 5 0x429792a4a97442a0a470
private theorem box27031_10_gram188_checked : box27031_10_gram188.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram186_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram188_run (by decide +kernel)

def box27031_10_gram186 : Tree 12 := .split 2 0xa2707320 4 7 (-184920933208459) box27031_10_gram187 box27031_10_gram188
private theorem box27031_10_gram186_checked : box27031_10_gram186.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram182_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram186_run box27031_10_gram186_left_eq box27031_10_gram186_right_eq box27031_10_gram187_checked box27031_10_gram188_checked

def box27031_10_gram182 : Tree 12 := .split 0 0x0 0 7 (93197953583196) box27031_10_gram183 box27031_10_gram186
private theorem box27031_10_gram182_checked : box27031_10_gram182.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram176_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram182_run box27031_10_gram182_left_eq box27031_10_gram182_right_eq box27031_10_gram183_checked box27031_10_gram186_checked

def box27031_10_gram176 : Tree 12 := .split 1 0xa497 0 10 (-43736083636276) box27031_10_gram177 box27031_10_gram182
private theorem box27031_10_gram176_checked : box27031_10_gram176.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram175_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram176_run box27031_10_gram176_left_eq box27031_10_gram176_right_eq box27031_10_gram177_checked box27031_10_gram182_checked

private def box27031_10_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram175_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_10_gram189_run0 : Option (Grid 12) := box27031_10_gram189_run0Rows.map Grid.ofRows
private theorem box27031_10_gram189_run0_eq : (box27031_10_gram175_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_10_gram189_run0 := by decide +kernel

private theorem box27031_10_gram189_run : box27031_10_gram175_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_10_gram189_run0 :=
  box27031_10_gram189_run0_eq

private def box27031_10_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram189_run0 0 0 0 10 (-43736083636276) false).map Grid.toRows)
private def box27031_10_gram189_left : Option (Grid 12) := box27031_10_gram189_leftRows.map Grid.ofRows
private theorem box27031_10_gram189_left_eq : splitChild? row27031Orientation.signs box27031_10_gram189_run0 0 0 0 10 (-43736083636276) false = box27031_10_gram189_left := by decide +kernel

private def box27031_10_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram189_run0 0 0 0 10 (-43736083636276) true).map Grid.toRows)
private def box27031_10_gram189_right : Option (Grid 12) := box27031_10_gram189_rightRows.map Grid.ofRows
private theorem box27031_10_gram189_right_eq : splitChild? row27031Orientation.signs box27031_10_gram189_run0 0 0 0 10 (-43736083636276) true = box27031_10_gram189_right := by decide +kernel

private def box27031_10_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram189_left.bind (run row27031Orientation.signs 17 0x40a7a497a940907292a1a97190417140917471a0713073a021a0a340a140a470a270))).map Grid.toRows)
private def box27031_10_gram190_run0 : Option (Grid 12) := box27031_10_gram190_run0Rows.map Grid.ofRows
private theorem box27031_10_gram190_run0_eq : (box27031_10_gram189_left.bind (run row27031Orientation.signs 17 0x40a7a497a940907292a1a97190417140917471a0713073a021a0a340a140a470a270)) = box27031_10_gram190_run0 := by decide +kernel

private theorem box27031_10_gram190_run : box27031_10_gram189_left.bind (run row27031Orientation.signs 17 0x40a7a497a940907292a1a97190417140917471a0713073a021a0a340a140a470a270) = box27031_10_gram190_run0 :=
  box27031_10_gram190_run0_eq

def box27031_10_gram190 : Tree 12 := .close 17 0x40a7a497a940907292a1a97190417140917471a0713073a021a0a340a140a470a270
private theorem box27031_10_gram190_checked : box27031_10_gram190.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram189_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram190_run (by decide +kernel)

private def box27031_10_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram189_right.bind (run row27031Orientation.signs 22 0xa497a940a497907292a1a940907292a1a9719041917471407130734073a021a0a340a140214042a0a470a270))).map Grid.toRows)
private def box27031_10_gram191_run0 : Option (Grid 12) := box27031_10_gram191_run0Rows.map Grid.ofRows
private theorem box27031_10_gram191_run0_eq : (box27031_10_gram189_right.bind (run row27031Orientation.signs 22 0xa497a940a497907292a1a940907292a1a9719041917471407130734073a021a0a340a140214042a0a470a270)) = box27031_10_gram191_run0 := by decide +kernel

private theorem box27031_10_gram191_run : box27031_10_gram189_right.bind (run row27031Orientation.signs 22 0xa497a940a497907292a1a940907292a1a9719041917471407130734073a021a0a340a140214042a0a470a270) = box27031_10_gram191_run0 :=
  box27031_10_gram191_run0_eq

def box27031_10_gram191 : Tree 12 := .close 22 0xa497a940a497907292a1a940907292a1a9719041917471407130734073a021a0a340a140214042a0a470a270
private theorem box27031_10_gram191_checked : box27031_10_gram191.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram189_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram191_run (by decide +kernel)

def box27031_10_gram189 : Tree 12 := .split 1 0x7140 0 10 (-43736083636276) box27031_10_gram190 box27031_10_gram191
private theorem box27031_10_gram189_checked : box27031_10_gram189.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram175_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram189_run box27031_10_gram189_left_eq box27031_10_gram189_right_eq box27031_10_gram190_checked box27031_10_gram191_checked

def box27031_10_gram175 : Tree 12 := .split 1 0x7340 4 7 (-161990188302143) box27031_10_gram176 box27031_10_gram189
private theorem box27031_10_gram175_checked : box27031_10_gram175.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram171_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram175_run box27031_10_gram175_left_eq box27031_10_gram175_right_eq box27031_10_gram176_checked box27031_10_gram189_checked

def box27031_10_gram171 : Tree 12 := .split 1 0xa430 0 7 (70267208676881) box27031_10_gram172 box27031_10_gram175
private theorem box27031_10_gram171_checked : box27031_10_gram171.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram119_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram171_run box27031_10_gram171_left_eq box27031_10_gram171_right_eq box27031_10_gram172_checked box27031_10_gram175_checked

def box27031_10_gram119 : Tree 12 := .split 2 0xa4977194 0 10 (-67181168561776) box27031_10_gram120 box27031_10_gram171
private theorem box27031_10_gram119_checked : box27031_10_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram118_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram119_run box27031_10_gram119_left_eq box27031_10_gram119_right_eq box27031_10_gram120_checked box27031_10_gram171_checked

private theorem box27031_10_gram192_run : box27031_10_gram118_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram118_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram118_right

private def box27031_10_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram118_right 0 0 0 10 (-67181168561776) false).map Grid.toRows)
private def box27031_10_gram192_left : Option (Grid 12) := box27031_10_gram192_leftRows.map Grid.ofRows
private theorem box27031_10_gram192_left_eq : splitChild? row27031Orientation.signs box27031_10_gram118_right 0 0 0 10 (-67181168561776) false = box27031_10_gram192_left := by decide +kernel

private def box27031_10_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram118_right 0 0 0 10 (-67181168561776) true).map Grid.toRows)
private def box27031_10_gram192_right : Option (Grid 12) := box27031_10_gram192_rightRows.map Grid.ofRows
private theorem box27031_10_gram192_right_eq : splitChild? row27031Orientation.signs box27031_10_gram118_right 0 0 0 10 (-67181168561776) true = box27031_10_gram192_right := by decide +kernel

private def box27031_10_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram192_left.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_10_gram193_run0 : Option (Grid 12) := box27031_10_gram193_run0Rows.map Grid.ofRows
private theorem box27031_10_gram193_run0_eq : (box27031_10_gram192_left.bind (run row27031Orientation.signs 1 0xa410)) = box27031_10_gram193_run0 := by decide +kernel

private theorem box27031_10_gram193_run : box27031_10_gram192_left.bind (run row27031Orientation.signs 1 0xa410) = box27031_10_gram193_run0 :=
  box27031_10_gram193_run0_eq

private def box27031_10_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram193_run0 0 0 0 7 (70267208676881) false).map Grid.toRows)
private def box27031_10_gram193_left : Option (Grid 12) := box27031_10_gram193_leftRows.map Grid.ofRows
private theorem box27031_10_gram193_left_eq : splitChild? row27031Orientation.signs box27031_10_gram193_run0 0 0 0 7 (70267208676881) false = box27031_10_gram193_left := by decide +kernel

private def box27031_10_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram193_run0 0 0 0 7 (70267208676881) true).map Grid.toRows)
private def box27031_10_gram193_right : Option (Grid 12) := box27031_10_gram193_rightRows.map Grid.ofRows
private theorem box27031_10_gram193_right_eq : splitChild? row27031Orientation.signs box27031_10_gram193_run0 0 0 0 7 (70267208676881) true = box27031_10_gram193_right := by decide +kernel

private def box27031_10_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram193_left.bind (run row27031Orientation.signs 13 0xa074a041a470a430a37073407341714071307341734071407120))).map Grid.toRows)
private def box27031_10_gram194_run0 : Option (Grid 12) := box27031_10_gram194_run0Rows.map Grid.ofRows
private theorem box27031_10_gram194_run0_eq : (box27031_10_gram193_left.bind (run row27031Orientation.signs 13 0xa074a041a470a430a37073407341714071307341734071407120)) = box27031_10_gram194_run0 := by decide +kernel

private theorem box27031_10_gram194_run : box27031_10_gram193_left.bind (run row27031Orientation.signs 13 0xa074a041a470a430a37073407341714071307341734071407120) = box27031_10_gram194_run0 :=
  box27031_10_gram194_run0_eq

def box27031_10_gram194 : Tree 12 := .close 13 0xa074a041a470a430a37073407341714071307341734071407120
private theorem box27031_10_gram194_checked : box27031_10_gram194.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram193_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram194_run (by decide +kernel)

private def box27031_10_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram193_right.bind (run row27031Orientation.signs 2 0x73407120))).map Grid.toRows)
private def box27031_10_gram195_run0 : Option (Grid 12) := box27031_10_gram195_run0Rows.map Grid.ofRows
private theorem box27031_10_gram195_run0_eq : (box27031_10_gram193_right.bind (run row27031Orientation.signs 2 0x73407120)) = box27031_10_gram195_run0 := by decide +kernel

private theorem box27031_10_gram195_run : box27031_10_gram193_right.bind (run row27031Orientation.signs 2 0x73407120) = box27031_10_gram195_run0 :=
  box27031_10_gram195_run0_eq

private def box27031_10_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram195_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27031_10_gram195_left : Option (Grid 12) := box27031_10_gram195_leftRows.map Grid.ofRows
private theorem box27031_10_gram195_left_eq : splitChild? row27031Orientation.signs box27031_10_gram195_run0 0 0 4 7 (-70267208676881) false = box27031_10_gram195_left := by decide +kernel

private def box27031_10_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram195_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27031_10_gram195_right : Option (Grid 12) := box27031_10_gram195_rightRows.map Grid.ofRows
private theorem box27031_10_gram195_right_eq : splitChild? row27031Orientation.signs box27031_10_gram195_run0 0 0 4 7 (-70267208676881) true = box27031_10_gram195_right := by decide +kernel

private theorem box27031_10_gram196_run : box27031_10_gram195_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram195_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram195_left

private def box27031_10_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram195_left 0 0 0 10 (-90626253487276) false).map Grid.toRows)
private def box27031_10_gram196_left : Option (Grid 12) := box27031_10_gram196_leftRows.map Grid.ofRows
private theorem box27031_10_gram196_left_eq : splitChild? row27031Orientation.signs box27031_10_gram195_left 0 0 0 10 (-90626253487276) false = box27031_10_gram196_left := by decide +kernel

private def box27031_10_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram195_left 0 0 0 10 (-90626253487276) true).map Grid.toRows)
private def box27031_10_gram196_right : Option (Grid 12) := box27031_10_gram196_rightRows.map Grid.ofRows
private theorem box27031_10_gram196_right_eq : splitChild? row27031Orientation.signs box27031_10_gram195_left 0 0 0 10 (-90626253487276) true = box27031_10_gram196_right := by decide +kernel

private def box27031_10_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram196_left.bind (run row27031Orientation.signs 9 0x70a47084807487a084a074a0a470a430a410))).map Grid.toRows)
private def box27031_10_gram197_run0 : Option (Grid 12) := box27031_10_gram197_run0Rows.map Grid.ofRows
private theorem box27031_10_gram197_run0_eq : (box27031_10_gram196_left.bind (run row27031Orientation.signs 9 0x70a47084807487a084a074a0a470a430a410)) = box27031_10_gram197_run0 := by decide +kernel

private theorem box27031_10_gram197_run : box27031_10_gram196_left.bind (run row27031Orientation.signs 9 0x70a47084807487a084a074a0a470a430a410) = box27031_10_gram197_run0 :=
  box27031_10_gram197_run0_eq

def box27031_10_gram197 : Tree 12 := .close 9 0x70a47084807487a084a074a0a470a430a410
private theorem box27031_10_gram197_checked : box27031_10_gram197.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram196_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram197_run (by decide +kernel)

private def box27031_10_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram196_right.bind (run row27031Orientation.signs 4 0x73a0a430a130a410))).map Grid.toRows)
private def box27031_10_gram198_run0 : Option (Grid 12) := box27031_10_gram198_run0Rows.map Grid.ofRows
private theorem box27031_10_gram198_run0_eq : (box27031_10_gram196_right.bind (run row27031Orientation.signs 4 0x73a0a430a130a410)) = box27031_10_gram198_run0 := by decide +kernel

private theorem box27031_10_gram198_run : box27031_10_gram196_right.bind (run row27031Orientation.signs 4 0x73a0a430a130a410) = box27031_10_gram198_run0 :=
  box27031_10_gram198_run0_eq

private def box27031_10_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram198_run0 0 0 0 7 (93197953583196) false).map Grid.toRows)
private def box27031_10_gram198_left : Option (Grid 12) := box27031_10_gram198_leftRows.map Grid.ofRows
private theorem box27031_10_gram198_left_eq : splitChild? row27031Orientation.signs box27031_10_gram198_run0 0 0 0 7 (93197953583196) false = box27031_10_gram198_left := by decide +kernel

private def box27031_10_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram198_run0 0 0 0 7 (93197953583196) true).map Grid.toRows)
private def box27031_10_gram198_right : Option (Grid 12) := box27031_10_gram198_rightRows.map Grid.ofRows
private theorem box27031_10_gram198_right_eq : splitChild? row27031Orientation.signs box27031_10_gram198_run0 0 0 0 7 (93197953583196) true = box27031_10_gram198_right := by decide +kernel

private def box27031_10_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram198_left.bind (run row27031Orientation.signs 2 0xa074a470))).map Grid.toRows)
private def box27031_10_gram199_run0 : Option (Grid 12) := box27031_10_gram199_run0Rows.map Grid.ofRows
private theorem box27031_10_gram199_run0_eq : (box27031_10_gram198_left.bind (run row27031Orientation.signs 2 0xa074a470)) = box27031_10_gram199_run0 := by decide +kernel

private theorem box27031_10_gram199_run : box27031_10_gram198_left.bind (run row27031Orientation.signs 2 0xa074a470) = box27031_10_gram199_run0 :=
  box27031_10_gram199_run0_eq

def box27031_10_gram199 : Tree 12 := .close 2 0xa074a470
private theorem box27031_10_gram199_checked : box27031_10_gram199.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram198_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram199_run (by decide +kernel)

private def box27031_10_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram198_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_10_gram200_run0 : Option (Grid 12) := box27031_10_gram200_run0Rows.map Grid.ofRows
private theorem box27031_10_gram200_run0_eq : (box27031_10_gram198_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a471a270714071307320)) = box27031_10_gram200_run0 := by decide +kernel

private theorem box27031_10_gram200_run : box27031_10_gram198_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a471a270714071307320) = box27031_10_gram200_run0 :=
  box27031_10_gram200_run0_eq

def box27031_10_gram200 : Tree 12 := .close 10 0x4297927474a042a0a470a471a270714071307320
private theorem box27031_10_gram200_checked : box27031_10_gram200.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram198_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram200_run (by decide +kernel)

def box27031_10_gram198 : Tree 12 := .split 4 0x73a0a430a130a410 0 7 (93197953583196) box27031_10_gram199 box27031_10_gram200
private theorem box27031_10_gram198_checked : box27031_10_gram198.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram196_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram198_run box27031_10_gram198_left_eq box27031_10_gram198_right_eq box27031_10_gram199_checked box27031_10_gram200_checked

def box27031_10_gram196 : Tree 12 := .split 0 0x0 0 10 (-90626253487276) box27031_10_gram197 box27031_10_gram198
private theorem box27031_10_gram196_checked : box27031_10_gram196.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram195_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram196_run box27031_10_gram196_left_eq box27031_10_gram196_right_eq box27031_10_gram197_checked box27031_10_gram198_checked

private def box27031_10_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram195_right.bind (run row27031Orientation.signs 7 0x743173a0a34071307341a4707140))).map Grid.toRows)
private def box27031_10_gram201_run0 : Option (Grid 12) := box27031_10_gram201_run0Rows.map Grid.ofRows
private theorem box27031_10_gram201_run0_eq : (box27031_10_gram195_right.bind (run row27031Orientation.signs 7 0x743173a0a34071307341a4707140)) = box27031_10_gram201_run0 := by decide +kernel

private theorem box27031_10_gram201_run : box27031_10_gram195_right.bind (run row27031Orientation.signs 7 0x743173a0a34071307341a4707140) = box27031_10_gram201_run0 :=
  box27031_10_gram201_run0_eq

def box27031_10_gram201 : Tree 12 := .close 7 0x743173a0a34071307341a4707140
private theorem box27031_10_gram201_checked : box27031_10_gram201.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram195_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram201_run (by decide +kernel)

def box27031_10_gram195 : Tree 12 := .split 2 0x73407120 4 7 (-70267208676881) box27031_10_gram196 box27031_10_gram201
private theorem box27031_10_gram195_checked : box27031_10_gram195.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram193_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram195_run box27031_10_gram195_left_eq box27031_10_gram195_right_eq box27031_10_gram196_checked box27031_10_gram201_checked

def box27031_10_gram193 : Tree 12 := .split 1 0xa410 0 7 (70267208676881) box27031_10_gram194 box27031_10_gram195
private theorem box27031_10_gram193_checked : box27031_10_gram193.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram192_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram193_run box27031_10_gram193_left_eq box27031_10_gram193_right_eq box27031_10_gram194_checked box27031_10_gram195_checked

private def box27031_10_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram192_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_10_gram202_run0 : Option (Grid 12) := box27031_10_gram202_run0Rows.map Grid.ofRows
private theorem box27031_10_gram202_run0_eq : (box27031_10_gram192_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_10_gram202_run0 := by decide +kernel

private theorem box27031_10_gram202_run : box27031_10_gram192_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_10_gram202_run0 :=
  box27031_10_gram202_run0_eq

private def box27031_10_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram202_run0 0 0 0 7 (70267208676881) false).map Grid.toRows)
private def box27031_10_gram202_left : Option (Grid 12) := box27031_10_gram202_leftRows.map Grid.ofRows
private theorem box27031_10_gram202_left_eq : splitChild? row27031Orientation.signs box27031_10_gram202_run0 0 0 0 7 (70267208676881) false = box27031_10_gram202_left := by decide +kernel

private def box27031_10_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram202_run0 0 0 0 7 (70267208676881) true).map Grid.toRows)
private def box27031_10_gram202_right : Option (Grid 12) := box27031_10_gram202_rightRows.map Grid.ofRows
private theorem box27031_10_gram202_right_eq : splitChild? row27031Orientation.signs box27031_10_gram202_run0 0 0 0 7 (70267208676881) true = box27031_10_gram202_right := by decide +kernel

private def box27031_10_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram202_left.bind (run row27031Orientation.signs 15 0x40a8804384a0a470a43080a3a37073407341714071307341734071407120))).map Grid.toRows)
private def box27031_10_gram203_run0 : Option (Grid 12) := box27031_10_gram203_run0Rows.map Grid.ofRows
private theorem box27031_10_gram203_run0_eq : (box27031_10_gram202_left.bind (run row27031Orientation.signs 15 0x40a8804384a0a470a43080a3a37073407341714071307341734071407120)) = box27031_10_gram203_run0 := by decide +kernel

private theorem box27031_10_gram203_run : box27031_10_gram202_left.bind (run row27031Orientation.signs 15 0x40a8804384a0a470a43080a3a37073407341714071307341734071407120) = box27031_10_gram203_run0 :=
  box27031_10_gram203_run0_eq

def box27031_10_gram203 : Tree 12 := .close 15 0x40a8804384a0a470a43080a3a37073407341714071307341734071407120
private theorem box27031_10_gram203_checked : box27031_10_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram202_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram203_run (by decide +kernel)

private def box27031_10_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram202_right.bind (run row27031Orientation.signs 2 0x73407120))).map Grid.toRows)
private def box27031_10_gram204_run0 : Option (Grid 12) := box27031_10_gram204_run0Rows.map Grid.ofRows
private theorem box27031_10_gram204_run0_eq : (box27031_10_gram202_right.bind (run row27031Orientation.signs 2 0x73407120)) = box27031_10_gram204_run0 := by decide +kernel

private theorem box27031_10_gram204_run : box27031_10_gram202_right.bind (run row27031Orientation.signs 2 0x73407120) = box27031_10_gram204_run0 :=
  box27031_10_gram204_run0_eq

private def box27031_10_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram204_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27031_10_gram204_left : Option (Grid 12) := box27031_10_gram204_leftRows.map Grid.ofRows
private theorem box27031_10_gram204_left_eq : splitChild? row27031Orientation.signs box27031_10_gram204_run0 0 0 4 7 (-70267208676881) false = box27031_10_gram204_left := by decide +kernel

private def box27031_10_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram204_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27031_10_gram204_right : Option (Grid 12) := box27031_10_gram204_rightRows.map Grid.ofRows
private theorem box27031_10_gram204_right_eq : splitChild? row27031Orientation.signs box27031_10_gram204_run0 0 0 4 7 (-70267208676881) true = box27031_10_gram204_right := by decide +kernel

private def box27031_10_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram204_left.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_10_gram205_run0 : Option (Grid 12) := box27031_10_gram205_run0Rows.map Grid.ofRows
private theorem box27031_10_gram205_run0_eq : (box27031_10_gram204_left.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_10_gram205_run0 := by decide +kernel

private theorem box27031_10_gram205_run : box27031_10_gram204_left.bind (run row27031Orientation.signs 2 0x91747140) = box27031_10_gram205_run0 :=
  box27031_10_gram205_run0_eq

private def box27031_10_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram205_run0 0 0 0 10 (-43736083636276) false).map Grid.toRows)
private def box27031_10_gram205_left : Option (Grid 12) := box27031_10_gram205_leftRows.map Grid.ofRows
private theorem box27031_10_gram205_left_eq : splitChild? row27031Orientation.signs box27031_10_gram205_run0 0 0 0 10 (-43736083636276) false = box27031_10_gram205_left := by decide +kernel

private def box27031_10_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram205_run0 0 0 0 10 (-43736083636276) true).map Grid.toRows)
private def box27031_10_gram205_right : Option (Grid 12) := box27031_10_gram205_rightRows.map Grid.ofRows
private theorem box27031_10_gram205_right_eq : splitChild? row27031Orientation.signs box27031_10_gram205_run0 0 0 0 10 (-43736083636276) true = box27031_10_gram205_right := by decide +kernel

private def box27031_10_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram205_left.bind (run row27031Orientation.signs 27 0x209792a490a4a974907292a174a042a021a0a480a24084304297917480a392a121a0a340a140714071a4a974a470a270a430a410a310))).map Grid.toRows)
private def box27031_10_gram206_run0 : Option (Grid 12) := box27031_10_gram206_run0Rows.map Grid.ofRows
private theorem box27031_10_gram206_run0_eq : (box27031_10_gram205_left.bind (run row27031Orientation.signs 27 0x209792a490a4a974907292a174a042a021a0a480a24084304297917480a392a121a0a340a140714071a4a974a470a270a430a410a310)) = box27031_10_gram206_run0 := by decide +kernel

private theorem box27031_10_gram206_run : box27031_10_gram205_left.bind (run row27031Orientation.signs 27 0x209792a490a4a974907292a174a042a021a0a480a24084304297917480a392a121a0a340a140714071a4a974a470a270a430a410a310) = box27031_10_gram206_run0 :=
  box27031_10_gram206_run0_eq

def box27031_10_gram206 : Tree 12 := .close 27 0x209792a490a4a974907292a174a042a021a0a480a24084304297917480a392a121a0a340a140714071a4a974a470a270a430a410a310
private theorem box27031_10_gram206_checked : box27031_10_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram205_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram206_run (by decide +kernel)

private def box27031_10_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram205_right.bind (run row27031Orientation.signs 18 0xa480a47074204297804392a184a042a0917480a321a0a340a14071a4a974a470a270a430))).map Grid.toRows)
private def box27031_10_gram207_run0 : Option (Grid 12) := box27031_10_gram207_run0Rows.map Grid.ofRows
private theorem box27031_10_gram207_run0_eq : (box27031_10_gram205_right.bind (run row27031Orientation.signs 18 0xa480a47074204297804392a184a042a0917480a321a0a340a14071a4a974a470a270a430)) = box27031_10_gram207_run0 := by decide +kernel

private theorem box27031_10_gram207_run : box27031_10_gram205_right.bind (run row27031Orientation.signs 18 0xa480a47074204297804392a184a042a0917480a321a0a340a14071a4a974a470a270a430) = box27031_10_gram207_run0 :=
  box27031_10_gram207_run0_eq

def box27031_10_gram207 : Tree 12 := .close 18 0xa480a47074204297804392a184a042a0917480a321a0a340a14071a4a974a470a270a430
private theorem box27031_10_gram207_checked : box27031_10_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram205_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram207_run (by decide +kernel)

def box27031_10_gram205 : Tree 12 := .split 2 0x91747140 0 10 (-43736083636276) box27031_10_gram206 box27031_10_gram207
private theorem box27031_10_gram205_checked : box27031_10_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram204_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram205_run box27031_10_gram205_left_eq box27031_10_gram205_right_eq box27031_10_gram206_checked box27031_10_gram207_checked

private def box27031_10_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram204_right.bind (run row27031Orientation.signs 16 0xa081803181a0a14080a480a3a041a470a3707340a47173417140713073417140))).map Grid.toRows)
private def box27031_10_gram208_run0 : Option (Grid 12) := box27031_10_gram208_run0Rows.map Grid.ofRows
private theorem box27031_10_gram208_run0_eq : (box27031_10_gram204_right.bind (run row27031Orientation.signs 16 0xa081803181a0a14080a480a3a041a470a3707340a47173417140713073417140)) = box27031_10_gram208_run0 := by decide +kernel

private theorem box27031_10_gram208_run : box27031_10_gram204_right.bind (run row27031Orientation.signs 16 0xa081803181a0a14080a480a3a041a470a3707340a47173417140713073417140) = box27031_10_gram208_run0 :=
  box27031_10_gram208_run0_eq

def box27031_10_gram208 : Tree 12 := .close 16 0xa081803181a0a14080a480a3a041a470a3707340a47173417140713073417140
private theorem box27031_10_gram208_checked : box27031_10_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram204_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram208_run (by decide +kernel)

def box27031_10_gram204 : Tree 12 := .split 2 0x73407120 4 7 (-70267208676881) box27031_10_gram205 box27031_10_gram208
private theorem box27031_10_gram204_checked : box27031_10_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram202_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram204_run box27031_10_gram204_left_eq box27031_10_gram204_right_eq box27031_10_gram205_checked box27031_10_gram208_checked

def box27031_10_gram202 : Tree 12 := .split 2 0xa130a410 0 7 (70267208676881) box27031_10_gram203 box27031_10_gram204
private theorem box27031_10_gram202_checked : box27031_10_gram202.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram192_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram202_run box27031_10_gram202_left_eq box27031_10_gram202_right_eq box27031_10_gram203_checked box27031_10_gram204_checked

def box27031_10_gram192 : Tree 12 := .split 0 0x0 0 10 (-67181168561776) box27031_10_gram193 box27031_10_gram202
private theorem box27031_10_gram192_checked : box27031_10_gram192.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram118_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram192_run box27031_10_gram192_left_eq box27031_10_gram192_right_eq box27031_10_gram193_checked box27031_10_gram202_checked

def box27031_10_gram118 : Tree 12 := .split 0 0x0 4 7 (-116128698489512) box27031_10_gram119 box27031_10_gram192
theorem box27031_10_gram118_checked : box27031_10_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram117_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram118_run box27031_10_gram118_left_eq box27031_10_gram118_right_eq box27031_10_gram119_checked box27031_10_gram192_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
