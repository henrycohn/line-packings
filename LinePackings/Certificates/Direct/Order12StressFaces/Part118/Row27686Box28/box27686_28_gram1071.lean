module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram1071_run : box27686_28_gram1070_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1070_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1070_left

private def box27686_28_gram1071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1070_left 0 0 3 7 (44479290965040) false).map Grid.toRows)
private def box27686_28_gram1071_left : Option (Grid 12) := box27686_28_gram1071_leftRows.map Grid.ofRows
private theorem box27686_28_gram1071_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1070_left 0 0 3 7 (44479290965040) false = box27686_28_gram1071_left := by decide +kernel

private def box27686_28_gram1071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1070_left 0 0 3 7 (44479290965040) true).map Grid.toRows)
private def box27686_28_gram1071_right : Option (Grid 12) := box27686_28_gram1071_rightRows.map Grid.ofRows
private theorem box27686_28_gram1071_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1070_left 0 0 3 7 (44479290965040) true = box27686_28_gram1071_right := by decide +kernel

private theorem box27686_28_gram1072_run : box27686_28_gram1071_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1071_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1071_left

private def box27686_28_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1071_left 0 0 1 10 (51324154950001) false).map Grid.toRows)
private def box27686_28_gram1072_left : Option (Grid 12) := box27686_28_gram1072_leftRows.map Grid.ofRows
private theorem box27686_28_gram1072_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1071_left 0 0 1 10 (51324154950001) false = box27686_28_gram1072_left := by decide +kernel

private def box27686_28_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1071_left 0 0 1 10 (51324154950001) true).map Grid.toRows)
private def box27686_28_gram1072_right : Option (Grid 12) := box27686_28_gram1072_rightRows.map Grid.ofRows
private theorem box27686_28_gram1072_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1071_left 0 0 1 10 (51324154950001) true = box27686_28_gram1072_right := by decide +kernel

private theorem box27686_28_gram1073_run : box27686_28_gram1072_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1072_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1072_left

private def box27686_28_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1072_left 0 0 1 7 (-95430533265393) false).map Grid.toRows)
private def box27686_28_gram1073_left : Option (Grid 12) := box27686_28_gram1073_leftRows.map Grid.ofRows
private theorem box27686_28_gram1073_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1072_left 0 0 1 7 (-95430533265393) false = box27686_28_gram1073_left := by decide +kernel

private def box27686_28_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1072_left 0 0 1 7 (-95430533265393) true).map Grid.toRows)
private def box27686_28_gram1073_right : Option (Grid 12) := box27686_28_gram1073_rightRows.map Grid.ofRows
private theorem box27686_28_gram1073_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1072_left 0 0 1 7 (-95430533265393) true = box27686_28_gram1073_right := by decide +kernel

private def box27686_28_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1073_left.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_28_gram1074_run0 : Option (Grid 12) := box27686_28_gram1074_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1074_run0_eq : (box27686_28_gram1073_left.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_28_gram1074_run0 := by decide +kernel

private theorem box27686_28_gram1074_run : box27686_28_gram1073_left.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_28_gram1074_run0 :=
  box27686_28_gram1074_run0_eq

private def box27686_28_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1074_run0 0 0 3 7 (32717475763326) false).map Grid.toRows)
private def box27686_28_gram1074_left : Option (Grid 12) := box27686_28_gram1074_leftRows.map Grid.ofRows
private theorem box27686_28_gram1074_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1074_run0 0 0 3 7 (32717475763326) false = box27686_28_gram1074_left := by decide +kernel

private def box27686_28_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1074_run0 0 0 3 7 (32717475763326) true).map Grid.toRows)
private def box27686_28_gram1074_right : Option (Grid 12) := box27686_28_gram1074_rightRows.map Grid.ofRows
private theorem box27686_28_gram1074_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1074_run0 0 0 3 7 (32717475763326) true = box27686_28_gram1074_right := by decide +kernel

private def box27686_28_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1074_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_28_gram1075_run0 : Option (Grid 12) := box27686_28_gram1075_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1075_run0_eq : (box27686_28_gram1074_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_28_gram1075_run0 := by decide +kernel

private theorem box27686_28_gram1075_run : box27686_28_gram1074_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_28_gram1075_run0 :=
  box27686_28_gram1075_run0_eq

def box27686_28_gram1075 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_28_gram1075_checked : box27686_28_gram1075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1074_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1075_run (by decide +kernel)

private def box27686_28_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1074_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_28_gram1076_run0 : Option (Grid 12) := box27686_28_gram1076_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1076_run0_eq : (box27686_28_gram1074_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_28_gram1076_run0 := by decide +kernel

private theorem box27686_28_gram1076_run : box27686_28_gram1074_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_28_gram1076_run0 :=
  box27686_28_gram1076_run0_eq

private def box27686_28_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1076_run0 0 0 1 10 (40051258604355) false).map Grid.toRows)
private def box27686_28_gram1076_left : Option (Grid 12) := box27686_28_gram1076_leftRows.map Grid.ofRows
private theorem box27686_28_gram1076_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1076_run0 0 0 1 10 (40051258604355) false = box27686_28_gram1076_left := by decide +kernel

private def box27686_28_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1076_run0 0 0 1 10 (40051258604355) true).map Grid.toRows)
private def box27686_28_gram1076_right : Option (Grid 12) := box27686_28_gram1076_rightRows.map Grid.ofRows
private theorem box27686_28_gram1076_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1076_run0 0 0 1 10 (40051258604355) true = box27686_28_gram1076_right := by decide +kernel

private def box27686_28_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1076_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_28_gram1077_run0 : Option (Grid 12) := box27686_28_gram1077_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1077_run0_eq : (box27686_28_gram1076_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_28_gram1077_run0 := by decide +kernel

private theorem box27686_28_gram1077_run : box27686_28_gram1076_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_28_gram1077_run0 :=
  box27686_28_gram1077_run0_eq

def box27686_28_gram1077 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_28_gram1077_checked : box27686_28_gram1077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1076_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1077_run (by decide +kernel)

private def box27686_28_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1076_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_28_gram1078_run0 : Option (Grid 12) := box27686_28_gram1078_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1078_run0_eq : (box27686_28_gram1076_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_28_gram1078_run0 := by decide +kernel

private theorem box27686_28_gram1078_run : box27686_28_gram1076_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_28_gram1078_run0 :=
  box27686_28_gram1078_run0_eq

def box27686_28_gram1078 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_28_gram1078_checked : box27686_28_gram1078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1076_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1078_run (by decide +kernel)

def box27686_28_gram1076 : Tree 12 := .split 3 0x87a3a3717031 1 10 (40051258604355) box27686_28_gram1077 box27686_28_gram1078
private theorem box27686_28_gram1076_checked : box27686_28_gram1076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1074_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1076_run box27686_28_gram1076_left_eq box27686_28_gram1076_right_eq box27686_28_gram1077_checked box27686_28_gram1078_checked

def box27686_28_gram1074 : Tree 12 := .split 2 0xa4718471 3 7 (32717475763326) box27686_28_gram1075 box27686_28_gram1076
private theorem box27686_28_gram1074_checked : box27686_28_gram1074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1073_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1074_run box27686_28_gram1074_left_eq box27686_28_gram1074_right_eq box27686_28_gram1075_checked box27686_28_gram1076_checked

private def box27686_28_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1073_right.bind (run row27686Orientation.signs 12 0x71a8817487418490984084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_28_gram1079_run0 : Option (Grid 12) := box27686_28_gram1079_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1079_run0_eq : (box27686_28_gram1073_right.bind (run row27686Orientation.signs 12 0x71a8817487418490984084a78173807387a1a47184717031)) = box27686_28_gram1079_run0 := by decide +kernel

private theorem box27686_28_gram1079_run : box27686_28_gram1073_right.bind (run row27686Orientation.signs 12 0x71a8817487418490984084a78173807387a1a47184717031) = box27686_28_gram1079_run0 :=
  box27686_28_gram1079_run0_eq

def box27686_28_gram1079 : Tree 12 := .close 12 0x71a8817487418490984084a78173807387a1a47184717031
private theorem box27686_28_gram1079_checked : box27686_28_gram1079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1073_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1079_run (by decide +kernel)

def box27686_28_gram1073 : Tree 12 := .split 0 0x0 1 7 (-95430533265393) box27686_28_gram1074 box27686_28_gram1079
private theorem box27686_28_gram1073_checked : box27686_28_gram1073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1072_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1073_run box27686_28_gram1073_left_eq box27686_28_gram1073_right_eq box27686_28_gram1074_checked box27686_28_gram1079_checked

private theorem box27686_28_gram1080_run : box27686_28_gram1072_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1072_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1072_right

private def box27686_28_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1072_right 0 0 1 7 (-95430533265393) false).map Grid.toRows)
private def box27686_28_gram1080_left : Option (Grid 12) := box27686_28_gram1080_leftRows.map Grid.ofRows
private theorem box27686_28_gram1080_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1072_right 0 0 1 7 (-95430533265393) false = box27686_28_gram1080_left := by decide +kernel

private def box27686_28_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1072_right 0 0 1 7 (-95430533265393) true).map Grid.toRows)
private def box27686_28_gram1080_right : Option (Grid 12) := box27686_28_gram1080_rightRows.map Grid.ofRows
private theorem box27686_28_gram1080_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1072_right 0 0 1 7 (-95430533265393) true = box27686_28_gram1080_right := by decide +kernel

private theorem box27686_28_gram1081_run : box27686_28_gram1080_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1080_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1080_left

private def box27686_28_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1080_left 0 0 3 7 (32717475763326) false).map Grid.toRows)
private def box27686_28_gram1081_left : Option (Grid 12) := box27686_28_gram1081_leftRows.map Grid.ofRows
private theorem box27686_28_gram1081_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1080_left 0 0 3 7 (32717475763326) false = box27686_28_gram1081_left := by decide +kernel

private def box27686_28_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1080_left 0 0 3 7 (32717475763326) true).map Grid.toRows)
private def box27686_28_gram1081_right : Option (Grid 12) := box27686_28_gram1081_rightRows.map Grid.ofRows
private theorem box27686_28_gram1081_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1080_left 0 0 3 7 (32717475763326) true = box27686_28_gram1081_right := by decide +kernel

private def box27686_28_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1081_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_28_gram1082_run0 : Option (Grid 12) := box27686_28_gram1082_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1082_run0_eq : (box27686_28_gram1081_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031)) = box27686_28_gram1082_run0 := by decide +kernel

private theorem box27686_28_gram1082_run : box27686_28_gram1081_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031) = box27686_28_gram1082_run0 :=
  box27686_28_gram1082_run0_eq

def box27686_28_gram1082 : Tree 12 := .close 10 0x91749783917397809830807387a187a3a3717031
private theorem box27686_28_gram1082_checked : box27686_28_gram1082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1081_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1082_run (by decide +kernel)

private def box27686_28_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1081_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_28_gram1083_run0 : Option (Grid 12) := box27686_28_gram1083_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1083_run0_eq : (box27686_28_gram1081_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_28_gram1083_run0 := by decide +kernel

private theorem box27686_28_gram1083_run : box27686_28_gram1081_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_28_gram1083_run0 :=
  box27686_28_gram1083_run0_eq

def box27686_28_gram1083 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_28_gram1083_checked : box27686_28_gram1083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1081_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1083_run (by decide +kernel)

def box27686_28_gram1081 : Tree 12 := .split 0 0x0 3 7 (32717475763326) box27686_28_gram1082 box27686_28_gram1083
private theorem box27686_28_gram1081_checked : box27686_28_gram1081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1080_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1081_run box27686_28_gram1081_left_eq box27686_28_gram1081_right_eq box27686_28_gram1082_checked box27686_28_gram1083_checked

private def box27686_28_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1080_right.bind (run row27686Orientation.signs 16 0x7193978387a18190981091749783984084a7807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_28_gram1084_run0 : Option (Grid 12) := box27686_28_gram1084_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1084_run0_eq : (box27686_28_gram1080_right.bind (run row27686Orientation.signs 16 0x7193978387a18190981091749783984084a7807387a187a3a4718471a3717031)) = box27686_28_gram1084_run0 := by decide +kernel

private theorem box27686_28_gram1084_run : box27686_28_gram1080_right.bind (run row27686Orientation.signs 16 0x7193978387a18190981091749783984084a7807387a187a3a4718471a3717031) = box27686_28_gram1084_run0 :=
  box27686_28_gram1084_run0_eq

def box27686_28_gram1084 : Tree 12 := .close 16 0x7193978387a18190981091749783984084a7807387a187a3a4718471a3717031
private theorem box27686_28_gram1084_checked : box27686_28_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1080_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1084_run (by decide +kernel)

def box27686_28_gram1080 : Tree 12 := .split 0 0x0 1 7 (-95430533265393) box27686_28_gram1081 box27686_28_gram1084
private theorem box27686_28_gram1080_checked : box27686_28_gram1080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1072_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1080_run box27686_28_gram1080_left_eq box27686_28_gram1080_right_eq box27686_28_gram1081_checked box27686_28_gram1084_checked

def box27686_28_gram1072 : Tree 12 := .split 0 0x0 1 10 (51324154950001) box27686_28_gram1073 box27686_28_gram1080
private theorem box27686_28_gram1072_checked : box27686_28_gram1072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1071_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1072_run box27686_28_gram1072_left_eq box27686_28_gram1072_right_eq box27686_28_gram1073_checked box27686_28_gram1080_checked

private theorem box27686_28_gram1085_run : box27686_28_gram1071_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1071_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1071_right

private def box27686_28_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1071_right 0 0 1 10 (51324154950001) false).map Grid.toRows)
private def box27686_28_gram1085_left : Option (Grid 12) := box27686_28_gram1085_leftRows.map Grid.ofRows
private theorem box27686_28_gram1085_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1071_right 0 0 1 10 (51324154950001) false = box27686_28_gram1085_left := by decide +kernel

private def box27686_28_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1071_right 0 0 1 10 (51324154950001) true).map Grid.toRows)
private def box27686_28_gram1085_right : Option (Grid 12) := box27686_28_gram1085_rightRows.map Grid.ofRows
private theorem box27686_28_gram1085_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1071_right 0 0 1 10 (51324154950001) true = box27686_28_gram1085_right := by decide +kernel

private theorem box27686_28_gram1086_run : box27686_28_gram1085_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1085_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1085_left

private def box27686_28_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1085_left 0 0 1 7 (-95430533265393) false).map Grid.toRows)
private def box27686_28_gram1086_left : Option (Grid 12) := box27686_28_gram1086_leftRows.map Grid.ofRows
private theorem box27686_28_gram1086_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1085_left 0 0 1 7 (-95430533265393) false = box27686_28_gram1086_left := by decide +kernel

private def box27686_28_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1085_left 0 0 1 7 (-95430533265393) true).map Grid.toRows)
private def box27686_28_gram1086_right : Option (Grid 12) := box27686_28_gram1086_rightRows.map Grid.ofRows
private theorem box27686_28_gram1086_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1085_left 0 0 1 7 (-95430533265393) true = box27686_28_gram1086_right := by decide +kernel

private def box27686_28_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1086_left.bind (run row27686Orientation.signs 13 0xa2512130632032106072213032102173765375a1847132717031))).map Grid.toRows)
private def box27686_28_gram1087_run0 : Option (Grid 12) := box27686_28_gram1087_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1087_run0_eq : (box27686_28_gram1086_left.bind (run row27686Orientation.signs 13 0xa2512130632032106072213032102173765375a1847132717031)) = box27686_28_gram1087_run0 := by decide +kernel

private theorem box27686_28_gram1087_run : box27686_28_gram1086_left.bind (run row27686Orientation.signs 13 0xa2512130632032106072213032102173765375a1847132717031) = box27686_28_gram1087_run0 :=
  box27686_28_gram1087_run0_eq

private def box27686_28_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1087_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
private def box27686_28_gram1087_left : Option (Grid 12) := box27686_28_gram1087_leftRows.map Grid.ofRows
private theorem box27686_28_gram1087_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1087_run0 0 0 3 7 (56241106166754) false = box27686_28_gram1087_left := by decide +kernel

private def box27686_28_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1087_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
private def box27686_28_gram1087_right : Option (Grid 12) := box27686_28_gram1087_rightRows.map Grid.ofRows
private theorem box27686_28_gram1087_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1087_run0 0 0 3 7 (56241106166754) true = box27686_28_gram1087_right := by decide +kernel

private def box27686_28_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1087_left.bind (run row27686Orientation.signs 6 0x765363706072765363717031))).map Grid.toRows)
private def box27686_28_gram1088_run0 : Option (Grid 12) := box27686_28_gram1088_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1088_run0_eq : (box27686_28_gram1087_left.bind (run row27686Orientation.signs 6 0x765363706072765363717031)) = box27686_28_gram1088_run0 := by decide +kernel

private theorem box27686_28_gram1088_run : box27686_28_gram1087_left.bind (run row27686Orientation.signs 6 0x765363706072765363717031) = box27686_28_gram1088_run0 :=
  box27686_28_gram1088_run0_eq

private def box27686_28_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1088_run0 0 0 1 10 (40051258604355) false).map Grid.toRows)
private def box27686_28_gram1088_left : Option (Grid 12) := box27686_28_gram1088_leftRows.map Grid.ofRows
private theorem box27686_28_gram1088_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1088_run0 0 0 1 10 (40051258604355) false = box27686_28_gram1088_left := by decide +kernel

private def box27686_28_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1088_run0 0 0 1 10 (40051258604355) true).map Grid.toRows)
private def box27686_28_gram1088_right : Option (Grid 12) := box27686_28_gram1088_rightRows.map Grid.ofRows
private theorem box27686_28_gram1088_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1088_run0 0 0 1 10 (40051258604355) true = box27686_28_gram1088_right := by decide +kernel

private def box27686_28_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1088_left.bind (run row27686Orientation.signs 24 0x87418490981084a79174978381738073986387a186a1a651637087a5a6756375617561737563765385a175a1a4716370))).map Grid.toRows)
private def box27686_28_gram1089_run0 : Option (Grid 12) := box27686_28_gram1089_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1089_run0_eq : (box27686_28_gram1088_left.bind (run row27686Orientation.signs 24 0x87418490981084a79174978381738073986387a186a1a651637087a5a6756375617561737563765385a175a1a4716370)) = box27686_28_gram1089_run0 := by decide +kernel

private theorem box27686_28_gram1089_run : box27686_28_gram1088_left.bind (run row27686Orientation.signs 24 0x87418490981084a79174978381738073986387a186a1a651637087a5a6756375617561737563765385a175a1a4716370) = box27686_28_gram1089_run0 :=
  box27686_28_gram1089_run0_eq

def box27686_28_gram1089 : Tree 12 := .close 24 0x87418490981084a79174978381738073986387a186a1a651637087a5a6756375617561737563765385a175a1a4716370
private theorem box27686_28_gram1089_checked : box27686_28_gram1089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1088_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1089_run (by decide +kernel)

private def box27686_28_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1088_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_28_gram1090_run0 : Option (Grid 12) := box27686_28_gram1090_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1090_run0_eq : (box27686_28_gram1088_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371)) = box27686_28_gram1090_run0 := by decide +kernel

private theorem box27686_28_gram1090_run : box27686_28_gram1088_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371) = box27686_28_gram1090_run0 :=
  box27686_28_gram1090_run0_eq

def box27686_28_gram1090 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a471a371
private theorem box27686_28_gram1090_checked : box27686_28_gram1090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1088_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1090_run (by decide +kernel)

def box27686_28_gram1088 : Tree 12 := .split 6 0x765363706072765363717031 1 10 (40051258604355) box27686_28_gram1089 box27686_28_gram1090
private theorem box27686_28_gram1088_checked : box27686_28_gram1088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1087_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1088_run box27686_28_gram1088_left_eq box27686_28_gram1088_right_eq box27686_28_gram1089_checked box27686_28_gram1090_checked

private def box27686_28_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1087_right.bind (run row27686Orientation.signs 27 0x32105471923121303210756321306320321063758273607375637653a321637092308230213063209173765360726371437132717031))).map Grid.toRows)
private def box27686_28_gram1091_run0 : Option (Grid 12) := box27686_28_gram1091_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1091_run0_eq : (box27686_28_gram1087_right.bind (run row27686Orientation.signs 27 0x32105471923121303210756321306320321063758273607375637653a321637092308230213063209173765360726371437132717031)) = box27686_28_gram1091_run0 := by decide +kernel

private theorem box27686_28_gram1091_run : box27686_28_gram1087_right.bind (run row27686Orientation.signs 27 0x32105471923121303210756321306320321063758273607375637653a321637092308230213063209173765360726371437132717031) = box27686_28_gram1091_run0 :=
  box27686_28_gram1091_run0_eq

private def box27686_28_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1091_run0 0 0 1 10 (40051258604355) false).map Grid.toRows)
private def box27686_28_gram1091_left : Option (Grid 12) := box27686_28_gram1091_leftRows.map Grid.ofRows
private theorem box27686_28_gram1091_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1091_run0 0 0 1 10 (40051258604355) false = box27686_28_gram1091_left := by decide +kernel

private def box27686_28_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1091_run0 0 0 1 10 (40051258604355) true).map Grid.toRows)
private def box27686_28_gram1091_right : Option (Grid 12) := box27686_28_gram1091_rightRows.map Grid.ofRows
private theorem box27686_28_gram1091_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1091_run0 0 0 1 10 (40051258604355) true = box27686_28_gram1091_right := by decide +kernel

private def box27686_28_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1091_left.bind (run row27686Orientation.signs 20 0xa84184a084908493a08380734372a07298528732843285a182a152a142a1a471a371a271a2519541))).map Grid.toRows)
private def box27686_28_gram1092_run0 : Option (Grid 12) := box27686_28_gram1092_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1092_run0_eq : (box27686_28_gram1091_left.bind (run row27686Orientation.signs 20 0xa84184a084908493a08380734372a07298528732843285a182a152a142a1a471a371a271a2519541)) = box27686_28_gram1092_run0 := by decide +kernel

private theorem box27686_28_gram1092_run : box27686_28_gram1091_left.bind (run row27686Orientation.signs 20 0xa84184a084908493a08380734372a07298528732843285a182a152a142a1a471a371a271a2519541) = box27686_28_gram1092_run0 :=
  box27686_28_gram1092_run0_eq

def box27686_28_gram1092 : Tree 12 := .close 20 0xa84184a084908493a08380734372a07298528732843285a182a152a142a1a471a371a271a2519541
private theorem box27686_28_gram1092_checked : box27686_28_gram1092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1091_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1092_run (by decide +kernel)

private def box27686_28_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1091_right.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371))).map Grid.toRows)
private def box27686_28_gram1093_run0 : Option (Grid 12) := box27686_28_gram1093_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1093_run0_eq : (box27686_28_gram1091_right.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371)) = box27686_28_gram1093_run0 := by decide +kernel

private theorem box27686_28_gram1093_run : box27686_28_gram1091_right.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371) = box27686_28_gram1093_run0 :=
  box27686_28_gram1093_run0_eq

def box27686_28_gram1093 : Tree 12 := .close 8 0x8741849098308173807387a187a3a371
private theorem box27686_28_gram1093_checked : box27686_28_gram1093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1091_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1093_run (by decide +kernel)

def box27686_28_gram1091 : Tree 12 := .split 27 0x32105471923121303210756321306320321063758273607375637653a321637092308230213063209173765360726371437132717031 1 10 (40051258604355) box27686_28_gram1092 box27686_28_gram1093
private theorem box27686_28_gram1091_checked : box27686_28_gram1091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1087_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1091_run box27686_28_gram1091_left_eq box27686_28_gram1091_right_eq box27686_28_gram1092_checked box27686_28_gram1093_checked

def box27686_28_gram1087 : Tree 12 := .split 13 0xa2512130632032106072213032102173765375a1847132717031 3 7 (56241106166754) box27686_28_gram1088 box27686_28_gram1091
private theorem box27686_28_gram1087_checked : box27686_28_gram1087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1086_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1087_run box27686_28_gram1087_left_eq box27686_28_gram1087_right_eq box27686_28_gram1088_checked box27686_28_gram1091_checked

private def box27686_28_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1086_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_28_gram1094_run0 : Option (Grid 12) := box27686_28_gram1094_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1094_run0_eq : (box27686_28_gram1086_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031)) = box27686_28_gram1094_run0 := by decide +kernel

private theorem box27686_28_gram1094_run : box27686_28_gram1086_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a1a47184717031) = box27686_28_gram1094_run0 :=
  box27686_28_gram1094_run0_eq

def box27686_28_gram1094 : Tree 12 := .close 9 0x81748490984084a7807387a1a47184717031
private theorem box27686_28_gram1094_checked : box27686_28_gram1094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1086_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1094_run (by decide +kernel)

def box27686_28_gram1086 : Tree 12 := .split 0 0x0 1 7 (-95430533265393) box27686_28_gram1087 box27686_28_gram1094
private theorem box27686_28_gram1086_checked : box27686_28_gram1086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1085_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1086_run box27686_28_gram1086_left_eq box27686_28_gram1086_right_eq box27686_28_gram1087_checked box27686_28_gram1094_checked

private theorem box27686_28_gram1095_run : box27686_28_gram1085_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1085_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1085_right

private def box27686_28_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1085_right 0 0 1 7 (-95430533265393) false).map Grid.toRows)
private def box27686_28_gram1095_left : Option (Grid 12) := box27686_28_gram1095_leftRows.map Grid.ofRows
private theorem box27686_28_gram1095_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1085_right 0 0 1 7 (-95430533265393) false = box27686_28_gram1095_left := by decide +kernel

private def box27686_28_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1085_right 0 0 1 7 (-95430533265393) true).map Grid.toRows)
private def box27686_28_gram1095_right : Option (Grid 12) := box27686_28_gram1095_rightRows.map Grid.ofRows
private theorem box27686_28_gram1095_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1085_right 0 0 1 7 (-95430533265393) true = box27686_28_gram1095_right := by decide +kernel

private def box27686_28_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1095_left.bind (run row27686Orientation.signs 4 0x3210213032103271))).map Grid.toRows)
private def box27686_28_gram1096_run0 : Option (Grid 12) := box27686_28_gram1096_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1096_run0_eq : (box27686_28_gram1095_left.bind (run row27686Orientation.signs 4 0x3210213032103271)) = box27686_28_gram1096_run0 := by decide +kernel

private theorem box27686_28_gram1096_run : box27686_28_gram1095_left.bind (run row27686Orientation.signs 4 0x3210213032103271) = box27686_28_gram1096_run0 :=
  box27686_28_gram1096_run0_eq

private def box27686_28_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1096_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
private def box27686_28_gram1096_left : Option (Grid 12) := box27686_28_gram1096_leftRows.map Grid.ofRows
private theorem box27686_28_gram1096_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1096_run0 0 0 3 7 (56241106166754) false = box27686_28_gram1096_left := by decide +kernel

private def box27686_28_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1096_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
private def box27686_28_gram1096_right : Option (Grid 12) := box27686_28_gram1096_rightRows.map Grid.ofRows
private theorem box27686_28_gram1096_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1096_run0 0 0 3 7 (56241106166754) true = box27686_28_gram1096_right := by decide +kernel

private def box27686_28_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1096_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_28_gram1097_run0 : Option (Grid 12) := box27686_28_gram1097_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1097_run0_eq : (box27686_28_gram1096_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_28_gram1097_run0 := by decide +kernel

private theorem box27686_28_gram1097_run : box27686_28_gram1096_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_28_gram1097_run0 :=
  box27686_28_gram1097_run0_eq

private def box27686_28_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1097_run0 0 0 1 10 (62597051295646) false).map Grid.toRows)
private def box27686_28_gram1097_left : Option (Grid 12) := box27686_28_gram1097_leftRows.map Grid.ofRows
private theorem box27686_28_gram1097_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1097_run0 0 0 1 10 (62597051295646) false = box27686_28_gram1097_left := by decide +kernel

private def box27686_28_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1097_run0 0 0 1 10 (62597051295646) true).map Grid.toRows)
private def box27686_28_gram1097_right : Option (Grid 12) := box27686_28_gram1097_rightRows.map Grid.ofRows
private theorem box27686_28_gram1097_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1097_run0 0 0 1 10 (62597051295646) true = box27686_28_gram1097_right := by decide +kernel

private def box27686_28_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1097_left.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371))).map Grid.toRows)
private def box27686_28_gram1098_run0 : Option (Grid 12) := box27686_28_gram1098_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1098_run0_eq : (box27686_28_gram1097_left.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371)) = box27686_28_gram1098_run0 := by decide +kernel

private theorem box27686_28_gram1098_run : box27686_28_gram1097_left.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371) = box27686_28_gram1098_run0 :=
  box27686_28_gram1098_run0_eq

def box27686_28_gram1098 : Tree 12 := .close 11 0x87418490984084a78493807387a1437187a3a471a371
private theorem box27686_28_gram1098_checked : box27686_28_gram1098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1097_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1098_run (by decide +kernel)

private def box27686_28_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1097_right.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371))).map Grid.toRows)
private def box27686_28_gram1099_run0 : Option (Grid 12) := box27686_28_gram1099_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1099_run0_eq : (box27686_28_gram1097_right.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371)) = box27686_28_gram1099_run0 := by decide +kernel

private theorem box27686_28_gram1099_run : box27686_28_gram1097_right.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371) = box27686_28_gram1099_run0 :=
  box27686_28_gram1099_run0_eq

def box27686_28_gram1099 : Tree 12 := .close 11 0x87418490984084a78493807387a1437187a3a471a371
private theorem box27686_28_gram1099_checked : box27686_28_gram1099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1097_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1099_run (by decide +kernel)

def box27686_28_gram1097 : Tree 12 := .split 1 0x7031 1 10 (62597051295646) box27686_28_gram1098 box27686_28_gram1099
private theorem box27686_28_gram1097_checked : box27686_28_gram1097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1096_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1097_run box27686_28_gram1097_left_eq box27686_28_gram1097_right_eq box27686_28_gram1098_checked box27686_28_gram1099_checked

private def box27686_28_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1096_right.bind (run row27686Orientation.signs 10 0x9741a32121303210a27391732173a37132717031))).map Grid.toRows)
private def box27686_28_gram1100_run0 : Option (Grid 12) := box27686_28_gram1100_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1100_run0_eq : (box27686_28_gram1096_right.bind (run row27686Orientation.signs 10 0x9741a32121303210a27391732173a37132717031)) = box27686_28_gram1100_run0 := by decide +kernel

private theorem box27686_28_gram1100_run : box27686_28_gram1096_right.bind (run row27686Orientation.signs 10 0x9741a32121303210a27391732173a37132717031) = box27686_28_gram1100_run0 :=
  box27686_28_gram1100_run0_eq

private def box27686_28_gram1100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1100_run0 0 0 1 10 (62597051295646) false).map Grid.toRows)
private def box27686_28_gram1100_left : Option (Grid 12) := box27686_28_gram1100_leftRows.map Grid.ofRows
private theorem box27686_28_gram1100_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1100_run0 0 0 1 10 (62597051295646) false = box27686_28_gram1100_left := by decide +kernel

private def box27686_28_gram1100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1100_run0 0 0 1 10 (62597051295646) true).map Grid.toRows)
private def box27686_28_gram1100_right : Option (Grid 12) := box27686_28_gram1100_rightRows.map Grid.ofRows
private theorem box27686_28_gram1100_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1100_run0 0 0 1 10 (62597051295646) true = box27686_28_gram1100_right := by decide +kernel

private def box27686_28_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1100_left.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371))).map Grid.toRows)
private def box27686_28_gram1101_run0 : Option (Grid 12) := box27686_28_gram1101_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1101_run0_eq : (box27686_28_gram1100_left.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371)) = box27686_28_gram1101_run0 := by decide +kernel

private theorem box27686_28_gram1101_run : box27686_28_gram1100_left.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371) = box27686_28_gram1101_run0 :=
  box27686_28_gram1101_run0_eq

def box27686_28_gram1101 : Tree 12 := .close 8 0x8741849098308173807387a187a3a371
private theorem box27686_28_gram1101_checked : box27686_28_gram1101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1100_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1101_run (by decide +kernel)

private def box27686_28_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1100_right.bind (run row27686Orientation.signs 15 0x9174978387a19870974087a3a341403180734371435187a354a1a471a371))).map Grid.toRows)
private def box27686_28_gram1102_run0 : Option (Grid 12) := box27686_28_gram1102_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1102_run0_eq : (box27686_28_gram1100_right.bind (run row27686Orientation.signs 15 0x9174978387a19870974087a3a341403180734371435187a354a1a471a371)) = box27686_28_gram1102_run0 := by decide +kernel

private theorem box27686_28_gram1102_run : box27686_28_gram1100_right.bind (run row27686Orientation.signs 15 0x9174978387a19870974087a3a341403180734371435187a354a1a471a371) = box27686_28_gram1102_run0 :=
  box27686_28_gram1102_run0_eq

def box27686_28_gram1102 : Tree 12 := .close 15 0x9174978387a19870974087a3a341403180734371435187a354a1a471a371
private theorem box27686_28_gram1102_checked : box27686_28_gram1102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1100_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1102_run (by decide +kernel)

def box27686_28_gram1100 : Tree 12 := .split 10 0x9741a32121303210a27391732173a37132717031 1 10 (62597051295646) box27686_28_gram1101 box27686_28_gram1102
private theorem box27686_28_gram1100_checked : box27686_28_gram1100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1096_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1100_run box27686_28_gram1100_left_eq box27686_28_gram1100_right_eq box27686_28_gram1101_checked box27686_28_gram1102_checked

def box27686_28_gram1096 : Tree 12 := .split 4 0x3210213032103271 3 7 (56241106166754) box27686_28_gram1097 box27686_28_gram1100
private theorem box27686_28_gram1096_checked : box27686_28_gram1096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1095_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1096_run box27686_28_gram1096_left_eq box27686_28_gram1096_right_eq box27686_28_gram1097_checked box27686_28_gram1100_checked

private def box27686_28_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1095_right.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_28_gram1103_run0 : Option (Grid 12) := box27686_28_gram1103_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1103_run0_eq : (box27686_28_gram1095_right.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_28_gram1103_run0 := by decide +kernel

private theorem box27686_28_gram1103_run : box27686_28_gram1095_right.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_28_gram1103_run0 :=
  box27686_28_gram1103_run0_eq

private def box27686_28_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1103_run0 0 0 3 7 (56241106166754) false).map Grid.toRows)
private def box27686_28_gram1103_left : Option (Grid 12) := box27686_28_gram1103_leftRows.map Grid.ofRows
private theorem box27686_28_gram1103_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1103_run0 0 0 3 7 (56241106166754) false = box27686_28_gram1103_left := by decide +kernel

private def box27686_28_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1103_run0 0 0 3 7 (56241106166754) true).map Grid.toRows)
private def box27686_28_gram1103_right : Option (Grid 12) := box27686_28_gram1103_rightRows.map Grid.ofRows
private theorem box27686_28_gram1103_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1103_run0 0 0 3 7 (56241106166754) true = box27686_28_gram1103_right := by decide +kernel

private def box27686_28_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1103_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_28_gram1104_run0 : Option (Grid 12) := box27686_28_gram1104_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1104_run0_eq : (box27686_28_gram1103_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_28_gram1104_run0 := by decide +kernel

private theorem box27686_28_gram1104_run : box27686_28_gram1103_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_28_gram1104_run0 :=
  box27686_28_gram1104_run0_eq

def box27686_28_gram1104 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_28_gram1104_checked : box27686_28_gram1104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1103_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1104_run (by decide +kernel)

private def box27686_28_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1103_right.bind (run row27686Orientation.signs 10 0x817481738490983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_28_gram1105_run0 : Option (Grid 12) := box27686_28_gram1105_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1105_run0_eq : (box27686_28_gram1103_right.bind (run row27686Orientation.signs 10 0x817481738490983084a7807387a187a3a3717031)) = box27686_28_gram1105_run0 := by decide +kernel

private theorem box27686_28_gram1105_run : box27686_28_gram1103_right.bind (run row27686Orientation.signs 10 0x817481738490983084a7807387a187a3a3717031) = box27686_28_gram1105_run0 :=
  box27686_28_gram1105_run0_eq

def box27686_28_gram1105 : Tree 12 := .close 10 0x817481738490983084a7807387a187a3a3717031
private theorem box27686_28_gram1105_checked : box27686_28_gram1105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1103_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1105_run (by decide +kernel)

def box27686_28_gram1103 : Tree 12 := .split 2 0xa4718471 3 7 (56241106166754) box27686_28_gram1104 box27686_28_gram1105
private theorem box27686_28_gram1103_checked : box27686_28_gram1103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1095_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1103_run box27686_28_gram1103_left_eq box27686_28_gram1103_right_eq box27686_28_gram1104_checked box27686_28_gram1105_checked

def box27686_28_gram1095 : Tree 12 := .split 0 0x0 1 7 (-95430533265393) box27686_28_gram1096 box27686_28_gram1103
private theorem box27686_28_gram1095_checked : box27686_28_gram1095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1085_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1095_run box27686_28_gram1095_left_eq box27686_28_gram1095_right_eq box27686_28_gram1096_checked box27686_28_gram1103_checked

def box27686_28_gram1085 : Tree 12 := .split 0 0x0 1 10 (51324154950001) box27686_28_gram1086 box27686_28_gram1095
private theorem box27686_28_gram1085_checked : box27686_28_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1071_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1085_run box27686_28_gram1085_left_eq box27686_28_gram1085_right_eq box27686_28_gram1086_checked box27686_28_gram1095_checked

def box27686_28_gram1071 : Tree 12 := .split 0 0x0 3 7 (44479290965040) box27686_28_gram1072 box27686_28_gram1085
theorem box27686_28_gram1071_checked : box27686_28_gram1071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1070_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1071_run box27686_28_gram1071_left_eq box27686_28_gram1071_right_eq box27686_28_gram1072_checked box27686_28_gram1085_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
